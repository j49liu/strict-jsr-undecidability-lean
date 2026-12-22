module

public import StrictStability.CounterLoops

/-! # Primitive recursive functions computed by counter loops

Inputs lie below the result register k. A subroutine can use the higher
registers as scratch in any initial state. Composition fills a consecutive
block of inputs. Primitive recursion uses three registers for the result,
the number of remaining iterations and the current index. -/

@[expose] public section
namespace StrictStability.Queue.Counter
open Cmd List.Vector

variable {m n : ℕ}

def read (a : Fin n → ℕ) (v : Store) := List.Vector.ofFn fun i => v (a i)

def Computes (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (a : Fin n → ℕ) (k : ℕ), (∀ i, a i < k) → ∃ c : Cmd, ∀ v : Store,
    ∃ w, Exec c v w ∧ w k = f (read a v) ∧ ∀ i, i < k → w i = v i

theorem read_eq {a : Fin n → ℕ} {v w : Store} {k : ℕ}
    (ha : ∀ i, a i < k) (he : ∀ i, i < k → w i = v i) :
    read a w = read a v := by
  exact congrArg List.Vector.ofFn (funext fun i => he _ (ha i))

def assign (src dst : ℕ) := clear dst ;;ₘ move src dst

theorem run_assign {k i : ℕ} (hi : k < i) (v : Store) :
    ∃ w, Exec (assign i k) v w ∧ w k = v i ∧ ∀ j, j < i → j ≠ k → w j = v j := by
  obtain ⟨w,hw,_,hk,he⟩ := run_move hi.ne' (put v k 0)
  refine ⟨w,.seq (run_clear _ _) hw,?_,?_⟩
  · simpa [hi.ne'] using hk
  intro j hj ne
  rw [he j hj.ne ne,put_other _ ne]

theorem arguments {g : Fin n → List.Vector ℕ m → ℕ} (hg : ∀ j, Computes (g j))
    (a : Fin m → ℕ) (k : ℕ) (ha : ∀ i, a i < k) (l : ℕ) (hl : l ≤ n) :
    ∃ c : Cmd, ∀ v : Store, ∃ w, Exec c v w ∧
      (∀ j : Fin n, j.val < l → w (k+j.val) = g j (read a v)) ∧
      ∀ i, i < k → w i = v i := by
  induction l with
  | zero => exact ⟨skip,fun v => ⟨v,.skip _,fun _ h => by omega,fun _ _ => rfl⟩⟩
  | succ l ih =>
    obtain ⟨b,hb⟩ := ih (by omega)
    let j : Fin n := ⟨l,hl⟩
    obtain ⟨c,hc⟩ := hg j a (k+l) (fun i => by have := ha i; omega)
    refine ⟨b ;;ₘ c,fun v => ?_⟩
    obtain ⟨w,hw,hwg,he⟩ := hb v
    obtain ⟨u,hu,hug,hf⟩ := hc w
    refine ⟨u,.seq hw hu,?_,fun i hi => (hf _ (by omega)).trans (he i hi)⟩
    intro i hi
    by_cases e : i.val = l
    · have eq : i = j := Fin.ext e
      rw [read_eq ha he] at hug
      rw [eq]
      exact hug
    · rw [hf _ (by omega),hwg _ (by omega)]

theorem Computes.comp {g : Fin n → List.Vector ℕ m → ℕ} {f : List.Vector ℕ n → ℕ}
    (hf : Computes f) (hg : ∀ j, Computes (g j)) :
    Computes (fun v => f (List.Vector.ofFn fun i => g i v)) := by
  intro a k ha
  obtain ⟨b,hb⟩ := arguments hg a k ha n le_rfl
  let x : Fin n → ℕ := fun i => k+i.val
  obtain ⟨c,hc⟩ := hf x (k+n+1) (by intro i; dsimp [x]; omega)
  refine ⟨b ;;ₘ c ;;ₘ assign (k+n+1) k,fun v => ?_⟩
  obtain ⟨w,hw,hwg,he⟩ := hb v
  obtain ⟨u,hu,huf,hg'⟩ := hc w
  obtain ⟨z,hz,hzk,hz'⟩ := run_assign (by omega : k < k+n+1) u
  refine ⟨z,.seq hw (.seq hu hz),?_,fun i hi =>
    (hz' i (by omega) hi.ne).trans ((hg' _ (by omega)).trans (he i hi))⟩
  rw [hzk,huf]
  exact congrArg f (congrArg List.Vector.ofFn (funext fun i => hwg i i.isLt))

def recurse (f : List.Vector ℕ n → ℕ) (g : List.Vector ℕ (n+2) → ℕ)
    (v : List.Vector ℕ n) : ℕ → ℕ
  | 0 => f v
  | j+1 => g (j ::ᵥ recurse f g v j ::ᵥ v)

theorem Computes.prec {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Computes f) (hg : Computes g) :
    Computes (fun v : List.Vector ℕ (n+1) => recurse f g v.tail v.head) := by
  intro a k ha
  let b (i : Fin n) := a i.succ
  have hb : ∀ i, b i < k := fun i => ha _
  let t : Fin (n+2) → ℕ := Fin.cases (k+2) (Fin.cases k b)
  obtain ⟨c,hc⟩ := hf b k hb
  obtain ⟨d,hd⟩ := hg t (k+3) (by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · simp [t]
    · change k < k+3; omega
    · have := hb j; simp [t]; omega)
  let body := d ;;ₘ assign (k+3) k ;;ₘ inc (k+2)
  refine ⟨c ;;ₘ copy (a 0) (k+1) ;;ₘ clear (k+2) ;;ₘ loop (k+1) body,fun v => ?_⟩
  have htail : (read a v).tail = read b v := by
    apply List.Vector.ext
    intro j
    rw [get_tail_succ]
    simp [read,b]
  dsimp only
  rw [htail,show (read a v).head = v (a 0) by simp [read]]
  obtain ⟨w,hw,hf₀,ew⟩ := hc v
  obtain ⟨u,hu,hu₁,eu⟩ := run_copy (i := a 0) (j := k+1) (by have := ha 0; omega) w
  let z := put u (k+2) 0
  let P (j : ℕ) (y : Store) := y k = recurse f g (read b v) j ∧ y (k+2) = j ∧
    ∀ i, i < k → y i = v i
  have h₀ : P 0 z := by
    refine ⟨?_,put_same _ _ _,?_⟩
    · simp [z,eu k (by omega),hf₀,recurse]
    · intro i hi
      exact (put_other _ (by omega : i ≠ k+2) _).trans ((eu i (by omega)).trans (ew i hi))
  have step (j : ℕ) (y : Store) (p : P j y) (_ : j < z (k+1)) (_ : y (k+1) = z (k+1)-j) :
      ∃ r, Exec body (put y (k+1) (y (k+1)-1)) r ∧ P (j+1) r ∧ r (k+1) = y (k+1)-1 := by
    let y' := put y (k+1) (y (k+1)-1)
    have eq : read t y' = j ::ᵥ recurse f g (read b v) j ::ᵥ read b v := by
      apply List.Vector.ext
      intro i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => ?_) i) i
      · simp [read,t,y',p.2.1]
      · simp only [read,get_ofFn,t,Fin.cases_succ,Fin.cases_zero,get_cons_succ,get_cons_zero]
        simp [y',p.1]; rfl
      · have h := hb l
        simp [read,t,y',show b l ≠ k+1 by omega,p.2.2 _ h]
    obtain ⟨r,hr,rg,er⟩ := hd y'
    obtain ⟨s,hs,sk,es⟩ := run_assign (by omega : k < k+3) r
    have stable (i : ℕ) (hi : i < k+3) (ne : i ≠ k) : s i = y' i := by
      exact (es i hi ne).trans (er i hi)
    refine ⟨_,.seq hr (.seq hs (.inc _ _)),⟨?_,?_,?_⟩,?_⟩
    · simp [sk,rg,eq,recurse]
    · simp [stable (k+2) (by omega) (by omega),y',p.2.1]
    · intro i hi
      simp [show i ≠ k+2 by omega,stable i (by omega) hi.ne,y',show i ≠ k+1 by omega,p.2.2 i hi]
    · simp [stable (k+1) (by omega) (by omega),y']
  obtain ⟨r,hr,pr,_⟩ := iterate z P h₀ step
  have hz : z (k+1) = v (a 0) := by simp [z,hu₁,ew _ (ha 0)]
  rw [hz] at pr
  exact ⟨r,.seq hw (.seq hu (.seq (run_clear _ _) hr)),pr.1,pr.2.2⟩

theorem computes_primrec {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) :
    Computes f := by
  induction h with
  | zero =>
    intro _ k _
    exact ⟨clear k,fun v => ⟨_,run_clear k v,put_same _ _ _,fun _ h => put_other _ h.ne _⟩⟩
  | get i =>
    intro a k ha
    exact ⟨copy (a i) k,fun v => by simpa [read] using run_copy (ha i) v⟩
  | succ =>
    intro a k ha
    refine ⟨copy (a 0) k ;;ₘ inc k,fun v => ?_⟩
    obtain ⟨w,hw,hk,he⟩ := run_copy (ha 0) v
    refine ⟨_,.seq hw (.inc _ _),by simp [read,hk],fun j hj => ?_⟩
    rw [put_other _ hj.ne,he j hj]
  | comp g _ _ hf hg => exact hf.comp hg
  | @prec n f g _ _ hf hg =>
    have eq : (fun v : List.Vector ℕ (n+1) => Nat.rec (motive := fun _ => ℕ)
        (f v.tail) (fun j x => g (j ::ᵥ x ::ᵥ v.tail)) v.head) =
        fun v => recurse f g v.tail v.head := by
      funext v
      induction v.head with
      | zero => rfl
      | succ j ih => exact congrArg (fun x => g (j ::ᵥ x ::ᵥ v.tail)) ih
    rw [eq]
    exact hf.prec hg

end StrictStability.Queue.Counter
