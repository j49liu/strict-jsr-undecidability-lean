module

public import StrictStability.CounterMarked

/-! Lemma 3.1 with an explicit primitive recursive map to finite lists.
Each label has one fixed finite coordinate and a natural coordinate that
increases by one until it reaches the input threshold. The child relation
checks the required bit of the parent. No external bit sequence is needed. -/

@[expose] public section
noncomputable section
namespace StrictStability.Queue
namespace FiniteTables
open Nat.Partrec (Code)
open Primrec

variable {m : ℕ}

/-- The second component is always at most the input threshold on the
finite alphabet. -/
abbrev Name (m : ℕ) := Fin m × ℕ
abbrev Four (m : ℕ) := Name m × Name m × Name m × Name m
abbrev Pair (m : ℕ) := Name m × Name m
abbrev Triple (m : ℕ) := Name m × Name m × Name m
abbrev Description (m : ℕ) :=
  List (Name m) × Four m × List (Pair m) × List (Triple m)

def H (s : Description m) (x y : Name m) : Prop := (x,y) ∈ s.2.2.1
def C (s : Description m) (x y z : Name m) : Prop := (x,y,z) ∈ s.2.2.2

def WellFormed (s : Description m) : Prop :=
  let (a,b,c,d) := s.2.1
  s.1 ≠ [] ∧ a ∈ s.1 ∧ b ∈ s.1 ∧ c ∈ s.1 ∧ d ∈ s.1 ∧
  H s a b ∧ H s b c ∧ H s c d ∧
  (∀ x y, H s x y → x ∈ s.1 ∧ y ∈ s.1) ∧
  (∀ x y z, C s x y z → x ∈ s.1 ∧ y ∈ s.1 ∧ z ∈ s.1)

def Solvable (s : Description m) : Prop :=
  ∃ a : ℕ → Name m, (a 1,a 2,a 3,a 4) = s.2.1 ∧
    ∀ l : ℕ, 1 ≤ l → a l ∈ s.1 ∧ H s (a l) (a (l+1)) ∧ C s (a l) (a (2*l+3)) (a (2*l+4))

section Effectivity

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem cartesian {f : α → List β} {g : α → List γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => (f x).product (g x)) := by
  unfold List.product
  apply list_flatMap hf
  apply Primrec₂.mk
  apply list_map (hg.comp fst)
  exact Primrec₂.mk ((snd.comp fst).pair snd)

open Classical in
def collect (l : List β) (p : β → Prop) : List β :=
  l.flatMap fun y => if p y then [y] else []

omit [Primcodable β] in
theorem mem_collect (l : List β) (p : β → Prop) (y : β) :
    y ∈ collect l p ↔ y ∈ l ∧ p y := by
  classical
  simp only [collect,List.mem_flatMap]
  constructor
  · rintro ⟨z,hz,h⟩
    split at h
    · next hp =>
      obtain rfl := List.mem_singleton.mp h
      exact ⟨hz,hp⟩
    · contradiction
  · rintro ⟨hy,hp⟩
    exact ⟨_,hy,by simp [hp]⟩

theorem collect_primrec {f : α → List β} {p : α → β → Prop}
    (hf : Primrec f) (hp : PrimrecPred (fun z : α × β => p z.1 z.2)) :
    Primrec (fun x => collect (f x) (p x)) := by
  classical
  unfold collect
  apply list_flatMap hf
  apply Primrec₂.mk
  exact Primrec.ite hp (list_cons.comp snd (const [])) (const [])

theorem finite_pred [Finite β] (p : β → Prop) : PrimrecPred p := by
  classical
  exact ⟨inferInstance,dom_finite _⟩

end Effectivity

def limit (c : Code) : ℕ := Encodable.encode c + 8

theorem limit_primrec : Primrec limit := nat_add.comp Primrec.encode (const 8)

def alphabet (m : ℕ) (c : Code) : List (Name m) :=
  (List.finRange m).product (List.range (limit c+1))

theorem alphabet_primrec (m : ℕ) : Primrec (alphabet m) :=
  cartesian (const _) (list_range.comp (nat_add.comp limit_primrec (const 1)))

theorem mem_alphabet (c : Code) (v : Name m) :
    v ∈ alphabet m c ↔ v.2 ≤ limit c := by
  rcases v with ⟨i,j⟩
  simp [alphabet]

variable {D S Γ : Type} (T : Table D S Γ) (d : Initial D) (θ : D → Bool) (e : D ≃ Fin m)

def first : Four m := ((e d.first,1),(e d.second,2),(e d.third,3),(e d.fourth,4))

def adjacent (c : Code) (p : Pair m) : Prop :=
  T.H (e.symm p.1.1) (e.symm p.2.1) ∧ p.2.2 = min (p.1.2+1) (limit c)

def child (c : Code) (p : Triple m) : Prop :=
  T.C (e.symm p.1.1) (e.symm p.2.1.1) (e.symm p.2.2.1) ∧
    θ (e.symm p.1.1) = decide (limit c ≤ p.1.2)

def compile (c : Code) : Description m :=
  let L := alphabet m c
  (L,first d e,collect (L.product L) (adjacent T e c),
    collect (L.product (L.product L)) (child T θ e c))

theorem adjacent_primrec : PrimrecPred (fun z : Code × Pair m => adjacent T e z.1 z.2) := by
  have h := finite_pred (fun p : Fin m × Fin m => T.H (e.symm p.1) (e.symm p.2))
  apply PrimrecPred.and
  · exact h.comp ((fst.comp (fst.comp snd)).pair (fst.comp (snd.comp snd)))
  · exact Primrec.eq.comp (snd.comp (snd.comp snd))
      (nat_min.comp (nat_add.comp (snd.comp (fst.comp snd)) (const 1)) (limit_primrec.comp fst))

theorem child_primrec : PrimrecPred (fun z : Code × Triple m => child T θ e z.1 z.2) := by
  have h := finite_pred (fun p : Fin m × Fin m × Fin m =>
    T.C (e.symm p.1) (e.symm p.2.1) (e.symm p.2.2))
  apply PrimrecPred.and
  · exact h.comp ((fst.comp (fst.comp snd)).pair
      ((fst.comp (fst.comp (snd.comp snd))).pair (fst.comp (snd.comp (snd.comp snd)))))
  · exact Primrec.eq.comp ((dom_finite (fun i => θ (e.symm i))).comp (fst.comp (fst.comp snd)))
      (nat_le.comp (limit_primrec.comp fst) (snd.comp (fst.comp snd))).decide

theorem compile_primrec : Primrec (compile T d θ e) := by
  have L := alphabet_primrec m
  exact L.pair ((const _).pair ((collect_primrec (cartesian L L) (adjacent_primrec T e)).pair
    (collect_primrec (cartesian L (cartesian L L)) (child_primrec T θ e))))

theorem h_iff (c : Code) (x y : Name m) :
    H (compile T d θ e c) x y ↔ (x ∈ alphabet m c ∧ y ∈ alphabet m c) ∧
      T.H (e.symm x.1) (e.symm y.1) ∧ y.2 = min (x.2+1) (limit c) := by
  simp [H,compile,mem_collect,adjacent]

theorem c_iff (c : Code) (x y z : Name m) :
    C (compile T d θ e c) x y z ↔
      (x ∈ alphabet m c ∧ y ∈ alphabet m c ∧ z ∈ alphabet m c) ∧
      T.C (e.symm x.1) (e.symm y.1) (e.symm z.1) ∧
        θ (e.symm x.1) = decide (limit c ≤ x.2) := by
  simp [C,compile,mem_collect,child]

theorem well_formed (ready : T.Ready d) (c : Code) : WellFormed (compile T d θ e c) := by
  have big : 4 ≤ limit c := by unfold limit; omega
  have f (a : D) (i : ℕ) (hi : i ≤ 4) : (e a,i) ∈ alphabet m c :=
    (mem_alphabet c _).mpr (hi.trans big)
  have f₁ := f d.first 1 (by decide)
  have f₂ := f d.second 2 (by decide)
  have f₃ := f d.third 3 (by decide)
  have f₄ := f d.fourth 4 (by decide)
  refine ⟨List.ne_nil_of_mem f₁,f₁,f₂,f₃,f₄,
    (h_iff T d θ e c _ _).mpr ⟨⟨f₁,f₂⟩,?_,?_⟩,
    (h_iff T d θ e c _ _).mpr ⟨⟨f₂,f₃⟩,?_,?_⟩,
    (h_iff T d θ e c _ _).mpr ⟨⟨f₃,f₄⟩,?_,?_⟩,
    fun _ _ h => ((h_iff T d θ e c _ _).mp h).1,
    fun _ _ _ h => ((c_iff T d θ e c _ _ _).mp h).1⟩
  · simpa [compile,first] using ready.1
  · dsimp [compile,first]; omega
  · simpa [compile,first] using ready.2.1
  · dsimp [compile,first]; omega
  · simpa [compile,first] using ready.2.2
  · dsimp [compile,first]; omega

theorem solvable_iff (c : Code) :
    Solvable (compile T d θ e c) ↔
    (∃ a, T.Labeling d a ∧ ∀ l : ℕ, 1 ≤ l → (θ (a l) = true ↔ limit c ≤ l)) := by
  have big : 4 ≤ limit c := by unfold limit; omega
  constructor
  · rintro ⟨u,hinit,h⟩
    simp only [compile,first,Prod.mk.injEq] at hinit
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hinit
    have hs (l : ℕ) (hl : 1 ≤ l) := ((h_iff T d θ e c _ _).mp (h l hl).2.1).2
    have cs (l : ℕ) (hl : 1 ≤ l) := ((c_iff T d θ e c _ _ _).mp (h l hl).2.2).2
    have tag (l : ℕ) (hl : 1 ≤ l) : (u l).2 = min l (limit c) := by
      induction l with
      | zero => omega
      | succ i ih =>
        by_cases hi : i = 0
        · subst i
          rw [h₁]
          dsimp
          omega
        · rw [(hs i (by omega)).2, ih (by omega)]
          omega
    refine ⟨fun l => e.symm (u l).1, ⟨?_,?_,?_,?_,fun l hl => (hs l hl).1,
      fun l hl => (cs l hl).1⟩, fun l hl => ?_⟩
    · simp [h₁]
    · simp [h₂]
    · simp [h₃]
    · simp [h₄]
    · rw [(cs l hl).2,decide_eq_true_eq,tag l hl]
      omega
  · rintro ⟨a,ha,hbit⟩
    let u (l : ℕ) : Name m := (e (a l),min l (limit c))
    have allowed (l : ℕ) : u l ∈ alphabet m c := (mem_alphabet c _).mpr (min_le_right _ _)
    refine ⟨u,?_,fun l hl => ⟨allowed l,
      (h_iff T d θ e c _ _).mpr ⟨⟨allowed _,allowed _⟩,?_,?_⟩,
      (c_iff T d θ e c _ _ _).mpr ⟨⟨allowed _,allowed _,allowed _⟩,?_,?_⟩⟩⟩
    · simp [compile,first,u,ha.first,ha.second,ha.third,ha.fourth,
        min_eq_left (show 1 ≤ limit c by omega),min_eq_left (show 2 ≤ limit c by omega),
        min_eq_left (show 3 ≤ limit c by omega),min_eq_left big]
    · simpa [u] using ha.horizontal l hl
    · dsimp [u]; omega
    · simpa [u] using ha.children l hl
    · rw [Bool.eq_iff_iff,decide_eq_true_eq]
      simp [u,hbit l hl]

end FiniteTables

open FiniteTables

/-- The ordinary unmarked finite labeling problem of Lemma 3.1, with
partial recursive codes as the input model. -/
theorem finite_tables : ∃ (m : ℕ), 0 < m ∧
    ∃ f : Nat.Partrec.Code → Description m, Primrec f ∧
      ∀ c, WellFormed (f c) ∧ (Solvable (f c) ↔ ¬ StrictStability.Halts c) := by
  classical
  obtain ⟨D,S,Γ,_,_,_,T,d,θ,ready,machine⟩ := universal
  have : Nonempty D := ⟨d.first⟩
  let e := Fintype.equivFin D
  exact ⟨_,Fintype.card_pos,compile T d θ e,compile_primrec T d θ e,
    fun c => ⟨well_formed T d θ e ready c,(solvable_iff T d θ e c).trans (machine c)⟩⟩

end StrictStability.Queue
