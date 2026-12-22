module

public import StrictStability.PhaseRows
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

/-! The graph uses one coordinate for each possible label, besides the
reference coordinate. Its guards depend only on signs in a bounded window. -/

@[expose] public section
namespace StrictStability.Simulation
open Phase Paperfolding Queue

variable {D S Γ : Type}
abbrev Col (D : Type) := Option D
abbrev Row (D : Type) := Col D → Bool
abbrev ArraySign (D : Type) := Fin 32 → Row D
abbrev Target (D : Type) := (Bool × Fin 32 × Col D) ⊕ Bool

def Reads (v : Row D) (a : D) : Prop :=
  ∀ i : D, (v none ^^ v (some i)) = true ↔ a = i

theorem Reads.unique {v : Row D} {a b : D} (ha : Reads v a) (hb : Reads v b) : a = b :=
  (ha b).mp ((hb b).mpr rfl)

theorem reads_twist (v : Row D) (a : D) (s : Bool) :
    Reads (fun i => v i ^^ s) a ↔ Reads v a := by
  have e (p q : Bool) : ((p ^^ s) ^^ (q ^^ s)) = (p ^^ q) := by
    cases p <;> cases q <;> cases s <;> decide
  simp only [Reads,e]

def ref (Y : ArraySign D) (i : ℤ) := Y ⟨i.toNat%32, Nat.mod_lt _ (by decide)⟩ none

theorem ref_fin (Y : ArraySign D) (i : Fin 32) : ref Y i.val = Y i none := by
  simp [ref, Nat.mod_eq_of_lt i.isLt]

theorem matches_iff {Y : ArraySign D} {x : ℤ → Bool}
    (h : ∀ i : Fin 32, Y i none = x i.val) (a : ℤ) : Matches (ref Y) a ↔ Matches x a := by
  have same (i : ℤ) (hi : 0 ≤ i) (hi' : i < 32) : ref Y i = x i := by
    simpa [Int.toNat_of_nonneg hi] using
      (ref_fin Y ⟨i.toNat, by omega⟩).trans (h ⟨i.toNat, by omega⟩)
  unfold Matches
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hi' =>
      by rw [same i hi hi']

theorem active_of_matches {x : ℤ → Bool} {a : ℤ} (h : Matches x a) : ¬ Skip x 32 := by
  obtain ⟨b,y,hy,eq⟩ := h
  intro skip
  apply folded_active (ofInt_iff.mpr hy) (n := 32) (by decide)
  intro i lo hi
  rw [← eq _ (by omega) (by omega), ← eq _ lo (by omega)]
  exact skip _ lo hi

def AtLabel (Y : ArraySign D) (p : ℤ) (d : ℕ) (a : D) : Prop :=
  ∀ i : Fin 32, Depth (p+i.val) d → Reads (Y i) a

/-- One test for each matching phase of the reference window. A constant
or alternating reference window has no such phase. -/
def Inspect (T : Table D S Γ) (θ : D → Bool) (mark : Bool)
    (Y Z : ArraySign D) : Prop :=
  ∀ p : ℤ, Matches (ref Y) p → ∃ f a b c : D,
    Reads (Z 0) f ∧ AtLabel Y p 0 a ∧ AtLabel Y p 1 b ∧ AtLabel Y p 2 c ∧
      Check T f a b c ∧ (θ f = true ↔ mark = true)

abbrev View := Fin 8192 → Bool

def HasDepth (w : View) (k : ℕ) : Prop :=
  ∃ z : ℤ, ∃ b y, Fits z b y ∧ (∀ i : Fin 8192, w i = y i.val) ∧ Depth z k

theorem depth_iff {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    (n : ℤ) {k : ℕ} (hk : k ≤ 10) :
    HasDepth (fun i => x (n+i.val)) k ↔ Depth n k := by
  have hh : Fits n b (fun i => x (n+i)) := by simpa using hx.shift n
  constructor
  · rintro ⟨z,c,y,hy,he,hz⟩
    apply hz.transport
    apply (pow_dvd_pow (2:ℤ) (show k+1 ≤ 10+1 by omega)).trans
    apply phase_unique hh hy 10
    intro i lo hi
    have hi' : i < 8192 := by norm_num at hi; exact hi
    simpa [Int.toNat_of_nonneg lo] using he ⟨i.toNat,by omega⟩
  · exact fun h => ⟨_,_,_,hh,fun _ => rfl,h⟩

def Required (T : Table D S Γ) (d : Initial D) (w : View) (a : D) : Prop :=
  (HasDepth w 2 → a = d.first) ∧ (HasDepth w 4 → a = d.second) ∧
  (HasDepth w 6 → a = d.third) ∧ (HasDepth w 8 → a = d.fourth) ∧
  (HasDepth w 10 → T.H d.fourth a)

def Uniform (Y : ArraySign D) (a : D) : Prop :=
  (∀ i, Y i = Y 0) ∧ Reads (Y 0) a

def array (v : Target D → Bool) (t : Bool) : ArraySign D := fun c i => v (.inl (t,c,i))
def aux (v : Target D → Bool) := v (.inr false) ^^ v (.inr true)

structure Tests (T : Table D S Γ) (d : Initial D) (θ : D → Bool) (m : Bool)
    (w : View) (v : Target D → Bool) : Prop where
  compare : ∀ c i, w 0 = (array v false c i ^^ array v true c i) ∨ w 0 = aux v
  identify : w 0 ≠ aux v → ∃ a, Required T d w a ∧ ∀ t, Uniform (array v t) a
  inspect : ∀ t, Inspect T θ m (array v t) (array v (!t))

def Solution (T : Table D S Γ) (d : Initial D) (θ : D → Bool) (N : ℕ) : Prop :=
  ∃ a, T.Labeling d a ∧ ∀ l : ℕ, 1 ≤ l → (θ (a l) = true ↔ N ≤ l)

def speed : Target D → ℤ
  | .inl (_,c,_) => (c.val:ℤ)+1
  | .inr _ => 1

def sum (G : Integrated) (h : ℤ) (n : ℕ) : Target D → ℤ
  | .inl (false,_,_) => G.R n
  | .inl (true,_,_) => G.T h n
  | .inr false => G.U h n
  | .inr true => G.V h n

def observed (F : Target D → Phase.Track) (G : Integrated) (h : ℤ) (n : ℕ) (t : Target D) :=
  (F t).atTime n (sum G h n t)

def base (G : Integrated) (h : ℤ) (n : ℕ) (t : Bool) := if t then G.T h n else G.R n

theorem base_eq (G : Integrated) (h : ℤ) (n : ℕ) (t : Bool) (c : Fin 32) (i : Col D) :
    sum G h n (.inl (t,c,i)) = base G h n t := by cases t <;> rfl

def Valid (F : Target D → Phase.Track) := ∀ t, (F t).linear = speed t ∧ Centered (F t).phase

def argument (z : ℤ) (n : ℕ) (c : Fin 32) := z+16*n*((c.val:ℤ)+1)

theorem observed_eq {F : Target D → Phase.Track} (hf : Valid F) (G : Integrated)
    (h : ℤ) (n : ℕ) (t : Bool) (c : Fin 32) (i : Col D) :
    array (observed F G h n) t c i =
      (F (.inl (t,c,i))).word (argument (base G h n t) n c) := by
  unfold array observed Phase.Track.atTime
  rw [(hf _).1, base_eq]
  simp only [speed, argument]
  congr 1
  ring

end StrictStability.Simulation
