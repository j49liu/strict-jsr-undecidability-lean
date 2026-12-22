module

public import StrictStability.PhaseGrid

/-! Recovery of physical depths from the finite block of reference signs. -/

@[expose] public section
namespace StrictStability.Phase
open Paperfolding

def Matches (y : ℤ → Bool) (a : ℤ) : Prop :=
  ∃ b v, Fits a b v ∧ ∀ i : ℤ, 0 ≤ i → i < 32 → y i = v i

theorem matches_factor {y : ℤ → Bool} : (∃ a, Matches y a) ↔ Factor (segment y 0 32) := by
  constructor
  · rintro ⟨a,b,v,hv,h⟩
    refine ⟨a,b,v,hv,?_⟩
    rw [segment_length]
    unfold segment
    apply congrArg List.ofFn
    funext i
    simp only [zero_add]
    exact (h i (by omega) (by omega)).symm
  · rintro ⟨a,b,v,hv,h⟩
    rw [segment_length] at h
    refine ⟨a,b,v,hv,fun i hi hi' => ?_⟩
    have e := List.ofFn_injective h
    simpa [Int.toNat_of_nonneg hi] using (congrFun e ⟨i.toNat,by omega⟩).symm

/-- Every integer-phase decoding agrees with the first three bits of the
actual two-adic phase. -/
theorem matches_phase {y : ℤ → Bool} {q : Phase2} {b : Directive} (hy : Fits2 q b y)
    {a : ℤ} (match' : Matches y a) : (2:ℤ)^3 ∣ q.rep 3-a := by
  classical
  obtain ⟨z,hz⟩ := q.represent 32
  have close : (2:ℤ)^3 ∣ q.rep 3-z := by
    let i := (2-z)%4
    have hi : 0 ≤ i ∧ i < 32 ∧ (z+i)%4 = 2 := by dsimp [i]; omega
    exact ((hz i hi.1 (by omega) 1 (by norm_num; omega)).resolve_left (by omega)).2
  let v := fun i : ℤ => decide (∃ (k : ℕ) (t : ℤ),
    z+i = 2^k*t ∧ t%2 ≠ 0 ∧ (b k ^^ chi t) = true)
  have hv : Fits z b v := by
    intro i k t he ht
    apply Bool.eq_iff_iff.mpr
    unfold v
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨l,s,hs,ho,f⟩
      obtain ⟨rfl,rfl⟩ := unique_depth ht ho (he.symm.trans hs)
      exact f
    · exact fun f => ⟨k,t,he,ht,f⟩
  let w := fun i : ℤ => if 0 ≤ i ∧ i < 32 then y i else v i
  have hw : Fits z b w := by
    intro i k t he ht
    unfold w
    split
    · next hi =>
      have nz : z+i ≠ 0 := by rw [he]; exact mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)
      have hd := ((hz i hi.1 (by omega) k ⟨t,he⟩).resolve_left nz).2
      apply hy _ _ _ _ ht
      rw [← he, show q.rep (k+2)+i-(z+i) = q.rep (k+2)-z by ring]
      exact hd
    · exact hv _ _ _ he ht
  obtain ⟨c,u,hu,eq⟩ := match'
  have other : (2:ℤ)^3 ∣ z-a := by
    apply phase_unique hw hu 2
    intro i hi hi'
    have bound : i < 32 := by norm_num at hi'; omega
    simp [w,hi,bound,eq i hi bound]
  simpa using Int.dvd_add close other

theorem Depth.transport {z w : ℤ} {k : ℕ} (h : Depth z k)
    (eq : (2:ℤ)^(k+1) ∣ w-z) : Depth w k := by
  obtain ⟨a,ha⟩ := eq
  rw [show w = z + 2^(k+1)*a by rw [← ha]; ring]
  exact h.shift (by omega) a

theorem matched_depth {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    {u : ℤ} (hu : u%2 ≠ 0) {z a : ℤ} {j : ℕ}
    (match' : Matches (grid x (2^j*z) j u) a) (i : ℤ) {d : ℕ} (low : d ≤ 2)
    (h : Depth (a+i) d) : Depth (2^j*z + 2^j*u*i) (j+d) := by
  obtain ⟨q,hq⟩ := phase_division hu z
  have close := matches_phase (grid_fold hx hu hq j) match'
  have diff : (2:ℤ)^3 ∣ z+u*i-u*(a+i) := by
    convert Int.dvd_add (hq 3) (dvd_mul_of_dvd_right close u) using 1
    ring
  have base : Depth (u*(a+i)) d :=
    by simpa using (show Depth u 0 from ⟨u, by simp, hu⟩).mul h
  have inner := base.transport ((pow_dvd_pow 2 (by omega : d+1 ≤ 3)).trans diff)
  rw [mul_assoc, ← mul_add]
  exact (show Depth (2^j) j from ⟨1, by simp, by decide⟩).mul inner

/-- Row zero of the finite reference block corresponds to physical row one. -/
def rows (x : ℤ → Bool) (z : ℤ) (t : ℕ) (i : ℤ) := x (z + 16*t*(i+1))

theorem rows_grid (x : ℤ → Bool) (z : ℤ) (k u : ℕ) :
    rows x z (sampleTime k u) =
      grid x (z+2^(2*(k+1)+3)*u) (2*(k+1)+3) u := by
  funext i
  unfold rows grid
  rw [stride]
  congr 1
  ring

theorem rows_active {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    (z : ℤ) (k u : ℕ) (hu : u%2 = 1) :
    ¬ Skip (rows x z (sampleTime k u)) 32 ↔ (2:ℤ)^(2*(k+1)+3) ∣ z := by
  rw [rows_grid, grid_active hx (by omega) (by decide), Int.dvd_add_left (dvd_mul_right _ _)]

/-- At every activation the block is a paperfolding factor. Every admissible
decoding of the block selects the same physical depths for the three labels. -/
theorem rows_decode {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    {z : ℤ} {k u : ℕ} (hu : u%2 = 1) (active : ¬ Skip (rows x z (sampleTime k u)) 32) :
    Factor (segment (rows x z (sampleTime k u)) 0 32) ∧
    ∀ a : ℤ, Matches (rows x z (sampleTime k u)) a →
      ∀ i : ℤ, ∀ d : ℕ, d ≤ 2 → Depth (a+i) d →
        Depth (z + 16*(sampleTime k u : ℤ)*(i+1)) (2*(k+1)+3+d) := by
  have odd : (u:ℤ)%2 ≠ 0 := by omega
  have hd := (rows_active hx z k u hu).mp active
  obtain ⟨v,hv⟩ := Int.dvd_add hd (dvd_mul_right _ (u:ℤ))
  rw [rows_grid,hv]
  constructor
  · obtain ⟨q,hq⟩ := phase_division odd v
    exact (grid_fold hx odd hq _).factor 32
  · intro a ma i d low atDepth
    rw [stride, mul_add, mul_one,
      show z + (2^(2*(k+1)+3)*(u:ℤ)*i + 2^(2*(k+1)+3)*u) =
        z+2^(2*(k+1)+3)*u + 2^(2*(k+1)+3)*u*i by ring, hv]
    exact matched_depth hx odd ma i low atDepth

theorem canonical_match {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x) (k : ℕ) :
    Matches (rows x 0 (sampleTime k 1)) 1 := by
  refine ⟨fun d => b (2*(k+1)+3+d), _, ?_, fun _ _ _ => rfl⟩
  intro i d t he odd
  apply hx _ _ _ _ odd
  simp only [stride, Nat.cast_one, mul_one, zero_add, pow_add _ (2*(k+1)+3) d,
    ← he, mul_assoc, add_comm (1:ℤ) i]

theorem low_position (a : ℤ) (d : ℕ) (low : d ≤ 2) :
    ∃ i : ℤ, 0 ≤ i ∧ i < 32 ∧ Depth (a+i) d := by
  have pos : 0 < (2:ℤ)^(d+1) := by positivity
  have bound : (2:ℤ)^(d+1) ≤ 32 := by
    have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd with rfl | rfl | rfl <;> decide
  let i := (2^d-a)%(2^(d+1))
  refine ⟨i,Int.emod_nonneg _ (ne_of_gt pos),lt_of_lt_of_le (Int.emod_lt_of_pos _ pos) bound,?_⟩
  apply (show Depth (2^d) d from ⟨1,by simp,by decide⟩).transport
  refine ⟨-((2^d-a)/2^(d+1)),?_⟩
  have e := Int.emod_add_mul_ediv (2^d-a) (2^(d+1))
  dsimp [i]
  rw [mul_neg]
  omega

end StrictStability.Phase
