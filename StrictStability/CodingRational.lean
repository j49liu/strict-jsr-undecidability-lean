module

public import StrictStability.CodingAffine
public import StrictStability.CodingBasis
public import StrictStability.Graph

/-! Rationality of the elementary operations in the binary encoder. The
matrices are real throughout, so no sign restrictions are needed on the
intermediate coefficients. -/

@[expose] public section
noncomputable section
open scoped Kronecker
namespace StrictStability.Coding

variable {d e f : Type}

def RationalMatrix (A : Matrix d e ℝ) := ∀ i j, ∃ q : ℚ, A i j = (q : ℝ)

namespace RationalMatrix

theorem zero : RationalMatrix (0 : Matrix d e ℝ) := fun _ _ => ⟨0, by simp⟩

theorem one [DecidableEq d] : RationalMatrix (1 : Matrix d d ℝ) := by
  intro i j
  by_cases h : i = j
  · exact ⟨1, by rw [Matrix.one_apply, ite_eq_left h, Rat.cast_one]⟩
  exact ⟨0, by simp [h]⟩

theorem add {A B : Matrix d e ℝ} (ha : RationalMatrix A) (hb : RationalMatrix B) :
    RationalMatrix (A+B) := by
  intro i j
  obtain ⟨x,hx⟩ := ha i j
  obtain ⟨y,hy⟩ := hb i j
  exact ⟨x+y,by simp [hx,hy]⟩

theorem sub {A B : Matrix d e ℝ} (ha : RationalMatrix A) (hb : RationalMatrix B) :
    RationalMatrix (A-B) := by
  intro i j
  obtain ⟨x,hx⟩ := ha i j
  obtain ⟨y,hy⟩ := hb i j
  exact ⟨x-y,by simp [hx,hy]⟩

theorem mul [Fintype e] {A : Matrix d e ℝ} {B : Matrix e f ℝ}
    (ha : RationalMatrix A) (hb : RationalMatrix B) : RationalMatrix (A * B) := by
  intro i j
  choose x hx using fun k => ha i k
  choose y hy using fun k => hb k j
  exact ⟨∑ k, x k * y k, by simp [Matrix.mul_apply,hx,hy]⟩

theorem smul {A : Matrix d e ℝ} (ha : RationalMatrix A) (q : ℚ) :
    RationalMatrix ((q:ℝ) • A) := by
  intro i j
  obtain ⟨x,hx⟩ := ha i j
  exact ⟨q*x,by simp [hx]⟩

theorem pow [DecidableEq d] [Fintype d] {A : Matrix d d ℝ} (ha : RationalMatrix A) (n : ℕ) :
    RationalMatrix (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem diagonal [DecidableEq d] {v : d → ℝ} (h : ∀ i, ∃ q : ℚ, v i = q) :
    RationalMatrix (Matrix.diagonal v) := by
  intro i j
  by_cases he : i = j
  · subst j; simpa using h i
  exact ⟨0,by simp [he]⟩

theorem blocks {A : Matrix d d ℝ} {B : Matrix d e ℝ} {C : Matrix e d ℝ} {D : Matrix e e ℝ}
    (ha : RationalMatrix A) (hb : RationalMatrix B) (hc : RationalMatrix C)
    (hd : RationalMatrix D) : RationalMatrix (Matrix.fromBlocks A B C D) := by
  rintro (i|i) (j|j)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  exact hd _ _

theorem tensor {A : Matrix d d ℝ} {B : Matrix e e ℝ}
    (ha : RationalMatrix A) (hb : RationalMatrix B) : RationalMatrix (A ⊗ₖ B) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  obtain ⟨x,hx⟩ := ha i k
  obtain ⟨y,hy⟩ := hb j l
  exact ⟨x*y, by simp [hx,hy]⟩

theorem toNN {A : Matrix d d ℝ} (ha : RationalMatrix A) (hn : Entrywise A) : RationalNN A := by
  intro i j
  obtain ⟨x,hx⟩ := ha i j
  refine ⟨x,?_,hx⟩
  have h := hn i j
  rw [hx] at h
  exact_mod_cast h

end RationalMatrix

variable [Fintype d] [DecidableEq d]

def RationalUnit (U : (Matrix d d ℝ)ˣ) : Prop :=
  RationalMatrix (U : Matrix d d ℝ) ∧ RationalMatrix (↑U⁻¹ : Matrix d d ℝ)

theorem RationalUnit.inv {U : (Matrix d d ℝ)ˣ} (hu : RationalUnit U) :
    RationalUnit U⁻¹ := ⟨hu.2,by rw [inv_inv]; exact hu.1⟩

theorem RationalUnit.mul {U V : (Matrix d d ℝ)ˣ} (hu : RationalUnit U) (hv : RationalUnit V) :
    RationalUnit (U*V) := ⟨hu.1.mul hv.1, by rw [mul_inv_rev]; exact hv.2.mul hu.2⟩

theorem rational_basis (i : d) : RationalUnit (basis i) :=
  ⟨fun j k => (basis_rational i j k).1.imp (fun _ => Eq.symm),
   fun j k => (basis_rational i j k).2.imp (fun _ => Eq.symm)⟩

omit [Fintype d] in
theorem rational_scale (i : d) (q : ℚ) : RationalMatrix (scale i q) := by
  refine RationalMatrix.diagonal (fun j => ?_)
  by_cases h : j = i
  · exact ⟨1,by simp [h]⟩
  exact ⟨q,by simp [h]⟩

def RationalQuadratic (P : Quadratic d) : Prop :=
  RationalMatrix P.B₀ ∧ RationalMatrix P.B₁ ∧ RationalMatrix P.B₂

theorem rational_F {P : Quadratic d} (hP : RationalQuadratic P) (i : d) (u ω t : ℚ) :
    RationalMatrix (F P i u ω t) := by
  rw [F, ← Rat.cast_inv, ← Rat.cast_div]
  exact RationalMatrix.blocks ((hP.1.add (hP.2.1.smul _)).mul (rational_scale _ _))
    (hP.2.2.smul _) .zero .zero

omit [Fintype d] in
theorem rational_G (i : d) (u ω t : ℚ) : RationalMatrix (G i u ω t) := by
  rw [G, ← Rat.cast_mul]
  exact RationalMatrix.blocks (rational_scale _ _) .zero (.smul .one _) .zero

variable {m : ℕ} {P : Fin m → Quadratic d}

theorem rational_position (hp : ∀ a, RationalQuadratic (P a)) (i : d)
    (u ω v t : ℚ) (a : Fin m) (q : ℕ) :
    RationalMatrix (position P i u ω v t a q) := by
  unfold position
  split
  · exact rational_scale _ _
  split
  · rw [← Rat.cast_inv]
    exact ((rational_scale _ _).pow _).mul (rational_F (hp a) _ _ _ _)
  exact rational_G _ _ _ _

theorem rational_pair (hp : ∀ a, RationalQuadratic (P a)) (i : d)
    (u ω v γ t : ℚ) {U : (Matrix (State m × (d ⊕ d)) (State m × (d ⊕ d)) ℝ)ˣ}
    (hU : RationalUnit U) (b : Bool) :
    RationalMatrix (pair P i u ω v (basis (Sum.inl i)) γ U t b) := by
  have hs := rational_basis (Sum.inl i : d ⊕ d)
  have hw (x : State m) : RationalMatrix
      (weight (inner P i u ω v (basis (Sum.inl i)) t) (filler (d ⊕ d) γ) x) := by
    unfold weight
    split
    · exact (hs.1.mul (rational_position hp i u ω v t _ _)).mul hs.2
    intro _ _
    exact ⟨(1-γ) / Fintype.card (d ⊕ d), by simp [filler]⟩
  apply RationalMatrix.mul _ hU.2
  apply RationalMatrix.mul hU.1
  intro p q
  simp only [binary, decoder, Matrix.of_apply]
  split
  · exact hw _ _ _
  exact ⟨0,by simp⟩

end StrictStability.Coding
