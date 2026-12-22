module

public import StrictStability.FoldingIdentity

/-! The symmetric square on two-dimensional complex matrices. The
characteristic determinant factors into that of the ordinary square
and the remaining determinant eigenvalue. -/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Square
open Matrix Identity
open scoped Matrix.Norms.Operator NNReal ENNReal

abbrev Triple (K : Type) := Matrix (Fin 3) (Fin 3) K

/-- The entries are the two diagonal coordinates followed by the common
off-diagonal coordinate in the action Y ↦ M Y Mᵀ. -/
def sym (M : Mat) : Triple ℂ :=
  !![M 0 0^2, M 0 1^2, 2*M 0 0*M 0 1;
     M 1 0^2, M 1 1^2, 2*M 1 0*M 1 1;
     M 0 0*M 1 0, M 0 1*M 1 1, M 0 0*M 1 1 + M 0 1*M 1 0]

theorem sym_one : sym 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym,one_apply]

theorem sym_mul (M N : Mat) : sym (M*N) = sym M * sym N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym,mul_apply,Fin.sum_univ_succ] <;> ring

theorem det_sym (M : Mat) (z : ℂ) :
    (z • (1 : Triple ℂ) - sym M).det =
      (z - M.det) * (z • (1 : Mat) - M^2).det := by
  simp [sym,Matrix.det_fin_three,Matrix.det_fin_two,one_apply,pow_two,
    mul_apply,Fin.sum_univ_two]
  ring

theorem mem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ M ↔ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
  simp [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
    Algebra.algebraMap_eq_smul_one]

theorem sym_spectrum (M : Mat) (z : ℂ) :
    z ∈ spectrum ℂ (sym M) ↔ z = M.det ∨ z ∈ spectrum ℂ (M^2) := by
  rw [mem,mem,det_sym,mul_eq_zero,sub_eq_zero]

theorem complement (M : Mat) {z : ℂ} (h : z ∈ spectrum ℂ M) :
    ∃ w ∈ spectrum ℂ M, M.det = z*w := by
  refine ⟨M 0 0+M 1 1-z,?_⟩
  rw [mem] at h ⊢
  simp [Matrix.det_fin_two,one_apply] at h ⊢
  constructor <;> linear_combination h

theorem bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (h : z ∈ spectrum ℂ M) :
    (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂_of_le z h le_rfl

theorem det_bound (M : Mat) : (‖M.det‖₊ : ℝ≥0∞) ≤ (spectralRadius ℂ M)^2 := by
  obtain ⟨z,hz⟩ := spectrum.nonempty M
  obtain ⟨w,hw,e⟩ := complement M hz
  rw [e,nnnorm_mul,ENNReal.coe_mul,pow_two]
  exact mul_le_mul' (bound M z hz) (bound M w hw)

theorem sym_radius (M : Mat) : spectralRadius ℂ (sym M) = (spectralRadius ℂ M)^2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z,hz,eq⟩ := spectrum.exists_nnnorm_eq_spectralRadius (sym M)
    rw [← eq]
    rcases (sym_spectrum M z).mp hz with e | e
    · rw [e]; exact det_bound M
    · rw [← radius_pow]
      exact bound _ _ e
  · rw [← radius_pow]
    obtain ⟨z,hz,eq⟩ := spectrum.exists_nnnorm_eq_spectralRadius (M^2)
    rw [← eq]
    exact bound _ _ ((sym_spectrum M z).mpr (Or.inr hz))

end StrictStability.Folding.Square
