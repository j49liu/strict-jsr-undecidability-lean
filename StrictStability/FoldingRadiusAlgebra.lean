module

public import StrictStability.FoldingRows
public import StrictStability.FoldingSquare

/-! Algebra of the dominant cyclic line for each two-dimensional factor. -/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Radius
open Matrix Identity Finset
open scoped Matrix.Norms.Operator NNReal ENNReal

def swap (d : Data) : Data := ⟨d.q,d.p,d.a⟩

theorem swap_mul (d : Data) (b : Bool) : (swap d).M b * Identity.J = Identity.J * d.M b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap,Data.M,Data.B,Identity.J,mul_apply,Fin.sum_univ_two]

theorem swap_product (d : Data) (w : Signs) :
    (swap d).product w * Identity.J = Identity.J * d.product w := by
  induction w with
  | nil => simp [Data.product]
  | cons b w ih => rw [Data.product,Data.product,mul_assoc,ih,←mul_assoc,swap_mul,mul_assoc]

theorem swap_radius (d : Data) (w : Signs) :
    spectralRadius ℂ ((swap d).product w) = spectralRadius ℂ (d.product w) := by
  have unit : IsUnit Identity.J := by
    simp [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two,Identity.J]
  obtain ⟨u,hu⟩ := unit
  have he := swap_product d w
  rw [← hu] at he
  have hc := congrArg (fun M : Mat => M * (↑u⁻¹ : Mat)) he
  simp only [mul_assoc,Units.mul_inv,mul_one] at hc
  rw [hc,← mul_assoc,spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital,spectrum.units_conjugate]

theorem select_branch (half : Bool) (z P : ℂ) (d : Data) (hd : Parameters half z d)
    (hP : P^2 = P - (1-(parameter half : ℂ))^2*z^2) :
    ∃ e : Data, e.p^2 = P ∧ e.a^2 = (parameter half : ℂ)*z ∧
      e.p*e.q = (1-(parameter half : ℂ))*z ∧
      ∀ w : Signs, spectralRadius ℂ (d.product w) = spectralRadius ℂ (e.product w) := by
  obtain ⟨hs,hg,ha⟩ := Square.parameters hd
  have coeff : Square.weight half = (parameter half : ℂ) := by
    cases half <;> norm_num [Square.weight,parameter]
  rw [coeff] at hg ha
  have prod : (d.p^2-P)*(d.q^2-P) = 0 := by
    calc
      _ = (d.p*d.q)^2 - P*(d.p^2+d.q^2)+P^2 := by ring
      _ = 0 := by rw [hs,hg,hP]; ring
  rcases mul_eq_zero.mp prod with h | h
  · exact ⟨d,sub_eq_zero.mp h,ha,hg,fun _ => rfl⟩
  · exact ⟨swap d,sub_eq_zero.mp h,ha,(mul_comm _ _).trans hg,
      fun w => (swap_radius d w).symm⟩

theorem eigenvalue (A : Mat) (eigen t : ℂ)
    (h : A *ᵥ ![1,t] = eigen • ![1,t]) : eigen ∈ spectrum ℂ A := by
  have a := congrFun h 0
  have b := congrFun h 1
  simp [mulVec,dotProduct,Fin.sum_univ_two] at a b
  rw [Square.mem]
  simp [Matrix.det_fin_two,one_apply]
  linear_combination -(eigen-A 1 1)*a - A 0 1*b

theorem roots (A : Mat) {x y : ℂ} (hx : x ∈ spectrum ℂ A) (hy : y ∈ spectrum ℂ A) :
    x = y ∨ x*y = A.det := by
  rw [Square.mem] at hx hy
  have eq : (x-y)*(A.det-x*y) = 0 := by
    simp [Matrix.det_fin_two,one_apply] at hx hy
    rw [Matrix.det_fin_two]
    linear_combination x*hy - y*hx
  exact (mul_eq_zero.mp eq).imp sub_eq_zero.mp (fun h => (sub_eq_zero.mp h).symm)

theorem dominant (A : Mat) (z : ℂ) (hz : z ∈ spectrum ℂ A)
    (hp : 0 < ‖z‖) (hs : ‖A.det‖ ≤ ‖z‖^2) :
    (spectralRadius ℂ A).toReal = ‖z‖ := by
  obtain ⟨w,hw,eq⟩ := spectrum.exists_nnnorm_eq_spectralRadius A
  rw [← eq,ENNReal.coe_toReal,coe_nnnorm]
  refine le_antisymm ?_ ?_
  · rcases roots A hz hw with h | h
    · rw [h]
    · rw [← h,norm_mul,pow_two] at hs
      exact le_of_mul_le_mul_left hs hp
  · have hle := Square.bound A z hz
    rw [← eq,ENNReal.coe_le_coe] at hle
    exact hle

theorem line_product (d : Data) (w : Cycle) (v : ℕ → Fin 2 → ℂ) (s : ℕ → ℂ)
    (step : ∀ i, d.M (w.u i) *ᵥ v (i+1) = s i • v i) (n : ℕ) :
    d.product (w.block 0 n) *ᵥ v n = (∏ i ∈ range n, s i) • v 0 := by
  induction n with
  | zero => simp [Cycle.block, Data.product]
  | succ n ih =>
    have last : w.block (0+n) 1 = [w.u n] := by simp [Cycle.block]
    rw [w.block_add,last,d.product_append,Data.product,Data.product,mul_one,
      ← mulVec_mulVec,step,mulVec_smul,ih,smul_smul,prod_range_succ,mul_comm]

theorem determinant (d : Data) {z : ℂ} (hd : d.p*d.q+d.a^2 = z)
    (w : Signs) : (d.product w).det = z^w.length := by
  induction w with
  | nil => simp [Data.product]
  | cons b w ih =>
    rw [Data.product, det_mul,ih,List.length_cons,pow_succ']
    cases b
    · rw [Identity.det_plus,hd]
    · rw [transpose_plus, det_transpose,Identity.det_plus,hd]

end StrictStability.Folding.Radius
