module

public import StrictStability.FoldingSquareMatrix

/-! A common change of coordinates identifies both signs of the polynomial
factor with the symmetric square, and therefore works on every product. -/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Square
open Matrix Identity
open scoped Matrix.Norms.Operator

def changeBasis (r t a x : ℂ) : Triple ℂ :=
  !![1,r*t,0; 1,-(r*t),0; 0,0,a*t/x]

theorem start_inverse : start ℂ * finish (1/2) (1/8) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [start,finish,mul_apply,Fin.sum_univ_succ,one_apply]

theorem start_unit : IsUnit (start ℂ) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  norm_num [start,Matrix.det_fin_three]

theorem basis_unit {r t a x : ℂ} (hr : r ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) :
    IsUnit (changeBasis r t a x) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have hd : (changeBasis r t a x).det = -2 * r * t * (a*t/x) := by
    simp [changeBasis,Matrix.det_fin_three]
    ring
  rw [hd]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr) ht)
    (div_ne_zero (mul_ne_zero ha ht) hx)

set_option maxHeartbeats 800000 in
theorem action (r t a x : ℂ) (hx : x ≠ 0) (b : Bool) :
    sym (Data.M ⟨r+t,r-t,a⟩ b) * changeBasis r t a x =
    changeBasis r t a x * body (sign b) x (r^2) (t^2) (a^2) (a^2/x) ((r+t)*(r-t)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases b <;>
    simp [sym,Data.M,Data.B,Identity.J,changeBasis,body,sign,mul_apply,Fin.sum_univ_succ] <;>
    field_simp <;> ring

def r (d : Data) := (d.p+d.q)/2
def t (d : Data) := (d.p-d.q)/2
def weight (half : Bool) : ℂ := if half then 1/2 else 1

theorem parameters {half : Bool} {z : ℂ} {d : Data} (hd : Parameters half z d) :
    d.p^2+d.q^2 = 1 ∧ d.p*d.q = (1-weight half)*z ∧ d.a^2 = weight half*z := by
  cases half
  · obtain ⟨hp,hq,ha⟩ := hd
    simp [hp,hq,ha,weight]
  · obtain ⟨hs,hg,ha⟩ := hd
    refine ⟨hs,?_,?_⟩
    · unfold weight; simp only [ite_true]; linear_combination hg/2
    · unfold weight; simp only [ite_true]; linear_combination ha/2

variable {half : Bool} {m : ℕ} {ω x : ℂ} {d : Data}

theorem middle_eq (hm : 0 < m) (hx : x ≠ 0)
    (hd : Parameters half (x^(2*m)*ω) d) (b : Bool) :
    middle m (sign b) (weight half) (1/4) ω x =
    body (sign b) x ((r d)^2) ((t d)^2) (d.a^2) (d.a^2/x) (d.p*d.q) := by
  obtain ⟨hs,hg,ha⟩ := parameters hd
  have hr : (1+2*(d.p*d.q))*(1/4) = r d ^ 2 := by
    unfold r
    linear_combination -hs/4
  have ht : (1-2*(d.p*d.q))*(1/4) = t d ^ 2 := by
    unfold t
    linear_combination -hs/4
  have hv : weight half * (x^(2*m-1)*ω) = d.a^2/x := by
    rw [eq_div_iff hx,ha]
    calc
      _ = weight half * (x^(2*m-1+1)*ω) := by rw [pow_succ]; ring
      _ = _ := by rw [show 2*m-1+1 = 2*m by omega]
  dsimp only [middle]
  rw [← hg,hr,ht,← ha,hv]

def basis (d : Data) (x : ℂ) := changeBasis (r d) (t d) d.a x * start ℂ

theorem basis_valid (hx : x ≠ 0) (hω : ω ≠ 0) (hz : ‖x^(2*m)*ω‖ < 1)
    (hd : Parameters half (x^(2*m)*ω) d) : IsUnit (basis d x) := by
  have ne : x^(2*m)*ω ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) hω
  have ha : d.a ≠ 0 := by
    intro e
    cases half <;> simp [Parameters,e,Ne.symm ne] at hd
  have diff : d.p^2 ≠ d.q^2 := by
    cases half
    · obtain ⟨hp,hq,_⟩ := hd
      simp [hp,hq]
    · exact Identity.distinct hz hd
  have prod : r d * t d ≠ 0 := by
    rw [show r d * t d = (d.p^2-d.q^2)/4 by unfold r t; ring]
    exact div_ne_zero (sub_ne_zero.mpr diff) (by norm_num)
  exact (basis_unit (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod) ha hx).mul start_unit

theorem letter (hm : 0 < m) (hx : x ≠ 0)
    (hd : Parameters half (x^(2*m)*ω) d) (b : Bool) :
    sym (d.M b) * basis d x = basis d x * matrix half m ω x b := by
  have step := action (r d) (t d) d.a x hx b
  have plus : r d + t d = d.p := by unfold r t; ring
  have minus : r d - t d = d.q := by unfold r t; ring
  rw [plus,minus,← middle_eq hm hx hd] at step
  change _ * (_ * start ℂ) = _ * (start ℂ) *
    (finish (1/2) (1/8) * middle m (sign b) (weight half) (1/4) ω x * start ℂ)
  rw [← mul_assoc,step,mul_assoc (changeBasis _ _ _ _) (start ℂ), ← mul_assoc (start ℂ),
    ← mul_assoc (start ℂ), start_inverse, one_mul,mul_assoc]

theorem product (hm : 0 < m) (hx : x ≠ 0)
    (hd : Parameters half (x^(2*m)*ω) d) (w : Signs) :
    sym (d.product w) * basis d x =
      basis d x * (w.map (matrix half m ω x)).prod := by
  induction w with
  | nil => simp [Data.product,sym_one]
  | cons b w ih =>
    rw [Data.product,sym_mul,List.map_cons,List.prod_cons,mul_assoc,ih,
      ← mul_assoc,letter hm hx hd,mul_assoc]

theorem matrix_radius (hm : 0 < m) (hx : x ≠ 0) (hω : ω ≠ 0)
    (hz : ‖x^(2*m)*ω‖ < 1) (hd : Parameters half (x^(2*m)*ω) d) (w : Signs) :
    spectralRadius ℂ (w.map (matrix half m ω x)).prod =
      spectralRadius ℂ (d.product w) ^ 2 := by
  obtain ⟨u,hu⟩ := basis_valid hx hω hz hd
  have he := product hm hx hd w
  rw [← hu] at he
  have hc := congrArg (fun M : Triple ℂ => M * (↑u⁻¹ : Triple ℂ)) he
  simp only [mul_assoc,Units.mul_inv,mul_one] at hc
  rw [← sym_radius,hc,← mul_assoc,spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital,spectrum.units_conjugate]

end StrictStability.Folding.Square
