module

public import StrictStability.FoldingRecurrence

/-!
# Bounds on the scalar recursion

The branch of P near one is regular on the closed disk of radius
one hundredth. For this branch the scalar recursion maps the disk
of radius two into itself and contracts by at most eight times |z|.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Recurrence

def principal (half : Bool) (z : ℂ) :=
  if half then (1 + Complex.sqrt (1-z^2))/2 else (1:ℂ)

theorem principal_zero (half : Bool) : principal half 0 = 1 := by
  cases half <;> norm_num [principal]

theorem sqrt_sq (u : ℂ) : u.sqrt ^ 2 = u := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

theorem principal_eq (half : Bool) (z : ℂ) :
    principal half z ^ 2 = principal half z - (1-(parameter half : ℂ))^2*z^2 := by
  cases half <;> norm_num [principal, parameter]
  linear_combination (sqrt_sq (1-z^2)) / 4

theorem principal_bound (half : Bool) (z : ℂ) (hz : z ∈ disk) :
    ‖principal half z - 1‖ ≤ 1/100 := by
  cases half with
  | false => norm_num [principal]
  | true =>
    let b := Complex.sqrt (1-z^2)
    have hb : 0 ≤ b.re := by
      rw [show b = (1-z^2) ^ ((2:ℂ)⁻¹) by rfl, Complex.cpow_inv_two_re]
      positivity
    have hl : 1 ≤ ‖1+b‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      simp [hb]
    have he : (principal true z - 1)*(1+b) = -(z^2)/2 := by
      change ((1+b)/2-1)*(1+b) = _
      have hs : b^2 = 1-z^2 := sqrt_sq _
      linear_combination hs/2
    have ht := congrArg norm he
    rw [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_two] at ht
    have hu := pow_le_pow_left₀ (norm_nonneg _) (in_disk.mp hz) 2
    linarith only [ht, hu, le_mul_of_one_le_right (norm_nonneg (principal true z-1)) hl]

theorem near_slit {u : ℂ} (hu : ‖u-1‖ ≤ 1/2) : u ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := (abs_le.mp (Complex.abs_re_le_norm (u-1))).1
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith

theorem near_lower {u : ℂ} (hu : ‖u-1‖ ≤ 1/2) : 1/2 ≤ ‖u‖ := by
  have h := norm_sub_norm_le (1:ℂ) u
  rw [norm_one, norm_sub_rev] at h
  linarith

theorem near_ne {u : ℂ} (hu : ‖u-1‖ ≤ 1/2) : u ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (near_lower hu))

theorem principal_diff (half : Bool) (z : ℂ) (hz : z ∈ disk) :
    DifferentiableAt ℂ (principal half) z := by
  cases half with
  | false => exact differentiableAt_const _
  | true =>
    have hs : 1-z^2 ∈ Complex.slitPlane := by
      apply near_slit
      rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (in_disk.mp hz) 2).trans (by norm_num)
    have h : DifferentiableAt ℂ (fun w : ℂ => Complex.sqrt (1-w^2)) z :=
      by
        have hd : DifferentiableAt ℂ (fun w : ℂ => 1-w^2) z := by fun_prop
        exact (Complex.differentiableAt_sqrt hs).comp (f := fun w : ℂ => 1-w^2) z hd
    exact ((differentiableAt_const _).add h).div_const _

theorem norm_sign (b : Bool) : ‖Identity.sign b‖ = 1 := by
  cases b <;> simp [Identity.sign]

theorem norm_parameter (half : Bool) : ‖(parameter half : ℂ)‖ ≤ 1 := by
  cases half <;> norm_num [parameter, norm_div]

def quotient (p z : ℂ) (b : Bool) : ℂ := z * Identity.sign b / (2*p)

def denom (half : Bool) (t r : ℂ) : ℂ := 1 - 2*(parameter half : ℂ)*(t*r)

def update (half : Bool) (t r : ℂ) : ℂ := 1 + 2*(t*r)/denom half t r

variable {half : Bool} {p z t r s : ℂ}

theorem quotient_bound (hp : ‖p-1‖ ≤ 1/100) (z : ℂ) (b : Bool) :
    ‖quotient p z b‖ ≤ ‖z‖ := by
  rw [quotient, norm_div, norm_mul, norm_sign, mul_one, norm_mul, Complex.norm_two]
  exact div_le_self (norm_nonneg _) (by
    linarith only [near_lower (hp.trans (by norm_num : (1:ℝ)/100 ≤ 1/2))])

theorem denom_bound (half : Bool) (ht : ‖t‖ ≤ 1/100) (hr : ‖r‖ ≤ 2) :
    ‖denom half t r - 1‖ ≤ 1/10 := by
  rw [denom, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul, norm_mul,
    norm_mul, Complex.norm_two]
  grw [norm_parameter, ht, hr]
  norm_num

theorem denom_lower (half : Bool) (ht : ‖t‖ ≤ 1/100) (hr : ‖r‖ ≤ 2) :
    1/2 ≤ ‖denom half t r‖ :=
  near_lower ((denom_bound half ht hr).trans (by norm_num))

theorem denom_ne (half : Bool) (ht : ‖t‖ ≤ 1/100) (hr : ‖r‖ ≤ 2) :
    denom half t r ≠ 0 :=
  near_ne ((denom_bound half ht hr).trans (by norm_num))

theorem update_bound (half : Bool) (ht : ‖t‖ ≤ 1/100) (hr : ‖r‖ ≤ 2) :
    ‖update half t r‖ ≤ 2 := by
  unfold update
  apply (norm_add_le ..).trans
  rw [norm_one, norm_div, norm_mul, norm_mul, Complex.norm_two]
  grw [ht, hr, ← denom_lower half ht hr]
  norm_num

theorem update_dist (half : Bool) (ht : ‖t‖ ≤ 1/100) (hr : ‖r‖ ≤ 2) (hs : ‖s‖ ≤ 2) :
    dist (update half t r) (update half t s) ≤ 8*‖t‖*dist r s := by
  have he : update half t r - update half t s =
      2*t*(r-s)/(denom half t r * denom half t s) := by
    have h₁ := denom_ne half ht hr
    have h₂ := denom_ne half ht hs
    unfold update
    field_simp
    unfold denom
    ring
  rw [dist_eq_norm, dist_eq_norm, he, norm_div, norm_mul, norm_mul, Complex.norm_two,
    norm_mul]
  have h₁ := denom_ne half ht hr
  have h₂ := denom_ne half ht hs
  apply (div_le_iff₀ (by positivity)).mpr
  grw [← denom_lower half ht hr, ← denom_lower half ht hs]
  exact le_of_eq (by ring)

end StrictStability.Folding.Recurrence
