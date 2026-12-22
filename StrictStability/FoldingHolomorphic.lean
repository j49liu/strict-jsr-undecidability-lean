module

public import StrictStability.FoldingConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Holomorphic logarithms and the coefficient bound

The closed disk admits a common branch of the logarithm for both
P and the denominator because each stays within one half of one.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Recurrence

open Metric

theorem near_log {u : ℂ} (hu : ‖u-1‖ ≤ 1/2) : ‖Complex.log u‖ ≤ 3/2*‖u-1‖ := by
  simpa only [add_sub_cancel] using Complex.norm_log_one_add_half_le_self hu

theorem log_diff {u v : ℂ} (hu : ‖u-1‖ ≤ 1/2) (hv : ‖v-1‖ ≤ 1/2) :
    ‖Complex.log u - Complex.log v‖ ≤ 2 * ‖u-v‖ := by
  let s := closedBall (1:ℂ) (1/2)
  have he : ∀ z ∈ s, ‖z-1‖ ≤ 1/2 := fun _ h => by simpa [s, mem_closedBall, dist_eq_norm] using h
  have hd : ∀ z ∈ s, DifferentiableAt ℂ Complex.log z :=
    fun z hz => Complex.differentiableAt_log (near_slit (he z hz))
  apply (convex_closedBall (1:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le hd _
    (by simpa [s,mem_closedBall,dist_eq_norm] using hv)
    (by simpa [s,mem_closedBall,dist_eq_norm] using hu)
  intro z hz
  rw [(Complex.hasDerivAt_log (near_slit (he z hz))).deriv, norm_inv]
  have h := near_lower (he z hz)
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  simpa using h

namespace Solution

variable {half : Bool} (a : Solution half)

theorem den_small (x : Stream) {z : ℂ} (hz : z ∈ disk) : ‖a.den x z - 1‖ ≤ 1/10 := by
  have ht := (quotient_bound (a.P_bound z hz) z (x 0)).trans (in_disk.mp hz)
  simpa only [den, U, denom, quotient, div_mul_eq_mul_div] using
    denom_bound half ht (a.R_bound (tail x) z hz)

theorem H_bound (x : Stream) {z : ℂ} (hz : z ∈ disk) : ‖a.H x z‖ ≤ 1 := by
  have hp := a.P_bound z hz
  have hd := a.den_small x hz
  unfold H
  apply (norm_add_le ..).trans
  rw [norm_div, Complex.norm_two]
  linarith only [near_log (hp.trans (by norm_num : (1:ℝ)/100 ≤ 1/2)),
    near_log (hd.trans (by norm_num : (1:ℝ)/10 ≤ 1/2)), hp, hd]

theorem H_diffCont (x : Stream) : DiffContOnCl ℂ (a.H x) (ball (0:ℂ) (1/100)) := by
  constructor
  · intro z hz
    have h : z ∈ disk := ball_subset_closedBall hz
    have hp := (a.P_diff z h).differentiableWithinAt (s := ball (0:ℂ) (1/100))
    have hr := (a.R_diff (tail x)).differentiableOn z hz
    have h₁ := (a.P_bound z h).trans (by norm_num : (1:ℝ)/100 ≤ 1/2)
    have h₂ := (a.den_small x h).trans (by norm_num : (1:ℝ)/10 ≤ 1/2)
    have hd : DifferentiableWithinAt ℂ (a.den x) (ball (0:ℂ) (1/100)) z := by
      unfold den U
      fun_prop (disch := simp [near_ne h₁])
    exact ((hp.clog (near_slit h₁)).div_const 2).add (hd.clog (near_slit h₂))
  · intro z hz
    have h : z ∈ disk := by rw [closure_ball _ (by norm_num)] at hz; exact hz
    have hp := (a.P_diff z h).continuousAt.continuousWithinAt
      (s := closure (ball (0:ℂ) (1/100)))
    have hr := (a.R_diff (tail x)).continuousOn z hz
    have h₁ := (a.P_bound z h).trans (by norm_num : (1:ℝ)/100 ≤ 1/2)
    have h₂ := (a.den_small x h).trans (by norm_num : (1:ℝ)/10 ≤ 1/2)
    have hd : ContinuousWithinAt (a.den x) (closure (ball (0:ℂ) (1/100))) z := by
      have hnum := (continuousWithinAt_id.mul
        (continuousWithinAt_const (b := Identity.sign (x 0)))).mul hr
      exact continuousWithinAt_const.sub (continuousWithinAt_const.mul
        (hnum.div (continuousWithinAt_const.mul hp) (by simp [near_ne h₁])))
    exact ((hp.clog (near_slit h₁)).div_const 2).add (hd.clog (near_slit h₂))

theorem coeff_const (x : Stream) : a.coeff x 0 = 0 := by
  simp [coeff, H, den, U, a.P_zero]

theorem coeff_bound (x : Stream) (j : ℕ) : ‖a.coeff x j‖ ≤ 100^j := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0:ℝ) < 1/100) (a.H_diffCont x)
    (fun _ hz => a.H_bound x (sphere_subset_closedBall hz))
  rw [coeff, norm_div, Complex.norm_natCast]
  have hj : (0:ℝ) < j.factorial := by positivity
  rw [div_le_iff₀ hj]
  simpa [div_pow, div_eq_mul_inv, mul_comm] using he

theorem H_sum (x : Stream) {z : ℂ} (hz : ‖z‖ < 1/100) :
    HasSum (fun j : ℕ => a.coeff x j * z^j) (a.H x z) := by
  have hz' : z ∈ ball (0:ℂ) (1/100) := by simpa [mem_ball] using hz
  have he := Complex.hasSum_taylorSeries_on_ball (a.H_diffCont x).differentiableOn hz'
  convert he using 1
  funext j
  simp only [coeff, sub_zero, smul_eq_mul]
  ring

end Solution
end StrictStability.Folding.Recurrence
