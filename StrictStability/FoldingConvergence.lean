module

public import StrictStability.FoldingStep
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Uniform convergence of the bounded recursion

The estimates are independent of the stream. In particular they do
not require a bound on the length of a period.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Recurrence

open Filter Topology Metric

def approxR (half : Bool) : ℕ → Stream → ℂ → ℂ
  | 0, _, _ => 1
  | n+1, x, z => update half (quotient (principal half z) z (x 0)) (approxR half n (tail x) z)

variable (half : Bool) {z : ℂ}

theorem approxR_bound (n : ℕ) (x : Stream) (hz : z ∈ disk) :
    ‖approxR half n x z‖ ≤ 2 := by
  induction n generalizing x with
  | zero => norm_num [approxR]
  | succ n ih =>
    exact update_bound half
      ((quotient_bound (principal_bound half z hz) z _).trans (in_disk.mp hz)) (ih _)

theorem approxR_diff (n : ℕ) (x : Stream) (hz : z ∈ disk) :
    DifferentiableAt ℂ (approxR half n x) z := by
  induction n generalizing x with
  | zero => exact differentiableAt_const _
  | succ n ih =>
    let t := fun w : ℂ => quotient (principal half w) w (x 0)
    have ht : DifferentiableAt ℂ t z := by
      have hn := near_ne ((principal_bound half z hz).trans (by norm_num : (1:ℝ)/100 ≤ 1/2))
      have hd := principal_diff half z hz
      unfold t quotient
      fun_prop (disch := simp [hn])
    have hu := ht.mul (ih (tail x))
    have hne : denom half (t z) (approxR half n (tail x) z) ≠ 0 :=
      denom_ne half ((quotient_bound (principal_bound half z hz) z _).trans (in_disk.mp hz))
        (approxR_bound half n _ hz)
    have hd : DifferentiableAt ℂ (fun w => denom half (t w) (approxR half n (tail x) w)) z :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul hu)
    exact (differentiableAt_const _).add (((differentiableAt_const _).mul hu).div hd hne)

theorem approxR_dist (x : Stream) (hz : z ∈ disk) (n : ℕ) :
    dist (approxR half n x z) (approxR half (n+1) x z) ≤ 4*(1/2:ℝ)^n := by
  induction n generalizing x with
  | zero =>
    rw [dist_eq_norm]
    apply (norm_sub_le ..).trans
    linarith only [approxR_bound half 0 x hz, approxR_bound half 1 x hz]
  | succ n ih =>
    have ht := (quotient_bound (principal_bound half z hz) z (x 0)).trans (in_disk.mp hz)
    apply (update_dist half ht (approxR_bound half n _ hz)
      (approxR_bound half (n+1) _ hz)).trans
    rw [pow_succ, ← mul_assoc, mul_comm _ ((1:ℝ)/2)]
    exact mul_le_mul (by linarith only [ht]) (ih _) dist_nonneg (by norm_num)

theorem exists_limit (x : Stream) (z : ℂ) : ∃ r : ℂ, z ∈ disk →
    Tendsto (fun n => approxR half n x z) atTop (𝓝 r) := by
  by_cases hz : z ∈ disk
  · obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (f := fun n => approxR half n x z)
        (1/2) 4 (by norm_num) (approxR_dist half x hz))
    exact ⟨r,fun _ => hr⟩
  · exact ⟨0,fun h => (hz h).elim⟩

def fixedR (x : Stream) (z : ℂ) : ℂ := (exists_limit half x z).choose

theorem approxR_tendsto (x : Stream) (hz : z ∈ disk) :
    Tendsto (fun n => approxR half n x z) atTop (𝓝 (fixedR half x z)) :=
  (exists_limit half x z).choose_spec hz

theorem fixedR_bound (x : Stream) (hz : z ∈ disk) : ‖fixedR half x z‖ ≤ 2 :=
  le_of_tendsto (approxR_tendsto half x hz).norm (Eventually.of_forall
    (fun n => approxR_bound half n x hz))

theorem uniform_limit (x : Stream) :
    TendstoUniformlyOn (fun n => approxR half n x) (fixedR half x) atTop disk := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he : Tendsto (fun n : ℕ => 4*(1/2:ℝ)^n/(1-1/2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 4).div_const (1-1/2)
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (1/2) 4 (by norm_num)
    (approxR_dist half x hz) (approxR_tendsto half x hz) n).trans_lt hn

theorem fixedR_diff (x : Stream) :
    DiffContOnCl ℂ (fixedR half x) (ball (0:ℂ) (1/100)) := by
  have h := uniform_limit half x
  constructor
  · apply (h.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      _ isOpen_ball
    exact Eventually.of_forall (fun n z hz =>
      (approxR_diff half n x (ball_subset_closedBall hz)).differentiableWithinAt)
  · rw [closure_ball _ (by norm_num)]
    apply h.continuousOn
    exact (Eventually.of_forall (fun n z hz =>
      (approxR_diff half n x hz).continuousAt.continuousWithinAt)).frequently

theorem fixedR_eq (x : Stream) (hz : z ∈ disk) :
    fixedR half x z = update half (quotient (principal half z) z (x 0))
      (fixedR half (tail x) z) := by
  let t := quotient (principal half z) z (x 0)
  have ht := (quotient_bound (principal_bound half z hz) z (x 0)).trans (in_disk.mp hz)
  have hd : denom half t (fixedR half (tail x) z) ≠ 0 :=
    denom_ne half ht (fixedR_bound half _ hz)
  have hu := (approxR_tendsto half (tail x) hz).const_mul t
  have hh := ((hu.const_mul 2).div
    ((hu.const_mul (2*(parameter half:ℂ))).const_sub 1) hd).const_add 1
  exact tendsto_nhds_unique ((approxR_tendsto half x hz).comp (tendsto_add_atTop_nat 1)) hh

/-- The reference solution used in every factor. -/
def solution : Solution half where
  P := principal half
  R := fixedR half
  P_eq z _ := principal_eq half z
  P_bound := principal_bound half
  P_zero := principal_zero half
  P_diff := principal_diff half
  R_bound x _ hz := fixedR_bound half x hz
  R_eq x z hz := by
    rw [fixedR_eq half x hz]
    simp only [update, denom, quotient, div_mul_eq_mul_div]
  R_analytic x := (fixedR_diff half x).differentiableOn.analyticAt
    (ball_mem_nhds _ (by norm_num))
  R_diff := fixedR_diff half

end StrictStability.Folding.Recurrence
