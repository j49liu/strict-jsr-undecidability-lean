module

public import StrictStability.FoldingHolomorphic

/-!
# Locality of the logarithmic coefficients

If two streams agree for j bonds, their local logarithms differ
by at most four times (8|z|)^(j+1). Cauchy's estimate on arbitrarily
small circles then gives equality of their j-th coefficients.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Recurrence.Solution

open Metric Filter Topology

variable {half : Bool} (a : Solution half) {z : ℂ}

theorem R_as_update (x : Stream) (hz : z ∈ disk) :
    a.R x z = update half (quotient (a.P z) z (x 0)) (a.R (tail x) z) := by
  rw [a.R_eq x z hz]
  simp only [update, denom, quotient, div_mul_eq_mul_div]

theorem R_near_one (x : Stream) (hz : z ∈ disk) :
    dist (a.R x z) 1 ≤ 8*‖z‖*2 := by
  have ht := quotient_bound (a.P_bound z hz) z (x 0)
  have he := update_dist half (ht.trans (in_disk.mp hz)) (a.R_bound (tail x) z hz)
    (by norm_num : ‖(0:ℂ)‖ ≤ 2)
  rw [a.R_as_update x hz]
  rw [show update half (quotient (a.P z) z (x 0)) 0 = 1 by simp [update],
    dist_zero_right] at he
  exact he.trans (by gcongr; exact a.R_bound _ _ hz)

theorem R_common (x y : Stream) (hz : z ∈ disk) (j : ℕ)
    (h : ∀ i < j, x i = y i) : dist (a.R x z) (a.R y z) ≤ 4*(8*‖z‖)^(j+1) := by
  induction j generalizing x y with
  | zero =>
    apply (dist_triangle _ 1 _).trans
    rw [dist_comm 1, Nat.zero_add, pow_one]
    linarith only [a.R_near_one x hz, a.R_near_one y hz]
  | succ j ih =>
    rw [a.R_as_update x hz, a.R_as_update y hz, h 0 (Nat.succ_pos j)]
    have ht := quotient_bound (a.P_bound z hz) z (y 0)
    have hu := ih (tail x) (tail y) (fun i hi => h (i+1) (by omega))
    refine (update_dist half (ht.trans (in_disk.mp hz))
      (a.R_bound _ _ hz) (a.R_bound _ _ hz)).trans ?_
    grw [ht, hu]
    rw [pow_succ _ (j+1)]
    exact le_of_eq (by ring)

theorem H_common (x y : Stream) (hz : z ∈ disk) (j : ℕ)
    (h : ∀ i < j+1, x i = y i) :
    ‖a.H x z - a.H y z‖ ≤ 4*(8*‖z‖)^(j+1+1) := by
  have hu := a.R_common (tail x) (tail y) hz j (fun i hi => h (i+1) (by omega))
  rw [dist_eq_norm] at hu
  have ht := quotient_bound (a.P_bound z hz) z (y 0)
  rw [H, H, add_sub_add_left_eq_sub]
  have he : a.den x z - a.den y z =
      -(2*(parameter half:ℂ)*quotient (a.P z) z (y 0)) *
      (a.R (tail x) z - a.R (tail y) z) := by
    unfold den U quotient
    rw [h 0 (by omega)]
    ring
  apply (log_diff ((a.den_small x hz).trans (by norm_num))
    ((a.den_small y hz).trans (by norm_num))).trans
  rw [he, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_two]
  grw [norm_parameter, ht, hu]
  rw [pow_succ _ (j+1)]
  linarith only [show 0 ≤ ‖z‖*(8*‖z‖)^(j+1) by positivity]

theorem coeff_common (x y : Stream) (j : ℕ) (h : ∀ i < j, x i = y i) :
    a.coeff x j = a.coeff y j := by
  cases j with
  | zero => rw [coeff_const, coeff_const]
  | succ n =>
    let j := n+1
    let g := a.H x - a.H y
    let C : ℝ := j.factorial * 4 * 8^(j+1)
    have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖iteratedDeriv j g 0‖ ≤ C*r := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/100)] with r hr
      have hd : DiffContOnCl ℂ g (ball (0:ℂ) r) :=
        ((a.H_diffCont x).sub (a.H_diffCont y)).mono (ball_subset_ball hr.2)
      have hf : ∀ z ∈ sphere (0:ℂ) r, ‖g z‖ ≤ 4*(8*r)^(j+1) := by
        intro z hz
        have hn : ‖z‖ = r := by simpa [mem_sphere] using hz
        have hz' := in_disk.mpr (hn.trans_le hr.2)
        simpa only [g, Pi.sub_apply, hn] using a.H_common x y hz' n h
      apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr.1 hd hf).trans
      rw [div_le_iff₀ (pow_pos hr.1 j), mul_pow, pow_succ r]
      dsimp [C]
      exact le_of_eq (by ring)
    have hl : Tendsto (fun r => C*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (a := 0) (s := Set.Ioi (0:ℝ)) (tendsto_id.const_mul C))
    have hz := ge_of_tendsto hl he
    have hc (x : Stream) : ContDiffAt ℂ j (a.H x) 0 :=
      ((a.H_diffCont x).differentiableOn.analyticAt
        (ball_mem_nhds _ (by norm_num))).contDiffAt
    have ht : iteratedDeriv j g 0 = 0 := norm_le_zero_iff.mp hz
    rw [show g = a.H x - a.H y by rfl, iteratedDeriv_sub (hc x) (hc y),
      sub_eq_zero] at ht
    exact congrArg (fun v : ℂ => v / (j.factorial:ℂ)) ht

def term (j : ℕ) (xs : Signs) : ℂ :=
  a.coeff (bonds (fun i => xs[i]?.getD false) 0) j

theorem term_block (w : Cycle) (i j : ℕ) :
    a.term j (w.block i (j+1)) = a.coeff (bonds w.u i) j := by
  apply a.coeff_common
  intro k hk
  have he (l : ℕ) (hl : l < j+1) :
      ((w.block i (j+1))[l]?).getD false = w.u (i+l) := by
    rw [List.getElem?_eq_getElem (by simpa using hl)]
    simp only [Cycle.block, List.getElem_ofFn, Option.getD_some]
  simp only [bonds, bond, Nat.zero_add, he k (by omega), he (k+1) (by omega), Nat.add_assoc]

end StrictStability.Folding.Recurrence.Solution
