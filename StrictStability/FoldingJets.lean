module

public import StrictStability.FoldingTaylorProduct

/-! The first eight coefficients of the holomorphic recurrence agree
with the rational formulas computed on finite windows. The factor of z
in the equation for U decreases the required tail precision by one. -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace StrictStability.Folding.Recurrence
namespace Taylor

variable {half : Bool} (a : Solution half)

theorem near_disk : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ disk :=
  Metric.closedBall_mem_nhds _ (by norm_num)

theorem analytic_P : AnalyticAt ℂ a.P 0 :=
  DifferentiableOn.analyticAt (s := disk) (fun z hz => (a.P_diff z hz).differentiableWithinAt)
    near_disk

theorem analytic_U (x : Stream) : AnalyticAt ℂ (a.U x) 0 := by
  have hi : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  exact ((hi.fun_mul analyticAt_const).fun_mul (a.R_analytic (tail x))).fun_div
    (analyticAt_const.fun_mul (analytic_P a)) (by simp [a.P_zero])

theorem analytic_den (x : Stream) : AnalyticAt ℂ (a.den x) 0 :=
  analyticAt_const.fun_sub (analyticAt_const.fun_mul (analytic_U a x))

/-- P² = P − (1−k)² z² determines P uniquely after the constant term. -/
theorem coeff_P (n : ℕ) (hn : n ≤ 8) :
    coeff a.P n = (series 1 (p half) n : ℂ) := by
  have he : (fun z => a.P z * a.P z) =ᶠ[𝓝 0]
      fun z => a.P z - (1 - (parameter half : ℂ))^2 * z^2 := by
    filter_upwards [near_disk] with z hz
    rw [← pow_two,a.P_eq z hz]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · simp [hn0,series,a.P_zero]
    have hlow := fun j (hj : j < n) => ih j hj (hj.le.trans hn)
    have h := product_step (analytic_P a) (analytic_P a) (Nat.pos_of_ne_zero hn0) hlow hlow
    have ha : AnalyticAt ℂ (fun z : ℂ => (1 - (parameter half : ℂ))^2 * z^2) 0 :=
      analyticAt_const.fun_mul (analyticAt_id.fun_pow _)
    rw [congr he,coeff_sub (analytic_P a) ha,coeff_scale,coeff_pow,p_coeff _ n hn] at h
    push_cast at h
    rw [show series 1 (p half) 0 = 1 from rfl,Rat.cast_one] at h
    by_cases h2 : n = 2 <;> simp only [h2, ↓reduceIte] at h ⊢ <;> push_cast at h <;> linear_combination -h

theorem coeff_U (x : Stream) (w : ℕ) (hw : Identity.sign (x 0) = (firstSign w:ℂ))
    (r : Jet) (m : ℕ) (hm : m ≤ 8)
    (hr : ∀ n, n < m → coeff (a.R (tail x)) n = (series 1 r n : ℂ))
    (n : ℕ) (hn : n ≤ m) :
    coeff (a.U x) n = (series 0 (terms half w r) n : ℂ) := by
  have he : (fun z => a.P z * a.U x z) =ᶠ[𝓝 0]
      fun z => (firstSign w:ℂ)/2 * (z * a.R (tail x) z) := by
    filter_upwards [(analytic_P a).continuousAt.eventually_ne (by simp [a.P_zero] : a.P 0 ≠ 0)]
      with z hz
    rw [Solution.U,hw]
    field_simp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · simp [hn0,series,Solution.U]
    have hs := hn.trans hm
    have h := product_step (analytic_P a) (analytic_U a x) (Nat.pos_of_ne_zero hn0)
      (fun j hj => coeff_P a j (hj.le.trans hs)) (fun j hj => ih j hj (hj.le.trans hn))
    rw [congr he,coeff_scale,coeff_shift (a.R_analytic _),hr _ (by omega),
      terms_coeff _ w r n hs,coeff_P a n hs] at h
    simp only [hn0,↓reduceIte,sub_self,zero_mul, add_zero,show series 1 (p half) 0 = 1 from rfl] at h
    push_cast at h
    linear_combination -h

theorem coeff_den (x : Stream) (h : Jet) {m : ℕ} (hm : m ≤ 8)
    (hu : ∀ n, n ≤ m → coeff (a.U x) n = (series 0 h n : ℂ))
    (n : ℕ) (hn : n ≤ m) :
    coeff (a.den x) n = (series 1 (denominator half h) n : ℂ) := by
  unfold Solution.den
  rw [coeff_sub analyticAt_const (analyticAt_const.fun_mul (analytic_U a x)),
    coeff_const,coeff_scale,hu n hn,denominator_coeff _ h n (hn.trans hm)]
  by_cases hn0 : n = 0 <;> simp [hn0]

/-- After subtracting the constant term of R the product in its
recursion involves only already determined coefficients. -/
theorem coeff_output (x : Stream) (h : Jet) {m : ℕ} (hm : m ≤ 8)
    (hu : ∀ n, n ≤ m → coeff (a.U x) n = (series 0 h n : ℂ))
    (n : ℕ) (hn : n ≤ m) :
    coeff (a.R x) n = (series 1 (substitute half h) n : ℂ) := by
  let D (z : ℂ) := a.R x z - 1
  have hd : AnalyticAt ℂ D 0 := (a.R_analytic x).fun_sub analyticAt_const
  have hr : a.R x 0 = 1 := by
    rw [a.R_eq x _ near_disk.self_of_nhds]
    simp
  have he : D =ᶠ[𝓝 0] fun z =>
      2*a.U x z + 2*(parameter half : ℂ)*(a.U x z * D z) := by
    have hne : a.den x 0 ≠ 0 := by simp [Solution.den,Solution.U]
    filter_upwards [near_disk,(analytic_den a x).continuousAt.eventually_ne hne] with z hz hd'
    have hr' : D z = 2*a.U x z / a.den x z := by
      unfold D
      rw [a.R_eq x z hz, add_sub_cancel_left]
      rfl
    have he' := (eq_div_iff hd').mp hr'
    unfold Solution.den at he'
    linear_combination he'
  have hD (k : ℕ) (hk : k ≤ m) : coeff D k = (series 0 (substitute half h) k : ℂ) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk0 : k = 0
      · simp [hk0,series,D,hr]
      have ht := product_step (analytic_U a x) hd (Nat.pos_of_ne_zero hk0)
        (fun j hj => hu j (hj.le.trans hk)) (fun j hj => ih j hj (hj.le.trans hk))
      have hc := congr he k
      rw [coeff_add (analyticAt_const.fun_mul (analytic_U a x))
        (analyticAt_const.fun_mul ((analytic_U a x).fun_mul hd)),
        coeff_scale,coeff_scale,ht,hu k hk] at hc
      have ha : ∀ r, series 0 r 0 = 0 := fun _ => rfl
      simp only [ha, Rat.cast_zero,zero_mul,mul_zero,add_zero] at hc
      rw [substitute_coeff half h k (hk.trans hm)]
      push_cast
      exact hc
  have hc := hD n hn
  unfold D at hc
  rw [coeff_sub (a.R_analytic x) analyticAt_const, coeff_const] at hc
  have hrel : ∀ r, series 1 r n = series 0 r n + (if n = 0 then 1 else 0) := by
    intro r
    have := hn.trans hm
    interval_cases n <;> simp [series]
  rw [hrel]
  by_cases hn0 : n = 0 <;> simp [hn0] at hc ⊢ <;> linear_combination hc

theorem head_sign (u : ℕ → Bool) (i j : ℕ) (hj : 0 < j) :
    Identity.sign (bonds u i 0) = (firstSign (window u j i) : ℂ) := by
  have h := window_bit u j i 0 hj
  simp only [pow_zero,Nat.div_one,Nat.add_zero] at h
  rw [bonds_head,firstSign,h]
  cases bond u i <;> simp [Identity.sign]

/-- A tail of depth m determines R through order m. We allow the
window to be longer than the required tail. -/
theorem coeff_R (u : ℕ → Bool) (i m j : ℕ) (hmj : m ≤ j) (hj : j ≤ 8)
    (n : ℕ) (hn : n ≤ m) :
    coeff (a.R (bonds u i)) n = (series 1 (iterate half m (window u j i)) n : ℂ) := by
  induction m generalizing i j n with
  | zero =>
    have : n = 0 := by omega
    subst n
    rw [coeff_zero,a.R_eq _ _ near_disk.self_of_nhds]
    simp [series]
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [iterate]
      refine coeff_output a _ _ (hmj.trans hj) ?_ n hn
      refine coeff_U a _ _ (head_sign u i (j+1) (by omega)) _ (m+1) (hmj.trans hj) ?_
      intro k hk
      rw [bonds_tail,suffix_window]
      exact ih (i+1) j (by omega) (by omega) k (by omega)

theorem coeff_H (x : Stream) (h : Jet) {m : ℕ} (hm : m ≤ 8)
    (hu : ∀ n, n ≤ m → coeff (a.U x) n = (series 0 h n : ℂ)) :
    coeff (a.H x) m = ((logSeries (p half) m / 2 +
      logSeries (denominator half h) m : ℚ) : ℂ) := by
  have hp : AnalyticAt ℂ (fun z => Complex.log (a.P z)) 0 :=
    (analytic_P a).clog (by rw [a.P_zero]; exact Complex.one_mem_slitPlane)
  have h0 : a.den x 0 = 1 := by simp [Solution.den,Solution.U]
  have hd : AnalyticAt ℂ (fun z => Complex.log (a.den x z)) 0 :=
    (analytic_den a x).clog (by rw [h0]; exact Complex.one_mem_slitPlane)
  have he : a.H x = fun z => (1/2:ℂ)*Complex.log (a.P z) + Complex.log (a.den x z) := by
    funext z
    unfold Solution.H
    ring
  rw [he,coeff_add (analyticAt_const.fun_mul hp) hd,coeff_scale,
    coeff_log (analytic_P a) a.P_zero (p half) hm (fun j hj => coeff_P a j (hj.trans hm)) m le_rfl,
    coeff_log (analytic_den a x) h0 _ hm (coeff_den a x h hm hu) m le_rfl]
  push_cast
  ring

end Taylor

/-- The coefficients used in the finite verification are the actual
Taylor coefficients of the logarithmic potential. -/
theorem Solution.coeff_low {half : Bool} (a : Solution half) (u : ℕ → Bool) (i k j : ℕ)
    (hk : 0 < k) (hkj : k ≤ j) (hj : j ≤ 8) :
    a.coeff (bonds u i) k = (localSeries half k (window u j i) : ℂ) := by
  let r := iterate half (k-1) (window u j i / 2)
  have hr (n : ℕ) (hn : n < k) :
      Taylor.coeff (a.R (tail (bonds u i))) n = (series 1 r n : ℂ) := by
    unfold r
    cases j with
    | zero => omega
    | succ j =>
      rw [bonds_tail,suffix_window]
      exact Taylor.coeff_R a u (i+1) (k-1) j (by omega) (by omega) n (by omega)
  have hu := Taylor.coeff_U a _ _ (Taylor.head_sign u i j (hk.trans_le hkj)) r k
    (hkj.trans hj) hr
  exact Taylor.coeff_H a _ _ (hkj.trans hj) hu

end StrictStability.Folding.Recurrence
