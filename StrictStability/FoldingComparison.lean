module

public import StrictStability.Spectral

/-!
# Comparing the spectral radius with the maximum row sum

For a nonnegative matrix the least row sum is a lower bound for the
spectral radius. Apply Gelfand's formula to the complexification, using
the same row norm as for products over the reals.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.Operator ENNReal Topology
open Filter

namespace StrictStability

variable {ι d : Type} [Fintype d] [DecidableEq d]

theorem real_spectralRadius_le_norm (P : Matrix d d ℝ) :
    (spectralRadius ℂ (P.map Complex.ofReal)).toReal ≤ ‖P‖ := by
  have h := spectralRadius_le_nnnorm (𝕜 := ℂ) (P.map Complex.ofReal)
  have ht := ENNReal.toReal_mono ENNReal.coe_ne_top h
  simpa only [ENNReal.coe_toReal, coe_nnnorm, norm_map_complex] using ht

variable [Nonempty d]

/-- Taking nth roots of the minimum-row bound for powers, then taking
the limit, gives a lower bound for the spectral radius. -/
theorem lower_rowsum_le_spectralRadius {P : Matrix d d ℝ} (hp : Entrywise P)
    {x : ℝ} (hx : 0 ≤ x) (hl : ∀ i, x ≤ rowsum P i) :
    x ≤ (spectralRadius ℂ (P.map Complex.ofReal)).toReal := by
  have hfin : spectralRadius ℂ (P.map Complex.ofReal) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm _)
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
  apply ge_of_tendsto
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (P.map Complex.ofReal))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [norm_pow_map_complex, one_div]
  apply ENNReal.ofReal_le_ofReal
  let i := Classical.arbitrary d
  have hpow : x ^ n ≤ ‖P^n‖ :=
    (rowsum_pow hp hx hl n i).trans ((entrywise_pow hp n).rowsum_le i)
  exact (Real.pow_rpow_inv_natCast hx hn.ne').symm.trans_le
    (Real.rpow_le_rpow (pow_nonneg hx n) hpow (by positivity))

/-- The leftmost letter controls the ratio of all row sums in a
nonempty product. The right factor is used only through nonnegativity. -/
theorem product_norm_le_spectralRadius {P Q : Matrix d d ℝ}
    (hp : Entrywise P) (hq : Entrywise Q) {C : ℝ} (hc : 0 < C)
    (hC : ∀ i j k, P i k ≤ C * P j k) :
    ‖P * Q‖ ≤ C * (spectralRadius ℂ ((P * Q).map Complex.ofReal)).toReal := by
  obtain ⟨i,hi⟩ := (hp.mul hq).norm_attained
  rw [mul_comm, ← div_le_iff₀ hc]
  apply lower_rowsum_le_spectralRadius (hp.mul hq) (div_nonneg (norm_nonneg _) hc.le)
  intro j
  rw [div_le_iff₀ hc, hi, rowsum_mul, rowsum_mul, mul_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC i j k) (hq.rowsum_nonneg k)

/-- The norm and spectral radius of every word are within the same
factor C, including the identity product at the empty word. -/
theorem word_spectral_comparison {A : ι → Matrix d d ℝ}
    (hA : ∀ i, Entrywise (A i)) {C : ℝ} (hc : 1 ≤ C)
    (hC : ∀ a i j k, A a i k ≤ C * A a j k) (w : List ι) :
    (spectralRadius ℂ ((word A w).map Complex.ofReal)).toReal ≤ ‖word A w‖ ∧
    ‖word A w‖ ≤ C * (spectralRadius ℂ ((word A w).map Complex.ofReal)).toReal := by
  refine ⟨real_spectralRadius_le_norm _, ?_⟩
  cases w with
  | nil =>
    have he : (1 : Matrix d d ℝ).map Complex.ofReal = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simpa only [word_nil, he, spectrum.spectralRadius_one, ENNReal.toReal_one, norm_one,
      mul_one] using hc
  | cons i w =>
    rw [word_cons]
    exact product_norm_le_spectralRadius (hA i) (entrywise_word hA w)
      (zero_lt_one.trans_le hc) (hC i)

/-- Positive row sums at one step give a quantitative spectral lower
bound at every length, even when some entries are zero. -/
theorem word_spectralRadius_lower {A : ι → Matrix d d ℝ}
    (hA : ∀ i, Entrywise (A i)) {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ i j, c ≤ rowsum (A i) j) (w : List ι) :
    c^w.length ≤ (spectralRadius ℂ ((word A w).map Complex.ofReal)).toReal := by
  apply lower_rowsum_le_spectralRadius (entrywise_word hA w) (pow_nonneg hc _)
  intro i
  induction w generalizing i with
  | nil => simp [rowsum, Matrix.one_apply]
  | cons a w ih =>
    rw [word_cons, rowsum_mul, List.length_cons, pow_succ']
    apply (mul_le_mul_of_nonneg_right (hr a i) (pow_nonneg hc w.length)).trans
    rw [rowsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hA a i j)

/-- A logarithmic loss and a column distortion exp(C) give precisely
the two exponential bounds used in the detection argument. -/
theorem word_exponential_comparison {A : ι → Matrix d d ℝ}
    (hA : ∀ i, Entrywise (A i)) {c : ℝ} (hc : 0 < c)
    (hr : ∀ i j, c ≤ rowsum (A i) j)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ a i j k, A a i k ≤ Real.exp C * A a j k)
    (w : List ι) {loss : ℝ}
    (he : Real.log (spectralRadius ℂ ((word A w).map Complex.ofReal)).toReal = -loss) :
    Real.exp (-loss) ≤ ‖word A w‖ ∧ ‖word A w‖ ≤ Real.exp (C - loss) := by
  have hpos := (pow_pos hc w.length).trans_le (word_spectralRadius_lower hA hc.le hr w)
  have hv := word_spectral_comparison hA (Real.one_le_exp hC) hd w
  rw [sub_eq_add_neg, Real.exp_add, ← he, Real.exp_log hpos]
  exact hv

end StrictStability
