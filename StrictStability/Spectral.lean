module

public import StrictStability.Tensor
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Strict spectral bounds and contraction of a power

Use the complex spectrum of a real matrix, with the same absolute row-sum
norm on real and complex matrices. Gelfand's formula gives the converse
implication from the spectrum to a contracting power.
-/

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator Kronecker NNReal ENNReal Topology
open Filter

namespace StrictStability

variable {d e : Type} [Fintype d] [DecidableEq d]

theorem norm_map_complex (P : Matrix d d ℝ) :
    ‖P.map Complex.ofReal‖ = ‖P‖ := by
  simp only [Matrix.linfty_opNorm_def, Matrix.map_apply, Complex.nnnorm_real]

theorem norm_pow_map_complex (P : Matrix d d ℝ) (n : ℕ) :
    ‖(P.map Complex.ofReal)^n‖ = ‖P^n‖ := by
  have hp : (P^n).map Complex.ofReal = (P.map Complex.ofReal)^n :=
    Matrix.map_pow P Complex.ofRealHom n
  rw [← hp, norm_map_complex]

/-- A real square matrix is Schur if and only if one of its positive
powers has maximum absolute row sum strictly below one. -/
theorem schur_iff_exists_norm_pow_lt_one (P : Matrix d d ℝ) :
    (∀ z ∈ spectrum ℂ (P.map Complex.ofReal), ‖z‖ < 1) ↔
    ∃ n : ℕ, 0 < n ∧ ‖P^n‖ < 1 := by
  cases isEmpty_or_nonempty d with
  | inl h =>
    constructor
    · intro _
      exact ⟨1, Nat.one_pos, by rw [Subsingleton.elim (P^1) 0, norm_zero]; exact zero_lt_one⟩
    · intro _ z hz
      exfalso
      rw [spectrum.mem_iff] at hz
      apply hz
      rw [Subsingleton.elim (algebraMap ℂ (Matrix d d ℂ) z - P.map Complex.ofReal) 1]
      exact isUnit_one
  | inr h =>
    constructor
    · intro hs
      have hr : spectralRadius ℂ (P.map Complex.ofReal) < 1 := by
        have hr' := spectrum.spectralRadius_lt_of_forall_lt (P.map Complex.ofReal)
          (r := 1) (fun z hz => NNReal.coe_lt_coe.mp (by simpa using hs z hz))
        simpa using hr'
      have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius
        (P.map Complex.ofReal)
      obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
        (ht.eventually (gt_mem_nhds hr))).exists
      have hn'' : ‖(P.map Complex.ofReal)^n‖ ^ (1 / (n : ℝ)) < 1 :=
        ENNReal.ofReal_lt_one.mp hn'
      rw [norm_pow_map_complex] at hn''
      refine ⟨n, hn, ?_⟩
      by_contra! hge
      exact hn''.not_ge (Real.one_le_rpow hge (by positivity))
    · rintro ⟨n, hn, hlt⟩ z hz
      have hle := spectrum.norm_le_norm_of_mem
        (spectrum.pow_mem_pow (P.map Complex.ofReal) n hz)
      rw [norm_pow_map_complex, norm_pow] at hle
      by_contra! hge
      exact (hle.trans_lt hlt).not_ge (one_le_pow₀ hge)

/-- A contracting power controls all sufficiently long powers, by
splitting their exponents into quotient and remainder. -/
theorem norm_pow_tendsto_zero_of_contraction {P : Matrix d d ℝ} {k : ℕ}
    (hk : 0 < k) (hc : ‖P^k‖ < 1) :
    Tendsto (fun n : ℕ => ‖P^n‖) atTop (𝓝 0) := by
  cases isEmpty_or_nonempty d with
  | inl h =>
    have hzero (n : ℕ) : ‖P^n‖ = 0 := by rw [Subsingleton.elim (P^n) 0, norm_zero]
    simp only [hzero]
    exact tendsto_const_nhds
  | inr h =>
    let C := ∑ i ∈ Finset.range k, ‖P^i‖
    have hC (n : ℕ) : ‖P^(n%k)‖ ≤ C :=
      Finset.single_le_sum (f := fun i => ‖P^i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.mod_lt n hk))
    have hdiv : Tendsto (fun n : ℕ => n/k) atTop atTop := by
      change map (fun n : ℕ => n/k) atTop ≤ atTop
      rw [map_div_atTop_eq_nat k hk]
    have hlim : Tendsto (fun n : ℕ => C * ‖P^k‖^(n/k)) atTop (𝓝 0) := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc).comp hdiv
      simpa only [mul_zero, Function.comp_apply] using ht.const_mul C
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    calc
      ‖P^n‖ = ‖P^(n%k) * (P^k)^(n/k)‖ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≤ ‖P^(n%k)‖ * ‖(P^k)^(n/k)‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ C * ‖P^k‖^(n/k) :=
        mul_le_mul (hC n) (norm_pow_le _ _) (norm_nonneg _) ((norm_nonneg _).trans (hC n))

theorem schur_iff_norm_pow_tendsto_zero (P : Matrix d d ℝ) :
    (∀ z ∈ spectrum ℂ (P.map Complex.ofReal), ‖z‖ < 1) ↔
    Tendsto (fun n : ℕ => ‖P^n‖) atTop (𝓝 0) := by
  rw [schur_iff_exists_norm_pow_lt_one]
  constructor
  · rintro ⟨n, hn, hc⟩
    exact norm_pow_tendsto_zero_of_contraction hn hc
  · intro ht
    exact ((eventually_gt_atTop (0 : ℕ)).and (ht.eventually (gt_mem_nhds zero_lt_one))).exists

variable [Fintype e] [DecidableEq e] [Nonempty d] [Nonempty e]

/-- A bounded family of powers in the first track and a Schur product in
the second give a Schur tensor product. -/
theorem tensor_schur_of_bounded {P : Matrix d d ℝ} {Q : Matrix e e ℝ} {C : ℝ}
    (hp : ∀ n : ℕ, ‖P^n‖ ≤ C)
    (hq : ∀ z ∈ spectrum ℂ (Q.map Complex.ofReal), ‖z‖ < 1) :
    ∀ z ∈ spectrum ℂ ((P ⊗ₖ Q).map Complex.ofReal), ‖z‖ < 1 := by
  apply (schur_iff_norm_pow_tendsto_zero _).mpr
  have ht := (schur_iff_norm_pow_tendsto_zero Q).mp hq
  have hlim : Tendsto (fun n : ℕ => C * ‖Q^n‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul C
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [tensor_pow, tensor_norm]
  exact mul_le_mul_of_nonneg_right (hp n) (norm_nonneg _)

/-- Pairing two Schur track products preserves the strict inequality. -/
theorem tensor_schur {P : Matrix d d ℝ} {Q : Matrix e e ℝ}
    (hp : ∀ z ∈ spectrum ℂ (P.map Complex.ofReal), ‖z‖ < 1)
    (hq : ∀ z ∈ spectrum ℂ (Q.map Complex.ofReal), ‖z‖ < 1) :
    ∀ z ∈ spectrum ℂ ((P ⊗ₖ Q).map Complex.ofReal), ‖z‖ < 1 := by
  apply (schur_iff_norm_pow_tendsto_zero _).mpr
  have ht := (schur_iff_norm_pow_tendsto_zero P).mp hp
  have hu := (schur_iff_norm_pow_tendsto_zero Q).mp hq
  simp only [tensor_pow, tensor_norm]
  simpa only [mul_zero] using ht.mul hu

end StrictStability
