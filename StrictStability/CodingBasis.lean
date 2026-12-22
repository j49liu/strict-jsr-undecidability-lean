module

public import StrictStability.CodingTransfer
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The explicit change of basis from the first-coordinate projection to
the averaging matrix. This step is common to both similarities of §6. -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability.Coding

variable {d ι : Type} [Fintype d] [DecidableEq d]

def columns (i : d) : Matrix d d ℝ :=
  Matrix.of fun j k => if k = i then 1 else
    (if j = k then 1 else 0) - (if j = i then 1 else 0)

def dualRows (i : d) : Matrix d d ℝ :=
  Matrix.of fun j k => if j = i then 1 / Fintype.card d else
    (if j = k then 1 else 0) - 1 / Fintype.card d

theorem basis_inverse (i : d) : dualRows i * columns i = 1 := by
  have : Nonempty d := ⟨i⟩
  have hn : (Fintype.card d : ℝ) ≠ 0 := by positivity
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hk : k = i
  · subst k
    by_cases hj : j = i <;>
      simp [columns, dualRows, hj, Finset.sum_sub_distrib, hn]
  by_cases hj : j = i
  · subst j
    simp [columns, dualRows, hk, Ne.symm hk, mul_sub, Finset.sum_sub_distrib,
      mul_ite]
  have he : ∑ s, dualRows i j s * columns i s k = dualRows i j k - dualRows i j i := by
    simp [columns, hk, mul_sub, Finset.sum_sub_distrib, mul_ite]
  rw [he]
  simp [dualRows, hj]

def basis (i : d) : (Matrix d d ℝ)ˣ where
  val := columns i
  inv := dualRows i
  inv_val := basis_inverse i
  val_inv := mul_eq_one_comm.mp (basis_inverse i)

theorem uniform (i : d) :
    (basis i : Matrix d d ℝ) * scale i 0 * (↑(basis i)⁻¹ : Matrix d d ℝ) =
      filler d 0 := by
  change columns i * scale i 0 * dualRows i = _
  ext j k
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · simp [scale, Matrix.mul_diagonal, columns, dualRows, filler]
  · intro x _ h; simp [scale, Matrix.mul_diagonal, h]
  simp

omit [Fintype d] in
theorem pad_scale (i : d) : pad (scale i 0) = scale (Sum.inl i) 0 := by
  ext j k
  cases j <;> cases k <;> simp [pad, scale, Matrix.diagonal_apply]

theorem entry_le_norm (M : Matrix d d ℝ) (i j : d) : |M i j| ≤ ‖M‖ := by
  rw [← Real.norm_eq_abs, Matrix.linfty_opNorm_def]
  have hi := Finset.le_sup (f := fun k => ∑ s, ‖M k s‖₊) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (f := fun s => ‖M i s‖₊)
    (fun s _ => bot_le) (Finset.mem_univ j)
  exact NNReal.coe_le_coe.mpr (hj.trans hi)

def sensitivity (i : d) :=
  ‖(basis i : Matrix d d ℝ)‖ * ‖(↑(basis i)⁻¹ : Matrix d d ℝ)‖

theorem sensitivity_nonneg (i : d) : 0 ≤ sensitivity i :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

def tolerance (i : d) (ε : ℝ) := (ε / Fintype.card d) / (1 + sensitivity i)

theorem tolerance_pos (i : d) {ε : ℝ} (hε : 0 < ε) : 0 < tolerance i ε := by
  have : Nonempty d := ⟨i⟩
  have := sensitivity_nonneg i
  unfold tolerance
  positivity

theorem near_basis (A : ι → Matrix d d ℝ) (i : d) {ε : ℝ}
    (hε : 0 < ε) (he : ε < 1) (ha : ∀ b, ‖A b - scale i 0‖ ≤ tolerance i ε) :
    Near (conjugate A (basis i)) ε := by
  refine ⟨hε.le, he, ?_⟩
  intro b j k
  have hs := sensitivity_nonneg i
  have hu : ‖conjugate A (basis i) b - filler d 0‖ ≤ ε / Fintype.card d := by
    rw [conjugate, ← uniform i, ← sub_mul, ← mul_sub]
    apply (norm_similarity _ _).trans
    change sensitivity i * ‖A b - scale i 0‖ ≤ _
    calc
      _ ≤ (1 + sensitivity i) * tolerance i ε := mul_le_mul
        (by linarith) (ha b) (norm_nonneg _) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  have h := (entry_le_norm _ j k).trans hu
  rw [Matrix.sub_apply, filler, Matrix.of_apply, sub_zero, abs_le] at h
  rw [sub_div, add_div]
  constructor <;> linarith

theorem eval_error (P : Quadratic d) (i : d) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ‖eval P t - scale i 0‖ ≤ ‖P.B₀ - scale i 0‖ + ‖P.B₁‖ + ‖P.B₂‖ := by
  have h₁ : ‖t • P.B₁‖ ≤ ‖P.B₁‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  have h₂ : ‖t ^ 2 • P.B₂‖ ≤ ‖P.B₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht hu)
  rw [eval, add_sub_right_comm, add_sub_right_comm P.B₀]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl h₁)) h₂)

theorem near_family {m : ℕ} (P : Fin m → Quadratic d) (i : d) {ε : ℝ}
    (hε : 0 < ε) (he : ε < 1)
    (ha : ∀ a, ‖(P a).B₀ - scale i 0‖ + ‖(P a).B₁‖ + ‖(P a).B₂‖ ≤
      tolerance (Sum.inl i : d ⊕ d) ε)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Near (family P (basis (Sum.inl i)) t) ε := by
  refine near_basis _ _ hε he ?_
  intro a
  have hs : pad (eval (P a) t) - scale (Sum.inl i : d ⊕ d) 0 =
      pad (eval (P a) t - scale i 0) := by
    rw [← pad_scale]
    ext j k
    cases j <;> cases k <;> simp [pad]
  rw [hs, norm_pad]
  exact (eval_error _ _ ht hu).trans (ha a)

/-- Every entry of both coordinate changes is rational. -/
theorem basis_rational (i j k : d) :
    (∃ q : ℚ, (q : ℝ) = (basis i : Matrix d d ℝ) j k) ∧
    (∃ q : ℚ, (q : ℝ) = (↑(basis i)⁻¹ : Matrix d d ℝ) j k) := by
  constructor
  · refine ⟨if k = i then 1 else (if j = k then 1 else 0) - (if j = i then 1 else 0), ?_⟩
    simp [basis, columns, apply_ite Rat.cast]
  refine ⟨if j = i then 1 / Fintype.card d else
    (if j = k then 1 else 0) - 1 / Fintype.card d, ?_⟩
  change _ = dualRows i j k
  simp [dualRows, apply_ite Rat.cast]

theorem interval_mix {L U x y t : ℝ} (hx : L ≤ x ∧ x ≤ U) (hy : L ≤ y ∧ y ≤ U)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    L ≤ (1-t)*x + t*y ∧ (1-t)*x + t*y ≤ U := by
  have hs := sub_nonneg.mpr hu
  constructor
  · calc
      L = (1-t)*L + t*L := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx.1 hs)
        (mul_le_mul_of_nonneg_left hy.1 ht)
  calc
    _ ≤ (1-t)*U + t*U := add_le_add (mul_le_mul_of_nonneg_left hx.2 hs)
      (mul_le_mul_of_nonneg_left hy.2 ht)
    _ = U := by ring

variable {m : ℕ} (P : Fin m → Quadratic d) (i : d) (u ω v γ : ℝ)
variable (S : (Matrix (d ⊕ d) (d ⊕ d) ℝ)ˣ)
variable (U : (Matrix (State m × (d ⊕ d)) (State m × (d ⊕ d)) ℝ)ˣ)

theorem near_pair {ε : ℝ}
    (h₀ : Near (pair P i u ω v S γ U 0) ε) (h₁ : Near (pair P i u ω v S γ U 1) ε)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Near (pair P i u ω v S γ U t) ε := by
  refine ⟨h₀.nonneg, h₀.small, ?_⟩
  rintro (_ | _) j k
  · rw [pair_zero]
    exact interval_mix (h₀.entries false j k) (h₁.entries false j k) ht hu
  rw [pair_one]
  exact h₀.entries true j k

variable [NeZero m] [Nonempty d]

/-- The two finite endpoint tests on the outer similarity and one
coefficient bound suffice for the whole interval. -/
theorem uniform_transfer (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0)
    {a ε : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hA : ∀ b, ‖(P b).B₀ - scale i 0‖ + ‖(P b).B₁‖ + ‖(P b).B₂‖ ≤
      tolerance (Sum.inl i : d ⊕ d) a)
    (h₀ : Near (pair P i u ω v (basis (Sum.inl i)) γ U 0) ε)
    (h₁ : Near (pair P i u ω v (basis (Sum.inl i)) γ U 1) ε)
    (hγ : γ ≤ 1) (hl : (1 - γ) * ((1+a)/(1-a)) < 1-a)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let D := pair P i u ω v (basis (Sum.inl i)) γ U t
    Near D ε ∧ jsr D ^ (m+5) = jsr (original P t) ∧
    (jsr D < 1 ↔ jsr (original P t) < 1) ∧
    ((∀ w, w ≠ [] → ∀ z ∈ spectrum ℂ ((word D w).map Complex.ofReal), ‖z‖ < 1) ↔
      (∀ w, w ≠ [] → ∀ z ∈ spectrum ℂ ((word (original P t) w).map Complex.ofReal),
        ‖z‖ < 1)) := by
  have hi := near_family P i ha ha' hA ht ht'
  have ho := near_pair P i u ω v γ _ U h₀ h₁ ht ht'
  exact ⟨ho, decoder_radius_pow P i u ω v _ γ U hu hω hv t hi ho hγ hl,
    decoder_stable_iff P i u ω v _ γ U hu hω hv t hi ho hγ hl,
    decoder_schur_iff P i u ω v _ γ U hu hω hv t hi ho hγ hl⟩

end StrictStability.Coding
