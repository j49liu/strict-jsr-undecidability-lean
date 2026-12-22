module

public import StrictStability.CodingRadius
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Entry estimates for complete codes and the rank-one filler in §6. -/

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability.Coding

variable {ι d e : Type} [Fintype d] [Fintype e] {a γ ε : ℝ}
variable {A : ι → Matrix d d ℝ} {D : Bool → Matrix e e ℝ}

structure Near (A : ι → Matrix d d ℝ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  small : a < 1
  entries : ∀ b i j,
    (1 - a) / Fintype.card d ≤ A b i j ∧ A b i j ≤ (1 + a) / Fintype.card d

def filler (d : Type) [Fintype d] (γ : ℝ) : Matrix d d ℝ :=
  Matrix.of fun _ _ => (1 - γ) / Fintype.card d

theorem filler_nonneg (hγ : γ ≤ 1) : Entrywise (filler d γ) := by
  intro i j
  exact div_nonneg (sub_nonneg.mpr hγ) (by positivity)

theorem Near.ratio (H : Near A a) : Ratio A ((1+a)/(1-a)) := by
  have h := sub_pos.mpr H.small
  have ha := H.nonneg
  refine ⟨fun b i j => ?_, (one_le_div h).mpr (by linarith), ?_⟩
  · exact (div_nonneg h.le (by positivity)).trans (H.entries b i j).1
  intro b i j k
  refine (H.entries b i k).2.trans ?_
  calc
    (1 + a) / Fintype.card d =
        (1 + a) / (1 - a) * ((1 - a) / Fintype.card d) := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ h.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.entries b j k).1 (by positivity)

variable [Nonempty d] [DecidableEq d]

theorem filler_norm (hγ : γ ≤ 1) : ‖filler d γ‖ = 1 - γ := by
  obtain ⟨i, hi⟩ := (filler_nonneg (d := d) hγ).norm_attained
  rw [hi, rowsum]
  simp [filler, mul_div_cancel₀, Fintype.card_ne_zero]

variable [Nonempty ι] [Fintype ι]

theorem Near.lower (H : Near A a) : 1 - a ≤ jsr A := by
  let b := Classical.arbitrary ι
  have ha := sub_pos.mpr H.small
  have h := lower_rowsum_le_jsr_pow A [b] (by simp) (entrywise_word H.ratio.nonneg _) ha.le
  simp only [List.length_singleton, pow_one, word_cons, word_nil, mul_one] at h
  apply h
  intro i
  calc
    1 - a = ∑ _j : d, (1 - a) / Fintype.card d := by
      simp [mul_div_cancel₀, Fintype.card_ne_zero]
    _ ≤ rowsum (A b) i := Finset.sum_le_sum fun j _ => (H.entries b i j).1

theorem Near.root_lower (H : Near A a) {h : ℕ} (hh : 0 < h) :
    1 - a ≤ jsr A ^ ((h : ℝ)⁻¹) := by
  have ha := sub_pos.mpr H.small
  apply (pow_le_pow_iff_left₀ ha.le (Real.rpow_nonneg (jsr_nonneg A) _) hh.ne').mp
  rw [Real.rpow_inv_natCast_pow (jsr_nonneg A) hh.ne']
  have h1 := sub_le_self (1 : ℝ) H.nonneg
  exact (pow_le_of_le_one ha.le h1 hh.ne').trans H.lower

variable [Nonempty e] [DecidableEq e] {h : ℕ}

theorem ClosedWalk.near_radius (W : ClosedWalk A (filler d γ) D h)
    (H : Near A a) (J : Near D ε) (hh : 0 < h) (hγ : γ ≤ 1)
    (hl : (1 - γ) * ((1+a)/(1-a)) < 1-a) :
    jsr D = jsr A ^ ((h : ℝ)⁻¹) := by
  apply W.radius H.ratio J.ratio hh (filler_nonneg hγ)
  rw [filler_norm hγ]
  exact hl.le.trans (H.root_lower hh)

theorem ClosedWalk.near_schur (W : ClosedWalk A (filler d γ) D h)
    (H : Near A a) (J : Near D ε) (hγ : γ ≤ 1)
    (hl : (1 - γ) * ((1+a)/(1-a)) < 1-a)
    (hs : ∀ u, u ≠ [] → ∀ z ∈ spectrum ℂ ((word A u).map Complex.ofReal), ‖z‖ < 1)
    (w : List Bool) (hw : w ≠ []) :
    ∀ z ∈ spectrum ℂ ((word D w).map Complex.ofReal), ‖z‖ < 1 := by
  refine W.schur H.ratio J.ratio (filler_nonneg hγ) ?_ hs w hw
  rw [filler_norm hγ]
  exact hl.trans_le (sub_le_self _ H.nonneg)

end StrictStability.Coding
