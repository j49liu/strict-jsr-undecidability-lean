module

public import StrictStability.Margins
public import StrictStability.Padding

/-! # Entry bounds for the lift with prescribed margins -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability.Margins
open Coding

private theorem profile_bounds {I : Type} [DecidableEq I] (p q i : I)
    {a : ℝ} (ha : 0 < a) :
    1 - a ≤ profile p q i a ∧ profile p q i a ≤ 1 + a := by
  unfold profile
  split_ifs <;> constructor <;> linarith

/-- Reserve half the tolerance for the rank-one term. -/
private theorem baseline (n : ℕ) {ε a : ℝ} (he : ε < 1)
    (ha : 0 < a) (ha' : a ≤ ε/8) (i j : Idx n) :
    (1 - ε/2) / Fintype.card (Idx n) ≤ (u n a * v n a) i j ∧
    (u n a * v n a) i j ≤ (1 + ε/2) / Fintype.card (Idx n) := by
  have h : 0 < (n:ℝ) + 4 := by positivity
  have small : 0 ≤ 1-a := by linarith
  obtain ⟨hi,hi'⟩ := profile_bounds (.inr 0) (.inr 1) i ha
  obtain ⟨hj,hj'⟩ := profile_bounds (.inr 2) (.inr 3) j ha
  have lo := mul_le_mul hi hj small (small.trans hi)
  have up := mul_le_mul hi' hj' (small.trans hj) (by linarith)
  have card : (Fintype.card (Idx n) : ℝ) = n + 4 := by simp [Idx]
  rw [card, Matrix.mul_apply, Fintype.sum_unique, u, v, Matrix.of_apply, Matrix.of_apply,
    ← mul_div_assoc, div_le_div_iff_of_pos_right h, div_le_div_iff_of_pos_right h]
  exact ⟨le_trans (by nlinarith [sq_nonneg a]) lo,
    up.trans (by nlinarith [mul_nonneg ha.le small])⟩

/-- After fixing the margins, a sufficiently small rational input
tolerance keeps the entire lift inside the target neighborhood. -/
theorem tolerance (n : ℕ) [NeZero n] (ε a : ℚ) (he : 0 < ε) (he' : ε < 1)
    (ha : 0 < a) (ha' : a ≤ ε/8) :
    ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, (1 - (δ:ℝ)) / n < A i j ∧ A i j < (1 + (δ:ℝ)) / n) →
      ∀ i j, (1 - (ε:ℝ)) / Fintype.card (Idx n) < lift n a A i j ∧
        lift n a A i j < (1 + (ε:ℝ)) / Fintype.card (Idx n) := by
  obtain ⟨δ,hδ,hd,hsmall⟩ := Padding.choose_tolerance (P n a) (Q n a)
    (show (0:ℚ) < ε/2 by positivity)
  refine ⟨δ,hδ,hd,fun A hA i j => ?_⟩
  have hJ : J n = filler (Fin n) 0 := by
    ext k l
    simp [J,e,p,Matrix.mul_apply,filler]
  have herr := Padding.norm_error n hA
  rw [← hJ] at herr
  have hb := (Padding.norm_bound (P n a) (Q n a) _).trans_lt
    ((mul_le_mul_of_nonneg_left herr (by positivity)).trans_lt hsmall)
  have hentry := (entry_le_norm _ i j).trans_lt hb
  rw [abs_lt, Rat.cast_div, Rat.cast_ofNat] at hentry
  have hbase := baseline n (ε := (ε:ℝ)) (a := (a:ℝ)) (by exact_mod_cast he')
    (by exact_mod_cast ha) (by exact_mod_cast ha') i j
  rw [sub_div,add_div] at hbase
  rw [div_right_comm (ε:ℝ) 2] at hbase hentry
  rw [lift,Matrix.add_apply,sub_div,add_div]
  constructor <;> linarith

end StrictStability.Margins
