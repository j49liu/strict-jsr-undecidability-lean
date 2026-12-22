import StrictStability

/-! Two regression checks for the quantifiers in the finite stability test. -/
open StrictStability StrictStability.RationalFamily
open scoped Matrix.Norms.Operator

namespace Examples

/-- The letters are 2 E₁₂ and E₂₁/8. Length one fails. At length
two the two nonzero products have norm 1/4. -/
def delayed : Data 2 2 :=
  (fun a i j => if a = 0 ∧ i = 0 ∧ j = 1 then 16
    else if a = 1 ∧ i = 1 ∧ j = 0 then 1 else 0, 7)

example : ¬ test delayed 1 := by
  unfold test passes
  decide +kernel

example : jsr (decode delayed) < 1 := by
  apply (stable_iff delayed).mpr
  refine ⟨2, ?_⟩
  unfold test passes
  decide +kernel

/-- The scalar pair 1/2 and 1 has one contracting letter but no
contracting length. -/
def marginal : Data 2 1 := (fun a _ _ => a.val+1, 1)

example : ‖word (decode marginal) [0]‖ < 1 := by
  apply (passes_iff _ _).mp
  unfold passes
  decide +kernel

example : ¬ ∃ n, test marginal n := by
  rw [← stable_iff]
  have h := lower_rowsum_le_jsr_pow (decode marginal) [1] (by decide)
    (entrywise_word (decode_nonneg _) _) (x := 1) (by norm_num) (by
      intro i
      norm_num [rowsum, decode, marginal, denom])
  simpa using not_lt.mpr h

end Examples
