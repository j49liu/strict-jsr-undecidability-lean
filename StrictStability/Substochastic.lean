module

public import StrictStability.Main

/-! # The row-substochastic decision boundary

If one generator is stochastic, its repetitions prevent stability.
Otherwise positivity spreads a strict row deficit to every row
in just one more step. -/

@[expose] public section
open scoped Matrix.Norms.Operator
namespace StrictStability

variable {ι d : Type} [Fintype ι] [Nonempty ι] [Fintype d] [DecidableEq d] [Nonempty d]
  (A : ι → Matrix d d ℝ) (hp : ∀ a i j, 0 < A a i j)
  (hu : ∀ a i, rowsum (A a) i ≤ 1)

include hp hu in
theorem substochastic_two_step (h : ∀ a, ∃ i, rowsum (A a) i < 1) :
    peak A 2 < 1 := by
  have nn (a : ι) : Entrywise (A a) := fun i j => (hp a i j).le
  apply (peak_lt_iff A 2 1).mpr
  intro w hw
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hw
  simp only [word_cons, word_nil, mul_one]
  apply ((nn a).mul (nn b)).norm_lt_iff.mpr
  intro i
  obtain ⟨j, hj⟩ := h b
  rw [rowsum_mul]
  refine lt_of_lt_of_le ?_ (hu a i)
  unfold rowsum
  apply Finset.sum_lt_sum
  · intro k _
    exact mul_le_of_le_one_right (hp a i k).le (hu b k)
  · exact ⟨j, Finset.mem_univ j, mul_lt_of_lt_one_right (hp a i j) hj⟩

include hp hu in
theorem substochastic_iff : jsr A < 1 ↔ ∀ a, ∃ i, rowsum (A a) i < 1 := by
  constructor
  · intro h a
    by_contra! hf
    have nn : Entrywise (A a) := fun i j => (hp a i j).le
    have hl := lower_rowsum_le_jsr_pow A [a] (by simp) (by simpa using nn)
      zero_le_one (by simpa using hf)
    exact h.not_ge (by simpa using hl)
  · intro h
    exact (jsr_lt_iff A zero_lt_one).mpr
      ⟨2, by decide, by simpa using substochastic_two_step A hp hu h⟩

end StrictStability
