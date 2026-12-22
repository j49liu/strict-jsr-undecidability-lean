module

public import StrictStability.Positive
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor products of matrix words

The maximum absolute row sum is multiplicative for Kronecker products.
Thus the bounds for individual edge tracks pass to their joint product.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Operator Kronecker NNReal
open Finset

namespace StrictStability

variable {d e ι : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]

omit [DecidableEq d] [DecidableEq e] in
theorem tensor_row (P : Matrix d d ℝ) (Q : Matrix e e ℝ) (i : d) (k : e) :
    (∑ t, ‖(P ⊗ₖ Q) (i,k) t‖₊) =
      (∑ j, ‖P i j‖₊) * (∑ l, ‖Q k l‖₊) := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, nnnorm_mul, ← mul_sum, ← sum_mul]

theorem tensor_norm [Nonempty d] [Nonempty e] (P : Matrix d d ℝ) (Q : Matrix e e ℝ) :
    ‖P ⊗ₖ Q‖ = ‖P‖ * ‖Q‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def,
    ← NNReal.coe_mul, NNReal.coe_inj]
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨i,k⟩ _
    rw [tensor_row]
    exact mul_le_mul (le_sup (f := fun i => ∑ j, ‖P i j‖₊) (mem_univ i))
      (le_sup (f := fun k => ∑ l, ‖Q k l‖₊) (mem_univ k)) (by positivity) (by positivity)
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => ∑ j, ‖P i j‖₊)
    obtain ⟨k, _, hk⟩ := exists_mem_eq_sup univ univ_nonempty (fun k => ∑ l, ‖Q k l‖₊)
    rw [hi, hk, ← tensor_row]
    exact le_sup (f := fun x => ∑ y, ‖(P ⊗ₖ Q) x y‖₊) (mem_univ (i,k))

theorem tensor_word (A : ι → Matrix d d ℝ) (B : ι → Matrix e e ℝ) (w : List ι) :
    word (fun i => A i ⊗ₖ B i) w = word A w ⊗ₖ word B w := by
  induction w with
  | nil => exact Matrix.one_kronecker_one.symm
  | cons i w ih => rw [word_cons, ih, word_cons, word_cons, Matrix.mul_kronecker_mul]

theorem tensor_pow (P : Matrix d d ℝ) (Q : Matrix e e ℝ) (n : ℕ) :
    (P ⊗ₖ Q)^n = (P^n) ⊗ₖ (Q^n) := by
  induction n with
  | zero => simp only [pow_zero, Matrix.one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ, Matrix.mul_kronecker_mul]

end StrictStability
