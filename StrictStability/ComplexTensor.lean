module

public import StrictStability.Spectral

/-! # Spectral radii of tensor products over a finite index set

Use the maximum absolute row sum and Gelfand's formula. This works
without choosing eigenvectors or ordering the roots of unity. -/

@[expose] public section
noncomputable section
open Filter Finset Matrix
open scoped Kronecker Topology NNReal ENNReal Matrix.Norms.Operator

namespace StrictStability.Folding

variable {I d e K : Type} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Field K]

def tensor (A : I → Matrix d d K) : Matrix (I → d) (I → d) K :=
  Matrix.of fun i j => ∏ t, A t (i t) (j t)

omit [DecidableEq I] [Fintype d] in
theorem tensor_one :
    tensor (fun _ : I => (1 : Matrix d d K)) = 1 := by
  ext i j
  simp only [tensor,Matrix.of_apply,one_apply,Fintype.prod_ite_zero,Finset.prod_const_one]
  simp [funext_iff]

omit [DecidableEq d] in
theorem tensor_mul (A B : I → Matrix d d K) :
    tensor (fun t => A t * B t) = tensor A * tensor B := by
  ext i j
  simp only [tensor,Matrix.of_apply,mul_apply,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (κ := fun _ => d) (fun t k => A t (i t) k * B t k (j t))

theorem tensor_pow (A : I → Matrix d d K) (n : ℕ) :
    tensor A ^ n = tensor (fun t => A t ^ n) := by
  induction n with
  | zero => simp only [pow_zero,tensor_one]
  | succ n ih => simp only [pow_succ,ih,tensor_mul]

theorem tensor_list (A : I → Bool → Matrix d d K) (w : List Bool) :
    (w.map fun b => tensor fun i => A i b).prod = tensor fun i => (w.map (A i)).prod := by
  induction w with
  | nil => simp only [List.map_nil,List.prod_nil,tensor_one]
  | cons b w ih => simp only [List.map_cons,List.prod_cons,ih,tensor_mul]

theorem map_list (A : Bool → Matrix d d K) (f : K →+* ℂ) (w : List Bool) :
    (w.map A).prod.map f = (w.map fun b => (A b).map f).prod := by
  induction w with
  | nil => simp
  | cons b w ih => simp only [List.map_cons,List.prod_cons,Matrix.map_mul,ih]

variable [Nonempty d] [Nonempty e]

omit [DecidableEq d] [Nonempty d] in
theorem row_norm (A : I → Matrix d d ℂ) (i : I → d) :
    (∑ j, ‖tensor A i j‖₊) = ∏ t, ∑ k, ‖A t (i t) k‖₊ := by
  simp only [tensor,Matrix.of_apply,nnnorm_prod]
  exact (Fintype.prod_sum (κ := fun _ => d) (fun t k => ‖A t (i t) k‖₊)).symm

theorem norm_tensor (A : I → Matrix d d ℂ) : ‖tensor A‖ = ∏ t, ‖A t‖ := by
  simp only [linfty_opNorm_def, ← NNReal.coe_prod, NNReal.coe_inj]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rw [row_norm]
    exact prod_le_prod (fun t _ => le_sup (f := fun j => ∑ k, ‖A t j k‖₊) (mem_univ (i t)))
  · choose i _ hi using fun t => exists_mem_eq_sup univ univ_nonempty
      (fun j => ∑ k, ‖A t j k‖₊)
    simp_rw [hi]
    rw [← row_norm]
    exact le_sup (f := fun x => ∑ y, ‖tensor A x y‖₊) (mem_univ i)

abbrev radius (A : Matrix d d ℂ) : ℝ := (spectralRadius ℂ A).toReal

omit [Nonempty d] in
theorem gelfand (A : Matrix d d ℂ) :
    Tendsto (fun n : ℕ => ‖A^n‖ ^ (1/(n:ℝ))) atTop (𝓝 (radius A)) := by
  have hn : spectralRadius ℂ A ≠ ⊤ :=
    (lt_of_le_of_lt (spectralRadius_le_nnnorm _) ENNReal.coe_lt_top).ne
  have ht := (ENNReal.tendsto_toReal hn).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A)
  simpa only [Function.comp_def,ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using ht

theorem radius_tensor (A : I → Matrix d d ℂ) :
    radius (tensor A) = ∏ t, radius (A t) := by
  have ht := tendsto_finsetProd univ (fun i _ => gelfand (A i))
  apply tendsto_nhds_unique (gelfand _)
  simpa only [tensor_pow,norm_tensor,Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)] using ht

theorem norm_pair (A : Matrix d d ℂ) (B : Matrix e e ℂ) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  have row (i : d) (j : e) :
      (∑ z, ‖(A ⊗ₖ B) (i,j) z‖₊) = (∑ x, ‖A i x‖₊) * (∑ y, ‖B j y‖₊) := by
    rw [Fintype.sum_prod_type]
    simp only [kronecker_apply,nnnorm_mul,← mul_sum,← sum_mul]
  simp only [linfty_opNorm_def,← NNReal.coe_mul,NNReal.coe_inj]
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨i,j⟩ _
    rw [row]
    exact mul_le_mul (le_sup (f := fun a => ∑ k, ‖A a k‖₊) (mem_univ i))
      (le_sup (f := fun b => ∑ k, ‖B b k‖₊) (mem_univ j)) (by positivity) (by positivity)
  · obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ univ_nonempty (fun a => ∑ k, ‖A a k‖₊)
    obtain ⟨j,_,hj⟩ := exists_mem_eq_sup univ univ_nonempty (fun a => ∑ k, ‖B a k‖₊)
    rw [hi,hj,← row]
    exact le_sup (f := fun x => ∑ y, ‖(A ⊗ₖ B) x y‖₊) (mem_univ (i,j))

theorem radius_pair (A : Matrix d d ℂ) (B : Matrix e e ℂ) :
    radius (A ⊗ₖ B) = radius A * radius B := by
  have h (n : ℕ) : (A ⊗ₖ B)^n = (A^n) ⊗ₖ (B^n) := by
    induction n with
    | zero => simp only [pow_zero,one_kronecker_one]
    | succ n ih => simp only [pow_succ,ih,mul_kronecker_mul]
  apply tendsto_nhds_unique (gelfand _)
  simpa only [h,norm_pair,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] using
    (gelfand A).mul (gelfand B)

end StrictStability.Folding
