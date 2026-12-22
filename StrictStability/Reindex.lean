module

public import StrictStability.Graph
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Renaming a finite alphabet and the coordinates of a matrix family.
Products keep the same maximum absolute row sum and the same Schur test. -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability

variable {ι κ d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]

theorem norm_reindex (b : d ≃ e) (M : Matrix d d ℝ) :
    ‖Matrix.reindex b b M‖ = ‖M‖ := by
  have hr (i : e) : (∑ j, ‖Matrix.reindex b b M i j‖₊) = ∑ j, ‖M (b.symm i) j‖₊ :=
    b.symm.sum_comp (fun j => ‖M (b.symm i) j‖₊)
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  apply congrArg (fun x : NNReal => (x : ℝ))
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rw [hr]
    exact Finset.le_sup (f := fun k => ∑ j, ‖M k j‖₊) (Finset.mem_univ (b.symm i))
  apply Finset.sup_le
  intro i _
  have h := Finset.le_sup (f := fun k => ∑ j, ‖Matrix.reindex b b M k j‖₊)
    (Finset.mem_univ (b i))
  rwa [hr, b.symm_apply_apply] at h

theorem norm_pow_reindex (b : d ≃ e) (M : Matrix d d ℝ) (n : ℕ) :
    ‖Matrix.reindex b b M ^ n‖ = ‖M ^ n‖ := by
  have he : Matrix.reindex b b M ^ n = Matrix.reindex b b (M ^ n) :=
    (map_pow (Matrix.reindexRingEquiv ℝ b) M n).symm
  rw [he, norm_reindex]

variable (A : ι → Matrix d d ℝ) (a : κ ≃ ι) (b : d ≃ e)

theorem word_reindex (w : List κ) :
    word (fun i => Matrix.reindex b b (A (a i))) w = Matrix.reindex b b (word A (w.map a)) := by
  induction w with
  | nil => exact (map_one (Matrix.reindexRingEquiv ℝ b)).symm
  | cons i w ih =>
    rw [word_cons, ih, List.map_cons, word_cons]
    exact (map_mul (Matrix.reindexRingEquiv ℝ b) _ _).symm

theorem schur_reindex (h : SchurWords A) :
    SchurWords (fun i => Matrix.reindex b b (A (a i))) := by
  intro w hw
  rw [word_reindex, schur_iff_exists_norm_pow_lt_one]
  simp only [norm_pow_reindex]
  exact (schur_iff_exists_norm_pow_lt_one _).mp (h _ (by simp [hw]))

variable [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

theorem peak_reindex (n : ℕ) :
    peak (fun i => Matrix.reindex b b (A (a i))) n = peak A n := by
  let B i := Matrix.reindex b b (A (a i))
  apply le_antisymm
  · obtain ⟨w, rfl, hw⟩ := peak_attained B n
    rw [hw, word_reindex, norm_reindex]
    simpa only [List.length_map] using word_le_peak A (w.map a)
  obtain ⟨w, rfl, hw⟩ := peak_attained A n
  rw [hw]
  have h := word_le_peak B (w.map a.symm)
  rw [word_reindex, norm_reindex, List.length_map] at h
  simpa only [List.map_map, Equiv.self_comp_symm, List.map_id_fun, id_eq, B] using h

theorem jsr_reindex :
    jsr (fun i => Matrix.reindex b b (A (a i))) = jsr A := by
  simp only [jsr, peak_reindex]

end StrictStability
