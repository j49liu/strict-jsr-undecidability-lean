module

public import StrictStability.CodingSimilarity
public import StrictStability.MarkerPeriod

/-! # Physical tracks near a coordinate projection

Tensoring tracks and replacing a letter by a nonempty word preserve
the common limiting projection in suitable coordinates. -/

@[expose] public section
noncomputable section
open Filter
open scoped Kronecker Topology Matrix.Norms.Operator
namespace StrictStability

open Coding

variable {ι κ d e : Type}

def Approaches (F : List ι → Prop) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (i : D) (A : ℕ → ι → Matrix D D ℝ),
    (∀ n a, RationalMatrix (A n a)) ∧ (∀ n, SchurWords (A n)) ∧
      (∀ n, Detects (A n) F) ∧ ∀ a, Tendsto (fun n => A n a) atTop (𝓝 (scale i 0))

theorem limit_tensor {A : ℕ → Matrix d d ℝ} {B : ℕ → Matrix e e ℝ}
    {U : Matrix d d ℝ} {V : Matrix e e ℝ} (ha : Tendsto A atTop (𝓝 U))
    (hb : Tendsto B atTop (𝓝 V)) :
    Tendsto (fun n => A n ⊗ₖ B n) atTop (𝓝 (U ⊗ₖ V)) := by
  apply matrix_limit
  intro i j
  exact (limit_entry ha i.1 j.1).mul (limit_entry hb i.2 j.2)

namespace Approaches

variable {F G : List ι → Prop}

theorem inter (h : Approaches F) (g : Approaches G) :
    Approaches (fun w => F w ∧ G w) := by
  obtain ⟨D,_,_,i,A,hr,_,hd,ht⟩ := h
  obtain ⟨E,_,_,j,B,hq,hs,hg,hu⟩ := g
  let _ : Nonempty D := ⟨i⟩
  let _ : Nonempty E := ⟨j⟩
  refine ⟨D × E, inferInstance, inferInstance, (i,j), fun n a => A n a ⊗ₖ B n a,
    fun n a => (hr n a).tensor (hq n a),?_,fun n => (hd n).tensor (hg n),?_⟩
  · intro n w hw
    rw [tensor_word]
    obtain ⟨C,_,hc⟩ := (hd n).bounded
    exact tensor_schur_of_bounded (C := C) (fun k => by rw [← word_copies]; exact hc _)
      (hs n w hw)
  · intro a
    rw [← tensor_scale]
    exact limit_tensor (ht a) (hu a)

theorem substitute [Fintype κ] (h : Approaches F) (l : κ → List ι) (hl : ∀ a, l a ≠ []) :
    Approaches (fun w => F (w.flatMap l)) := by
  obtain ⟨D,_,_,i,A,hr,hs,hd,ht⟩ := h
  refine ⟨D,inferInstance,inferInstance,i,fun n a => word (A n) (l a),?_,?_,
    fun n => (hd n).substitute l,?_⟩
  · intro n a
    dsimp only
    induction l a with
    | nil => rw [word_nil]; exact RationalMatrix.one
    | cons x xs ih => rw [word_cons]; exact (hr n x).mul ih
  · intro n w hw
    rw [Detects.substitute_word]
    apply hs n
    cases w with
    | nil => contradiction
    | cons a w => simp [hl a]
  · intro a
    have hp : scale i 0 * scale i 0 = scale i 0 := by
      rw [scale,Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      by_cases h : j = i <;> simp [h]
    dsimp only
    have he := hl a
    generalize l a = w at *
    induction w with
    | nil => contradiction
    | cons x xs ih =>
      simp only [word_cons]
      by_cases e : xs = []
      · simpa [e] using ht x
      simpa only [hp] using (ht x).mul (ih e)

theorem all_tracks [Fintype κ] (h : Approaches F)
    (ls : List (κ → List ι)) (hne : ls ≠ []) (hl : ∀ l ∈ ls, ∀ i, l i ≠ []) :
    Approaches (fun w => ∀ l ∈ ls, F (w.flatMap l)) := by
  induction ls with
  | nil => contradiction
  | cons l ls ih =>
    have ht := h.substitute l (hl l List.mem_cons_self)
    by_cases he : ls = []
    · simpa [he] using ht
    have hg := ih he (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    simpa only [List.forall_mem_cons] using ht.inter hg

end Approaches
end StrictStability
