module

public import StrictStability.FoldingDetector
public import StrictStability.MarkerPeriod

/-! Ordinary and marked graph families obtained from the positive rational
paperfolding detector. The detector can be fixed before the graph is given. -/

@[expose] public section
namespace StrictStability
open scoped Matrix.Norms.Operator

theorem Folding.realizes : Realizes Paperfolding.Factor := by
  obtain ⟨D,_,_,i,_,A,_,_,_,_,_,_,clock⟩ := Folding.clock_family
  have h := clock 1 one_pos le_rfl
  refine ⟨D,inferInstance,inferInstance,⟨i⟩,A ((1:ℚ):ℝ),?_,h.schur,h.detects⟩
  intro b j k
  obtain ⟨q,hq⟩ := h.rational b j k
  have hp := (h.positive b j k).le
  rw [hq] at hp
  exact ⟨q,by exact_mod_cast hp,hq⟩

variable {ι V : Type} [Fintype ι] [Nonempty ι] [Fintype V] [DecidableEq V]

/-- Proposition 2.3 for an arbitrary nonempty finite edge alphabet, with
nonempty words on every track. Both directions use two-sided paths. -/
theorem Graph.folding_reduction (ends : ι → V × V) (ls : List (ι → List Bool))
    (hne : ls ≠ []) (hl : ∀ l ∈ ls, ∀ i, l i ≠ []) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D), Nonempty D ∧
      ∃ A : ι → Matrix D D ℝ, (∀ a, RationalNN (A a)) ∧ SchurWords A ∧
        (∃ K : ℝ, 0 < K ∧ ∀ w, ‖word A w‖ ≤ K) ∧ jsr A ≤ 1 ∧
        (jsr A = 1 ↔ Admissible ends ls) ∧ (jsr A < 1 ↔ ¬ Admissible ends ls) :=
  graph_reduction ends ls hne hl Folding.realizes

/-- One family of physical track matrices handles every mark spacing.
There are k unmarked steps between successive marks. -/
theorem MarkerPath.folding_reduction (ends : ι → V × V) (mark : ι → Bool)
    (ls : List (ι → List Bool)) (hne : ls ≠ []) (hl : ∀ l ∈ ls, ∀ i, l i ≠ []) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D), Nonempty D ∧
      ∃ A : ι → Matrix D D ℝ, (∀ a, RationalNN (A a)) ∧ SchurWords A ∧
        Detects A (Physical ls) ∧
        ∀ β ∈ Set.Ioc (0:ℝ) (1/4), ∀ η ∈ Set.Ioc (0:ℝ) 1,
          (∀ t ∈ Set.Icc (0:ℝ) 1, jsr (edge ends mark η β t A) ≤ 1 ∧
            SchurWords (edge ends mark η β t A)) ∧
          (∀ k, (jsr (edge ends mark η β (Marker.address β k) A) = 1 ↔
            Admissible ends mark k ls) ∧
            (jsr (edge ends mark η β (Marker.address β k) A) < 1 ↔
              ¬ Admissible ends mark k ls)) :=
  marked_graph_reduction ends mark ls hne hl Folding.realizes

end StrictStability
