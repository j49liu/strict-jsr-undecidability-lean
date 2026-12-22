module

public import StrictStability.Aperiodicity

/-! The graph equivalence with genuine bi-infinite paperfolding sequences.
The single-track realization follows from the explicit analytic and cutting
hypotheses in the appendix. No theorem about an external matrix pair is used. -/

@[expose] public section
open scoped Matrix.Norms.Operator
namespace StrictStability
namespace Graph

variable {ι V : Type} (ends : ι → V × V) (ls : List (ι → List Bool))

/-- The starting point of each read is fixed by the successive output lengths.
There are no distinguished vertices and no boundary conditions on the phases. -/
def Admissible : Prop :=
  ∃ x : ℤ → ι, (∀ i, (ends (x i)).2 = (ends (x (i+1))).1) ∧ ∀ l ∈ ls, Track.Reads l x

theorem chain_iff (x : ℤ → ι) :
    (∀ i n, path ends (segment x i n)) ↔ ∀ i, (ends (x i)).2 = (ends (x (i+1))).1 := by
  have hc (i : ℤ) (n : ℕ) : segment x i (n+1) = x i :: segment x (i+1) n := by
    rw [Nat.add_comm, segment_add]
    simp [segment]
  constructor
  · intro h i
    simpa [path, hc, show ∀ i, segment x i 0 = [] from fun _ => rfl] using h i 2
  · intro h i n
    unfold path
    induction n generalizing i with
    | zero => simp [segment]
    | succ n ih =>
      rw [hc]
      cases n with
      | zero => simp [segment]
      | succ m =>
        have ht := ih (i+1)
        rw [hc] at ht
        rw [hc, List.isChain_cons_cons]
        exact ⟨h i,ht⟩

theorem admissible_iff (hl : ∀ l ∈ ls, ∀ i, l i ≠ []) :
    Admissible ends ls ↔ Admits (legal ends ls Paperfolding.Factor) := by
  constructor
  · rintro ⟨x,hx,hr⟩
    exact ⟨x,fun i n => ⟨(chain_iff ends x).mpr hx i n,
      fun l hm => (Track.reads_iff l x (hl l hm)).mp (hr l hm) i n⟩⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, (chain_iff ends x).mp (fun i n => (hx i n).1), fun l hm =>
      (Track.reads_iff l x (hl l hm)).mpr (fun i n => (hx i n).2 l hm)⟩

variable [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]

/-- The graph-to-matrix conclusion, conditional on a single rational folding pair. -/
theorem graph_reduction (hne : ls ≠ []) (hl : ∀ l ∈ ls, ∀ i, l i ≠ [])
    (h : Realizes Paperfolding.Factor) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D), Nonempty D ∧
      ∃ A : ι → Matrix D D ℝ, (∀ a, RationalNN (A a)) ∧ SchurWords A ∧
        (∃ K : ℝ, 0 < K ∧ ∀ w, ‖word A w‖ ≤ K) ∧ jsr A ≤ 1 ∧
        (jsr A = 1 ↔ Admissible ends ls) ∧ (jsr A < 1 ↔ ¬Admissible ends ls) := by
  obtain ⟨D, _, _, hd, A, hr, hs, hb, hu, he⟩ := matrix_reduction ends ls hne hl h
  rw [← admissible_iff ends ls hl] at he
  exact ⟨D, inferInstance, inferInstance, hd, A, hr, hs, hb, hu, he,
    ⟨fun hlt hp => hlt.ne (he.mpr hp), fun hn => lt_of_le_of_ne hu (mt he.mp hn)⟩⟩

end Graph

namespace Folding
variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  {F : ℝ → Cycle → ℝ} {s : ℕ → ℝ} {loss : ℕ → Signs → ℝ}
  {A : ℕ → Bool → Matrix d d ℝ} {C : ℝ}

/-- Sufficient estimates for the single-track hypothesis of the graph theorem. -/
theorem realizes_of_estimates (h : Represents F s loss) (hc : CutEstimates F)
    (hp : PieceCount) (hm : MatrixEstimates A loss C)
    (hr : ∀ a, RationalNN (A 0 a)) : Realizes Paperfolding.Factor := by
  have hd := detects_of_coefficient_cuts h hc hp hm
  exact ⟨d, inferInstance, inferInstance, inferInstance, A 0, hr, hd.folding_boundary.2, hd⟩

end Folding
end StrictStability
