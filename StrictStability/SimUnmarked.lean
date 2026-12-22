module

public import StrictStability.Simulation

/-! Proposition 5.1 without input marks. A single extra state bit forces
alternation. At spacing two every parent label requires the same bit, so
the input condition places no further restriction on a labeling. -/

@[expose] public section
namespace StrictStability.Simulation
open Queue

variable {D S Γ ι : Type} {T : Table D S Γ} {d : Initial D}

/-- Two-sided alternation is the spacing-two condition. -/
theorem alternating_marks (mark : ι → Bool) (x : ℤ → ι) :
    MarkerPath.PeriodicMarks mark 1 x ↔ ∀ t, (!mark (x t)) = mark (x (t+1)) := by
  constructor
  · rintro ⟨r,_,hr⟩ t
    rw [Bool.eq_iff_iff,Bool.not_eq_true',← Bool.not_eq_true,hr,hr]
    change ¬ t%2 = (r:ℤ)%2 ↔ (t+1)%2 = (r:ℤ)%2
    omega
  · intro h
    let r : ℕ := if mark (x 0) then 0 else 1
    let p (t : ℤ) := mark (x t) = true ↔ t%2 = (r:ℤ)%2
    have init : p 0 := by
      cases eq : mark (x 0) <;> simp [p,r,eq]
    have step (t : ℤ) : p (t+1) ↔ p t := by
      unfold p
      rw [← h t, Bool.not_eq_true',← Bool.not_eq_true]
      have e : (t+1)%2 = (r:ℤ)%2 ↔ ¬ t%2 = (r:ℤ)%2 := by omega
      rw [e,not_iff_not]
    have add (t : ℤ) (n : ℕ) : p (t+n) ↔ p t := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,← add_assoc,step,ih]
    refine ⟨r,by unfold r; split <;> decide,fun t => ?_⟩
    apply (add t (-t).toNat).mp
    rw [show t+((-t).toNat:ℤ) = 0+(t.toNat:ℤ) by omega,add]
    exact init

abbrev PlainEdge (T : Table D S Γ) (d : Initial D) := Edge T d (fun _ => true)

/-- The source bit and target bit of an edge are opposite. -/
def plainEnds (E : ι ≃ PlainEdge T d) (i : ι) :=
  (((E i).src,(E i).mark),((E i).dst,!(E i).mark))

theorem plain_path [Fintype D] (E : ι ≃ PlainEdge T d) :
    Graph.Admissible (plainEnds E) (tracks E) ↔
      MarkerPath.Admissible (ends E) (flag E) 1 (tracks E) := by
  constructor
  · rintro ⟨x,h,reads⟩
    exact ⟨x,fun t => congrArg Prod.fst (h t),
      (alternating_marks _ _).mpr (fun t => congrArg Prod.snd (h t)),reads⟩
  · rintro ⟨x,h,m,reads⟩
    exact ⟨x,fun t => Prod.ext (h t) ((alternating_marks _ _).mp m t),reads⟩

theorem unmarked_iff [Fintype D] [Finite ι] (E : ι ≃ PlainEdge T d) (ready : T.Ready d) :
    Graph.Admissible (plainEnds E) (tracks E) ↔ ∃ a, T.Labeling d a := by
  rw [plain_path]
  change MarkerPath.Admissible _ _ (period 1 - 1) _ ↔ _
  rw [admissible_iff_solution E ready (by decide)]
  exact ⟨fun ⟨a,h,_⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨a,h,fun _ lo => iff_of_true rfl lo⟩⟩

/-- The graph can be presented with a nonempty edge alphabet even if
the set of locally valid records is empty. In that case a single edge
with distinct endpoints cannot occur in a bi-infinite path. -/
theorem unmarked [Fintype D] (ready : T.Ready d) :
    ∃ (m : ℕ) (_ : NeZero m) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (ends : Fin m → V × V) (ls : List (Fin m → List Bool)),
      ls ≠ [] ∧ (∀ l ∈ ls, ∀ i, l i ≠ []) ∧
      (Graph.Admissible ends ls ↔ ∃ a, T.Labeling d a) := by
  classical
  let _ := Fintype.ofFinite Vertex
  let _ := Fintype.ofFinite (PlainEdge T d)
  cases isEmpty_or_nonempty (PlainEdge T d) with
  | inl empty =>
    refine ⟨1,inferInstance,Bool,inferInstance,inferInstance,fun _ => (false,true),
      [fun _ => [false]],by simp,by simp,?_⟩
    constructor
    · rintro ⟨x,h,_⟩
      exact Bool.noConfusion (h 0)
    · rintro ⟨a,ha⟩
      obtain ⟨e,_⟩ := ray (N := 1) (by decide) (T := T) (d := d) (θ := fun _ => true)
        ⟨a,ha,fun _ lo => iff_of_true rfl lo⟩
      exact isEmptyElim (e 0 : PlainEdge T d)
  | inr ne =>
    let E := (Fintype.equivFin (PlainEdge T d)).symm
    exact ⟨_,NeZero.of_pos Fintype.card_pos,Vertex × Bool,inferInstance,inferInstance,
      plainEnds E,tracks E,tracks_nonempty E,outputs_nonempty E,unmarked_iff E ready⟩

end StrictStability.Simulation
