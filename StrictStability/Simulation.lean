module

public import StrictStability.SimCenter
public import StrictStability.CounterMarked
public import StrictStability.EdgePolynomial

/-! The two-sided graph of Section 5 with the marker input of Section 6.
Its finite data are chosen once and for all, independently of the code. -/

@[expose] public section
namespace StrictStability.Simulation
open Nat.Partrec (Code)

theorem nonhalting : ∃ c : Code, ¬ Halts c := by
  classical
  by_contra! all
  apply ComputablePred.halting_problem 0
  change ComputablePred Halts
  exact ⟨inferInstance,(Computable.const true).of_eq (fun c => (decide_eq_true (all c)).symm)⟩

theorem universal :
    ∃ (m : ℕ) (_ : NeZero m) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (ends : Fin m → V × V) (mark : Fin m → Bool) (ls : List (Fin m → List Bool)),
      ls ≠ [] ∧ (∀ l ∈ ls, ∀ i, l i ≠ []) ∧ MarkerPath.Universal ends mark ls := by
  classical
  obtain ⟨D,S,Γ,_,_,_,T,d,θ,ready,machine⟩ := Queue.universal
  have ne : Nonempty (Edge T d θ) := by
    obtain ⟨c,hc⟩ := nonhalting
    have sol : Solution T d θ (Encodable.encode c + 8) := (machine c).mpr hc
    obtain ⟨e,_⟩ := ray (by omega) sol
    exact ⟨e 0⟩
  let _ := Fintype.ofFinite Vertex
  let _ := Fintype.ofFinite (Edge T d θ)
  let E := (Fintype.equivFin (Edge T d θ)).symm
  refine ⟨Fintype.card (Edge T d θ),NeZero.of_pos Fintype.card_pos,Vertex,
    inferInstance,inferInstance,ends E,flag E,tracks E,tracks_nonempty E,
    outputs_nonempty E,?_⟩
  intro c
  exact (admissible_iff_solution E ready (N := Encodable.encode c + 8) (by omega)).trans
    (machine c)

end StrictStability.Simulation
