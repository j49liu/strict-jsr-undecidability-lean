module

public import StrictStability.EncodedTracks
public import StrictStability.Simulation
public import StrictStability.Consequences

/-! # The reduction from a single folding detector -/

@[expose] public section
namespace StrictStability

/-- All graph and decoder constructions are internal to this theorem. -/
theorem realization_of_folding (h : Approaches Paperfolding.Factor) : Affine.Realization := by
  obtain ⟨_,_,_,_,_,ends,mark,ls,hne,hl,hg⟩ := Simulation.universal
  exact MarkerPath.realization_of_detector ends mark ls hne hl hg h

theorem conclusions_of_folding (h : Approaches Paperfolding.Factor) :
    MainReduction ∧ Affine.FixedLine :=
  let r := realization_of_folding h
  ⟨Affine.main_of_realization r,Affine.fixedLine_of_realization r⟩

end StrictStability
