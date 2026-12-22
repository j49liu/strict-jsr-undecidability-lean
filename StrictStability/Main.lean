module

public import StrictStability.FoldingDetector
public import StrictStability.FullConsequences

/-! # Undecidability of strict stability on a fixed positive rational line -/

@[expose] public section
namespace StrictStability

/-- A single family simulates all program codes for each rational tolerance. -/
theorem realization : Affine.Realization :=
  realization_of_folding Folding.approaches

/-- Theorems 1.1 and 1.2 together with the promise and quantitative
consequences on the very same affine family. -/
theorem all_conclusions : AllConclusions :=
  all_of_realization realization

theorem main_reduction : MainReduction := all_conclusions.main

theorem fixed_line : Affine.FixedLine := all_conclusions.fixed

end StrictStability
