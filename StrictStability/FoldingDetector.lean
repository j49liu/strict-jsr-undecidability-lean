module

public import StrictStability.FoldingExpansion
public import StrictStability.PositiveFolding
public import StrictStability.PolynomialComputation

/-! # The paperfolding detector, with its dimension and effective parameter -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability.Folding
open Descent Coding

/-- Both matrices are strictly positive, the joint radius equals one,
and every nonempty product is Schur. The last bound counts every
forbidden start, including overlapping occurrences and short suffixes. -/
structure Clock {d : Type} [Fintype d] [DecidableEq d] (A : Bool → Matrix d d ℝ) : Prop where
  rational : ∀ b, RationalMatrix (A b)
  positive : ∀ b i j, 0 < A b i j
  radius_one : jsr A = 1
  schur : SchurWords A
  detects : Detects A Paperfolding.Factor
  occurrences : ∀ l : ℕ, 0 < l → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℕ, ∀ w, δ ≤ ‖word A w‖ → starts Paperfolding.Factor l w ≤ C

/-- Proposition 2.2. Each of the finitely many entries is given by
a fixed rational polynomial and has a primitive recursive evaluator.
The parameter interval includes all positive rationals up to 10⁻²⁰. -/
theorem clock_family :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (i : d)
      (V A : ℝ → Bool → Matrix d d ℝ), Fintype.card d = 27648 ∧
      PolyRat V ∧ (∀ b, V 0 b = Matrix.single i i 1) ∧
      (∀ t, A t = conjugate (V t) (basis i)) ∧ PolyRat A ∧
      (∀ b j k, ∃ f : ℕ × ℕ → (ℕ × ℕ) × ℕ, Primrec f ∧ ∀ z : ℕ × ℕ, 0 < z.2 →
        0 < (f z).2 ∧ A ((z.1:ℝ)/z.2) b j k = (((f z).1.1:ℝ) - (f z).1.2) / (f z).2) ∧
      ∀ x : ℚ, 0 < x → x ≤ 1 → Clock (A x) := by
  obtain ⟨f⟩ := Identity.factors_exist
  obtain ⟨d,_,_,i,Q,hc,hp,h0,hr⟩ := Realization.polynomial_pair f
  have hd := detects_near_zero i hp h0 f ⟨1,one_pos,hr⟩ f.cutEstimates piece_count
  obtain ⟨V,hv,hz,h⟩ := positive_family hp i h0 hd
  have ha := hv.positive_basis i
  refine ⟨d,_,_,i,V,_,hc,hv,hz,fun _ => rfl,ha,ha.computable,fun x hx hx' => ?_⟩
  obtain ⟨hpos,hdet⟩ := h x hx hx'
  exact ⟨ha.rational x,hpos,hdet.folding_boundary.1,hdet.folding_boundary.2,
    hdet,overlapping hdet⟩

/-- The decoder uses the common projection coordinates. -/
theorem approaches : Approaches Paperfolding.Factor := by
  obtain ⟨f⟩ := Identity.factors_exist
  obtain ⟨_,_,_,i,_,_,hp,h0,hr⟩ := Realization.polynomial_pair f
  exact approaches_of_polynomial i hp h0 f ⟨1,one_pos,hr⟩ f.cutEstimates piece_count

end StrictStability.Folding
