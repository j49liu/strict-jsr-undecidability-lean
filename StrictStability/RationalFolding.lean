module

public import StrictStability.SixRows
public import StrictStability.FoldingPolynomial

/-! # A rational polynomial family of order 27648 -/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Realization

open Descent Identity

def PolynomialPair (f : Factors) : Prop :=
  ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (i : d)
      (Q : ℝ → Bool → Matrix d d ℝ), Fintype.card d = 27648 ∧ PolyRat Q ∧
    (∀ b, Q 0 b = Matrix.single i i 1) ∧
    ∀ x : ℚ, 0 < (x:ℝ) → (x:ℝ) < 1 → ∀ w : Signs,
      Real.log (spectralRadius ℂ ((word (Q x) w).map Complex.ofReal)).toReal =
        f.F ((x:ℝ)^2) w

theorem descent_of_rows {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [IsGalois ℚ K] [Algebra K ℂ] [CharZero K] (f : Factors)
    (h1 : ∃ ζ : K, IsPrimitiveRoot ζ 1) (h3 : ∃ ζ : K, IsPrimitiveRoot ζ 3)
    (h9 : ∃ ζ : K, IsPrimitiveRoot ζ 9) : PolynomialPair f := by
  obtain ⟨d,_,_,ρ,i,V,hcard,hi,hv,hz,ha,hr⟩ := six_rows f h1 h3 h9
  obtain ⟨Q,hp,h0,h⟩ := polynomial_descent ρ i hi V hv hz ha
  refine ⟨d,_,_,i,Q,hcard,hp,h0,fun x hx hx' w => ?_⟩
  rw [h]
  exact (congrArg Real.log (hr x hx hx' w)).trans (Real.log_exp _)

theorem polynomial_pair (f : Factors) : PolynomialPair f := by
  classical
  let S := (↑({1,3,9} : Finset ℕ) : Set ℕ)
  let K := IntermediateField.adjoin ℚ {b : ℂ | ∃ n ∈ S, n ≠ 0 ∧ b^n = 1}
  let : IsCyclotomicExtension S ℚ K :=
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot S ℚ ℂ
      (fun n _ hn => ⟨_,Complex.isPrimitiveRoot_exp n hn⟩)
  let : Finite S := by unfold S; infer_instance
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional S ℚ K
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois S ℚ K
  exact descent_of_rows f
    (IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K (show 1 ∈ S by simp [S]) (by decide))
    (IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K (show 3 ∈ S by simp [S]) (by decide))
    (IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K (show 9 ∈ S by simp [S]) (by decide))

end StrictStability.Folding.Realization
