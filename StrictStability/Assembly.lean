module

public import StrictStability.EdgePolynomial
public import StrictStability.Package

/-!
# Assembling the strict-stability reduction

The inputs in this file refer to a graph, a physical detector and
finitely many matrix inequalities. None includes a stability test for a
binary family or any assertion about decidability.
-/

@[expose] public section
noncomputable section
namespace StrictStability
open Nat.Partrec (Code)
open scoped Matrix.Norms.Operator

namespace Coding

variable {m : ℕ} {d : Type} [Fintype d] [DecidableEq d]

/-- The estimates left to prove in the existence part of Lemma 6.3.
Rationality and entry bounds are needed only at the endpoints. -/
structure Parameters (P : Fin m → Quadratic d) (ε : ℚ) where
  i : d
  u : ℝ
  ω : ℝ
  v : ℝ
  γ : ℝ
  U : (Matrix (State m × (d ⊕ d)) (State m × (d ⊕ d)) ℝ)ˣ
  a : ℝ
  b : ℝ
  margin : b < ε
  hu : u ≠ 0
  hω : ω ≠ 0
  hv : v ≠ 0
  ha : 0 < a
  small : a < 1
  bound : ∀ j, ‖(P j).B₀ - scale i 0‖ + ‖(P j).B₁‖ + ‖(P j).B₂‖ ≤
    tolerance (Sum.inl i : d ⊕ d) a
  endpoint₀ : Near (pair P i u ω v (basis (Sum.inl i)) γ U 0) b
  endpoint₁ : Near (pair P i u ω v (basis (Sum.inl i)) γ U 1) b
  filler_le : γ ≤ 1
  contraction : (1 - γ) * ((1+a)/(1-a)) < 1-a
  rational :
    let D := pair P i u ω v (basis (Sum.inl i)) γ U
    RationalNN (D 0 true) ∧ RationalNN (D 0 false) ∧ RationalNN (D 1 false)

variable [NeZero m] [Nonempty d] {P : Fin m → Quadratic d} {ε : ℚ} {s : ℕ}

/-- Retaining the output index type makes the dimension independent of the tolerance. -/
theorem Parameters.compileAtOrder (p : Parameters P ε)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, jsr (original P t) ≤ 1 ∧ SchurWords (original P t))
    (hs : ∀ c : Nat.Partrec.Code, Halts c ↔
      jsr (original P (((4:ℝ)^s)⁻¹ ^ Affine.spacing (Encodable.encode c))) < 1) :
    ∃ X : RationalFamily.Data 3 (Fintype.card (State m × (d ⊕ d))),
      Affine.Controlled ε X ∧ Affine.Simulates X s := by
  let D := pair P p.i p.u p.ω p.v (basis (Sum.inl p.i)) p.γ p.U
  have he : Affine.Endpoints D :=
    ⟨pair_one _ _ _ _ _ _ _ _, pair_zero _ _ _ _ _ _ _ _, p.rational⟩
  have ht := fun {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) =>
    uniform_transfer P p.i p.u p.ω p.v p.γ p.U p.hu p.hω p.hv p.ha p.small p.bound
      p.endpoint₀ p.endpoint₁ p.filler_le p.contraction h h'
  refine Affine.package p.margin he ?_ ?_
  · intro t h
    obtain ⟨hb, hr, _, hw⟩ := ht h.1 h.2
    have hj := hc t h
    refine ⟨hb, ?_, hw.mpr hj.2⟩
    exact (pow_le_one_iff_of_nonneg (jsr_nonneg (D t)) (show m+5 ≠ 0 by omega)).mp
      (hr.le.trans hj.1)
  · intro c
    have hm := Affine.interval (Affine.address s (Encodable.encode c))
    rw [Affine.address_spec] at hm
    exact (hs c).trans (ht hm.1.le hm.2).2.2.1.symm

theorem Parameters.compile (p : Parameters P ε)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, jsr (original P t) ≤ 1 ∧ SchurWords (original P t))
    (hs : ∀ c : Code, Halts c ↔
      jsr (original P (((4:ℝ)^s)⁻¹ ^ Affine.spacing (Encodable.encode c))) < 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ X : RationalFamily.Data 3 n, Affine.Controlled ε X ∧
      Affine.Simulates X s := by
  exact ⟨_, Fintype.card_pos, p.compileAtOrder hc hs⟩

end Coding

namespace MarkerPath

variable {m : ℕ} [NeZero m] {V : Type} [Fintype V] [DecidableEq V]
  (ends : Fin m → V × V) (mark : Fin m → Bool) (ls : List (Fin m → List Bool))

/-- The analytic and finite-dimensional hypotheses needed for a given
graph. The choice of bases and scalar parameters can depend on ε. -/
def EncodableTracks : Prop :=
  ∀ ε : ℚ, 0 < ε → ε < 1 →
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d), Nonempty d ∧
      ∃ A : Fin m → Matrix d d ℝ, Detects A (Physical ls) ∧ SchurWords A ∧
        ∃ s : ℕ, 0 < s ∧ ∃ η ∈ Set.Ioc (0:ℝ) 1,
          Nonempty (Coding.Parameters (polynomial ends mark η ((4:ℝ)^s)⁻¹ A) ε)

theorem realization (hl : ∀ l ∈ ls, ∀ i, l i ≠ [])
    (hg : Universal ends mark ls) (hp : EncodableTracks ends mark ls) :
    Affine.Realization := by
  intro ε he he'
  obtain ⟨d,_,_,_,A,hd,hw,s,hs,η,hη,⟨p⟩⟩ := hp ε he he'
  obtain ⟨hc,ht⟩ := polynomial_simulation ends mark ls hl hg hs hη hd hw
  obtain ⟨n,hn,X,hX,hS⟩ := p.compile hc ht
  exact ⟨n,hn,X,hX,s,hs,hS⟩

/-- Both main conclusions under the two outstanding construction hypotheses. -/
theorem conclusions (hl : ∀ l ∈ ls, ∀ i, l i ≠ [])
    (hg : Universal ends mark ls) (hp : EncodableTracks ends mark ls) :
    MainReduction ∧ Affine.FixedLine :=
  let h := realization ends mark ls hl hg hp
  ⟨Affine.main_of_realization h, Affine.fixedLine_of_realization h⟩

end MarkerPath
end StrictStability
