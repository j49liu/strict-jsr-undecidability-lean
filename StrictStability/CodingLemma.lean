module

public import StrictStability.CodingExistence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A uniform positive binary encoding

Lemma 6.3 applies to every rational quadratic family in a fixed
neighborhood of the first coordinate projection. The order, code length
and neighborhood are chosen before the family. Both radius identities
and the Schur equivalence hold pointwise on the entire real interval. -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability.Coding

variable {m r : ℕ}

private theorem schur_relabel_iff {d : Type} [Fintype d] [DecidableEq d]
    (D : Bool → Matrix d d ℝ) :
    SchurWords (Affine.relabel D) ↔ SchurWords D := by
  refine ⟨fun h => ?_,fun h => Affine.schur_relabel h⟩
  let e := Fintype.equivFin d
  have he : (fun a => Matrix.reindex e.symm e.symm (Affine.relabel D (Affine.bit.symm a))) =
      D := by
    funext a
    ext i j
    simp [Affine.relabel, Matrix.reindex, e]
  exact he ▸ schur_reindex _ Affine.bit.symm e.symm h

/-- The sum of the three deviations in the perturbation estimate
can be controlled by a common bound on each one. -/
private theorem radius_for_parameters (m r : ℕ) [NeZero r] (ε : ℝ)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ (q : ℚ) (δ : ℝ), (q:ℝ) < ε ∧ 0 < δ ∧
      ∀ P : Fin m → Quadratic (Fin r), (∀ i, RationalQuadratic (P i)) →
      (∀ i, ‖(P i).B₀ - scale 0 0‖ < δ ∧ ‖(P i).B₁‖ < δ ∧ ‖(P i).B₂‖ < δ) →
      Nonempty (Parameters P q) := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
  have hq₀ : 0 < q := by exact_mod_cast hq
  have hq₁ : q < 1 := by exact_mod_cast hq'.trans he'
  obtain ⟨δ,hδ,hd⟩ := parameters_exist m (0 : Fin r) q hq₀ hq₁
  refine ⟨q,δ/3,hq',by positivity,fun P hp h => hd P hp ?_⟩
  intro i
  obtain ⟨h₀,h₁,h₂⟩ := h i
  linarith only [h₀,h₁,h₂]

/-- The actual code uses m+5 bits. Its states store two windows
of length m+5. The affine factors each have order 2r. -/
abbrev decoderOrder (m r : ℕ) := Fintype.card (State m × (Fin r ⊕ Fin r))

theorem decoderOrder_eq (m r : ℕ) :
    decoderOrder m r = 2^(2*(m+4)+2)*(r+r) := by
  simp [decoderOrder,State,Window]

theorem decoderOrder_pos (m r : ℕ) [NeZero r] : 0 < decoderOrder m r := Fintype.card_pos

/-- Storing the three endpoints with a common denominator gives
a single integer table that works for every real t in the interval. -/
theorem Parameters.table [NeZero m] [NeZero r] {P : Fin m → Quadratic (Fin r)}
    {q : ℚ} (p : Parameters P q) {ε : ℝ} (he : (q:ℝ) < ε) :
    ∃ X : RationalFamily.Data 3 (decoderOrder m r), ∀ t ∈ Set.Icc (0:ℝ) 1,
      let D := Affine.family X t
      (∀ a i j, (1 - ε) / decoderOrder m r < D a i j ∧ D a i j < (1 + ε) / decoderOrder m r) ∧
      jsr D ^ (m+5) = jsr (original P t) ∧
      jsr D = jsr (original P t) ^ (1 / ((m+5:ℕ) : ℝ)) ∧
      (SchurWords D ↔ SchurWords (original P t)) := by
  let C := pair P p.i p.u p.ω p.v (basis (Sum.inl p.i)) p.γ p.U
  have hc : Affine.Endpoints C :=
    ⟨pair_one _ _ _ _ _ _ _ _, pair_zero _ _ _ _ _ _ _ _, p.rational⟩
  obtain ⟨X,hX⟩ := hc.data
  refine ⟨X,fun t ht => ?_⟩
  obtain ⟨hn,hr,_,hs⟩ := uniform_transfer P p.i p.u p.ω p.v p.γ p.U p.hu p.hω p.hv
    p.ha p.small p.bound p.endpoint₀ p.endpoint₁ p.filler_le p.contraction ht.1 ht.2
  dsimp only
  rw [hX,Affine.jsr_relabel,schur_relabel_iff]
  refine ⟨?_,hr,?_,hs⟩
  · intro a i j
    let J := Fintype.equivFin (State m × (Fin r ⊕ Fin r))
    have hb := hn.entries (Affine.bit a) (J.symm i) (J.symm j)
    have hd : 0 < (decoderOrder m r : ℝ) := by exact_mod_cast decoderOrder_pos m r
    have hm := p.margin.trans he
    exact ⟨lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith only [hm]) hd) hb.1,
      lt_of_le_of_lt hb.2 (div_lt_div_of_pos_right (by linarith only [hm]) hd)⟩
  · rw [← hr,one_div,Real.pow_rpow_inv_natCast (jsr_nonneg _) (by omega)]

/-- Uniform version with the explicit order and code length.
The three tables encode the constant generator and the values at
zero and one of the affine generator, in that order. -/
theorem coding_table (r m : ℕ) [NeZero r] [NeZero m] (ε : ℝ)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Fin m → Quadratic (Fin r),
      (∀ i, RationalQuadratic (P i)) →
      (∀ i, ‖(P i).B₀ - scale 0 0‖ < δ ∧ ‖(P i).B₁‖ < δ ∧ ‖(P i).B₂‖ < δ) →
      ∃ X : RationalFamily.Data 3 (decoderOrder m r), ∀ t ∈ Set.Icc (0:ℝ) 1,
        let D := Affine.family X t
        (∀ a i j, (1 - ε) / decoderOrder m r < D a i j ∧ D a i j < (1 + ε) / decoderOrder m r) ∧
        jsr D ^ (m+5) = jsr (original P t) ∧
        jsr D = jsr (original P t) ^ (1 / ((m+5:ℕ) : ℝ)) ∧
        (SchurWords D ↔ SchurWords (original P t)) := by
  obtain ⟨q,δ,hq,hδ,h⟩ := radius_for_parameters m r ε he he'
  refine ⟨δ,hδ,fun P hp hd => ?_⟩
  obtain ⟨p⟩ := h P hp hd
  exact p.table hq

private theorem decoded_rational {d : ℕ} (X : RationalFamily.Data 3 d) (a : Fin 3) :
    RationalMatrix (RationalFamily.decode X a) := by
  intro i j
  refine ⟨(X.1 a i j : ℚ) / RationalFamily.denom X, ?_⟩
  simp [RationalFamily.decode]

/-- Lemma 6.3. Choose the dimension, exponent and tolerance before the
input polynomials. Both directions of the Schur condition follow from
the same coding. The first matrix is constant and the other two are
the endpoints of the affine generator. -/
theorem coding_lemma (r m : ℕ) [NeZero r] [NeZero m] (ε : ℝ)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ (d h : ℕ) (δ : ℝ), 0 < d ∧ 0 < h ∧ 0 < δ ∧
      ∀ P : Fin m → Quadratic (Fin r),
      (∀ i, RationalMatrix (P i).B₀ ∧ RationalMatrix (P i).B₁ ∧ RationalMatrix (P i).B₂) →
      (∀ i, max ‖(P i).B₀ - Matrix.single 0 0 1‖ (max ‖(P i).B₁‖ ‖(P i).B₂‖) < δ) →
      ∃ C B E : Matrix (Fin d) (Fin d) ℝ, RationalMatrix C ∧ RationalMatrix B ∧ RationalMatrix E ∧
        ∀ t ∈ Set.Icc (0:ℝ) 1,
          let D := fun a : Fin 2 => if a = 0 then C else (1-t) • B + t • E
          (∀ a i j, (1 - ε) / d < D a i j ∧ D a i j < (1 + ε) / d) ∧
          jsr D ^ h = jsr (original P t) ∧
          jsr D = jsr (original P t) ^ (1 / (h : ℝ)) ∧
          (SchurWords D ↔ SchurWords (original P t)) := by
  obtain ⟨δ,hδ,h⟩ := coding_table r m ε he he'
  refine ⟨decoderOrder m r,m+5,δ,decoderOrder_pos m r,by omega,hδ,fun P hp hd => ?_⟩
  have hzero : Matrix.single 0 0 (1:ℝ) = scale (0:Fin r) 0 := by
    ext i j
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · simp [hj,scale]
      simp [scale,Ne.symm hj]
    by_cases hij : i = j
    · subst j
      simp [scale,hi,Ne.symm hi]
    simp [scale,Ne.symm hi,hij]
  obtain ⟨X,hX⟩ := h P hp (by simpa only [max_lt_iff,hzero] using hd)
  exact ⟨_,_,_,decoded_rational X 0,decoded_rational X 1,decoded_rational X 2,hX⟩

end StrictStability.Coding
