module

public import StrictStability.Assembly
public import StrictStability.CodingPerturbation

/-! Existence of all the binary coding parameters in Lemma 6.3. The
tolerance depends on the alphabet, the matrix dimension, the distinguished
coordinate and the target precision. It is independent of the input letters. -/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.Operator
namespace StrictStability.Coding

theorem quarter_contraction {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    (1 - γ) * ((1 + γ/4)/(1 - γ/4)) < 1 - γ/4 := by
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < 1 - γ/4)]
  nlinarith [sq_nonneg γ]

variable {d : Type} [Fintype d] [DecidableEq d]

theorem parameters_exist (m : ℕ) (i : d) (ε : ℚ) (he : 0 < ε) (he' : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Fin m → Quadratic d,
      (∀ j, RationalMatrix (P j).B₀ ∧ RationalMatrix (P j).B₁ ∧ RationalMatrix (P j).B₂) →
      (∀ j, ‖(P j).B₀ - scale i 0‖ + ‖(P j).B₁‖ + ‖(P j).B₂‖ ≤ δ) →
      Nonempty (Parameters P ε) := by
  let b := (ε:ℝ) / 2
  have he₀ : 0 < (ε:ℝ) := by exact_mod_cast he
  have he₁ : (ε:ℝ) < 1 := by exact_mod_cast he'
  have hb : 0 < b := half_pos he₀
  have hm : b < ε := half_lt_self he₀
  have hb' := hm.trans he₁
  obtain ⟨U,hU,hinside⟩ := outer_inside (m+4) (Sum.inl i : d ⊕ d) hb
  obtain ⟨n,h₀,h₁⟩ := scalar_inside (m := m) U i hinside
  let q := shrink n
  let γ := (q:ℝ)
  have hg : 0 < γ := shrink_pos n
  have hg' : γ ≤ 1 := shrink_le_one n
  have ha : 0 < γ/4 := by positivity
  obtain ⟨δ,hδ,hd⟩ := coefficients_inside (m := m) U i γ γ γ γ b h₀ h₁
  refine ⟨min δ (tolerance (Sum.inl i : d ⊕ d) (γ/4)),
    lt_min hδ (tolerance_pos _ ha), ?_⟩
  intro P hr hp
  obtain ⟨hD₀,hD₁⟩ := hd P (fun j => (hp j).trans (min_le_left _ _))
  have hn₀ := hD₀.near hb hb'
  have hn₁ := hD₁.near hb hb'
  refine ⟨⟨i,γ,γ,γ,γ,U,γ/4,b,hm,hg.ne',hg.ne',hg.ne',ha,by linarith,
    (fun j => (hp j).trans (min_le_right _ _)),hn₀,hn₁,hg',
    quarter_contraction hg hg',?_⟩⟩
  have ht (t : ℚ) (c : Bool) :=
    rational_pair (P := P) hr i q q q q t hU c
  have ht₀ (c : Bool) : RationalMatrix
      (pair P i γ γ γ (basis (Sum.inl i)) γ U 0 c) := by
    simpa only [Rat.cast_zero] using ht 0 c
  have ht₁ : RationalMatrix (pair P i γ γ γ (basis (Sum.inl i)) γ U 1 false) := by
    simpa only [Rat.cast_one] using ht 1 false
  exact ⟨(ht₀ true).toNN (hn₀.ratio.nonneg true),
    (ht₀ false).toNN (hn₀.ratio.nonneg false), ht₁.toNN (hn₁.ratio.nonneg false)⟩

end StrictStability.Coding
