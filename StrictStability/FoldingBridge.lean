module

public import StrictStability.FoldingPaper
public import StrictStability.FoldingLoss
public import StrictStability.Spectral

/-!
# Connecting the cyclic coefficient estimate to the matrix detector

A nonempty list is given its periodic extension. The combinatorial
cut count in units of defects then yields the cut count in units of
spectral loss needed for the matrix argument.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding

open scoped Matrix.Norms.Operator

/-- A list read periodically, starting at its zeroth letter. -/
def Cycle.ofList (w : Signs) (hw : w ≠ []) : Cycle where
  len := w.length
  pos := List.length_pos_iff.mpr hw
  u i := w[i % w.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hw))
  periodic := by intro i; simp

/-- The combinatorial statement follows in the manuscript by keeping
at most B_* folded pieces and discarding at most 8 B_* signs, or by
retaining one whole rotated word when B_* vanishes. -/
def PieceCount : Prop :=
  ∀ (w : Signs) (hw : w ≠ []), ∃ (u v : Signs) (ps : List Piece),
    w = u ++ v ∧ expandAll ps = v ++ u ∧
    (ps.length : ℝ) ≤ 1 + 9 * (Cycle.ofList w hw).defects ∧ ∀ p ∈ ps, p.Valid

/-- The same log radius on a cycle and on its linear representative,
evaluated at a sequence of small parameters. -/
structure Represents (F : ℝ → Cycle → ℝ) (s : ℕ → ℝ)
    (loss : ℕ → Signs → ℝ) : Prop where
  small : ∀ n, Small (s n)
  eq : ∀ n w hw, loss n w = -F (s n) (Cycle.ofList w hw)

variable {F : ℝ → Cycle → ℝ} {s : ℕ → ℝ} {loss : ℕ → Signs → ℝ}

theorem Represents.positive (h : Represents F s loss) (hc : CutEstimates F)
    (n : ℕ) (w : Signs) (hw : w ≠ []) : 0 < loss n w := by
  rw [h.eq n w hw]
  exact neg_pos.mpr (strict_loss hc _ _ (h.small n)).1

theorem Represents.fewCuts (h : Represents F s loss) (hc : CutEstimates F)
    (hp : PieceCount) (he : ∀ n, loss n [] = 0) : FewCuts loss := by
  intro n
  have hs := (h.small n).1
  have hv : 0 < s n ^ 8 := pow_pos hs _
  refine ⟨18 / (s n)^8, by positivity, fun w => ?_⟩
  by_cases hw : w = []
  · subst w
    exact ⟨[], [], [], rfl, rfl, by simp [he], by simp⟩
  obtain ⟨u,v,ps,hw',he',hl,hv'⟩ := hp w hw
  refine ⟨u,v,ps,hw',he',hl.trans (add_le_add le_rfl ?_),hv'⟩
  rw [h.eq n w hw, div_mul_eq_mul_div, le_div_iff₀ hv]
  linarith only [(strict_loss hc (Cycle.ofList w hw) (s n) (h.small n)).2]

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  {A : ℕ → Bool → Matrix d d ℝ} {C : ℝ}

theorem detects_of_coefficient_cuts (h : Represents F s loss) (hc : CutEstimates F)
    (hp : PieceCount) (hm : MatrixEstimates A loss C) :
    Detects (A 0) Paperfolding.Factor :=
  Paperfolding.detects hm (h.fewCuts hc hp hm.empty)

omit [Nonempty d] in
/-- For a spectral loss, concatenating k copies of a word multiplies
the loss by k. This converts pointwise strict loss to a Schur product
without requiring any uniform lower bound on the loss. -/
theorem schur_of_loss (h : Represents F s loss) (hc : CutEstimates F)
    (hm : MatrixEstimates A loss C) (n : ℕ) (w : Signs) (hw : w ≠ [])
    (hrepeat : ∀ k, loss n (List.replicate k w).flatten = k * loss n w) :
    ∀ z ∈ spectrum ℂ ((word (A n) w).map Complex.ofReal), ‖z‖ < 1 := by
  have hp := h.positive hc n w hw
  obtain ⟨k,hk⟩ := exists_nat_gt (C / loss n w)
  have hk' : 0 < (k : ℝ) := lt_of_le_of_lt (div_nonneg hm.constant hp.le) hk
  have hwk (m : ℕ) : word (A n) (List.replicate m w).flatten = word (A n) w ^ m := by
    induction m with
    | zero => simp
    | succ m ih => simp only [List.replicate_succ, List.flatten_cons, word_append, ih, pow_succ']
  apply (schur_iff_exists_norm_pow_lt_one _).mpr
  refine ⟨k, by exact_mod_cast hk', ?_⟩
  rw [← hwk]
  apply (hm.upper n _).trans_lt
  rw [hrepeat, Real.exp_lt_one_iff, sub_neg]
  exact (div_lt_iff₀ hp).mp hk

end StrictStability.Folding
