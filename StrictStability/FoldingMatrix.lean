module

public import StrictStability.FoldingLanguage

/-!
# From folded products to detection of a language

This module proves the analytic estimates required in FoldingLanguage.
The remaining assumptions concern one-step matrices, the exact folding
identity, and the two combinatorial decompositions of a word.
-/

@[expose] public section
noncomputable section

namespace StrictStability.Folding

open scoped Matrix.Norms.Operator

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Input identities for matrices at the successive squared parameters.
The loss of a nonempty word represents minus the log spectral radius. -/
structure MatrixEstimates (A : ℕ → Bool → Matrix d d ℝ)
    (loss : ℕ → Signs → ℝ) (C : ℝ) : Prop where
  constant : 0 ≤ C
  positive : ∀ n x, Entrywise (A n x)
  rows : ∀ n x i, 1/2 ≤ rowsum (A n x) i
  nonneg : ∀ n w, 0 ≤ loss n w
  empty : ∀ n, loss n [] = 0
  rotate : ∀ n u v, loss n (u ++ v) = loss n (v ++ u)
  fold : ∀ n w, Even w.length → loss n (insertSigns false w) = loss (n+1) w
  compare : ∀ n w, Real.exp (-loss n w) ≤ ‖word (A n) w‖ ∧
    ‖word (A n) w‖ ≤ Real.exp (C * (1/2)^n - loss n w)

/-- Each retained piece has the form D(v). The other pieces are
single signs discarded by the cutting lemma. -/
def Piece.Valid (p : Piece) : Prop :=
  p.coarse = [] ∨ (p.first = false ∧ Even p.coarse.length)

/-- Only the number of pieces is bounded here. No assumption on the
total loss of the shorter words is needed. -/
def FewCuts (loss : ℕ → Signs → ℝ) : Prop :=
  ∀ n, ∃ K : ℝ, 0 ≤ K ∧ ∀ w : Signs, ∃ (u v : Signs) (ps : List Piece),
    w = u ++ v ∧ expandAll ps = v ++ u ∧
    (ps.length : ℝ) ≤ 1 + K * loss n w ∧ ∀ p ∈ ps, p.Valid

/-- An allowed factor extends to D(v) with v an allowed factor at most
three signs longer than half the original length. -/
def ExtendsIntoFold (F : Signs → Prop) : Prop :=
  ∀ w, F w → 6 < w.length → ∃ v, F v ∧ v.length ≤ w.length / 2 + 3 ∧
    Even v.length ∧ w <:+: insertSigns false v

variable {A : ℕ → Bool → Matrix d d ℝ} {loss : ℕ → Signs → ℝ} {C : ℝ}

namespace MatrixEstimates

theorem row_lower (h : MatrixEstimates A loss C) (n : ℕ) (w : Signs) (i : d) :
    (1/2 : ℝ)^w.length ≤ rowsum (word (A n) w) i := by
  induction w generalizing i with
  | nil => simp [rowsum, Matrix.one_apply]
  | cons x w ih =>
    rw [word_cons, rowsum_mul, List.length_cons, pow_succ']
    apply (mul_le_mul_of_nonneg_right (h.rows n x i) (by positivity : 0 ≤ (1/2:ℝ)^w.length)).trans
    rw [rowsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (h.positive n x i j)

theorem upper (h : MatrixEstimates A loss C) (n : ℕ) (w : Signs) :
    ‖word (A n) w‖ ≤ Real.exp (C - loss n w) := by
  have he := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (n := n)
  apply (h.compare n w).2.trans
  exact Real.exp_le_exp.mpr (sub_le_sub (mul_le_of_le_one_right h.constant he) le_rfl)

variable [Nonempty d]

theorem short (h : MatrixEstimates A loss C) (n : ℕ) (w : Signs) (hw : w.length ≤ 6) :
    loss n w ≤ C - Real.log ((1/2 : ℝ)^6) := by
  let i := Classical.arbitrary d
  have hp : (1/2 : ℝ)^6 ≤ (1/2 : ℝ)^w.length :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
  have hb := ((hp.trans (h.row_lower n w i)).trans
    ((entrywise_word (h.positive n) w).rowsum_le i)).trans (h.upper n w)
  have ht := (Real.log_le_iff_le_exp (by positivity : 0 < (1/2 : ℝ)^6)).mpr hb
  linarith only [ht]

omit [Nonempty d] in
theorem piece_loss (h : MatrixEstimates A loss C) (n : ℕ) (p : Piece) (hp : p.Valid) :
    loss (n+1) p.coarse ≤ loss n p.expand := by
  rcases hp with he | ⟨hx, hv⟩
  · rw [he, h.empty]
    exact h.nonneg n p.expand
  unfold Piece.expand
  split
  · rename_i he
    rw [he, h.empty]
    exact h.nonneg n _
  · rw [hx, h.fold n p.coarse hv]

theorem expanded_norm (h : MatrixEstimates A loss C) (n : ℕ) (ps : List Piece)
    (hv : ∀ p ∈ ps, p.Valid) :
    ‖word (A n) (expandAll ps)‖ ≤ Real.exp (C*ps.length - total (loss (n+1)) ps) := by
  induction ps with
  | nil => simp [expandAll, total]
  | cons p ps ih =>
    have hp := h.piece_loss n p (hv p (by simp))
    have htail := ih fun v hm => hv v (by simp [hm])
    have he : total (loss (n+1)) (p :: ps) =
        loss (n+1) p.coarse + total (loss (n+1)) ps := rfl
    rw [show expandAll (p :: ps) = p.expand ++ expandAll ps from rfl, word_append,
      he, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply (Matrix.linfty_opNorm_mul _ _).trans
    apply (mul_le_mul (h.upper n p.expand) htail (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hp]

theorem cuts (h : MatrixEstimates A loss C) (hf : FewCuts loss) : LossCuts loss := by
  refine ⟨h.nonneg, fun n => ?_⟩
  obtain ⟨K,hK,hc⟩ := hf n
  refine ⟨K,C,hK,h.constant,fun w => ?_⟩
  obtain ⟨u,v,ps,hw,he,hl,hp⟩ := hc w
  refine ⟨u,v,ps,hw,he,hl,?_⟩
  have ht := (h.compare n (expandAll ps)).1.trans (h.expanded_norm n ps hp)
  rw [Real.exp_le_exp, he, h.rotate, ← hw] at ht
  linarith only [ht]

theorem extensions {F : Signs → Prop} (h : MatrixEstimates A loss C)
    (hf : ExtendsIntoFold F) : Extensions F loss := by
  refine ⟨C - Real.log ((1/2 : ℝ)^6), 3*C, mul_nonneg (by norm_num) h.constant,
    h.short, fun n w hw hl => ?_⟩
  obtain ⟨v,hv,hvl,he,a,b,hab⟩ := hf w hw hl
  refine ⟨v,hv,hvl,?_⟩
  have ha := (h.compare n a).2
  have hw' := (h.compare n w).2
  have hb := (h.compare n b).2
  have ht := (h.compare n (insertSigns false v)).1
  rw [h.fold n v he, ← hab, word_append, word_append] at ht
  have ham := (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul ha hw' (norm_nonneg _) (Real.exp_pos _).le)
  have hv' := (ht.trans (Matrix.linfty_opNorm_mul _ _)).trans
    (mul_le_mul ham hb (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at hv'
  linarith only [hv', h.nonneg n a, h.nonneg n b]

/-- Graph detection follows from the matrix estimates and two word
decompositions. No bound on the number of forbidden factors is assumed. -/
theorem detects {F : Signs → Prop} (h : MatrixEstimates A loss C)
    (hf : ClosedFolding F) (hc : FewCuts loss) (he : ExtendsIntoFold F) :
    Detects (A 0) F := by
  apply detects_of_loss hf (h.cuts hc) (h.extensions he) C
  intro w
  simpa only [pow_zero, mul_one] using h.compare 0 w

end MatrixEstimates
end StrictStability.Folding
