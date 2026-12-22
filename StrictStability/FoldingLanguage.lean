module

public import StrictStability.Detection

/-!
# Bounding forbidden factors by spectral loss

At each start we test the next l letters, or the entire suffix if
fewer than l letters remain. This dominates the forbidden-window
count in Appendix A and also controls the disjoint blocks in Detects.
-/

@[expose] public section
noncomputable section

namespace StrictStability.Folding

open scoped Matrix.Norms.Operator

abbrev Signs := List Bool

open Classical in
def miss (F : Signs → Prop) (w : Signs) : ℕ := if F w then 0 else 1

def starts (F : Signs → Prop) (l : ℕ) : Signs → ℕ
  | [] => 0
  | x :: v => miss F ((x :: v).take l) + starts F l v

variable {F : Signs → Prop}

theorem miss_le (F : Signs → Prop) (w : Signs) : miss F w ≤ 1 := by
  unfold miss
  split <;> decide

theorem miss_mono {u v : Signs} (h : F v → F u) : miss F u ≤ miss F v := by
  unfold miss
  split <;> split <;> first | decide | tauto

theorem starts_append_le (F : Signs → Prop) (l : ℕ) (u v : Signs) :
    starts F l (u ++ v) ≤ starts F l u + starts F l v + l := by
  have crude (w : Signs) : starts F l (w ++ v) ≤ w.length + starts F l v := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.cons_append, starts, List.length_cons]
      have := miss_le F ((a :: (w ++ v)).take l)
      omega
  induction u with
  | nil => simp [starts]
  | cons a u ih =>
    by_cases hl : l ≤ (a :: u).length
    · rw [List.cons_append, starts, starts]
      rw [← List.cons_append, List.take_append_of_le_length hl]
      omega
    · have := crude (a :: u)
      omega

theorem starts_le_append (hf : Factorial F) (l : ℕ) (u v : Signs) :
    starts F l u + starts F l v ≤ starts F l (u ++ v) := by
  induction u with
  | nil => simp [starts]
  | cons a u ih =>
    have hp : a :: u <+: a :: (u ++ v) := ⟨v, rfl⟩
    have hm := miss_mono (F := F) (hf (hp.take l).isInfix)
    rw [List.cons_append, starts, starts]
    omega

theorem starts_rotate (hf : Factorial F) (l : ℕ) (u v : Signs) :
    starts F l (u ++ v) ≤ starts F l (v ++ u) + l := by
  have := starts_append_le F l u v
  have := starts_le_append hf l v u
  omega

theorem bad_le_starts (hf : Factorial F) (he : F []) (l : ℕ) (bs : List Signs)
    (hl : ∀ b ∈ bs, b.length ≤ l) :
    bad F bs ≤ starts F l bs.flatten := by
  induction bs with
  | nil => simp [bad, starts]
  | cons b bs ih =>
    have htail := ih (fun v hv => hl v (by simp [hv]))
    have hb := hl b (by simp)
    have hm : miss F b ≤ starts F l b := by
      cases b with
      | nil => simp [miss, he]
      | cons a v =>
        rw [starts, List.take_of_length_le hb]
        omega
    have hadd := starts_le_append hf l b bs.flatten
    rw [List.flatten_cons, bad_cons]
    unfold miss at hm
    omega

/-- Insert one alternating sign before each successive coarse letter.
For an even word and initial plus this is D in Appendix A. -/
def insertSigns : Bool → Signs → Signs
  | _, [] => []
  | x, a :: u => x :: a :: insertSigns (!x) u

/-- Include also the next alternating sign after the last letter. -/
def surround : Bool → Signs → Signs
  | x, [] => [x]
  | x, a :: u => x :: a :: surround (!x) u

/-- Finite language version of the recursive paperfolding description. -/
structure ClosedFolding (F : Signs → Prop) : Prop where
  factorial : Factorial F
  empty : F []
  extend : ∀ x w, F w → F (surround x w)

theorem inserted_prefix (x : Bool) (w : Signs) (k : ℕ) :
    (insertSigns x w).take (2*k+1) <+: surround x (w.take k) := by
  induction k generalizing x w with
  | zero => cases w <;> simp [insertSigns, surround]
  | succ k ih =>
    cases w with
    | nil => simp [insertSigns]
    | cons a w =>
      obtain ⟨v, hv⟩ := ih (!x) w
      refine ⟨v, ?_⟩
      rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega]
      simp only [List.take_succ_cons, insertSigns, surround, List.cons_append, hv]

/-- Each of the two possible starting parities contributes at most
one forbidden start for every forbidden start in the coarse word. -/
theorem starts_insert (hf : ClosedFolding F) (x : Bool) (w : Signs) (l k : ℕ)
    (hl : l ≤ 2*k) : starts F l (insertSigns x w) ≤ 2 * starts F k w := by
  induction w generalizing x with
  | nil => simp [insertSigns, starts]
  | cons a v ih =>
    let u := a :: insertSigns (!x) v
    have hp := (inserted_prefix x (a :: v) k).take (l+1)
    rw [List.take_take, min_eq_left (by omega : l+1 ≤ 2*k+1)] at hp
    have hgood (ha : F ((a :: v).take k)) : F ((x :: u).take (l+1)) :=
      hf.factorial (hp.trans (List.take_prefix _ _)).isInfix (hf.extend x _ ha)
    have h₁ : miss F ((x :: u).take l) ≤ miss F ((a :: v).take k) := by
      apply miss_mono
      intro ha
      have hp' := List.take_prefix l ((x :: u).take (l+1))
      rw [List.take_take, min_eq_left (by omega : l ≤ l+1)] at hp'
      exact hf.factorial hp'.isInfix (hgood ha)
    have h₂ : miss F (u.take l) ≤ miss F ((a :: v).take k) := by
      apply miss_mono
      intro ha
      exact hf.factorial (List.tail_suffix ((x :: u).take (l+1))).isInfix (hgood ha)
    have ht := ih (!x)
    dsimp [u] at h₁ h₂
    rw [insertSigns, starts, starts, starts]
    omega

theorem starts_short (hf : ClosedFolding F) (l : ℕ) (hl : l ≤ 1) (w : Signs) :
    starts F l w = 0 := by
  induction w with
  | nil => rfl
  | cons a v ih =>
    have ha : F [a] := hf.extend a [] hf.empty
    have hm : F ((a :: v).take l) := by
      rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
      · exact hf.empty
      · exact ha
    simp only [starts, ih, miss, hm, ite_true, zero_add]

/-- An empty coarse word denotes one discarded sign. A nonempty coarse
word denotes its folded piece with the indicated first sign. -/
structure Piece where
  first : Bool
  coarse : Signs

def Piece.expand (p : Piece) : Signs :=
  if p.coarse = [] then [p.first] else insertSigns p.first p.coarse

theorem starts_piece (hf : ClosedFolding F) (p : Piece) (l k : ℕ) (hl : l ≤ 2*k) :
    starts F l p.expand ≤ 2 * starts F k p.coarse := by
  unfold Piece.expand
  split
  · have hf' : F [p.first] := hf.extend p.first [] hf.empty
    have hm := hf.factorial (List.take_prefix l _).isInfix hf'
    simp [starts, miss, hm]
  · exact starts_insert hf _ _ _ _ hl

def expandAll (ps : List Piece) : Signs := (ps.map Piece.expand).flatten

def total (G : Signs → ℝ) (ps : List Piece) := (ps.map fun p => G p.coarse).sum

/-- The analytic inputs at each depth. In the paper the loss at depth n
is -F(s^(2^n),w). The constants are allowed to depend on the depth. -/
structure LossCuts (loss : ℕ → Signs → ℝ) : Prop where
  nonneg : ∀ n w, 0 ≤ loss n w
  cuts : ∀ n, ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ w : Signs, ∃ (u v : Signs) (ps : List Piece),
    w = u ++ v ∧ expandAll ps = v ++ u ∧
    (ps.length : ℝ) ≤ 1 + K * loss n w ∧
    total (loss (n+1)) ps ≤ loss n w + C * ps.length

/-- Bound all starts inside a list of pieces using the estimate at the
next depth. A junction accounts for at most l additional starts. -/
theorem starts_pieces (hf : ClosedFolding F) (ps : List Piece) (l k : ℕ) (hl : l ≤ 2*k)
    (G : Signs → ℝ) (A : ℝ) (hA : ∀ w, (starts F k w : ℝ) ≤ A * (1 + G w)) :
    (starts F l (expandAll ps) : ℝ) ≤ ps.length * (l + 2*A) + 2*A * total G ps := by
  induction ps with
  | nil => simp [expandAll, starts, total]
  | cons p ps ih =>
    have hsplit :
        (starts F l (expandAll (p :: ps)) : ℝ) ≤
        (starts F l p.expand : ℝ) + starts F l (expandAll ps) + l := by
      exact_mod_cast starts_append_le F l p.expand (expandAll ps)
    have hpiece : (starts F l p.expand : ℝ) ≤ 2 * (starts F k p.coarse : ℝ) := by
      exact_mod_cast starts_piece hf p l k hl
    have he : total G (p :: ps) = G p.coarse + total G ps := rfl
    rw [he, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [hsplit, hpiece, ih, hA p.coarse]

/-- For fixed l and depth, the forbidden starts are bounded by a constant
times one plus the loss, uniformly in the length of the word. -/
theorem starts_bound (hf : ClosedFolding F) {loss : ℕ → Signs → ℝ} (hc : LossCuts loss)
    (l n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w, (starts F l w : ℝ) ≤ B * (1 + loss n w) := by
  induction l using Nat.strong_induction_on generalizing n with
  | h l ih =>
    by_cases hl : l ≤ 1
    · exact ⟨0, le_rfl, fun w => by simp [starts_short hf l hl w]⟩
    let k := (l+1)/2
    have hlt : k < l := by dsimp [k]; omega
    have hle : l ≤ 2*k := by dsimp [k]; omega
    obtain ⟨A, ha, hA⟩ := ih k hlt (n+1)
    obtain ⟨K, C, hK, hC, hcut⟩ := hc.cuts n
    let D := (l : ℝ) + 2*A + 2*A*C
    have hd : 0 ≤ D := by unfold D; positivity
    refine ⟨l + D + D*K + 2*A, by positivity, fun w => ?_⟩
    obtain ⟨u,v,ps, hw, he, hlen, hsum⟩ := hcut w
    have hr : (starts F l w : ℝ) ≤ (starts F l (expandAll ps) : ℝ) + l := by
      rw [hw, he]
      exact_mod_cast starts_rotate hf.factorial l u v
    have hp := starts_pieces hf ps l k hle (loss (n+1)) A hA
    have hg : (starts F l w : ℝ) ≤ l + D * ps.length + 2*A*loss n w := by
      unfold D
      linarith only [hr, hp, mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*A)]
    have h₁ : 0 ≤ (l + D) * loss n w := mul_nonneg (by positivity) (hc.nonneg n w)
    have h₂ : 0 ≤ D*K + 2*A := by positivity
    linarith only [hg, mul_le_mul_of_nonneg_left hlen hd, h₁, h₂]

/-- The assumptions used in the opposite direction. Extending a valid
factor by at most three letters at either end gives the displayed length
bound after folding. In the paper, the errors decrease at least
geometrically since the parameter is squared at each step. -/
structure Extensions (F : Signs → Prop) (loss : ℕ → Signs → ℝ) : Prop where
  estimates : ∃ B C : ℝ, 0 ≤ C ∧
    (∀ n w, w.length ≤ 6 → loss n w ≤ B) ∧
    ∀ n w, F w → 6 < w.length → ∃ v, F v ∧ v.length ≤ w.length / 2 + 3 ∧
      loss n w ≤ loss (n+1) v + C * (1/2 : ℝ)^n

/-- The loss of every valid factor is bounded uniformly in length. -/
theorem valid_loss {loss : ℕ → Signs → ℝ} (he : Extensions F loss) :
    ∃ D : ℝ, ∀ w, F w → loss 0 w ≤ D := by
  obtain ⟨B,C,hc,hs,ht⟩ := he.estimates
  have bound (w : Signs) (hw : F w) (n : ℕ) : loss n w ≤ B + 2*C*(1/2 : ℝ)^n := by
    generalize hl : w.length = l
    induction l using Nat.strong_induction_on generalizing w n with
    | h l ih =>
      by_cases hshort : w.length ≤ 6
      · exact (hs n w hshort).trans (le_add_of_nonneg_right (by positivity))
      obtain ⟨v,hv,hvlen,heq⟩ := ht n w hw (by omega)
      have hrec := ih v.length (by omega) v hv (n+1) rfl
      rw [pow_succ] at hrec
      linarith only [heq, hrec]
  exact ⟨B + 2*C, fun w hw => by simpa using bound w hw 0⟩

/-- The row-sum comparison with the exponential of the negative loss,
together with the two folding estimates, suffices for all four fields
of the graph construction's matrix detector. -/
theorem detects_of_loss {d : Type} [Fintype d] [DecidableEq d]
    {A : Bool → Matrix d d ℝ} {loss : ℕ → Signs → ℝ}
    (hf : ClosedFolding F) (hc : LossCuts loss) (he : Extensions F loss)
    (D : ℝ) (hcompare : ∀ w : Signs, Real.exp (-loss 0 w) ≤ ‖word A w‖ ∧
      ‖word A w‖ ≤ Real.exp (D - loss 0 w)) :
    Detects A F := by
  refine ⟨hf.factorial, ?_, ?_, ?_⟩
  · refine ⟨Real.exp D, Real.exp_pos _, fun w => (hcompare w).2.trans ?_⟩
    exact Real.exp_le_exp.mpr (sub_le_self _ (hc.nonneg 0 w))
  · obtain ⟨B, hB⟩ := valid_loss he
    refine ⟨Real.exp (-B), Real.exp_pos _, fun w hw => le_trans ?_ (hcompare w).1⟩
    exact Real.exp_le_exp.mpr (neg_le_neg (hB w hw))
  · intro δ hδ l
    obtain ⟨B, hb, hB⟩ := starts_bound hf hc l 0
    obtain ⟨K, hK⟩ := exists_nat_ge (B * (1 + (D - Real.log δ)))
    refine ⟨K, fun bs hl hw => ?_⟩
    have hlog := (Real.log_le_iff_le_exp hδ).mpr (hw.trans (hcompare bs.flatten).2)
    have hlim := mul_le_mul_of_nonneg_left
      (show 1 + loss 0 bs.flatten ≤ 1 + (D - Real.log δ) by linarith only [hlog]) hb
    have hnat : (starts F l bs.flatten : ℝ) ≤ K :=
      (hB bs.flatten).trans (hlim.trans hK)
    exact (bad_le_starts hf.factorial hf.empty l bs hl).trans (by exact_mod_cast hnat)

end StrictStability.Folding
