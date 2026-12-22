module

public import StrictStability.Growth
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Markers of prescribed spacing (Section 6 of the manuscript).
The mark is the Boolean letter true. Products use the maximum row sum norm
and the displayed order of the bits. -/

@[expose] public section

open Filter Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section
namespace StrictStability.Marker
abbrev Mat := Matrix (Fin 5) (Fin 5) ℝ

def q (β t : ℝ) : ℝ := 1 - β * t ^ 2

def M0 (β t : ℝ) : Mat :=
  !![q β t, 0, 0, 0, 0;
     0, β, β * q β t, 0, 0;
     0, 0, β * q β t, 0, 0;
     0, 0, 0, β^2, β^2 * q β t;
     0, 0, 0, 0, β^2 * q β t]

def u (β : ℝ) : Fin 5 → ℝ :=
  ![1, Real.sqrt β, Real.sqrt β, Real.sqrt β, Real.sqrt β]

def v (β t : ℝ) : Fin 5 → ℝ :=
  ![q β t, 2*t*β*Real.sqrt β, 0, -(β^2*Real.sqrt β), 0]

def M1 (β t : ℝ) : Mat := vecMulVec (u β) (v β t)

def S (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => 1 + q * S q m

def gain (β t : ℝ) (m : ℕ) : ℝ :=
  1 - β * (t - β^(m+1))^2 * S (q β t) m


variable {β t : ℝ}

theorem S_geometric (x : ℝ) (m : ℕ) : S x m = ∑ i ∈ Finset.range (m+1), x^i := by
  induction m with
  | zero => simp [S]
  | succ m ih =>
    rw [S, Finset.sum_range_succ' _ (m + 1), ih, Finset.mul_sum]
    simp only [pow_succ', pow_zero, add_comm]

theorem telescope (x : ℝ) (m : ℕ) : (1-x) * S x m = 1 - x^(m+1) := by
  induction m with
  | zero => simp [S]
  | succ m ih =>
    rw [S, pow_succ]
    linear_combination x * ih

theorem M0_mulVec (β t : ℝ) (x : Fin 5 → ℝ) :
    M0 β t *ᵥ x =
      ![q β t * x 0, β * x 1 + β * q β t * x 2, β * q β t * x 2,
        β^2 * x 3 + β^2 * q β t * x 4, β^2 * q β t * x 4] := by
  funext i
  fin_cases i <;> simp [M0, mulVec, dotProduct, Fin.sum_univ_succ]

/-- The complete power formula, given by the action on an arbitrary vector. -/
theorem M0_pow_mulVec (β t : ℝ) (m : ℕ) (x : Fin 5 → ℝ) :
    M0 β t ^ m *ᵥ x =
      ![(q β t)^m * x 0,
        β^m * (x 1 + (S (q β t) m - 1) * x 2),
        β^m * (q β t)^m * x 2,
        (β^2)^m * (x 3 + (S (q β t) m - 1) * x 4),
        (β^2)^m * (q β t)^m * x 4] := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, one_mulVec]
    funext i
    fin_cases i <;> simp [S]
  | succ m ih =>
    rw [pow_succ, ← mulVec_mulVec, ih, M0_mulVec, S]
    funext i
    fin_cases i <;> simp [pow_succ] <;> ring

theorem dot_gain (hβ : 0 ≤ β) (t : ℝ) (m : ℕ) :
    v β t ⬝ᵥ (M0 β t ^ m *ᵥ u β) =
      (q β t)^(m+1) + β * (2 * t * β^(m+1) - (β^(m+1))^2) * S (q β t) m := by
  rw [M0_pow_mulVec]
  simp [v, u, dotProduct, Fin.sum_univ_succ, pow_succ]
  ring_nf
  rw [Real.sq_sqrt hβ]
  ring

theorem gain_expansion (β t : ℝ) (m : ℕ) :
    gain β t m =
      (q β t)^(m+1) + β * (2 * t * β^(m+1) - (β^(m+1))^2) * S (q β t) m := by
  have h := telescope (q β t) m
  have hq : 1 - q β t = β*t^2 := by unfold q; ring
  rw [hq] at h
  unfold gain
  linear_combination -h

theorem marker_sandwich (hβ : 0 ≤ β) (t : ℝ) (m : ℕ) :
    M1 β t * M0 β t ^ m * M1 β t = gain β t m • M1 β t := by
  unfold M1
  rw [mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      dot_gain hβ, gain_expansion]


section Bounds

variable (hb : β ∈ Set.Ioc (0 : ℝ) (1/4)) (ht : t ∈ Set.Icc (0 : ℝ) 1)

lemma q_le_one (hb : 0 ≤ β) (t : ℝ) : q β t ≤ 1 := by
  exact sub_le_self _ (mul_nonneg hb (sq_nonneg _))

lemma S_one_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : 1 ≤ S x m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [S]
    exact le_add_of_nonneg_right (mul_nonneg hx (zero_le_one.trans ih))

include hb ht

lemma beta_lt_q : β < q β t := by
  have h : t^2 ≤ 1 := pow_le_one₀ ht.1 ht.2
  unfold q
  nlinarith [hb.1, hb.2]

lemma q_pos : 0 < q β t := hb.1.trans (beta_lt_q hb ht)

lemma weighted_S_le_one (m : ℕ) : β^m * S (q β t) m ≤ 1 := by
  have hq := q_le_one hb.1.le t
  have hq' := (q_pos hb ht).le
  induction m with
  | zero => simp [S]
  | succ m ih =>
    calc
      _ = β * β^m + β * (q β t * (β^m * S (q β t) m)) := by
        rw [pow_succ, S]
        ring
      _ ≤ β * 1 + β * 1 := by
        have h := pow_le_one₀ hb.1.le (hb.2.trans (by norm_num : (1:ℝ)/4 ≤ 1)) (n := m)
        have h' := (mul_le_mul_of_nonneg_left ih hq').trans (by simpa using hq)
        exact add_le_add (mul_le_mul_of_nonneg_left h hb.1.le)
          (mul_le_mul_of_nonneg_left h' hb.1.le)
      _ ≤ 1 := by linarith [hb.2]

theorem gain_pos (m : ℕ) : 0 < gain β t m := by
  have hβ := hb.1
  have ht' := ht.1
  have hs : 0 ≤ S (q β t) m := zero_le_one.trans (S_one_le (q_pos hb ht).le _)
  have hq : β^(m+1) ≤ (q β t)^(m+1) :=
    pow_le_pow_left₀ hβ.le (beta_lt_q hb ht).le _
  have hsmall : β^2 < 1 := by nlinarith [hb.2]
  have hloss : β^2 * (β^m * S (q β t) m) < 1 :=
    (mul_le_mul_of_nonneg_left (weighted_S_le_one hb ht m) (sq_nonneg β)).trans_lt
      (by simpa using hsmall)
  calc
    0 < (q β t)^(m+1) - β^(m+1) * (β^2 * (β^m * S (q β t) m)) := by
      apply sub_pos.mpr
      exact (mul_lt_of_lt_one_right (by positivity) hloss).trans_le hq
    _ ≤ gain β t m := by
      rw [gain_expansion]
      have hterm : 0 ≤ β * (2 * t * β^(m+1)) * S (q β t) m := by positivity
      linear_combination hterm

theorem gain_le_one (m : ℕ) : gain β t m ≤ 1 := by
  have hβ := hb.1
  have hs : 0 ≤ S (q β t) m := zero_le_one.trans (S_one_le (q_pos hb ht).le _)
  exact sub_le_self _ (by positivity)

theorem gain_eq_one_iff (m : ℕ) : gain β t m = 1 ↔ t = β^(m+1) := by
  have hβ := hb.1.ne'
  have hs : S (q β t) m ≠ 0 := (zero_lt_one.trans_le (S_one_le (q_pos hb ht).le _)).ne'
  simp [gain, sub_eq_self, mul_eq_zero, hβ, hs, sub_eq_zero]

end Bounds

open scoped NNReal
private lemma norm_le_rows (M : Mat) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, ∑ j, ‖M i j‖ ≤ r) : ‖M‖ ≤ r := by
  let c : ℝ≥0 := ⟨r, hr⟩
  rw [Matrix.linfty_opNorm_def]
  change _ ≤ (c : ℝ)
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  exact h i

section Norms

variable (hb : β ∈ Set.Ioc (0 : ℝ) (1/4)) (ht : t ∈ Set.Icc (0 : ℝ) 1)
include hb ht

theorem norm_M0 : ‖M0 β t‖ ≤ max (q β t) (1/2) := by
  have b := hb.1.le
  have qb := (q_pos hb ht).le
  have hq := q_le_one b t
  have b2 : β^2 ≤ β := by nlinarith [hb.2]
  have bq : β * q β t ≤ β := (mul_le_of_le_one_right b hq)
  have b2q : β^2 * q β t ≤ β :=
    (mul_le_of_le_one_right (sq_nonneg _) hq).trans b2
  apply norm_le_rows _ _ (qb.trans (le_max_left _ _))
  intro i
  fin_cases i <;>
    simp [M0, Fin.sum_univ_succ, Real.norm_eq_abs, abs_of_nonneg b,
      abs_of_nonneg qb, abs_of_nonneg (sq_nonneg β),
      abs_of_nonneg (mul_nonneg b qb), abs_of_nonneg (mul_nonneg (sq_nonneg β) qb)]
  all_goals
    right
    norm_num
    linarith [hb.2]

theorem norm_M0_le_one : ‖M0 β t‖ ≤ 1 :=
  (norm_M0 hb ht).trans (max_le (q_le_one hb.1.le t) (by norm_num))

theorem norm_M0_lt_one (h : 0 < t) : ‖M0 β t‖ < 1 := by
  have b := hb.1
  exact (norm_M0 hb ht).trans_lt (max_lt (sub_lt_self _ (by positivity)) (by norm_num))

theorem norm_M0_pow (m : ℕ) : ‖M0 β t ^ m‖ ≤ 1 :=
  (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (norm_M0_le_one hb ht))

theorem M0_pow_tendsto_zero (h : 0 < t) :
    Tendsto (fun m : ℕ => M0 β t ^ m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_M0_lt_one hb ht h)

theorem M1_ne_zero : M1 β t ≠ 0 := by
  intro e
  have e' := congrArg (fun M : Mat => M 0 0) e
  simp [M1, u, v] at e'
  exact (q_pos hb ht).ne' e'

theorem norm_M1 : ‖M1 β t‖ ≤ 4 := by
  have b := hb.1.le
  have b1 := hb.2.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have tr := ht.1
  have hq := (q_pos hb ht).le
  have hs : Real.sqrt β ≤ 1 := by
    nlinarith [Real.sq_sqrt b, Real.sqrt_nonneg β]
  have hu : ∀ i, ‖u β i‖ ≤ 1 := by
    intro i
    fin_cases i <;> simp [u, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg β), hs]
  have hv : ∑ j, ‖v β t j‖ ≤ 4 := by
    have h1 : 2*t*β*Real.sqrt β ≤ 2 := by
      calc
        _ ≤ (2 : ℝ) * 1 * 1 * 1 := by gcongr; exact ht.2
        _ = 2 := by norm_num
    have h2 : β^2*Real.sqrt β ≤ 1 :=
      (mul_le_of_le_one_right (sq_nonneg β) hs).trans (pow_le_one₀ b b1)
    simp [v, Fin.sum_univ_succ, Real.norm_eq_abs, abs_of_nonneg hq,
      abs_of_nonneg (show 0 ≤ 2*t*β*Real.sqrt β by positivity),
      abs_of_nonneg (show 0 ≤ β^2*Real.sqrt β by positivity)]
    linarith [q_le_one b t]
  apply norm_le_rows _ _ (by norm_num)
  intro i
  simp only [M1, vecMulVec_apply, norm_mul, ← Finset.mul_sum]
  exact (mul_le_of_le_one_left (by positivity) (hu i)).trans hv

theorem gain_tendsto_zero (h : 0 < t) :
    Tendsto (gain β t) atTop (𝓝 0) := by
  have hpow := M0_pow_tendsto_zero hb ht h
  have hm : Tendsto (fun m => M1 β t * M0 β t ^ m * M1 β t) atTop (𝓝 0) := by
    simpa using (hpow.const_mul (M1 β t)).mul_const (M1 β t)
  have hlim := hm.norm.div_const ‖M1 β t‖
  have hn := (norm_pos_iff.mpr (M1_ne_zero hb ht)).ne'
  simpa [marker_sandwich hb.1.le, norm_smul, Real.norm_eq_abs,
    abs_of_pos (gain_pos hb ht _), hn] using hlim

end Norms


/-- The two spacing matrices, indexed by the mark bit. -/
def letter (β t : ℝ) (z : Bool) : Mat := if z then M1 β t else M0 β t

/-- A marked word beginning with a mark and ending with b unmarked positions.
Each entry in g counts the unmarked positions between successive marks. -/
def fromMark (b : ℕ) : List ℕ → List Bool
  | [] => true :: List.replicate b false
  | m :: g => true :: (List.replicate m false ++ fromMark b g)

/-- A marked word with unmarked end runs of lengths a and b. -/
def marked (a b : ℕ) (g : List ℕ) : List Bool :=
  List.replicate a false ++ fromMark b g

theorem decompose (w : List Bool) :
    (∃ n, w = List.replicate n false) ∨ (∃ a b g, w = marked a b g) := by
  induction w with
  | nil => exact .inl ⟨0, rfl⟩
  | cons z w ih =>
    rcases ih with ⟨n, rfl⟩ | ⟨a, b, g, rfl⟩
    · cases z
      · exact .inl ⟨n+1, by rw [List.replicate_succ]⟩
      · exact .inr ⟨0,n,[],rfl⟩
    · cases z
      · exact .inr ⟨a+1,b,g,by simp [marked, List.replicate_succ]⟩
      · exact .inr ⟨0,b,a::g,rfl⟩

theorem word_unmarked (β t : ℝ) (n : ℕ) :
    word (letter β t) (List.replicate n false) = M0 β t ^ n := by
  simp [word, letter]

def gains (β t : ℝ) (g : List ℕ) : ℝ := (g.map (gain β t)).prod

theorem word_fromMark (hβ : 0 ≤ β) (t : ℝ) (b : ℕ) (g : List ℕ) :
    word (letter β t) (fromMark b g) = gains β t g • (M1 β t * M0 β t ^ b) := by
  induction g with
  | nil => simp [fromMark, word_unmarked, gains, letter]
  | cons m g ih =>
    rw [fromMark, word_cons, word_append, word_unmarked, ih]
    change M1 β t * _ = _
    rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, marker_sandwich hβ,
      smul_mul_assoc, smul_smul]
    simp [gains, mul_comm]

/-- The product formula for arbitrary marked words. -/
theorem word_marked (hβ : 0 ≤ β) (t : ℝ) (a b : ℕ) (g : List ℕ) :
    word (letter β t) (marked a b g) =
      gains β t g • (M0 β t ^ a * M1 β t * M0 β t ^ b) := by
  rw [marked, word_append, word_unmarked, word_fromMark hβ, mul_smul_comm, mul_assoc]

section Products
variable (hb : β ∈ Set.Ioc (0 : ℝ) (1/4)) (ht : t ∈ Set.Icc (0 : ℝ) 1)
include hb ht

lemma gains_pos (g : List ℕ) : 0 < gains β t g := by
  induction g with
  | nil => exact zero_lt_one
  | cons m g ih => exact mul_pos (gain_pos hb ht m) ih

lemma gains_le_one (g : List ℕ) : gains β t g ≤ 1 := by
  induction g with
  | nil => exact le_rfl
  | cons m g ih =>
    exact (mul_le_of_le_one_right (gain_pos hb ht m).le ih).trans (gain_le_one hb ht m)

theorem norm_marked (a b : ℕ) (g : List ℕ) :
    ‖word (letter β t) (marked a b g)‖ ≤
      gains β t g * (‖M0 β t ^ a‖ * 4 * ‖M0 β t ^ b‖) := by
  rw [word_marked hb.1.le, norm_smul, Real.norm_eq_abs, abs_of_pos (gains_pos hb ht g)]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (gains_pos hb ht g).le
  exact mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_M1 hb ht) (norm_nonneg _)))
    (norm_nonneg _)

/-- A uniform product bound even at t = 0. -/
theorem norm_word_le_four (w : List Bool) : ‖word (letter β t) w‖ ≤ 4 := by
  rcases decompose w with ⟨n, rfl⟩ | ⟨a, b, g, rfl⟩
  · rw [word_unmarked]
    exact (norm_M0_pow hb ht n).trans (by norm_num)
  calc
    _ ≤ _ := norm_marked hb ht a b g
    _ ≤ 1 * (1 * (4:ℝ) * 1) := by
      gcongr
      · exact gains_le_one hb ht _
      · exact norm_M0_pow hb ht _
      · exact norm_M0_pow hb ht _
    _ = 4 := by norm_num

theorem jsr_le_one : jsr (letter β t) ≤ 1 :=
  jsr_le_one_of_bounded _ (norm_word_le_four hb ht)

end Products

/-- The address for spacings of k+1 steps, i.e. k unmarked steps per gap. -/
def address (β : ℝ) (k : ℕ) := β^(k+1)

/-- Segments of the periodic marking with k unmarked steps in each gap. -/
def Spaced (k : ℕ) (w : List Bool) : Prop :=
  (∃ n ≤ k, w = List.replicate n false) ∨
    (∃ a b n, a ≤ k ∧ b ≤ k ∧ w = marked a b (List.replicate n k))

lemma norm_entry_le (M : Mat) (i j : Fin 5) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hj : ‖M i j‖₊ ≤ ∑ l, ‖M i l‖₊ :=
    Finset.single_le_sum (f := fun l => ‖M i l‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
  exact NNReal.coe_le_coe.mpr (hj.trans (Finset.le_sup
    (f := fun i => ∑ l, ‖M i l‖₊) (Finset.mem_univ i)))

lemma mul_M0_first (β t : ℝ) (M : Mat) :
    (M * M0 β t) 0 0 = M 0 0 * q β t := by
  simp [Matrix.mul_apply, M0, Fin.sum_univ_succ]

lemma M0_pow_first (β t : ℝ) (n : ℕ) : (M0 β t ^ n) 0 0 = (q β t)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_M0_first, ih]

lemma ends_first (β t : ℝ) (a b : ℕ) :
    (M0 β t ^ a * M1 β t * M0 β t ^ b) 0 0 = (q β t)^(a+b+1) := by
  induction b with
  | zero =>
    rw [pow_zero, mul_one, add_zero, pow_succ, M1, mul_vecMulVec, vecMulVec_apply,
      M0_pow_mulVec]
    simp [u, v]
  | succ b ih =>
    rw [pow_succ (M0 β t) b, ← mul_assoc, mul_M0_first, ih, ← pow_succ]
    congr 1

lemma length_fromMark (b : ℕ) (g : List ℕ) :
    (fromMark b g).length = 1 + b + g.length + g.sum := by
  induction g with
  | nil => simp [fromMark, Nat.add_comm]
  | cons m g ih =>
    simp [fromMark, ih]
    omega

lemma length_marked (a b : ℕ) (g : List ℕ) :
    (marked a b g).length = a + 1 + b + g.length + g.sum := by
  simp [marked, length_fromMark, Nat.add_assoc]

section Spacing
variable (hb : β ∈ Set.Ioc (0 : ℝ) (1/4))
include hb

lemma address_pos (k : ℕ) : 0 < address β k := pow_pos hb.1 _

lemma address_mem (k : ℕ) : address β k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(address_pos hb k).le, pow_le_one₀ hb.1.le (hb.2.trans (by norm_num))⟩

theorem gain_address_iff (k m : ℕ) : gain β (address β k) m = 1 ↔ m = k := by
  rw [gain_eq_one_iff hb (address_mem hb _)]
  constructor
  · intro h
    have hpow := (pow_right_strictAnti₀ hb.1 (hb.2.trans_lt (by norm_num : (1:ℝ)/4 < 1))).injective
    exact (Nat.succ.inj (hpow h)).symm
  · rintro rfl
    rfl

lemma gains_replicate (k n : ℕ) : gains β (address β k) (List.replicate n k) = 1 := by
  simp [gains, (gain_address_iff hb k k).mpr rfl]

/-- Correct spacing keeps a positive norm bound independent of the word length. -/
theorem spaced_lower {k : ℕ} {w : List Bool} (h : Spaced k w) :
    (q β (address β k))^(2*k+1) ≤ ‖word (letter β (address β k)) w‖ := by
  have hp := (q_pos hb (address_mem hb k)).le
  have hq := q_le_one hb.1.le (address β k)
  apply le_trans _ (norm_entry_le _ 0 0)
  rcases h with ⟨n, hn, rfl⟩ | ⟨a,b,n,ha,hb',rfl⟩
  · rw [word_unmarked, M0_pow_first, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _)]
    exact pow_le_pow_of_le_one hp hq (by omega)
  · rw [word_marked hb.1.le, gains_replicate hb, one_smul, ends_first,
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _)]
    exact pow_le_pow_of_le_one hp hq (by omega)

/-- The unrestricted marker alphabet attains joint radius one at every address. -/
theorem jsr_address (k : ℕ) : jsr (letter β (address β k)) = 1 := by
  refine le_antisymm (jsr_le_one hb (address_mem hb k)) (le_of_not_gt ?_)
  intro h
  obtain ⟨C, r, hC, hr, hr', hw⟩ := (strict_stability_iff_exponential _).mp h
  let c := (q β (address β k))^(2*k+1)
  have hc : 0 < c := pow_pos (q_pos hb (address_mem hb k)) _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hc hC) hr'
  let w := marked 0 0 (List.replicate n k)
  have hlen : n ≤ w.length := by simp [w, length_marked]; omega
  have hlower : c ≤ ‖word (letter β (address β k)) w‖ :=
    spaced_lower hb (.inr ⟨0,0,n,Nat.zero_le _,Nat.zero_le _,rfl⟩)
  have hl : r ^ w.length < c / C :=
    (pow_le_pow_of_le_one hr.le hr'.le hlen).trans_lt hn
  exact ((lt_div_iff₀' hC).mp hl).not_ge (hlower.trans (hw w))

end Spacing

private theorem gap_of_tendsto {f : ℕ → ℝ} (p : ℕ → Prop)
    (ht : Tendsto f atTop (𝓝 0)) (hf : ∀ m, p m → f m < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ m, p m → f m ≤ r := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  have hfinite : ∀ n : ℕ, ∃ r : ℝ, 1/2 ≤ r ∧ r < 1 ∧ ∀ m < n, p m → f m ≤ r := by
    intro n
    induction n with
    | zero => exact ⟨1/2, le_rfl, by norm_num, fun m hm => by omega⟩
    | succ n ih =>
      obtain ⟨r, hr, hr', hb⟩ := ih
      by_cases hp : p n
      · refine ⟨max r (f n), hr.trans (le_max_left _ _), max_lt hr' (hf n hp), ?_⟩
        intro m hm h
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm | rfl
        · exact (hb m hm h).trans (le_max_left _ _)
        · exact le_max_right _ _
      · exact ⟨r, hr, hr', fun m hm h =>
          hb m (by have : m ≠ n := by rintro rfl; contradiction
                   omega) h⟩
  obtain ⟨r, hr, hr', hrN⟩ := hfinite N
  refine ⟨r, lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hr, hr', ?_⟩
  intro m hm
  rcases lt_or_ge m N with h | h
  · exact hrN m h hm
  · exact (hN m h).le.trans hr

/-- How many internal gaps have the wrong length? -/
def errors (k : ℕ) (g : List ℕ) := (g.filter (· != k)).length

section Defects
variable (hb : β ∈ Set.Ioc (0 : ℝ) (1/4))
include hb

theorem uniform_gap (k : ℕ) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ m, m ≠ k → gain β (address β k) m ≤ r := by
  have ht := address_mem hb k
  exact gap_of_tendsto (· ≠ k) (gain_tendsto_zero hb ht (address_pos hb k))
    (fun m hm => lt_of_le_of_ne (gain_le_one hb ht m) (mt (gain_address_iff hb k m).mp hm))

lemma gains_le_pow {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ m, m ≠ k → gain β (address β k) m ≤ r) (g : List ℕ) :
    gains β (address β k) g ≤ r ^ errors k g := by
  induction g with
  | nil => simp [gains, errors]
  | cons m g ih =>
    change gain β (address β k) m * gains β (address β k) g ≤ _
    by_cases he : m = k
    · subst m
      simpa [errors, (gain_address_iff hb k k).mpr rfl] using ih
    · have he' : errors k (m::g) = errors k g + 1 := by simp [errors, he]
      rw [he', pow_succ']
      exact mul_le_mul (h m he) ih (gains_pos hb (address_mem hb _) _).le hr

lemma gains_le_factor (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {g : List ℕ} {m : ℕ} (h : m ∈ g) : gains β t g ≤ gain β t m := by
  induction g with
  | nil => simp at h
  | cons i g ih =>
    change gain β t i * gains β t g ≤ _
    rcases List.mem_cons.mp h with rfl | hm
    · exact mul_le_of_le_one_right (gain_pos hb ht _).le (gains_le_one hb ht _)
    · exact (mul_le_of_le_one_left (gains_pos hb ht g).le (gain_le_one hb ht i)).trans (ih hm)

lemma large_marked (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ} {g : List ℕ}
    {ε : ℝ} (h : ε ≤ ‖word (letter β t) (marked a b g)‖) :
    ε/4 ≤ ‖M0 β t ^ a‖ ∧ ε/4 ≤ ‖M0 β t ^ b‖ ∧ ε/4 ≤ gains β t g := by
  have hbound := h.trans (norm_marked hb ht a b g)
  have ha := norm_M0_pow hb ht a
  have hb' := norm_M0_pow hb ht b
  have hg := gains_le_one hb ht g
  have hg' := (gains_pos hb ht g).le
  refine ⟨?_, ?_, ?_⟩
  · have : ε ≤ 1 * (‖M0 β t ^ a‖ * 4 * 1) := hbound.trans (by gcongr)
    linarith
  · have : ε ≤ 1 * (1 * 4 * ‖M0 β t ^ b‖) := hbound.trans (by gcongr)
    linarith
  · have : ε ≤ gains β t g * (1 * 4 * 1) := hbound.trans (by gcongr)
    linarith

/-- Positive lower bounds allow only bounded end runs, bounded gap lengths and
boundedly many incorrectly spaced gaps. The same constant works for all words. -/
theorem bounded_defects (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ w, ε ≤ ‖word (letter β (address β k)) w‖ →
      (∃ n < B, w = List.replicate n false) ∨
        ∃ a b g, w = marked a b g ∧ a < B ∧ b < B ∧ errors k g < B ∧ ∀ m ∈ g, m < B := by
  have ht := address_mem hb k
  have ht' := address_pos hb k
  have hp : Tendsto (fun n => ‖M0 β (address β k) ^ n‖) atTop (𝓝 0) := by
    simpa using (M0_pow_tendsto_zero hb ht ht').norm
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds hε'))
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    ((gain_tendsto_zero hb ht ht').eventually (gt_mem_nhds hε'))
  obtain ⟨r,hr,hr',hrg⟩ := uniform_gap hb k
  obtain ⟨C,hC⟩ := exists_pow_lt_of_lt_one hε' hr'
  refine ⟨A+B+C, ?_⟩
  intro w hw
  rcases decompose w with ⟨n, rfl⟩ | ⟨a, b, g, rfl⟩
  · rw [word_unmarked] at hw
    have : n < A := lt_of_not_ge (fun h => (hA _ h).not_ge (by linarith))
    exact .inl ⟨n, by omega, rfl⟩
  obtain ⟨ha,hb',hg⟩ := large_marked hb ht hw
  have na : a < A := lt_of_not_ge (fun h => (hA _ h).not_ge ha)
  have nb : b < A := lt_of_not_ge (fun h => (hA _ h).not_ge hb')
  have ng : errors k g < C := by
    refine lt_of_not_ge (fun h => hC.not_ge ?_)
    exact (hg.trans (gains_le_pow hb hr.le hrg g)).trans (pow_le_pow_of_le_one hr.le hr'.le h)
  refine .inr ⟨a,b,g,rfl,by omega,by omega,by omega,?_⟩
  intro m hm
  have : m < B := lt_of_not_ge (fun h => (hB _ h).not_ge (hg.trans (gains_le_factor hb ht hm)))
  omega

end Defects

/-! A long product of norm bounded away from zero contains a long correctly
spaced factor. The bounds in this argument depend only on the requested length,
the address and the norm threshold. -/

private lemma run_or_short (k n : ℕ) (g : List ℕ) :
    (∃ x y, g = x ++ List.replicate n k ++ y) ∨
    (∃ r < n, ∃ y, g = List.replicate r k ++ y ∧ g.length ≤ errors k g * n + r) := by
  by_cases hn : n = 0
  · subst n
    exact .inl ⟨[], g, rfl⟩
  induction g with
  | nil => exact .inr ⟨0, by omega, [], rfl, Nat.zero_le _⟩
  | cons m g ih =>
    rcases ih with ⟨x, y, rfl⟩ | ⟨r, hr, y, he, hl⟩
    · exact .inl ⟨m::x, y, rfl⟩
    by_cases hm : m = k
    · subst m
      have h' : k :: g = List.replicate (r+1) k ++ y := by
        rw [List.replicate_succ, he]
        rfl
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hr) with hn' | hn'
      · exact .inl ⟨[], y, by rw [← hn']; simpa using h'⟩
      · have hE : errors k (k::g) = errors k g := by simp [errors]
        exact .inr ⟨r+1, hn', y, h', by rw [hE, List.length_cons]; omega⟩
    · have hE : errors k (m::g) = errors k g + 1 := by simp [errors, hm]
      refine .inr ⟨0, by omega, m::g, rfl, ?_⟩
      rw [hE, Nat.succ_mul, List.length_cons]
      omega

private lemma gaps_sum_le {g : List ℕ} {B : ℕ} (h : ∀ m ∈ g, m < B) :
    g.sum ≤ g.length * B := by
  induction g with
  | nil => simp
  | cons a g ih =>
    have ha := h a (by simp)
    have hg := ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private lemma fromMark_suffix (b : ℕ) (x y : List ℕ) :
    ∃ p, fromMark b (x ++ y) = p ++ fromMark b y := by
  induction x with
  | nil => exact ⟨[], rfl⟩
  | cons m x ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨true :: (List.replicate m false ++ p), by simp [fromMark, hp]⟩

private lemma fromMark_prefix (b : ℕ) (x y : List ℕ) :
    ∃ s, fromMark b (x ++ y) = fromMark 0 x ++ s := by
  induction x with
  | nil =>
    cases y with
    | nil => exact ⟨List.replicate b false, rfl⟩
    | cons m y => exact ⟨List.replicate m false ++ fromMark b y, rfl⟩
  | cons m x ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, by simp [fromMark, hs]⟩

theorem marked_factor (a b : ℕ) (x y z : List ℕ) :
    ∃ p s, marked a b (x ++ y ++ z) = p ++ marked 0 0 y ++ s := by
  obtain ⟨p,hp⟩ := fromMark_suffix b x (y++z)
  obtain ⟨s,hs⟩ := fromMark_prefix b y z
  exact ⟨List.replicate a false ++ p, s, by simp [marked, hp, hs]⟩

/-- Any sufficiently long word with a fixed positive norm lower bound contains
n full consecutive gaps of the prescribed length. -/
theorem long_spaced_factor (hb : β ∈ Set.Ioc (0 : ℝ) (1/4)) (k n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M : ℕ, ∀ w : List Bool, M ≤ w.length → ε ≤ ‖word (letter β (address β k)) w‖ →
      ∃ p s, w = p ++ marked 0 0 (List.replicate n k) ++ s := by
  obtain ⟨B,hB⟩ := bounded_defects hb k hε
  let bound := B*n+n
  refine ⟨B + 1 + B + bound + bound * B + 1, ?_⟩
  intro w hw h
  rcases hB w h with ⟨l,hl,rfl⟩ | ⟨a,b,g,rfl,ha,hb',he,hg⟩
  · rw [List.length_replicate] at hw
    omega
  rcases run_or_short k n g with ⟨x,y,hxy⟩ | ⟨r,hr,y,_,hy⟩
  · rw [hxy]
    exact marked_factor a b x _ y
  · have hglen : g.length ≤ bound := hy.trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ he.le) hr.le)
    have hgsum := (gaps_sum_le hg).trans (Nat.mul_le_mul_right B hglen)
    rw [length_marked] at hw
    omega

end StrictStability.Marker
