module

public import StrictStability.Growth
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Rank-one vertex factors for the fixed graph in Section 6.
The extra coordinate is none, while some v denotes the coordinate of vertex v. -/

@[expose] public section

open Filter Matrix
open scoped Matrix.Norms.Operator Topology NNReal
noncomputable section
namespace StrictStability.Junction

variable {V : Type} [DecidableEq V]

def left (η : ℝ) (s : V) : Option V → ℝ
  | none => 1
  | some i => if i = s then η else 0

def right (η : ℝ) (t : V) : Option V → ℝ
  | none => 1-η^2
  | some i => if i = t then η else 0

def J (η : ℝ) (e : V × V) : Matrix (Option V) (Option V) ℝ :=
  vecMulVec (left η e.1) (right η e.2)

/-- Count all mismatches, including the junction with the preceding target t. -/
def after (t : V) : List (V × V) → ℕ
  | [] => 0
  | e::w => (if t = e.1 then 0 else 1) + after e.2 w

/-- Number of internal incompatible junctions, excluding the closing junction. -/
def mismatches : List (V × V) → ℕ
  | [] => 0
  | e::w => after e.2 w

def lastTarget (t : V) : List (V × V) → V
  | [] => t
  | e::w => lastTarget e.2 w

variable [Fintype V]

lemma pairing (η : ℝ) (t s : V) :
    right η t ⬝ᵥ left η s = if t = s then 1 else 1-η^2 := by
  simp [dotProduct, Fintype.sum_option, left, right, ite_mul]
  by_cases he : t = s
  · simp [he]
    ring
  · simp [he,Ne.symm he]

theorem J_mul (η : ℝ) (e f : V × V) :
    J η e * J η f =
      (if e.2 = f.1 then (1 : ℝ) else 1-η^2) • J η (e.1,f.2) := by
  unfold J
  rw [vecMulVec_mul_vecMulVec, pairing, vecMulVec_smul]

/-- The product depends only on its endpoints and the number of mismatches. -/
theorem word_cons_eq (η : ℝ) (e : V × V) (w : List (V × V)) :
    word (J η) (e::w) =
      ((1-η^2)^mismatches (e::w)) • J η (e.1, lastTarget e.2 w) := by
  induction w generalizing e with
  | nil => simp [mismatches, after, lastTarget]
  | cons f w ih =>
    rw [word_cons, ih, mul_smul_comm, J_mul, smul_smul]
    simp only [mismatches, after, lastTarget, pow_add]
    split <;> simp [mul_comm]

lemma row_sum {η : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1) (e : V × V) (i : Option V) :
    ∑ j, ‖J η e i j‖ = ‖left η e.1 i‖ * (1-η^2+η) := by
  have h : 0 ≤ 1-η^2 := sub_nonneg.mpr (pow_le_one₀ hη.1 hη.2)
  simp only [J, vecMulVec_apply, norm_mul, ← Finset.mul_sum]
  simp [Fintype.sum_option, right, apply_ite abs, Real.norm_eq_abs,
    abs_of_nonneg h, abs_of_nonneg hη.1]

lemma norm_J {η : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1) (e : V × V) :
    ‖J η e‖ = 1-η^2+η := by
  have h : 0 ≤ 1-η^2+η := add_nonneg (sub_nonneg.mpr (pow_le_one₀ hη.1 hη.2)) hη.1
  let c : ℝ≥0 := ⟨1-η^2+η, h⟩
  rw [Matrix.linfty_opNorm_def]
  change _ = (c:ℝ)
  apply le_antisymm
  · rw [NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    change ∑ j, ‖J η e i j‖ ≤ 1-η^2+η
    rw [row_sum hη e i]
    apply mul_le_of_le_one_left h
    cases i with
    | none => simp [left]
    | some i =>
      by_cases he : i = e.1 <;> simp [left, he, Real.norm_eq_abs, abs_of_nonneg hη.1, hη.2]
  · rw [NNReal.coe_le_coe]
    apply le_trans _ (Finset.le_sup (f := fun i => ∑ j, ‖J η e i j‖₊) (Finset.mem_univ none))
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    change 1-η^2+η ≤ ∑ j, ‖J η e none j‖
    rw [row_sum hη]
    simp [left]

section Bounds
variable {η : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1)
include hη

theorem norm_word_cons (e : V × V) (w : List (V × V)) :
    ‖word (J η) (e::w)‖ = (1-η^2)^(mismatches (e::w)) * (1-η^2+η) := by
  have h : 0 ≤ 1-η^2 := sub_nonneg.mpr (pow_le_one₀ hη.1 hη.2)
  rw [word_cons_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h _), norm_J hη]

theorem norm_word_bounds (w : List (V × V)) :
    (1-η^2)^(mismatches w) ≤ ‖word (J η) w‖ ∧
    ‖word (J η) w‖ ≤ (1-η^2)^(mismatches w) * 2 := by
  cases w with
  | nil => simp [mismatches]
  | cons e w =>
    rw [norm_word_cons hη]
    have h := pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hη.1 hη.2 : η^2 ≤ 1)) (mismatches (e::w))
    constructor
    · exact le_mul_of_one_le_right h (by nlinarith [hη.1, hη.2])
    · exact mul_le_mul_of_nonneg_left (by nlinarith [hη.2]) h

theorem norm_word_le_two (w : List (V × V)) : ‖word (J η) w‖ ≤ 2 := by
  have h : 0 ≤ 1-η^2 := sub_nonneg.mpr (pow_le_one₀ hη.1 hη.2)
  apply (norm_word_bounds hη w).2.trans
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ h (sub_le_self _ (sq_nonneg _)))

theorem matched_lower {w : List (V × V)} (hw : mismatches w = 0) :
    1 ≤ ‖word (J η) w‖ := by
  simpa only [hw,pow_zero] using (norm_word_bounds hη w).1

theorem bounded_mismatches (h : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ w : List (V × V), ε ≤ ‖word (J η) w‖ → mismatches w < N := by
  have h0 : 0 ≤ 1-η^2 := sub_nonneg.mpr (pow_le_one₀ hη.1 hη.2)
  have h1 : 1-η^2 < 1 := sub_lt_self _ (by positivity)
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity) h1
  refine ⟨N, fun w hw => lt_of_not_ge ?_⟩
  intro hn
  have hpow := (pow_le_pow_of_le_one h0 h1.le hn).trans_lt hN
  linarith [(norm_word_bounds hη w).2]

theorem tendsto_zero_of_mismatches (h : 0 < η) {w : ℕ → List (V × V)}
    (hw : Tendsto (fun n => mismatches (w n)) atTop atTop) :
    Tendsto (fun n => ‖word (J η) (w n)‖) atTop (𝓝 0) := by
  have h0 : 0 ≤ 1-η^2 := sub_nonneg.mpr (pow_le_one₀ hη.1 hη.2)
  have h1 : 1-η^2 < 1 := sub_lt_self _ (by positivity)
  have hlim : Tendsto (fun n => (1-η^2)^(mismatches (w n)) * 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp hw).mul_const 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) (fun n => (norm_word_bounds hη (w n)).2)

end Bounds

omit [Fintype V] in
theorem compatible_iff (w : List (V × V)) :
    mismatches w = 0 ↔ List.IsChain (fun e f => e.2 = f.1) w := by
  induction w with
  | nil => simp [mismatches]
  | cons e w ih =>
    cases w with
    | nil => simp [mismatches, after]
    | cons f w =>
      rw [List.isChain_cons_cons, ← ih]
      by_cases he : e.2 = f.1 <;> simp [mismatches,after,he]

variable {ι : Type}

/-- The number of mismatches in any start-free sequence of edges. -/
def count (ends : ι → V × V) (w : List ι) : ℕ := mismatches (w.map ends)

omit [Fintype V] in
private lemma factor_or_short (ends : ι → V × V) (n : ℕ) (e : ι) (w : List ι) :
    (∃ p u s, e::w = p ++ u ++ s ∧ n ≤ u.length ∧ count ends u = 0) ∨
    (∃ v y, w = v ++ y ∧ count ends (e::v) = 0 ∧ (e::v).length < n ∧
      (e::w).length ≤ count ends (e::w)*n + (e::v).length) := by
  by_cases hn : n ≤ 1
  · exact .inl ⟨[],[e],w,rfl,hn,rfl⟩
  induction w generalizing e with
  | nil => exact .inr ⟨[],[],rfl,rfl,by simpa using Nat.lt_of_not_ge hn, Nat.le_add_left _ _⟩
  | cons f w ih =>
    rcases ih f with ⟨p,u,s,hp,hu,hc⟩ | ⟨v,y,heq,hc,hv,hw⟩
    · exact .inl ⟨e::p,u,s,by rw [hp]; rfl,hu,hc⟩
    by_cases h : (ends e).2 = (ends f).1
    · have hcount (a : List ι) : count ends (e::f::a) = count ends (f::a) := by
        simp [count,mismatches,after,h]
      have hmatch := (hcount v).trans hc
      rcases le_or_gt n (e::f::v).length with hl | hl
      · exact .inl ⟨[],e::f::v,y,by rw [heq]; rfl,hl,hmatch⟩
      refine .inr ⟨f::v,y,by rw [heq]; rfl,hmatch,hl,?_⟩
      rw [hcount]
      simp only [List.length_cons] at hw ⊢
      omega
    · have hcount : count ends (e::f::w) = 1 + count ends (f::w) := by
        simp [count,mismatches,after,h]
      refine .inr ⟨[],f::w,rfl,rfl,by simpa using Nat.lt_of_not_ge hn,?_⟩
      rw [hcount, Nat.add_mul, Nat.one_mul]
      simp only [List.length_cons] at hw hv ⊢
      omega

/-- Long words with a positive norm bound contain arbitrarily long genuine
paths, uniformly over the finite switching graphs on a fixed vertex type. -/
theorem long_path_factor {η ε : ℝ} (hη : η ∈ Set.Ioc (0:ℝ) 1) (hε : 0 < ε)
    (ends : ι → V × V) (n : ℕ) :
    ∃ M : ℕ, ∀ w : List ι, M ≤ w.length → ε ≤ ‖word (J η ∘ ends) w‖ →
      ∃ p u s, w = p ++ u ++ s ∧ n ≤ u.length ∧
        List.IsChain (fun e f => (ends e).2 = (ends f).1) u := by
  obtain ⟨N,hN⟩ := bounded_mismatches (V := V) ⟨hη.1.le,hη.2⟩ hη.1 hε
  refine ⟨N*n+n+1, ?_⟩
  intro w hw h
  have hm : count ends w < N := hN (w.map ends) (by simpa only [word,List.map_map] using h)
  cases w with
  | nil => simp at hw
  | cons e w =>
    rcases factor_or_short ends n e w with ⟨p,u,s,he,hu,hc⟩ | ⟨v,y,_,_,hv,hv'⟩
    · refine ⟨p,u,s,he,hu,?_⟩
      exact (List.isChain_map (R := fun e f : V × V => e.2 = f.1) ends).mp ((compatible_iff (u.map ends)).mp hc)
    · have hbound := Nat.mul_le_mul_right n hm.le
      omega

end StrictStability.Junction
