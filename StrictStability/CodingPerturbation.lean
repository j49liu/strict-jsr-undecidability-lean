module

public import StrictStability.CodingSimilarity

/-! Finite endpoint tests and limits of the two weighted windows.
We first keep the quadratic letters equal to the projection and let
the positive weight parameters decrease. We then fix those parameters
and vary only the coefficients. -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology Matrix.Norms.Operator
namespace StrictStability.Coding

variable {d e ι : Type} [Fintype d]

def Inside (A : ι → Matrix d d ℝ) (b : ℝ) : Prop :=
  ∀ a i j, (1-b) / Fintype.card d < A a i j ∧ A a i j < (1+b) / Fintype.card d

theorem Inside.near {A : ι → Matrix d d ℝ} {b : ℝ} (h : Inside A b)
    (hb : 0 < b) (hb' : b < 1) : Near A b :=
  ⟨hb.le,hb',fun a i j => ⟨(h a i j).1.le, (h a i j).2.le⟩⟩

theorem Inside.eventually [Finite ι] {A : ι → Matrix d d ℝ}
    {D : ℕ → ι → Matrix d d ℝ} {b : ℝ} (ha : Inside A b)
    (h : ∀ i, Tendsto (fun n => D n i) atTop (𝓝 (A i))) :
    ∀ᶠ n in atTop, Inside (D n) b := by
  unfold Inside
  simp only [eventually_all]
  intro a i j
  have ht := limit_entry (h a) i j
  exact (ht.eventually (lt_mem_nhds (ha a i j).1)).and
    (ht.eventually (gt_mem_nhds (ha a i j).2))

theorem averaging_inside {b : ℝ} (hb : 0 < b) : Inside (fun _ : ι => filler d 0) b := by
  intro _ i j
  have hd : 0 < (Fintype.card d : ℝ) := by
    have : Nonempty d := ⟨i⟩
    positivity
  simp only [filler, Matrix.of_apply, sub_zero]
  exact ⟨div_lt_div_of_pos_right (by linarith) hd,div_lt_div_of_pos_right (by linarith) hd⟩

variable [DecidableEq d]

theorem outer_inside (h : ℕ) (i : d) {b : ℝ} (hb : 0 < b) :
    ∃ U : (Matrix (Window h × d) (Window h × d) ℝ)ˣ,
      RationalUnit U ∧ Inside (conjugate (equalWeights h d) U) b := by
  obtain ⟨n,hn⟩ := (Inside.eventually
    (D := fun n => conjugate (equalWeights h d) (outer h i n))
    (averaging_inside hb) (outer_limit h i)).exists
  exact ⟨outer h i n, rational_outer h i n, hn⟩

theorem conjugate_limit (U : (Matrix d d ℝ)ˣ) {M : ℕ → ι → Matrix d d ℝ}
    {A : ι → Matrix d d ℝ} {i : ι} (h : Tendsto (fun n => M n i) atTop (𝓝 (A i))) :
    Tendsto (fun n => conjugate (M n) U i) atTop (𝓝 (conjugate A U i)) :=
  (h.const_mul (U : Matrix d d ℝ)).mul_const _

omit [Fintype d] [DecidableEq d] in
theorem decoder_limit {h : ℕ} {W : ℕ → Window h → Matrix d d ℝ}
    {B : Window h → Matrix d d ℝ}
    (hw : ∀ x, Tendsto (fun n => W n x) atTop (𝓝 (B x))) (b : Bool) :
    Tendsto (fun n => decoder (step h) (W n) b) atTop (𝓝 (decoder (step h) B b)) := by
  apply matrix_limit
  intro p q
  simp only [decoder, Matrix.of_apply]
  by_cases hs : step h b p.1 q.1
  · simp only [ite_eq_left hs]
    exact limit_entry (hw _) _ _
  simp [hs]

theorem scale_base (i : d) (v : ℝ) : scale i v * scale i 0 = scale i 0 := by
  rw [scale,scale,Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

theorem scale_base' (i : d) (v : ℝ) : scale i 0 * scale i v = scale i 0 := by
  rw [scale,scale,Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

theorem scale_pow_base (i : d) (v : ℝ) (k : ℕ) : scale i v ^ k * scale i 0 = scale i 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, scale_base, ih]

def base (i : d) : Quadratic d := ⟨scale i 0, 0, 0⟩

theorem F_base (i : d) (u ω t : ℝ) : F (base i) i u ω t = scale (Sum.inl i) 0 := by
  rw [← pad_scale]
  simp [F,base,scale_base',pad]

omit [Fintype d] in
theorem scale_limit (i : d) :
    Tendsto (fun n => scale i (shrink n)) atTop (𝓝 (scale i 0)) := by
  apply matrix_limit
  intro j k
  by_cases h : j = k
  · subst k
    by_cases hj : j = i
    · simp [scale,hj]
    simpa [scale,hj] using shrink_limit
  simp [scale,h]

omit [Fintype d] in
theorem G_limit (i : d) (t : ℝ) :
    Tendsto (fun n => G i (shrink n) (shrink n) t) atTop
      (𝓝 (scale (Sum.inl i) 0)) := by
  rw [← pad_scale]
  apply matrix_limit
  rintro (j | j) (k | k)
  · exact limit_entry (scale_limit i) j k
  · exact tendsto_const_nhds
  · simp only [G, pad, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    simpa only [zero_mul] using
      (shrink_limit.mul_const t).mul_const ((1 : Matrix d d ℝ) j k)
  exact tendsto_const_nhds

omit [DecidableEq d] in
theorem filler_limit :
    Tendsto (fun n => filler d (shrink n)) atTop (𝓝 (filler d 0)) := by
  apply matrix_limit
  intro _ _
  exact (shrink_limit.const_sub 1).div_const _

variable {m : ℕ}

theorem position_limit_base (i : d) (t : ℝ) (a : Fin m) (q : ℕ) :
    Tendsto (fun n =>
      position (fun _ => base i) i (shrink n) (shrink n) (shrink n) t a q)
      atTop (𝓝 (scale (Sum.inl i) 0)) := by
  by_cases hq : q < m+3
  · simpa only [position,ite_eq_left hq] using scale_limit (Sum.inl i : d ⊕ d)
  by_cases he : q = m+3
  · simp [position,he,F_base,scale_pow_base]
  simpa only [position,ite_eq_right hq,ite_eq_right he] using G_limit i t

abbrev OuterIndex (m : ℕ) (d : Type) := State m × (d ⊕ d)

variable (U : (Matrix (OuterIndex m d) (OuterIndex m d) ℝ)ˣ)

theorem pair_limit_base (i : d) (t : ℝ) (b : Bool) :
    Tendsto (fun n => pair (fun _ => base i) i (shrink n) (shrink n) (shrink n)
      (basis (Sum.inl i)) (shrink n) U t b)
      atTop (𝓝 (conjugate (equalWeights (m+4) (d ⊕ d)) U b)) := by
  apply conjugate_limit
  apply decoder_limit
  intro x
  by_cases h : ∃ a, Hit x a
  · simp only [weight, dite_eq_left h, inner, conjugate]
    rw [← uniform (Sum.inl i : d ⊕ d)]
    exact ((position_limit_base i t h.choose.1 h.choose.2).const_mul _).mul_const _
  simpa only [weight, dite_eq_right h] using (filler_limit (d := d ⊕ d))

def CoefficientLimit (P : ℕ → Quadratic d) (i : d) : Prop :=
  Tendsto (fun n => (P n).B₀) atTop (𝓝 (scale i 0)) ∧
  Tendsto (fun n => (P n).B₁) atTop (𝓝 0) ∧
  Tendsto (fun n => (P n).B₂) atTop (𝓝 0)

theorem coefficients_of_bound (P : ℕ → Quadratic d) (i : d)
    (hp : ∀ n, ‖(P n).B₀ - scale i 0‖ + ‖(P n).B₁‖ + ‖(P n).B₂‖ ≤ (shrink n : ℝ)) :
    CoefficientLimit P i := by
  have h (n : ℕ) : ‖(P n).B₀ - scale i 0‖ ≤ (shrink n : ℝ) ∧
      ‖(P n).B₁‖ ≤ (shrink n : ℝ) ∧ ‖(P n).B₂‖ ≤ (shrink n : ℝ) := by
    obtain := hp n
    have h₀ := norm_nonneg ((P n).B₀ - scale i 0)
    have h₁ := norm_nonneg (P n).B₁
    have h₂ := norm_nonneg (P n).B₂
    constructor
    · linarith
    constructor <;> linarith
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_,tendsto_iff_norm_sub_tendsto_zero.mpr ?_,
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  · exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).1) shrink_limit
  · simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).2.1) shrink_limit
  simp only [sub_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).2.2) shrink_limit

theorem F_limit {P : ℕ → Quadratic d} {i : d} (hp : CoefficientLimit P i)
    (u ω t : ℝ) :
    Tendsto (fun n => F (P n) i u ω t) atTop (𝓝 (F (base i) i u ω t)) := by
  apply matrix_limit
  rintro (j|j) (k|k)
  · exact limit_entry ((hp.1.add (hp.2.1.const_smul t)).mul_const (scale i u⁻¹)) j k
  · exact limit_entry (hp.2.2.const_smul (t / ω)) j k
  · exact tendsto_const_nhds
  exact tendsto_const_nhds

variable {P : ℕ → Fin m → Quadratic d} {i : d}

theorem position_limit (hp : ∀ a, CoefficientLimit (fun n => P n a) i)
    (u ω v t : ℝ) (a : Fin m) (q : ℕ) :
    Tendsto (fun n => position (P n) i u ω v t a q) atTop
      (𝓝 (position (fun _ => base i) i u ω v t a q)) := by
  by_cases hq : q < m+3
  · simp [position,hq]
  by_cases he : q = m+3
  · simp only [position,ite_eq_right hq,ite_eq_left he]
    exact (F_limit (hp a) u ω t).const_mul _
  simp only [position,ite_eq_right hq,ite_eq_right he]
  exact tendsto_const_nhds

theorem pair_limit (hp : ∀ a, CoefficientLimit (fun n => P n a) i)
    (u ω v γ t : ℝ) (b : Bool) :
    Tendsto (fun n => pair (P n) i u ω v (basis (Sum.inl i)) γ U t b) atTop
      (𝓝 (pair (fun _ => base i) i u ω v (basis (Sum.inl i)) γ U t b)) := by
  apply conjugate_limit
  apply decoder_limit
  intro x
  by_cases h : ∃ a, Hit x a
  · simp only [weight, dite_eq_left h, inner, conjugate]
    exact ((position_limit hp u ω v t h.choose.1 h.choose.2).const_mul _).mul_const _
  simp [weight,h]

/-- Fix the small scalar after fixing the outer change of basis. -/
theorem scalar_inside (i : d) {b : ℝ}
    (h : Inside (conjugate (equalWeights (m+4) (d ⊕ d)) U) b) :
    ∃ n : ℕ,
      let D := pair (fun _ => base i) i (shrink n) (shrink n) (shrink n)
        (basis (Sum.inl i)) (shrink n) U
      Inside (D 0) b ∧ Inside (D 1) b := by
  have he (t : ℝ) : ∀ᶠ n in atTop, Inside (pair (fun _ => base i) i (shrink n) (shrink n)
      (shrink n) (basis (Sum.inl i)) (shrink n) U t) b :=
    h.eventually (pair_limit_base U i t)
  exact ((he 0).and (he 1)).exists

/-- Perturb all letters at once after the scalar and the outer basis are fixed. -/
theorem coefficients_inside (i : d) (u ω v γ b : ℝ)
    (h₀ : Inside (pair (fun _ => base i) i u ω v (basis (Sum.inl i)) γ U 0) b)
    (h₁ : Inside (pair (fun _ => base i) i u ω v (basis (Sum.inl i)) γ U 1) b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Fin m → Quadratic d,
      (∀ a, ‖(P a).B₀ - scale i 0‖ + ‖(P a).B₁‖ + ‖(P a).B₂‖ ≤ δ) →
      Inside (pair P i u ω v (basis (Sum.inl i)) γ U 0) b ∧
      Inside (pair P i u ω v (basis (Sum.inl i)) γ U 1) b := by
  by_contra he
  have hbad (n : ℕ) : ∃ P : Fin m → Quadratic d,
      (∀ a, ‖(P a).B₀ - scale i 0‖ + ‖(P a).B₁‖ + ‖(P a).B₂‖ ≤ (shrink n : ℝ)) ∧
      ¬ (Inside (pair P i u ω v (basis (Sum.inl i)) γ U 0) b ∧
      Inside (pair P i u ω v (basis (Sum.inl i)) γ U 1) b) := by
    by_contra hn
    exact he ⟨_, shrink_pos n, fun P hp => by_contra (fun h => hn ⟨P,hp,h⟩)⟩
  choose P hp hh using hbad
  have hlim (a : Fin m) : CoefficientLimit (fun n => P n a) i :=
    coefficients_of_bound _ _ (fun n => hp n a)
  have hg (t : ℝ) (ht : Inside (pair (fun _ => base i) i u ω v (basis (Sum.inl i)) γ U t) b) :
      ∀ᶠ n in atTop, Inside (pair (P n) i u ω v (basis (Sum.inl i)) γ U t) b :=
    ht.eventually (pair_limit U hlim u ω v γ t)
  obtain ⟨n,hn⟩ := ((hg 0 h₀).and (hg 1 h₁)).exists
  exact hh n hn

end StrictStability.Coding
