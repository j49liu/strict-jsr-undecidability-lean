module

public import StrictStability.CodingAffine

/-! The decoder compared with the original quadratic matrices. Conjugation
and zero padding preserve the radius and the Schur property of each nonempty
word. Bounds on the two changes of basis are independent of the word. -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator Topology
open Filter
namespace StrictStability.Coding

variable {d e ι : Type} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

theorem norm_pad (M : Matrix d d ℝ) : ‖pad M‖ = ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  apply congrArg (fun x : NNReal => (x : ℝ))
  apply le_antisymm
  · apply Finset.sup_le
    rintro (i | i) _
    · simpa [Fintype.sum_sum_type, pad] using
        (Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i))
    simp [Fintype.sum_sum_type, pad]
  apply Finset.sup_le
  intro i _
  simpa [Fintype.sum_sum_type, pad] using
    (Finset.le_sup (f := fun k => ∑ j, ‖pad M k j‖₊)
      (Finset.mem_univ (Sum.inl i : d ⊕ d)))

theorem word_pad (A : ι → Matrix d d ℝ) (w : List ι) (hw : w ≠ []) :
    word (fun i => pad (A i)) w = pad (word A w) := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    by_cases he : w = []
    · simp [he]
    rw [word_cons, word_cons, ih he, pad_mul]

/-- The product comparison only concerns positive lengths, since zero
padding need not preserve the identity. -/
def Controlled (A : ι → Matrix d d ℝ) (B : ι → Matrix e e ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w, w ≠ [] → ‖word A w‖ ≤ C * ‖word B w‖

variable {A : ι → Matrix d d ℝ} {B : ι → Matrix e e ℝ}

theorem Controlled.radius [Fintype ι] [Nonempty ι] (H : Controlled A B) : jsr A ≤ jsr B := by
  obtain ⟨K, hK, h⟩ := H
  by_contra! hgt
  obtain ⟨r, hr, hr'⟩ := exists_between hgt
  obtain ⟨C, _, hC⟩ := peak_exponential B hr
  refine hr'.not_ge (jsr_le_of_geometric (A := A) (C := K*C) ((jsr_nonneg B).trans hr.le) ?_)
  intro w hw
  rw [mul_assoc]
  exact (h w hw).trans (mul_le_mul_of_nonneg_left ((word_le_peak B w).trans (hC _)) hK)

theorem Controlled.schur (H : Controlled A B) (w : List ι) (hw : w ≠ [])
    (hs : ∀ z ∈ spectrum ℂ ((word B w).map Complex.ofReal), ‖z‖ < 1) :
    ∀ z ∈ spectrum ℂ ((word A w).map Complex.ofReal), ‖z‖ < 1 := by
  obtain ⟨K, _, h⟩ := H
  have ht := (schur_iff_norm_pow_tendsto_zero _).mp hs
  have hl : Tendsto (fun n : ℕ => K * ‖word B w ^ n‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul K
  obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hl.eventually (gt_mem_nhds zero_lt_one))).exists
  refine (schur_iff_exists_norm_pow_lt_one _).mpr ⟨n, hn, lt_of_le_of_lt ?_ hlt⟩
  simp only [pow_word]
  exact h _ (pow_nonempty hw hn)

theorem norm_similarity (U : (Matrix d d ℝ)ˣ) (M : Matrix d d ℝ) :
    ‖(U : Matrix d d ℝ) * M * (↑U⁻¹ : Matrix d d ℝ)‖ ≤
      (‖(U : Matrix d d ℝ)‖ * ‖(↑U⁻¹ : Matrix d d ℝ)‖) * ‖M‖ := by
  rw [mul_right_comm]
  exact (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))

theorem padded_similarity (A : ι → Matrix d d ℝ) (S : (Matrix (d ⊕ d) (d ⊕ d) ℝ)ˣ) :
    Controlled (conjugate (fun i => pad (A i)) S) A ∧
    Controlled A (conjugate (fun i => pad (A i)) S) := by
  constructor
  · refine ⟨‖(S : Matrix (d ⊕ d) (d ⊕ d) ℝ)‖ * ‖(↑S⁻¹ : Matrix (d ⊕ d) (d ⊕ d) ℝ)‖, by positivity, ?_⟩
    intro w hw
    rw [conjugate_word, word_pad _ _ hw]
    simpa only [norm_pad] using norm_similarity S (pad (word A w))
  refine ⟨‖(↑S⁻¹ : Matrix (d ⊕ d) (d ⊕ d) ℝ)‖ * ‖(S : Matrix (d ⊕ d) (d ⊕ d) ℝ)‖, by positivity, ?_⟩
  intro w hw
  have h := norm_similarity S⁻¹ (word (conjugate (fun j => pad (A j)) S) w)
  rw [inv_inv, conjugate_word, word_pad _ _ hw, ← mul_assoc, Units.inv_mul_cancel_left,
    mul_assoc, Units.inv_mul, mul_one, norm_pad] at h
  rw [conjugate_word, word_pad _ _ hw]
  exact h

variable {m : ℕ} (P : Fin m → Quadratic d) (i : d) (u ω v : ℝ)
variable (S : (Matrix (d ⊕ d) (d ⊕ d) ℝ)ˣ) (γ : ℝ)
variable (U : (Matrix (State m × (d ⊕ d)) (State m × (d ⊕ d)) ℝ)ˣ)

def original (t : ℝ) := fun a => eval (P a) t

theorem family_schur_iff (t : ℝ) (w : List (Fin m)) (hw : w ≠ []) :
    (∀ z ∈ spectrum ℂ ((word (family P S t) w).map Complex.ofReal), ‖z‖ < 1) ↔
    (∀ z ∈ spectrum ℂ ((word (original P t) w).map Complex.ofReal), ‖z‖ < 1) :=
  let H := padded_similarity (original P t) S
  ⟨H.2.schur w hw, H.1.schur w hw⟩

variable [NeZero m]

theorem family_radius (t : ℝ) : jsr (family P S t) = jsr (original P t) :=
  let H := padded_similarity (original P t) S
  le_antisymm H.1.radius H.2.radius

variable [Nonempty d]

theorem decoder_radius (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ)
    {a ε : ℝ} (hA : Near (family P S t) a) (hD : Near (pair P i u ω v S γ U t) ε)
    (hγ : γ ≤ 1) (hl : (1 - γ) * ((1+a)/(1-a)) < 1-a) :
    jsr (pair P i u ω v S γ U t) = jsr (original P t) ^ (((m+5 : ℕ) : ℝ)⁻¹) := by
  rw [pair_radius P i u ω v S γ U hu hω hv t hA hD hγ hl, family_radius]

theorem decoder_radius_pow (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ)
    {a ε : ℝ} (hA : Near (family P S t) a) (hD : Near (pair P i u ω v S γ U t) ε)
    (hγ : γ ≤ 1) (hl : (1 - γ) * ((1+a)/(1-a)) < 1-a) :
    jsr (pair P i u ω v S γ U t) ^ (m+5) = jsr (original P t) := by
  rw [decoder_radius P i u ω v S γ U hu hω hv t hA hD hγ hl,
    Real.rpow_inv_natCast_pow (jsr_nonneg _) (by omega)]

theorem decoder_stable_iff (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ)
    {a ε : ℝ} (hA : Near (family P S t) a) (hD : Near (pair P i u ω v S γ U t) ε)
    (hγ : γ ≤ 1) (hl : (1 - γ) * ((1+a)/(1-a)) < 1-a) :
    jsr (pair P i u ω v S γ U t) < 1 ↔ jsr (original P t) < 1 := by
  rw [← decoder_radius_pow P i u ω v S γ U hu hω hv t hA hD hγ hl]
  simpa only [one_pow] using (pow_lt_pow_iff_left₀
    (jsr_nonneg (pair P i u ω v S γ U t)) zero_le_one (by omega : m+5 ≠ 0)).symm

theorem decoder_schur (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ)
    {a ε : ℝ} (hA : Near (family P S t) a) (hD : Near (pair P i u ω v S γ U t) ε)
    (hγ : γ ≤ 1) (hl : (1 - γ) * ((1+a)/(1-a)) < 1-a)
    (hs : ∀ w, w ≠ [] → ∀ z ∈ spectrum ℂ ((word (original P t) w).map Complex.ofReal),
      ‖z‖ < 1) (w : List Bool) (hw : w ≠ []) :
    ∀ z ∈ spectrum ℂ ((word (pair P i u ω v S γ U t) w).map Complex.ofReal), ‖z‖ < 1 :=
  pair_schur P i u ω v S γ U hu hω hv t hA hD hγ hl
    (fun q hq => (family_schur_iff P S t q hq).mpr (hs q hq)) w hw

omit [NeZero m] [Nonempty d] in
theorem coded_power_trace (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ)
    (w : List (Fin m)) (hw : w ≠ []) (k : ℕ) (hk : 0 < k) :
    Matrix.trace (word (pair P i u ω v S γ U t) (bits w) ^ k) =
      Matrix.trace (word (family P S t) w ^ k) := by
  have hn : 0 < (bits w).length := by
    rw [bits_length]
    exact Nat.mul_pos (by omega) (List.length_pos_iff.mpr hw)
  obtain ⟨b, he, hb⟩ := periodic_extension (bits w) (List.length_pos_iff.mp hn)
  let F' := inner P i u ω v S t
  let B' := filler (d ⊕ d) γ
  have hh := window_trace hn hb (weight F' B') k hk
  rw [he] at hh
  have hs := runs_bits (runs F' B' hn hb) w 0 (by simpa [bits_length] using he)
  simp only [segment, Nat.zero_add, ← bits_length w] at hs
  rw [pair, conjugate_trace, ← letters_inner P i u ω v S hu hω hv]
  rw [hs] at hh
  exact hh

omit [NeZero m] in
theorem decoder_reflects_schur (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ)
    {a ε : ℝ} (hA : Near (family P S t) a) (hD : Near (pair P i u ω v S γ U t) ε)
    (w : List (Fin m)) (hw : w ≠ [])
    (hs : ∀ z ∈ spectrum ℂ ((word (pair P i u ω v S γ U t) (bits w)).map Complex.ofReal),
      ‖z‖ < 1) :
    ∀ z ∈ spectrum ℂ ((word (original P t) w).map Complex.ofReal), ‖z‖ < 1 := by
  apply (family_schur_iff P S t w hw).mp
  let K := (1+a)/(1-a)
  let N := (Fintype.card (State m × (d ⊕ d)) : ℝ)
  let M := word (pair P i u ω v S γ U t) (bits w)
  have ht := (schur_iff_norm_pow_tendsto_zero _).mp hs
  have hl : Tendsto (fun k : ℕ => K * (N * ‖M ^ k‖)) atTop (𝓝 0) := by
    simpa only [M, mul_zero] using (ht.const_mul N).const_mul K
  obtain ⟨k, hk, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hl.eventually (gt_mem_nhds zero_lt_one))).exists
  apply (schur_iff_exists_norm_pow_lt_one _).mpr
  refine ⟨k, hk, lt_of_le_of_lt ?_ hlt⟩
  have hj := hA.ratio.norm_le_trace _ (pow_nonempty hw hk)
  rw [← pow_word, ← coded_power_trace P i u ω v S γ U hu hω hv t w hw k hk] at hj
  exact hj.trans (mul_le_mul_of_nonneg_left
    (trace_bound (entrywise_pow (entrywise_word hD.ratio.nonneg (bits w)) k))
    (zero_le_one.trans hA.ratio.one_le))

theorem decoder_schur_iff (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ)
    {a ε : ℝ} (hA : Near (family P S t) a) (hD : Near (pair P i u ω v S γ U t) ε)
    (hγ : γ ≤ 1) (hl : (1 - γ) * ((1+a)/(1-a)) < 1-a) :
    (∀ w, w ≠ [] → ∀ z ∈ spectrum ℂ ((word (pair P i u ω v S γ U t) w).map Complex.ofReal),
      ‖z‖ < 1) ↔
    (∀ w, w ≠ [] → ∀ z ∈ spectrum ℂ ((word (original P t) w).map Complex.ofReal),
      ‖z‖ < 1) := by
  refine ⟨?_, decoder_schur P i u ω v S γ U hu hω hv t hA hD hγ hl⟩
  intro hs w hw
  refine decoder_reflects_schur P i u ω v S γ U hu hω hv t hA hD w hw (hs _ ?_)
  apply List.length_pos_iff.mp
  rw [bits_length]
  exact Nat.mul_pos (by omega) (List.length_pos_iff.mpr hw)

end StrictStability.Coding
