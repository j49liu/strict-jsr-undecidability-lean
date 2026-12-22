module

public import StrictStability.Main

/-! # Spectral transfer through a rectangular factorization

Inserting the projection P Q between successive generators leaves
their product unchanged. The compressed family Q B P then has the
same joint radius, and Schur products lift to Schur products. -/

@[expose] public section
open Filter
open scoped Matrix.Norms.Operator Topology

namespace StrictStability

variable {ι d D : Type} [Fintype d] [Fintype D] [DecidableEq d] [DecidableEq D]
  (A : ι → Matrix d d ℝ) (B : ι → Matrix D D ℝ)
  (Q : Matrix d D ℝ) (P : Matrix D d ℝ)
  (hqp : Q * P = 1)
  (ha : ∀ i, Q * B i * P = A i)
  (hb : ∀ i j, B i * P * Q * B j = B i * B j)

namespace Through

omit [DecidableEq d] in
include hb in
private theorem insert (u v : List ι) (hu : u ≠ []) (hv : v ≠ []) :
    word B u * P * Q * word B v = word B u * word B v := by
  obtain ⟨w,i,rfl⟩ := (List.eq_nil_or_concat u).resolve_left hu
  cases v with
  | nil => contradiction
  | cons j v =>
    simpa only [List.concat_eq_append, word_append, word_cons, word_nil, mul_one,
      Matrix.mul_assoc] using
      congrArg (fun M => word B w * M * word B v) (hb i j)

include hqp ha hb in
private theorem compress (w : List ι) : Q * word B w * P = word A w := by
  induction w with
  | nil => simpa
  | cons i w ih =>
    by_cases hw : w = []
    · simpa only [hw,word_cons,word_nil,mul_one] using ha i
    have h := insert B Q P hb [i] w (by simp) hw
    simp only [word_cons,word_nil,mul_one] at h
    rw [word_cons, word_cons, ← h, ← ha, ← ih]
    simp only [Matrix.mul_assoc]

include hqp ha hb in
private theorem sandwich (u w v : List ι) (hu : u ≠ []) (hv : v ≠ []) :
    word B u * word B w * word B v =
      word B u * P * word A w * (Q * word B v) := by
  by_cases hw : w = []
  · simp only [hw, word_nil, Matrix.mul_one, ← Matrix.mul_assoc]
    exact (insert B Q P hb u v hu hv).symm
  rw [← compress A B Q P hqp ha hb]
  have h := insert B Q P hb (u ++ w) v (by simp [hu]) hv
  rw [word_append] at h
  rw [← h, ← insert B Q P hb u w hu hw]
  simp only [Matrix.mul_assoc]

private theorem norm_three (U : Matrix D d ℝ) (M : Matrix d d ℝ) (V : Matrix d D ℝ) :
    ‖U * M * V‖ ≤ ‖U‖ * ‖V‖ * ‖M‖ := by
  rw [mul_right_comm]
  exact (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))

include hqp ha hb in
private theorem lift_schur (hs : SchurWords A) : SchurWords B := by
  intro w hw
  let K := ‖word B w * P‖ * ‖Q * word B w‖
  have ht := (schur_iff_norm_pow_tendsto_zero _).mp (hs w hw)
  have lim : Tendsto (fun n : ℕ => K * ‖word A w ^ n‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul K
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds zero_lt_one)).exists
  refine (schur_iff_exists_norm_pow_lt_one _).mpr ⟨n+2, by omega, ?_⟩
  rw [pow_succ, pow_succ', Coding.pow_word,
    sandwich A B Q P hqp ha hb _ _ _ hw hw, ← Coding.pow_word]
  exact (norm_three _ _ _).trans_lt hn

variable [Fintype ι] [Nonempty ι]

include hqp ha hb in
theorem radius : jsr B = jsr A := by
  have hlow : Coding.Controlled A B := by
    refine ⟨‖Q‖ * ‖P‖, by positivity, ?_⟩
    intro w _
    rw [← compress A B Q P hqp ha hb]
    exact norm_three _ _ _
  refine le_antisymm ?_ hlow.radius
  by_contra! hgt
  obtain ⟨r,hr,hr'⟩ := exists_between hgt
  have rpos := (jsr_nonneg A).trans_lt hr
  obtain ⟨C,hC,estimate⟩ := peak_exponential A hr
  let K := peak B 1 * ‖P‖ * (‖Q‖ * peak B 1)
  have b (i : ι) : ‖B i‖ ≤ peak B 1 := by
    simpa using word_le_peak B [i]
  refine hr'.not_ge (Coding.jsr_le_of_geometric (A := B)
    (C := max (peak B 1 / r) (K * C / r ^ 2)) rpos.le ?_)
  intro w hw
  cases w with
  | nil => contradiction
  | cons i w =>
    rcases List.eq_nil_or_concat w with rfl | ⟨v,j,rfl⟩
    · simp only [word_cons,word_nil,mul_one,List.length_singleton,pow_one]
      exact (b i).trans ((div_le_iff₀ rpos).mp (le_max_left _ _))
    have ht := sandwich A B Q P hqp ha hb [i] v [j] (by simp) (by simp)
    simp only [word_cons,word_nil,mul_one] at ht
    rw [List.concat_eq_append,word_cons,word_append]
    simp only [word_cons,word_nil,mul_one,← Matrix.mul_assoc]
    rw [ht,List.length_cons,List.length_append,List.length_singleton]
    have hi := (Matrix.linfty_opNorm_mul (B i) P).trans
      (mul_le_mul_of_nonneg_right (b i) (norm_nonneg _))
    have hj := (Matrix.linfty_opNorm_mul Q (B j)).trans
      (mul_le_mul_of_nonneg_left (b j) (norm_nonneg _))
    have hk : ‖B i * P‖ * ‖Q * B j‖ ≤ K :=
      mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)
    refine (norm_three _ _ _).trans ((mul_le_mul hk
      ((word_le_peak A v).trans (estimate _)) (norm_nonneg _)
      ((by positivity : 0 ≤ ‖B i * P‖ * ‖Q * B j‖).trans hk)).trans ?_)
    rw [show v.length + 1 + 1 = 2 + v.length by omega, pow_add, ← mul_assoc,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos rpos 2)).mp (le_max_right _ _))
      (pow_nonneg rpos.le _)

end Through

include hqp ha hb in
theorem through [Fintype ι] [Nonempty ι] (hr : jsr A ≤ 1) (hs : SchurWords A) :
    jsr B ≤ 1 ∧ SchurWords B ∧ (jsr A < 1 ↔ jsr B < 1) := by
  rw [Through.radius A B Q P hqp ha hb]
  exact ⟨hr, Through.lift_schur A B Q P hqp ha hb hs, Iff.rfl⟩

end StrictStability
