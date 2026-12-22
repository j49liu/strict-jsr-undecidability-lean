module

public import StrictStability.Growth

/-! Row inequalities for nonnegative products. The minimum row sum bounds the
joint radius from below by comparing two equal-length repetitions. This avoids
an appeal to a spectral radius formula in the quantitative argument of §7. -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability

variable {ι d : Type} [Fintype d] [DecidableEq d]

def Entrywise (P : Matrix d d ℝ) : Prop := ∀ i j, 0 ≤ P i j

def rowsum (P : Matrix d d ℝ) (i : d) := ∑ j, P i j

omit [DecidableEq d] in
theorem Entrywise.mul {P Q : Matrix d d ℝ} (hP : Entrywise P) (hQ : Entrywise Q) :
    Entrywise (P * Q) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hP i k) (hQ k j)

theorem entrywise_word {A : ι → Matrix d d ℝ} (h : ∀ a, Entrywise (A a)) (w : List ι) :
    Entrywise (word A w) := by
  induction w with
  | nil => intro i j; simp [Matrix.one_apply]; split <;> simp
  | cons a w ih => exact (h a).mul ih

omit [DecidableEq d] in
theorem rowsum_mul (P Q : Matrix d d ℝ) (i : d) :
    rowsum (P * Q) i = ∑ j, P i j * rowsum Q j := by
  simp only [rowsum, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq d] in
theorem Entrywise.rowsum_nonneg {P : Matrix d d ℝ} (h : Entrywise P) (i : d) :
    0 ≤ rowsum P i := Finset.sum_nonneg fun j _ => h i j

theorem Entrywise.rowsum_le {P : Matrix d d ℝ} (h : Entrywise P) (i : d) :
    rowsum P i ≤ ‖P‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hi := Finset.le_sup (f := fun k => ∑ j, ‖P k j‖₊) (Finset.mem_univ i)
  simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (h i _), rowsum]
    using (NNReal.coe_le_coe.mpr hi)

theorem entrywise_pow {P : Matrix d d ℝ} (hp : Entrywise P) (m : ℕ) : Entrywise (P ^ m) := by
  induction m with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> simp
  | succ m ih => rw [pow_succ]; exact ih.mul hp

variable [Nonempty d]

theorem Entrywise.norm_attained {P : Matrix d d ℝ} (h : Entrywise P) :
    ∃ i, ‖P‖ = rowsum P i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => ∑ j, ‖P k j‖₊)
  refine ⟨i, ?_⟩
  rw [Matrix.linfty_opNorm_def, hi, NNReal.coe_sum]
  exact Finset.sum_congr rfl fun j _ => (Real.norm_eq_abs _).trans (abs_of_nonneg (h i j))

theorem Entrywise.norm_lt_iff {P : Matrix d d ℝ} (h : Entrywise P) {b : ℝ} :
    ‖P‖ < b ↔ ∀ i, rowsum P i < b := by
  obtain ⟨i, hi⟩ := h.norm_attained
  exact ⟨fun hp j => (h.rowsum_le j).trans_lt hp, fun hr => hi.trans_lt (hr i)⟩

omit [Nonempty d] in
theorem rowsum_pow {P : Matrix d d ℝ} (hP : Entrywise P) {x : ℝ} (hx : 0 ≤ x)
    (hl : ∀ i, x ≤ rowsum P i) (m : ℕ) (i : d) : x ^ m ≤ rowsum (P ^ m) i := by
  induction m generalizing i with
  | zero => simp [rowsum, Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ', pow_succ', rowsum_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (hl i) (pow_nonneg hx m))
    rw [rowsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hP i j)

variable [Fintype ι] [Nonempty ι] (A : ι → Matrix d d ℝ)

omit [Nonempty d] in
theorem repeated_word_le (w : List ι) (m : ℕ) :
    ‖word A w ^ m‖ ≤ peak A (w.length * m) := by
  have hw : word A (List.replicate m w).flatten = word A w ^ m := by
    induction m with
    | zero => simp
    | succ m ih => simp only [List.replicate_succ, List.flatten_cons, word_append, ih, pow_succ']
  have hl : (List.replicate m w).flatten.length = w.length * m := by
    clear hw
    induction m with
    | zero => simp
    | succ m ih => simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih,
        Nat.mul_succ, Nat.add_comm]
  rw [← hw, ← hl]
  exact word_le_peak A _

theorem lower_rowsum_le_jsr_pow (w : List ι) (hw : 0 < w.length)
    (hp : Entrywise (word A w)) {x : ℝ} (hx : 0 ≤ x)
    (hl : ∀ i, x ≤ rowsum (word A w) i) :
    x ≤ jsr A ^ w.length := by
  by_contra! hlt
  let r := x ^ ((w.length : ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg hx _
  have hrw : r ^ w.length = x := Real.rpow_inv_natCast_pow hx hw.ne'
  have h : jsr A < r := (pow_lt_pow_iff_left₀ (jsr_nonneg A) hr hw.ne').mp
    (hlt.trans_eq hrw.symm)
  obtain ⟨m, hm, hpm⟩ := (jsr_lt_iff A ((jsr_nonneg A).trans_lt h)).mp h
  let i := Classical.arbitrary d
  have hnonneg := entrywise_pow hp m
  have hu := calc
    x ^ m ≤ rowsum (word A w ^ m) i := rowsum_pow hp hx hl _ _
    _ ≤ ‖word A w ^ m‖ := hnonneg.rowsum_le _
    _ ≤ peak A (w.length * m) := repeated_word_le A w m
    _ ≤ peak A m ^ w.length := by rw [Nat.mul_comm]; exact peak_mul_le_pow A _ _ hw
    _ < (r ^ m) ^ w.length := pow_lt_pow_left₀ hpm (peak_nonneg _ _) hw.ne'
    _ = x ^ m := by rw [← pow_mul, Nat.mul_comm, pow_mul, hrw]
  exact (lt_irrefl _ hu)

theorem word_bound_of_row_ratio (hA : ∀ a, Entrywise (A a)) {C : ℝ} (hc : 0 < C)
    (hC : ∀ a i j k, A a i k ≤ C * A a j k) (w : List ι) (hw : 0 < w.length) :
    ‖word A w‖ ≤ C * jsr A ^ w.length := by
  obtain _ | ⟨a,w⟩ := w
  · simp at hw
  have hn := entrywise_word hA (a :: w)
  obtain ⟨i, hi⟩ := hn.norm_attained
  rw [mul_comm, ← div_le_iff₀ hc]
  refine lower_rowsum_le_jsr_pow A _ hw hn (div_nonneg (norm_nonneg _) hc.le) ?_
  intro j
  rw [div_le_iff₀ hc, hi, word_cons, rowsum_mul, rowsum_mul, mul_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC a i j k) ((entrywise_word hA w).rowsum_nonneg k)

theorem peak_bound_of_row_ratio (hA : ∀ a, Entrywise (A a)) {C : ℝ} (hc : 0 < C)
    (hC : ∀ a i j k, A a i k ≤ C * A a j k) (n : ℕ) (hn : 0 < n) :
    peak A n ≤ C * jsr A ^ n := by
  obtain ⟨w, rfl, e⟩ := peak_attained A n
  rw [e]
  exact word_bound_of_row_ratio A hA hc hC w hn

end StrictStability
