module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Joint spectral radius and the finite test for strict stability (Sections 1 and 2).
We use the maximum absolute row sum norm and multiply letters in displayed order. -/

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability

variable {ι d : Type} [Fintype d] [DecidableEq d]
variable (A : ι → Matrix d d ℝ)

/-- Matrix product of a word in the alphabet of generator indices. -/
def word (w : List ι) : Matrix d d ℝ := (w.map A).prod

@[simp] theorem word_nil : word A [] = 1 := rfl

@[simp] theorem word_cons (i : ι) (w : List ι) :
    word A (i :: w) = A i * word A w := rfl

@[simp] theorem word_append (u v : List ι) :
    word A (u ++ v) = word A u * word A v := by simp [word]

variable [Fintype ι] [Nonempty ι]

/-- The maximum norm of the products of length n, including the empty product at zero. -/
def peak (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w : Fin n → ι => ‖word A (List.ofFn w)‖

theorem peak_attained (n : ℕ) : ∃ w : List ι, w.length = n ∧ peak A n = ‖word A w‖ := by
  obtain ⟨w, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun w : Fin n → ι => ‖word A (List.ofFn w)‖)
  exact ⟨List.ofFn w, List.length_ofFn, h⟩

theorem word_le_peak (w : List ι) : ‖word A w‖ ≤ peak A w.length := by
  simpa only [peak, List.ofFn_get] using Finset.le_sup'
    (fun v : Fin w.length → ι => ‖word A (List.ofFn v)‖) (Finset.mem_univ w.get)

theorem peak_nonneg (n : ℕ) : 0 ≤ peak A n := by
  obtain ⟨_, _, h⟩ := peak_attained A n
  exact h.symm ▸ norm_nonneg _

theorem peak_lt_iff (n : ℕ) (r : ℝ) :
    peak A n < r ↔ ∀ w, w.length = n → ‖word A w‖ < r := by
  constructor
  · rintro h w rfl
    exact lt_of_le_of_lt (word_le_peak A w) h
  · intro h
    obtain ⟨w, hw, e⟩ := peak_attained A n
    exact e.symm ▸ h w hw

theorem peak_add (n m : ℕ) : peak A (n+m) ≤ peak A n * peak A m := by
  obtain ⟨w, hw, e⟩ := peak_attained A (n+m)
  rw [e, ← List.take_append_drop n w, word_append]
  refine (Matrix.linfty_opNorm_mul _ _).trans ?_
  have ht := word_le_peak A (w.take n)
  have hd := word_le_peak A (w.drop n)
  rw [List.length_take_of_le (by omega : n ≤ w.length)] at ht
  rw [List.length_drop, hw, Nat.add_sub_cancel_left] at hd
  exact mul_le_mul ht hd (norm_nonneg _) (peak_nonneg A _)

/-- The infimum formula for the joint spectral radius. Using n+1 excludes length zero. -/
def jsr : ℝ := ⨅ n : ℕ, peak A (n+1) ^ ((↑(n+1 : ℕ) : ℝ)⁻¹)

theorem jsr_nonneg : 0 ≤ jsr A :=
  le_ciInf fun n => Real.rpow_nonneg (peak_nonneg A (n+1)) _

theorem jsr_pow_le_peak {n : ℕ} (hn : 0 < n) : jsr A ^ n ≤ peak A n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : jsr A ≤ peak A (m+1) ^ ((↑(m+1 : ℕ) : ℝ)⁻¹) :=
    ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact Real.rpow_nonneg (peak_nonneg A _) _⟩ m
  exact (pow_le_pow_left₀ (jsr_nonneg A) h _).trans_eq
    (Real.rpow_inv_natCast_pow (peak_nonneg A _) hn.ne')

theorem jsr_lt_iff {r : ℝ} (hr : 0 < r) :
    jsr A < r ↔ ∃ n : ℕ, 0 < n ∧ peak A n < r ^ n := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt (show
      (⨅ n : ℕ, peak A (n+1) ^ ((↑(n+1 : ℕ) : ℝ)⁻¹)) < r from h)
    have hpow := pow_lt_pow_left₀ hm (Real.rpow_nonneg (peak_nonneg A _) _) (Nat.succ_ne_zero m)
    rw [Real.rpow_inv_natCast_pow (peak_nonneg A _) (Nat.succ_ne_zero m)] at hpow
    exact ⟨m+1, Nat.succ_pos _, hpow⟩
  · rintro ⟨n, hn, hn'⟩
    exact (pow_lt_pow_iff_left₀ (jsr_nonneg A) hr.le hn.ne').mp
      (lt_of_le_of_lt (jsr_pow_le_peak A hn) hn')

theorem strict_stability_iff :
    jsr A < 1 ↔ ∃ n : ℕ, 0 < n ∧ ∀ w, w.length = n → ‖word A w‖ < 1 := by
  simp only [jsr_lt_iff A zero_lt_one, one_pow, peak_lt_iff]

theorem peak_mul_le_pow (m k : ℕ) (hk : 0 < k) :
    peak A (m*k) ≤ peak A m ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · simp [h]
    rw [Nat.mul_succ, pow_succ]
    exact (peak_add A _ _).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (peak_nonneg A _))

theorem jsr_le_one_of_bounded {C : ℝ} (h : ∀ w, ‖word A w‖ ≤ C) : jsr A ≤ 1 := by
  by_contra! hgt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max C 1) hgt
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by
    intro he
    rw [he, pow_zero] at hm
    exact (not_lt_of_ge (le_max_right C 1)) hm)
  obtain ⟨w, _, hw⟩ := peak_attained A m
  exact (not_lt_of_ge ((jsr_pow_le_peak A hm0).trans
    (hw.le.trans ((h w).trans (le_max_left C 1))))) hm

/-- Uniform growth at every rate strictly above the joint radius. -/
theorem peak_exponential {r : ℝ} (h : jsr A < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, peak A n ≤ C * r ^ n := by
  have hr := lt_of_le_of_lt (jsr_nonneg A) h
  obtain ⟨m, hm, hm'⟩ := (jsr_lt_iff A hr).mp h
  let C := (Finset.range m).sup' (Finset.nonempty_range_iff.mpr hm.ne')
    fun i => peak A i / r ^ i
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m
    · apply (div_le_iff₀ (pow_pos hr n)).mp
      exact le_trans (Finset.le_sup' (fun i => peak A i / r ^ i)
        (Finset.mem_range.mpr hn)) (le_max_left C _)
    · have he : n = n - m + m := by omega
      have hi := ih (n-m) (by omega)
      calc
        peak A n = peak A (n-m+m) := congrArg _ he
        _ ≤ peak A (n-m) * peak A m := peak_add A _ _
        _ ≤ (max C 1 * r ^ (n-m)) * r ^ m :=
          mul_le_mul hi hm'.le (peak_nonneg A m) (by positivity)
        _ = max C 1 * r ^ n := by rw [mul_assoc, ← pow_add, ← he]

theorem strict_stability_iff_exponential :
    jsr A < 1 ↔ ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ w, ‖word A w‖ ≤ C * r ^ w.length := by
  constructor
  · intro h
    obtain ⟨r, hr, hr'⟩ := exists_between h
    obtain ⟨C, hC, hg⟩ := peak_exponential A hr
    exact ⟨C, r, hC, (jsr_nonneg A).trans_lt hr, hr', fun w =>
      (word_le_peak A w).trans (hg _)⟩
  · rintro ⟨C, r, hC, hr, hr', hg⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hC) hr'
    refine (strict_stability_iff A).mpr ⟨n+1, Nat.succ_pos _, fun w hw => ?_⟩
    apply lt_of_le_of_lt (hg w)
    rw [hw, mul_comm, ← lt_div_iff₀ hC]
    exact (pow_le_pow_of_le_one hr.le hr'.le (Nat.le_succ n)).trans_lt hn

end StrictStability
