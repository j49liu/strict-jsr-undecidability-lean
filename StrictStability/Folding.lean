module

public import StrictStability.FoldingCheck
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

/-!
# From the finite certificate to the cyclic coefficient inequalities

The sign at position i of a cyclic word is encoded by a Boolean, with
false for +1 and true for -1. We use a periodic function on ℕ and sum
over one period. The product of two signs is exclusive or.
-/

@[expose] public section

namespace StrictStability.Folding

open Finset

def bond (u : ℕ → Bool) (i : ℕ) : Bool := xor (u i) (u (i+1))

def window (u : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, i => (bond u i).toNat + 2 * window u j (i + 1)

variable (u : ℕ → Bool)

theorem window_lt (j i : ℕ) : window u j i < 2 ^ j := by
  induction j generalizing i with
  | zero => simp [window]
  | succ j ih =>
    have h := ih (i+1)
    rw [window, pow_succ]
    cases bond u i <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem suffix_window (j i : ℕ) : window u (j+1) i / 2 = window u j (i+1) := by
  rw [window]
  cases bond u i <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem window_succ (j i : ℕ) :
    window u (j+1) i = window u j i + 2 ^ j * (bond u (i+j)).toNat := by
  induction j generalizing i with
  | zero => simp [window]
  | succ j ih =>
    rw [window, ih, window, show i+1+j=i+(j+1) by omega, pow_succ]
    ring

theorem prefix_window (j i : ℕ) : window u (j+1) i % 2 ^ j = window u j i := by
  rw [window_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (window_lt u j i)]

theorem window_bit (j i a : ℕ) (ha : a < j) :
    window u j i / 2 ^ a % 2 = (bond u (i+a)).toNat := by
  induction a generalizing j i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [pow_zero, Nat.div_one, Nat.add_zero, window]
      cases bond u i <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  | succ a ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, suffix_window, ih j (i+1) (by omega)]
      rw [show i+1+a = i+(a+1) by omega]

/-- Defect bit at the start of three consecutive signs. -/
def d (i : ℕ) : ℤ := if u i == u (i+2) then 1 else 0

theorem defect_window (j i a : ℕ) (ha : a + 1 < j) :
    defect (window u j i) a = d u (i+a) := by
  rw [defect, window_bit u j i a (by omega), window_bit u j i (a+1) ha,
    ← Nat.add_assoc]
  unfold bond d
  cases u (i+a) <;> cases u (i+a+1) <;> cases u (i+a+2) <;> rfl

def nLag (n l : ℕ) : ℤ := ∑ i ∈ range n, d u i * d u (i+l)

def nZeros (n : ℕ) : ℤ :=
  ∑ i ∈ range n, (1 - d u i) * (1 - d u (i+1)) * (1 - d u (i+2)) *
    (1 - d u (i+3)) * (1 - d u (i+4)) * (1 - d u (i+5))

def nAlternating (n : ℕ) : ℤ :=
  ∑ i ∈ range n, d u i * (1 - d u (i+1)) * d u (i+2) *
    (1 - d u (i+3)) * d u (i+4) * (1 - d u (i+5))

def cyclicBound (n j : ℕ) : ℤ :=
  bound j (nLag u n 1) (nLag u n 3) (nLag u n 5) (nZeros u n) (nAlternating u n)

theorem sum_target (n j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 8) :
    (∑ i ∈ range n, target j (window u j i)) = cyclicBound u n j := by
  interval_cases j <;>
    simp (disch := decide) [cyclicBound, target, bound, lag, zeros, alternating,
      defect_window, nLag, nZeros, nAlternating, sum_add_distrib, sum_sub_distrib, ← mul_sum]

theorem window_period (n : ℕ) (h : ∀ i, u (i+n) = u i) (j i : ℕ) :
    window u j (i+n) = window u j i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    simp only [window, bond, show i+n+1 = i+1+n by omega, ih, h]

theorem sum_potential (n : ℕ) (h : ∀ i, u (i+n) = u i) (j : ℕ) (hj : 1 ≤ j) :
    (∑ i ∈ range n, (potential j (window u j i / 2) -
      potential j (window u j i % 2 ^ (j-1)))) = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    simp only [Nat.add_sub_cancel, suffix_window, prefix_window]
    rw [sum_range_sub (fun i => potential (j+1) (window u j i))]
    simpa only [Nat.zero_add, sub_eq_zero] using
      congrArg (potential (j+1)) (window_period u n h j 0)

/-- Sum of the integer-scaled coefficients on a cyclic word. -/
def rawSum (n j : ℕ) : ℤ := ∑ i ∈ range n, coeff j (window u j i)

theorem telescope (n : ℕ) (h : ∀ i, u (i+n) = u i) (j : ℕ)
    (hj : 1 ≤ j) (hu : j ≤ 8) :
    (∑ i ∈ range n, residual j (window u j i)) =
      8 * (rawSum u n j - scale j * cyclicBound u n j) := by
  unfold residual rawSum
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum,
    sum_target u n j hj hu, sum_potential u n h j hj]
  ring

/-- Cyclic coefficient bounds for every degree 1 through 8, with
equality in degrees 1 through 4. Both sides use the same integer scale. -/
theorem scaled_bounds (n : ℕ) (h : ∀ i, u (i+n) = u i) (j : ℕ)
    (hj : 1 ≤ j) (hu : j ≤ 8) :
    rawSum u n j ≤ scale j * cyclicBound u n j ∧
    (j ≤ 4 → rawSum u n j = scale j * cyclicBound u n j) := by
  have edge (i : ℕ) := edge_bound j (window u j i) hj hu (window_lt u j i)
  have ht := telescope u n h j hj hu
  constructor
  · have hs : (∑ i ∈ range n, residual j (window u j i)) ≤ 0 :=
      sum_nonpos fun i _ => (edge i).1
    omega
  · intro h₄
    have hs : (∑ i ∈ range n, residual j (window u j i)) = 0 :=
      sum_eq_zero fun i _ => (edge i).2 h₄
    omega

/-- The coefficient sum after removing the common factor `2 j 2^j`. -/
def cyclicCoeff (n j : ℕ) : ℚ := (rawSum u n j : ℚ) / (scale j : ℚ)

theorem cyclic_bounds (n : ℕ) (h : ∀ i, u (i+n) = u i) (j : ℕ)
    (hj : 1 ≤ j) (hu : j ≤ 8) :
    cyclicCoeff u n j ≤ (cyclicBound u n j : ℚ) ∧
    (j ≤ 4 → cyclicCoeff u n j = (cyclicBound u n j : ℚ)) := by
  have hp : (0 : ℚ) < scale j := by
    have hpos : 0 < j := hj
    unfold scale
    positivity
  obtain ⟨hl, he⟩ := scaled_bounds u n h j hj hu
  unfold cyclicCoeff
  constructor
  · apply (div_le_iff₀ hp).mpr
    rw [mul_comm]
    exact_mod_cast hl
  · intro h₄
    apply (div_eq_iff hp.ne').mpr
    rw [mul_comm]
    exact_mod_cast he h₄

/-- The eight inequalities in the finite coefficient lemma of Appendix A. -/
theorem coefficient_certificate (n : ℕ) (h : ∀ i, u (i+n) = u i) :
    cyclicCoeff u n 1 = 0 ∧ cyclicCoeff u n 2 = 0 ∧ cyclicCoeff u n 3 = 0 ∧
    cyclicCoeff u n 4 = -4 * (nLag u n 1 : ℚ) ∧
    cyclicCoeff u n 5 ≤ 128 * (nLag u n 1 : ℚ) ∧
    cyclicCoeff u n 6 ≤ 128 * (nLag u n 1 : ℚ) - 8 * (nLag u n 3 : ℚ) ∧
    cyclicCoeff u n 7 ≤ 128 * ((nLag u n 1 : ℚ) + nLag u n 3) ∧
    cyclicCoeff u n 8 ≤ 128 * ((nLag u n 1 : ℚ) + nLag u n 3) -
      nLag u n 5 - nZeros u n - nAlternating u n := by
  have h₁ := (cyclic_bounds u n h 1 (by decide) (by decide)).2 (by decide)
  have h₂ := (cyclic_bounds u n h 2 (by decide) (by decide)).2 (by decide)
  have h₃ := (cyclic_bounds u n h 3 (by decide) (by decide)).2 (by decide)
  have h₄ := (cyclic_bounds u n h 4 (by decide) (by decide)).2 (by decide)
  have h₅ := (cyclic_bounds u n h 5 (by decide) (by decide)).1
  have h₆ := (cyclic_bounds u n h 6 (by decide) (by decide)).1
  have h₇ := (cyclic_bounds u n h 7 (by decide) (by decide)).1
  have h₈ := (cyclic_bounds u n h 8 (by decide) (by decide)).1
  simp [cyclicBound, bound] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [neg_mul]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end StrictStability.Folding
