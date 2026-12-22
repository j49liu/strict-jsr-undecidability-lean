module

public import StrictStability.Folding
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# Correctness of the unrolled degree-eight recurrence

The definitions in FoldingCheck use integer jets in the variable y = z/2.
Here we change back to z and prove the corresponding coefficient equations
for the first eight degrees by Cauchy products. We also verify that the
integer rescaling cancels in the six rows of the factor table.
-/

@[expose] public section

namespace StrictStability.Folding

open Finset

/-- Value of the parameter k specified by the Boolean. -/
def parameter (half : Bool) : ℚ := if half then 1/2 else 1

/-- The first bond sign of a window. -/
def firstSign (w : ℕ) : ℚ := if w % 2 == 0 then 1 else -1

/-- A jet of prescribed constant term, expressed in the original variable z. -/
def series (c : ℚ) (f : Jet) (n : ℕ) : ℚ :=
  match n with
  | 0 => c
  | 1 => f.c1 / 2
  | 2 => f.c2 / 4
  | 3 => f.c3 / 8
  | 4 => f.c4 / 16
  | 5 => f.c5 / 32
  | 6 => f.c6 / 64
  | 7 => f.c7 / 128
  | 8 => f.c8 / 256
  | _ => 0

/-- Coefficient n of the Cauchy product. -/
def prodCoeff (f g : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), f i * g (n-i)

/-- P has constant term one and satisfies P² = P - (1-k)² z². -/
theorem p_coeff (half : Bool) (n : ℕ) (hn : n ≤ 8) :
    prodCoeff (series 1 (p half)) (series 1 (p half)) n =
      series 1 (p half) n - if n = 2 then (1 - parameter half)^2 else 0 := by
  cases half <;> interval_cases n <;> norm_num [prodCoeff, sum_range_succ, series, p, one, parameter]

/-- The local jet H satisfies P H = x z R / 2, where R is the tail value. -/
theorem terms_coeff (half : Bool) (w : ℕ) (r : Jet) (n : ℕ) (hn : n ≤ 8) :
    prodCoeff (series 1 (p half)) (series 0 (terms half w r)) n =
      if n = 0 then 0 else firstSign w * series 1 r (n-1) / 2 := by
  by_cases hw : w % 2 = 0 <;> cases half <;> interval_cases n <;>
    norm_num [prodCoeff, sum_range_succ, series, p, one, terms, firstSign, hw] <;> ring

/-- The output jet represents R̃ solving
(R̃ - 1) (1 - 2k H) = 2 H. -/
theorem substitute_coeff (half : Bool) (h : Jet) (n : ℕ) (hn : n ≤ 8) :
    series 0 (substitute half h) n =
      2 * series 0 h n + 2 * parameter half *
        prodCoeff (series 0 h) (series 0 (substitute half h)) n := by
  cases half <;> interval_cases n <;>
    norm_num [prodCoeff, sum_range_succ, series, substitute, parameter] <;> ring

/-- A jet for the denominator 1 - 2k H. -/
def denominator (half : Bool) (h : Jet) : Jet :=
  let a : ℤ := if half then -1 else -2
  ⟨a*h.c1, a*h.c2, a*h.c3, a*h.c4, a*h.c5, a*h.c6, a*h.c7, a*h.c8⟩

theorem denominator_coeff (half : Bool) (h : Jet) (n : ℕ) (hn : n ≤ 8) :
    series 1 (denominator half h) n =
      (if n = 0 then 1 else 0) - 2 * parameter half * series 0 h n := by
  cases half <;> interval_cases n <;>
    norm_num [series, denominator, parameter] <;> ring

/-- The coefficient of the logarithm in the original variable. -/
def logSeries (f : Jet) (j : ℕ) : ℚ :=
  if j = 0 then 0 else (logCoeff f j : ℚ) / (j * 2 ^ j)

/-- Compute the coefficient of z U' / U. The equation is triangular,
since the constant term of U is one. -/
theorem log_coeff (f : Jet) (n : ℕ) (hn : n ≤ 8) :
    prodCoeff (series 1 f) (fun i => i * logSeries f i) n =
      n * series 1 f n := by
  interval_cases n <;>
    norm_num [prodCoeff, sum_range_succ, series, logSeries, logCoeff] <;> ring

/-- The local coefficient in z, with the original logarithm weights. -/
def localSeries (half : Bool) (j w : ℕ) : ℚ :=
  let h := terms half w (iterate half (j - 1) (w / 2))
  logSeries (p half) j / 2 + logSeries (denominator half h) j

theorem local_scaled (half : Bool) (j w : ℕ) (hj : 1 ≤ j) :
    (localCoeff half j w : ℚ) = scale j * localSeries half j w := by
  change ((logCoeff (p half) j + 2 * logCoeff (denominator half
    (terms half w (iterate half (j - 1) (w / 2)))) j : ℤ) : ℚ) = _
  have hj' : j ≠ 0 := by omega
  simp only [localSeries, logSeries, scale, hj', ite_false]
  push_cast
  field_simp

/-- One unscaled summand from the six-row table of factors. -/
def rationalRow (half : Bool) (m r h j w : ℕ) : ℚ :=
  if m ∣ j then (h : ℚ) * rootSum r (j/m) * localSeries half (j/m) w
  else 0

theorem row_scaled (half : Bool) (m r h j w : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    (row half m r h j w : ℚ) = scale j * rationalRow half m r h j w := by
  by_cases hd : m ∣ j
  · have hl := Nat.div_pos (Nat.le_of_dvd hj hd) hm
    have hmul : (m : ℚ) * ((j/m : ℕ) : ℚ) = (j : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hd
    have hpow : (2 : ℚ) ^ (j - j/m) * 2 ^ (j/m) = 2 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self _ _)]
    simp only [rationalRow, row, hd, beq_iff_eq, Nat.mod_eq_zero_of_dvd hd, ite_true]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    rw [local_scaled half (j/m) w hl]
    unfold scale
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    calc
      _ = 2 * ((m : ℚ) * ((j/m : ℕ) : ℚ)) * (2 ^ (j - j/m) * (2 : ℚ) ^ (j/m)) *
          (h * rootSum r (j/m) * localSeries half (j/m) w) := by ring
      _ = _ := by rw [hmul, hpow]
  · have hz : j % m ≠ 0 := fun hz => hd (Nat.dvd_of_mod_eq_zero hz)
    simp [rationalRow, hd, row, hz]

def psi (j w : ℕ) : ℚ :=
  rationalRow true 1 3 2 j w + rationalRow false 1 1 1 j w +
  rationalRow false 1 9 1 j w + rationalRow false 3 1 2 j w +
  rationalRow false 5 1 1 j w + rationalRow false 7 3 1 j w

theorem coeff_scaled (j w : ℕ) (hj : 1 ≤ j) :
    (coeff j w : ℚ) = scale j * psi j w := by
  unfold coeff psi
  push_cast
  simp (disch := first | assumption | decide) only [row_scaled, mul_add]

/-- Recover the sum of local rational coefficients over a full period. -/
theorem cyclicCoeff_eq (u : ℕ → Bool) (n j : ℕ) (hj : 1 ≤ j) :
    cyclicCoeff u n j = ∑ i ∈ range n, psi j (window u j i) := by
  have hp : (0 : ℚ) < scale j := by
    have hpos : 0 < j := hj
    unfold scale
    positivity
  unfold cyclicCoeff rawSum
  apply (div_eq_iff hp.ne').mpr
  rw [mul_comm, mul_sum, Int.cast_sum]
  exact sum_congr rfl fun _ _ => coeff_scaled _ _ hj

end StrictStability.Folding
