module

public import StrictStability.FoldingRoots
public import StrictStability.FoldingRemainder

/-!
# Assembling the analytic expansion from the two basic factors

The primitive-root sum acts on each Taylor coefficient separately.
Reindexing each series by the power m of the row produces the same
local rational coefficients used in the finite certificate.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding

open Finset

/-- Single-factor local series and their first eight coefficients.
A longer window in the last field is allowed because the coefficient
of order k only uses its first k bonds. -/
structure FactorSeries (f : Identity.Factors) where
  term : Bool → ℕ → Signs → ℂ
  zero : ∀ half w, term half 0 w = 0
  bound : ∀ half j w, ‖term half j w‖ ≤ 100^j
  expansion : ∀ half (z : ℂ), z ≠ 0 → ‖z‖ ≤ 1/10^40 → ∀ w : Cycle,
    HasSum (fun j : ℕ => w.windowSum j (fun xs => (term half j xs * z^j).re))
      (Real.log (spectralRadius ℂ ((f.data half z).product w.letters)).toReal)
  low : ∀ half k j, 0 < k → k ≤ j → j ≤ 8 → ∀ (w : Cycle) i,
    term half k (w.block i (k+1)) = (localSeries half k (window w.u j i) : ℂ)

namespace FactorSeries

variable {f : Identity.Factors} (p : FactorSeries f)

def row (half : Bool) (m r j : ℕ) (xs : Signs) : ℝ :=
  if m ∣ j then (rootSum r (j/m) : ℝ) * (p.term half (j/m) (xs.take (j/m+1))).re else 0

theorem row_block (half : Bool) (m r j : ℕ) (hd : m ∣ j) (w : Cycle) (i : ℕ) :
    p.row half m r j (w.block i (j+1)) =
    (rootSum r (j/m) : ℝ) * (p.term half (j/m) (w.block i (j/m+1))).re := by
  rw [row, ite_eq_left hd]
  have he := w.inside_block (a := i) (n := j+1) (i := 0) (j := j/m+1)
    (by have := Nat.div_le_self j m; omega)
  simp only [Nat.add_zero, List.drop_zero] at he
  rw [he]

theorem row_bound (half : Bool) (m r j : ℕ) (hr : r = 1 ∨ r = 3 ∨ r = 9) (xs : Signs) :
    |p.row half m r j xs| ≤
      (if r = 1 then (1:ℝ) else if r = 3 then 2 else 6) * 100^j := by
  rw [row]
  split
  · rw [abs_mul]
    exact mul_le_mul (rootSum_abs hr _) ((Complex.abs_re_le_norm _).trans ((p.bound ..).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self j m))))
      (abs_nonneg _) (by split_ifs <;> norm_num)
  · split_ifs <;> rw [abs_zero] <;> positivity

private theorem real_sum {r : ℕ} (hr : r = 1 ∨ r = 3 ∨ r = 9) (s : ℝ) (m k : ℕ) (c : ℂ) :
    ∑ ω : primitiveRoots r ℂ, (c * ((s:ℂ)^m * ω.val)^k).re =
    (rootSum r k : ℝ) * c.re * s^(m*k) := by
  simp only [← Complex.re_sum, mul_pow, ← mul_sum, primitive_sum_pow hr k,
    ← pow_mul, ← Complex.ofReal_pow]
  rw [mul_comm c, mul_assoc, Complex.re_ofReal_mul]
  simp [Complex.mul_re]
  ring

theorem hasSum_row (half : Bool) {m r : ℕ} (hm : 0 < m)
    (hr : r = 1 ∨ r = 3 ∨ r = 9) {s : ℝ} (hs : Small s) (w : Cycle) :
    HasSum (fun j : ℕ => w.windowSum j (p.row half m r j) * s^j)
      (f.row half m r s w.letters) := by
  have hi : Function.Injective (fun k => m*k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  refine (hi.hasSum_iff ?_).mp ?_
  · intro j hj
    have hd : ¬ m ∣ j := by
      rintro ⟨n,rfl⟩
      exact hj ⟨n,rfl⟩
    simp [Cycle.windowSum, Cycle.localSum, row, hd]
  have hp : ∀ ω : primitiveRoots r ℂ,
      HasSum (fun k : ℕ => w.windowSum k (fun xs => (p.term half k xs * ((s:ℂ)^m * ω.val)^k).re))
      (Real.log (spectralRadius ℂ
        ((f.data half ((s:ℂ)^m * ω.val)).product w.letters)).toReal) := by
    intro ω
    have hn : r ≠ 0 := by omega
    have ho := isPrimitiveRoot_of_mem_primitiveRoots ω.property
    apply p.expansion
    · exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hs.1.ne')) (ho.ne_zero hn)
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1,
        Complex.norm_eq_one_of_pow_eq_one ho.pow_eq_one hn, mul_one]
      exact (pow_le_of_le_one hs.1.le (hs.2.trans (by norm_num)) hm.ne').trans hs.2
  have hh := hasSum_sum (s := univ) (fun ω _ => hp ω)
  unfold Identity.Factors.row
  convert hh using 1
  funext k
  simp only [Function.comp_apply, Cycle.windowSum, Cycle.localSum,
    p.row_block half m r (m*k) (dvd_mul_right m k), Nat.mul_div_cancel_left k hm]
  rw [sum_comm (s := univ), sum_mul]
  exact sum_congr rfl fun _ _ => (real_sum hr s m k _).symm

def all (j : ℕ) (xs : Signs) : ℝ :=
  2 * p.row true 1 3 j xs + p.row false 1 1 j xs + p.row false 1 9 j xs +
  2 * p.row false 3 1 j xs + p.row false 5 1 j xs + p.row false 7 3 j xs

theorem all_bound (j : ℕ) (xs : Signs) : |p.all j xs| ≤ 16*100^j := by
  have h₁ := p.row_bound true 1 3 j (by decide) xs
  have h₂ := p.row_bound false 1 1 j (by decide) xs
  have h₃ := p.row_bound false 1 9 j (by decide) xs
  have h₄ := p.row_bound false 3 1 j (by decide) xs
  have h₅ := p.row_bound false 5 1 j (by decide) xs
  have h₆ := p.row_bound false 7 3 j (by decide) xs
  unfold all
  norm_num [abs_le] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem hasSum_all {s : ℝ} (hs : Small s) (w : Cycle) :
    HasSum (fun j : ℕ => w.windowSum j (p.all j) * s^j) (f.potential s w) := by
  have h₁ := (p.hasSum_row true (m := 1) (r := 3) (by decide) (by decide) hs w).mul_left 2
  have h₂ := p.hasSum_row false (m := 1) (r := 1) (by decide) (by decide) hs w
  have h₃ := p.hasSum_row false (m := 1) (r := 9) (by decide) (by decide) hs w
  have h₄ := (p.hasSum_row false (m := 3) (r := 1) (by decide) (by decide) hs w).mul_left 2
  have h₅ := p.hasSum_row false (m := 5) (r := 1) (by decide) (by decide) hs w
  have h₆ := p.hasSum_row false (m := 7) (r := 3) (by decide) (by decide) hs w
  unfold Identity.Factors.potential Identity.Factors.F
  convert (((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆) using 1
  funext j
  simp only [Cycle.windowSum, Cycle.localSum, all, sum_add_distrib, ← mul_sum]
  ring

theorem row_low (half : Bool) (m r h j : ℕ) (hm : 0 < m) (hj : 0 < j) (hj' : j ≤ 8)
    (w : Cycle) (i : ℕ) : (h:ℝ) * p.row half m r j (w.block i (j+1)) =
    (rationalRow half m r h j (window w.u j i) : ℝ) := by
  by_cases hd : m ∣ j
  · rw [row_block p half m r j hd, p.low half (j/m) j
      (Nat.div_pos (Nat.le_of_dvd hj hd) hm) (Nat.div_le_self j m) hj']
    simp [rationalRow, hd, mul_assoc]
  · simp [row,rationalRow,hd]

theorem all_low (j : ℕ) (hj : 0 < j) (hj' : j ≤ 8) (w : Cycle) (i : ℕ) :
    p.all j (w.block i (j+1)) = (psi j (window w.u j i) : ℝ) := by
  unfold all psi
  push_cast
  simp (disch := first | assumption | decide) only [← p.row_low, Nat.cast_one, Nat.cast_ofNat,
    one_mul]

theorem windowSum_low (j : ℕ) (hj : 0 < j) (hj' : j ≤ 8) (w : Cycle) :
    w.windowSum j (p.all j) = w.f j := by
  unfold Cycle.windowSum Cycle.localSum Cycle.f
  rw [cyclicCoeff_eq w.u w.len j hj]
  simp only [p.all_low j hj hj', Nat.zero_add, Rat.cast_sum]

theorem taylor8 (s : ℝ) (w : Cycle) :
    ∑ j ∈ range 9, w.windowSum j (p.all j) * s^j = w.taylor8 s := by
  have hz : w.windowSum 0 (p.all 0) = 0 := by
    simp [Cycle.windowSum, Cycle.localSum, all, row, p.zero]
  simp (disch := decide) only [sum_range_succ, sum_range_zero, hz, zero_mul, zero_add,
    pow_one, p.windowSum_low, Cycle.taylor8, Cycle.taylor4]

include p in
theorem tail : LocalTail f.potential := by
  intro s hs
  refine ⟨fun j xs => p.all j xs * s^j, ?_, ?_⟩
  · intro j _ w i
    rw [abs_mul, abs_of_pos (pow_pos hs.1 j), mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.all_bound ..) (pow_nonneg hs.1.le _)
  · intro w
    have h : HasSum (fun n : ℕ => w.windowSum (n+9) (p.all (n+9)) * s^(n+9))
        (f.potential s w - w.taylor8 s) := by
      apply (hasSum_nat_add_iff (f := fun j => w.windowSum j (p.all j) * s^j) 9).mpr
      rw [p.taylor8, sub_add_cancel]
      exact p.hasSum_all hs w
    simpa only [Cycle.windowSum, Cycle.localSum, sum_mul] using h

end FactorSeries
end StrictStability.Folding
