module

public import StrictStability.FoldingSeries
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Primitive-root sums in the six rows

The geometric sum over all roots is explicit. For orders three and nine
subtract the sum over roots of the preceding power of three.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding

open Finset Polynomial

theorem all_roots_pow (r j : ℕ) (hr : 0 < r) :
    ∑ ω ∈ nthRootsFinset r (1:ℂ), ω^j = if r ∣ j then (r:ℂ) else 0 := by
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ r :=
    ⟨_, Complex.isPrimitiveRoot_exp r hr.ne'⟩
  have he : ∑ i ∈ range r, (ζ^j)^i = ∑ ω ∈ nthRootsFinset r (1:ℂ), ω^j := by
    refine sum_bij (fun i _ => ζ^i) ?_ ?_ ?_ ?_
    · intro i _
      rw [mem_nthRootsFinset hr, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · exact fun _ hi _ hk => hζ.pow_inj (mem_range.mp hi) (mem_range.mp hk)
    · intro ω hω
      obtain ⟨i,hi,he⟩ := hζ.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hr _).mp hω)
      exact ⟨i,mem_range.mpr hi,he⟩
    · intro i _
      rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [← he]
  split
  next hd =>
    rw [(hζ.pow_eq_one_iff_dvd j).mpr hd]
    simp
  next hd =>
    rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd j).mp hd), ← pow_mul, Nat.mul_comm,
      pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

private theorem all_one (j : ℕ) : ∑ ω ∈ primitiveRoots 1 ℂ, ω^j = 1 := by
  simp

private theorem all_three (j : ℕ) :
    (∑ ω ∈ primitiveRoots 3 ℂ, ω^j) + 1 = if 3 ∣ j then (3:ℂ) else 0 := by
  have h := all_roots_pow 3 j (by decide)
  rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
    show Nat.divisors 3 = {3,1} by decide, biUnion_insert, singleton_biUnion,
    sum_union (IsPrimitiveRoot.disjoint (by decide : 3 ≠ 1)), all_one] at h
  simpa using h

private theorem all_nine (j : ℕ) :
    (∑ ω ∈ primitiveRoots 9 ℂ, ω^j) + (if 3 ∣ j then 3 else 0) =
      if 9 ∣ j then (9:ℂ) else 0 := by
  have h := all_roots_pow 9 j (by decide)
  have hd : Disjoint (primitiveRoots 9 ℂ) (primitiveRoots 3 ℂ ∪ primitiveRoots 1 ℂ) :=
    disjoint_union_right.mpr ⟨IsPrimitiveRoot.disjoint (by decide),
      IsPrimitiveRoot.disjoint (by decide)⟩
  rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
    show Nat.divisors 9 = {9,3,1} by decide, biUnion_insert, biUnion_insert,
    singleton_biUnion, sum_union hd, sum_union (IsPrimitiveRoot.disjoint (by decide : 3 ≠ 1)),
    all_one, all_three] at h
  simpa using h

theorem primitive_sum_pow {r : ℕ} (hr : r = 1 ∨ r = 3 ∨ r = 9) (j : ℕ) :
    (∑ ω : primitiveRoots r ℂ, ω.val ^ j) = (rootSum r j : ℂ) := by
  rw [sum_coe_sort (primitiveRoots r ℂ) (fun x => x^j)]
  rcases hr with rfl | rfl | rfl
  · simp [rootSum]
  · rw [eq_sub_of_add_eq (all_three j)]
    norm_num [rootSum, Nat.dvd_iff_mod_eq_zero]
    omega
  · rw [eq_sub_of_add_eq (all_nine j)]
    norm_num [rootSum, Nat.dvd_iff_mod_eq_zero]

theorem rootSum_abs {r : ℕ} (hr : r = 1 ∨ r = 3 ∨ r = 9) (j : ℕ) :
    |(rootSum r j : ℝ)| ≤ if r = 1 then (1:ℝ) else if r = 3 then 2 else 6 := by
  rcases hr with rfl | rfl | rfl
  · norm_num [rootSum]
  · norm_num [rootSum]
    split_ifs <;> norm_num
    omega
  · norm_num [rootSum]
    split_ifs <;> norm_num
    omega

end StrictStability.Folding
