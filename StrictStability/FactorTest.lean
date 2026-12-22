module

public import StrictStability.Dyadic
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Positivity

/-! An exact finite test for membership in the paperfolding language.
The depth bound is linear in the length. This deliberately uses a larger
finite search than necessary so the proof works uniformly at length zero. -/

@[expose] public section
namespace StrictStability.Paperfolding
open Phase

def residue (z : ℤ) (n : ℕ) : Fin (2^n) :=
  ⟨(z % (2:ℤ)^n).toNat, by
    have h : 0 < (2:ℤ)^n := by positivity
    have hl := Int.emod_lt_of_pos z h
    have hh : (((z % (2:ℤ)^n).toNat) : ℤ) < (2:ℤ)^n := by
      rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne')]
    exact_mod_cast hh⟩

theorem residue_dvd (z : ℤ) (n : ℕ) : (2:ℤ)^n ∣ z - ↑(residue z n).val := by
  have h := Int.emod_add_mul_ediv z ((2:ℤ)^n)
  refine ⟨z / 2^n, ?_⟩
  simp only [residue, Int.toNat_of_nonneg (Int.emod_nonneg z (pow_ne_zero n
    (by decide : (2:ℤ) ≠ 0)))]
  omega

def Check (w : List Bool) (z : Fin (2^(w.length+4))) (b : Fin (w.length+2) → Bool) :=
  ∀ i : Fin w.length, ∀ k : Fin (w.length+2), ∀ r : Fin 4,
    (r.val : ℤ) % 2 ≠ 0 →
    (2:ℤ)^(k.val+2) ∣ z.val + (i.val : ℤ) - 2^k.val * (r.val : ℤ) →
    w.get i = (b k ^^ chi r.val)

def Accept (w : List Bool) := ∃ z b, Check w z b

instance (w : List Bool) : Decidable (Accept w) := by
  unfold Accept Check
  infer_instance

theorem factor_accept (w : List Bool) (hw : Factor w) : Accept w := by
  obtain ⟨a,b,x,h,e⟩ := hw
  let z := residue a (w.length+4)
  refine ⟨z, fun k => b k.val, fun i k r hr hd => ?_⟩
  have hdz := (pow_dvd_pow (2:ℤ) (show k.val+2 ≤ w.length+4 by omega)).trans
    (residue_dvd a (w.length+4))
  have hsign := ofInt_iff.mpr h i.val k.val r.val
  have hx : x i.val = w.get i := by
    have hh := congrFun (List.ofFn_injective (e.trans (List.ofFn_get w).symm)) i
    simpa using hh
  rw [← hx]
  apply hsign _ hr
  change (2:ℤ)^(k.val+2) ∣ a + (i.val:ℤ) - 2^k.val * r.val
  convert dvd_add hdz hd using 1
  dsimp [z]
  ring

theorem accept_factor (w : List Bool) (hw : Accept w) : Factor w := by
  obtain ⟨z,b,h⟩ := hw
  let u : ℤ → Bool := fun i => (w[i.toNat]?).getD false
  let c : Directive := fun k => if hk : k < w.length+2 then b ⟨k,hk⟩ else false
  have he : segment u 0 w.length = w := by
    apply List.ext_getElem
    · simp
    intro i _ hi
    simp [segment, u]
  obtain ⟨a,ha⟩ := (ofInt z.val).represent w.length
  suffices hf : Factor (segment u 0 w.length) by rwa [he] at hf
  apply extend (z := a) (b := c)
  intro i h0 hi k r hkr hr
  rcases ha i h0 hi k ⟨r,hkr⟩ with hz | ⟨hk,hd⟩
  · exact (mul_ne_zero (pow_ne_zero k (by decide : (2:ℤ) ≠ 0)) (by omega : r ≠ 0)
      (hkr.symm.trans hz)).elim
  let t : Fin 4 := ⟨(r%4).toNat, by omega⟩
  have ht : (t.val:ℤ) = r%4 := by dsimp [t]; omega
  have hi' : i.toNat < w.length := by omega
  have ht' : chi t.val = chi r := by simp [chi, ht]
  have hh := h ⟨_,hi'⟩ ⟨_,hk⟩ t (by omega)
  simp only [Int.toNat_of_nonneg h0, ht', List.get_eq_getElem] at hh
  simp only [u, c, dite_eq_left hk, List.getElem?_eq_getElem hi', Option.getD_some]
  apply hh
  change (2:ℤ)^(k+2) ∣ (z.val:ℤ) - a at hd
  have hmul : (2:ℤ)^(k+2) ∣ 2^k * (r - t.val) := by
    rw [pow_add]
    have hd' : (2:ℤ)^2 ∣ r - t.val := by norm_num; omega
    exact mul_dvd_mul_left _ hd'
  convert dvd_add hd hmul using 1
  rw [show (z.val:ℤ)+i = (z.val:ℤ)-a + (a+i) by ring, hkr]
  ring

theorem factor_iff_accept (w : List Bool) : Factor w ↔ Accept w :=
  ⟨factor_accept w, accept_factor w⟩

instance factorDecidable (w : List Bool) : Decidable (Factor w) :=
  decidable_of_iff (Accept w) (factor_iff_accept w).symm

end StrictStability.Paperfolding
