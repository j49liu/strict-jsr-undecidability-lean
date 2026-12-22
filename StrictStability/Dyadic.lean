module

public import StrictStability.Paperfolding
public import Mathlib.Algebra.Order.Ring.Int

/-! A compatible sequence of integer representatives defines a two-adic
phase. On any finite window we can replace it by an ordinary integer, making
the only possible high-depth site the exceptional argument zero. -/

@[expose] public section
namespace StrictStability.Paperfolding
open Phase

theorem unique_depth {a c : ℕ} {r t : ℤ} (hr : r % 2 ≠ 0) (ht : t % 2 ≠ 0)
    (he : (2:ℤ)^a * r = 2^c * t) : a = c ∧ r = t := by
  have aux {n m : ℕ} {p q : ℤ} (hp : p % 2 ≠ 0) (h : (2:ℤ)^n*p = 2^m*q) : m ≤ n := by
    by_contra! hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ m by omega)
    rw [hk, pow_add, pow_succ, mul_assoc, mul_assoc] at h
    have := mul_left_cancel₀ (pow_ne_zero n (by decide : (2:ℤ) ≠ 0)) h
    omega
  have ha := le_antisymm (aux ht he.symm) (aux hr he)
  subst c
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero a (by decide : (2:ℤ) ≠ 0)) he⟩

/-- A consistent partial prescription on a finite window extends globally. -/
theorem extend {z : ℤ} {b : Directive} {x : ℤ → Bool} {n : ℕ}
    (h : ∀ i : ℤ, 0 ≤ i → i < n → ∀ (k : ℕ) (r : ℤ),
      z+i = 2^k*r → r%2 ≠ 0 → x i = (b k ^^ chi r)) :
    Factor (segment x 0 n) := by
  classical
  let v := fun i : ℤ => decide (∃ (k : ℕ) (r : ℤ),
    z+i = 2^k*r ∧ r%2 ≠ 0 ∧ (b k ^^ chi r) = true)
  have hv : Fits z b v := by
    intro i k r he hr
    apply Bool.eq_iff_iff.mpr
    unfold v
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨l, t, ht, hto, hsign⟩
      obtain ⟨rfl, rfl⟩ := unique_depth hr hto (he.symm.trans ht)
      exact hsign
    · exact fun hs => ⟨k,r,he,hr,hs⟩
  let u := fun i : ℤ => if 0 ≤ i ∧ i < n then x i else v i
  refine ⟨z, b, u, ?_, ?_⟩
  · intro i k r he hr
    unfold u
    split
    · next hi => exact h i hi.1 hi.2 k r he hr
    · exact hv i k r he hr
  · rw [segment_length]
    unfold segment
    apply congrArg List.ofFn
    funext i
    simp [u, i.isLt]

structure Phase2 where
  rep : ℕ → ℤ
  compat : ∀ i j : ℕ, i ≤ j → (2:ℤ)^i ∣ rep j - rep i

def Fits2 (z : Phase2) (b : Directive) (x : ℤ → Bool) : Prop :=
  ∀ (i : ℤ) (k : ℕ) (r : ℤ), (2:ℤ)^(k+2) ∣ z.rep (k+2) + i - 2^k*r →
    r%2 ≠ 0 → x i = (b k ^^ chi r)

def ofInt (a : ℤ) : Phase2 := ⟨fun _ => a, by simp⟩

theorem ofInt_iff {a : ℤ} {b : Directive} {x : ℤ → Bool} :
    Fits2 (ofInt a) b x ↔ Fits a b x := by
  constructor
  · intro h i k r he hr
    exact h i k r (by simp [ofInt, he]) hr
  · intro h i k r he hr
    change (2:ℤ)^(k+2) ∣ a + i - 2^k*r at he
    obtain ⟨t, ht⟩ := he
    have he' : a+i = 2^k * (r+4*t) := by
      rw [pow_add] at ht
      rw [eq_add_of_sub_eq ht]
      ring
    rw [h _ k _ he' (by omega)]
    simp [chi, show (r+4*t)%4 = r%4 by omega]

theorem Phase2.represent (z : Phase2) (n : ℕ) :
    ∃ a : ℤ, ∀ i : ℤ, 0 ≤ i → i < n → ∀ k : ℕ, (2:ℤ)^k ∣ a+i →
      a+i = 0 ∨ k < n+2 ∧ (2:ℤ)^(k+2) ∣ z.rep (k+2) - a := by
  let N := (2:ℤ)^(n+2)
  let y := z.rep (n+4)
  by_cases h : ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ N ∣ y+i
  · obtain ⟨j,hj,hj',hd⟩ := h
    refine ⟨-j, fun i hi hi' k hk => ?_⟩
    by_cases small : k ≤ n
    · right
      refine ⟨by omega, ?_⟩
      obtain ⟨r, hr⟩ := (pow_dvd_pow (2:ℤ) (Nat.add_le_add_right small 2)).trans hd
      obtain ⟨s, hs⟩ := z.compat (k+2) (n+4) (by omega)
      refine ⟨r-s, ?_⟩
      rw [mul_sub, ← hr, ← hs]
      unfold y
      ring
    · left
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hk
      rw [Int.natAbs_pow]
      have hlt : k < (2:ℕ)^k := Nat.lt_two_pow_self
      change (-j+i).natAbs < (2:ℕ)^k
      omega
  · refine ⟨y, fun i hi hi' k hk => Or.inr ?_⟩
    have he : k < n+2 := lt_of_not_ge (fun hge =>
      h ⟨i,hi,hi',(pow_dvd_pow _ hge).trans hk⟩)
    obtain ⟨t,ht⟩ := z.compat (k+2) (n+4) (by omega)
    exact ⟨he, -t, by unfold y; rw [mul_neg, ← ht]; ring⟩

theorem Fits2.factor {z : Phase2} {b : Directive} {x : ℤ → Bool}
    (h : Fits2 z b x) (n : ℕ) : Factor (segment x 0 n) := by
  obtain ⟨a,ha⟩ := z.represent n
  apply extend (z := a) (b := b)
  intro i hi hi' k r he hr
  rcases ha i hi hi' k ⟨r,he⟩ with hz | ⟨_, hd⟩
  · exact (mul_ne_zero (pow_ne_zero k (by decide : (2:ℤ) ≠ 0)) (by omega : r ≠ 0)
      (he.symm.trans hz)).elim
  · apply h i k r _ hr
    rw [← he, show z.rep (k+2) + i - (a+i) = z.rep (k+2) - a by ring]
    exact hd

theorem factor_iff (w : List Bool) :
    Factor w ↔ ∃ z b x, Fits2 z b x ∧ segment x 0 w.length = w := by
  constructor
  · rintro ⟨a,b,x,h,e⟩
    exact ⟨ofInt a,b,x,ofInt_iff.mpr h,e⟩
  · rintro ⟨z,b,x,h,e⟩
    exact e ▸ h.factor w.length

end StrictStability.Paperfolding
