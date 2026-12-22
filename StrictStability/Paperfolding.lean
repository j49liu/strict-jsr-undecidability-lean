module

public import StrictStability.Language
public import StrictStability.Phase
public import Mathlib.Tactic.Ring

/-! Finite paperfolding factors and the depth test of Lemma 2.1.
Integer phases suffice to describe a finite window. We also use a compatible
system of residues to handle genuinely two-adic phases below. -/

@[expose] public section
namespace StrictStability.Paperfolding

open Phase

/-- A sign at zero is free. At every other argument, the odd part fixes it. -/
def Fits (z : ℤ) (b : Directive) (x : ℤ → Bool) : Prop :=
  ∀ (i : ℤ) (k : ℕ) (u : ℤ), z + i = 2^k * u → u % 2 ≠ 0 → x i = (b k ^^ chi u)

def Factor (w : List Bool) : Prop :=
  ∃ (z : ℤ) (b : Directive) (x : ℤ → Bool), Fits z b x ∧ segment x 0 w.length = w

variable {z y : ℤ} {b c : Directive} {x u : ℤ → Bool}

theorem Fits.shift (h : Fits z b x) (a : ℤ) :
    Fits (z+a) b (fun i => x (a+i)) :=
  fun i k r he hr => h _ k r (by rw [← add_assoc]; exact he) hr

theorem Fits.half (h : Fits z b x) {a : ℤ} (ha : (z+a) % 2 = 0) :
    Fits ((z+a)/2) (fun k => b (k+1)) (fun i => x (2*i+a)) := by
  intro i k r he hr
  apply h _ _ r _ hr
  rw [pow_succ', mul_assoc, ← he]
  omega

theorem Fits.flip (h : Fits z b x) (i : ℤ) (k : ℕ) (r : ℤ) (he : z+i = 2^k*r)
    (hr : r % 2 ≠ 0) :
    x (i + 2^k*2) = !x i := by
  rw [h _ k r he hr, h _ k (r+2) (by rw [← add_assoc, he, mul_add]) (by omega), chi_move hr]
  cases b k <;> simp

theorem Fits.shallow (h : Fits z b x) (i : ℤ) (hi : (z+i)%2 ≠ 0) :
    x (i+2) = !x i := by
  simpa using h.flip i 0 (z+i) (by simp) hi

theorem Fits.depth_one (h : Fits z b x) (i : ℤ) (hi : (z+i)%4 = 2) :
    x (i+4) = !x i := by
  simpa using h.flip i 1 ((z+i)/2) (by norm_num; omega) (by omega)

/-- If the shallow parities differed, a depth-one pair in one sequence
would be two flips apart in the other. All four positions fit in eight signs. -/
theorem parity_unique (h : Fits z b x) (g : Fits y c u)
    (he : ∀ i : ℤ, 0 ≤ i → i < 8 → x i = u i) : z % 2 = y % 2 := by
  by_contra hn
  let i := (2-z)%4
  have hi : 0 ≤ i ∧ i ≤ 3 := by dsimp [i]; omega
  have hj : (z+i)%4 = 2 := by dsimp [i]; omega
  have h1 := h.depth_one i hj
  rw [he _ (by omega) (by omega), he _ (by omega) (by omega)] at h1
  have h2 := g.shallow i (by omega)
  have h3 := g.shallow (i+2) (by omega)
  rw [show i+2+2 = i+4 by omega, h1, h2] at h3
  cases hv : u i <;> simp [hv] at h3

/-- Equality of a window of 8·2^a signs fixes the phase modulo 2^(a+1). -/
theorem phase_unique (h : Fits z b x) (g : Fits y c u) (a : ℕ)
    (he : ∀ i : ℤ, 0 ≤ i → i < 8*2^a → x i = u i) :
    (2 : ℤ)^(a+1) ∣ z-y := by
  induction a generalizing z y b c x u with
  | zero =>
    have hp := parity_unique h g (by simpa using he)
    norm_num
    omega
  | succ a ih =>
    have hpow : (1:ℤ) ≤ 2^a := by exact_mod_cast (Nat.one_le_pow a 2 (by decide))
    simp only [pow_succ] at he
    have hp := parity_unique h g (fun i h0 h8 => he i h0 (by omega))
    let t := z%2
    have ht : 0 ≤ t ∧ t ≤ 1 := by dsimp [t]; omega
    have hz : (z+t)%2 = 0 := by dsimp [t]; omega
    have hy : (y+t)%2 = 0 := by dsimp [t]; omega
    obtain ⟨m, hm⟩ := ih (h.half hz) (g.half hy)
      (fun i h0 hn => he (2*i+t) (by omega) (by omega))
    refine ⟨m, ?_⟩
    rw [pow_succ' _ (a+1), mul_assoc, ← hm]
    omega

/-- Any two occurrences of the same block have the same low phase digits. -/
theorem window_unique (h : Fits z b x) (g : Fits y c u) (a : ℕ)
    (he : segment x 0 (8*2^a) = segment u 0 (8*2^a)) : (2:ℤ)^(a+1) ∣ z-y := by
  apply phase_unique h g a
  intro i h0 hi
  have hi' : (i.toNat : ℤ) < ((8*2^a : ℕ) : ℤ) := by push_cast; omega
  have hlt : i.toNat < 8*2^a := by exact_mod_cast hi'
  have hfun := List.ofFn_injective he
  simpa [Int.toNat_of_nonneg h0] using congrFun hfun ⟨i.toNat,hlt⟩

theorem factorial : Factorial Factor := by
  rintro v w ⟨p,s,rfl⟩ ⟨z,b,x,hx,hw⟩
  refine ⟨z + p.length, b, fun i => x (p.length + i), hx.shift _, ?_⟩
  simp only [List.length_append, segment_add, zero_add] at hw
  have hv := congrArg (fun w => (w.drop p.length).take v.length) hw
  have he : segment (fun i => x (p.length+i)) 0 v.length =
      segment x p.length v.length := by simp [segment]
  rw [he]
  simpa [List.append_assoc, List.drop_append_of_le_length] using hv

end StrictStability.Paperfolding
