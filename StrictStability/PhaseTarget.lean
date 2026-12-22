module

public import StrictStability.PhaseSums
public import StrictStability.Dyadic

/-! Reading one further phase digit after signed changes of coordinates. -/

@[expose] public section

namespace StrictStability.Phase
open Paperfolding

/-- Vanishing of all digits below position k. -/
def Vanishes (z : Phase2) (k : ℕ) : Prop := (2:ℤ)^k ∣ z.rep k

def Centered (z : Phase2) : Prop := ∀ k, Vanishes z k

theorem Vanishes.later {z : Phase2} {k l : ℕ} (h : Vanishes z k) (hle : k ≤ l) :
    (2:ℤ)^k ∣ z.rep l := by
  simpa using Int.dvd_add (z.compat k l hle) h

theorem Vanishes.of_later {z : Phase2} {k l : ℕ} (h : (2:ℤ)^k ∣ z.rep l)
    (hle : k ≤ l) : Vanishes z k := by
  unfold Vanishes
  simpa using Int.dvd_sub h (z.compat k l hle)

theorem Centered.fits {z : Phase2} {c : Directive} {y : ℤ → Bool}
    (hz : Centered z) (h : Fits2 z c y) : Fits 0 c y := by
  intro i k r he hr
  apply h i k r _ hr
  rw [← he, zero_add, add_sub_cancel_right]
  exact hz _

theorem chi_neg {u : ℤ} (hu : u%2 ≠ 0) : chi (-u) = !chi u := by
  rw [Bool.eq_iff_iff]
  simp [chi]
  omega

theorem fold_neg (b : Directive) {w : ℤ} (hw : w%8 ≠ 0) :
    fold b (-w) = fold (fun k => !b k) w := by
  unfold fold
  rw [show (-w)%2 = w%2 by omega]
  by_cases h : w%2 ≠ 0
  · rw [ite_eq_left h, ite_eq_left h, chi_neg h, Bool.xor_not, Bool.not_xor]
  rw [ite_eq_right h, ite_eq_right h]
  by_cases f : w%4 ≠ 0
  · rw [ite_eq_left (show (-w)%4 ≠ 0 by omega), ite_eq_left f,
      show -w/2 = -(w/2) by omega, chi_neg (u := w/2) (by omega), Bool.xor_not, Bool.not_xor]
  rw [ite_eq_right (show ¬(-w)%4 ≠ 0 by omega), ite_eq_right f,
    show -w/4 = -(w/4) by omega, chi_neg (u := w/4) (by omega), Bool.xor_not, Bool.not_xor]

/-- At precision k+4 one can read depths k, k+1 and k+2. -/
theorem extract_fold {z : Phase2} {c : Directive} {y : ℤ → Bool}
    (h : Fits2 z c y) {k : ℕ} {i w : ℤ}
    (hd : (2:ℤ)^(k+4) ∣ z.rep (k+4) + i - 2^k*w) (hw : w%8 ≠ 0) :
    y i = fold (fun j => c (k+j)) w := by
  have use (j : ℕ) (hj : j ≤ 2) (u : ℤ) (hu : u%2 ≠ 0)
      (eq : w = 2^j*u) : y i = (c (k+j) ^^ chi u) := by
    apply h _ _ _ _ hu
    have le : k+j+2 ≤ k+4 := by omega
    have hp := (pow_dvd_pow (2:ℤ) le).trans hd
    have hl := Int.dvd_sub hp (z.compat (k+j+2) (k+4) le)
    rw [eq, ← mul_assoc, ← pow_add] at hl
    convert hl using 1
    ring
  unfold fold
  split
  · next odd => exact use 0 (by decide) w odd (by simp)
  · split
    · exact use 1 (by decide) (w/2) (by omega) (by omega)
    · exact use 2 (by decide) (w/4) (by omega) (by omega)

/-- One physical target track with its own speed coefficient and phase. -/
structure Track where
  phase : Phase2
  instruction : Directive
  word : ℤ → Bool
  linear : ℤ
  fits : Fits2 phase instruction word

namespace Track

def atTime (A : Track) (n : ℕ) (amount : ℤ) := A.word (16*A.linear*n + amount)

theorem normalize (A : Track) (k : ℕ) (lower : Vanishes A.phase k) (s : ℤ) (hs : Sign s) :
    ∃ (r : ℤ) (c : Directive),
      (r%2 = 0 → Vanishes A.phase (k+1)) ∧
      ∀ (n : ℕ) (u : ℤ), (r+u)%8 ≠ 0 →
        A.atTime (4^k*n) (2^k*s*u) = fold c (r+u) := by
  obtain ⟨v, hv⟩ := lower.later (l := k+4) (by omega)
  let tail := fun j => A.instruction (k+j)
  have next : v%2 = 0 → Vanishes A.phase (k+1) := by
    intro even
    apply Vanishes.of_later (l := k+4) _ (by omega)
    refine ⟨v/2, ?_⟩
    rw [hv, pow_succ, mul_assoc, show 2*(v/2) = v by omega]
  have read (n : ℕ) (u : ℤ) (bound : (v+s*u)%8 ≠ 0) :
      A.atTime (4^k*n) (2^k*s*u) = fold tail (v+s*u) := by
    apply extract_fold A.fits (k := k) _ bound
    refine ⟨A.linear * 2^k * n, ?_⟩
    rw [hv, pow_add]
    push_cast
    rw [show (4:ℤ)^k = (2:ℤ)^k * 2^k by rw [← mul_pow]; rfl]
    ring
  rcases hs with rfl | rfl
  · refine ⟨v, tail, next, fun n u h => ?_⟩
    simpa using read n u (by simpa)
  · refine ⟨-v, fun j => !tail j, fun he => next (by omega), fun n u h => ?_⟩
    have obs := read n u (by omega)
    rw [show v + -1*u = -(-v+u) by ring, fold_neg tail h] at obs
    exact obs

/-- Undo the fixed signed permutation within a pair of target tracks. -/
theorem normalize_pair (A B : Track) (k : ℕ)
    (ha : Vanishes A.phase k) (hb : Vanishes B.phase k) (R T x y : ℕ → ℤ)
    (scale : SignedPair (2^k) R T x y) :
    ∃ (r s : ℤ) (c d : Directive),
      (r%2 = 0 → s%2 = 0 → Vanishes A.phase (k+1) ∧ Vanishes B.phase (k+1)) ∧
      ∀ n : ℕ, (r+x n)%8 ≠ 0 → (s+y n)%8 ≠ 0 →
        (A.atTime (4^k*n) (R n) ^^ B.atTime (4^k*n) (T n)) =
          pair c d (r+x n) (s+y n) := by
  obtain ⟨u,v,hu,hv,e⟩ := scale
  obtain ⟨r,c,left,ra⟩ := A.normalize k ha u hu
  obtain ⟨s,d,right,rb⟩ := B.normalize k hb v hv
  rcases e with e | e
  · refine ⟨r,s,c,d,fun hr hs => ⟨left hr,right hs⟩,fun n hr hs => ?_⟩
    rw [(e n).1, (e n).2, ra n _ hr, rb n _ hs]
    rfl
  · refine ⟨s,r,d,c,fun hs hr => ⟨left hr,right hs⟩,fun n hs hr => ?_⟩
    rw [(e n).1, (e n).2, ra n _ hr, rb n _ hs, Bool.xor_comm]
    rfl

end Track
end StrictStability.Phase
