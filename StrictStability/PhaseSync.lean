module

public import StrictStability.PhaseTarget

/-!
# Centered phase synchronization

If the source has phase zero, the pointwise disjunction forces all four
two-adic target phases to vanish. Only positive observation times are needed.
-/

@[expose] public section
namespace StrictStability.Phase
open Paperfolding

def value (b : Bool) : ℤ := if b then -1 else 1

theorem value_sign (b : Bool) : Sign (value b) := by
  cases b <;> unfold Sign value <;> decide

theorem value_xor (b c : Bool) : value (b ^^ c) = value b * value c := by
  cases b <;> cases c <;> decide

theorem value_odd (i : ℕ) : value (chi (2*(i:ℤ)+1)) = alt i := by
  by_cases h : (i:ℤ)%2 = 0
  · simp [value, chi, alt, h, show (2*(i:ℤ)+1)%4 ≠ 3 by omega]
  · simp [value, chi, alt, h, show (2*(i:ℤ)+1)%4 = 3 by omega]

/-- Build the integrated rows from the sign stored by the graph. -/
def from_signs {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    (r : ℕ → ℤ) (sign : ∀ n, Sign (r n))
    (step : ∀ n : ℕ, 0 < n → r n = value (x n) * r (n-1)) : Source where
  r := r
  b k := value (b k)
  sign := sign
  orient _ := value_sign _
  quotient k i := by
    have pos : 0 < 2^k*(2*i+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have f := hx ((2^k*(2*i+1) : ℕ) : ℤ) k (2*(i:ℤ)+1) (by push_cast; ring) (by omega)
    rw [step _ pos, f, value_xor, value_odd]

namespace Integrated

variable (G : Integrated)

/-- General parity convention for the alternating sum. -/
def R (n : ℕ) := G.S 0 n
def T (h : ℤ) (n : ℕ) := h * G.D 0 n
def U (h : ℤ) (n : ℕ) := (G.R n + G.T h n) / 2
def V (h : ℤ) (n : ℕ) := (G.R n - G.T h n) / 2

theorem scale_RT (h : ℤ) (hsg : Sign h) (k : ℕ) :
    SignedPair (2^k) (fun n => G.R (4^k*n)) (fun n => G.T h (4^k*n))
      (G.S (2*k)) (G.D (2*k)) := by
  have first : SignedPair 1 G.R (G.T h) (G.S 0) (G.D 0) :=
    ⟨1, h, .inl rfl, hsg, .inl (fun n => by simp [R, T])⟩
  simpa only [one_mul, Function.comp_def] using
    (first.precomp (fun n => 4^k*n)).compose (G.scale k).1

theorem scale_UV (h : ℤ) (hsg : Sign h) (k : ℕ) :
    SignedPair (2^k) (fun n => G.U h (4^k*n)) (fun n => G.V h (4^k*n))
      (G.E (2*k)) (G.O (2*k)) := by
  have first : SignedPair 1 (G.U h) (G.V h) (G.E 0) (G.O 0) := by
    refine ⟨1, 1, .inl rfl, .inl rfl, ?_⟩
    rcases hsg with rfl | rfl
    · left; intro n; unfold U V R T S D; omega
    · right; intro n; unfold U V R T S D; omega
  simpa only [one_mul, Function.comp_def] using
    (first.precomp (fun n => 4^k*n)).compose (G.scale k).2

theorem sample {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    (k n : ℕ) (parity : G.E (2*k) n % 2 ≠ 0 ∨ G.O (2*k) n % 2 ≠ 0) :
    x ((4^k*n : ℕ) : ℤ) = selected (b (2*k)) (b (2*k+1)) n := by
  have hp := G.parities (2*k) n
  have four : (4:ℤ)^k = 2^(2*k) := by rw [pow_mul]; rfl
  unfold selected
  split
  · apply hx _ _ _ _ (by omega)
    push_cast
    rw [four, zero_add]
  · apply hx _ _ _ _ (by omega)
    push_cast
    rw [four, zero_add, pow_succ, mul_assoc, show 2*((n:ℤ)/2) = n by omega]

/-- The comparison in Proposition 4.1, restricted to positive times. -/
def Compares (x : ℤ → Bool) (h : ℤ) (A B C D : Track) : Prop :=
  ∀ n : ℕ, 0 < n →
    x n = (A.atTime n (G.R n) ^^ B.atTime n (G.T h n)) ∨
    x n = (C.atTime n (G.U h n) ^^ D.atTime n (G.V h n))

end Integrated

/-- Vanishing of the first k digits simultaneously on all four tracks. -/
def Lower (A B C D : Track) (k : ℕ) : Prop :=
  Vanishes A.phase k ∧ Vanishes B.phase k ∧ Vanishes C.phase k ∧ Vanishes D.phase k

theorem next_digit (G : Integrated) {x : ℤ → Bool} {b : Directive}
    (hx : Fits 0 b x) {h : ℤ} (hsg : Sign h) {A B C D : Track}
    (test : G.Compares x h A B C D) (k : ℕ) (ih : Lower A B C D k) :
    Lower A B C D (k+1) := by
  obtain ⟨ha,hb,hc,hd⟩ := ih
  obtain ⟨r,s,c1,c2,hfirst,hread⟩ :=
    A.normalize_pair B k ha hb _ _ _ _ (G.scale_RT h hsg k)
  obtain ⟨u,v,c3,c4,hsecond,kread⟩ :=
    C.normalize_pair D k hc hd _ _ _ _ (G.scale_UV h hsg k)
  let F : Targets := ⟨c1,c2,c3,c4⟩
  have digit : r%2 = 0 ∧ s%2 = 0 ∧ u%2 = 0 ∧ v%2 = 0 := by
    apply G.recover_source_digit (2*k) F (b (2*k)) (b (2*k+1)) r s u v
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    intro n hn e o parity
    have now := test (4^k*n) (Nat.mul_pos (Nat.pow_pos (by decide)) hn)
    rw [G.sample hx k n parity] at now
    simp only [Int.mul_zero, Int.add_zero, Targets.agrees]
    intro hr hs hu hv
    have hr' : (r+G.S (2*k) n)%8 ≠ 0 := by
      unfold Integrated.S
      rw [← Int.add_assoc]
      exact hr
    have hs' : (s+G.D (2*k) n)%8 ≠ 0 := by
      unfold Integrated.D
      rw [← Int.add_sub_assoc]
      exact hs
    rw [hread n hr' hs', kread n hu hv] at now
    simpa only [Integrated.S, Integrated.D, ← Int.add_assoc, ← Int.add_sub_assoc] using now
  obtain ⟨hr,hs,hu,hv⟩ := digit
  exact ⟨(hfirst hr hs).1, (hfirst hr hs).2, hsecond hu hv⟩

theorem centered (G : Integrated) {x : ℤ → Bool} {b : Directive}
    (hx : Fits 0 b x) {h : ℤ} (hsg : Sign h) {A B C D : Track}
    (test : G.Compares x h A B C D) :
    Centered A.phase ∧ Centered B.phase ∧ Centered C.phase ∧ Centered D.phase := by
  have lower (k : ℕ) : Lower A B C D k := by
    induction k with
    | zero => simp [Lower, Vanishes]
    | succ k ih => exact next_digit G hx hsg test k ih
  exact ⟨fun k => (lower k).1, fun k => (lower k).2.1, fun k => (lower k).2.2.1,
    fun k => (lower k).2.2.2⟩


/-- Reading positions specified by single-step speed changes. -/
structure Advances (A : Track) (pos inc : ℕ → ℤ) : Prop where
  start : pos 0 = 0
  next : ∀ n, pos (n+1) = pos n + 16*A.linear + inc n

theorem Advances.observe {A : Track} {pos inc : ℕ → ℤ} (h : Advances A pos inc)
    (sum : ℕ → ℤ) (zero : sum 0 = 0) (step : ∀ i, sum (i+1) = sum i + inc i)
    (n : ℕ) : A.word (pos n) = A.atTime n (sum n) := by
  unfold Track.atTime
  apply congrArg A.word
  induction n with
  | zero => simp [h.start, zero]
  | succ n ih => rw [h.next, ih, step, Nat.cast_succ]; ring

namespace Integrated
variable (G : Integrated)

theorem R_next (n : ℕ) : G.R (n+1) = G.R n + G.g 0 n := by
  unfold R S
  rw [E, O]
  split <;> ring

theorem T_next (h : ℤ) (n : ℕ) :
    G.T h (n+1) = G.T h n + h * alt n * G.g 0 n := by
  unfold T D alt
  rw [E, O]
  by_cases even : n%2 = 0
  · rw [ite_eq_left even, ite_eq_left even, ite_eq_left (show (n:ℤ)%2 = 0 by omega)]
    ring
  · rw [ite_eq_right even, ite_eq_right even, ite_eq_right (show (n:ℤ)%2 ≠ 0 by omega)]
    ring

theorem UV_next (h : ℤ) (hg : Sign h) (n : ℕ) :
    G.U h (n+1) = G.U h n + (G.g 0 n + h * alt n * G.g 0 n)/2 ∧
    G.V h (n+1) = G.V h n + (G.g 0 n - h * alt n * G.g 0 n)/2 := by
  unfold U V
  rw [G.R_next, G.T_next]
  rcases hg.mul (alt_sign n) with h | h <;> rw [h] <;> omega

end Integrated

/-- Centered synchronization in terms of the actual stored state, the
four reading positions and the paperfolding sequences of the five tracks. -/
theorem synchronize {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    (r p : ℕ → ℤ) (sign : ∀ n, Sign (r n)) (sg : Sign (p 0))
    (step : ∀ n : ℕ, 0 < n → r n = value (x n) * r (n-1))
    (parity : ∀ n, p (n+1) = -p n)
    {A B C D : Track} {iR iT iU iV : ℕ → ℤ}
    (a : Advances A iR r) (b' : Advances B iT (fun n => p n*r n))
    (c : Advances C iU (fun n => (r n + p n*r n)/2))
    (d : Advances D iV (fun n => (r n - p n*r n)/2))
    (test : ∀ n : ℕ, 0 < n →
      x n = (A.word (iR n) ^^ B.word (iT n)) ∨
      x n = (C.word (iU n) ^^ D.word (iV n))) :
    Centered A.phase ∧ Centered B.phase ∧ Centered C.phase ∧ Centered D.phase := by
  let G := (from_signs hx r sign step).integrated
  have ps (n : ℕ) : p n = p 0 * alt n := by
    induction n with
    | zero => simp [alt]
    | succ n ih =>
      rw [parity, ih]
      unfold alt
      by_cases hn : (n:ℤ)%2 = 0
      · simp [hn, show ((n:ℤ)+1)%2 ≠ 0 by omega]
      · simp [hn, show ((n:ℤ)+1)%2 = 0 by omega]
  have zero : G.R 0 = 0 := rfl
  have zt : G.T (p 0) 0 = 0 := by simp [Integrated.T, Integrated.D, Integrated.E, Integrated.O]
  apply centered G hx sg
  intro n hn
  rw [← a.observe G.R zero G.R_next,
    ← b'.observe (G.T (p 0)) zt (fun i => by rw [ps i]; exact G.T_next _ _),
    ← c.observe (G.U (p 0)) (by simp [Integrated.U, zero, zt])
      (fun i => by rw [ps i]; exact (G.UV_next _ sg i).1),
    ← d.observe (G.V (p 0)) (by simp [Integrated.V, zero, zt])
      (fun i => by rw [ps i]; exact (G.UV_next _ sg i).2)]
  exact test n hn

end StrictStability.Phase
