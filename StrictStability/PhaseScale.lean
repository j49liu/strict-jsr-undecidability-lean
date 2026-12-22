module

public import StrictStability.PhaseResidues

/-!
# Applying the residue comparison to the sums of an integrated folding sequence
-/

@[expose] public section

namespace StrictStability.Phase

/-- Cumulative signs of a paperfolding sequence centered at zero. -/
structure Source where
  r : ℕ → ℤ
  b : ℕ → ℤ
  sign : ∀ n, Sign (r n)
  orient : ∀ j, Sign (b j)
  quotient : ∀ k i : ℕ, r (2^k * (2*i+1)) =
    b k * alt i * r (2^k * (2*i+1) - 1)

namespace Source
variable (s : Source)

theorem odd (n : ℕ) : s.r (2*n+1) = s.b 0 * alt n * s.r (2*n) := by
  simpa using s.quotient 0 n

def shifted (k : ℕ) := if k = 0 then s.b 0 * s.b 1 else -s.b 0 * s.b (k+1)

/-- The subsequence on the even positions still has paperfolding quotients. -/
def half : Source where
  r n := s.r (2*n)
  b := s.shifted
  sign n := s.sign _
  orient k := by
    unfold shifted
    split
    · exact (s.orient 0).mul (s.orient 1)
    · apply Sign.mul _ (s.orient _)
      rcases s.orient 0 with h | h <;> rw [h] <;> unfold Sign <;> decide
  quotient k i := by
    let n := 2^k * (2*i+1)
    have hp : 0 < n := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have quot : s.r (2*n) = s.b (k+1) * alt i * s.r (2*n-1) := by
      simpa only [Nat.pow_succ', Nat.mul_assoc, n] using s.quotient (k+1) i
    have adjust : s.b 0 * alt ((n-1 : ℕ) : ℤ) * s.b (k+1) = s.shifted k := by
      cases k with
      | zero => simp [n, shifted, alt]
      | succ j =>
        have hn : n = 2 * (2^j * (2*i+1)) := by unfold n; rw [Nat.pow_succ', Nat.mul_assoc]
        have halt : alt ((n-1 : ℕ) : ℤ) = -1 := ite_eq_right (by omega)
        rw [halt]
        simp [shifted]
    change s.r (2*n) = s.shifted k * alt i * s.r (2*(n-1))
    rw [quot, show 2*n-1 = 2*(n-1)+1 by omega, s.odd, ← adjust]
    ring

def row : ℕ → Source := Nat.rec s (fun _ v => v.half)

/-- The input to the residue argument is computable from the source. -/
def integrated : Integrated where
  g k := (s.row k).r
  beta k := (s.row k).b 0
  sign k := (s.row k).sign
  orient k := (s.row k).orient 0
  even _ _ := rfl
  odd k := (s.row k).odd

theorem integrated_at (k n : ℕ) : s.integrated.g k n = s.r (2^k*n) := by
  induction k generalizing n with
  | zero => simp [integrated, row]
  | succ k ih =>
    rw [← s.integrated.even, ih, Nat.pow_succ, Nat.mul_assoc]

end Source

theorem fold_congr (c : Directive) {x y : ℤ} (h : x%16 = y%16) :
    fold c x = fold c y := by
  unfold fold chi
  rw [show x%2 = y%2 by omega, show x%4 = y%4 by omega,
    show x/2%4 = y/2%4 by omega, show x/4%4 = y/4%4 by omega]

theorem source_congr (eo oe oo : Bool) {e o x y : ℤ}
    (he : e%16 = x%16) (ho : o%16 = y%16) :
    source eo oe oo e o = source eo oe oo x y := by
  unfold source chi
  rw [show e%2 = x%2 by omega, show o%2 = y%2 by omega,
    show e%4 = x%4 by omega, show o%4 = y%4 by omega]

theorem Targets.agrees_congr {F : Targets} {r s a b r' s' a' b' : ℤ} {z : Bool}
    (h : F.agrees z r s a b) (hr : r%16 = r'%16) (hs : s%16 = s'%16)
    (ha : a%16 = a'%16) (hb : b%16 = b'%16) : F.agrees z r' s' a' b' := by
  intro kr ks ka kb
  have result := h (by omega) (by omega) (by omega) (by omega)
  unfold pair at *
  rw [fold_congr F.R hr, fold_congr F.T hs, fold_congr F.U ha, fold_congr F.V hb] at result
  exact result

/-- One step of phase recovery. Each term added to the four sums may
be an arbitrary multiple of sixteen, independently at each time. -/
theorem Integrated.recover_digit (G : Integrated) (k : ℕ) (F : Targets)
    (eo oe oo : Bool) (r s a b : ℤ) (dr ds da db : ℕ → ℤ)
    (test : ∀ n : ℕ, 0 < n →
      let e := G.E k n
      let o := G.O k n
      e%2 ≠ 0 ∨ o%2 ≠ 0 →
      F.agrees (source eo oe oo e o)
        (r+e+o+16*dr n) (s+e-o+16*ds n) (a+e+16*da n) (b+o+16*db n)) :
    r%2 = 0 ∧ s%2 = 0 ∧ a%2 = 0 ∧ b%2 = 0 := by
  apply comparison F eo oe oo
  intro e o parity
  obtain ⟨n, hn, he, ho⟩ := G.actual_residues16 k e o
  have h := test n hn (by omega)
  rw [source_congr eo oe oo he ho] at h
  exact Targets.agrees_congr h (by omega) (by omega) (by omega) (by omega)

end StrictStability.Phase
