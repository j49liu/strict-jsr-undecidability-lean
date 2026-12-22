module

public import StrictStability.Phase
public import Mathlib.Tactic.Ring

/-!
# Coverage of the two normalized sums

The dyadic lattices are defined recursively by multiplying by two after
every two levels. We exhibit a representative at each level by reversing
the two recursions for the normalized sums.
-/

@[expose] public section

namespace StrictStability.Phase

def Sign (a : ℤ) : Prop := a = 1 ∨ a = -1

def alt (i : ℤ) : ℤ := if i%2 = 0 then 1 else -1

theorem alt_sign (i : ℤ) : Sign (alt i) := by
  unfold alt Sign
  split <;> simp

theorem Sign.mul {x y : ℤ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> unfold Sign <;> decide

theorem Sign.sq {x : ℤ} (hx : Sign x) : x*x = 1 := by
  rcases hx with rfl | rfl <;> decide

/-- Membership in the lattice Λ_j of Section 4. -/
def lattice : ℕ → ℤ → ℤ → Prop
  | 0, _, _ => True
  | 1, x, y => x%2 = y%2
  | j+2, x, y => x%2 = 0 ∧ y%2 = 0 ∧ lattice j (x/2) (y/2)

variable {j k n : ℕ} {x y t : ℤ}

theorem lattice.double {x y : ℤ} (h : lattice j x y) : lattice (j+2) (2*x) (2*y) := by
  rw [lattice, show 2*x/2 = x by omega, show 2*y/2 = y by omega]
  exact ⟨by omega, by omega, h⟩

theorem lattice.neg (h : lattice j x y) : lattice j (-x) (-y) := by
  induction j using Nat.strong_induction_on generalizing x y with
  | h j ih =>
    match j with
    | 0 => trivial
    | 1 => rw [lattice] at h ⊢; omega
    | j+2 =>
      rw [lattice] at h
      rw [show -x = 2 * (-(x/2)) by omega, show -y = 2 * (-(y/2)) by omega]
      exact (ih j (by omega) h.2.2).double

theorem lattice.scale (h : lattice j x y) (ht : Sign t) : lattice j (t*x) (t*y) := by
  rcases ht with rfl | rfl
  · simpa using h
  · simpa using h.neg

theorem lattice.transform (h : lattice j x y) (ht : Sign t) :
    lattice (j+1) (x+y) (t*(x-y)) := by
  induction j using Nat.strong_induction_on generalizing x y with
  | h j ih =>
    match j with
    | 0 =>
      rw [lattice]
      rcases ht with rfl | rfl <;> omega
    | 1 =>
      rw [lattice] at h
      simp only [lattice, and_true]
      rcases ht with rfl | rfl <;> omega
    | j+2 =>
      rw [lattice] at h
      have a := (ih j (by omega) h.2.2).double
      rw [show x+y = 2*(x/2+y/2) by omega, show x-y = 2*(x/2-y/2) by omega,
        show t*(2*(x/2-y/2)) = 2*(t*(x/2-y/2)) by ring]
      exact a

/-- Every pair of the same parity comes from the integral transform H. -/
theorem preimage (ht : Sign t) (h : x%2 = y%2) :
    ∃ u v : ℤ, u+v = x ∧ t*(u-v) = y := by
  refine ⟨(x+t*y)/2, (x-t*y)/2, ?_⟩
  rcases ht with rfl | rfl <;> omega

/-- The sequences obtained by successively keeping the even subsequence.
Each new row consists of the even terms of its predecessor. The alternating
odd quotients encode the paperfolding signs. -/
structure Integrated where
  g : ℕ → ℕ → ℤ
  beta : ℕ → ℤ
  sign : ∀ k n, Sign (g k n)
  orient : ∀ k, Sign (beta k)
  even : ∀ k n, g k (2*n) = g (k+1) n
  odd : ∀ k n, g k (2*n+1) = beta k * alt n * g (k+1) n

namespace Integrated

variable (G : Integrated)

/-- Partial sums over even and odd positions. -/
def E (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => E k n + if n%2 = 0 then G.g k n else 0

def O (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => O k n + if n%2 = 0 then 0 else G.g k n

theorem total (k n : ℕ) : (G.E k n + G.O k n)%2 = (n : ℤ)%2 := by
  induction n with
  | zero => simp [E,O]
  | succ n ih =>
    rw [E,O]
    rcases G.sign k n with hs | hs <;> rw [hs] <;> split <;> omega

theorem even_sums (k n : ℕ) :
    G.E k (2*n) = G.E (k+1) n + G.O (k+1) n ∧
    G.O k (2*n) = G.beta k * (G.E (k+1) n - G.O (k+1) n) := by
  induction n with
  | zero => simp [E,O]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    simp only [E, O, show 2*n%2 = 0 by omega, show (2*n+1)%2 ≠ 0 by omega,
      ite_true, ite_false, ih.1, ih.2, G.even, G.odd, alt]
    by_cases hn : n%2 = 0
    · simp [hn, show (n:ℤ)%2 = 0 by omega]
      constructor <;> ring
    · simp [hn, show (n:ℤ)%2 ≠ 0 by omega]
      constructor <;> ring

def X (k n : ℕ) := G.g k n * G.E k n
def Y (k n : ℕ) := G.g k n * G.O k n

theorem even_xy (k n : ℕ) :
    G.X k (2*n) = G.X (k+1) n + G.Y (k+1) n ∧
    G.Y k (2*n) = G.beta k * (G.X (k+1) n - G.Y (k+1) n) := by
  unfold X Y
  rw [G.even, (G.even_sums k n).1, (G.even_sums k n).2]
  constructor <;> ring

theorem odd_xy (k n : ℕ) :
    G.X k (2*n+1) = (G.beta k * alt n) * (G.X k (2*n)+1) ∧
    G.Y k (2*n+1) = (G.beta k * alt n) * G.Y k (2*n) := by
  unfold X Y
  rw [G.odd, ← G.even, E, O, ite_eq_left (show 2*n%2 = 0 by omega),
    ite_eq_left (show 2*n%2 = 0 by omega)]
  constructor
  · have sq := (G.sign k (2*n)).sq
    rw [mul_assoc, mul_add, sq]
  · ring

def Covers (j : ℕ) : Prop :=
  ∀ k x y, ∃ n : ℕ, n < 2^j ∧ lattice j (G.X k n - x) (G.Y k n - y)

theorem cover_even (h : G.Covers j) (k : ℕ) (x y : ℤ) (same : x%2 = y%2) :
    ∃ n : ℕ, n < 2^j ∧ lattice (j+1) (G.X k (2*n) - x) (G.Y k (2*n) - y) := by
  obtain ⟨u, v, rfl, rfl⟩ := preimage (G.orient k) same
  obtain ⟨n, hn, eq⟩ := h (k+1) u v
  refine ⟨n, hn, ?_⟩
  rw [(G.even_xy k n).1, (G.even_xy k n).2,
    show G.X (k+1) n + G.Y (k+1) n - (u+v) =
      (G.X (k+1) n-u) + (G.Y (k+1) n-v) by ring,
    show G.beta k * (G.X (k+1) n - G.Y (k+1) n) - G.beta k * (u-v) =
      G.beta k * ((G.X (k+1) n-u) - (G.Y (k+1) n-v)) by ring]
  exact eq.transform (G.orient k)

theorem even_parity (k n : ℕ) : G.Y k (2*n)%2 = (n:ℤ)%2 := by
  unfold Y
  rw [(G.even_sums k n).2]
  have parity := G.total (k+1) n
  rcases G.sign k (2*n) with sg | sg <;> rcases G.orient k with b | b <;>
    rw [sg,b] <;> omega

theorem odd_transfer (k n : ℕ) (sg : Sign t)
    (h : lattice (j+1) (G.X k (2*n) - (t*x-1)) (G.Y k (2*n) - t*y))
    (ht : t = G.beta k * alt y) :
    lattice (j+1) (G.X k (2*n+1) - x) (G.Y k (2*n+1) - y) := by
  rw [(G.odd_xy k n).1, (G.odd_xy k n).2]
  cases j with
  | zero =>
    rw [lattice] at h ⊢
    have val := (G.orient k).mul (alt_sign (n:ℤ))
    rcases sg with st | st <;> rcases val with sb | sb <;>
      rw [st] at h <;> rw [sb] <;> omega
  | succ j =>
    have parity : (n:ℤ)%2 = y%2 := by
      have py := G.even_parity k n
      have hy : (G.Y k (2*n) - t*y)%2 = 0 := h.2.1
      rcases sg with st | st <;> rw [st] at hy <;> omega
    have same : G.beta k * alt n = t := by rw [ht, alt, alt, parity]
    rw [same]
    have a := h.scale sg
    rcases sg with st | st <;> rw [st] at a ⊢ <;>
      convert a using 1 <;> ring

/-- The normalized sums represent every class at every level of the lattice. -/
theorem covers (j : ℕ) : G.Covers j := by
  induction j with
  | zero =>
    intro k x y
    exact ⟨0, by decide, trivial⟩
  | succ j ih =>
    intro k x y
    rw [Nat.pow_succ]
    by_cases same : x%2 = y%2
    · obtain ⟨n, hn, eq⟩ := G.cover_even ih k x y same
      exact ⟨2*n, by omega, eq⟩
    · let t := G.beta k * alt y
      have sg : Sign t := (G.orient k).mul (alt_sign y)
      have mix : (t*x-1)%2 = (t*y)%2 := by
        rcases sg with st | st <;> rw [st] <;> omega
      obtain ⟨n, hn, eq⟩ := G.cover_even ih k (t*x-1) (t*y) mix
      exact ⟨2*n+1, by omega, G.odd_transfer k n sg eq rfl⟩

theorem residues16 (k : ℕ) (e o : ℤ) :
    ∃ n : ℕ, n < 256 ∧ G.X k n % 16 = e%16 ∧ G.Y k n % 16 = o%16 := by
  obtain ⟨n, hn, eq⟩ := G.covers 8 k e o
  refine ⟨n, hn, ?_⟩
  simp only [lattice] at eq
  omega

theorem multiple (j k q : ℕ) :
    lattice j (G.E k (2^j*q)) (G.O k (2^j*q)) := by
  induction j generalizing k with
  | zero => trivial
  | succ j ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, (G.even_sums k _).1, (G.even_sums k _).2]
    exact (ih (k+1)).transform (G.orient k)

theorem sign_at_multiple (j k q : ℕ) : G.g k (2^j*q) = G.g (k+j) q := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, G.even, ih, show k+1+j = k+(j+1) by omega]

/-- The starting sign of a translated block can be prescribed. -/
theorem starting_sign (k : ℕ) (hs : Sign t) : ∃ q : ℕ, 0 < q ∧ G.g k q = t := by
  have step (n : ℕ) (hn : 0 < n) (h : G.beta k * alt n = -1) :
      ∃ q : ℕ, 0 < q ∧ G.g k q = t := by
    have other : G.g k (2*n+1) = -G.g k (2*n) := by
      rw [G.odd, G.even, h, neg_one_mul]
    have sign := G.sign k (2*n)
    unfold Sign at *
    by_cases eq : G.g k (2*n) = t
    · exact ⟨2*n, by omega, eq⟩
    · exact ⟨2*n+1, by omega, by omega⟩
  rcases G.orient k with h | h
  · exact step 1 (by decide) (by rw [h]; decide)
  · exact step 2 (by decide) (by rw [h]; decide)

theorem block_sign (j k q n : ℕ) (hn : n < 2^j) :
    G.g k (2^(j+1)*q+n) = G.g k (2^(j+1)*q) * G.g k 0 * G.g k n := by
  induction j generalizing k n with
  | zero =>
    have hz : n = 0 := by omega
    rw [hz, Nat.add_zero, mul_assoc, (G.sign k 0).sq, mul_one]
  | succ j ih =>
    let m := 2^(j+1)*q
    have h : 2^(j+1+1)*q = 2*m := by rw [Nat.pow_succ', Nat.mul_assoc]
    rw [h, G.even, show G.g k 0 = G.g (k+1) 0 from G.even k 0]
    rw [Nat.pow_succ'] at hn
    have prev := ih (k+1) (n/2) (by omega)
    change G.g (k+1) (m+n/2) = G.g (k+1) m * _ * _ at prev
    by_cases even : n%2 = 0
    · rw [show 2*m+n = 2*(m+n/2) by omega, G.even, prev]
      rw [← G.even k (n/2), show 2*(n/2) = n by omega]
    · have salt : alt ((m+n/2 : ℕ) : ℤ) = alt ((n/2 : ℕ) : ℤ) := by
        have hm : m = 2*(2^j*q) := by unfold m; rw [Nat.pow_succ', Nat.mul_assoc]
        unfold alt
        rw [show ((m+n/2 : ℕ) : ℤ)%2 = ((n/2 : ℕ) : ℤ)%2 by omega]
      have small : G.g k n = G.beta k * alt ((n/2 : ℕ) : ℤ) * G.g (k+1) (n/2) := by
        rw [← G.odd, show 2*(n/2)+1 = n by omega]
      rw [show 2*m+n = 2*(m+n/2)+1 by omega, G.odd, prev, salt, small]
      ring

theorem block_sums (k q n : ℕ) (hn : n < 256) :
    G.E k (512*q+n) = G.E k (512*q) + G.g k (512*q) * G.g k 0 * G.E k n ∧
    G.O k (512*q+n) = G.O k (512*q) + G.g k (512*q) * G.g k 0 * G.O k n := by
  induction n with
  | zero => simp [E,O]
  | succ n ih =>
    have prev := ih (by omega)
    have eq : G.g k (512*q+n) = G.g k (512*q) * G.g k 0 * G.g k n :=
      G.block_sign 8 k q n (by omega)
    rw [show 512*q+n.succ = (512*q+n)+1 by omega, E, O, prev.1, prev.2, eq,
      show (512*q+n)%2 = n%2 by omega, E, O]
    split <;> constructor <;> ring

/-- The actual partial sums, without normalizing by the last sign, visit
every pair modulo sixteen at positive times. -/
theorem actual_residues16 (k : ℕ) (e o : ℤ) :
    ∃ n : ℕ, 0 < n ∧ G.E k n % 16 = e%16 ∧ G.O k n % 16 = o%16 := by
  obtain ⟨n, hn, hx, hy⟩ := G.residues16 k e o
  obtain ⟨q, hq, hit⟩ := G.starting_sign (k+9) ((G.sign k n).mul (G.sign k 0))
  have prod : G.g k (512*q) * G.g k 0 = G.g k n := by
    change G.g k (2^9*q) * G.g k 0 = G.g k n
    rw [G.sign_at_multiple, hit, mul_assoc, (G.sign k 0).sq, mul_one]
  have zeros : lattice 8 (G.E k (512*q)) (G.O k (512*q)) := by
    rw [show 512*q = 2^8*(2*q) by omega]
    exact G.multiple 8 k (2*q)
  refine ⟨512*q+n, by omega, ?_⟩
  rw [(G.block_sums k q n hn).1, (G.block_sums k q n hn).2, prod]
  unfold X at hx
  unfold Y at hy
  simp only [lattice] at zeros
  omega

end Integrated
end StrictStability.Phase
