module

public import StrictStability.PhaseScale

/-! The two signed permutations in the four-step scaling formula. -/

@[expose] public section
namespace StrictStability.Phase

/-- The same signed permutation and the same multiplier work at every time. -/
def SignedPair (c : ℤ) (r s x y : ℕ → ℤ) : Prop :=
  ∃ a b : ℤ, Sign a ∧ Sign b ∧
    ((∀ n, r n = c*a*x n ∧ s n = c*b*y n) ∨
     (∀ n, r n = c*a*y n ∧ s n = c*b*x n))

namespace SignedPair

variable {c d : ℤ} {r s x y u v : ℕ → ℤ}

theorem compose (first : SignedPair c r s x y) (second : SignedPair d x y u v) :
    SignedPair (c*d) r s u v := by
  obtain ⟨a,b,ha,hb,h⟩ := first
  obtain ⟨e,f,he,hf,g⟩ := second
  rcases h with h | h
  · refine ⟨a*e, b*f, ha.mul he, hb.mul hf, ?_⟩
    rcases g with g | g
    · left; intro n
      rw [(h n).1, (h n).2, (g n).1, (g n).2]
      constructor <;> ring
    · right; intro n
      rw [(h n).1, (h n).2, (g n).1, (g n).2]
      constructor <;> ring
  · refine ⟨a*f, b*e, ha.mul hf, hb.mul he, ?_⟩
    rcases g with g | g
    · right; intro n
      rw [(h n).1, (h n).2, (g n).1, (g n).2]
      constructor <;> ring
    · left; intro n
      rw [(h n).1, (h n).2, (g n).1, (g n).2]
      constructor <;> ring

theorem precomp (h : SignedPair c r s x y) (f : ℕ → ℕ) :
    SignedPair c (r ∘ f) (s ∘ f) (x ∘ f) (y ∘ f) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  refine ⟨a,b,ha,hb,?_⟩
  rcases h with h | h
  · left; exact fun n => h (f n)
  · right; exact fun n => h (f n)

theorem scale (E O : ℕ → ℕ → ℤ)
    (step : ∀ k, SignedPair 2 (fun n => E k (4*n)) (fun n => O k (4*n))
      (E (k+2)) (O (k+2))) (j k : ℕ) :
    SignedPair (2^j) (fun n => E k (4^j*n)) (fun n => O k (4^j*n))
      (E (k+2*j)) (O (k+2*j)) := by
  induction j generalizing k with
  | zero =>
    refine ⟨1,1,.inl rfl,.inl rfl,.inl ?_⟩
    simp
  | succ j ih =>
    have h := ((step k).precomp (fun n => 4^j*n)).compose (ih (k+2))
    rw [show k+2+2*j = k+2*(j+1) by omega] at h
    simpa only [Function.comp_def, pow_succ', Nat.mul_assoc] using h

end SignedPair

namespace Integrated

variable (G : Integrated)

def S (k n : ℕ) : ℤ := G.E k n + G.O k n
def D (k n : ℕ) : ℤ := G.E k n - G.O k n

theorem four_eo (k : ℕ) :
    SignedPair 2 (fun n => G.E k (4*n)) (fun n => G.O k (4*n))
      (G.E (k+2)) (G.O (k+2)) := by
  refine ⟨1, G.beta k, .inl rfl, G.orient k, ?_⟩
  rcases G.orient (k+1) with h | h
  · left; intro n
    dsimp only
    rw [show 4*n = 2*(2*n) by omega, (G.even_sums k _).1, (G.even_sums k _).2,
      (G.even_sums (k+1) n).1, (G.even_sums (k+1) n).2, h]
    constructor <;> ring
  · right; intro n
    dsimp only
    rw [show 4*n = 2*(2*n) by omega, (G.even_sums k _).1, (G.even_sums k _).2,
      (G.even_sums (k+1) n).1, (G.even_sums (k+1) n).2, h]
    constructor <;> ring

theorem four_sd (k : ℕ) :
    SignedPair 2 (fun n => G.S k (4*n)) (fun n => G.D k (4*n))
      (G.S (k+2)) (G.D (k+2)) := by
  rcases G.orient k with h | h
  · refine ⟨1, G.beta (k+1), .inl rfl, G.orient _, .inl ?_⟩
    intro n
    unfold S D
    dsimp only
    rw [show 4*n = 2*(2*n) by omega, (G.even_sums k _).1, (G.even_sums k _).2,
      (G.even_sums (k+1) n).1, (G.even_sums (k+1) n).2, h]
    constructor <;> ring
  · refine ⟨G.beta (k+1), 1, G.orient _, .inl rfl, .inr ?_⟩
    intro n
    unfold S D
    dsimp only
    rw [show 4*n = 2*(2*n) by omega, (G.even_sums k _).1, (G.even_sums k _).2,
      (G.even_sums (k+1) n).1, (G.even_sums (k+1) n).2, h]
    constructor <;> ring

/-- Scaling of both pairs of sums at every depth. -/
theorem scale (j : ℕ) :
    SignedPair (2^j) (fun n => G.S 0 (4^j*n)) (fun n => G.D 0 (4^j*n))
      (G.S (2*j)) (G.D (2*j)) ∧
    SignedPair (2^j) (fun n => G.E 0 (4^j*n)) (fun n => G.O 0 (4^j*n))
      (G.E (2*j)) (G.O (2*j)) := by
  simpa only [Nat.zero_add] using
    And.intro (SignedPair.scale _ _ G.four_sd j 0) (SignedPair.scale _ _ G.four_eo j 0)

theorem at_one (k : ℕ) : Sign (G.S k 1) ∧ Sign (G.D k 1) := by
  simpa [S, D, E, O] using And.intro (G.sign k 0) (G.sign k 0)

theorem at_two (k : ℕ) : Sign (G.E k 2) ∧ Sign (G.O k 2) := by
  simpa [E, O] using And.intro (G.sign k 0) (G.sign k 1)

theorem first_witness (k : ℕ) :
    (G.E k 7 = 2 ∨ G.E k 7 = -2) ∧ G.O k 7 % 2 ≠ 0 := by
  have parity := G.total k 7
  have eq : G.E k 7 = G.S (k+1) 4 := by
    have same : G.E k 8 = G.E k 7 := by rw [E]; simp
    rw [← same]
    exact (G.even_sums k 4).1
  obtain ⟨a,b,ha,_,choice⟩ := G.four_sd (k+1)
  have aux : G.S (k+1) 4 = 2 ∨ G.S (k+1) 4 = -2 := by
    rcases choice with c | c
    · have h : G.S (k+1) 4 = 2*a*G.S (k+1+2) 1 := (c 1).1
      rw [h, mul_assoc]
      rcases ha.mul (G.at_one (k+1+2)).1 with t | t <;> rw [t] <;> omega
    · have h : G.S (k+1) 4 = 2*a*G.D (k+1+2) 1 := (c 1).1
      rw [h, mul_assoc]
      rcases ha.mul (G.at_one (k+1+2)).2 with t | t <;> rw [t] <;> omega
  omega

theorem at_32 (k : ℕ) : G.E k 32 % 8 = 4 ∧ G.O k 32 % 8 = 4 := by
  obtain ⟨a,b,ha,hb,choice⟩ := SignedPair.scale _ _ G.four_eo 2 k
  have even := (G.at_two (k+2*2)).1
  have odd := (G.at_two (k+2*2)).2
  have val {x y : ℤ} (u : Sign x) (v : Sign y) : (2^2*x*y)%8 = 4 := by
    rw [mul_assoc]
    rcases u.mul v with h | h <;> rw [h] <;> decide
  rcases choice with c | c
  · have q := c 2
    change G.E k 32 = _ ∧ G.O k 32 = _ at q
    rw [q.1, q.2]
    exact ⟨val ha even, val hb odd⟩
  · have q := c 2
    change G.E k 32 = _ ∧ G.O k 32 = _ at q
    rw [q.1, q.2]
    exact ⟨val ha odd, val hb even⟩

theorem translate32 (k n : ℕ) (hn : n < 16) :
    G.E k (32+n) = G.E k 32 + G.g k 32 * G.g k 0 * G.E k n ∧
    G.O k (32+n) = G.O k 32 + G.g k 32 * G.g k 0 * G.O k n := by
  induction n with
  | zero => simp [E,O]
  | succ n ih =>
    have prev := ih (by omega)
    have eq : G.g k (32+n) = G.g k 32 * G.g k 0 * G.g k n :=
      G.block_sign 4 k 1 n (by omega)
    rw [show 32+n.succ = (32+n)+1 by omega, E, O, prev.1, prev.2, eq,
      show (32+n)%2 = n%2 by omega, E.eq_2 G k n, O.eq_2 G k n]
    split <;> constructor <;> ring

/-- At the two odd multipliers the depths agree and the product of odd
characters changes sign. This statement is before the signed permutations
and linear shifts in the target tracks. -/
theorem witness (k : ℕ) :
    G.E k 7 % 4 = 2 ∧ G.E k 39 % 4 = 2 ∧
    G.O k 7 % 2 = 1 ∧ G.O k 39 % 2 = 1 ∧
    (chi (G.E k 7 / 2) ^^ chi (G.O k 7)) ≠
      (chi (G.E k 39 / 2) ^^ chi (G.O k 39)) := by
  have first := G.first_witness k
  have start := G.at_32 k
  have eq := G.translate32 k 7 (by decide)
  change G.E k 39 = _ ∧ G.O k 39 = _ at eq
  have facts : G.E k 7 % 4 = 2 ∧ G.E k 39 % 4 = 2 ∧
      G.O k 7 % 2 = 1 ∧ G.O k 39 % 2 = 1 ∧
      (G.E k 7 / 2 + G.O k 7)%4 ≠ (G.E k 39 / 2 + G.O k 39)%4 := by
    rcases (G.sign k 32).mul (G.sign k 0) with h | h <;> rw [h] at eq <;> omega
  obtain ⟨a,b,c,d,e⟩ := facts
  refine ⟨a,b,c,d,?_⟩
  rw [chi_pair (by omega) (by omega), chi_pair (by omega) (by omega)]
  by_cases h : (G.E k 7 / 2 + G.O k 7)%4 = 0
  · simp [h, show (G.E k 39 / 2 + G.O k 39)%4 ≠ 0 by omega]
  · simp [h, show (G.E k 39 / 2 + G.O k 39)%4 = 0 by omega]


theorem parities (k n : ℕ) :
    G.E k n % 2 = ((n:ℤ)+1)/2%2 ∧ G.O k n % 2 = (n:ℤ)/2%2 := by
  induction n with
  | zero => simp [E, O]
  | succ n ih =>
    rw [E, O]
    rcases G.sign k n with h | h <;> rw [h] <;> split <;> omega

/-- The character of the two odd sums at a time of valuation one. -/
theorem character (k n : ℕ) (hn : n%2 = 1) :
    (chi (G.E k (2*n)) ^^ chi (G.O k (2*n))) =
      (decide (G.beta k = -1) ^^ chi n) := by
  have h1 := G.parities k (2*n)
  have h2 := G.parities (k+1) n
  rw [chi_pair (by omega) (by omega), (G.even_sums k n).1, (G.even_sums k n).2]
  unfold chi
  rcases G.orient k with h | h <;> rw [h] <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

/-- The two relevant source directives are the ones at depths 2j and 2j+1.
Other depths are immaterial because the comparison excludes two even sums. -/
def selected (x y : Bool) (n : ℕ) : Bool :=
  if n%2 = 1 then x ^^ chi n else y ^^ chi ((n:ℤ)/2)

theorem source_shape (k n : ℕ) (x y : Bool)
    (parity : G.E k n%2 ≠ 0 ∨ G.O k n%2 ≠ 0) :
    source (!x) x (y ^^ decide (G.beta k = -1)) (G.E k n) (G.O k n) =
      selected x y n := by
  have pars := G.parities k n
  by_cases hn : n%2 = 1
  · by_cases e : G.E k n%2 = 0
    · simp [source, e, selected, hn, chi, show (n:ℤ)%4 = 3 by omega]
    · simp [source, e, selected, hn, chi, show (n:ℤ)%4 ≠ 3 by omega,
        show G.O k n%2 = 0 by omega]
  · have eq : (chi (G.E k n) ^^ chi (G.O k n)) =
        (decide (G.beta k = -1) ^^ chi ((n:ℤ)/2)) := by
      have h := G.character k (n/2) (by omega)
      rw [show 2*(n/2) = n by omega, show ((n/2:ℕ):ℤ) = (n:ℤ)/2 by omega] at h
      exact h
    simp only [source, selected, ite_eq_right hn, ite_eq_right (show G.E k n%2 ≠ 0 by omega),
      ite_eq_right (show G.O k n%2 ≠ 0 by omega), eq]
    cases decide (G.beta k = -1) <;> cases y <;> simp

/-- The normalized one-scale implication with the actual source bits. -/
theorem recover_source_digit (k : ℕ) (F : Targets)
    (x y : Bool) (r s a b : ℤ) (dr ds da db : ℕ → ℤ)
    (test : ∀ n : ℕ, 0 < n →
      let e := G.E k n
      let o := G.O k n
      e%2 ≠ 0 ∨ o%2 ≠ 0 →
      F.agrees (selected x y n)
        (r+e+o+16*dr n) (s+e-o+16*ds n) (a+e+16*da n) (b+o+16*db n)) :
    r%2 = 0 ∧ s%2 = 0 ∧ a%2 = 0 ∧ b%2 = 0 := by
  apply G.recover_digit k F (!x) x (y ^^ decide (G.beta k = -1)) r s a b dr ds da db
  intro n hn e o par
  rw [G.source_shape k n x y par]
  exact test n hn par

end Integrated
end StrictStability.Phase
