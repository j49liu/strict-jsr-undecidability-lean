module

public import Mathlib.Data.Int.Basic

/-!
# The comparison modulo 16

Signs use false for +1 and true for -1. A product of signs is exclusive or.
For each of the three parity classes we use only points where all four
target arguments have valuation at most two.
-/

@[expose] public section
namespace StrictStability.Phase

abbrev Directive := ℕ → Bool

/-- The character on odd arguments. -/
def chi (x : ℤ) : Bool := decide (x % 4 = 3)

/-- Paperfolding through depth two. Values at multiples of eight are unused. -/
def fold (b : Directive) (x : ℤ) : Bool :=
  if x % 2 ≠ 0 then b 0 ^^ chi x
  else if x % 4 ≠ 0 then b 1 ^^ chi (x / 2)
  else b 2 ^^ chi (x / 4)

theorem chi_move {x : ℤ} (h : x % 2 ≠ 0) : chi (x + 2) = !chi x := by
  rw [Bool.eq_iff_iff]
  simp [chi]
  omega

theorem chi_period (x : ℤ) : chi (x + 4) = chi x := by
  simp [chi, Int.add_emod_right]

theorem fold_period (b : Directive) (x : ℤ) : fold b (x+16) = fold b x := by
  unfold fold
  rw [show (x+16)%2 = x%2 by omega, show (x+16)%4 = x%4 by omega,
    show (x+16)/2 = x/2 + 8 by omega, show (x+16)/4 = x/4 + 4 by omega]
  simp [chi, show (x+16)%4 = x%4 by omega, show (x/2+8)%4 = x/2%4 by omega,
    Int.add_emod_right]

/-- The two scales correspond to arguments of valuation one or two. -/
def Scale (d : ℤ) := d = 2 ∨ d = 4

def High (d x : ℤ) := x % (2*d) = d

def Split (d x y : ℤ) := (x % d = 0 ∧ y % d ≠ 0) ∨ (x % d ≠ 0 ∧ y % d = 0)

def Opposed (d x y : ℤ) :=
  (High d x ∧ y % d ≠ 0) ∨ (x % d ≠ 0 ∧ High d y)

variable {d x y r s a b : ℤ}

theorem high_flip (c : Directive) (hd : Scale d) (hx : High d x) :
    fold c (x + 2*d) = !fold c x := by
  unfold High at hx
  rcases hd with rfl | rfl
  · have odd : x/2%2 ≠ 0 := by omega
    simp only [fold, show (x+2*2)%2 = 0 by omega, show x%2 = 0 by omega,
      show (x+2*2)%4 ≠ 0 by omega, show x%4 ≠ 0 by omega,
      show (x+2*2)/2 = x/2+2 by omega, chi_move odd, Bool.xor_not, ne_eq,
      not_true_eq_false, not_false_eq_true, ite_true, ite_false]
  · have odd : x/4%2 ≠ 0 := by omega
    simp only [fold, show (x+2*4)%2 = 0 by omega, show x%2 = 0 by omega,
      show (x+2*4)%4 = 0 by omega, show x%4 = 0 by omega,
      show (x+2*4)/4 = x/4+2 by omega, chi_move odd, Bool.xor_not, ne_eq,
      not_true_eq_false, ite_false]

theorem low_fixed (c : Directive) (hd : Scale d) (hx : x % d ≠ 0) :
    fold c (x + 2*d) = fold c x := by
  rcases hd with rfl | rfl
  · simp [fold, hx, show (x+4)%2 ≠ 0 by omega, chi_period]
  · simp [fold, hx, show (x+8)%2 = x%2 by omega, show (x+8)%4 ≠ 0 by omega,
      show (x+8)/2 = x/2+4 by omega, chi_period,
      show chi (x+8) = chi x by rw [show x+8 = x+4+4 by omega, chi_period, chi_period]]

def pair (c f : Directive) (x y : ℤ) := fold c x ^^ fold f y

theorem Opposed.flip (hd : Scale d) (h : Opposed d x y) (c f : Directive) :
    pair c f (x + 2*d) (y + 2*d) = !pair c f x y := by
  unfold pair
  rcases h with h | h
  · rw [high_flip c hd h.1, low_fixed f hd h.2, Bool.not_xor]
  · rw [low_fixed c hd h.1, high_flip f hd h.2, Bool.xor_not]

theorem Opposed.move (hd : Scale d) (h : Opposed d x y) :
    Opposed d (x+2*d) (y+2*d) := by
  unfold Opposed High at *
  rcases hd with rfl | rfl <;> omega

theorem Opposed.known (hd : Scale d) (h : Opposed d x y) :
    x%8 ≠ 0 ∧ y%8 ≠ 0 := by
  unfold Opposed High at h
  rcases hd with rfl | rfl <;> omega

theorem twice_fixed (c : Directive) (hd : Scale d) (hx : x % (2*d) ≠ 0) :
    fold c (x + 4*d) = fold c x := by
  rcases hd with rfl | rfl
  · exact low_fixed c (d := 4) (.inr rfl) hx
  · exact fold_period c x

/-- The directives are independent. -/
structure Targets where
  R : Directive
  T : Directive
  U : Directive
  V : Directive

namespace Targets
variable (F : Targets)

def agrees (z : Bool) (r s a b : ℤ) : Prop :=
  r%8 ≠ 0 → s%8 ≠ 0 → a%8 ≠ 0 → b%8 ≠ 0 →
    z = pair F.R F.T r s ∨ z = pair F.U F.V a b

/-- On translations preserving both diagonal residues modulo four the
source sign is fixed. -/
def Box (z : Bool) (r s a b : ℤ) : Prop :=
  ∀ i j : ℤ, (i+j)%4 = 0 → (i-j)%4 = 0 →
    F.agrees z (r+i+j) (s+i-j) (a+i) (b+j)

/-- Even coordinate translations stay in one of the three parity classes. -/
def Grid (r s a b : ℤ) : Prop :=
  ∀ i j : ℤ, i%2 = 0 → j%2 = 0 → ∃ z, F.Box z (r+i+j) (s+i-j) (a+i) (b+j)

variable {F} {z : Bool}

theorem Box.here (h : F.Box z r s a b) : F.agrees z r s a b := by
  simpa using h 0 0 rfl rfl

theorem Box.shift (h : F.Box z r s a b) (i j : ℤ)
    (plus : (i+j)%4 = 0) (minus : (i-j)%4 = 0) :
    F.Box z (r+i+j) (s+i-j) (a+i) (b+j) := by
  intro u v hu hv
  have p := h (i+u) (j+v) (by omega) (by omega)
  rw [show r+(i+u)+(j+v) = r+i+j+u+v by omega,
    show s+(i+u)-(j+v) = s+i-j+u-v by omega,
    show a+(i+u) = a+i+u by omega, show b+(j+v) = b+j+v by omega] at p
  exact p

theorem Grid.shift (h : F.Grid r s a b) (i j : ℤ) (hi : i%2 = 0) (hj : j%2 = 0) :
    F.Grid (r+i+j) (s+i-j) (a+i) (b+j) := by
  intro u v hu hv
  have p := h (i+u) (j+v) (by omega) (by omega)
  rw [show r+(i+u)+(j+v) = r+i+j+u+v by omega,
    show s+(i+u)-(j+v) = s+i-j+u-v by omega,
    show a+(i+u) = a+i+u by omega, show b+(j+v) = b+j+v by omega] at p
  exact p

theorem Grid.here (h : F.Grid r s a b) : ∃ z, F.Box z r s a b := by
  simpa using h 0 0 rfl rfl

theorem forced {z p q : Bool} (h : z = p ∨ z = q)
    (h' : z = p ∨ z = !q) : z = p := by
  cases z <;> cases p <;> cases q <;> simp_all

/-- If the second product flips under a simultaneous translation of both
coordinates but the first does not, the first product is forced. -/
theorem Box.forced_first (h : F.Box z r s a b) (hd : Scale d)
    (hp : Opposed d r s) (hq : Opposed d a b) : z = pair F.R F.T r s := by
  have p := hp.known hd
  have q := hq.known hd
  apply forced (h.here p.1 p.2 q.1 q.2)
  have test := h (2*d) (2*d) (by omega) (by omega)
  rw [show r+2*d+2*d = r+4*d by omega, show s+2*d-2*d = s by omega] at test
  have bound : r%(2*d) ≠ 0 ∧ (r+4*d)%8 ≠ 0 := by
    unfold Opposed High at hp
    rcases hd with rfl | rfl <;> omega
  have q' := (hq.move hd).known hd
  have result := test bound.2 p.2 q'.1 q'.2
  rw [hq.flip hd] at result
  simpa only [pair, twice_fixed F.R hd bound.1] using result

/-- Holding the second coordinate fixed now reverses the first product. -/
theorem Box.no_opposed (h : F.Box z r s a b) (hd : Scale d)
    (hp : Opposed d r s) (hq : Opposed d a b) : False := by
  have h' := h.shift (2*d) 0 (by rcases hd with rfl | rfl <;> omega)
    (by rcases hd with rfl | rfl <;> omega)
  simp only [Int.add_zero, Int.sub_zero] at h'
  have hq' : Opposed d (a+2*d) b := by
    unfold Opposed High at *
    rcases hd with rfl | rfl <;> omega
  have eq := h'.forced_first hd (hp.move hd) hq'
  rw [hp.flip hd, ← h.forced_first hd hp hq] at eq
  cases z <;> contradiction

/-- A coordinate divisible by d can be made equal to d modulo 2d
by adding either zero or d. -/
theorem align (hd : Scale d) (hx : x%d = 0) :
    ∃ i : ℤ, i%d = 0 ∧ High d (x+i) := by
  by_cases h : x%(2*d) = d
  · exact ⟨0, by simp, by simpa [High] using h⟩
  · refine ⟨d, by simp, ?_⟩
    unfold High
    rcases hd with rfl | rfl <;> omega

theorem align_diagonal (hd : Scale d) (hp : Split d r s) :
    ∃ i : ℤ, i%d = 0 ∧ Opposed d (r+i) (s+i) := by
  rcases hp with h | h
  · obtain ⟨i, hi, eq⟩ := align hd h.1
    exact ⟨i, hi, .inl ⟨eq, by rcases hd with rfl | rfl <;> omega⟩⟩
  · obtain ⟨i, hi, eq⟩ := align hd h.2
    exact ⟨i, hi, .inr ⟨by rcases hd with rfl | rfl <;> omega, eq⟩⟩

theorem Grid.no_split (h : F.Grid r s a b) (hd : Scale d)
    (hp : Split d r s) (hq : Split d a b) : False := by
  obtain ⟨i, hi, hp'⟩ := align_diagonal hd hp
  have hq' : Split d (a+i) b := by
    unfold Split at *
    rcases hd with rfl | rfl <;> omega
  obtain ⟨j, hj, hq''⟩ := align_diagonal hd hq'
  have hp'' : Opposed d (r+(i+j)+j) (s+(i+j)-j) := by
    unfold Opposed High at *
    rcases hd with rfl | rfl <;> omega
  obtain ⟨z, box⟩ := h (i+j) j (by rcases hd with rfl | rfl <;> omega)
    (by rcases hd with rfl | rfl <;> omega)
  rw [← Int.add_assoc a i j] at box
  exact box.no_opposed hd hp'' hq''

def Same (x y : ℤ) : Prop := x%4 = 2 ∧ y%4 = 2

/-- Translating either coordinate by four reverses both factors in the
first product, leaving their product unchanged. -/
theorem same_first (F : Targets) (hp : Same r s) :
    pair F.R F.T (r+4) (s+4) = pair F.R F.T r s ∧
    pair F.R F.T (r+4) (s-4) = pair F.R F.T r s := by
  have hd : Scale 2 := .inl rfl
  have hr : fold F.R (r+4) = !fold F.R r := high_flip F.R hd hp.1
  have hs : fold F.T (s+4) = !fold F.T s := high_flip F.T hd hp.2
  have ht : fold F.T s = !fold F.T (s-4) := by
    have := high_flip F.T hd (x := s-4) (by unfold High; unfold Same at hp; omega)
    simpa using this
  unfold pair
  rw [hr, hs, Bool.not_xor, Bool.xor_not, Bool.not_not, ht,
    Bool.not_xor, Bool.xor_not]
  exact ⟨rfl, rfl⟩

theorem same_box (h : F.Box z r s a b) (hp : Same r s)
    (ha : a%8 ≠ 0) (hb : b%8 ≠ 0) : z = pair F.R F.T r s ∨ z = pair F.U F.V a b := by
  unfold Same at hp
  exact h.here (by omega) (by omega) ha hb

theorem same_shift (h : F.Box z r s a b) (hp : Same r s) :
    (F.Box z (r+4) (s+4) (a+4) b ∧ Same (r+4) (s+4)) ∧
    (F.Box z (r+4) (s-4) a (b+4) ∧ Same (r+4) (s-4)) := by
  unfold Same at *
  exact ⟨⟨by simpa using h.shift 4 0 rfl rfl, by omega⟩,
    ⟨by simpa using h.shift 0 4 rfl rfl, by omega⟩⟩

/-- When one of the last two arguments is even and neither is a multiple
of eight, shifting it by four or eight gives the opposite observed sign. -/
theorem same_known (h : F.Box z r s a b) (hp : Same r s)
    (ha : a%8 ≠ 0) (hb : b%8 ≠ 0) (even : a%2 = 0 ∨ b%2 = 0) :
    z = pair F.R F.T r s := by
  apply forced (same_box h hp ha hb)
  obtain ⟨⟨u, pu⟩, ⟨v, pv⟩⟩ := same_shift h hp
  obtain ⟨eu, ev⟩ := same_first F hp
  rcases even with h | h
  · by_cases low : a%4 = 2
    · have eq := same_box u pu (by omega) hb
      rw [eu] at eq
      have flip : fold F.U (a+4) = !fold F.U a := high_flip _ (d := 2) (.inl rfl) low
      simpa only [pair, flip, Bool.not_xor] using eq
    · obtain ⟨w, pw⟩ := (same_shift u pu).1
      have eq := same_box w pw (by omega) hb
      rw [(same_first F pu).1, eu] at eq
      have flip : fold F.U (a+4+4) = !fold F.U a :=
        by rw [show a+4+4 = a+2*4 by omega]; exact high_flip _ (d := 4) (.inr rfl) (by unfold High; omega)
      simpa only [pair, flip, Bool.not_xor] using eq
  · by_cases low : b%4 = 2
    · have eq := same_box v pv ha (by omega)
      rw [ev] at eq
      have flip : fold F.V (b+4) = !fold F.V b := high_flip _ (d := 2) (.inl rfl) low
      simpa only [pair, flip, Bool.xor_not] using eq
    · obtain ⟨w, pw⟩ := (same_shift v pv).2
      have eq := same_box w pw ha (by omega)
      rw [(same_first F pv).2, ev] at eq
      have flip : fold F.V (b+4+4) = !fold F.V b :=
        by rw [show b+4+4 = b+2*4 by omega]; exact high_flip _ (d := 4) (.inr rfl) (by unfold High; omega)
      simpa only [pair, flip, Bool.xor_not] using eq

theorem same_forced (h : F.Box z r s a b) (hp : Same r s)
    (even : a%2 = 0 ∨ b%2 = 0) : z = pair F.R F.T r s := by
  have second {r s a b : ℤ} (g : F.Box z r s a b) (p : Same r s)
      (ha : a%8 ≠ 0) (he : a%2 = 0 ∨ b%2 = 0) : z = pair F.R F.T r s := by
    by_cases hb : b%8 = 0
    · obtain ⟨v, pv⟩ := (same_shift g p).2
      rw [← (same_first F p).2]
      exact same_known v pv ha (by omega) (by omega)
    · exact same_known g p ha hb he
  by_cases ha : a%8 = 0
  · obtain ⟨u, pu⟩ := (same_shift h hp).1
    rw [← (same_first F hp).1]
    exact second u pu (by omega) (by omega)
  · exact second h hp ha even

theorem Grid.no_same (g : F.Grid r s a b) (hp : Same r s)
    (even : a%2 = 0 ∨ b%2 = 0) : False := by
  obtain ⟨z,h⟩ := g.here
  have shift : F.Box z (r+4) s (a+2) (b+2) := by
    simpa [show r+2+2 = r+4 by omega] using h.shift 2 2 rfl rfl
  have hp' : Same (r+4) s := by unfold Same at *; omega
  have eq := same_forced shift hp' (by omega)
  have flip : fold F.R (r+4) = !fold F.R r := high_flip _ (d := 2) (.inl rfl) hp.1
  unfold pair at eq
  rw [flip, Bool.not_xor] at eq
  have old := same_forced h hp even
  unfold pair at old
  rw [← old] at eq
  cases z <;> contradiction

theorem Grid.no_even (g : F.Grid r s a b) (hr : r%2 = 0) (hs : s%2 = 0)
    (even : a%2 = 0 ∨ b%2 = 0) : False := by
  have right := g.shift 2 0 rfl rfl
  have up := g.shift 0 2 rfl rfl
  simp only [Int.add_zero, Int.sub_zero] at right up
  by_cases split : Split 4 r s
  · have p : Split 4 (r+2) (s+2) := by unfold Split at *; omega
    have q : Split 4 (r+2) (s-2) := by unfold Split at *; omega
    have hz := g.no_split (.inr rfl : Scale 4) split
    have hx := right.no_split (.inr rfl : Scale 4) p
    have hy := up.no_split (.inr rfl : Scale 4) q
    change ¬ Split 4 a b at hz
    change ¬ Split 4 (a+2) b at hx
    change ¬ Split 4 a (b+2) at hy
    unfold Split at hz hx hy
    omega
  · have hp : Same r s ∨ Same (r+2) (s+2) := by
      unfold Split at split
      unfold Same
      omega
    rcases hp with p | p
    · exact g.no_same p even
    · exact right.no_same p (by omega)

/-- The three parity classes of the two sums. -/
def Three (F : Targets) (r s a b : ℤ) : Prop :=
  ∀ e o : ℤ, e%2 ≠ 0 ∨ o%2 ≠ 0 → F.Grid (r+e+o) (s+e-o) (a+e) (b+o)

theorem Three.even (h : F.Three r s a b) :
    r%2 = 0 ∧ s%2 = 0 ∧ a%2 = 0 ∧ b%2 = 0 := by
  have x := h 1 0 (by decide)
  have y := h 0 1 (by decide)
  have z := h 1 1 (by decide)
  have rs : r%2 = s%2 := by
    by_contra neq
    have hx := x.no_split (.inl rfl : Scale 2) (by unfold Split; omega)
    have hz := z.no_split (.inl rfl : Scale 2) (by unfold Split; omega)
    change ¬ Split 2 (a+1) (b+0) at hx
    change ¬ Split 2 (a+1) (b+1) at hz
    unfold Split at hx hz
    omega
  have hr : r%2 = 0 := by
    by_contra odd
    have hx := x.no_even (by omega) (by omega)
    have hy := y.no_even (by omega) (by omega)
    by_cases ha : a%2 = 0
    · exact hy (.inl (by omega))
    · exact hx (.inl (by omega))
  have hz := z.no_even (by omega) (by omega)
  have ha : (a+1)%2 ≠ 0 := fun h => hz (.inl h)
  have hb : (b+1)%2 ≠ 0 := fun h => hz (.inr h)
  omega

end Targets

/-- The independent signs on the even-odd, odd-even and odd-odd classes. -/
def source (eo oe oo : Bool) (e o : ℤ) :=
  if e%2 = 0 then eo else if o%2 = 0 then oe else oo ^^ (chi e ^^ chi o)

theorem chi_pair {e o : ℤ} (he : e%2 ≠ 0) (ho : o%2 ≠ 0) :
    (chi e ^^ chi o) = decide ((e+o)%4 = 0) := by
  unfold chi
  by_cases h : e%4 = 3 <;> by_cases k : o%4 = 3 <;> simp [h, k] <;> omega

theorem source_shift (eo oe oo : Bool) (e o i j : ℤ)
    (plus : (i+j)%4 = 0) (minus : (i-j)%4 = 0) :
    source eo oe oo (e+i) (o+j) = source eo oe oo e o := by
  unfold source
  rw [show (e+i)%2 = e%2 by omega, show (o+j)%2 = o%2 by omega]
  by_cases he : e%2 = 0
  · simp [he]
  by_cases ho : o%2 = 0
  · simp [ho]
  rw [chi_pair he ho, chi_pair (e := e+i) (o := o+j) (by omega) (by omega),
    show (e+i+(o+j))%4 = (e+o)%4 by omega]

/-- Lemma 4.3. The offsets are arbitrary integer representatives of
dyadic residues modulo sixteen. No value is used at an argument divisible
by eight. The directives may be chosen independently. -/
theorem comparison (F : Targets) (eo oe oo : Bool) (r s a b : ℤ)
    (test : ∀ e o : ℤ, e%2 ≠ 0 ∨ o%2 ≠ 0 →
      F.agrees (source eo oe oo e o) (r+e+o) (s+e-o) (a+e) (b+o)) :
    r%2 = 0 ∧ s%2 = 0 ∧ a%2 = 0 ∧ b%2 = 0 := by
  apply Targets.Three.even (F := F)
  intro e o parity i j hi hj
  refine ⟨source eo oe oo (e+i) (o+j), ?_⟩
  intro u v plus minus
  have h := test (e+i+u) (o+j+v) (by omega)
  rw [source_shift eo oe oo (e+i) (o+j) u v plus minus,
    show r+(e+i+u)+(o+j+v) = r+e+o+i+j+u+v by omega,
    show s+(e+i+u)-(o+j+v) = s+e-o+i-j+u-v by omega,
    show a+(e+i+u) = a+e+i+u by omega, show b+(o+j+v) = b+o+j+v by omega] at h
  exact h

end StrictStability.Phase
