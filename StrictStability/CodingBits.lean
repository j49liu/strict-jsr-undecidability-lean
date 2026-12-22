module

public import StrictStability.CodingParse

/-! A concrete synchronizing code of length m+5 for an alphabet of size m.
Bits 0 and 1 mark the start. A single further one specifies the letter.
The last two bits are zero for every letter. -/

@[expose] public section
noncomputable section
open Classical
namespace StrictStability.Coding

variable {m n : ℕ} {b : ℕ → Bool} {i j : Fin m} {p k : ℕ}

def bit (i : Fin m) (q : ℕ) : Bool := decide (q ≤ 1 ∨ q = i.val + 3)

theorem ends (i : Fin m) : bit i (m+3) = false ∧ bit i (m+4) = false := by
  simp [bit]; omega

def Match (b : ℕ → Bool) (k : ℕ) (i : Fin m) : Prop :=
  ∀ q, q < m+5 → b (k+q) = bit i q

theorem Match.separated (hi : Match b p i) (hj : Match b k j) (hp : p < k) :
    p+(m+5) ≤ k := by
  by_contra! hl
  have hk := hj 0 (by omega)
  have h := hi (k-p) (by omega)
  rw [show p+(k-p) = k by omega] at h
  simp [bit, h] at hk
  have hk' := hj 1 (by omega)
  have h' := hi (k+1-p) (by omega)
  rw [show p+(k+1-p) = k+1 by omega] at h'
  simp [bit, h'] at hk'
  omega

theorem Match.unique (hi : Match b p i) (hj : Match b p j) : i = j := by
  have h := (hi (i.val+3) (by omega)).symm.trans (hj _ (by omega))
  simp [bit] at h
  exact Fin.ext (by omega)

abbrev State (m : ℕ) := Window (m+4)

def extend (x : State m) (q : ℕ) := if h : q < 2*(m+4)+2 then x ⟨q,h⟩ else false

def Hit (x : State m) (a : Fin m × ℕ) : Prop :=
  a.2 < m+5 ∧ Match (extend x) (m+5-a.2) a.1

theorem Hit.unique {x : State m} {a c : Fin m × ℕ} (ha : Hit x a) (hc : Hit x c) :
    a = c := by
  have h₁ := ha.1
  have h₂ := hc.1
  have h : a.2 = c.2 := by
    rcases lt_trichotomy (m+5-a.2) (m+5-c.2) with h | h | h
    · have := ha.2.separated hc.2 h
      omega
    · omega
    · have := hc.2.separated ha.2 h
      omega
  exact Prod.ext (ha.2.unique (by rw [h]; exact hc.2)) h

theorem hit_iff (hn : 0 < n) (hb : ∀ k, b (k+n) = b k)
    (k q : ℕ) (hq : q < m+5) (i : Fin m) :
    Hit (windows (m+4) n b (k+q)) (i,q) ↔ Match b k i := by
  have he (j : ℕ) (hj : j < m+5) :
      extend (windows (m+4) n b (k+q)) (m+5-q+j) = b (k+j) := by
    rw [extend, dite_eq_left (by omega)]
    change b (k+q+(m+5-q+j)+(m+4+1)*(n-1)) = _
    rw [show k+q+(m+5-q+j) = k+j+(m+4+1) by omega, Nat.add_assoc,
      Nat.add_comm (m+4+1) _, ← Nat.mul_succ, show (n-1).succ = n by omega, periodic_mul hb]
  constructor
  · intro hh j hj
    exact (he j hj).symm.trans (hh.2 j hj)
  · exact fun hh => ⟨hq, fun j hj => (he j hj).trans (hh j hj)⟩

variable {d : Type}

def weight (F : Fin m → ℕ → Matrix d d ℝ) (B : Matrix d d ℝ) (x : State m) :
    Matrix d d ℝ :=
  if h : ∃ a, Hit x a then F h.choose.1 h.choose.2 else B

theorem weight_hit (F : Fin m → ℕ → Matrix d d ℝ) (B : Matrix d d ℝ)
    {x : State m} {a : Fin m × ℕ} (hh : Hit x a) : weight F B x = F a.1 a.2 := by
  have he : ∃ c, Hit x c := ⟨_,hh⟩
  rw [weight, dite_eq_left he, hh.unique he.choose_spec |>.symm]

variable [Fintype d] [DecidableEq d]

def letters (F : Fin m → ℕ → Matrix d d ℝ) (i : Fin m) :=
  word (F i) (read id (m+5))

theorem runs (F : Fin m → ℕ → Matrix d d ℝ) (B : Matrix d d ℝ)
    (hn : 0 < n) (hb : ∀ k, b (k+n) = b k) :
    Runs (Match b) (m+5) (weight F B) (windows (m+4) n b) (letters F) B := by
  refine ⟨by omega, fun k i hi p j hj hp => hj.separated hi hp, ?_, ?_⟩
  · intro k i hi
    simp only [segment, word, read, List.map_ofFn, letters]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    exact weight_hit F B ((hit_iff hn hb k j.val j.isLt i).mpr hi)
  intro k hk h₀ h₁
  have h : ¬ ∃ a, Hit (windows (m+4) n b k) a := by
    rintro ⟨⟨i,q⟩, hh⟩
    have hq : q < m+5 := hh.1
    have he : Match b (k-q) i := by
      apply (hit_iff hn hb (k-q) q hq i).mp
      rwa [Nat.sub_add_cancel (by omega)]
    by_cases hz : q = 0
    · rw [hz, Nat.sub_zero] at he
      exact h₁ i he
    have := h₀ (k-q) i he (by omega)
    omega
  rw [weight, dite_eq_right h]

end StrictStability.Coding
