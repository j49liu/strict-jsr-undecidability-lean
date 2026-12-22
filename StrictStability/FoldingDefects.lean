module

public import StrictStability.FoldingRealization

/-!
# Local cuts for the folding argument

We cut immediately after every position whose contribution to B_* is
positive. At the other positions a four-state phase advances by one.
This allows a direct induction on an interval without sorting the
positions of the one bits or listing the cyclic gaps.
-/

@[expose] public section
noncomputable section

namespace StrictStability.Folding

open Finset

/-- Contribution of six defect bits to B_*. -/
def score (b₀ b₁ b₂ b₃ b₄ b₅ : ℤ) : ℤ :=
  b₀*b₁ + b₀*b₃ + b₀*b₅ +
  (1-b₀)*(1-b₁)*(1-b₂)*(1-b₃)*(1-b₄)*(1-b₅) +
  b₀*(1-b₁)*b₂*(1-b₃)*b₄*(1-b₅)

/-- Pick the alternating parity. The value true selects the current
site. It means the first one occurs at an odd offset, with true also
chosen when all six bits vanish. -/
def active (b₀ b₁ b₂ b₃ b₄ : ℤ) : Bool :=
  b₀ == 0 && (b₁ == 1 || (b₂ == 0 && (b₃ == 1 || b₄ == 0)))

private theorem bit_properties (b₀ b₁ b₂ b₃ b₄ b₅ : ℤ)
    (h₀ : b₀ = 0 ∨ b₀ = 1) (h₁ : b₁ = 0 ∨ b₁ = 1)
    (h₂ : b₂ = 0 ∨ b₂ = 1) (h₃ : b₃ = 0 ∨ b₃ = 1)
    (h₄ : b₄ = 0 ∨ b₄ = 1) (h₅ : b₅ = 0 ∨ b₅ = 1) :
    0 ≤ score b₀ b₁ b₂ b₃ b₄ b₅ ∧
    (score b₀ b₁ b₂ b₃ b₄ b₅ = 0 →
      active b₁ b₂ b₃ b₄ b₅ = !active b₀ b₁ b₂ b₃ b₄) := by
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;>
    rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
    rcases h₄ with rfl | rfl <;> rcases h₅ with rfl | rfl <;> decide

namespace Cycle

variable (w : Cycle)

def localScore (i : ℕ) : ℤ :=
  score (d w.u i) (d w.u (i+1)) (d w.u (i+2)) (d w.u (i+3)) (d w.u (i+4)) (d w.u (i+5))

def selected (i : ℕ) : Bool :=
  active (d w.u i) (d w.u (i+1)) (d w.u (i+2)) (d w.u (i+3)) (d w.u (i+4))

theorem local_properties (i : ℕ) :
    0 ≤ w.localScore i ∧ (w.localScore i = 0 → w.selected (i+1) = !w.selected i) := by
  have bit (j : ℕ) : d w.u j = 0 ∨ d w.u j = 1 := by unfold d; split <;> simp
  simpa only [localScore, selected, Nat.add_assoc] using
    bit_properties _ _ _ _ _ _ (bit i) (bit (i+1)) (bit (i+2)) (bit (i+3))
      (bit (i+4)) (bit (i+5))

def charge (i : ℕ) : ℕ := (w.localScore i).toNat

theorem charge_cast (i : ℕ) : (w.charge i : ℤ) = w.localScore i :=
  Int.toNat_of_nonneg (w.local_properties i).1

def budget (a n : ℕ) : ℕ := ∑ i ∈ range n, w.charge (a+i)

theorem cast_budget (a n : ℕ) :
    (w.budget a n : ℝ) = ∑ i ∈ range n, (w.localScore (a+i) : ℝ) := by
  have he : (w.budget a n : ℤ) = ∑ i ∈ range n, w.localScore (a+i) := by
    simp only [budget, Nat.cast_sum, charge_cast]
  exact_mod_cast he

theorem budget_defects : (w.budget 0 w.len : ℝ) = w.defects := by
  rw [cast_budget]
  simp only [Nat.zero_add, localScore, score, defects, N, other, nLag, nZeros,
    nAlternating, Int.cast_add, Int.cast_sum, sum_add_distrib]
  ring

theorem budget_add (a i j : ℕ) :
    w.budget a (i+j) = w.budget a i + w.budget (a+i) j := by
  simp only [budget, sum_range_add, Nat.add_assoc]

theorem budget_succ (a n : ℕ) :
    w.budget a (n+1) = w.budget a n + w.charge (a+n) := by
  simp only [budget, sum_range_succ]

theorem periodic_d (i : ℕ) : d w.u (i+w.len) = d w.u i := by
  rw [d, d, show i+w.len+2=i+2+w.len by omega, w.periodic, w.periodic]

theorem periodic_charge (i : ℕ) : w.charge (i+w.len) = w.charge i := by
  simp only [charge, localScore, Nat.add_right_comm i w.len, periodic_d]

theorem budget_period (a : ℕ) : w.budget a w.len = w.budget 0 w.len := by
  have he := w.budget_add 0 a w.len
  rw [Nat.add_comm a, w.budget_add, Nat.zero_add, Nat.zero_add] at he
  have hp : w.budget w.len a = w.budget 0 a := by
    simp only [budget, Nat.add_comm w.len, periodic_charge, Nat.zero_add]
  omega

/-- The four states correspond to the two alternating signs and the
sites immediately preceding them. State zero is a plus in the selected
parity. -/
def state (i : ℕ) : ℕ :=
  if w.selected i then (if w.u i then 2 else 0)
  else (if w.u (i+1) then 1 else 3)

theorem state_lt (i : ℕ) : w.state i < 4 := by
  unfold state
  split <;> split <;> decide

theorem state_step (i : ℕ) (hz : w.charge i = 0) :
    w.state (i+1) = (w.state i + 1)%4 := by
  have he : w.localScore i = 0 := by rw [← charge_cast, hz]; rfl
  have hf := (w.local_properties i).2 he
  unfold state
  rw [hf]
  cases h : w.selected i with
  | false => cases w.u (i+1) <;> simp
  | true =>
    have hd : d w.u i = 0 := by
      simp [selected, active] at h
      exact h.1
    have hne : w.u i ≠ w.u (i+2) := by simpa [d] using hd
    rw [show i+1+1=i+2 by omega]
    cases ha : w.u i <;> cases hb : w.u (i+2) <;> first | rfl | simp [ha, hb] at hne

theorem periodic_state (i : ℕ) : w.state (i+w.len) = w.state i := by
  simp only [state, selected, Nat.add_right_comm i w.len, periodic_d, periodic]
  rfl

/-- An interval has no cuts in its interior. Its last position may
carry positive weight. -/
def Clean (a n : ℕ) : Prop := ∀ i : ℕ, i+1 < n → w.charge (a+i) = 0

theorem state_run {a n : ℕ} (h : w.Clean a n) (i : ℕ) (hi : i < n) :
    w.state (a+i) = (w.state a+i)%4 := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt (w.state_lt a)]
  | succ i ih =>
    rw [← Nat.add_assoc, state_step w _ (h i hi), ih (by omega)]
    omega

/-- Under a zero budget every translated interval is free of cuts. -/
theorem clean_of_zero (h : w.budget 0 w.len = 0) (a n : ℕ) : w.Clean a n := by
  intro i _
  have hle : w.charge (a+i+0) ≤ w.budget (a+i) w.len :=
    single_le_sum (f := fun j => w.charge (a+i+j)) (fun j _ => Nat.zero_le _)
      (mem_range.mpr w.pos)
  rw [budget_period, h, Nat.add_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- A cyclic word segment in ordinary displayed order. -/
def block (a n : ℕ) : Signs := List.ofFn fun i : Fin n => w.u (a + i.val)

@[simp] theorem length_block (a n : ℕ) : (w.block a n).length = n := List.length_ofFn

theorem block_zero : w.block 0 w.len = w.letters := by simp [block, letters]

theorem block_add (a n m : ℕ) :
    w.block a (n+m) = w.block a n ++ w.block (a+n) m := by
  simp [block, List.ofFn_add, Fin.natAdd, Nat.add_assoc]

theorem block_succ (a n : ℕ) : w.block a (n+1) = w.u a :: w.block (a+1) n := by
  rw [Nat.add_comm, block_add]
  simp [block]

theorem block_period (a n : ℕ) : w.block (w.len+a) n = w.block a n := by
  unfold block
  apply congrArg List.ofFn
  funext i
  rw [show w.len+a+i.val = a+i.val+w.len by omega, w.periodic]

theorem block_mod (a n : ℕ) : w.block (a%w.len) n = w.block a n := by
  have aux (k : ℕ) : w.block (a%w.len + w.len*k) n = w.block (a%w.len) n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ w.len, block_period, ih]
  have he := aux (a/w.len)
  rwa [Nat.mod_add_div, eq_comm] at he

theorem block_rotate (a : ℕ) :
    ∃ u v : Signs, w.letters = u ++ v ∧ w.block a w.len = v ++ u := by
  let k := a % w.len
  let l := w.len-k
  have hn : k+l = w.len := Nat.add_sub_of_le (Nat.mod_lt _ w.pos).le
  refine ⟨w.block 0 k,w.block k l,?_,?_⟩
  · simpa [hn, block_zero] using w.block_add 0 k l
  · rw [← w.block_mod a]
    change w.block k w.len = w.block k l ++ w.block 0 k
    rw [← show l+k = w.len from (Nat.add_comm ..).trans hn, block_add, hn,
      ← Nat.add_zero w.len, block_period]

/-- Retain the letters at odd offsets of a block, starting at offset one. -/
def thin (a k : ℕ) : Signs := List.ofFn fun i : Fin k => w.u (a + 2*i.val + 1)

@[simp] theorem length_thin (a k : ℕ) : (w.thin a k).length = k := List.length_ofFn

theorem thin_succ (a k : ℕ) : w.thin a (k+1) = w.u (a+1) :: w.thin (a+2) k := by
  unfold thin
  rw [List.ofFn_succ]
  simp only [Fin.val_zero, mul_zero, Nat.add_zero, Fin.val_succ]
  congr 1
  apply congrArg List.ofFn
  funext i
  congr 1
  omega

theorem state_sign (a : ℕ) (s : Bool) (h : w.state a = 2*s.toNat) : w.u a = s := by
  cases s <;> cases he : w.u a <;> cases ht : w.u (a+1) <;>
    cases hv : w.selected a <;> simp [state, he, ht, hv] at h ⊢

theorem block_of_states (a n : ℕ) (s : Bool)
    (h : ∀ i : ℕ, i < n → w.state (a+2*i) = (2*s.toNat+2*i)%4) :
    w.block a (2*n) = insertSigns s (w.thin a n) := by
  induction n generalizing a s with
  | zero => simp [block, thin, insertSigns]
  | succ n ih =>
    have hu : w.u a = s := by
      apply w.state_sign
      have he := h 0 (Nat.succ_pos _)
      cases s <;> simpa using he
    rw [show 2*(n+1) = 2*n+1+1 by omega, block_succ, block_succ,
      thin_succ, insertSigns, hu, show a+1+1 = a+2 by omega]
    congr 2
    apply ih
    intro i hi
    rw [show a+2+2*i = a+2*(i+1) by omega, h _ (by omega)]
    cases s <;> simp <;> omega

theorem block_fold {a n : ℕ} (h : w.Clean a (2*n)) (hz : w.state a = 0) :
    w.block a (2*n) = insertSigns false (w.thin a n) := by
  apply w.block_of_states
  intro i hi
  rw [w.state_run h _ (by omega), hz]
  rfl

/-- If the budget vanishes then the phase closes only at a multiple
of four. Starting at state zero gives a whole folded word. -/
theorem zero_fold (h : w.budget 0 w.len = 0) :
    ∃ a k : ℕ, 0 < k ∧ Even k ∧ w.len = 2*k ∧ w.state a = 0 ∧
      w.block a w.len = insertSigns false (w.thin a k) := by
  have h₀ := w.state_lt 0
  have he := w.state_run (w.clean_of_zero h 0 (w.len+1)) w.len (by omega)
  rw [periodic_state] at he
  have hn := w.pos
  let a := (4 - w.state 0)%4
  have ha : w.state a = 0 := by
    have he' := w.state_run (w.clean_of_zero h 0 4) a (by dsimp [a]; omega)
    rw [Nat.zero_add] at he'
    dsimp [a] at *
    omega
  have hl : w.len = 2 * (w.len/2) := by omega
  refine ⟨a,w.len/2,by omega,⟨w.len/4,by omega⟩,hl,ha,?_⟩
  conv => lhs; rw [hl]
  exact w.block_fold (w.clean_of_zero h _ _) ha

/-- The coarse word obtained from the odd offsets, read cyclically. -/
def coarse (a k : ℕ) (hk : 0 < k) : Cycle :=
  Cycle.ofList (w.thin a k) (by simp [List.ne_nil_iff_length_pos, hk])

@[simp] theorem coarse_len (a k : ℕ) (hk : 0 < k) : (w.coarse a k hk).len = k :=
  w.length_thin a k

@[simp] theorem coarse_letters (a k : ℕ) (hk : 0 < k) :
    (w.coarse a k hk).letters = w.thin a k := by simp [coarse]

theorem coarse_at (a k : ℕ) (hk : 0 < k) (i : ℕ) (hi : i < k) :
    (w.coarse a k hk).u i = w.u (a+2*i+1) := by
  simp [coarse, Cycle.ofList, thin, Nat.mod_eq_of_lt hi]

theorem whole_piece (hz : w.defects = 0) : ∃ (p q : Signs) (v : Cycle),
    w.letters = p ++ q ∧ q ++ p = insertSigns false v.letters ∧
    Even v.letters.length ∧ v.len < w.len := by
  have hb : w.budget 0 w.len = 0 := by exact_mod_cast (w.budget_defects.trans hz)
  obtain ⟨a,k,hk,he,hl,_,hfold⟩ := w.zero_fold hb
  obtain ⟨p,q,hp,hq⟩ := w.block_rotate a
  refine ⟨p,q,w.coarse a k hk,hp,?_,?_,?_⟩
  · rw [coarse_letters, ← hfold, hq]
  · simpa using he
  · rw [coarse_len]; omega

end Cycle

/-- The first field of CutEstimates for the six-row expression. -/
theorem Identity.Factors.zero_defect (f : Identity.Factors) (w : Cycle) (s : ℝ)
    (hs : Small s) (hz : w.defects = 0) :
    ∃ v : Cycle, v.len < w.len ∧ f.potential s w = f.potential (s^2) v := by
  obtain ⟨p,q,v,hp,hq,he,hl⟩ := w.whole_piece hz
  refine ⟨v,hl,?_⟩
  unfold Identity.Factors.potential
  rw [hp, f.rotate, hq, f.fold s hs.1 (hs.2.trans_lt (by norm_num)) v.letters he]

end StrictStability.Folding
