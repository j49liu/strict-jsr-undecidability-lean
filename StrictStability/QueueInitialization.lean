module

public import StrictStability.Queue
public import Mathlib.Basic.Finite.Sum

/-!
# Finite initialization of a growing queue

The preparatory control states are disjoint from the simulation states.
The proof keeps the disposable padding explicit. No property of the
subsequent simulation is needed to establish the initialization.
-/

@[expose] public section

namespace StrictStability.Queue
namespace Table

variable {D S Γ : Type*} (T : Table D S Γ)

/-- Existence of an infinite actual execution from a given configuration. -/
def Forever (x : S × List Γ) : Prop := ∃ a, T.Runs x a

variable {T} {x y : S × List Γ} {d : D}

theorem Forever.next (h : T.Forever x) :
    ∃ a y, T.Step x a y ∧ T.Forever y := by
  obtain ⟨a, c, ini, run⟩ := h
  refine ⟨a 1, c 2, ?_, fun i => a (i+1), fun i => c (i+1), rfl, ?_⟩
  · rw [← ini]
    exact run 1 (Nat.le_refl _)
  · exact fun n _ => run (n+1) (by omega)

theorem Step.prepend (step : T.Step x d y) (h : T.Forever y) : T.Forever x := by
  obtain ⟨a, c, ini, run⟩ := h
  let a' : ℕ → D
    | 0 => d
    | 1 => d
    | i+2 => a (i+1)
  let c' : ℕ → S × List Γ
    | 0 => x
    | 1 => x
    | i+2 => c (i+1)
  refine ⟨a', c', rfl, ?_⟩
  intro n hn
  match n with
  | 0 => omega
  | 1 =>
    change T.Step x d (c 1)
    rw [ini]
    exact step
  | i+2 => exact run (i+1) (by omega)

theorem Step.forever_iff (step : T.Step x d y) (det : T.Deterministic) :
    T.Forever x ↔ T.Forever y := by
  refine ⟨fun h => ?_, step.prepend⟩
  obtain ⟨a, z, alt, rest⟩ := h.next
  obtain ⟨src, tgt, xs, front, back⟩ := step
  obtain ⟨src', tgt', ys, front', back'⟩ := alt
  obtain ⟨headEq, tailEq⟩ := List.cons.inj (front.symm.trans front')
  have eq := det (src.symm.trans src') headEq
  subst a ys
  have same : y = z := Prod.ext (tgt.trans tgt'.symm) (back.trans back'.symm)
  exact same.symm ▸ rest

/-- A set of configurations closed under some legal next step supports
an infinite execution from each of its members. -/
theorem forever_of_progress (P : S × List Γ → Prop) (hx : P x)
    (progress : ∀ z, P z → ∃ a y, T.Step z a y ∧ P y) : T.Forever x := by
  let V := {z // P z}
  have pack (v : V) : ∃ a, ∃ w : V, T.Step v.val a w.val := by
    obtain ⟨a, y, h, hy⟩ := progress v.val v.property
    exact ⟨a, ⟨y, hy⟩, h⟩
  choose label jump step using pack
  let trace : ℕ → V := Nat.rec ⟨x, hx⟩ (fun _ v => jump v)
  refine ⟨fun n => label (trace (n-1)), fun n => (trace (n-1)).val, rfl, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ i => exact step (trace i)

theorem exists_labeling_iff {initial : Initial D} (det : T.Deterministic)
    (ready : T.Ready initial) :
    (∃ a, T.Labeling initial a) ↔ T.Forever (T.start initial) :=
  exists_congr fun _ => labeling_iff_runs det ready

end Table

/-- Data supplied to the finite initialization of Section 3. The dummy
symbol is used only in the preparatory states, so it need not be fresh. -/
structure Setup (S Γ : Type*) where
  state : S
  word : List Γ
  dummy : Γ
  pad : Γ

namespace Setup

variable {D S Γ : Type*} (p : Setup S Γ)

def width : ℕ := max 8 p.word.length
def growth : ℕ := p.width - 4
def count : ℕ := p.growth + p.width

def padded : List Γ := p.word ++ List.replicate (2 * p.width - p.word.length) p.pad

theorem width_ge : 8 ≤ p.width := Nat.le_max_left _ _

theorem padded_length : p.padded.length = 2 * p.width := by
  have hw : p.word.length ≤ p.width := Nat.le_max_right _ _
  rw [padded, List.length_append, List.length_replicate]
  omega

/-- At the end of the chain the next state belongs to the given machine. -/
def stateAt (i : ℕ) : S ⊕ Fin p.count :=
  if h : i < p.count then .inr ⟨i, h⟩ else .inl p.state

def pairAt (j : ℕ) : Γ × Γ :=
  ((p.padded[2*j]?).getD p.pad, (p.padded[2*j+1]?).getD p.pad)

def writes (i : ℕ) : Γ × Γ :=
  if i < p.growth then (p.dummy, p.dummy) else p.pairAt (i - p.growth)

variable (T : Table D S Γ)

/-- The disjoint sum with a finite chain of preparatory labels and states. -/
def table : Table (D ⊕ Fin p.count) (S ⊕ Fin p.count) Γ where
  source := Sum.elim (fun a => .inl (T.source a)) Sum.inr
  target := Sum.elim (fun a => .inl (T.target a)) (fun i => p.stateAt (i.val+1))
  input := Sum.elim T.input (fun _ => p.dummy)
  output := Sum.elim T.output (fun i => p.writes i.val)

theorem deterministic (det : T.Deterministic) : (p.table T).Deterministic := by
  intro a b hs hi
  cases a <;> cases b <;> simp only [table, Sum.elim_inl, Sum.elim_inr,
    Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at hs hi ⊢
  · exact det hs hi
  · exact hs

theorem count_ge : 4 ≤ p.count := by
  have := p.width_ge
  unfold count
  omega

def initial : Initial (D ⊕ Fin p.count) :=
  let h := p.count_ge
  ⟨.inr ⟨0, by omega⟩, .inr ⟨1, by omega⟩, .inr ⟨2, by omega⟩, .inr ⟨3, by omega⟩⟩

theorem ready : (p.table T).Ready p.initial := by
  have := p.count_ge
  simp [Table.Ready, Table.H, table, initial, stateAt,
    show 1 < p.count by omega, show 2 < p.count by omega, show 3 < p.count by omega]

/-- Each preparatory state consumes one dummy, writes its assigned
pair and advances to the next state of the chain. -/
theorem advance (det : T.Deterministic) (i : ℕ) (hi : i < p.count) (q : List Γ) :
    (p.table T).Forever (p.stateAt i, p.dummy :: q) ↔
    (p.table T).Forever (p.stateAt (i+1), q ++ [(p.writes i).1, (p.writes i).2]) := by
  apply Table.Step.forever_iff (d := .inr ⟨i, hi⟩) _ (p.deterministic T det)
  exact ⟨dite_eq_left hi, rfl, q, rfl, rfl⟩

/-- During the first stage, the number of dummies increases by one per step. -/
theorem grow (det : T.Deterministic) (i : ℕ) (hi : i ≤ p.growth) :
    (p.table T).Forever ((p.table T).start p.initial) ↔
    (p.table T).Forever (p.stateAt i, List.replicate (i+4) p.dummy) := by
  induction i with
  | zero =>
    have h : 0 < p.count := by have := p.count_ge; omega
    simp [Table.start, initial, table, stateAt, h, List.replicate_succ]
  | succ i ih =>
    have lt : i < p.count := by unfold count; omega
    apply (ih (by omega)).trans
    have a := p.advance T det i lt (List.replicate (i+3) p.dummy)
    rw [writes, ite_eq_left (show i < p.growth by omega)] at a
    have r : List.replicate (i + 1 + 4) p.dummy =
        List.replicate (i + 3) p.dummy ++ [p.dummy, p.dummy] :=
      List.replicate_add (i + 3) 2 p.dummy
    rw [r, List.replicate_succ (n := i + 3)]
    exact a

theorem take_pair (j : ℕ) (hj : j < p.width) :
    p.padded.take (2 * (j+1)) = p.padded.take (2*j) ++ [(p.pairAt j).1, (p.pairAt j).2] := by
  have ha : 2*j < p.padded.length := by rw [p.padded_length]; omega
  have hb : 2*j + 1 < p.padded.length := by rw [p.padded_length]; omega
  rw [show 2*(j+1) = 2*j+1+1 by omega, List.take_succ_eq_append_getElem hb,
    List.take_succ_eq_append_getElem ha, List.append_assoc, pairAt,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
  rfl

/-- The original dummies wait ahead of every pair already emitted. -/
def loading (j : ℕ) : List Γ :=
  List.replicate (p.width - j) p.dummy ++ p.padded.take (2*j)

theorem load (det : T.Deterministic) (j : ℕ) (hj : j ≤ p.width) :
    (p.table T).Forever ((p.table T).start p.initial) ↔
    (p.table T).Forever (p.stateAt (p.growth+j), p.loading j) := by
  induction j with
  | zero =>
    have eq : p.growth + 4 = p.width := by
      have := p.width_ge
      unfold growth
      omega
    simpa [loading, eq] using p.grow T det p.growth (Nat.le_refl _)
  | succ j ih =>
    apply (ih (by omega)).trans
    have lt : p.growth + j < p.count := by unfold count; omega
    have a := p.advance T det (p.growth+j) lt
      (List.replicate (p.width - (j+1)) p.dummy ++ p.padded.take (2*j))
    rw [writes, ite_eq_right (by omega), Nat.add_sub_cancel_left, List.append_assoc,
      ← p.take_pair j (by omega)] at a
    unfold loading
    rw [show p.width - j = p.width - (j+1) + 1 by omega, List.replicate_succ,
      List.cons_append, Nat.add_succ]
    exact a

/-- Entering a simulation state leaves precisely the old transition table. -/
theorem simulation (s : S) (q : List Γ) :
    (p.table T).Forever (.inl s, q) ↔ T.Forever (s, q) := by
  constructor
  · intro h
    refine Table.forever_of_progress (fun z => (p.table T).Forever (.inl z.1, z.2)) h ?_
    rintro ⟨state, word⟩ run
    obtain ⟨a, ⟨next, rest⟩, ⟨src, dst, tail, first, last⟩, more⟩ := run.next
    cases a with
    | inr i => cases src
    | inl a =>
      change next = Sum.inl (T.target a) at dst
      subst next
      exact ⟨a, (T.target a, rest), ⟨Sum.inl.inj src, rfl, tail, first, last⟩, more⟩
  · intro h
    refine Table.forever_of_progress
      (fun z => ∃ state, z.1 = Sum.inl state ∧ T.Forever (state, z.2)) ⟨s, rfl, h⟩ ?_
    rintro ⟨state, word⟩ ⟨old, eq, run⟩
    change state = Sum.inl old at eq
    subst state
    obtain ⟨a, ⟨next, rest⟩, ⟨src, dst, tail, first, last⟩, more⟩ := run.next
    exact ⟨.inl a, (.inl next, rest),
      ⟨congrArg Sum.inl src, congrArg Sum.inl dst, tail, first, last⟩, next, rfl, more⟩

/-- The finite chain of Section 3 gives exactly the requested simulated run.
The simulation starts with the original word padded on the right to twice
the width, where the width is the larger of eight and the input length. -/
theorem labeling_iff (det : T.Deterministic) :
    (∃ a, (p.table T).Labeling p.initial a) ↔ T.Forever (p.state, p.padded) := by
  rw [Table.exists_labeling_iff (p.deterministic T det) (p.ready T),
    p.load T det p.width (Nat.le_refl _)]
  have last : p.stateAt (p.growth + p.width) = Sum.inl p.state := by
    simp [stateAt, count]
  have done : p.loading p.width = p.padded := by
    simp [loading, ← p.padded_length]
  rw [last, done, p.simulation]

end Setup
end StrictStability.Queue
