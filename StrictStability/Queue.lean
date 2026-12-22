module

public import Mathlib.Data.List.Basic

/-!
# One-read, two-write queues and depth constraints

Transition labels are indexed from one. Index zero of a label sequence and of a
configuration sequence is unused. A queue is a list with its front at the head.
No finiteness assumption is needed for the semantic equivalence, which applies
in particular to finite transition tables.
-/

@[expose] public section

namespace StrictStability.Queue

/-- The four labels prescribed at the first four depths. -/
structure Initial (D : Type*) where
  first : D
  second : D
  third : D
  fourth : D

/-- Each label specifies the state change, the symbol removed and the ordered
pair of symbols appended. -/
structure Table (D S Γ : Type*) where
  source : D → S
  target : D → S
  input : D → Γ
  output : D → Γ × Γ

namespace Table

variable {D S Γ : Type*} (T : Table D S Γ)

/-- There is at most one transition for each state and front symbol. -/
def Deterministic : Prop :=
  ∀ {a b : D}, T.source a = T.source b → T.input a = T.input b → a = b

def H (a b : D) : Prop := T.target a = T.source b

def C (a b c : D) : Prop := T.output a = (T.input b, T.input c)

def Ready (d : Initial D) : Prop :=
  T.H d.first d.second ∧ T.H d.second d.third ∧ T.H d.third d.fourth

/-- Exactly the three families of constraints in Section 3 of the paper. -/
structure Labeling (d : Initial D) (a : ℕ → D) : Prop where
  first : a 1 = d.first
  second : a 2 = d.second
  third : a 3 = d.third
  fourth : a 4 = d.fourth
  horizontal : ∀ n : ℕ, 1 ≤ n → T.H (a n) (a (n + 1))
  children : ∀ n : ℕ, 1 ≤ n → T.C (a n) (a (2 * n + 3)) (a (2 * n + 4))

def start (d : Initial D) : S × List Γ :=
  (T.source d.first, [T.input d.first, T.input d.second, T.input d.third, T.input d.fourth])

/-- FIFO dynamics, independent of any numbering of the steps. -/
def Step (x : S × List Γ) (a : D) (y : S × List Γ) : Prop :=
  x.1 = T.source a ∧ y.1 = T.target a ∧
    ∃ rest : List Γ, x.2 = T.input a :: rest ∧
      y.2 = rest ++ [(T.output a).1, (T.output a).2]

def Executes (a : ℕ → D) (c : ℕ → S × List Γ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → T.Step (c n) (a n) (c (n + 1))

def Runs (initial : S × List Γ) (a : ℕ → D) : Prop :=
  ∃ c : ℕ → S × List Γ, c 1 = initial ∧ T.Executes a c

/-- The next `len` inputs, starting with transition `n`. -/
def inputs (a : ℕ → D) (n : ℕ) : ℕ → List Γ
  | 0 => []
  | len + 1 => T.input (a n) :: inputs a (n + 1) len

theorem inputs_snoc (a : ℕ → D) (n len : ℕ) :
    T.inputs a n (len + 1) = T.inputs a n len ++ [T.input (a (n + len))] := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih =>
    change T.input (a n) :: T.inputs a (n + 1) (len + 1) =
      T.input (a n) :: (T.inputs a (n + 1) len ++ [T.input (a (n + (len + 1)))])
    rw [ih, show n + 1 + len = n + (len + 1) by omega]

/-- After removing the front, the two new inputs occupy the child positions. -/
theorem next_inputs (a : ℕ → D) (n : ℕ) :
    T.inputs a (n + 1) (n + 4) = T.inputs a (n + 1) (n + 2) ++
      [T.input (a (2 * n + 3)), T.input (a (2 * n + 4))] := by
  rw [T.inputs_snoc a (n + 1) (n + 3), T.inputs_snoc a (n + 1) (n + 2),
      List.append_assoc, show n + 1 + (n + 3) = 2 * n + 4 by omega,
      show n + 1 + (n + 2) = 2 * n + 3 by omega]
  rfl

/-- The configuration determined by a labeling at step `n`. -/
def pending (a : ℕ → D) (n : ℕ) : S × List Γ :=
  (T.source (a n), T.inputs a n (n + 3))

variable {T} {d : Initial D} {a : ℕ → D} {c : ℕ → S × List Γ}

theorem Labeling.runs (h : T.Labeling d a) : T.Runs (T.start d) a := by
  refine ⟨T.pending a, ?_, ?_⟩
  · change (T.source (a 1), [T.input (a 1), T.input (a 2), T.input (a 3), T.input (a 4)]) = _
    rw [h.first, h.second, h.third, h.fourth]
    rfl
  · intro n hn
    refine ⟨rfl, (h.horizontal n hn).symm, T.inputs a (n + 1) (n + 2), rfl, ?_⟩
    have child := h.children n hn
    unfold C at child
    change T.inputs a (n + 1) (n + 1 + 3) = _
    rw [show n + 1 + 3 = n + 4 by omega, T.next_inputs, child]

theorem Executes.horizontal (h : T.Executes a c) (n : ℕ) (hn : 1 ≤ n) :
    T.H (a n) (a (n + 1)) :=
  (h n hn).2.1.symm.trans (h (n + 1) (by omega)).1

/-- In an infinite execution every prefix currently present in the queue
will actually be read, in order, before any newly appended symbol. -/
theorem Executes.read_prefix (h : T.Executes a c) (n : ℕ) (hn : 1 ≤ n)
    (xs ys : List Γ) (hq : (c n).2 = xs ++ ys) :
    xs = T.inputs a n xs.length := by
  induction xs generalizing n ys with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨rest, front, next⟩ := (h n hn).2.2
    obtain ⟨headEq, restEq⟩ := List.cons.inj (hq.symm.trans front)
    subst rest
    change (c (n + 1)).2 = (xs ++ ys) ++ _ at next
    rw [List.append_assoc] at next
    exact congrArg₂ List.cons headEq (ih (n + 1) (by omega) _ next)

theorem Executes.length (h : T.Executes a c) (hstart : (c 1).2.length = 4)
    (n : ℕ) (hn : 1 ≤ n) : (c n).2.length = n + 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hzero : n = 0
    · subst n
      exact hstart
    obtain ⟨rest, front, next⟩ := (h n (by omega)).2.2
    have len := ih (by omega)
    rw [front, List.length_cons] at len
    rw [next, List.length_append]
    change rest.length + 2 = _
    omega

/-- The queue just before step `n` contains precisely the inputs at
steps `n` through `2*n+2` inclusive. -/
theorem Executes.pending_eq (h : T.Executes a c) (hstart : (c 1).2.length = 4)
    (n : ℕ) (hn : 1 ≤ n) : c n = T.pending a n := by
  have contents := h.read_prefix n hn (c n).2 [] (List.append_nil _).symm
  rw [h.length hstart n hn] at contents
  exact Prod.ext (h n hn).1 contents

theorem Executes.children (h : T.Executes a c) (hstart : (c 1).2.length = 4)
    (n : ℕ) (hn : 1 ≤ n) :
    T.C (a n) (a (2 * n + 3)) (a (2 * n + 4)) := by
  obtain ⟨rest, front, next⟩ := (h n hn).2.2
  rw [h.pending_eq hstart n hn] at front
  have restEq : T.inputs a (n + 1) (n + 2) = rest := (List.cons.inj front).2
  rw [h.pending_eq hstart (n + 1) (by omega), ← restEq] at next
  change T.inputs a (n + 1) (n + 1 + 3) = _ at next
  rw [show n + 1 + 3 = n + 4 by omega, T.next_inputs] at next
  have eq := List.append_cancel_left next
  exact Prod.ext (List.cons.inj eq).1.symm (List.cons.inj (List.cons.inj eq).2).1.symm

theorem Runs.labeling (run : T.Runs (T.start d) a) (det : T.Deterministic)
    (ready : T.Ready d) : T.Labeling d a := by
  obtain ⟨c, ini, h⟩ := run
  have len : (c 1).2.length = 4 := by rw [ini]; rfl
  have inputsEq := h.read_prefix 1 (Nat.le_refl _) (T.start d).2 [] (by rw [ini, List.append_nil])
  change [T.input d.first, T.input d.second, T.input d.third, T.input d.fourth] =
    [T.input (a 1), T.input (a 2), T.input (a 3), T.input (a 4)] at inputsEq
  simp only [List.cons.injEq] at inputsEq
  obtain ⟨i₁, i₂, i₃, i₄, _⟩ := inputsEq
  have fst : a 1 = d.first := det ((h 1 (Nat.le_refl _)).1.symm.trans (congrArg Prod.fst ini)) i₁.symm
  have snd : a 2 = d.second :=
    det ((h.horizontal 1 (Nat.le_refl _)).symm.trans ((congrArg T.target fst).trans ready.1)) i₂.symm
  have third : a 3 = d.third :=
    det ((h.horizontal 2 (by decide)).symm.trans ((congrArg T.target snd).trans ready.2.1)) i₃.symm
  have fourth : a 4 = d.fourth :=
    det ((h.horizontal 3 (by decide)).symm.trans ((congrArg T.target third).trans ready.2.2)) i₄.symm
  exact ⟨fst, snd, third, fourth, h.horizontal, h.children len⟩

theorem labeling_iff_runs (det : T.Deterministic) (ready : T.Ready d) :
    T.Labeling d a ↔ T.Runs (T.start d) a :=
  ⟨Labeling.runs, fun h => h.labeling det ready⟩

end Table
end StrictStability.Queue
