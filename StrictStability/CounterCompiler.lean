module

public import StrictStability.CounterPrimitive

/-! # Compiling total loops to increment and conditional decrement

A compiled block has an absolute entry and an arbitrary continuation.
The termination bound decreases at each primitive operation, which will
rule out spurious termination during unbounded search. -/

@[expose] public section
namespace StrictStability.Queue.Counter

abbrev Inst := Op ℕ ℕ
abbrev Machine := Program ℕ ℕ

def up (i q : ℕ) : Inst := ⟨i,q,none⟩
def down (i q z : ℕ) : Inst := ⟨i,q,some z⟩

theorem advance_up (i q : ℕ) (v : Store) :
    (up i q).advance v = (q,put v i (v i + 1)) := by
  apply Prod.ext
  · simp [Op.advance,Op.branch,up]
  · funext j
    by_cases h : j = i <;> simp [Op.advance,Op.update,put,up,h]

theorem advance_down {i q z : ℕ} {v : Store} (h : 0 < v i) :
    (down i q z).advance v = (q,put v i (v i - 1)) := by
  apply Prod.ext
  · simp [Op.advance,Op.branch,down,h]
  · funext j
    by_cases e : j = i <;> simp [Op.advance,Op.update,put,down,e]

theorem advance_zero {i q z : ℕ} {v : Store} (h : v i = 0) :
    (down i q z).advance v = (z,v) := by
  apply Prod.ext
  · simp [Op.advance,Op.branch,down,h]
  · funext j
    by_cases e : j = i <;> simp [Op.advance,Op.update,down,e,h]

variable {P : Machine} {q r s : ℕ} {u v w : Store}

inductive Trace (P : Machine) : ℕ → Store → ℕ → Store → Prop where
  | refl (q : ℕ) (v : Store) : Trace P q v q v
  | step {p q s : ℕ} {v w z : Store} {op : Inst} : P p = some op → op.advance v = (q,w) →
      Trace P q w s z → Trace P p v s z

theorem Trace.trans (h : Trace P q u r v) (g : Trace P r v s w) :
    Trace P q u s w := by
  induction h with
  | refl => exact g
  | step a b _ ih => exact .step a b (ih g)

theorem Trace.back (h : Trace P q u r v) (g : Halts P r v) : Halts P q u := by
  induction h with
  | refl => exact g
  | step a b _ ih => exact .step a (by rw [b]; exact ih g)

inductive Fuel (P : Machine) : ℕ → Store → ℕ → Prop where
  | done {q : ℕ} {v : Store} : P q = none → Fuel P q v 0
  | step {p q n : ℕ} {v w : Store} {op : Inst} : P p = some op → op.advance v = (q,w) →
      Fuel P q w n → Fuel P p v (n+1)

theorem fuel_of_halts (h : Halts P q u) : ∃ n, Fuel P q u n := by
  induction h with
  | done a => exact ⟨0,.done a⟩
  | step a _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,.step a rfl h⟩

theorem Fuel.next {n : ℕ} (h : Fuel P q u n) {op : Inst}
    (hp : P q = some op) (he : op.advance u = (r,v)) :
    ∃ m < n, Fuel P r v m := by
  cases h with
  | done a => rw [hp] at a; contradiction
  | @step _ _ k _ _ op' a b c =>
    obtain rfl := Option.some.inj (a.symm.trans hp)
    cases b.symm.trans he
    exact ⟨k,by omega,c⟩

theorem Trace.forward (h : Trace P q u r v) {n : ℕ} (g : Fuel P q u n) :
    ∃ m ≤ n, Fuel P r v m := by
  induction h generalizing n with
  | refl => exact ⟨n,le_rfl,g⟩
  | step a b _ ih =>
    obtain ⟨k,hk,hk'⟩ := g.next a b
    obtain ⟨m,hm,hm'⟩ := ih hk'
    exact ⟨m,by omega,hm'⟩

/-- The code at q starts with the given list of instructions. -/
def At (P : Machine) (q : ℕ) (l : List Inst) : Prop :=
  ∀ i, ∀ h : i < l.length, P (q+i) = some (l[i]'h)

theorem At.head {op : Inst} {l : List Inst} (h : At P q (op :: l)) : P q = some op :=
  h 0 (by simp)

theorem At.tail {op : Inst} {l : List Inst} (h : At P q (op :: l)) : At P (q+1) l := by
  intro j hj
  rw [show q+1+j = q+(j+1) by omega]
  exact h (j+1) (by simpa)

theorem At.append {a b : List Inst} (h : At P q (a ++ b)) :
    At P q a ∧ At P (q+a.length) b := by
  constructor
  · intro j hj
    rw [h j (by simp; omega),List.getElem_append_left hj]
  · intro j hj
    rw [Nat.add_assoc,h _ (by simp [hj]),List.getElem_append_right (by omega)]
    simp

namespace Cmd

def width : Cmd → ℕ
  | skip => 2
  | inc _ => 1
  | seq a b => a.width + b.width
  | loop _ a => a.width + 1

/-- A skip uses a balanced increment and decrement, hence every block
has an entry even when the loop body is empty. -/
def compile : Cmd → ℕ → ℕ → List Inst
  | skip, p, q => [up 0 (p+1),down 0 q q]
  | inc i, _, q => [up i q]
  | seq a b, p, q => a.compile p (p+a.width) ++ b.compile (p+a.width) q
  | loop i a, p, q => down i (p+1) q :: a.compile (p+1) p

@[simp] theorem length_compile (a : Cmd) (p q : ℕ) : (a.compile p q).length = a.width := by
  induction a generalizing p q <;> simp [compile,width, *]

end Cmd

theorem Exec.compiled {c : Cmd} (e : Exec c u v) (h : At P q (c.compile q r)) :
    Trace P q u r v := by
  induction e generalizing q r with
  | skip x =>
    rw [Cmd.compile] at h
    refine .step h.head (advance_up _ _ _) (.step h.tail.head (advance_down (by simp)) ?_)
    have eq : put (put x 0 (x 0 + 1)) 0 (put x 0 (x 0 + 1) 0 - 1) = x := by
      funext j
      by_cases hj : j = 0 <;> simp [hj]
    rw [eq]
    exact .refl _ _
  | inc =>
    rw [Cmd.compile] at h
    exact .step h.head (advance_up _ _ _) (.refl _ _)
  | seq _ _ ih ih' =>
    rw [Cmd.compile] at h
    obtain ⟨a,b⟩ := h.append
    rw [Cmd.length_compile] at b
    exact (ih a).trans (ih' b)
  | done he =>
    rw [Cmd.compile] at h
    exact .step h.head (advance_zero he) (.refl _ _)
  | step hp _ _ ih ih' =>
    have h' := ih' h
    rw [Cmd.compile] at h
    exact .step h.head (advance_down hp) ((ih h.tail).trans h')

end StrictStability.Queue.Counter
