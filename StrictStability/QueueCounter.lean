module

public import StrictStability.QueueInitialization
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option

/-!
# Simulating counter instructions by finite queue tables

There is one tally symbol for each register, one delimiter and one padding
symbol. Since a scan counts occurrences, their order is immaterial. This
allows an increment to insert its tally immediately before the delimiter.
-/

@[expose] public section
namespace StrictStability.Queue

namespace Table

variable {D S Γ : Type*} (T : Table D S Γ)

/-- A nonempty finite path of legal queue transitions. -/
inductive Path : S × List Γ → S × List Γ → Prop where
  | single {x y a} : T.Step x a y → Path x y
  | more {x y z a} : T.Step x a y → Path y z → Path x z

variable {T} {x y : S × List Γ}

theorem Path.forever_iff (p : T.Path x y) (det : T.Deterministic) :
    T.Forever x ↔ T.Forever y := by
  induction p with
  | single h => exact h.forever_iff det
  | more h _ ih => exact (h.forever_iff det).trans ih

theorem forever_of_paths (P : S × List Γ → Prop) (hx : P x)
    (progress : ∀ z, P z → ∃ y, T.Path z y ∧ P y) : T.Forever x := by
  let R := fun z => ∃ y, T.Path z y ∧ P y
  apply forever_of_progress R (progress x hx)
  rintro z ⟨y, path, hy⟩
  cases path with
  | single h => exact ⟨_, _, h, progress _ hy⟩
  | more h p => exact ⟨_, _, h, _, p, hy⟩

end Table

namespace Counter

/-- A missing zero branch denotes increment. With a zero branch this is a
test and decrement, with `next` used on the nonzero branch. -/
structure Op (S I : Type*) where
  index : I
  next : S
  zero : Option S

variable {S I : Type*} [DecidableEq I]

abbrev Program (S I : Type*) := S → Option (Op S I)

/-- None is padding, some none is the delimiter. -/
abbrev Letter (I : Type*) := Option (Option I)
def stop : Letter I := some none
def tally (i : I) : Letter I := some (some i)
def counts (xs : List (Letter I)) (i : I) : ℕ := xs.count (tally i)

def Op.branch (op : Op S I) (found : Bool) : S :=
  if found then op.next else op.zero.getD op.next

def Op.update (op : Op S I) (v : I → ℕ) (i : I) : ℕ :=
  if i = op.index then
    if op.zero.isSome then v i - 1 else v i + 1
  else v i

def Op.advance (op : Op S I) (v : I → ℕ) : S × (I → ℕ) :=
  (op.branch (decide (0 < v op.index)), op.update v)

def Runs (P : Program S I) (q : S) (v : I → ℕ) : Prop :=
  ∃ c : ℕ → S × (I → ℕ), c 0 = (q,v) ∧
    ∀ n, ∃ op, P (c n).1 = some op ∧ c (n+1) = op.advance (c n).2

def Op.hit (op : Op S I) (flag : Bool) (x : Letter I) : Prop :=
  flag = false ∧ op.zero.isSome = true ∧ x = tally op.index

instance (op : Op S I) (flag : Bool) (x : Letter I) : Decidable (op.hit flag x) := by
  unfold Op.hit
  infer_instance

def Op.finish (op : Op S I) : Letter I × Letter I :=
  if op.zero.isSome then (stop, none) else (tally op.index, stop)

def Op.write (op : Op S I) (flag : Bool) (x : Letter I) : Letter I × Letter I :=
  if x = stop then op.finish else (if op.hit flag x then none else x, none)

def Op.control (op : Op S I) (q : S) (flag : Bool) (x : Letter I) : S × Bool :=
  if x = stop then (op.branch flag, false) else
    (q, if op.hit flag x then true else flag)

abbrev Label (P : Program S I) := {q : S // (P q).isSome} × Bool × Letter I

def table (P : Program S I) : Table (Label P) (S × Bool) (Letter I) where
  source a := (a.1.val, a.2.1)
  target a := ((P a.1.val).get a.1.property).control a.1.val a.2.1 a.2.2
  input a := a.2.2
  output a := ((P a.1.val).get a.1.property).write a.2.1 a.2.2

variable {P : Program S I} {q : S} {op : Op S I}

theorem deterministic (P : Program S I) : (table P).Deterministic := by
  intro a b hs hi
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hs)) (Prod.ext (congrArg Prod.snd hs) hi)

theorem tick (h : P q = some op) (flag : Bool) (x : Letter I) (rest : List (Letter I)) :
    ∃ a, (table P).Step ((q,flag), x :: rest) a
      (op.control q flag x, rest ++ [(op.write flag x).1, (op.write flag x).2]) := by
  have active : (P q).isSome = true := by simp [h]
  have get : (P q).get active = op := Option.some.inj ((Option.some_get active).trans h)
  refine ⟨(⟨q,active⟩, flag, x), rfl, ?_, rest, rfl, ?_⟩
  · exact congrArg (fun u : Op S I => u.control q flag x) get.symm
  · change rest ++ _ = rest ++ [((P q).get active |>.write flag x).1,
      ((P q).get active |>.write flag x).2]
    rw [get]

def Valid (xs : List (Letter I)) : Prop :=
  ∃ ys k, stop ∉ ys ∧ xs = ys ++ stop :: List.replicate k none

/-- Tokens are copied except that the first matching tally can be suppressed. -/
theorem scan (h : P q = some op) (xs : List (Letter I)) (clean : stop ∉ xs)
    (flag : Bool) (k : ℕ) (acc : List (Letter I)) (hacc : stop ∉ acc) :
    ∃ (found : Bool) (out : List (Letter I)),
      stop ∉ out ∧
      (found = true ↔ flag = true ∨ (op.zero.isSome = true ∧ 0 < counts xs op.index)) ∧
      (∀ i, counts out i = counts acc i +
        (counts xs i - if flag = false ∧ op.zero.isSome = true ∧ i = op.index then 1 else 0)) ∧
      (table P).Path ((q,flag), xs ++ stop :: (List.replicate k none ++ acc))
        ((op.branch found,false), List.replicate k none ++ out ++
          [op.finish.1,op.finish.2]) := by
  induction xs generalizing flag acc with
  | nil =>
    obtain ⟨a, step⟩ := tick h flag stop (List.replicate k none ++ acc)
    simp only [Op.control, Op.write, ite_true] at step
    refine ⟨flag, acc, hacc, ?_, ?_, .single step⟩
    · simp [counts]
    · simp [counts]
  | cons x xs ih =>
    have ne : stop ≠ x := fun eq => clean (List.mem_cons.mpr (.inl eq))
    have tail : stop ∉ xs := fun hx => clean (List.mem_cons.mpr (.inr hx))
    obtain ⟨a, step⟩ := tick h flag x (xs ++ stop :: (List.replicate k none ++ acc))
    simp only [Op.control, Op.write, ite_eq_right (Ne.symm ne), List.append_assoc,
      List.cons_append] at step
    let x' := if op.hit flag x then none else x
    let flag' := if op.hit flag x then true else flag
    have hnew : stop ∉ acc ++ [x', none] := by
      have hne : stop ≠ (none : Letter I) := by simp [stop]
      simp [hacc, x', hne]
      split <;> assumption
    obtain ⟨found, out, hout, foundEq, outEq, path⟩ := ih tail flag' (acc ++ [x', none]) hnew
    refine ⟨found, out, hout, ?_, ?_, .more step path⟩
    · rw [foundEq]
      simp only [flag', Op.hit, counts, List.count_cons, beq_iff_eq]
      by_cases he : x = tally op.index <;> cases flag <;> by_cases hz : op.zero.isSome = true <;>
        simp [hz, he]
    · intro i
      rw [outEq]
      have nilNe : (none : Letter I) ≠ tally i := by simp [tally]
      simp only [counts, List.count_append, List.count_cons, beq_iff_eq, List.count_nil,
        ite_eq_right nilNe]
      by_cases he : op.hit flag x
      · simp only [x', flag', ite_eq_left he, ite_eq_right nilNe]
        obtain ⟨hf, hz, rfl⟩ := he
        by_cases eq : i = op.index
        · subst i
          simp [hf, hz]
        · have ne' : tally op.index ≠ tally i := by simp [tally, Ne.symm eq]
          simp [eq, ne']
      · simp only [x', flag', ite_eq_right he]
        by_cases eq : flag = false ∧ op.zero.isSome = true ∧ i = op.index
        · have hx : x ≠ tally i :=
            fun hx => he ⟨eq.1, eq.2.1, eq.2.2 ▸ hx⟩
          simp only [ite_eq_right hx, Nat.add_zero]
        · simp only [ite_eq_right eq]
          omega

/-- One full scan, including the delimiter, executes one instruction. -/
theorem instruction (h : P q = some op) {xs : List (Letter I)} (valid : Valid xs) :
    ∃ ys, Valid ys ∧ counts ys = op.update (counts xs) ∧
      (table P).Path ((q,false), xs) (((op.advance (counts xs)).1,false), ys) := by
  obtain ⟨input, k, clean, rfl⟩ := valid
  obtain ⟨found, out, hout, foundEq, outEq, path⟩ :=
    scan h input clean false k [] (by simp)
  rw [List.append_nil] at path
  have cnt : counts (input ++ stop :: List.replicate k none) = counts input := by
    funext i
    simp [counts, List.count_append, List.count_replicate, stop, tally]
  have branch : op.branch found = (op.advance (counts input)).1 := by
    simp only [Op.advance, Op.branch, decide_eq_true_eq, foundEq, Bool.false_eq_true,
      false_or]
    cases hz : op.zero <;> simp
  rw [cnt, ← branch]
  refine ⟨_, ?_, ?_, path⟩
  · have pre : stop ∉ List.replicate k none ++ out := by
      have empty : stop ≠ (none : Letter I) := by simp [stop]
      simp [List.mem_replicate, empty, hout]
    unfold Op.finish
    split
    · exact ⟨_, 1, pre, rfl⟩
    · refine ⟨List.replicate k none ++ out ++ [tally op.index], 0, ?_, ?_⟩
      · rw [List.mem_append, List.mem_singleton]
        exact fun h => h.elim pre (by simp [stop, tally])
      · simp [List.append_assoc]
  · funext i
    have countsOut := outEq i
    simp [counts] at countsOut
    simp only [counts, List.count_append, List.count_cons, List.count_replicate,
      List.count_nil, countsOut, Op.update, Op.finish]
    by_cases eq : i = op.index
    · subst i
      by_cases dec : op.zero.isSome = true <;> simp [dec, tally, stop]
    · by_cases dec : op.zero.isSome = true <;> simp [dec, tally, stop, eq, Ne.symm eq]

theorem no_step (h : P q = none) (xs : List (Letter I)) :
    ¬ (table P).Forever ((q,false), xs) := by
  intro forever
  obtain ⟨⟨⟨s, hs⟩, flag, x⟩, _, ⟨eq, _⟩, _⟩ := forever.next
  have same : q = s := congrArg Prod.fst eq
  subst s
  simp [h] at hs

theorem runs_of_forever {xs : List (Letter I)} (valid : Valid xs)
    (forever : (table P).Forever ((q,false), xs)) : Runs P q (counts xs) := by
  let V := {c : S × List (Letter I) // Valid c.2 ∧ (table P).Forever ((c.1,false), c.2)}
  have progress (v : V) : ∃ op, P v.val.1 = some op ∧
      ∃ w : V, (w.val.1, counts w.val.2) = op.advance (counts v.val.2) := by
    cases h : P v.val.1 with
    | none => exact (no_step h v.val.2 v.property.2).elim
    | some op =>
      obtain ⟨ys, hy, cnt, path⟩ := instruction h v.property.1
      have next := (path.forever_iff (deterministic P)).mp v.property.2
      exact ⟨op, rfl, ⟨(_,ys), hy, next⟩, Prod.ext rfl cnt⟩
  choose ops prog using progress
  choose jump eq using fun v => (prog v).2
  let trace : ℕ → V := Nat.rec ⟨(q,xs), valid, forever⟩ (fun _ v => jump v)
  exact ⟨fun n => ((trace n).val.1, counts (trace n).val.2), rfl,
    fun n => ⟨ops (trace n), (prog (trace n)).1, eq (trace n)⟩⟩

theorem forever_of_runs {xs : List (Letter I)} (valid : Valid xs)
    (runs : Runs P q (counts xs)) : (table P).Forever ((q,false), xs) := by
  obtain ⟨c, ini, steps⟩ := runs
  let R (z : (S × Bool) × List (Letter I)) :=
    Valid z.2 ∧ z.1.2 = false ∧ ∃ n, c n = (z.1.1, counts z.2)
  apply Table.forever_of_paths R ⟨valid, rfl, 0, ini⟩
  rintro ⟨⟨state, flag⟩, word⟩ ⟨ok, flagEq, n, eq⟩
  change flag = false at flagEq
  subst flag
  obtain ⟨op, h, advance⟩ := steps n
  rw [eq] at h advance
  obtain ⟨ys, hy, cnt, path⟩ := instruction h ok
  exact ⟨_, path, hy, rfl, n+1, advance.trans (Prod.ext rfl cnt.symm)⟩

/-- Termination means reaching a state with no instruction after finitely
many transitions. -/
inductive Halts (P : Program S I) : S → (I → ℕ) → Prop where
  | done {state v} : P state = none → Halts P state v
  | step {state v inst} : P state = some inst →
      Halts P (inst.advance v).1 (inst.advance v).2 → Halts P state v

theorem runs_iff_not_halts (P : Program S I) (q : S) (v : I → ℕ) :
    Runs P q v ↔ ¬ Halts P q v := by
  constructor
  · intro run halt
    induction halt with
    | done h =>
      obtain ⟨c, ini, steps⟩ := run
      obtain ⟨inst, present, _⟩ := steps 0
      rw [ini] at present
      cases h.symm.trans present
    | step h _ ih =>
      obtain ⟨c, ini, steps⟩ := run
      obtain ⟨inst, present, next⟩ := steps 0
      rw [ini] at present next
      have same := Option.some.inj (present.symm.trans h)
      subst inst
      exact ih ⟨fun n => c (n+1), next, fun n => steps (n+1)⟩
  · intro infinite
    let V := {c : S × (I → ℕ) // ¬ Halts P c.1 c.2}
    have advance (z : V) : ∃ inst, P z.val.1 = some inst ∧
        ∃ w : V, w.val = inst.advance z.val.2 := by
      cases h : P z.val.1 with
      | none => exact (z.property (.done h)).elim
      | some inst =>
        exact ⟨inst, rfl, ⟨inst.advance z.val.2, fun halt => z.property (.step h halt)⟩, rfl⟩
    choose act transition using advance
    choose jump next using fun z => (transition z).2
    let trace : ℕ → V := Nat.rec ⟨(q,v), infinite⟩ (fun _ z => jump z)
    exact ⟨fun n => (trace n).val, rfl, fun n =>
      ⟨act (trace n), (transition (trace n)).1, next (trace n)⟩⟩

/-- Input lists represent a vector of natural numbers by multiplicities. -/
def setup (q : S) (xs : List I) : Setup (S × Bool) (Letter I) :=
  ⟨(q,false), xs.map tally ++ [stop], none, none⟩

omit [DecidableEq I] in
theorem valid_input (q : S) (xs : List I) : Valid (setup q xs).padded := by
  refine ⟨xs.map tally, 2*(setup q xs).width - (setup q xs).word.length, ?_, ?_⟩
  · simp [stop, tally]
  · rw [Setup.padded, show (setup q xs).word = xs.map tally ++ [stop] by rfl, List.append_assoc]
    rfl

theorem counts_input (q : S) (xs : List I) :
    counts (setup q xs).padded = fun i => xs.count i := by
  funext i
  have h : counts (xs.map tally) i = xs.count i := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [counts, List.map_cons, List.count_cons, beq_iff_eq] at *
      simpa [tally] using ih
  simp [setup, Setup.padded, counts, List.count_append, List.count_replicate,
    stop, tally] at h ⊢
  exact h

abbrev Alphabet (P : Program S I) (q : S) (xs : List I) :=
  Label P ⊕ Fin (setup q xs).count

def system (P : Program S I) (q : S) (xs : List I) :=
  (setup q xs).table (table P)

omit [DecidableEq I] in
theorem finite_alphabet [Fintype S] [Fintype I] (P : Program S I) (q : S) (xs : List I) :
    Finite (Alphabet P q xs) := by
  unfold Alphabet Label Letter
  infer_instance

theorem ready (P : Program S I) (q : S) (xs : List I) :
    (system P q xs).Ready (setup q xs).initial :=
  (setup q xs).ready (table P)

/-- For a program with finite states and registers the data in the left
side are finite. The queue table and the four labels are explicit. -/
theorem labeling_iff_not_halts (P : Program S I) (q : S) (xs : List I) :
    (∃ a, (system P q xs).Labeling (setup q xs).initial a) ↔
    ¬ Halts P q (fun i => xs.count i) := by
  rw [system, Setup.labeling_iff _ _ (deterministic P), ← runs_iff_not_halts,
    ← counts_input q xs]
  exact ⟨runs_of_forever (valid_input q xs), forever_of_runs (valid_input q xs)⟩

/-- Convert a vector of register values to the corresponding tally input. -/
def encode {k : ℕ} (v : Fin k → ℕ) : List (Fin k) :=
  (List.finRange k).flatMap (fun i => List.replicate (v i) i)

theorem count_block (v : I → ℕ) (i : I) (keys : List I) (distinct : keys.Nodup) :
    (keys.flatMap fun j => List.replicate (v j) j).count i =
      if i ∈ keys then v i else 0 := by
  induction keys with
  | nil => simp
  | cons a keys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons, List.count_append, ih rest, List.count_replicate]
    by_cases same : a = i
    · subst a
      simp [fresh]
    · simp [beq_iff_eq, same, Ne.symm same]

theorem count_encode {k : ℕ} (v : Fin k → ℕ) :
    (fun i => (encode v).count i) = v := by
  funext i
  rw [encode, count_block v i _ (List.nodup_finRange k), ite_eq_left (List.mem_finRange i)]

/-- The counter-machine version of the queue lemma for arbitrary initial
values. The alphabet and the relations are obtained from finite data. -/
theorem reduction {k : ℕ} [Fintype S] (P : Program S (Fin k)) (q : S) (v : Fin k → ℕ) :
    Finite (Alphabet P q (encode v)) ∧
    (system P q (encode v)).Ready (setup q (encode v)).initial ∧
    ((∃ a, (system P q (encode v)).Labeling (setup q (encode v)).initial a) ↔
      ¬ Halts P q v) := by
  refine ⟨finite_alphabet P q _, ready P q _, ?_⟩
  rw [labeling_iff_not_halts, count_encode]

end Counter
end StrictStability.Queue
