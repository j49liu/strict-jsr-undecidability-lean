module

public import StrictStability.Positive
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-! An effective search for a contracting length. A family is encoded by a table
of natural numerators and one common positive denominator. All the finite tests
operate in ℕ. Their correctness is proved for the actual real matrix products. -/

@[expose] public section
open scoped Matrix.Norms.Operator
namespace StrictStability

namespace Recursion

theorem pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

variable {α : Type} [Primcodable α]

theorem sum {ι : Type} (s : Finset ι) (f : α → ι → ℕ) (h : ∀ i, Primrec fun x => f x i) :
    Primrec fun x => ∑ i ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Primrec.const (α := α) (0 : ℕ))
  | @insert a s ha ih => simpa [Finset.sum_insert ha] using Primrec.nat_add.comp (h a) ih

theorem tabulate {d : ℕ} {β : Type} [Primcodable β] {f : α → Fin d → β}
    (h : ∀ i, Primrec fun x => f x i) : Primrec f :=
  Primrec.fin_curry.mpr (((Primrec.fin_curry₁ (f := Function.swap f)).mpr h).swap)

set_option backward.isDefEq.respectTransparency.types false in
theorem re_exists {p : α → ℕ → Prop} (hp : PrimrecRel p) : REPred fun x => ∃ n, p x n := by
  classical
  have hc : ComputablePred (fun z : α × ℕ => p z.1 z.2) := PrimrecPred.computablePred hp
  have h : Partrec (fun x => Nat.rfind fun n => Part.some (decide (p x n))) :=
    Partrec.rfind hc.decide.partrec
  exact h.dom_re.of_eq fun x => by simp

end Recursion

namespace RationalFamily
variable {m d : ℕ}

/-- The alphabet is Fin m. The final natural stores the common denominator minus one. -/
abbrev Table (m d : ℕ) := Fin m → Fin d → Fin d → ℕ
abbrev Data (m d : ℕ) := Table m d × ℕ

def denom (x : Data m d) := x.2 + 1

noncomputable def decode (x : Data m d) (a : Fin m) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (x.1 a i j : ℝ) / denom x

theorem decode_nonneg (x : Data m d) (a : Fin m) : Entrywise (decode x a) := by
  intro i j
  change 0 ≤ (x.1 a i j : ℝ) / denom x
  positivity

/-- Numerators of the row sums, evaluated from right to left. -/
def act (T : Table m d) (w : List (Fin m)) : Fin d → ℕ :=
  w.foldr (fun a v i => ∑ j, T a i j * v j) (fun _ => 1)

theorem act_spec (x : Data m d) (w : List (Fin m)) (i : Fin d) :
    rowsum (word (decode x) w) i = (act x.1 w i : ℝ) / (denom x : ℝ) ^ w.length := by
  induction w generalizing i with
  | nil => simp [act, rowsum, Matrix.one_apply]
  | cons a w ih =>
    rw [word_cons, rowsum_mul]
    change (∑ j, ((x.1 a i j : ℝ) / denom x) * rowsum (word (decode x) w) j) =
      (↑(∑ j, x.1 a i j * act x.1 w j) : ℝ) / (denom x : ℝ) ^ (w.length + 1)
    simp only [ih, Nat.cast_sum, Nat.cast_mul, div_mul_div_comm, pow_succ', Finset.sum_div]

/-- Enumeration by length is independent of the matrices. -/
def words (m : ℕ) : ℕ → List (List (Fin m)) :=
  Nat.rec [[]] fun _ l => (List.finRange m).flatMap fun a => l.map (a :: ·)

theorem mem_words (w : List (Fin m)) (n : ℕ) : w ∈ words m n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    change w ∈ (List.finRange m).flatMap (fun a => (words m n).map (a :: ·)) ↔ _
    cases w <;> simp [ih]

def passes (w : List (Fin m)) (x : Data m d) : Prop :=
  ∀ i, act x.1 w i < denom x ^ w.length

def test (x : Data m d) (n : ℕ) : Prop := 0 < n ∧ ∀ w ∈ words m n, passes w x

theorem passes_iff [NeZero d] (w : List (Fin m)) (x : Data m d) :
    passes w x ↔ ‖word (decode x) w‖ < 1 := by
  rw [(entrywise_word (decode_nonneg x) w).norm_lt_iff]
  refine forall_congr' fun i => ?_
  have h : (0 : ℝ) < denom x := by unfold denom; positivity
  rw [act_spec, div_lt_iff₀ (pow_pos h _), one_mul]
  norm_cast

theorem test_iff [NeZero d] [NeZero m] (x : Data m d) (n : ℕ) :
    test x n ↔ 0 < n ∧ peak (decode x) n < 1 := by
  simp only [test, peak_lt_iff, mem_words, passes_iff]

theorem stable_iff [NeZero d] [NeZero m] (x : Data m d) :
    jsr (decode x) < 1 ↔ ∃ n, test x n := by
  simp only [jsr_lt_iff _ zero_lt_one, one_pow, test_iff]

section Effectivity
open Primrec

theorem words_primrec (m : ℕ) : Primrec (words m) := by
  apply nat_rec₁
  apply Primrec₂.mk
  apply list_flatMap (const (List.finRange m))
  apply Primrec₂.mk
  apply list_map (snd.comp fst)
  exact (list_cons.comp (snd.comp fst) snd).to₂

theorem act_primrec : Primrec₂ (act (m := m) (d := d)) := by
  let step := fun (z : Table m d × List (Fin m)) (b : Fin m × (Fin d → ℕ)) (i : Fin d) =>
    ∑ j, z.1 b.1 i j * b.2 j
  have hs : Primrec₂ step := by
    apply Primrec₂.mk
    apply Recursion.tabulate
    intro i
    apply Recursion.sum
    intro j
    exact nat_mul.comp
      (fin_app.comp (fin_app.comp (fin_app.comp (fst.comp fst) (fst.comp snd)) (const i)) (const j))
      (fin_app.comp (snd.comp snd) (const j))
  exact (list_foldr snd (const (fun _ : Fin d => (1 : ℕ))) hs).to₂

theorem passes_primrec : PrimrecRel (passes (m := m) (d := d)) := by
  have hi : PrimrecRel (fun (i : Fin d) (z : List (Fin m) × Data m d) =>
      act z.2.1 z.1 i < denom z.2 ^ z.1.length) :=
    nat_lt.comp (fin_app.comp (act_primrec.comp (fst.comp (snd.comp snd)) (fst.comp snd)) fst)
      (Recursion.pow.comp (nat_add.comp (snd.comp (snd.comp snd)) (const 1))
        (list_length.comp (fst.comp snd)))
  exact (hi.forall_mem_list.comp (const (List.finRange d)) Primrec.id).of_eq
    fun x => by simp [passes]

theorem test_primrec : PrimrecRel (test (m := m) (d := d)) :=
  (nat_lt.comp (const 0) snd).and
    (passes_primrec.forall_mem_list.comp ((words_primrec m).comp snd) fst)

theorem stability_re [NeZero m] [NeZero d] :
    REPred (fun x : Data m d => jsr (decode x) < 1) :=
  (Recursion.re_exists test_primrec).of_eq fun x => (stable_iff x).symm

end Effectivity
end RationalFamily
end StrictStability
