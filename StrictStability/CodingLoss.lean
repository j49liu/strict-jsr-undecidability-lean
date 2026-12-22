module

public import StrictStability.Positive
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-! Growth of words of complete codes and uncovered positions in §6. A token
is a complete code or one uncovered bit. We use traces of the closed walks
and a row comparison in both directions. -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability.Coding

variable {ι d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

/-- A uniform comparison between two rows in each column. -/
structure Ratio (A : ι → Matrix d d ℝ) (C : ℝ) : Prop where
  nonneg : ∀ a, Entrywise (A a)
  one_le : 1 ≤ C
  compare : ∀ a i j k, A a i k ≤ C * A a j k

variable {A : ι → Matrix d d ℝ} {C : ℝ}

theorem Ratio.norm_le_trace (H : Ratio A C) (w : List ι) (hw : w ≠ []) :
    ‖word A w‖ ≤ C * Matrix.trace (word A w) := by
  obtain _ | ⟨a,w⟩ := w
  · contradiction
  obtain ⟨i, hi⟩ := (entrywise_word H.nonneg (a :: w)).norm_attained
  rw [hi, rowsum, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.diag_apply, word_cons, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (H.compare a i j k) (entrywise_word H.nonneg w k j)

omit [Nonempty d] in
theorem trace_bound {P : Matrix d d ℝ} (hp : Entrywise P) :
    Matrix.trace P ≤ Fintype.card d * ‖P‖ := by
  calc
    Matrix.trace P ≤ ∑ _i : d, ‖P‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (Finset.single_le_sum (f := fun j => P i j)
        (fun j _ => hp i j) (Finset.mem_univ i)).trans (hp.rowsum_le i)
    _ = _ := by simp

def token (A : ι → Matrix d d ℝ) (B : Matrix d d ℝ) : Option ι → Matrix d d ℝ
  | none => B
  | some a => A a

def gaps : List (Option ι) → ℕ
  | [] => 0
  | none :: w => gaps w + 1
  | some _ :: w => gaps w

def codes : List (Option ι) → ℕ
  | [] => 0
  | none :: w => codes w
  | some _ :: w => codes w + 1

def cost (h : ℕ) (w : List (Option ι)) := gaps w + h * codes w

variable [Fintype ι] [Nonempty ι]

theorem Ratio.run (H : Ratio A C) (w : List ι) : ‖word A w‖ ≤ C * jsr A ^ w.length := by
  by_cases hw : w = []
  · simpa [hw] using H.one_le
  exact word_bound_of_row_ratio A H.nonneg (zero_lt_one.trans_le H.one_le) H.compare w
    (List.length_pos_iff.mpr hw)

/-- The prefix v collects a run until the next uncovered position. -/
theorem Ratio.run_tokens (H : Ratio A C) {B : Matrix d d ℝ} {α : ℝ} (hB : ‖B‖ ≤ α)
    (w : List (Option ι)) (v : List ι) :
    ‖word A v * word (token A B) w‖ ≤
      C * (α * C) ^ gaps w * jsr A ^ (v.length + codes w) := by
  have hc := zero_le_one.trans H.one_le
  have hr := jsr_nonneg A
  have ha := (norm_nonneg B).trans hB
  induction w generalizing v with
  | nil => simpa [gaps, codes] using H.run v
  | cons a w ih =>
    cases a with
    | some a =>
      simpa [gaps, codes, token, mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using ih (v ++ [a])
    | none =>
      rw [word_cons, token, ← mul_assoc]
      have hw := ih []
      simp only [word_nil, one_mul, List.length_nil, zero_add] at hw
      refine (Matrix.linfty_opNorm_mul _ _).trans ?_
      refine (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul (H.run v) hB (norm_nonneg _) (by positivity))) hw
        (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [gaps, codes, pow_succ, pow_add]
      ring

theorem Ratio.tokens (H : Ratio A C) {B : Matrix d d ℝ} {α : ℝ} (hB : ‖B‖ ≤ α)
    (w : List (Option ι)) :
    ‖word (token A B) w‖ ≤ C * (α * C) ^ gaps w * jsr A ^ codes w := by
  simpa using H.run_tokens hB w []

theorem Ratio.encoded_bound (H : Ratio A C) {B : Matrix d d ℝ} {α : ℝ} (hB : ‖B‖ ≤ α)
    {r : ℝ} {h : ℕ} (hr : 0 ≤ r) (hR : jsr A = r ^ h) (hloss : α * C ≤ r)
    (w : List (Option ι)) :
    ‖word (token A B) w‖ ≤ C * r ^ cost h w := by
  refine (H.tokens hB w).trans ?_
  rw [hR, cost, pow_add, pow_mul, ← mul_assoc]
  have hc := zero_le_one.trans H.one_le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg ((norm_nonneg B).trans hB) hc) hloss _) hc)
    (by positivity)

end StrictStability.Coding
