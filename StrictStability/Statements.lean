module

public import StrictStability.Affine
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Complex.Basic

/-! The manuscript's main statements and the implications from a fixed-line simulation.
StrictStability.Main proves the existence assertion 'Realization' below. -/

@[expose] public section
open scoped Matrix.Norms.Operator
open Nat.Partrec (Code)
namespace StrictStability

variable {d m : ℕ}

/-- All complex spectral values have modulus less than one. -/
def Schur (P : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (P.map Complex.ofReal), ‖z‖ < 1

def AllSchur (A : Fin m → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ w : List (Fin m), w ≠ [] → Schur (word A w)

/-- A fixed-order strengthening of Theorem 1.1. The code c runs on zero.
A computable map gives the numerator table and denominator of the output matrices. -/
def MainReduction : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ f : Code → RationalFamily.Data 2 d, Computable f ∧
    ∀ c, let A := RationalFamily.decode (f c)
         (∀ w, ‖word A w‖ ≤ 3) ∧ AllSchur A ∧
         (Halts c → jsr A < 1) ∧ (¬Halts c → jsr A = 1)

namespace Affine
open RationalFamily

/-- The requirements along the whole real interval in Theorem 1.2. -/
def Controlled (ε : ℚ) (X : Data 3 d) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (∀ a i j, (1 - (ε : ℝ)) / d < family X t a i j ∧
              family X t a i j < (1 + (ε : ℝ)) / d) ∧
    jsr (family X t) ≤ 1 ∧ AllSchur (family X t)

/-- The shared output of the folding, graph and encoding constructions. -/
def Realization : Prop :=
  ∀ ε : ℚ, 0 < ε → ε < 1 →
    ∃ d : ℕ, 0 < d ∧ ∃ X : Data 3 d, Controlled ε X ∧ ∃ s : ℕ, 0 < s ∧ Simulates X s

/-- Theorem 1.2 with the conclusion spelled out for dyadic inputs. -/
def FixedLine : Prop :=
  ∀ ε : ℚ, 0 < ε → ε < 1 →
    ∃ d : ℕ, 0 < d ∧ ∃ X : Data 3 d, Controlled ε X ∧
      CEComplete (StableAt X) ∧ ¬ ComputablePred (StableAt X)

theorem fixedLine_of_realization (h : Realization) : FixedLine := by
  intro ε he he'
  obtain ⟨n, hn, X, hc, s, _, hs⟩ := h ε he he'
  let _ : NeZero n := ⟨hn.ne'⟩
  exact ⟨n, hn, X, hc, complete hs, undecidable hs⟩

variable {X : Data 3 d} {s : ℕ}

theorem data_reduction (h : Simulates X s) : Halts ≤₀ Stable (data X) :=
  (reduction h).trans ⟨id, Computable.id, stable_iff_data X⟩

theorem ratio [NeZero d] {ε : ℚ} (hc : Controlled ε X)
    {C : ℕ} (hr : 1 + (ε : ℝ) ≤ C * (1 - (ε : ℝ))) (z : Input) (l : Fin 2) (i j k : Fin d) :
    decode (data X z) l i k ≤ (C : ℝ) * decode (data X z) l j k := by
  have h := (hc _ (interval z).1.le (interval z).2).1
  have hpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [data_correct]
  apply (h l i k).2.le.trans
  apply (div_le_div_of_nonneg_right hr hpos.le).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h l j k).1.le (Nat.cast_nonneg _)

theorem main_of_realization (h : Realization) : MainReduction := by
  obtain ⟨n, hn, X, hc, s, _, hs⟩ := h (1/2) (by norm_num) (by norm_num)
  let _ : NeZero n := ⟨hn.ne'⟩
  let z : Code → Input := fun c => address s (Encodable.encode c)
  refine ⟨n, hn, fun c => data X (z c),
    ((data_primrec X).comp ((address_primrec s).comp Primrec.encode)).to_comp, fun c => ?_⟩
  let A := decode (data X (z c))
  have hj : jsr A ≤ 1 ∧ AllSchur A := by
    unfold A
    rw [data_correct]
    exact (hc _ (interval (z c)).1.le (interval (z c)).2).2
  have he : Halts c ↔ jsr A < 1 := by
    unfold A z
    rw [data_correct, address_spec]
    exact hs c
  refine ⟨?_, hj.2, he.mp, fun hnc => le_antisymm hj.1 (not_lt.mp (mt he.mpr hnc))⟩
  intro w
  cases w with
  | nil =>
    have hI := entrywise_word (decode_nonneg (data X (z c))) []
    obtain ⟨i, hi⟩ := hI.norm_attained
    rw [hi]
    simp [rowsum, Matrix.one_apply]
  | cons a w =>
    have hratio := ratio hc (C := 3) (by norm_num) (z c)
    have hb := word_bound_of_row_ratio A (decode_nonneg _) (by norm_num : (0:ℝ) < (↑(3:ℕ) : ℝ))
      hratio (a :: w) (by simp)
    apply hb.trans
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (jsr_nonneg A) hj.1
      (n := (a :: w).length)) (by norm_num : (0:ℝ) ≤ 3)

variable [NeZero d]

theorem equality_not_re {ε : ℚ} (hc : Controlled ε X) (hs : Simulates X s) :
    ¬ REPred (fun z => jsr (family X (parameter z)) = 1) := by
  apply unit_not_re (data X) (data_primrec X) (data_reduction hs) ?_ ∘
    (fun hu => REPred.of_eq hu fun z => by rw [data_correct])
  intro z
  rw [data_correct]
  exact (hc _ (interval z).1.le (interval z).2).2.1

theorem no_contraction_cutoff (hs : Simulates X s)
    (b : Input → ℕ) (hb : Computable b) :
    ∃ z, StableAt X z ∧ ∀ n ≤ b z, 0 < n → 1 ≤ peak (family X (parameter z)) n := by
  obtain ⟨z, hz, hw⟩ := no_length_bound _ (data_primrec X) (data_reduction hs) b hb
  rw [data_correct] at hw
  exact ⟨z, (stable_iff_data X z).mpr hz, hw⟩

theorem no_gap {ε : ℚ} (hc : Controlled ε X) (he : ε < 1) (he' : 0 < ε)
    (hs : Simulates X s) (q : Input → ℕ) (hq : Computable q) (hp : ∀ z, 0 < q z) :
    ∃ z, StableAt X z ∧ 1 - jsr (family X (parameter z)) < 1 / (q z : ℝ) := by
  have heR : (ε : ℝ) < 1 := by exact_mod_cast he
  have heP : 0 < (ε : ℝ) := by exact_mod_cast he'
  obtain ⟨C, hC⟩ := exists_nat_gt ((1+(ε:ℝ))/(1-(ε:ℝ)))
  have hpos : 0 < (C : ℝ) := lt_trans (div_pos
    (by positivity) (by linarith)) hC
  have hr := (div_lt_iff₀ (by linarith : (0:ℝ) < 1-ε)).mp hC
  obtain ⟨z, hz, hw⟩ := no_gap_bound _ (data_primrec X) (data_reduction hs) C
    (by exact_mod_cast hpos) (ratio hc hr.le) q hq hp
  rw [data_correct] at hw
  exact ⟨z, (stable_iff_data X z).mpr hz, hw⟩

end Affine
end StrictStability
