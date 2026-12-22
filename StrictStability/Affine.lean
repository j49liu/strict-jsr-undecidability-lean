module

public import StrictStability.Decision
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The input to the fixed positive pair. All decoded parameters are positive
dyadics at most one. Redundant encodings allow total primitive recursive functions.
StrictStability.Main proves the halting equivalence for the constructed family. -/

@[expose] public section
namespace StrictStability.Affine
open RationalFamily
open Nat.Partrec (Code)

variable {d : ℕ}
abbrev Input := ℕ × ℕ

def num (z : Input) : ℕ := min (z.1+1) (2^z.2)
def den (z : Input) : ℕ := 2^z.2
noncomputable def parameter (z : Input) : ℝ := (num z : ℝ) / den z

theorem num_le (z : Input) : num z ≤ den z := min_le_right _ _

theorem interval (z : Input) : 0 < parameter z ∧ parameter z ≤ 1 := by
  have h : (0 : ℝ) < den z := by unfold den; positivity
  unfold parameter
  constructor
  · unfold num; positivity
  · exact (div_le_one h).mpr (by exact_mod_cast num_le z)

theorem parameter_surj (n k : ℕ) (hn : 0 < n) (hk : n ≤ 2^k) :
    parameter (n-1,k) = (n : ℝ) / 2^k := by
  simp [parameter, num, den, Nat.sub_add_cancel hn, min_eq_left hk]

/-- The numerator table stores X₀, X₁ and X₂ in this order, with one common denominator. -/
noncomputable def family (X : Data 3 d) (t : ℝ) (a : Fin 2) : Matrix (Fin d) (Fin d) ℝ :=
  if a = 0 then decode X 0 else (1-t) • decode X 1 + t • decode X 2

def data (X : Data 3 d) (z : Input) : Data 2 d :=
  (fun a i j => if a = 0 then den z * X.1 0 i j else
    (den z - num z) * X.1 1 i j + num z * X.1 2 i j,
    den z * denom X - 1)

theorem data_correct (X : Data 3 d) (z : Input) :
    decode (data X z) = family X (parameter z) := by
  have hz : 0 < den z := by unfold den; positivity
  have hx : 0 < denom X := Nat.succ_pos _
  have hden : denom (data X z) = den z * denom X := Nat.sub_add_cancel (Nat.mul_pos hz hx)
  funext a
  ext i j
  change ((data X z).1 a i j : ℝ) / denom (data X z) = _
  rw [hden, Nat.cast_mul]
  have hz' : (den z : ℝ) ≠ 0 := by positivity
  have hx' : (denom X : ℝ) ≠ 0 := by positivity
  by_cases ha : a = 0
  · simp only [family, ha, ite_true, data, Nat.cast_mul]
    change _ = (X.1 0 i j : ℝ) / denom X
    field_simp
  · simp only [data, family, ite_eq_right ha, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (num_le z),
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change _ = (1 - parameter z) * ((X.1 1 i j : ℝ) / denom X) +
      parameter z * ((X.1 2 i j : ℝ) / denom X)
    unfold parameter
    field_simp

theorem data_primrec (X : Data 3 d) : Primrec (data X) := by
  open Primrec in
    have hd : Primrec den := Recursion.pow.comp (const 2) snd
    have hn : Primrec num := nat_min.comp (nat_add.comp fst (const 1)) hd
    apply Primrec.pair _ (nat_sub.comp (nat_mul.comp hd (const (denom X))) (const 1))
    apply Recursion.tabulate
    intro a
    apply Recursion.tabulate
    intro i
    apply Recursion.tabulate
    intro j
    by_cases ha : a = 0
    · simp only [ite_eq_left ha]
      exact nat_mul.comp hd (const _)
    · simp only [ite_eq_right ha]
      exact nat_add.comp (nat_mul.comp (nat_sub.comp hd hn) (const _)) (nat_mul.comp hn (const _))

def spacing (e : ℕ) : ℕ := 2^(2*(e+8)-1)
def address (s e : ℕ) : Input := (0, (2*s)*spacing e)

theorem address_primrec (s : ℕ) : Primrec (address s) := by
  open Primrec in
    exact pair (const 0) (nat_mul.comp (const (2*s)) (Recursion.pow.comp (const 2)
      (nat_sub.comp (nat_mul.comp (const 2) (nat_add.comp Primrec.id (const 8))) (const 1))))

theorem address_spec (s e : ℕ) :
    parameter (address s e) = ((4:ℝ) ^ s)⁻¹ ^ spacing e := by
  have h := parameter_surj 1 ((2*s)*spacing e) (by decide) (Nat.one_le_pow _ _ (by decide))
  rw [address, show (0, (2*s)*spacing e) = (1-1, (2*s)*spacing e) from rfl, h]
  rw [Nat.cast_one, one_div, inv_pow, pow_mul, pow_mul, show (2:ℝ)^2 = 4 by norm_num]

variable [NeZero d]

def StableAt (X : Data 3 d) (z : Input) : Prop := jsr (family X (parameter z)) < 1

omit [NeZero d] in
theorem stable_iff_data (X : Data 3 d) (z : Input) :
    StableAt X z ↔ Stable (data X) z := by
  unfold StableAt Stable
  rw [data_correct]

theorem stability_re (X : Data 3 d) : REPred (StableAt X) :=
  (stable_re _ (data_primrec X)).of_eq fun z => (stable_iff_data X z).symm

/-- The simulation property specialized to the universal inputs.
No correctness or computability assumptions about the address map are needed. -/
def Simulates (X : Data 3 d) (s : ℕ) : Prop :=
  ∀ c : Code, Halts c ↔ jsr (family X (((4:ℝ) ^ s)⁻¹ ^ spacing (Encodable.encode c))) < 1

omit [NeZero d] in
theorem reduction {X : Data 3 d} {s : ℕ} (h : Simulates X s) : Halts ≤₀ StableAt X := by
  refine ⟨fun c => address s (Encodable.encode c),
    ((address_primrec s).comp Primrec.encode).to_comp, fun c => ?_⟩
  unfold StableAt
  rw [address_spec]
  exact h c

theorem complete {X : Data 3 d} {s : ℕ} (h : Simulates X s) : CEComplete (StableAt X) :=
  ce_complete_of_reduction (stability_re X) (reduction h)

omit [NeZero d] in
theorem undecidable {X : Data 3 d} {s : ℕ} (h : Simulates X s) : ¬ ComputablePred (StableAt X) :=
  undecidable_of_reduction (reduction h)

end StrictStability.Affine
