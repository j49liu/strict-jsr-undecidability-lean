module

public import StrictStability.Recognition
public import Mathlib.Tactic.Linarith

/-! Completeness, undecidability and the two finite-test obstructions.
These implications take a reduction as a hypothesis. They apply to any computable
parameterization by matrices in the common-denominator representation. -/

@[expose] public section
namespace StrictStability

open Nat.Partrec (Code)

/-- The halting set with the input fixed at zero. -/
def Halts (c : Code) : Prop := (c.eval 0).Dom

/-- Completeness under computable many-one reductions from sets of naturals. -/
def CEComplete {α : Type} [Primcodable α] (p : α → Prop) : Prop :=
  REPred p ∧ ∀ q : ℕ → Prop, REPred q → q ≤₀ p

set_option backward.isDefEq.respectTransparency.types false in
theorem halts_complete : CEComplete Halts := by
  refine ⟨ComputablePred.halting_problem_re 0, fun q hq => ?_⟩
  unfold REPred at hq
  have hp := hq.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp)
  refine ⟨fun n => Code.comp c (Code.const n),
    (Code.primrec₂_comp.comp (Primrec.const _) Code.primrec_const).to_comp, fun n => ?_⟩
  unfold Halts
  rw [Code.eval]
  change q n ↔ ((Code.const n).eval 0 >>= c.eval).Dom
  rw [Code.eval_const, hc]
  simp [Part.bind_eq_bind, Part.assert, Part.map]

variable {α : Type} [Primcodable α]

theorem ce_complete_of_reduction {p : α → Prop} (hp : REPred p) (hr : Halts ≤₀ p) :
    CEComplete p :=
  ⟨hp, fun q hq => (halts_complete.2 q hq).trans hr⟩

theorem undecidable_of_reduction {p : α → Prop} (hr : Halts ≤₀ p) :
    ¬ComputablePred p :=
  fun h => ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible hr h)

theorem complement_not_re {p : α → Prop} (hp : REPred p) (hr : Halts ≤₀ p) :
    ¬REPred (fun a => ¬p a) :=
  fun h => undecidable_of_reduction hr (ComputablePred.computable_iff_re_compl_re'.mpr ⟨hp,h⟩)

theorem unbounded_search {T : α → ℕ → Prop} (hT : PrimrecRel T)
    (hard : Halts ≤₀ (fun a => ∃ n, T a n)) (b : α → ℕ) (hb : Computable b) :
    ∃ a, (∃ n, T a n) ∧ ∀ n ≤ b a, ¬ T a n := by
  by_contra! h
  have hs : ComputablePred (fun z : List ℕ × α => ∃ n ∈ z.1, T z.2 n) :=
    PrimrecPred.computablePred hT.swap.exists_mem_list
  apply undecidable_of_reduction hard
  apply ComputablePred.computable_of_manyOneReducible _ hs
  refine ⟨fun a => (List.range (b a + 1), a), Computable.pair
    (Primrec.list_range.to_comp.comp (Primrec.nat_add.to_comp.comp hb (Computable.const 1)))
    Computable.id, fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨n, hn, ht⟩ := h a ha
    exact ⟨n, List.mem_range.mpr (by omega), ht⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

namespace RationalFamily
variable {d m : ℕ} [NeZero d] [NeZero m]
variable (f : α → Data m d)

def Stable (a : α) : Prop := jsr (decode (f a)) < 1

theorem stable_re (hf : Primrec f) : REPred (Stable f) := by
  have hp := stability_re (m := m) (d := d)
  unfold REPred at *
  exact hp.comp hf.to_comp

theorem stable_complete (hf : Primrec f) (hard : Halts ≤₀ Stable f) :
    CEComplete (Stable f) :=
  ce_complete_of_reduction (stable_re f hf) hard

theorem unit_not_re (hf : Primrec f) (hard : Halts ≤₀ Stable f)
    (h : ∀ a, jsr (decode (f a)) ≤ 1) :
    ¬REPred (fun a => jsr (decode (f a)) = 1) := by
  intro hu
  exact complement_not_re (stable_re f hf) hard (hu.of_eq fun a =>
    ⟨fun e => not_lt.mpr e.ge, fun he => le_antisymm (h a) (not_lt.mp he)⟩)

/-- Corollary 7.1, first conclusion. The bound may use the entire input. -/
theorem no_length_bound (hf : Primrec f) (hard : Halts ≤₀ Stable f)
    (b : α → ℕ) (hb : Computable b) :
    ∃ a, Stable f a ∧ ∀ n ≤ b a, 0 < n → 1 ≤ peak (decode (f a)) n := by
  have hT : PrimrecRel (fun a n => test (f a) n) :=
    test_primrec.comp (hf.comp Primrec.fst) Primrec.snd
  obtain ⟨a, ha, h⟩ := unbounded_search hT (hard.trans
    ⟨id, Computable.id, fun x => stable_iff (f x)⟩) b hb
  exact ⟨a, (stable_iff (f a)).mpr ha, fun n hn hn' =>
    not_lt.mp fun hlt => h n hn ((test_iff _ _).mpr ⟨hn', hlt⟩)⟩

/-- If the gap is at least 1/q and the row ratio is at most C, length Cq suffices. -/
theorem contracts_of_gap (x : Data m d) (C q : ℕ) (hC : 0 < C) (hq : 0 < q)
    (hr : ∀ a i j k, decode x a i k ≤ (C : ℝ) * decode x a j k)
    (hg : 1 / (q : ℝ) ≤ 1 - jsr (decode x)) :
    peak (decode x) (C*q) < 1 := by
  let r := jsr (decode x)
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hnon : 0 ≤ r := jsr_nonneg _
  have hpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hq' : 0 < 1 / (q : ℝ) := one_div_pos.mpr hp
  have hmul : (1 + 1 / (q : ℝ)) * r ≤ 1 := by
    change 1 / (q : ℝ) ≤ 1 - r at hg
    nlinarith [mul_nonneg hq'.le (sub_nonneg.mpr (show r ≤ 1 by linarith))]
  have hbern : (C : ℝ) < (1 + 1 / (q : ℝ)) ^ (C*q) := by
    apply lt_of_lt_of_le _ (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / q) (C*q))
    rw [Nat.cast_mul, mul_assoc, mul_one_div, div_self hp.ne', mul_one]
    linarith
  apply lt_of_le_of_lt (peak_bound_of_row_ratio _ (decode_nonneg x) hpos hr _ (Nat.mul_pos hC hq))
  change (C : ℝ) * r ^ (C*q) < 1
  rcases hnon.eq_or_lt with h | h
  · rw [← h, zero_pow (Nat.mul_pos hC hq).ne', mul_zero]
    exact zero_lt_one
  · apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hbern (pow_pos h _))
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hmul

/-- Corollary 7.1, second conclusion. Any computable positive rational gap
with natural numerator at least one bounds the gap by the reciprocal of its
denominator. Even that weaker lower bound is impossible. -/
theorem no_gap_bound (hf : Primrec f) (hard : Halts ≤₀ Stable f)
    (C : ℕ) (hC : 0 < C)
    (hr : ∀ a l i j k, decode (f a) l i k ≤ (C : ℝ) * decode (f a) l j k)
    (q : α → ℕ) (hq : Computable q) (hp : ∀ a, 0 < q a) :
    ∃ a, Stable f a ∧ 1 - jsr (decode (f a)) < 1 / (q a : ℝ) := by
  obtain ⟨a, ha, hw⟩ := no_length_bound f hf hard (fun a => C * q a)
    (Primrec.nat_mul.to_comp.comp (Computable.const C) hq)
  refine ⟨a, ha, lt_of_not_ge fun h => ?_⟩
  exact (not_lt_of_ge (hw _ le_rfl (Nat.mul_pos hC (hp a))))
    (contracts_of_gap (f a) C (q a) hC (hp a) (hr a) h)

end RationalFamily
end StrictStability
