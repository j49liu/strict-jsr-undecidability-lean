module

public import StrictStability.Statements
public import Mathlib.Data.Nat.Size

/-! # Equality at one and bounds in terms of reduced binary length -/

@[expose] public section
namespace StrictStability
open RationalFamily

/-- Completeness among complements of computably enumerable sets. -/
def CoCEComplete {α : Type} [Primcodable α] (p : α → Prop) :=
  REPred (fun a => ¬ p a) ∧ ∀ q : ℕ → Prop, REPred (fun n => ¬ q n) → q ≤₀ p

namespace Affine

variable {d : ℕ} [NeZero d] {X : Data 3 d} {s : ℕ} {ε : ℚ}

theorem equality_complete (hc : Controlled ε X) (hs : Simulates X s) :
    CoCEComplete (fun z => jsr (family X (parameter z)) = 1) := by
  have hr (z : Input) : ¬ StableAt X z ↔ jsr (family X (parameter z)) = 1 :=
    ⟨fun h => le_antisymm (hc _ (interval z).1.le (interval z).2).2.1 (not_lt.mp h),
      fun h => h.not_lt⟩
  obtain ⟨hre,hard⟩ := complete hs
  constructor
  · exact hre.of_eq fun z => (not_not (a := StableAt X z)).symm.trans (not_congr (hr z))
  intro q hq
  obtain ⟨f,hf,he⟩ := hard _ hq
  exact ⟨f,hf,fun n => (not_not (a := q n)).symm.trans ((not_congr (he n)).trans (hr _))⟩

def bits (z : Input) : ℕ :=
  let g := Nat.gcd (num z) (den z)
  Nat.size (num z / g) + Nat.size (den z / g)

/-- Only the reduced lengths along the halting reduction are needed. -/
theorem address_bits (s e : ℕ) : bits (address s e) = (address s e).2 + 2 := by
  have h : num (address s e) = 1 := by
    change min 1 (2 ^ (address s e).2) = 1
    exact min_eq_left (Nat.one_le_pow _ _ (by decide))
  simp only [bits, h, Nat.gcd_one_left, Nat.div_one, den, Nat.size_one, Nat.size_pow]
  omega

theorem address_bits_primrec (s : ℕ) : Primrec (fun e => bits (address s e)) := by
  simp only [address_bits]
  exact Primrec.nat_add.comp (Primrec.snd.comp (address_primrec s)) (Primrec.const _)

omit [NeZero d] in
theorem address_reduction (hs : Simulates X s) :
    Halts ≤₀ Stable (fun e => data X (address s e)) := by
  refine ⟨Encodable.encode, Primrec.encode.to_comp, fun c => ?_⟩
  change Halts c ↔ Stable (data X) (address s (Encodable.encode c))
  rw [← stable_iff_data]
  unfold StableAt
  rw [address_spec]
  exact hs c

/-- Corollary 7.1, with counterinstances restricted to the addresses. -/
theorem no_length_by_bits (hs : Simulates X s) (b : ℕ → ℕ) (hb : Computable b) :
    ∃ e : ℕ, let z := address s e
             StableAt X z ∧ ∀ n ≤ b (bits z), 0 < n → 1 ≤ peak (family X (parameter z)) n := by
  obtain ⟨e,he,hw⟩ := no_length_bound _ ((data_primrec X).comp (address_primrec s))
    (address_reduction hs) _ (hb.comp (address_bits_primrec s).to_comp)
  simp only [data_correct] at hw
  exact ⟨e, (stable_iff_data _ _).mpr he, hw⟩

/-- A positive rational bound is represented by its positive numerator
and denominator. The proof only needs to compute the denominator. -/
theorem no_gap_by_bits (hc : Controlled ε X) (he : ε < 1) (he' : 0 < ε)
    (hs : Simulates X s) (p q : ℕ → ℕ) (hq : Computable q)
    (hp : ∀ n, 0 < p n) (hp' : ∀ n, 0 < q n) :
    ∃ e : ℕ, let z := address s e
             StableAt X z ∧ 1 - jsr (family X (parameter z)) < (p (bits z) : ℝ) / q (bits z) := by
  have heR : (ε : ℝ) < 1 := by exact_mod_cast he
  have heP : 0 < (ε : ℝ) := by exact_mod_cast he'
  obtain ⟨C, hC⟩ := exists_nat_gt ((1+(ε:ℝ))/(1-(ε:ℝ)))
  have hpos : 0 < (C : ℝ) := lt_trans (div_pos (by positivity) (by linarith)) hC
  have hr := (div_lt_iff₀ (by linarith : (0:ℝ) < 1-ε)).mp hC
  obtain ⟨e,he₁,hw⟩ := no_gap_bound _ ((data_primrec X).comp (address_primrec s))
    (address_reduction hs) C (by exact_mod_cast hpos) (fun e => ratio hc hr.le (address s e))
    _ (hq.comp (address_bits_primrec s).to_comp) (fun _ => hp' _)
  simp only [data_correct] at hw
  refine ⟨e, (stable_iff_data _ _).mpr he₁, hw.trans_le ?_⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hp _) (Nat.cast_nonneg _)

end Affine
end StrictStability
