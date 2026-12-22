module

public import StrictStability.Folding
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Strict loss from the cutting estimates

This file proves the induction in Appendix A, assuming the exact folding
and remainder estimates specified by `CutEstimates`. The input coefficient
inequalities are the unconditional theorem `coefficient_certificate`.
-/

@[expose] public section

noncomputable section

namespace StrictStability.Folding

open Finset

/-- Nonempty cyclic sign word. -/
structure Cycle where
  len : ℕ
  pos : 0 < len
  u : ℕ → Bool
  periodic : ∀ i, u (i+len) = u i

namespace Cycle

variable (w : Cycle)

def f (j : ℕ) : ℝ := cyclicCoeff w.u w.len j

def N (j : ℕ) : ℝ := nLag w.u w.len j

def other : ℝ := w.N 5 + nZeros w.u w.len + nAlternating w.u w.len

def defects : ℝ := w.N 1 + w.N 3 + w.other

theorem N_nonneg (j : ℕ) : 0 ≤ w.N j := by
  have hd (i : ℕ) : 0 ≤ d w.u i := by unfold d; split <;> decide
  have h : 0 ≤ nLag w.u w.len j := sum_nonneg fun _ _ => mul_nonneg (hd _) (hd _)
  unfold N
  exact_mod_cast h

theorem other_nonneg : 0 ≤ w.other := by
  have hd (i : ℕ) : 0 ≤ d w.u i := by unfold d; split <;> decide
  have hz (i : ℕ) : 0 ≤ 1 - d w.u i := by unfold d; split <;> decide
  have hn₀ : 0 ≤ nZeros w.u w.len :=
    sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (hz _) (hz _)) (hz _)) (hz _)) (hz _)) (hz _)
  have hnₐ : 0 ≤ nAlternating w.u w.len :=
    sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (hd _) (hz _)) (hd _)) (hz _)) (hd _)) (hz _)
  exact add_nonneg (add_nonneg (w.N_nonneg 5) (by exact_mod_cast hn₀))
    (by exact_mod_cast hnₐ)

theorem defects_nonneg : 0 ≤ w.defects :=
  add_nonneg (add_nonneg (w.N_nonneg 1) (w.N_nonneg 3)) w.other_nonneg

def taylor4 (s : ℝ) : ℝ := w.f 1*s + w.f 2*s^2 + w.f 3*s^3 + w.f 4*s^4

def taylor8 (s : ℝ) : ℝ :=
  w.taylor4 s + w.f 5*s^5 + w.f 6*s^6 + w.f 7*s^7 + w.f 8*s^8

theorem four (s : ℝ) : w.taylor4 s = -4 * w.N 1 * s^4 := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := coefficient_certificate w.u w.len w.periodic
  unfold taylor4 f N
  simp only [h₁, h₂, h₃, h₄]
  push_cast
  ring

theorem eight {s : ℝ} (hs : 0 < s) :
    w.taylor8 s ≤ -4*s^4*w.N 1 - 8*s^6*w.N 3 - s^8*w.other +
      128*(s^5+s^6+s^7+s^8)*w.N 1 + 128*(s^7+s^8)*w.N 3 := by
  obtain ⟨_,_,_,_,h₅,h₆,h₇,h₈⟩ := coefficient_certificate w.u w.len w.periodic
  have a : w.f 5 ≤ 128 * w.N 1 := by unfold f N; exact_mod_cast h₅
  have b : w.f 6 ≤ 128 * w.N 1 - 8 * w.N 3 := by unfold f N; exact_mod_cast h₆
  have c : w.f 7 ≤ 128 * (w.N 1 + w.N 3) := by unfold f N; exact_mod_cast h₇
  have d : w.f 8 ≤ 128 * (w.N 1 + w.N 3) - w.other := by
    unfold f other N
    rw [← sub_sub, ← sub_sub]
    exact_mod_cast h₈
  rw [taylor8, four]
  linarith only [mul_le_mul_of_nonneg_right a (pow_nonneg hs.le 5),
    mul_le_mul_of_nonneg_right b (pow_nonneg hs.le 6),
    mul_le_mul_of_nonneg_right c (pow_nonneg hs.le 7),
    mul_le_mul_of_nonneg_right d (pow_nonneg hs.le 8)]

end Cycle

/-- The small positive parameter regime of Appendix A. -/
def Small (s : ℝ) : Prop := 0 < s ∧ s ≤ 1 / 10^40

theorem Small.sq {s : ℝ} (hs : Small s) : Small (s^2) := by
  obtain ⟨hp, hb⟩ := hs
  refine ⟨pow_pos hp _, ?_⟩
  exact (pow_le_of_le_one hp.le (by linarith : s ≤ 1) (by decide : 2 ≠ 0)).trans hb

/-- The two estimates used by the induction, separately stated for
words with no defects and for words requiring cuts. All indices in the
family of retained pieces may be absent, by taking m = 0. -/
structure CutEstimates (F : ℝ → Cycle → ℝ) : Prop where
  fold : ∀ (w : Cycle) (s : ℝ), Small s → w.defects = 0 →
    ∃ v : Cycle, v.len < w.len ∧ F s w = F (s^2) v
  remainder : ∀ (w : Cycle) (s : ℝ), Small s → 0 < w.defects →
    ∃ (m : ℕ) (v : Fin m → Cycle),
      (∀ i, (v i).len < w.len) ∧
      (∑ i, (v i).N 1) ≤ 5*w.defects ∧
      F s w - w.taylor8 s ≤
        (∑ i, (F (s^2) (v i) - (v i).taylor4 (s^2))) + 10^21*w.defects*s^9

/-- The constants leave enough slack to control every positive defect. -/
theorem numerical_bound (w : Cycle) {s : ℝ} (hs : Small s) :
    w.taylor8 s + (10^21*s^9 + 1280*s^10)*w.defects ≤
      (-4+256*s)*s^4*w.N 1 - s^8/2*w.defects := by
  obtain ⟨hp, hb⟩ := hs
  have step (n : ℕ) : s^(n+1) ≤ (1/10^40) * s^n := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le n)
  have h₁ : 128*(s^5+s^6+s^7+s^8) + s^8 ≤ 256*s^5 := by
    linarith only [step 5, step 6, step 7, pow_nonneg hp.le 5]
  have h₃ : 128*(s^7+s^8) + s^8 ≤ 8*s^6 := by
    linarith only [step 6, step 7, pow_nonneg hp.le 6]
  have hr : 10^21*s^9 + 1280*s^10 ≤ s^8/2 := by
    linarith only [step 8, step 9, pow_nonneg hp.le 8]
  have a := mul_le_mul_of_nonneg_right h₁ (w.N_nonneg 1)
  have b := mul_le_mul_of_nonneg_right h₃ (w.N_nonneg 3)
  have c := mul_le_mul_of_nonneg_right hr w.defects_nonneg
  unfold Cycle.defects at c ⊢
  linarith only [w.eight hp, a, b, c]

/-- Induction on the original cyclic length. The strengthened bound
keeps the leading coefficient -4 after passing to the shorter pieces. -/
theorem loss_induction {F : ℝ → Cycle → ℝ} (hf : CutEstimates F)
    (w : Cycle) (s : ℝ) (hs : Small s) :
    F s w < 0 ∧ F s w ≤ (-4+256*s)*s^4*w.N 1 - s^8/2*w.defects := by
  generalize hn : w.len = n
  induction n using Nat.strong_induction_on generalizing w s with
  | h n ih =>
    rcases w.defects_nonneg.eq_or_lt with hz | hp
    · obtain ⟨v,hv,he⟩ := hf.fold w s hs hz.symm
      have h₁ : w.N 1 = 0 := by
        unfold Cycle.defects at hz
        linarith only [w.N_nonneg 1, w.N_nonneg 3, w.other_nonneg, hz]
      have hl : F s w < 0 := by
        rw [he]
        exact (ih v.len (by omega) v (s^2) hs.sq rfl).1
      exact ⟨hl, by simpa only [h₁, ← hz, mul_zero, sub_zero] using hl.le⟩
    obtain ⟨m, v, hlen, hsum, hcut⟩ := hf.remainder w s hs hp
    have hpos := hs.1
    have hb := hs.2
    have piece (i : Fin m) :
        F (s^2) (v i) - (v i).taylor4 (s^2) ≤ 256*s^10*(v i).N 1 := by
      have hlt : (v i).len < n := by rw [← hn]; exact hlen i
      have hval := (ih (v i).len hlt (v i) (s^2) hs.sq rfl).2
      have ht : 0 ≤ (s^2)^8/2*(v i).defects :=
        mul_nonneg (by positivity) (v i).defects_nonneg
      rw [Cycle.four]
      linarith only [hval, ht]
    have pieces := sum_le_sum (s := univ) (fun i _ => piece i)
    rw [← mul_sum] at pieces
    have weighted := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 256*s^10)
    have htotal : F s w ≤ (-4+256*s)*s^4*w.N 1 - s^8/2*w.defects := by
      linarith only [hcut, pieces, weighted, numerical_bound w hs]
    have hn₁ : (-4+256*s)*s^4*w.N 1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hb]) (pow_nonneg hpos.le 4))
        (w.N_nonneg 1)
    have hdef : 0 < s^8/2*w.defects := by positivity
    exact ⟨by linarith only [htotal, hn₁, hdef], htotal⟩

/-- The strict inequality and defect estimate, conditional only on the
two cutting hypotheses above. -/
theorem strict_loss {F : ℝ → Cycle → ℝ} (hf : CutEstimates F)
    (w : Cycle) (s : ℝ) (hs : Small s) :
    F s w < 0 ∧ s^8/2*w.defects ≤ -F s w := by
  obtain ⟨hneg, hbound⟩ := loss_induction hf w s hs
  have hv : (-4+256*s)*s^4*w.N 1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs.2]) (pow_nonneg hs.1.le 4))
      (w.N_nonneg 1)
  exact ⟨hneg, by linarith only [hbound, hv]⟩

end StrictStability.Folding
