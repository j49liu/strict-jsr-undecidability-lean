module

public import StrictStability.FoldingJets
public import StrictStability.FoldingLocality
public import StrictStability.FoldingRadius

/-!
# The analytic expansion and strict loss

The bounded recursion gives a periodic invariant line when applied to
a periodic bond stream. Its local logarithms sum to the log spectral
radius, and their Taylor coefficients are exactly the coefficients
in the six-row certificate.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding

open Finset Recurrence

namespace Recurrence.Solution

variable {half : Bool} (a : Solution half)

theorem expansion (f : Identity.Factors) (z : ℂ) (hz : z ≠ 0) (hb : ‖z‖ ≤ 1/10^40)
    (w : Cycle) :
    HasSum (fun j : ℕ => w.windowSum j (fun xs => (a.term j xs * z^j).re))
      (Real.log (spectralRadius ℂ ((f.data half z).product w.letters)).toReal) := by
  have hl : ‖z‖ < 1/100 := hb.trans_lt (by norm_num)
  have hd := in_disk.mpr hl.le
  let r := fun i => a.R (bonds w.u i) z
  have hp (i : ℕ) : r (i+w.len) = r i := by
    have he : bonds w.u (i+w.len) = bonds w.u i := by
      funext j
      simp only [bonds, bond, Nat.add_right_comm i w.len,
        Nat.add_right_comm (i+j) w.len, w.periodic]
    unfold r
    rw [he]
  have hline := factor_log_radius half z (f.data half z) hz hb
    (f.valid half z hz (hl.trans (by norm_num))) w (a.P z) (a.P_eq z hd)
    (a.P_bound z hd) r (fun i => a.R_bound _ z hd) hp (by
      intro i
      simpa only [bonds_head, bonds_tail, r] using a.R_eq (bonds w.u i) z hd)
  rw [hline]
  have he := hasSum_sum (s := range w.len)
    (fun i _ => Complex.hasSum_re (a.H_sum (bonds w.u i) hl))
  simpa only [Cycle.windowSum, Cycle.localSum, Nat.zero_add, term_block, H, den, U,
    bonds_head, bonds_tail, r] using he

end Recurrence.Solution

namespace Identity.Factors

variable (f : Factors)

/-- The single-factor power series with the degree-eight jet checked
against the exact arithmetic of the finite certificate. -/
def factorSeries : FactorSeries f where
  term half := (solution half).term
  zero half _ := (solution half).coeff_const _
  bound half j _ := (solution half).coeff_bound _ j
  expansion half := (solution half).expansion f
  low half k j hk hkj hj w i := by
    rw [Solution.term_block, Solution.coeff_low _ _ _ k j hk hkj hj]

theorem localTail : LocalTail f.potential := f.factorSeries.tail

theorem cutEstimates : CutEstimates f.potential := f.localTail.cutEstimates

theorem strict_loss (w : Cycle) (s : ℝ) (hs : Small s) :
    f.potential s w < 0 ∧ s^8/2*w.defects ≤ -f.potential s w :=
  Folding.strict_loss f.cutEstimates w s hs

/-- Given the rational matrix realization, the analytic and
combinatorial estimates require no further hypotheses. -/
theorem realizes_model {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : ℕ → Bool → Matrix d d ℝ} {s C : ℝ} (hs : Small s)
    (h : f.Model s C A) (hr : ∀ a, RationalNN (A 0 a)) :
    Realizes Paperfolding.Factor :=
  f.realizes hs f.cutEstimates piece_count h hr

end Identity.Factors
end StrictStability.Folding
