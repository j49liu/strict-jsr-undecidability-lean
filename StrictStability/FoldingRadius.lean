module

public import StrictStability.FoldingRadiusAlgebra

/-! The real part of the cyclic logarithm gives the log spectral radius.
The cyclic recurrence specifies an invariant line. The determinant of a
product bounds the other eigenvalue, uniformly over the word length. -/

@[expose] public section
noncomputable section
namespace StrictStability.Folding
open Matrix Identity Finset
open scoped Matrix.Norms.Operator

namespace Radius

theorem coeff_norm (half : Bool) : ‖(parameter half : ℂ)‖ ≤ 1 := by
  cases half <;> norm_num [parameter,norm_div]

theorem bound_den {z P k r : ℂ} (hz : ‖z‖ ≤ 1/10^40)
    (hP : ‖P-1‖ ≤ 1/100) (hk : ‖k‖ ≤ 1) (hr : ‖r‖ ≤ 2) (b : Bool) :
    1/2 ≤ ‖1 - 2*k*(z * sign b * r / (2*P))‖ := by
  have lower : 1/2 ≤ ‖P‖ := by
    have h := norm_sub_norm_le (1:ℂ) P
    rw [norm_one,norm_sub_rev] at h
    linarith
  have bound : ‖2*k*(z*sign b*r/(2*P))‖ ≤ 1/2 := by
    have s : ‖sign b‖ = 1 := by cases b <;> simp [sign]
    simp only [norm_mul,norm_div,s,mul_one]
    norm_num
    calc
      _ ≤ (2:ℝ)*1*((1/10^40)*2/(2*(1/2))) := by
        gcongr
      _ ≤ _ := by norm_num
  have h := norm_sub_norm_le (1:ℂ) (2*k*(z*sign b*r/(2*P)))
  rw [norm_one] at h
  linarith

theorem line {d : Data} {k z P : ℂ} (hp : d.p^2 = P) (np : d.p ≠ 0)
    (ha : d.a^2 = k*z) (hg : d.p*d.q = (1-k)*z)
    (b c : Bool) (r s : ℂ) (v : ℂ)
    (hv : v = 1-2*k*(z*sign (b ^^ c)*s/(2*P)))
    (recurrence : v*r = v + 2*(z*sign (b ^^ c)*s/(2*P))) :
    d.M b *ᵥ ![1, sign c*d.a*s/d.p] =
      (d.p*v) • ![1,sign b*d.a*r/d.p] := by
  have sn : sign (b ^^ c) = sign b*sign c := by cases b <;> cases c <;> norm_num [sign]
  have sq : sign b^2 = 1 := by cases b <;> norm_num [sign]
  rw [sn,← hp] at hv recurrence
  funext i
  fin_cases i
  · simp [Data.M,Data.B,Identity.J,mulVec,dotProduct,Fin.sum_univ_two]
    rw [hv]
    field_simp
    ring_nf
    grind
  · simp [Data.M,Data.B,Identity.J,mulVec,dotProduct,Fin.sum_univ_two]
    have rv : v*r = 1 + d.p*d.q*sign b*sign c*s/d.p^2 := by
      rw [recurrence,hv,hg]
      ring
    calc
      _ = sign b*d.a * (1 + d.p*d.q*sign b*sign c*s/d.p^2) := by
        field_simp
        ring_nf
        grind
      _ = _ := by rw [← rv]; field_simp

theorem prod_estimate (s : ℕ → ℂ) (bound : ∀ i, 1/4 ≤ ‖s i‖)
    (n : ℕ) : (1/4:ℝ)^n ≤ ‖∏ i ∈ range n, s i‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,norm_mul,pow_succ]
    exact mul_le_mul ih (bound n) (by norm_num) (norm_nonneg _)

end Radius

theorem factor_log_radius (half : Bool) (z : ℂ) (d : Identity.Data)
    (_hz : z ≠ 0) (hz' : ‖z‖ ≤ 1/10^40) (hd : Identity.Parameters half z d)
    (w : Cycle) (P : ℂ) (hP : P^2 = P - (1 - (parameter half : ℂ))^2*z^2)
    (hP' : ‖P-1‖ ≤ 1/100) (r : ℕ → ℂ) (hr : ∀ i, ‖r i‖ ≤ 2)
    (hp : ∀ i, r (i+w.len) = r i)
    (he : ∀ i, r i = 1 + 2 * (z * Identity.sign (bond w.u i) * r (i+1) / (2*P)) /
      (1 - 2*(parameter half : ℂ)*(z * Identity.sign (bond w.u i) * r (i+1) / (2*P)))) :
    Real.log (spectralRadius ℂ (d.product w.letters)).toReal =
      ∑ i ∈ Finset.range w.len, (Complex.log P / 2 +
        Complex.log (1 - 2*(parameter half : ℂ)*
          (z * Identity.sign (bond w.u i) * r (i+1) / (2*P)))).re := by
  obtain ⟨e,ep,ea,eg,swap⟩ := Radius.select_branch half z P d hd hP
  have pl : 1/2 ≤ ‖e.p‖ := by
    have h := norm_sub_norm_le (1:ℂ) P
    rw [norm_one,norm_sub_rev] at h
    have h := h.trans hP'
    rw [← ep,norm_pow] at h
    nlinarith [norm_nonneg e.p]
  have np : e.p ≠ 0 := norm_pos_iff.mp (by linarith)
  let v (i : ℕ) := 1 - 2*(parameter half : ℂ)*
    (z * Identity.sign (bond w.u i) * r (i+1) / (2*P))
  have vl (i : ℕ) : 1/2 ≤ ‖v i‖ :=
    Radius.bound_den hz' hP' (Radius.coeff_norm half) (hr (i+1)) _
  have nv (i : ℕ) : v i ≠ 0 := norm_pos_iff.mp (by linarith [vl i])
  let s (i : ℕ) := e.p*v i
  let u (i : ℕ) := ![(1:ℂ), Identity.sign (w.u i)*e.a*r i/e.p]
  have step (i : ℕ) : e.M (w.u i) *ᵥ u (i+1) = s i • u i := by
    apply Radius.line ep np ea eg _ _ _ _ (v i) rfl
    have reci : r i = 1 + 2*(z*Identity.sign (w.u i ^^ w.u (i+1))*r (i+1)/(2*P))/v i := he i
    rw [reci,mul_add,mul_one,mul_div_cancel₀ _ (nv i)]
  let gain := ∏ i ∈ range w.len, s i
  have eig : gain ∈ spectrum ℂ (e.product w.letters) := by
    have endpt : u w.len = u 0 := by
      have eq := hp 0
      have per := w.periodic 0
      simp only [Nat.zero_add] at eq per
      unfold u
      rw [eq,per]
    have action := Radius.line_product e w u s step w.len
    rw [w.block_zero,endpt] at action
    exact Radius.eigenvalue _ _ _ action
  have low (i : ℕ) : 1/4 ≤ ‖s i‖ := by
    rw [show s i = e.p*v i by rfl,norm_mul]
    exact le_trans (by norm_num : (1/4:ℝ) ≤ 1/2*(1/2))
      (mul_le_mul pl (vl i) (by norm_num) (norm_nonneg _))
  have lower : (1/4:ℝ)^w.len ≤ ‖gain‖ := Radius.prod_estimate s low w.len
  have pos : 0 < ‖gain‖ := lt_of_lt_of_le (by positivity) lower
  have small : ‖(e.product w.letters).det‖ ≤ ‖gain‖^2 := by
    have det : e.p*e.q+e.a^2 = z := by rw [ea,eg]; ring
    have len : w.letters.length = w.len := by rw [← w.block_zero,w.length_block]
    rw [Radius.determinant e det,len,norm_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) lower 2)
    rw [← pow_mul,mul_comm w.len 2,pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz'.trans (by norm_num)) _
  rw [swap,Radius.dominant _ _ eig pos small]
  unfold gain
  rw [norm_prod,Real.log_prod (fun i _ => ne_of_gt (by linarith [low i] : 0 < ‖s i‖))]
  apply sum_congr rfl
  intro i _
  change Real.log ‖e.p*v i‖ = (Complex.log P/2 + Complex.log (v i)).re
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr np) (norm_ne_zero_iff.mpr (nv i)),
    Complex.add_re,Complex.div_ofNat_re,Complex.log_re,Complex.log_re,
    ← ep,norm_pow,Real.log_pow]
  push_cast
  ring

end StrictStability.Folding
