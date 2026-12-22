module

public import StrictStability.SimpleFactor
public import StrictStability.FoldingSquare

/-! # Realizing the six rows at a rational square -/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Realization

open Descent Identity

variable {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] [CharZero K]

omit [Algebra ℚ K] [CharZero K] in
theorem root_bounds {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (z : Roots K r) (x : ℚ) (hx : 0 < (x:ℝ)) (hx' : (x:ℝ) < 1) :
    let ω := algebraMap K ℂ z.val
    let t : ℂ := (x:ℝ)
    t ≠ 0 ∧ ω ≠ 0 ∧ ω^r = 1 ∧ ‖t^(2*m)*ω‖ < 1 := by
  have h := isPrimitiveRoot_of_mem_primitiveRoots (complexRoot hr z).property
  refine ⟨by exact_mod_cast hx.ne', h.ne_zero hr.ne', h.pow_eq_one, ?_⟩
  change ‖((x:ℝ):ℂ)^(2*m)*(complexRoot hr z).val‖ < 1
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
    Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one hr.ne', mul_one]
  exact pow_lt_one₀ hx.le hx' (by omega)

omit [CharZero K] in
theorem cast_x (x : ℚ) :
    algebraMap K ℂ (algebraMap ℚ K x) = ((x:ℝ):ℂ) := by simp

omit [CharZero K] in
theorem simple_row (f : Factors) (m r : ℕ) (hm : 0 < m) (hr : 0 < r) (hdiv : r ∣ 9)
    (hK : ∃ ζ : K, IsPrimitiveRoot ζ r) :
    Rep K (2^r.totient) (fun x w => f.row false m r ((x:ℝ)^2) w) := by
  have h := orbit_rep (simple m) hr hK 0 (simple_poly m) (fun z b => simple_zero m z b hm)
    (fun g z x b => simple_map m z x b g.toRingEquiv.toRingHom)
    (fun ω x w => Real.log (radius ((f.data false ((((x:ℝ)^2:ℝ):ℂ)^m*ω)).product w)))
  rw [Fintype.card_fin] at h
  unfold Factors.row
  apply h
  intro z x hx hx' w
  obtain ⟨ht,ho,hr',hn⟩ := root_bounds hr hm z x hx hx'
  have hd := f.valid false _ (mul_ne_zero (pow_ne_zero (2*m) ht) ho) hn
  have h9 : (algebraMap K ℂ z.val)^9 = 1 := by
    obtain ⟨k,hk⟩ := hdiv
    rw [hk,pow_mul,hr',one_pow]
  rw [map_list]
  simp only [simple_map,cast_x,Complex.ofReal_pow,← pow_mul]
  rw [Real.exp_log (radius_pos hd (mul_ne_zero (pow_ne_zero (2*m) ht) ho) w)]
  exact congrArg ENNReal.toReal (simple_radius h9 hd w)

theorem square_row (f : Factors) (half : Bool) (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hK : ∃ ζ : K, IsPrimitiveRoot ζ r) :
    Rep K (3^r.totient) (fun x w => 2 * f.row half m r ((x:ℝ)^2) w) := by
  have h := orbit_rep (Square.matrix half m) hr hK 0 (Square.matrix_poly half m)
    (fun z b => Square.matrix_zero half m z b hm)
    (fun g z x b => Square.matrix_map half m z x b g.toRingEquiv.toRingHom)
    (fun ω x w => 2 * Real.log (radius ((f.data half ((((x:ℝ)^2:ℝ):ℂ)^m*ω)).product w)))
  rw [Fintype.card_fin] at h
  simp only [Factors.row,Finset.mul_sum]
  apply h
  intro z x hx hx' w
  obtain ⟨ht,ho,_,hn⟩ := root_bounds hr hm z x hx hx'
  have hd := f.valid half _ (mul_ne_zero (pow_ne_zero (2*m) ht) ho) hn
  rw [map_list]
  simp only [Square.matrix_map,cast_x,Complex.ofReal_pow,← pow_mul]
  rw [two_mul,Real.exp_add,Real.exp_log (radius_pos hd (mul_ne_zero (pow_ne_zero (2*m) ht) ho) w),
    ← pow_two]
  unfold radius
  rw [Square.matrix_radius hm ht ho hn hd, ENNReal.toReal_pow]

theorem six_rows (f : Factors) (h1 : ∃ ζ : K, IsPrimitiveRoot ζ 1)
    (h3 : ∃ ζ : K, IsPrimitiveRoot ζ 3) (h9 : ∃ ζ : K, IsPrimitiveRoot ζ 9) :
    Rep K 27648 (fun x w => f.F ((x:ℝ)^2) w) := by
  have a := square_row f true 1 3 (by decide) (by decide) h3
  have b := simple_row f 1 1 (by decide) (by decide) (by decide) h1
  have c := simple_row f 1 9 (by decide) (by decide) (by decide) h9
  have d := square_row f false 3 1 (by decide) (by decide) h1
  have e := simple_row f 5 1 (by decide) (by decide) (by decide) h1
  have g := simple_row f 7 3 (by decide) (by decide) (by decide) h3
  have he : 3^Nat.totient 3 * 2^Nat.totient 1 * 2^Nat.totient 9 * 3^Nat.totient 1 *
      2^Nat.totient 1 * 2^Nat.totient 3 = 27648 := by decide +kernel
  rw [← he]
  exact (((((a.add b).add c).add d).add e).add g)

end StrictStability.Folding.Realization
