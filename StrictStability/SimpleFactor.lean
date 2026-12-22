module

public import StrictStability.TensorOrbit

/-! # The two-dimensional polynomial factors of multiplicity one -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator ENNReal
namespace StrictStability.Folding.Realization
open Identity Matrix Descent

theorem product_unit {z : ℂ} {half : Bool} {d : Data} (hd : Parameters half z d)
    (hz : z ≠ 0) (w : Signs) : IsUnit (d.product w) := by
  have h : d.p*d.q + d.a^2 = z := by
    cases half
    · obtain ⟨hp,hq,ha⟩ := hd
      simp [hp,hq,ha]
    · obtain ⟨_,hp,ha⟩ := hd
      linear_combination hp/2 + ha/2
  induction w with
  | nil => exact isUnit_one
  | cons b w ih =>
    rw [Data.product]
    apply IsUnit.mul _ ih
    rw [isUnit_iff_isUnit_det]
    cases b
    · rw [det_plus,h]; exact isUnit_iff_ne_zero.mpr hz
    · rw [transpose_plus,det_transpose,det_plus,h]; exact isUnit_iff_ne_zero.mpr hz

theorem radius_pos {z : ℂ} {half : Bool} {d : Data} (hd : Parameters half z d)
    (hz : z ≠ 0) (w : Signs) : 0 < radius (d.product w) := by
  obtain ⟨a,ha⟩ := spectrum.nonempty (d.product w)
  have hn : a ≠ 0 := by
    rintro rfl
    exact (spectrum.zero_notMem_iff ℂ).mpr (product_unit hd hz w) ha
  have ht : spectralRadius ℂ (d.product w) < ⊤ :=
    lt_of_le_of_lt (spectralRadius_le_nnnorm _) ENNReal.coe_lt_top
  apply ENNReal.toReal_pos _ ht.ne
  rw [spectralRadius_eq_of_unital]
  exact ne_of_gt (lt_of_lt_of_le (by simpa using hn : (0 : ℝ≥0∞) < ↑‖a‖₊)
    (le_iSup₂_of_le a ha le_rfl))

variable {K L : Type} [Field K] [Field L]

def simple (m : ℕ) (ω x : K) (b : Bool) : Matrix (Fin 2) (Fin 2) K :=
  let a := (if b then -1 else 1) * (x^m * ω^5)
  !![1,-a;a,0]

theorem simple_map (m : ℕ) (ω x : K) (b : Bool) (f : K →+* L) :
    (simple m ω x b).map f = simple m (f ω) (f x) b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [simple,apply_ite f]

theorem simple_zero (m : ℕ) (ω : K) (b : Bool) (hm : 0 < m) :
    simple m ω 0 b = single 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [simple,zero_pow hm.ne']

open Polynomial in
theorem simple_poly (m : ℕ) (ω : K) : PolyEntries (simple m ω) := by
  intro b i j
  let p : Polynomial K := C (if b then -1 else 1) * (X^m * C (ω^5))
  refine ⟨(!![1,-p;p,0] : Matrix (Fin 2) (Fin 2) (Polynomial K)) i j,fun x => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [p,simple]

theorem conjugate_sign {d : Data} {ω x : ℂ} {m : ℕ} (hp : d.p = 1) (hq : d.q = 0)
    (he : d.a = x^m*ω^5 ∨ d.a = -(x^m*ω^5)) :
    ∃ U : Mat, IsUnit U ∧ ∀ b, simple m ω x b * U = U * d.M b := by
  rcases he with he | he
  · refine ⟨1,isUnit_one,fun b => ?_⟩
    rw [mul_one,one_mul]
    ext i j
    cases b <;> fin_cases i <;> fin_cases j <;> simp [simple,Data.M,Data.B,hp,hq,he,sign,J]
  · let U : Mat := !![1,0;0,-1]
    refine ⟨U,?_,fun b => ?_⟩
    · rw [isUnit_iff_isUnit_det]
      simp [U,det_fin_two]
    ext i j
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [U,simple,Data.M,Data.B,hp,hq,he,sign,J,mul_apply,Fin.sum_univ_two]

theorem simple_radius {m : ℕ} {ω x : ℂ} {d : Data} (hω : ω^9 = 1)
    (hd : Parameters false (x^(2*m)*ω) d) (w : Signs) :
    spectralRadius ℂ (w.map (simple m ω x)).prod = spectralRadius ℂ (d.product w) := by
  obtain ⟨hp,hq,ha⟩ := hd
  have h : d.a^2 = (x^m*ω^5)^2 := by
    rw [ha,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm m 2,show 5*2 = 9+1 by decide,
      pow_succ ω 9,hω,one_mul]
  obtain ⟨U,⟨u,hu⟩,he⟩ := conjugate_sign hp hq (eq_or_eq_neg_of_sq_eq_sq _ _ h)
  have hmul : (w.map (simple m ω x)).prod * U = U * d.product w := by
    induction w with
    | nil => simp [Data.product]
    | cons b w ih =>
      rw [List.map_cons,List.prod_cons,Data.product,mul_assoc,ih,← mul_assoc,he,mul_assoc]
  rw [← hu] at hmul
  have hw := congrArg (fun A : Mat => A * (↑u⁻¹ : Mat)) hmul
  simp only [mul_assoc,Units.mul_inv,mul_one] at hw
  rw [spectralRadius_eq_of_unital,spectralRadius_eq_of_unital,hw,← mul_assoc,
    spectrum.units_conjugate]

end StrictStability.Folding.Realization
