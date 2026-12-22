module

public import StrictStability.FoldingLanguage
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Du's two-by-two folding identity

Products are taken in displayed order. Transposes are ordinary transposes
even for complex entries. The common intertwining matrix works for all
four blocks and hence for every even word.
-/

@[expose] public section
noncomputable section

namespace StrictStability.Folding.Identity

open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

structure Data where
  p : ℂ
  q : ℂ
  a : ℂ

def sign (x : Bool) : ℂ := if x then -1 else 1

def J : Mat := !![0, -1; 1, 0]

def Data.B (d : Data) : Mat := !![d.p, 0; 0, d.q]

def Data.M (d : Data) (x : Bool) : Mat := d.B + (sign x * d.a) • J

def Data.V (d : Data) : Mat := d.M false * d.B * (d.M false)ᵀ

def Data.product (d : Data) : Signs → Mat
  | [] => 1
  | x :: w => d.M x * d.product w

theorem sandwich (U : Mat) : U * J * Uᵀ = U.det • J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem transpose_plus (d : Data) : d.M true = (d.M false)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Data.M, sign, Data.B, J]

theorem det_plus (d : Data) : (d.M false).det = d.p*d.q + d.a^2 := by
  simp [Matrix.det_fin_two, Data.M, sign, Data.B, J]
  ring

/-- The compatibility equations for the parameters before and after squaring. -/
structure Transfer (d t : Data) (C : Mat) : Prop where
  source : Cᵀ * d.B * C = t.B
  target : C * t.B * Cᵀ = d.V
  square : C.det ^ 2 = (d.M false).det
  scale : d.a * C.det = t.a
  unit : IsUnit C

variable {d t : Data} {C : Mat}

theorem Transfer.triple (h : Transfer d t C) (x : Bool) :
    d.M false * d.M x * d.M true = C * t.M x * Cᵀ := by
  rw [transpose_plus]
  change d.M false * (d.B + (sign x * d.a) • J) * (d.M false)ᵀ =
    C * (t.B + (sign x * t.a) • J) * Cᵀ
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, sandwich,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, sandwich,
      h.target, smul_smul, smul_smul, ← h.square, ← h.scale]
  rw [show sign x * d.a * C.det ^ 2 = sign x * (d.a * C.det) * C.det by ring]
  rfl

theorem Transfer.single (h : Transfer d t C) (x : Bool) :
    Cᵀ * d.M x * C = t.M x := by
  have hj : Cᵀ * J * C = C.det • J := by
    simpa using sandwich Cᵀ
  unfold Data.M
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, h.source, hj, smul_smul,
    mul_assoc, h.scale]

theorem Transfer.block (h : Transfer d t C) (x y : Bool) :
    d.M false * d.M x * d.M true * d.M y * C = C * (t.M x * t.M y) := by
  rw [h.triple, mul_assoc (C * t.M x), mul_assoc (C * t.M x), h.single, mul_assoc]

theorem Transfer.word (h : Transfer d t C) (w : Signs) (hw : Even w.length) :
    d.product (insertSigns false w) * C = C * t.product w := by
  match w with
  | [] => simp [Data.product, insertSigns]
  | [_] => simp at hw
  | x :: y :: v =>
    have hv : Even v.length := by
      obtain ⟨m, hm⟩ := hw
      simp only [List.length_cons] at hm
      exact ⟨m-1, by omega⟩
    have ih := h.word v hv
    have hb := h.block x y
    simp only [insertSigns, Bool.not_false, Bool.not_true, Data.product]
    simp only [mul_assoc] at hb ⊢
    rw [ih, ← mul_assoc (t.M x)]
    simp only [← mul_assoc] at hb ⊢
    rw [hb]

theorem Transfer.spectrum_eq (h : Transfer d t C) (w : Signs) (hw : Even w.length) :
    spectrum ℂ (d.product (insertSigns false w)) = spectrum ℂ (t.product w) := by
  obtain ⟨u, hu⟩ := h.unit
  have he := h.word w hw
  rw [← hu] at he
  have he' := congrArg (fun X : Mat => X * (↑u⁻¹ : Mat)) he
  simp only [mul_assoc, Units.mul_inv, mul_one] at he'
  rw [he', ← mul_assoc, spectrum.units_conjugate]

theorem Transfer.radius (h : Transfer d t C) (w : Signs) (hw : Even w.length) :
    spectralRadius ℂ (d.product (insertSigns false w)) = spectralRadius ℂ (t.product w) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, h.spectrum_eq w hw]

/-- In the k = 1 case the two diagonal matrices are singular. -/
theorem transfer_one (a a' r : ℂ) (hr : r^2 = a^2) (ha : a*r = a') (hn : r ≠ 0) :
    Transfer ⟨1,0,a⟩ ⟨1,0,a'⟩ !![1,0; a,r] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Data.B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Data.V, Data.B, Data.M, sign, J, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [det_plus]
    simp [Matrix.det_fin_two, hr]
  · simpa [Matrix.det_fin_two] using ha
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simpa [Matrix.det_fin_two] using hn

/-- When k = 1/2, V has the same diagonal as B. -/
theorem V_half (d : Data) (hn : d.p^2 + d.q^2 = 1) (ha : d.a^2 = d.p*d.q) :
    d.V = !![d.p, d.a*(d.p^2-d.q^2); d.a*(d.p^2-d.q^2), d.q] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Data.V, Data.M, Data.B, J, sign, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination d.p * hn + d.q * ha
  · ring
  · ring
  · linear_combination d.q * hn + d.p * ha

/-- Complete the first eigenvector (x,y) by its B-orthogonal vector
scaled by c. -/
def basis (d : Data) (x y c : ℂ) : Mat := !![x, -d.q*y*c; y, d.p*x*c]

theorem basis_det (d : Data) (x y c : ℂ) :
    (basis d x y c).det = (d.p*x^2 + d.q*y^2)*c := by
  simp [basis, Matrix.det_fin_two]
  ring

theorem basis_source (x y c : ℂ) (hx : d.p*x^2 + d.q*y^2 = t.p)
    (hc : d.p*d.q*t.p*c^2 = t.q) :
    (basis d x y c)ᵀ * d.B * basis d x y c = t.B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basis, Data.B, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hx
  · ring
  · ring
  · linear_combination d.p*d.q*c^2 * hx + hc

theorem basis_eigen (b x y c : ℂ) (hv : d.V = !![d.p,b;b,d.q])
    (ht : d.p^2+d.q^2 = t.p^2+t.q^2)
    (h₀ : d.p^2*x + b*d.q*y = t.p^2*x)
    (h₁ : b*d.p*x + d.q^2*y = t.p^2*y) :
    d.V * d.B * basis d x y c = basis d x y c * t.B * t.B := by
  rw [hv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basis, Data.B, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h₀
  · linear_combination d.q*c*h₁ - d.q*y*c*ht
  · linear_combination h₁
  · linear_combination -d.p*c*h₀ + d.p*x*c*ht

theorem basis_target (hB : IsUnit d.B) (hC : IsUnit C)
    (hs : Cᵀ * d.B * C = t.B)
    (hv : d.V * d.B * C = C * t.B * t.B) :
    C * t.B * Cᵀ = d.V := by
  apply (hB.mul hC).mul_left_inj.mp
  rw [← mul_assoc d.V, hv, ← hs]
  simp only [mul_assoc]

theorem det_B (d : Data) : d.B.det = d.p*d.q := by
  simp [Data.B, Matrix.det_fin_two]

/-- The characteristic equation at the first desired eigenvalue. -/
theorem characteristic (b : ℂ) (hv : d.V = !![d.p,b;b,d.q])
    (ht : d.p^2+d.q^2 = t.p^2+t.q^2)
    (hd : t.p*t.q = d.p*d.q*(d.M false).det) :
    (t.p^2-d.p^2)*(t.p^2-d.q^2) = b^2*d.p*d.q := by
  have he : d.V.det * d.B.det = t.B.det * t.B.det := by
    rw [Data.V, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_B, det_B, hd]
    ring
  rw [hv, det_B, det_B, Matrix.det_fin_two_of] at he
  linear_combination he - t.p^2*ht

/-- The vector (t.p² - d.q², b d.p) is an eigenvector. Its square in the
bilinear form is nonzero because both eigenvalues are distinct and the
off-diagonal entry is nonzero. Normalize it to have square t.p. -/
theorem normalized_vector (b : ℂ) (hb : b ≠ 0)
    (hp : d.p ≠ 0) (hq : d.q ≠ 0) (ht : d.p^2+d.q^2 = t.p^2+t.q^2)
    (hd : t.p^2 ≠ t.q^2) (he : (t.p^2-d.p^2)*(t.p^2-d.q^2) = b^2*d.p*d.q) :
    ∃ x y : ℂ, d.p*x^2 + d.q*y^2 = t.p ∧
      d.p^2*x + b*d.q*y = t.p^2*x ∧ b*d.p*x + d.q^2*y = t.p^2*y := by
  have hn : t.p^2 - d.q^2 ≠ 0 := by
    intro hz
    have hu : b^2*d.p*d.q ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) hp) hq
    exact hu (by rw [← he, hz, mul_zero])
  have hm : d.p*(t.p^2-d.q^2)^2 + d.q*(b*d.p)^2 =
      d.p*(t.p^2-d.q^2)*(t.p^2-t.q^2) := by
    linear_combination -d.p*he - d.p*(t.p^2-d.q^2)*ht
  have hm' : d.p*(t.p^2-d.q^2)^2 + d.q*(b*d.p)^2 ≠ 0 := by
    rw [hm]
    exact mul_ne_zero (mul_ne_zero hp hn) (sub_ne_zero.mpr hd)
  obtain ⟨f,hf⟩ := IsAlgClosed.exists_pow_nat_eq
    (t.p / (d.p*(t.p^2-d.q^2)^2 + d.q*(b*d.p)^2)) (by decide : 0 < 2)
  refine ⟨f*(t.p^2-d.q^2), f*(b*d.p), ?_, ?_, ?_⟩
  · linear_combination (eq_div_iff hm').mp hf
  · linear_combination -f*he
  · ring

/-- The nonsingular case, k = 1/2. Here r is the chosen square root of z. -/
theorem transfer_half (d t : Data) (r : ℂ)
    (hpq : d.p*d.q ≠ 0) (h₀ : d.p^2+d.q^2 = 1) (h₁ : t.p^2+t.q^2 = 1)
    (h₂ : d.p^2 ≠ d.q^2) (h₃ : t.p^2 ≠ t.q^2)
    (ha : d.a^2 = d.p*d.q) (hr : r^2 = d.p*d.q + d.a^2)
    (hr' : r ≠ 0) (hs : d.a*r = t.a) (ht' : t.p*t.q = d.p*d.q*r^2) :
    ∃ C : Mat, Transfer d t C := by
  let b := d.a*(d.p^2-d.q^2)
  have hb : b ≠ 0 := by
    have h : d.a ≠ 0 := by intro hz; exact hpq (by rw [← ha, hz]; norm_num)
    exact mul_ne_zero h (sub_ne_zero.mpr h₂)
  have ht := h₀.trans h₁.symm
  have hv : d.V = !![d.p,b;b,d.q] := V_half d h₀ ha
  have hd : t.p*t.q = d.p*d.q*(d.M false).det := by rw [det_plus, ht', hr]
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hpq
  have hp' : t.p ≠ 0 := by
    have : t.p*t.q ≠ 0 := ht'.symm ▸ mul_ne_zero hpq (pow_ne_zero 2 hr')
    exact (mul_ne_zero_iff.mp this).1
  obtain ⟨x,y,hx,hxy,hy⟩ := normalized_vector b hb hp hq ht h₃ (characteristic b hv ht hd)
  let c := r / t.p
  have hc : t.p*c = r := by unfold c; field_simp
  have hc' : d.p*d.q*t.p*c^2 = t.q := by
    apply mul_left_cancel₀ hp'
    rw [ht', ← hc]
    ring
  let U := basis d x y c
  have hu : U.det = r := by rw [show U = basis d x y c from rfl, basis_det, hx, hc]
  have hunit : IsUnit U := by rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hu]; exact hr'
  have hB : IsUnit d.B := by rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_B]; exact hpq
  have hsrc := basis_source x y c hx hc'
  have htgt := basis_target hB hunit hsrc (basis_eigen b x y c hv ht hxy hy)
  exact ⟨U, hsrc, htgt, by rw [hu, det_plus, hr], by rw [hu, hs], hunit⟩

/-- Scalar data from Appendix A. The flag true means k = 1/2.
These equations allow either sign of a and both algebraic branches
of p² for k = 1/2. -/
def Parameters (half : Bool) (z : ℂ) (d : Data) : Prop :=
  if half then
    d.p^2 + d.q^2 = 1 ∧ 2*(d.p*d.q) = z ∧ 2*d.a^2 = z
  else
    d.p = 1 ∧ d.q = 0 ∧ d.a^2 = z

/-- With k = 1/2, the radical formula for p and the definition of q
give the required equations. -/
theorem parameters_half {z b p a : ℂ} (hb : b^2 = 1 - z^2)
    (hp : p^2 = (1+b)/2) (hp' : p ≠ 0) (ha : a^2 = z/2) :
    Parameters true z ⟨p,z/(2*p),a⟩ := by
  simp only [Parameters, ite_true]
  refine ⟨?_, by field_simp, by rw [ha]; ring⟩
  have h₁ : 4*(p^2)^2 - 4*p^2 + z^2 = 0 := by
    rw [hp]
    linear_combination hb
  field_simp
  linear_combination h₁

theorem distinct {z : ℂ} (hz : ‖z‖ < 1) (hd : Parameters true z d) :
    d.p^2 ≠ d.q^2 := by
  obtain ⟨hn,hpq,_⟩ := hd
  intro he
  have he' : z^2 = 1 := by
    calc
      z^2 = (d.p^2+d.q^2)^2 - (d.p^2-d.q^2)^2 := by rw [← hpq]; ring
      _ = 1 := by rw [hn, he]; ring
  have hlt : ‖z^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  simp [he'] at hlt

/-- No similarity assumptions are needed for the transfer. The same
change of basis applies to all words at a given nonzero z. -/
theorem transfer {half : Bool} {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ < 1)
    (h : Parameters half z d) (g : Parameters half (z^2) t) :
    ∃ C : Mat, Transfer d t C := by
  have ha : d.a ≠ 0 := by
    intro he
    cases half <;> simp [Parameters, he, Ne.symm hz] at h
  let r := t.a / d.a
  have hs : d.a*r = t.a := by unfold r; field_simp
  have hr : r^2 = z := by
    have ht : t.a^2 = d.a^2*z := by
      cases half with
      | false =>
        obtain ⟨_,_,h₁⟩ := h
        obtain ⟨_,_,h₂⟩ := g
        rw [h₁,h₂]; ring
      | true =>
        obtain ⟨_,_,h₁⟩ := h
        obtain ⟨_,_,h₂⟩ := g
        linear_combination (h₂ - z*h₁) / 2
    unfold r
    rw [div_pow, ht]
    field_simp
  have hr' : r ≠ 0 := by intro he; exact hz (by rw [← hr, he]; norm_num)
  cases half with
  | false =>
    obtain ⟨hp,hq,ha₂⟩ := h
    obtain ⟨hp',hq',_⟩ := g
    have hd : d = ⟨1,0,d.a⟩ := by rw [← hp, ← hq]
    have ht : t = ⟨1,0,t.a⟩ := by rw [← hp', ← hq']
    rw [hd, ht]
    exact ⟨_, transfer_one _ _ r (hr.trans ha₂.symm) hs hr'⟩
  | true =>
    have hd := distinct hz' h
    have ht := distinct (z := z^2) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz' (by decide)) g
    obtain ⟨hn,hpq,ha₂⟩ := h
    obtain ⟨hn',hpq',_⟩ := g
    have hpq₀ : d.p*d.q ≠ 0 := by intro he; exact hz (by rw [← hpq, he, mul_zero])
    refine transfer_half d t r hpq₀ hn hn' hd ht ?_ ?_ hr' hs ?_
    · linear_combination (ha₂ - hpq) / 2
    · linear_combination hr - (hpq + ha₂) / 2
    · rw [hr]
      linear_combination (hpq' - z*hpq) / 2

theorem folding_radius {half : Bool} {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ < 1)
    (h : Parameters half z d) (g : Parameters half (z^2) t) (w : Signs) (hw : Even w.length) :
    spectralRadius ℂ (d.product (insertSigns false w)) = spectralRadius ℂ (t.product w) := by
  obtain ⟨_, hc⟩ := transfer hz hz' h g
  exact hc.radius w hw

/-- Choices of scalar parameters at all points of the punctured disk.
The proof works independently of the choices of square roots. -/
structure Factors where
  data : Bool → ℂ → Data
  valid : ∀ half z, z ≠ 0 → ‖z‖ < 1 → Parameters half z (data half z)

theorem parameters_exist (half : Bool) (z : ℂ) :
    ∃ d : Data, z ≠ 0 → ‖z‖ < 1 → Parameters half z d := by
  cases half with
  | false =>
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    exact ⟨⟨1,0,a⟩, fun _ _ => ⟨rfl,rfl,ha⟩⟩
  | true =>
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (1-z^2) (by decide : 0 < 2)
    obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq ((1+b)/2) (by decide : 0 < 2)
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z/2) (by decide : 0 < 2)
    refine ⟨⟨p,z/(2*p),a⟩,fun hz _ => parameters_half hb hp ?_ ha⟩
    intro hzero
    rw [hzero] at hp
    have he : b = -1 := by linear_combination -2*hp
    rw [he] at hb
    apply pow_ne_zero 2 hz
    linear_combination hb

theorem factors_exist : Nonempty Factors := by
  choose D hD using parameters_exist
  exact ⟨⟨D,hD⟩⟩

namespace Factors

variable (f : Factors)

/-- One row of the factor table before multiplication by its multiplicity.
Use a subtype sum to exhibit squaring as a permutation. -/
def row (half : Bool) (m r : ℕ) (s : ℝ) (w : Signs) : ℝ :=
  ∑ ω : primitiveRoots r ℂ, Real.log
    (spectralRadius ℂ ((f.data half ((s : ℂ)^m * ω.val)).product w)).toReal

theorem row_fold (half : Bool) (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hinv : 2 * 5 ≡ 1 [MOD r]) (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (w : Signs) (hw : Even w.length) :
    f.row half m r s (insertSigns false w) = f.row half m r (s^2) w := by
  unfold row
  apply Fintype.sum_equiv (IsPrimitiveRoot.primitiveRootsPowEquiv hinv)
  intro ω
  have ho := isPrimitiveRoot_of_mem_primitiveRoots ω.property
  let z := (s : ℂ)^m * ω.val
  have hz : z ≠ 0 := mul_ne_zero (pow_ne_zero m (by exact_mod_cast hs.ne')) (ho.ne_zero hr.ne')
  have hn : ‖z‖ < 1 := by
    unfold z
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      Complex.norm_eq_one_of_pow_eq_one ho.pow_eq_one hr.ne', mul_one]
    exact pow_lt_one₀ hs.le hs' hm.ne'
  have ht : ‖z^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (by decide)
  have he := folding_radius hz hn (f.valid half _ hz hn)
    (f.valid half _ (pow_ne_zero 2 hz) ht) w hw
  have hsq : ((↑(s^2 : ℝ) : ℂ)^m * (IsPrimitiveRoot.primitiveRootsPowEquiv hinv ω).val) =
      z^2 := by
    change (↑(s^2 : ℝ) : ℂ)^m * ω.val^2 = ((s : ℂ)^m * ω.val)^2
    rw [Complex.ofReal_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
  rw [hsq, he]

/-- The exact six-row sum in Appendix A. -/
def F (s : ℝ) (w : Signs) : ℝ :=
  2 * f.row true 1 3 s w + f.row false 1 1 s w + f.row false 1 9 s w +
  2 * f.row false 3 1 s w + f.row false 5 1 s w + f.row false 7 3 s w

/-- Lemma A.1. The identity holds throughout the open real interval (0,1). -/
theorem fold (s : ℝ) (hs : 0 < s) (hs' : s < 1) (w : Signs) (hw : Even w.length) :
    f.F s (insertSigns false w) = f.F (s^2) w := by
  unfold F
  rw [f.row_fold true 1 3 (by decide) (by decide) (by decide) s hs hs' w hw,
      f.row_fold false 1 1 (by decide) (by decide) (by decide) s hs hs' w hw,
      f.row_fold false 1 9 (by decide) (by decide) (by decide) s hs hs' w hw,
      f.row_fold false 3 1 (by decide) (by decide) (by decide) s hs hs' w hw,
      f.row_fold false 5 1 (by decide) (by decide) (by decide) s hs hs' w hw,
      f.row_fold false 7 3 (by decide) (by decide) (by decide) s hs hs' w hw]

end Factors

open scoped Matrix.Norms.Operator

theorem Data.product_append (d : Data) (u v : Signs) :
    d.product (u ++ v) = d.product u * d.product v := by
  induction u with
  | nil => simp [Data.product]
  | cons x u ih => simp only [List.cons_append, Data.product, ih, mul_assoc]

theorem Data.product_repeat (d : Data) (w : Signs) (k : ℕ) :
    d.product (List.replicate k w).flatten = d.product w ^ k := by
  induction k with
  | zero => simp [Data.product]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, product_append, ih, pow_succ']

theorem Data.rotate (d : Data) (u v : Signs) :
    spectralRadius ℂ (d.product (u ++ v)) = spectralRadius ℂ (d.product (v ++ u)) := by
  have he (a b : Mat) : spectrum ℂ (a*b) = spectrum ℂ (b*a) := by
    ext z
    by_cases hz : z = 0
    · simp [hz, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
      tauto
    · exact spectrum.unit_mem_mul_comm (r := Units.mk0 z hz)
  rw [product_append, product_append, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, he]

theorem radius_pow (a : Mat) (k : ℕ) :
    spectralRadius ℂ (a ^ k) = (spectralRadius ℂ a)^k := by
  refine le_antisymm ?_ (spectrum.spectralRadius_pow_le' a k)
  obtain ⟨z,hz,he⟩ := spectrum.exists_nnnorm_eq_spectralRadius (a^k)
  rw [spectrum.map_pow] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rw [← he, nnnorm_pow, ENNReal.coe_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂_of_le y hy le_rfl

namespace Factors

variable (f : Factors)

theorem rotate (s : ℝ) (u v : Signs) : f.F s (u ++ v) = f.F s (v ++ u) := by
  simp only [F, row, Data.rotate _ u v]

theorem empty (s : ℝ) : f.F s [] = 0 := by
  simp [F, row, Data.product, spectrum.spectralRadius_one]

theorem repetitions (s : ℝ) (w : Signs) (k : ℕ) :
    f.F s (List.replicate k w).flatten = k * f.F s w := by
  simp only [F, row, Data.product_repeat, radius_pow, ENNReal.toReal_pow,
    Real.log_pow, ← Finset.mul_sum]
  ring

end Factors
end StrictStability.Folding.Identity
