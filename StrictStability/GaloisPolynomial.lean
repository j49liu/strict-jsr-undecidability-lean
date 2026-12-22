module

public import StrictStability.GaloisDescent
public import StrictStability.Spectral
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial descent from a finite Galois extension of the rationals.
The coefficients descend because the values at rational arguments do.
The same similarity identifies the spectra for every matrix word. -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Matrix.Norms.Operator

namespace StrictStability.Descent

variable {K d : Type} [Field K] [Algebra ℚ K] [Fintype d] [DecidableEq d]
variable [FiniteDimensional ℚ K] [IsGalois ℚ K]

theorem polynomial_lifts (p : Polynomial K)
    (h : ∀ x : ℚ, ∃ q : ℚ, p.eval (algebraMap ℚ K x) = algebraMap ℚ K q) :
    ∃ q : Polynomial ℚ, q.map (algebraMap ℚ K) = p := by
  apply (mem_lifts _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro n
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro g
  let f := g.toAlgHom.toRingHom
  have he : p.map f = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (algebraMap ℚ K).injective).mono ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨q,hq⟩ := h x
    have hf (y : ℚ) : f (algebraMap ℚ K y) = algebraMap ℚ K y := g.commutes _
    change eval _ (p.map f) = _
    have hu := eval_map_apply (p := p) f (algebraMap ℚ K x)
    rw [hq]
    rwa [hf,hq,hf] at hu
  change f (p.coeff n) = _
  rw [← coeff_map, he]

def PolyEntries (V : K → Bool → Matrix d d K) : Prop :=
  ∀ b j k, ∃ p : Polynomial K, ∀ x, V x b j k = p.eval x

def PolyRat (Q : ℝ → Bool → Matrix d d ℝ) : Prop :=
  ∀ b j k, ∃ p : Polynomial ℚ, ∀ x, Q x b j k = (p.map (algebraMap ℚ ℝ)).eval x

omit [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K] [DecidableEq d] in
theorem polynomial_change {V : K → Bool → Matrix d d K} (h : PolyEntries V)
    (U S : Matrix d d K) (b : Bool) (j k : d) :
    ∃ p : Polynomial K, ∀ x, (U * V x b * S) j k = p.eval x := by
  choose p hp using h b
  refine ⟨∑ l, (∑ r, C (U j r) * p r l) * C (S l k), ?_⟩
  intro x
  simp only [Matrix.mul_apply,hp,eval_finsetSum,eval_mul,eval_C]

theorem descended_entries (ρ : G K →* Equiv.Perm d) (i : d) (hi : ∀ g, ρ g i = i)
    (V : K → Bool → Matrix d d K) (hp : PolyEntries V)
    (he : ∀ x : ℚ, ∀ b, Equivariant ρ (V (algebraMap ℚ K x) b)) :
    ∃ (S : (Matrix d d K)ˣ) (p : Bool → d → d → Polynomial ℚ),
      (S : Matrix d d K) * Matrix.single i i 1 = Matrix.single i i 1 * (S : Matrix d d K) ∧
      ∀ b j k x, ((↑S⁻¹ : Matrix d d K) * V x b * (S : Matrix d d K)) j k =
        ((p b j k).map (algebraMap ℚ K)).eval x := by
  obtain ⟨S,hs,ht⟩ := exists_basis ρ i hi
  have hu (b : Bool) (j k : d) : ∃ q : Polynomial ℚ,
      ∀ x, ((↑S⁻¹ : Matrix d d K) * V x b * (S : Matrix d d K)) j k =
        (q.map (algebraMap ℚ K)).eval x := by
    obtain ⟨p,hp⟩ := polynomial_change hp (↑S⁻¹) (↑S) b j k
    have hq (x : ℚ) : ∃ q : ℚ, p.eval (algebraMap ℚ K x) = algebraMap ℚ K q := by
      rw [← hp]
      exact ht _ (he x b) _ _
    obtain ⟨q,hq'⟩ := polynomial_lifts p hq
    exact ⟨q,fun x => by rw [hq',hp]⟩
  choose p hu' using hu
  exact ⟨S,p,hs,hu'⟩

variable [Algebra K ℂ]

omit [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K] in
theorem radius_word (A : Bool → Matrix d d ℝ) (V : Bool → Matrix d d K) (S : (Matrix d d K)ˣ)
    (h : ∀ b, (A b).map Complex.ofReal =
      ((↑S⁻¹ : Matrix d d K) * V b * (S : Matrix d d K)).map (algebraMap K ℂ))
    (w : List Bool) : spectralRadius ℂ ((word A w).map Complex.ofReal) =
      spectralRadius ℂ ((w.map V).prod.map (algebraMap K ℂ)) := by
  let T : (Matrix d d ℂ)ˣ := Units.map (algebraMap K ℂ).mapMatrix.toMonoidHom S
  have hw : (word A w).map Complex.ofReal =
      ((↑S⁻¹ : Matrix d d K) * (w.map V).prod * (S : Matrix d d K)).map (algebraMap K ℂ) := by
    induction w with
    | nil =>
      simp only [word_nil,List.map_nil,List.prod_nil,mul_one,Units.inv_mul]
      rw [Matrix.map_one _ (by simp) (by simp),Matrix.map_one _ (by simp) (by simp)]
    | cons b w ih =>
      rw [word_cons,List.map_cons,List.prod_cons]
      have hm : (A b * word A w).map Complex.ofReal =
          (A b).map Complex.ofReal * (word A w).map Complex.ofReal :=
        Matrix.map_mul (f := Complex.ofRealHom)
      rw [hm,ih,h,← Matrix.map_mul]
      simp only [mul_assoc,Units.mul_inv_cancel_left]
  rw [hw,Matrix.map_mul,Matrix.map_mul]
  change spectralRadius ℂ ((↑T⁻¹ : Matrix d d ℂ) *
    (w.map V).prod.map (algebraMap K ℂ) * (T : Matrix d d ℂ)) = _
  rw [spectralRadius_eq_of_unital,spectralRadius_eq_of_unital,spectrum.units_conjugate']

theorem polynomial_descent (ρ : G K →* Equiv.Perm d) (i : d) (hi : ∀ g, ρ g i = i)
    (V : K → Bool → Matrix d d K) (hpoly : PolyEntries V)
    (hzero : ∀ b, V 0 b = Matrix.single i i 1)
    (hequiv : ∀ x : ℚ, ∀ b, Equivariant ρ (V (algebraMap ℚ K x) b)) :
    ∃ Q : ℝ → Bool → Matrix d d ℝ, PolyRat Q ∧ (∀ b, Q 0 b = Matrix.single i i 1) ∧
      ∀ x : ℚ, ∀ w : List Bool, spectralRadius ℂ ((word (Q x) w).map Complex.ofReal) =
        spectralRadius ℂ ((w.map (V (algebraMap ℚ K x))).prod.map (algebraMap K ℂ)) := by
  obtain ⟨S,p,hs,hp⟩ := descended_entries ρ i hi V hpoly hequiv
  let Q (t : ℝ) (b : Bool) := Matrix.of fun j k =>
    ((p b j k).map (algebraMap ℚ ℝ)).eval t
  have hq (x : ℚ) (b : Bool) :
      (Q x b).map Complex.ofReal =
      ((↑S⁻¹ : Matrix d d K) * V (algebraMap ℚ K x) b * (S : Matrix d d K)).map
        (algebraMap K ℂ) := by
    ext j k
    rw [Matrix.map_apply, Matrix.map_apply, hp, eval_map_apply]
    change Complex.ofRealHom (((p b j k).map (algebraMap ℚ ℝ)).eval
      (algebraMap ℚ ℝ x)) = _
    rw [eval_map_apply, RingHom.map_rat_algebraMap,RingHom.map_rat_algebraMap]
  refine ⟨Q,fun b j k => ⟨p b j k,fun _ => rfl⟩,?_,fun x => radius_word _ _ S (hq x)⟩
  intro b
  have he := hq 0 b
  rw [Rat.cast_zero, map_zero, hzero, mul_assoc, ← hs, Units.inv_mul_cancel_left,
    Matrix.map_single, map_one] at he
  have hu : (Matrix.single i i (1:ℝ)).map Complex.ofReal = Matrix.single i i (1:ℂ) := by
    change (Matrix.single i i (1:ℝ)).map Complex.ofRealHom = _
    simpa only [map_one] using Matrix.map_single i i (1:ℝ) Complex.ofRealHom
  rw [← hu] at he
  exact Matrix.ext fun j k => Complex.ofReal_injective
    (congrArg (fun M : Matrix d d ℂ => M j k) he)

end StrictStability.Descent
