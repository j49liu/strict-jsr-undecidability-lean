module

public import StrictStability.GaloisPolynomial
public import StrictStability.Approach
public import StrictStability.FoldingRealization
public import Mathlib.Topology.Algebra.Polynomial

/-! The rational polynomial family of folding matrices. We use a fixed
basis change only for the estimates, and return to the coordinate
projection to obtain a family of rational detectors. -/

@[expose] public section
noncomputable section
open Filter Polynomial
open scoped Matrix.Norms.Operator Topology

namespace StrictStability.Descent
open Folding Coding
variable {d : Type} [Fintype d] [DecidableEq d] {Q : ℝ → Bool → Matrix d d ℝ}

omit [Fintype d] [DecidableEq d] in
theorem PolyRat.rational (h : PolyRat Q) (x : ℚ) (b : Bool) : RationalMatrix (Q x b) := by
  intro j k
  obtain ⟨p,hp⟩ := h b j k
  exact ⟨p.eval x,(hp x).trans (eval_map_apply (algebraMap ℚ ℝ) x)⟩

omit [Fintype d] [DecidableEq d] in
theorem PolyRat.tendsto (h : PolyRat Q) (b : Bool) :
    Tendsto (fun n => Q (shrink n) b) atTop (𝓝 (Q 0 b)) := by
  apply matrix_limit
  intro j k
  obtain ⟨p,hp⟩ := h b j k
  simp only [hp]
  exact ((p.map (algebraMap ℚ ℝ)).continuous.tendsto 0).comp shrink_limit

omit [Fintype d] [DecidableEq d] in
theorem PolyRat.real (h : PolyRat Q) : PolyEntries Q := by
  intro b j k
  obtain ⟨p,hp⟩ := h b j k
  exact ⟨_,hp⟩

theorem PolyRat.conjugate (h : PolyRat Q) (i : d) :
    PolyEntries (fun t => Coding.conjugate (Q t) (basis i)) := by
  intro b j k
  exact polynomial_change h.real _ _ _ _ _

omit [Fintype d] in
theorem single_scale (i : d) : Matrix.single i i (1:ℝ) = Coding.scale i 0 := by
  ext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · simp [hk, Coding.scale]
    simp [Coding.scale, Ne.symm hk]
  by_cases hk : j = k
  · subst k
    simp [Coding.scale,hj, Ne.symm hj]
  simp [Coding.scale, Ne.symm hj,hk]

/-- A change of coordinates only changes all word norms by fixed factors. -/
theorem pullback_detection {ι : Type} {A : ι → Matrix d d ℝ} {F : List ι → Prop}
    (S : (Matrix d d ℝ)ˣ) (h : Detects (conjugate A S) F) : Detects A F := by
  let B := conjugate A S
  let L := 1 + ‖(S : Matrix d d ℝ)‖ * ‖(↑S⁻¹ : Matrix d d ℝ)‖
  have hl : 0 < L := by unfold L; positivity
  have hab (w : List ι) : ‖word B w‖ ≤ L * ‖word A w‖ := by
    rw [conjugate_word]
    exact (norm_similarity _ _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hba (w : List ι) : ‖word A w‖ ≤ L * ‖word B w‖ := by
    have he := norm_similarity S⁻¹ (word B w)
    rw [inv_inv,conjugate_word,← mul_assoc, Units.inv_mul_cancel_left,
      mul_assoc,Units.inv_mul,mul_one] at he
    rw [conjugate_word]
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold L
    rw [mul_comm]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨C,hC,hb⟩ := h.bounded
  obtain ⟨c,hc,hu⟩ := h.lower
  refine ⟨h.factorial,⟨L*C,mul_pos hl hC,fun w => ?_⟩,
    ⟨c/L,div_pos hc hl,fun w hw => ?_⟩,?_⟩
  · exact (hba w).trans (mul_le_mul_of_nonneg_left (hb w) hl.le)
  · rw [div_le_iff₀ hl,mul_comm]
    exact (hu w hw).trans (hab w)
  intro δ hδ n
  obtain ⟨k,hk⟩ := h.defects (δ / L) (div_pos hδ hl) n
  refine ⟨k,fun bs hn hw => hk bs hn ?_⟩
  rw [div_le_iff₀ hl,mul_comm]
  exact hw.trans (hba _)

theorem radius_basis (A : Bool → Matrix d d ℝ) (i : d) (w : List Bool) :
    spectralRadius ℂ ((word (conjugate A (basis i)) w).map Complex.ofReal) =
      spectralRadius ℂ ((word A w).map Complex.ofReal) := by
  apply radius_word _ _ (basis i)⁻¹
  intro b
  rw [inv_inv]
  rfl

omit [DecidableEq d] in
/-- Every entry has a bounded divided difference near zero. -/
theorem PolyEntries.linear_bound (h : PolyEntries Q) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ →
      ∀ b j k, |Q t b j k - Q 0 b j k| ≤ M*t := by
  choose p hp using h
  let f (u : Bool × d × d) (t : ℝ) := |(p u.1 u.2.1 u.2.2).divX.eval t|
  have hf (u : Bool × d × d) (t : ℝ) : 0 ≤ f u t := abs_nonneg _
  let M := 1 + ∑ u, f u 0
  have hm : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun u _ => hf u _))
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u, f u t < M := by
    apply eventually_all.mpr
    intro u
    have hu : f u 0 < M := lt_of_le_of_lt
      (Finset.single_le_sum (f := fun j => f j 0) (fun j _ => hf _ _) (Finset.mem_univ u))
      (lt_add_of_pos_left _ zero_lt_one)
    exact ((p u.1 u.2.1 u.2.2).divX.continuous.abs.tendsto 0).eventually
      (gt_mem_nhds hu)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨M,δ,hm,hδ,fun t ht htd b j k => ?_⟩
  have hu : ∀ u, f u t < M := hball (by simpa [Real.dist_eq,abs_of_nonneg ht] using htd)
  have hx := congrArg (Polynomial.eval t) (divX_mul_X_add (p b j k))
  simp only [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at hx
  rw [hp, hp, ← eq_sub_of_add_eq hx, abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right (hu (b,j,k)).le ht

/-- The rational square roots of the successive parameters. -/
def orbitRat (x : ℚ) : ℕ → ℚ
  | 0 => x
  | n+1 => (orbitRat x n)^2

theorem orbitRat_pow (x : ℚ) (n : ℕ) :
    (orbitRat x n:ℝ)^2 = parameterAt ((x:ℝ)^2) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbitRat,Rat.cast_pow,ih,parameterAt]

theorem orbitRat_bounds {x : ℚ} (hx : 0 < (x:ℝ)) (hx' : (x:ℝ) ≤ 1/2) (n : ℕ) :
    0 < (orbitRat x n:ℝ) ∧ (orbitRat x n:ℝ) ≤ (x:ℝ) ∧ (orbitRat x n:ℝ) ≤ (1/2:ℝ)^n := by
  induction n with
  | zero => exact ⟨hx,le_rfl,by rw [pow_zero]; exact hx'.trans (by norm_num)⟩
  | succ n ih =>
    obtain ⟨h,h',h''⟩ := ih
    have hs := h'.trans hx'
    rw [orbitRat,Rat.cast_pow,pow_two,pow_succ]
    exact ⟨mul_pos h h, (mul_le_of_le_one_right h.le (hs.trans (by norm_num))).trans h',
      mul_le_mul h'' hs h.le (by positivity)⟩

private theorem ratio_control {M z u v t p : ℝ} (hm : 0 < M) (hz : 0 < z) (hp : 0 ≤ p)
    (h : t ≤ p) (hv : z ≤ v) (hu : |u-2*z| ≤ M*t) (hw : |v-2*z| ≤ M*t) :
    u ≤ Real.exp (2*M/z*p) * v := by
  have hs : 0 ≤ 2*M/z*p := by positivity
  calc
    u ≤ v + 2*M*p := by
      linarith [(abs_le.mp hu).2,(abs_le.mp hw).1,mul_le_mul_of_nonneg_left h hm.le]
    _ = v + 2*M/z*p*z := by field_simp
    _ ≤ v + 2*M/z*p*v := by gcongr
    _ = (2*M/z*p+1)*v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (hz.le.trans hv)

def LogIdentity (f : Identity.Factors) (Q : ℝ → Bool → Matrix d d ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℚ, 0 < (x:ℝ) → (x:ℝ) < δ → ∀ w : List Bool,
    Real.log (spectralRadius ℂ ((word (Q x) w).map Complex.ofReal)).toReal =
      f.F ((x:ℝ)^2) w

/-- After a fixed similarity the common constant term is uniform.
Bounded divided differences give the row ratio at every scale. -/
theorem detects_near_zero (i : d) (hp : PolyRat Q) (hz : ∀ b, Q 0 b = Matrix.single i i 1)
    (f : Identity.Factors) (hlog : LogIdentity f Q) (hc : CutEstimates f.potential)
    (hpc : PieceCount) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℚ, 0 < (x:ℝ) → (x:ℝ) < δ →
      Detects (Q x) Paperfolding.Factor := by
  let _ : Nonempty d := ⟨i⟩
  let H (t : ℝ) := conjugate (Q t) (basis i)
  let z : ℝ := (1/2) / Fintype.card d
  have hzp : 0 < z := by unfold z; positivity
  have hbase (b : Bool) (j k : d) : H 0 b j k = 2*z := by
    simp only [H,conjugate,hz,single_scale,uniform,filler,Matrix.of_apply,z]
    ring
  obtain ⟨M,δ,hm,hδ,hl⟩ := (hp.conjugate i).linear_bound
  obtain ⟨η,hη,hr⟩ := hlog
  refine ⟨min δ (min η (min (1/2) (min (1/10^40) (z/M)))), by positivity,?_⟩
  intro x hx hx'
  simp only [lt_min_iff] at hx'
  obtain ⟨h1,h2,h3,h4,h5⟩ := hx'
  have hs : Folding.Small ((x:ℝ)^2) := by
    refine ⟨pow_pos hx _,?_⟩
    rw [pow_two]
    exact (mul_le_of_le_one_right hx.le (h3.le.trans (by norm_num))).trans h4.le
  let A (n : ℕ) := H (orbitRat x n)
  have hb := orbitRat_bounds hx h3.le
  have hdiff (n : ℕ) (b : Bool) (j k : d) :
      |A n b j k - 2*z| ≤ M * (orbitRat x n:ℝ) := by
    rw [← hbase b j k]
    exact hl _ (hb n).1.le ((hb n).2.1.trans_lt h1) b j k
  have hlow (n : ℕ) (b : Bool) (j k : d) : z ≤ A n b j k := by
    have ht := (lt_div_iff₀ hm).mp ((hb n).2.1.trans_lt h5)
    linarith [(abs_le.mp (hdiff n b j k)).1]
  have hmodel : f.Model ((x:ℝ)^2) (2*M/z) A := by
    refine ⟨by positivity, fun n b j k => hzp.le.trans (hlow n b j k),?_,?_,?_⟩
    · intro n b j
      calc
        (1:ℝ)/2 = ∑ _k : d, z := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,z]
          field_simp
        _ ≤ _ := Finset.sum_le_sum (fun k _ => hlow n b j k)
    · intro n b j k l
      exact ratio_control hm hzp (by positivity) (hb n).2.2 (hlow n b k l)
        (hdiff n b j l) (hdiff n b k l)
    · intro n w
      unfold A H
      rw [radius_basis,hr _ (hb n).1 ((hb n).2.1.trans_lt h2),orbitRat_pow]
  have hd := detects_of_coefficient_cuts (f.represents hs) hc hpc (f.estimates hs hc hmodel)
  exact pullback_detection (basis i) hd

theorem approaches_of_polynomial (i : d) (hp : PolyRat Q) (hz : ∀ b, Q 0 b = Matrix.single i i 1)
    (f : Identity.Factors) (hlog : LogIdentity f Q) (hc : CutEstimates f.potential)
    (hpc : PieceCount) : Approaches Paperfolding.Factor := by
  obtain ⟨δ,hδ,hd⟩ := detects_near_zero i hp hz f hlog hc hpc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (shrink_limit.eventually (gt_mem_nhds hδ))
  have hdet (n : ℕ) := hd (shrink (n+N)) (shrink_pos _) (hN _ (Nat.le_add_left N n))
  refine ⟨d,inferInstance,inferInstance,i,fun n => Q (shrink (n+N)),
    fun _ => hp.rational _,fun n => (hdet n).folding_boundary.2,hdet,?_⟩
  intro b
  rw [← single_scale,← hz b]
  exact (tendsto_add_atTop_iff_nat N).mpr (hp.tendsto b)

/-- The folding track needs just the equivariant family before descent,
the word identities at small rational arguments, and the cut estimates. -/
theorem approaches_of_equivariant {K : Type} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] [Algebra K ℂ]
    (ρ : G K →* Equiv.Perm d) (i : d) (hi : ∀ g, ρ g i = i)
    (V : K → Bool → Matrix d d K) (hpoly : PolyEntries V)
    (hzero : ∀ b, V 0 b = Matrix.single i i 1)
    (hequiv : ∀ x : ℚ, ∀ b, Equivariant ρ (V (algebraMap ℚ K x) b))
    (f : Identity.Factors)
    (hlog : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℚ, 0 < (x:ℝ) → (x:ℝ) < δ → ∀ w : List Bool,
      Real.log (spectralRadius ℂ ((w.map (V (algebraMap ℚ K x))).prod.map
        (algebraMap K ℂ))).toReal = f.F ((x:ℝ)^2) w)
    (hc : CutEstimates f.potential) (hpc : PieceCount) : Approaches Paperfolding.Factor := by
  obtain ⟨Q,hp,hz,hr⟩ := polynomial_descent ρ i hi V hpoly hzero hequiv
  obtain ⟨δ,hδ,h⟩ := hlog
  apply approaches_of_polynomial i hp hz f _ hc hpc
  refine ⟨δ,hδ,fun x hx hx' w => ?_⟩
  rw [hr,h x hx hx']

end StrictStability.Descent
