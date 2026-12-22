module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Rational descent of an equivariant matrix family. We use the linear
independence of field automorphisms to choose one basis of invariant
vectors, independently of the matrix and the parameter. -/

@[expose] public section
noncomputable section
open Module
namespace StrictStability.Descent

variable {K d : Type} [Field K] [Algebra ℚ K] [Fintype d] [DecidableEq d]

abbrev G (K : Type) [Field K] [Algebra ℚ K] := K ≃ₐ[ℚ] K

theorem independent (K : Type) [Field K] [Algebra ℚ K] :
    LinearIndependent K (fun g : G K => (fun x : K => g x)) := by
  let f : G K → (K →* K) := fun g => ⟨⟨g, map_one g⟩, map_mul g⟩
  have hf : Function.Injective f := by
    intro g h he
    ext x
    exact DFunLike.congr_fun he x
  exact (linearIndependent_monoidHom K K).comp f hf

variable (ρ : G K →* Equiv.Perm d) (i : d)

def Fixed (v : d → K) := ∀ g j, v (ρ g j) = g (v j)

def candidates : Set (d → K) :=
  { v | Fixed ρ v ∧ (v = Pi.single i 1 ∨ v i = 0) }

omit [Fintype d] in
theorem first_mem (hi : ∀ g, ρ g i = i) : Pi.single i 1 ∈ candidates ρ i := by
  refine ⟨?_,Or.inl rfl⟩
  intro g j
  have he : ρ g j = i ↔ j = i := by
    simpa only [hi] using ((ρ g).injective.eq_iff (a := j) (b := i))
  by_cases hj : j = i
  · subst j; simp [hi]
  simp [hj,he]

variable [FiniteDimensional ℚ K]

def orbit (j : d) (x : K) : d → K :=
  ∑ g : G K, g x • Pi.single (ρ g j) (1:K)

omit [Fintype d] in
theorem orbit_fixed (j : d) (x : K) : Fixed ρ (orbit ρ j x) := by
  intro g k
  simp only [orbit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,map_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  change _ = (g * h) x * (if ρ g k = ρ (g * h) j then 1 else 0)
  rw [map_mul, AlgEquiv.mul_apply, map_mul, Equiv.Perm.mul_apply]
  simp only [(ρ g).injective.eq_iff]
  split <;> simp

omit [Fintype d] in
theorem orbit_mem (hi : ∀ g, ρ g i = i) {j : d} (hj : j ≠ i) (x : K) :
    orbit ρ j x ∈ candidates ρ i := by
  refine ⟨orbit_fixed _ _ _,Or.inr ?_⟩
  rw [orbit, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro g _
  have hne : i ≠ ρ g j := fun h => hj ((ρ g).injective (h.symm.trans (hi g).symm))
  simp [hne]

omit [Fintype d] in
theorem single_in_span (hi : ∀ g, ρ g i = i) (j : d) :
    Pi.single j (1:K) ∈ Submodule.span K (candidates ρ i) := by
  by_cases hj : j = i
  · subst j
    exact Submodule.subset_span (first_mem ρ i hi)
  by_contra hn
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let c (g : G K) := f (Pi.single (ρ g j) 1)
  have hu : ∑ g : G K, c g • (fun x : K => g x) = 0 := by
    funext x
    have hv : f (orbit ρ j x) = 0 := by
      rw [← Submodule.mem_bot K, ← he]
      exact ⟨_,Submodule.subset_span (orbit_mem ρ i hi hj x),rfl⟩
    simp only [orbit, map_sum, map_smul,smul_eq_mul] at hv
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c,Pi.zero_apply]
    simpa only [mul_comm] using hv
  have hzero := Fintype.linearIndependent_iff.mp (independent K) c hu 1
  exact hf (by simpa [c] using hzero)

theorem span_candidates (hi : ∀ g, ρ g i = i) : Submodule.span K (candidates ρ i) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun K d).span_eq,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  rw [Pi.basisFun_apply]
  exact single_in_span _ _ hi j

theorem basis_of_fixed (hi : ∀ g, ρ g i = i) :
    ∃ B : Basis d K (d → K), (∀ j, Fixed ρ (B j)) ∧ B i = Pi.single i 1 ∧
      ∀ j, j ≠ i → B j i = 0 := by
  have hs : LinearIndepOn K id {(Pi.single i 1 : d → K)} := by
    apply (linearIndepOn_singleton_iff K).mpr
    intro he
    have := congrFun he i
    simp at this
  obtain ⟨s,hsub,he,hspan,hli⟩ := exists_linearIndepOn_id_extension hs
    (Set.singleton_subset_iff.mpr (first_mem ρ i hi))
  let v : s → (d → K) := fun a => a.val
  have hv : Set.range v = s := by ext x; simp [v]
  have hb : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [hv, ← span_candidates ρ i hi]
    exact Submodule.span_le.mpr hspan
  let B : Basis s K (d → K) := Basis.mk (v := v) hli hb
  let p : s := ⟨Pi.single i 1,he (Set.mem_singleton _)⟩
  let e := B.indexEquiv (Pi.basisFun K d)
  let u := e.trans (Equiv.swap (e p) i)
  have hu : u p = i := Equiv.swap_apply_left _ _
  have heq (j : d) : (B.reindex u) j = (u.symm j).val := by
    rw [Basis.reindex_apply]
    exact Basis.mk_apply (v := v) hli hb _
  refine ⟨B.reindex u,fun j => ?_,?_,?_⟩
  · rw [heq]
    exact (hsub (u.symm j).property).1
  · rw [heq, ← hu, u.symm_apply_apply, hu]
  intro j hj
  rw [heq]
  refine (hsub (u.symm j).property).2.resolve_left ?_
  intro hx
  have hh : u.symm j = p := Subtype.ext hx
  exact hj ((u.symm_apply_eq.mp hh).trans hu)

omit [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem basis_matrix (B : Basis d K (d → K)) :
    ∃ S : (Matrix d d K)ˣ, ∀ j k, (S : Matrix d d K) j k = B k j := by
  let A : Matrix d d K := Matrix.of fun j k => B k j
  let C : Matrix d d K := Matrix.of fun j k => B.repr (Pi.single k 1) j
  have h : A * C = 1 := by
    ext j k
    have he := congrFun (B.sum_repr (Pi.single k 1)) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    rw [Matrix.mul_apply,Matrix.one_apply]
    simpa only [A,C,Matrix.of_apply,mul_comm,Pi.single_apply] using he
  exact ⟨⟨A,C,h,mul_eq_one_comm.mp h⟩,fun _ _ => rfl⟩

omit [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem commutes (A : Matrix d d K) (hcol : ∀ j, A j i = (Pi.single i 1 : d → K) j)
    (hrow : ∀ j, j ≠ i → A i j = 0) :
    A * Matrix.single i i 1 = Matrix.single i i 1 * A := by
  ext j k
  by_cases he : k = i
  · subst k
    rw [Matrix.mul_single_apply_same,mul_one,hcol]
    by_cases hj : j = i
    · subst j
      rw [Matrix.single_mul_apply_same,hcol,one_mul]
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hj]
    simp [hj]
  rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ he]
  by_cases hj : j = i
  · subst j
    rw [Matrix.single_mul_apply_same, hrow k he, mul_zero]
  rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hj]

def Equivariant (A : Matrix d d K) := ∀ g j k, A (ρ g j) (ρ g k) = g (A j k)

omit [FiniteDimensional ℚ K] [DecidableEq d] in
theorem fixed_product {A B : Matrix d d K} (ha : Equivariant ρ A)
    (hb : ∀ g j k, B (ρ g j) k = g (B j k)) (g : G K) (j k : d) :
    (A * B) (ρ g j) k = g ((A * B) j k) := by
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  symm
  apply Fintype.sum_equiv (ρ g)
  intro l
  rw [map_mul,ha,hb]

omit [FiniteDimensional ℚ K] in
theorem descent_fixed (S : (Matrix d d K)ˣ)
    (hs : ∀ g j k, (S : Matrix d d K) (ρ g j) k = g ((S : Matrix d d K) j k))
    {A : Matrix d d K} (ha : Equivariant ρ A) (g : G K) :
    let Q := (↑S⁻¹ : Matrix d d K) * A * (S : Matrix d d K)
    Q.map g = Q := by
  intro Q
  have he : (S : Matrix d d K) * Q = A * (S : Matrix d d K) := by
    simp [Q,mul_assoc]
  have hu : (S : Matrix d d K) * Q.map g = (S : Matrix d d K) * Q := by
    ext j k
    obtain ⟨l,rfl⟩ := (ρ g).surjective j
    rw [he, fixed_product ρ ha hs, ← he, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    simp only [Matrix.map_apply, hs, map_mul]
  have := congrArg ((↑S⁻¹ : Matrix d d K) * ·) hu
  simpa only [Units.inv_mul_cancel_left] using this

variable [IsGalois ℚ K]

theorem exists_basis (hi : ∀ g, ρ g i = i) :
    ∃ S : (Matrix d d K)ˣ,
      (S : Matrix d d K) * Matrix.single i i 1 = Matrix.single i i 1 * (S : Matrix d d K) ∧
      ∀ A : Matrix d d K, (∀ g j l, A (ρ g j) (ρ g l) = g (A j l)) →
        ∀ j l, ∃ q : ℚ, ((↑S⁻¹ : Matrix d d K) * A * (S : Matrix d d K)) j l =
          algebraMap ℚ K q := by
  obtain ⟨B,hB,hfirst,hrow⟩ := basis_of_fixed ρ i hi
  obtain ⟨S,hs⟩ := basis_matrix B
  refine ⟨S,commutes i _ (by intro j; rw [hs,hfirst]) (by simpa only [hs] using hrow),?_⟩
  intro A ha j l
  have hv (g : G K) (u v : d) :
      (S : Matrix d d K) (ρ g u) v = g ((S : Matrix d d K) u v) := by
    rw [hs,hs,hB v g u]
  have hmem := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    (((↑S⁻¹ : Matrix d d K) * A * (S : Matrix d d K)) j l)).mpr
    (fun g => congrArg (fun M : Matrix d d K => M j l) (descent_fixed ρ S hv ha g))
  exact hmem.imp (fun _ => Eq.symm)

end StrictStability.Descent
