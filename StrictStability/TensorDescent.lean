module

public import StrictStability.ComplexTensor
public import StrictStability.GaloisPolynomial
public import StrictStability.FoldingIdentity
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-! # Tensor representations over a cyclotomic field

A representation has a distinguished coordinate and a permutation action
of the field automorphisms. Both are retained under products of rows. -/

@[expose] public section
noncomputable section
open scoped Kronecker
namespace StrictStability.Folding.Realization
open Descent Matrix

variable (K : Type) [Field K] [Algebra ℚ K] [Algebra K ℂ]

def Rep (n : ℕ) (F : ℚ → Signs → ℝ) : Prop :=
  ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (ρ : G K →* Equiv.Perm d) (i : d)
    (V : K → Bool → Matrix d d K), Fintype.card d = n ∧ (∀ g, ρ g i = i) ∧
    PolyEntries V ∧ (∀ b, V 0 b = single i i 1) ∧
    (∀ x : ℚ, ∀ b, Equivariant ρ (V (algebraMap ℚ K x) b)) ∧
    ∀ x : ℚ, 0 < (x:ℝ) → (x:ℝ) < 1 → ∀ w : Signs,
      radius ((w.map (V (algebraMap ℚ K x))).prod.map (algebraMap K ℂ)) = Real.exp (F x w)

variable {K} {d e : Type}

def pairAction (ρ : G K →* Equiv.Perm d) (τ : G K →* Equiv.Perm e) :
    G K →* Equiv.Perm (d × e) where
  toFun g := Equiv.prodCongr (ρ g) (τ g)
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp

variable [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]

omit [Algebra ℚ K] in
theorem pair_word (A : Bool → Matrix d d K) (B : Bool → Matrix e e K) (w : Signs) :
    (w.map (fun b => A b ⊗ₖ B b)).prod.map (algebraMap K ℂ) =
      (w.map A).prod.map (algebraMap K ℂ) ⊗ₖ (w.map B).prod.map (algebraMap K ℂ) := by
  have he : (w.map (fun b => A b ⊗ₖ B b)).prod = (w.map A).prod ⊗ₖ (w.map B).prod := by
    induction w with
    | nil => simp only [List.map_nil,List.prod_nil,one_kronecker_one]
    | cons b w ih => simp only [List.map_cons,List.prod_cons,ih,mul_kronecker_mul]
  rw [he]
  ext i j
  simp

theorem Rep.add {m n : ℕ} {F H : ℚ → Signs → ℝ} (h : Rep K m F) (g : Rep K n H) :
    Rep K (m*n) (fun x w => F x w + H x w) := by
  obtain ⟨D,_,_,ρ,i,V,hm,hi,hv,hz,ha,hr⟩ := h
  obtain ⟨E,_,_,τ,j,W,hn,hj,hw,hy,hb,hs⟩ := g
  let _ : Nonempty D := ⟨i⟩
  let _ : Nonempty E := ⟨j⟩
  refine ⟨D × E,inferInstance,inferInstance,pairAction ρ τ,(i,j),
    fun x b => V x b ⊗ₖ W x b,by simp [hm,hn],?_,?_,?_,?_,?_⟩
  · intro σ
    exact Prod.ext (hi σ) (hj σ)
  · rintro b ⟨a,c⟩ ⟨l,t⟩
    obtain ⟨p,hp⟩ := hv b a l
    obtain ⟨q,hq⟩ := hw b c t
    exact ⟨p*q,fun x => by simp [hp,hq]⟩
  · intro b
    simp only [hz,hy,single_kronecker_single,mul_one]
  · intro x b σ a c
    change V _ b (ρ σ a.1) (ρ σ c.1) * W _ b (τ σ a.2) (τ σ c.2) = σ (V _ b a.1 c.1 * W _ b a.2 c.2)
    rw [ha x b σ,hb x b σ,map_mul]
  · intro x hx hx' w
    dsimp only
    rw [pair_word,radius_pair,hr x hx hx',hs x hx hx',Real.exp_add]

/-- Each field automorphism permutes the primitive roots in one row. -/
abbrev Roots (K : Type) [Field K] (r : ℕ) := ↥(primitiveRoots r K)

variable {r : ℕ}

def permute (hr : 0 < r) (g : G K) (z : Roots K r) : Roots K r :=
  ⟨g z.val,(mem_primitiveRoots hr).mpr
    ((isPrimitiveRoot_of_mem_primitiveRoots z.property).map_of_injective g.injective)⟩

def rootPerm (hr : 0 < r) (g : G K) : Equiv.Perm (Roots K r) where
  toFun := permute hr g
  invFun := permute hr g.symm
  left_inv _ := Subtype.ext (g.symm_apply_apply _)
  right_inv _ := Subtype.ext (g.apply_symm_apply _)

def action (hr : 0 < r) (K : Type) [Field K] [Algebra ℚ K] (d : Type) :
    G K →* Equiv.Perm (Roots K r → d) where
  toFun g := Equiv.arrowCongr (rootPerm hr g) (Equiv.refl d)
  map_one' := by ext; rfl
  map_mul' g h := by ext; rfl

omit [Algebra K ℂ] [Fintype d] [DecidableEq d] in
theorem act_root (hr : 0 < r) (g : G K) (a : Roots K r → d) (z : Roots K r) :
    action hr K d g a (rootPerm hr g z) = a z := by
  change a ((rootPerm hr g).symm (rootPerm hr g z)) = _
  rw [Equiv.symm_apply_apply]

omit [Algebra ℚ K] [Algebra K ℂ] in
theorem root_card (_hr : 0 < r) (hK : ∃ ζ : K, IsPrimitiveRoot ζ r) :
    Fintype.card (Roots K r) = r.totient := by
  obtain ⟨ζ,hζ⟩ := hK
  exact (Fintype.card_coe _).trans hζ.card_primitiveRoots

def complexRoot (hr : 0 < r) (z : Roots K r) : Roots ℂ r :=
  ⟨algebraMap K ℂ z.val, (mem_primitiveRoots hr).mpr
    ((isPrimitiveRoot_of_mem_primitiveRoots z.property).map_of_injective
      (algebraMap K ℂ).injective)⟩

def rootEquiv (hr : 0 < r) (hK : ∃ ζ : K, IsPrimitiveRoot ζ r) : Roots K r ≃ Roots ℂ r :=
  Equiv.ofBijective (complexRoot hr) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun a b eq => Subtype.ext ((algebraMap K ℂ).injective (congrArg Subtype.val eq)),
      (root_card hr hK).trans (root_card hr ⟨_,Complex.isPrimitiveRoot_exp r hr.ne'⟩).symm⟩)

end StrictStability.Folding.Realization
