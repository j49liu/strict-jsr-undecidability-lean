module

public import StrictStability.TensorDescent

/-! # One Galois orbit of factors -/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Realization

open Descent Matrix

variable {K d : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  [Fintype d] [DecidableEq d] {r : ℕ}

def orbit (r : ℕ) (M : K → K → Bool → Matrix d d K) (x : K) (b : Bool) :=
  tensor fun z : Roots K r => M z.val x b

variable (M : K → K → Bool → Matrix d d K)

omit [Algebra ℚ K] [Algebra K ℂ] [Fintype d] [DecidableEq d] in
theorem orbit_poly (r : ℕ) (hp : ∀ z, PolyEntries (M z)) :
    PolyEntries (orbit r M) := by
  intro b i j
  choose p he using fun z : Roots K r => hp z.val b (i z) (j z)
  refine ⟨∏ z, p z,fun x => ?_⟩
  simp only [orbit,tensor,Matrix.of_apply,he,Polynomial.eval_prod]

omit [Algebra ℚ K] [Algebra K ℂ] [Fintype d] in
theorem orbit_zero (r : ℕ) (i : d) (hz : ∀ z b, M z 0 b = single i i 1) (b : Bool) :
    orbit r M 0 b = single (fun _ => i) (fun _ => i) 1 := by
  ext a c
  simp only [orbit,tensor,Matrix.of_apply,hz,single_apply,Fintype.prod_ite_zero,
    Finset.prod_const_one]
  simp [funext_iff,forall_and]

omit [Algebra K ℂ] [Fintype d] [DecidableEq d] in
theorem orbit_equivariant (hr : 0 < r)
    (hm : ∀ (g : G K) z x b, (M z x b).map g = M (g z) (g x) b)
    (x : ℚ) (b : Bool) : Equivariant (action hr K d) (orbit r M (algebraMap ℚ K x) b) := by
  intro g i j
  simp only [orbit,tensor,Matrix.of_apply,map_prod]
  symm
  apply Fintype.prod_equiv (rootPerm hr g)
  intro z
  simp only [act_root]
  have he := hm g z.val (algebraMap ℚ K x) b
  rw [g.commutes] at he
  exact congrArg (fun A => A (i z) (j z)) he

open scoped Classical

omit [Algebra ℚ K] in
theorem orbit_prod (r : ℕ) (x : K) (w : Signs) :
    (w.map (orbit r M x)).prod.map (algebraMap K ℂ) =
      tensor (fun z : Roots K r => (w.map (M z.val x)).prod.map (algebraMap K ℂ)) := by
  have he := tensor_list (fun z : Roots K r => M z.val x) w
  change ((w.map fun b => tensor fun z : Roots K r => M z.val x b).prod.map _) = _
  rw [he]
  ext i j
  simp [tensor]

theorem orbit_rep (hr : 0 < r) (hK : ∃ ζ : K, IsPrimitiveRoot ζ r)
    (i : d) (hp : ∀ z, PolyEntries (M z)) (hz : ∀ z b, M z 0 b = single i i 1)
    (hm : ∀ (g : G K) z x b, (M z x b).map g = M (g z) (g x) b)
    (F : ℂ → ℚ → Signs → ℝ)
    (hv : ∀ z : Roots K r, ∀ x : ℚ, 0 < (x:ℝ) → (x:ℝ) < 1 → ∀ w : Signs,
      radius ((w.map (M z.val (algebraMap ℚ K x))).prod.map (algebraMap K ℂ)) =
        Real.exp (F (algebraMap K ℂ z.val) x w)) :
    Rep K (Fintype.card d ^ r.totient)
      (fun x w => ∑ z : Roots ℂ r, F z.val x w) := by
  classical
  let _ : Nonempty d := ⟨i⟩
  refine ⟨Roots K r → d,inferInstance,inferInstance,action hr K d,fun _ => i,orbit r M,
    ?_,fun _ => rfl,orbit_poly M r hp,orbit_zero M r i hz,orbit_equivariant M hr hm,?_⟩
  · rw [Fintype.card_fun,root_card hr hK]
  intro x hx hx' w
  rw [orbit_prod,radius_tensor,Real.exp_sum]
  exact Fintype.prod_equiv (rootEquiv hr hK) _ _ fun z => hv z x hx hx' w

end StrictStability.Folding.Realization
