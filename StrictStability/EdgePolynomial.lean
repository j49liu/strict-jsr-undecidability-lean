module

public import StrictStability.MarkerPeriod
public import StrictStability.CodingBasis
public import StrictStability.Statements

/-!
# The quadratic family for a fixed marked graph

Evaluation at zero, one and minus one determines all three coefficients.
This avoids separate coefficient tables for the two types of edge.
-/

@[expose] public section
noncomputable section
namespace StrictStability

open Nat.Partrec (Code)
open scoped Kronecker

namespace Marker

def polynomial (β : ℝ) (z : Bool) : Coding.Quadratic (Fin 5) :=
  ⟨letter β 0 z, (1/2:ℝ) • (letter β 1 z - letter β (-1) z),
    (1/2:ℝ) • (letter β 1 z + letter β (-1) z) - letter β 0 z⟩

theorem eval_polynomial (β t : ℝ) (z : Bool) :
    Coding.eval (polynomial β z) t = letter β t z := by
  ext i j
  cases z
  · fin_cases i <;> fin_cases j <;>
      norm_num [Coding.eval, polynomial, letter, M0, q] <;> first | (right; ring) | ring
  · fin_cases j <;>
      norm_num [Coding.eval, polynomial, letter, M1, Matrix.vecMulVec, v, q] <;> first | (right; ring) | ring

end Marker

namespace Affine

def unmarked (c : Code) : ℕ := spacing (Encodable.encode c) - 1

theorem marker_address (s : ℕ) (c : Code) :
    Marker.address ((4:ℝ)^s)⁻¹ (unmarked c) =
      ((4:ℝ)^s)⁻¹ ^ spacing (Encodable.encode c) := by
  simp only [Marker.address, unmarked, Nat.sub_add_cancel (show
    1 ≤ spacing (Encodable.encode c) by unfold spacing; exact Nat.one_le_pow _ _ (by decide))]

theorem base_mem {s : ℕ} (hs : 0 < s) : ((4:ℝ)^s)⁻¹ ∈ Set.Ioc (0:ℝ) (1/4) := by
  refine ⟨by positivity, ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) hs.ne')

end Affine

namespace MarkerPath

open Coding
variable {m : ℕ} {V d : Type} [DecidableEq V]
  (ends : Fin m → V × V) (mark : Fin m → Bool)

abbrev Index (V d : Type) := (Option V × Fin 5) × d

def polynomial (η β : ℝ) (A : Fin m → Matrix d d ℝ) (a : Fin m) :
    Quadratic (Index V d) :=
  let T := fun M : Marker.Mat => (Junction.J η (ends a) ⊗ₖ M) ⊗ₖ A a
  let B := Marker.polynomial β (mark a)
  ⟨T B.B₀, T B.B₁, T B.B₂⟩

theorem eval_polynomial (η β t : ℝ) (A : Fin m → Matrix d d ℝ) :
    original (polynomial ends mark η β A) t = edge ends mark η β t A := by
  funext a
  unfold original edge auxiliary
  rw [← Marker.eval_polynomial]
  ext i j
  simp only [polynomial, eval, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply]
  ring

variable (ls : List (Fin m → List Bool))

/-- The graph obligation in Lemma 6.1. The mark spacing encodes the
index of a partial recursive program. -/
def Universal : Prop :=
  ∀ c : Code, Admissible ends mark (Affine.unmarked c) ls ↔ ¬ Halts c

variable [NeZero m] [Fintype V] [Fintype d] [DecidableEq d] [Nonempty d]
  {s : ℕ} {η : ℝ} {A : Fin m → Matrix d d ℝ}

/-- The graph, independently of the choice of decoder, suffices for the
two branches of the stability test for the quadratic family. -/
theorem polynomial_simulation (hl : ∀ l ∈ ls, ∀ i, l i ≠ [])
    (hg : Universal ends mark ls) (hs : 0 < s) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hA : Detects A (Physical ls)) (hw : SchurWords A) :
    let P := polynomial ends mark η ((4:ℝ)^s)⁻¹ A
    (∀ t ∈ Set.Icc (0:ℝ) 1, jsr (original P t) ≤ 1 ∧ SchurWords (original P t)) ∧
    (∀ c : Code, Halts c ↔
      jsr (original P (((4:ℝ)^s)⁻¹ ^ Affine.spacing (Encodable.encode c))) < 1) := by
  dsimp only
  have hb := Affine.base_mem hs
  constructor
  · intro t ht
    rw [eval_polynomial]
    exact edge_bounds ends mark hb hη ht hA hw
  intro c
  rw [← Affine.marker_address, eval_polynomial]
  have hu := (edge_bounds ends mark hb hη (Marker.address_mem hb (Affine.unmarked c)) hA hw).1
  have he := (edge_radius_iff_admissible ends mark (Affine.unmarked c) ls hl hb hη hA).trans (hg c)
  exact ⟨fun h => lt_of_le_of_ne hu (fun e => he.mp e h),
    fun h => by_contra (fun hn => h.ne (he.mpr hn))⟩

end MarkerPath
end StrictStability
