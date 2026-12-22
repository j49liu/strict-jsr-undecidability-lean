module

public import StrictStability.FoldingRows
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The scalar recursion for a single factor

Streams record the signs on bonds. The tail stream starts at the
following bond. The same recursion applies to periodic and
nonperiodic streams.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Recurrence

abbrev Stream := ℕ → Bool

def tail (x : Stream) : Stream := fun n => x (n+1)

def bonds (u : ℕ → Bool) (i : ℕ) : Stream := fun j => bond u (i+j)

@[simp] theorem bonds_head (u : ℕ → Bool) (i : ℕ) : bonds u i 0 = bond u i := rfl

@[simp] theorem bonds_tail (u : ℕ → Bool) (i : ℕ) : tail (bonds u i) = bonds u (i+1) := by
  funext j
  simp only [bonds, tail, show i+(j+1) = i+1+j by omega]

def disk := Metric.closedBall (0:ℂ) (1/100)

theorem in_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ ≤ 1/100 := by
  simp [disk, Metric.mem_closedBall]

/-- The scalar P and the bounded solution of the recursion, for a fixed k. -/
structure Solution (half : Bool) where
  P : ℂ → ℂ
  R : Stream → ℂ → ℂ
  P_eq : ∀ z : ℂ, z ∈ disk → P z ^ 2 = P z - (1 - (parameter half : ℂ))^2*z^2
  P_bound : ∀ z : ℂ, z ∈ disk → ‖P z - 1‖ ≤ 1/100
  P_zero : P 0 = 1
  P_diff : ∀ z : ℂ, z ∈ disk → DifferentiableAt ℂ P z
  R_bound : ∀ x z, z ∈ disk → ‖R x z‖ ≤ 2
  R_eq : ∀ x z, z ∈ disk → R x z =
    1 + 2 * (z * Identity.sign (x 0) * R (tail x) z / (2*P z)) /
      (1 - 2*(parameter half : ℂ)*(z * Identity.sign (x 0) * R (tail x) z / (2*P z)))
  R_analytic : ∀ x, AnalyticAt ℂ (R x) 0
  R_diff : ∀ x, DiffContOnCl ℂ (R x) (Metric.ball (0:ℂ) (1/100))

namespace Solution

variable {half : Bool} (a : Solution half)

def U (x : Stream) (z : ℂ) : ℂ := z * Identity.sign (x 0) * a.R (tail x) z / (2*a.P z)

def den (x : Stream) (z : ℂ) : ℂ := 1 - 2*(parameter half : ℂ)*a.U x z

def H (x : Stream) (z : ℂ) : ℂ := Complex.log (a.P z) / 2 + Complex.log (a.den x z)

def coeff (x : Stream) (j : ℕ) : ℂ :=
  iteratedDeriv j (a.H x) 0 / (j.factorial : ℂ)

end Solution
end StrictStability.Folding.Recurrence
