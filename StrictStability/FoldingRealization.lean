module

public import StrictStability.GraphReduction
public import StrictStability.FoldingIdentity
public import StrictStability.FoldingComparison

/-!
# From a matrix representation of the six rows to a folding detector

The squared parameters, exact fold identity, loss on the empty word,
cyclic invariance and comparison with the operator norm are consequences.
The analytic cut estimates and the realization by rational matrices are
separate obligations.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding

def Cycle.letters (w : Cycle) : Signs := List.ofFn fun i : Fin w.len => w.u i.val

@[simp] theorem Cycle.ofList_letters (w : Signs) (hw : w ≠ []) :
    (Cycle.ofList w hw).letters = w := by
  apply List.ext_getElem
  · simp [Cycle.letters, Cycle.ofList]
  · intro i hi hj
    simp [Cycle.letters, Cycle.ofList, Nat.mod_eq_of_lt hj]

def parameterAt (s : ℝ) : ℕ → ℝ
  | 0 => s
  | n+1 => (parameterAt s n)^2

theorem parameterAt_small {s : ℝ} (hs : Small s) (n : ℕ) : Small (parameterAt s n) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact ih.sq

namespace Identity.Factors

variable (f : Factors) {s C : ℝ}

def potential (s : ℝ) (w : Cycle) : ℝ := f.F s w.letters

def lossAt (s : ℝ) (n : ℕ) (w : Signs) : ℝ := -f.F (parameterAt s n) w

theorem represents (hs : Small s) :
    Represents f.potential (parameterAt s) (f.lossAt s) :=
  ⟨parameterAt_small hs, fun n w hw => by simp [potential, lossAt]⟩

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  {A : ℕ → Bool → Matrix d d ℝ}

/-- Conditions on the change of basis and the matrix products. The
right hand side in the last field is the explicit six-row expression. -/
structure Model (s C : ℝ) (A : ℕ → Bool → Matrix d d ℝ) : Prop where
  constant : 0 ≤ C
  positive : ∀ n x, Entrywise (A n x)
  rows : ∀ n x i, 1/2 ≤ rowsum (A n x) i
  ratio : ∀ n x i j k, A n x i k ≤ Real.exp (C * (1/2)^n) * A n x j k
  radius : ∀ n w, Real.log (spectralRadius ℂ ((word (A n) w).map Complex.ofReal)).toReal =
    f.F (parameterAt s n) w

theorem estimates (hs : Small s) (hc : CutEstimates f.potential) (h : f.Model s C A) :
    MatrixEstimates A (f.lossAt s) C := by
  refine ⟨h.constant, h.positive, h.rows, ?_, ?_, ?_, ?_, ?_⟩
  · intro n w
    by_cases hw : w = []
    · simp [hw, lossAt, f.empty]
    exact ((f.represents hs).positive hc n w hw).le
  · intro n
    simp [lossAt, f.empty]
  · intro n u v
    exact congrArg Neg.neg (f.rotate _ u v)
  · intro n w hw
    have hp := parameterAt_small hs n
    exact congrArg Neg.neg (f.fold _ hp.1 (hp.2.trans_lt (by norm_num)) w hw)
  · intro n w
    apply word_exponential_comparison (h.positive n) (by norm_num : (0:ℝ) < 1/2)
      (h.rows n) (mul_nonneg h.constant (by positivity)) (h.ratio n) w
    simp [lossAt, h.radius]

theorem realizes (hs : Small s) (hc : CutEstimates f.potential) (hp : PieceCount)
    (h : f.Model s C A) (hr : ∀ a, RationalNN (A 0 a)) :
    Realizes Paperfolding.Factor :=
  realizes_of_estimates (f.represents hs) hc hp (f.estimates hs hc h) hr

end Identity.Factors
end StrictStability.Folding
