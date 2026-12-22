module

public import Mathlib.Data.Int.Basic

/-!
# The finite coefficient check for paperfolding words

We work in the variable `y = z / 2`. Coefficients of the power series
in the window recurrence are then integers. Instead of the logarithm
use its logarithmic derivative multiplied by `y`, so no division is
needed. A window of bond signs is an integer with the first sign in
the low bit, where 0 means plus and 1 means minus.

The eight explicit coordinates below keep the size of the kernel's
finite reductions small. They store degrees one through eight.
-/

@[expose] public section

namespace StrictStability.Folding

/-- The coefficients of degrees 1 through 8. -/
structure Jet where
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ

def one : Jet := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `half = true` selects `k = 1/2`, otherwise `k = 1`. In the first
case `P = 1 - y² / P`, so its even coefficients are negative Catalan
numbers starting at degree two. -/
def p (half : Bool) : Jet :=
  if half then ⟨0, -1, 0, -1, 0, -2, 0, -5⟩ else one

/-- Given the next value of R, solve `P H = x y R` through degree 8. -/
def terms (half : Bool) (w : ℕ) (r : Jet) : Jet :=
  let x : ℤ := if w % 2 == 0 then 1 else -1
  if half then
    let h1 := x
    let h2 := x * r.c1
    let h3 := x * r.c2 + h1
    let h4 := x * r.c3 + h2
    let h5 := x * r.c4 + h3 + h1
    let h6 := x * r.c5 + h4 + h2
    let h7 := x * r.c6 + h5 + h3 + 2 * h1
    let h8 := x * r.c7 + h6 + h4 + 2 * h2
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  else
    ⟨x, x * r.c1, x * r.c2, x * r.c3, x * r.c4, x * r.c5, x * r.c6, x * r.c7⟩

/-- Solve `R - 1 = 2 H + (2k) H (R - 1)` with H of constant term zero. -/
def substitute (half : Bool) (h : Jet) : Jet :=
  let a : ℤ := if half then 1 else 2
  let r1 := 2 * h.c1
  let r2 := 2 * h.c2 + a * (h.c1 * r1)
  let r3 := 2 * h.c3 + a * (h.c1 * r2 + h.c2 * r1)
  let r4 := 2 * h.c4 + a * (h.c1 * r3 + h.c2 * r2 + h.c3 * r1)
  let r5 := 2 * h.c5 + a * (h.c1 * r4 + h.c2 * r3 + h.c3 * r2 + h.c4 * r1)
  let r6 := 2 * h.c6 + a * (h.c1 * r5 + h.c2 * r4 + h.c3 * r3 + h.c4 * r2 + h.c5 * r1)
  let r7 := 2 * h.c7 + a * (h.c1 * r6 + h.c2 * r5 + h.c3 * r4 + h.c4 * r3 + h.c5 * r2 + h.c6 * r1)
  let r8 := 2 * h.c8 + a * (h.c1 * r7 + h.c2 * r6 + h.c3 * r5 + h.c4 * r4 + h.c5 * r3 + h.c6 * r2 + h.c7 * r1)
  ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩

def iterate (half : Bool) : ℕ → ℕ → Jet
  | 0, _ => one
  | j + 1, w => substitute half (terms half w (iterate half j (w / 2)))

/-- Return `[y^j] y (log U)'` from `U * y (log U)' = y U'`, for U of
constant term one. -/
def logCoeff (u : Jet) (j : ℕ) : ℤ :=
  let d1 := 1 * u.c1
  let d2 := 2 * u.c2 - (u.c1 * d1)
  let d3 := 3 * u.c3 - (u.c1 * d2 + u.c2 * d1)
  let d4 := 4 * u.c4 - (u.c1 * d3 + u.c2 * d2 + u.c3 * d1)
  let d5 := 5 * u.c5 - (u.c1 * d4 + u.c2 * d3 + u.c3 * d2 + u.c4 * d1)
  let d6 := 6 * u.c6 - (u.c1 * d5 + u.c2 * d4 + u.c3 * d3 + u.c4 * d2 + u.c5 * d1)
  let d7 := 7 * u.c7 - (u.c1 * d6 + u.c2 * d5 + u.c3 * d4 + u.c4 * d3 + u.c5 * d2 + u.c6 * d1)
  let d8 := 8 * u.c8 - (u.c1 * d7 + u.c2 * d6 + u.c3 * d5 + u.c4 * d4 + u.c5 * d3 + u.c6 * d2 + u.c7 * d1)
  match j with
  | 1 => d1
  | 2 => d2
  | 3 => d3
  | 4 => d4
  | 5 => d5
  | 6 => d6
  | 7 => d7
  | 8 => d8
  | _ => 0

/-- `2 j 2^j h_{k,j}` for the window w, for 1 ≤ j ≤ 8.
The local term is half the logarithm of P plus the logarithm of
`1 - (2k) H`. -/
def localCoeff (half : Bool) (j w : ℕ) : ℤ :=
  let h := terms half w (iterate half (j - 1) (w / 2))
  let a : ℤ := if half then -1 else -2
  let u : Jet := ⟨a*h.c1, a*h.c2, a*h.c3, a*h.c4, a*h.c5, a*h.c6, a*h.c7, a*h.c8⟩
  logCoeff (p half) j + 2 * logCoeff u j

/-- Sum over the primitive r-th roots for r = 1, 3, 9. -/
def rootSum (r j : ℕ) : ℤ :=
  if r == 1 then 1 else
    (if j % r == 0 then (r : ℤ) else 0) -
    (if j % (r / 3) == 0 then ((r / 3 : ℕ) : ℤ) else 0)

/-- One row for power m, root order r and multiplicity h.
The scale change from degree `j/m` to degree `j` costs
`m * 2^(j - j/m)`. -/
def row (half : Bool) (m r h j w : ℕ) : ℤ :=
  if j % m == 0 then
    let l := j / m
    (h : ℤ) * m * 2 ^ (j - l) * rootSum r l * localCoeff half l w
  else 0

/-- The complete factor table, giving `2 j 2^j ψ_j(w)`. -/
def coeff (j w : ℕ) : ℤ :=
  row true 1 3 2 j w + row false 1 1 1 j w +
  row false 1 9 1 j w + row false 3 1 2 j w +
  row false 5 1 1 j w + row false 7 3 1 j w

/-- Eight times the potential on each vertex. The integer positions
in each list use the same low-bit-first convention as the windows.
These values are witnesses, checked independently on every edge. -/
def potentialValues : ℕ → List ℤ
  | 1 => [0]
  | 2 => [0, 0]
  | 3 => [16, 0, 16, 0]
  | 4 => [8, 0, 0, 8, 8, 0, 0, 8]
  | 5 => [66, 24, 26, 0, 42, 16, 18, 0, 66, 24, 26, 0, 42, 16, 18, 0]
  | 6 => [0, 116, 36, 0, 16, 20, 36, 0, 0, 36, 20, 16, 0, 36, 116, 0,
          0, 116, 36, 0, 16, 20, 36, 0, 0, 36, 20, 16, 0, 36, 116, 0]
  | 7 => [609, 126, 7, 0, 23, 40, 33, 88, 313, 38, 31, 32, 79, 48, 0, 0,
          553, 86, 31, 0, 47, 48, 41, 48, 337, 46, 39, 56, 87, 72, 0, 0,
          609, 126, 7, 0, 23, 40, 33, 88, 313, 38, 31, 32, 79, 48, 0, 0,
          553, 86, 31, 0, 47, 48, 41, 48, 337, 46, 39, 56, 87, 72, 0, 0]
  | 8 => [2175, 406, 0, 13, 0, 18, 16, 837, 685, 16, 2, 19, 85, 0, 182, 1719,
          1679, 158, 8, 77, 27, 10, 0, 725, 845, 8, 2, 0, 37, 0, 350, 2103,
          2103, 350, 0, 37, 0, 2, 8, 845, 725, 0, 10, 27, 77, 8, 158, 1679,
          1719, 182, 0, 85, 19, 2, 16, 685, 837, 16, 18, 0, 13, 0, 406, 2175,
          2175, 406, 0, 13, 0, 18, 16, 837, 685, 16, 2, 19, 85, 0, 182, 1719,
          1679, 158, 8, 77, 27, 10, 0, 725, 845, 8, 2, 0, 37, 0, 350, 2103,
          2103, 350, 0, 37, 0, 2, 8, 845, 725, 0, 10, 27, 77, 8, 158, 1679,
          1719, 182, 0, 85, 19, 2, 16, 685, 837, 16, 18, 0, 13, 0, 406, 2175]
  | _ => []

def potential (j w : ℕ) : ℤ := (potentialValues j).getD w 0

def defect (w i : ℕ) : ℤ :=
  if w / 2 ^ i % 2 == w / 2 ^ (i + 1) % 2 then 1 else 0

def lag (w l : ℕ) : ℤ := defect w 0 * defect w l

def zeros (w : ℕ) : ℤ :=
  (1 - defect w 0) * (1 - defect w 1) * (1 - defect w 2) *
  (1 - defect w 3) * (1 - defect w 4) * (1 - defect w 5)

def alternating (w : ℕ) : ℤ :=
  defect w 0 * (1 - defect w 1) * defect w 2 *
  (1 - defect w 3) * defect w 4 * (1 - defect w 5)

/-- Right-hand side of each of the eight coefficient bounds. -/
def bound (j : ℕ) (n₁ n₃ n₅ n₀ nₐ : ℤ) : ℤ :=
  match j with
  | 4 => -4 * n₁
  | 5 => 128 * n₁
  | 6 => 128 * n₁ - 8 * n₃
  | 7 => 128 * (n₁ + n₃)
  | 8 => 128 * (n₁ + n₃) - n₅ - n₀ - nₐ
  | _ => 0

def target (j w : ℕ) : ℤ :=
  bound j (lag w 1) (lag w 3) (lag w 5) (zeros w) (alternating w)

def scale (j : ℕ) : ℤ := 2 * j * 2 ^ j

def residual (j w : ℕ) : ℤ :=
  8 * coeff j w - scale j * (8 * target j w +
      (potential j (w / 2) - potential j (w % 2 ^ (j - 1))))

def check (j w : ℕ) : Bool :=
  decide (residual j w ≤ 0) && (decide (4 < j) || decide (residual j w = 0))

def checkDegree (j : ℕ) : Bool :=
  (List.range (2 ^ j)).all (check j)

/- All 510 edge tests reduce in the kernel. -/
set_option maxHeartbeats 25000000 in
theorem allDegrees : (List.range 8).all (fun i => checkDegree (i + 1)) = true := by
  decide +kernel

theorem edge_bound (j w : ℕ) (hj : 1 ≤ j) (hu : j ≤ 8) (hw : w < 2 ^ j) :
    residual j w ≤ 0 ∧ (j ≤ 4 → residual j w = 0) := by
  have hd : checkDegree j = true := by
    have hc := List.all_eq_true.mp allDegrees (j - 1) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel hj] using hc
  have he := List.all_eq_true.mp hd w (List.mem_range.mpr hw)
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
  exact ⟨he.1, fun h => he.2.resolve_left (by omega)⟩

end StrictStability.Folding
