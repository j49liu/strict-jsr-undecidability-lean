module

public import StrictStability.Growth
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Affine weights for the binary encoding in §6. The two final zero bits
carry the two affine factors. All preceding weights are constant. -/

@[expose] public section
noncomputable section

open Matrix
namespace StrictStability.Coding

variable {ι d : Type}

structure Quadratic (d : Type) where
  B₀ : Matrix d d ℝ
  B₁ : Matrix d d ℝ
  B₂ : Matrix d d ℝ

def eval (B : Quadratic d) (t : ℝ) : Matrix d d ℝ :=
  B.B₀ + t • B.B₁ + t ^ 2 • B.B₂

def pad (B : Matrix d d ℝ) : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  fromBlocks B 0 0 0

variable [DecidableEq d]

def scale (i : d) (u : ℝ) : Matrix d d ℝ :=
  diagonal fun j => if j = i then 1 else u

def F [Fintype d] (B : Quadratic d) (i : d) (u ω t : ℝ) :
    Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  fromBlocks ((B.B₀ + t • B.B₁) * scale i u⁻¹) ((t / ω) • B.B₂) 0 0

def G (i : d) (u ω t : ℝ) : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  fromBlocks (scale i u) 0 ((ω * t) • (1 : Matrix d d ℝ)) 0

theorem G_affine (i : d) (u ω t : ℝ) :
    G i u ω t = G i u ω 0 + t •
      fromBlocks (0 : Matrix d d ℝ) 0 (ω • (1 : Matrix d d ℝ)) 0 := by
  simp [G, fromBlocks_smul, fromBlocks_add, smul_smul, mul_comm ω t]

variable [Fintype d]

theorem F_affine (B : Quadratic d) (i : d) (u ω t : ℝ) :
    F B i u ω t = F B i u ω 0 + t •
      fromBlocks (B.B₁ * scale i u⁻¹) (ω⁻¹ • B.B₂) 0 0 := by
  simp [F, fromBlocks_smul, fromBlocks_add, smul_smul, div_eq_mul_inv, add_mul]

theorem scale_inv (i : d) {u : ℝ} (hu : u ≠ 0) :
    scale i u⁻¹ * scale i u = 1 := by
  rw [scale, scale, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h, hu]

theorem factors (B : Quadratic d) (i : d) {u ω : ℝ} (hu : u ≠ 0) (hω : ω ≠ 0) (t : ℝ) :
    F B i u ω t * G i u ω t = pad (eval B t) := by
  have ht : ω * (t * (t / ω)) = t ^ 2 := by field_simp
  simp [F, G, fromBlocks_multiply, mul_assoc, scale_inv i hu,
    smul_smul, ht, pad, eval]

omit [DecidableEq d] in
theorem pad_mul (A B : Matrix d d ℝ) : pad A * pad B = pad (A * B) := by
  simp [pad, fromBlocks_multiply]

theorem scale_pow (i : d) {u : ℝ} (hu : u ≠ 0) (n : ℕ) :
    scale i u ^ n * scale i u⁻¹ ^ n = 1 := by
  have hi : scale i u * scale i u⁻¹ = 1 := by
    simpa using scale_inv i (inv_ne_zero hu)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ' (scale i u⁻¹), mul_assoc, ← mul_assoc (scale i u), hi, one_mul, ih]

def weights (B : Quadratic d) (i : d) (n : ℕ) (u ω v t : ℝ) :
    List (Matrix (d ⊕ d) (d ⊕ d) ℝ) :=
  List.replicate n (scale (Sum.inl i) v) ++
    [scale (Sum.inl i) v⁻¹ ^ n * F B i u ω t, G i u ω t]

theorem weights_prod (B : Quadratic d) (i : d) (n : ℕ) {u ω v : ℝ}
    (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ) :
    (weights B i n u ω v t).prod = pad (eval B t) := by
  rw [weights, List.prod_append, List.prod_replicate]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [← mul_assoc, ← mul_assoc, scale_pow _ hv, one_mul, factors B i hu hω]

theorem covered_prod (B : ι → Quadratic d) (i : d) (n : ℕ) {u ω v : ℝ}
    (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ) (w : List ι) (hw : w ≠ []) :
    (w.map (fun a => weights (B a) i n u ω v t)).flatten.prod =
      pad (word (fun a => eval (B a) t) w) := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    rw [List.map_cons, List.flatten_cons, List.prod_append, weights_prod _ i n hu hω hv,
      word_cons]
    by_cases h : w = []
    · simp [h]
    rw [ih h, pad_mul]

end StrictStability.Coding
