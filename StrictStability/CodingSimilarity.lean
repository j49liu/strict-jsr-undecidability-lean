module

public import StrictStability.CodingWalsh
public import StrictStability.CodingRational

/-! A common rational similarity for the two window operators. We scale
each Walsh column by a power of the same positive rational. All entries
except the constant character's diagonal entry tend to zero. -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology Kronecker

namespace StrictStability.Coding

variable {d e : Type}

theorem matrix_limit {M : ℕ → Matrix d e ℝ} {A : Matrix d e ℝ}
    (h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (A i j))) :
    Tendsto M atTop (𝓝 A) :=
  tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => h i j))

theorem limit_entry {M : ℕ → Matrix d e ℝ} {A : Matrix d e ℝ}
    (h : Tendsto M atTop (𝓝 A)) (i : d) (j : e) :
    Tendsto (fun n => M n i j) atTop (𝓝 (A i j)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j

def shrink (n : ℕ) : ℚ := 1 / ((n:ℚ)+1)

theorem shrink_pos (n : ℕ) : 0 < (shrink n : ℝ) := by
  simp only [shrink, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast]
  positivity

theorem shrink_le_one (n : ℕ) : (shrink n : ℝ) ≤ 1 := by
  simp only [shrink, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast]
  exact div_le_self zero_le_one (by simp)

theorem shrink_limit : Tendsto (fun n => (shrink n : ℝ)) atTop (𝓝 0) := by
  simp only [shrink, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem shrink_zpow {z : ℤ} (hz : 0 < z) :
    Tendsto (fun n => (shrink n : ℝ) ^ z) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hz.le
  rw [hk] at hz ⊢
  simpa only [zpow_natCast, zero_pow (by omega : k ≠ 0)] using
    (shrink_limit.pow k)

namespace Walsh

variable {h : ℕ}

theorem rational_W (h : ℕ) : RationalMatrix (W h) := by
  intro i j
  refine ⟨∏ k, if i k && j k then (-1:ℚ) else 1, ?_⟩
  simp [W,sign, apply_ite Rat.cast]

theorem rational_walsh (h : ℕ) : RationalUnit (walsh h) := by
  refine ⟨rational_W h, ?_⟩
  have hu := (rational_W h).smul (Fintype.card (Window h) : ℚ)⁻¹
  change RationalMatrix ((Fintype.card (Window h) : ℝ)⁻¹ • W h)
  simpa only [Rat.cast_inv, Rat.cast_natCast] using hu

def damp (h n : ℕ) : (Matrix (Window h) (Window h) ℝ)ˣ where
  val := Matrix.diagonal fun i => (shrink n : ℝ) ^ grade i
  inv := Matrix.diagonal fun i => ((shrink n : ℝ) ^ grade i)⁻¹
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (zpow_ne_zero _ (shrink_pos n).ne')
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (zpow_ne_zero _ (shrink_pos n).ne')

theorem rational_damp (h n : ℕ) : RationalUnit (damp h n) := by
  constructor
  · exact RationalMatrix.diagonal (fun i => ⟨shrink n ^ grade i, (Rat.cast_zpow _ _).symm⟩)
  exact RationalMatrix.diagonal (fun i =>
    ⟨(shrink n ^ grade i)⁻¹, by rw [Rat.cast_inv, Rat.cast_zpow]⟩)

def changeBasis (h n : ℕ) := (walsh h * damp h n)⁻¹

theorem rational_change (h n : ℕ) : RationalUnit (changeBasis h n) :=
  ((rational_walsh h).mul (rational_damp h n)).inv

theorem change_entry (h n : ℕ) (b : Bool) (j i : Window h) :
    conjugate (unweighted h) (changeBasis h n) b j i =
      (shrink n : ℝ) ^ (grade i - grade j) * transformed h b j i := by
  rw [conjugate, changeBasis, inv_inv, mul_inv_rev, Units.val_mul, Units.val_mul,
    mul_assoc, mul_assoc, ← mul_assoc (unweighted h b), ← mul_assoc
      (↑(walsh h)⁻¹ : Matrix (Window h) (Window h) ℝ), ← mul_assoc
      (↑(walsh h)⁻¹ : Matrix (Window h) (Window h) ℝ)]
  change (Matrix.diagonal (fun x : Window h => ((shrink n : ℝ) ^ grade x)⁻¹) *
    (transformed h b * Matrix.diagonal (fun x : Window h => (shrink n : ℝ) ^ grade x))) j i = _
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, zpow_sub₀ (shrink_pos n).ne', div_eq_mul_inv]
  ring

theorem change_limit (h : ℕ) (b : Bool) :
    Tendsto (fun n => conjugate (unweighted h) (changeBasis h n) b)
      atTop (𝓝 (scale (empty h) 0)) := by
  apply matrix_limit
  intro j i
  simp only [change_entry]
  by_cases hp : j = empty h ∧ i = empty h
  · obtain ⟨rfl,rfl⟩ := hp
    simp [transformed_empty,scale]
  have he : scale (empty h) 0 j i = 0 := by
    by_cases hj : j = i
    · subst j
      have hi : i ≠ empty h := fun h => hp ⟨h,h⟩
      simp [scale,hi]
    simp [scale,hj]
  rw [he]
  by_cases hz : transformed h b j i = 0
  · simp [hz]
  simpa only [zero_mul] using
    (shrink_zpow (sub_pos.mpr (grade_drop b hz hp))).mul_const (transformed h b j i)

end Walsh

variable [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]

def tensorUnit (S : (Matrix d d ℝ)ˣ) (T : (Matrix e e ℝ)ˣ) :
    (Matrix (d × e) (d × e) ℝ)ˣ where
  val := (S : Matrix d d ℝ) ⊗ₖ (T : Matrix e e ℝ)
  inv := (↑S⁻¹ : Matrix d d ℝ) ⊗ₖ (↑T⁻¹ : Matrix e e ℝ)
  val_inv := by
    rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv, Matrix.one_kronecker_one]
  inv_val := by
    rw [← Matrix.mul_kronecker_mul, Units.inv_mul, Units.inv_mul, Matrix.one_kronecker_one]

theorem RationalUnit.tensor {S : (Matrix d d ℝ)ˣ} {T : (Matrix e e ℝ)ˣ}
    (hS : RationalUnit S) (hT : RationalUnit T) : RationalUnit (tensorUnit S T) :=
  ⟨hS.1.tensor hT.1, hS.2.tensor hT.2⟩

theorem tensor_conjugate (S : (Matrix d d ℝ)ˣ) (T : (Matrix e e ℝ)ˣ)
    (A : Matrix d d ℝ) (B : Matrix e e ℝ) :
    (tensorUnit S T : Matrix (d × e) (d × e) ℝ) * (A ⊗ₖ B) * (↑(tensorUnit S T)⁻¹ : Matrix (d × e) (d × e) ℝ) =
      ((S : Matrix d d ℝ) * A * (↑S⁻¹ : Matrix d d ℝ)) ⊗ₖ ((T : Matrix e e ℝ) * B * (↑T⁻¹ : Matrix e e ℝ)) := by
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  rfl

omit [Fintype d] [Fintype e] in
theorem tensor_scale (i : d) (j : e) :
    scale i 0 ⊗ₖ scale j 0 = scale (i,j) 0 := by
  rw [scale, scale, Matrix.diagonal_kronecker_diagonal, scale]
  congr 1
  funext x
  split_ifs <;> simp_all [Prod.ext_iff]

def outer (h : ℕ) (i : d) (n : ℕ) : (Matrix (Window h × d) (Window h × d) ℝ)ˣ :=
  basis (Walsh.empty h,i) * tensorUnit (Walsh.changeBasis h n) (basis i)⁻¹

theorem rational_outer (h : ℕ) (i : d) (n : ℕ) : RationalUnit (outer h i n) :=
  (rational_basis _).mul ((Walsh.rational_change h n).tensor (rational_basis i).inv)

def equalWeights (h : ℕ) (d : Type) [Fintype d] :=
  decoder (step h) (fun _ => filler d 0)

omit [DecidableEq d] in
theorem equalWeights_tensor (h : ℕ) (b : Bool) :
    equalWeights h d b = Walsh.unweighted h b ⊗ₖ filler d 0 := by
  ext x y
  simp only [equalWeights, decoder, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Walsh.unweighted]
  split <;> simp

theorem outer_formula (h : ℕ) (i : d) (n : ℕ) (b : Bool) :
    conjugate (equalWeights h d) (outer h i n) b =
    conjugate (fun b => conjugate (Walsh.unweighted h) (Walsh.changeBasis h n) b ⊗ₖ scale i 0)
      (basis (Walsh.empty h, i)) b := by
  have he : (↑(basis i)⁻¹ : Matrix d d ℝ) * filler d 0 * (↑((basis i)⁻¹)⁻¹ : Matrix d d ℝ)
      = scale i 0 := by
    rw [inv_inv, ← uniform i]
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
  have hu := tensor_conjugate (Walsh.changeBasis h n) (basis i)⁻¹
    (Walsh.unweighted h b) (filler d 0)
  rw [he] at hu
  simp only [conjugate, equalWeights_tensor, outer, Units.val_mul, mul_inv_rev]
  rw [← hu]
  simp only [mul_assoc]

theorem outer_limit (h : ℕ) (i : d) (b : Bool) :
    Tendsto (fun n => conjugate (equalWeights h d) (outer h i n) b)
      atTop (𝓝 (filler (Window h × d) 0)) := by
  have ht : Tendsto (fun n =>
      conjugate (Walsh.unweighted h) (Walsh.changeBasis h n) b ⊗ₖ scale i 0)
      atTop (𝓝 (scale (Walsh.empty h,i) 0)) := by
    rw [← tensor_scale]
    apply matrix_limit
    rintro ⟨j,k⟩ ⟨u,v⟩
    exact (limit_entry (Walsh.change_limit h b) j u).mul_const (scale i 0 k v)
  simp_rw [outer_formula]
  rw [← uniform (Walsh.empty h,i)]
  exact (ht.const_mul (basis (Walsh.empty h,i) : Matrix (Window h × d) (Window h × d) ℝ)).mul_const _

end StrictStability.Coding
