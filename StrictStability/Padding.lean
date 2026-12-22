module

public import StrictStability.UniformOrder
public import StrictStability.Through
public import StrictStability.MarginTransfer

/-! # Undecidability near averaging in every sufficiently large order

A rectangular change of coordinates sends the averaging matrix of order
n to the averaging matrix of order n+k. Its left inverse preserves the
product of every nonempty word, up to the two fixed rectangular factors.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability
namespace Padding

open Coding RationalFamily

variable (n k : ℕ)

abbrev Space := Fin n ⊕ Fin k

/-- Copy all coordinates and fill each extra coordinate with their mean. -/
def embed : Matrix (Space n k) (Fin n) ℝ :=
  Matrix.of fun i j => Sum.elim (fun a => if a = j then 1 else 0) (fun _ => 1 / n) i

/-- Correct the old coordinates by the difference of the new and old means. -/
def retract : Matrix (Fin n) (Space n k) ℝ :=
  Matrix.of fun i j => Sum.elim (fun b => (if i = b then 1 else 0) + (1 / (n+k:ℝ) - 1 / n))
    (fun _ => 1 / (n+k:ℝ)) j

theorem embed_rat : RationalMatrix (embed n k) := by
  rintro (i | i) j
  · exact RationalMatrix.one i j
  exact ⟨1 / n, by simp [embed]⟩

theorem retract_rat : RationalMatrix (retract n k) := by
  rintro i (j | j)
  · refine ⟨(if i = j then 1 else 0) + (1 / ((n:ℚ)+k) - 1 / n), ?_⟩
    simp [retract, apply_ite]
  exact ⟨1 / ((n:ℚ)+k), by simp [retract]⟩

variable [NeZero n]

theorem retract_embed : retract n k * embed n k = 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < (n:ℝ)+k := by positivity
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, embed, retract, mul_ite,
    Matrix.one_apply]
  field_simp
  ring

theorem averaging :
    embed n k * filler (Fin n) 0 * retract n k = filler (Space n k) 0 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < (n:ℝ)+k := by positivity
  have h (i : Space n k) (j : Fin n) : (embed n k * filler (Fin n) 0) i j = 1 / n := by
    cases i <;> simp [Matrix.mul_apply, embed, filler, ite_mul]
    field_simp
  ext i j
  rw [Matrix.mul_apply]
  simp only [h]
  cases j <;> simp [retract, filler, Space, mul_add, mul_ite, Finset.sum_add_distrib]
    <;> field_simp
  ring

section Rectangular

variable {α β : Type} [Fintype α] [Fintype β]
  (U : Matrix β α ℝ) (V : Matrix α β ℝ)

theorem norm_bound (B : Matrix α α ℝ) :
    ‖U * B * V‖ ≤ ‖U‖ * ‖V‖ * ‖B‖ := by
  rw [mul_right_comm]
  exact (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))

end Rectangular

theorem norm_error {δ : ℚ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, (1 - (δ:ℝ)) / n < A i j ∧ A i j < (1 + (δ:ℝ)) / n) :
    ‖A - filler (Fin n) 0‖ ≤ (δ:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let B := A - filler (Fin n) 0
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => ∑ j, ‖B i j‖₊)
  change ‖B‖ ≤ _
  rw [Matrix.linfty_opNorm_def, hi, NNReal.coe_sum]
  calc
    _ ≤ ∑ _ : Fin n, (δ:ℝ) / n := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨h₁,h₂⟩ := h i j
      rw [sub_div] at h₁
      rw [add_div] at h₂
      simp only [B, coe_nnnorm, Real.norm_eq_abs, Matrix.sub_apply, filler,
        Matrix.of_apply, sub_zero, Fintype.card_fin, abs_le]
      constructor <;> linarith
    _ = _ := by simp; field_simp

variable {n k}

section Lift
variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
  (U : Matrix β (Fin n) ℝ) (V : Matrix (Fin n) β ℝ)
  {ε δ : ℚ} {X : Data 3 n} {s : ℕ}

omit [Nonempty β] in
theorem entry_bound (h : U * filler (Fin n) 0 * V = filler β 0)
    (hδ : ‖U‖ * ‖V‖ * (δ:ℝ) < (ε:ℝ) / Fintype.card β)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, (1 - (δ:ℝ)) / n < A i j ∧ A i j < (1 + (δ:ℝ)) / n)
    (i j : β) :
    (1 - (ε:ℝ)) / Fintype.card β < (U * A * V) i j ∧
    (U * A * V) i j < (1 + (ε:ℝ)) / Fintype.card β := by
  have he := (norm_bound U V _).trans_lt
    ((mul_le_mul_of_nonneg_left (norm_error n ha) (by positivity : 0 ≤ ‖U‖ * ‖V‖)).trans_lt hδ)
  rw [Matrix.mul_sub, Matrix.sub_mul, h] at he
  have he' := (entry_le_norm _ i j).trans_lt he
  rw [Matrix.sub_apply, filler, Matrix.of_apply, sub_zero, abs_lt] at he'
  rw [sub_div, add_div]
  constructor <;> linarith

/-- Package the enlarged line without changing its parameter or coding scale. -/
theorem lift_line (h : V * U = 1) (hu : RationalMatrix U) (hv : RationalMatrix V)
    (he : 0 < ε) (he' : ε < 1) (hx : Affine.LineConclusions δ X s)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ a i j,
      (1 - ((min ε (1/2) : ℚ):ℝ)) / Fintype.card β < (U * Affine.family X t a * V) i j ∧
      (U * Affine.family X t a * V) i j < (1 + ((min ε (1/2) : ℚ):ℝ)) / Fintype.card β) :
    ∃ Y : Data 3 (Fintype.card β), Affine.LineConclusions ε Y s ∧
      ∀ t a, Affine.family Y t a =
        Matrix.reindex (Fintype.equivFin β) (Fintype.equivFin β)
          (U * Affine.family X t a * V) := by
  refine transfer_line he he' X s hx.scale hx.simulates (fun M => U * M * V)
    ?_ (fun _ hr => (hu.mul hr).mul hv) hb ?_
  · intro A B t
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  intro t ht
  obtain ⟨_,hj,hw⟩ := hx.controlled t ht.1 ht.2
  refine through (Affine.family X t) (fun a => U * Affine.family X t a * V)
    V U h ?_ ?_ hj hw
  · intro a
    rw [Matrix.mul_assoc V _ U, Matrix.mul_assoc _ V U, h, Matrix.mul_one,
      ← Matrix.mul_assoc, h, Matrix.one_mul]
  intro a b
  rw [Matrix.mul_assoc _ V U, h, Matrix.mul_one]

end Lift

section Tolerance

variable {β : Type} [Fintype β] [Nonempty β] (U : Matrix β (Fin n) ℝ)
    (V : Matrix (Fin n) β ℝ)

omit [NeZero n] in
theorem choose_tolerance {ε : ℚ} (he : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧ ‖U‖ * ‖V‖ * (δ:ℝ) < (ε:ℝ) / Fintype.card β := by
  have he' : (0:ℝ) < ε := by exact_mod_cast he
  obtain ⟨δ,hδ,hd⟩ := exists_rat_btwn
    (show (0:ℝ) < min 1 (((ε:ℝ) / Fintype.card β) / (‖U‖ * ‖V‖ + 1)) from
      lt_min zero_lt_one (by positivity))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
  refine ⟨δ, by exact_mod_cast hδ, by exact_mod_cast hd₁, ?_⟩
  have ht := (lt_div_iff₀ (by positivity : 0 < ‖U‖ * ‖V‖ + 1)).mp hd₂
  linarith

end Tolerance
end Padding

/-- One lower bound on the order works for every tolerance, with a
possibly different rational line at each order and tolerance. -/
theorem eventual_order_lines :
    ∃ n : ℕ, 0 < n ∧ ∀ d ≥ n, ∀ ε : ℚ, 0 < ε → ε < 1 →
      ∃ (X : RationalFamily.Data 3 d) (s : ℕ), Affine.LineConclusions ε X s := by
  obtain ⟨n,hn,lines⟩ := uniform_order_lines
  let _ : NeZero n := ⟨hn.ne'⟩
  refine ⟨n,hn,?_⟩
  intro d hd ε he he'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨δ,hδ,hd',hb⟩ := Padding.choose_tolerance (Padding.embed n k) (Padding.retract n k)
    (lt_min he (by norm_num : (0:ℚ) < 1/2))
  obtain ⟨X,s,hx⟩ := lines δ hδ hd'
  obtain ⟨Y,hy,_⟩ := Padding.lift_line _ _ (Padding.retract_embed n k)
    (Padding.embed_rat n k) (Padding.retract_rat n k) he he' hx
    (fun t ht a => Padding.entry_bound _ _ (Padding.averaging n k) hb
      ((hx.controlled t ht.1 ht.2).1 a))
  have hc : Fintype.card (Padding.Space n k) = n + k := by simp [Padding.Space]
  rw [← hc]
  exact ⟨Y,s,hy⟩

end StrictStability
