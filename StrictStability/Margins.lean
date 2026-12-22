module

public import StrictStability.Main

/-! A rational affine embedding with fixed row and column sums.
The extra two pairs of coordinates separately control the row and column sums. -/
@[expose] public section
noncomputable section
namespace StrictStability.Margins
open Coding
abbrev Idx (n : ℕ) := Fin n ⊕ Fin 4

def profile {I : Type} [DecidableEq I] (p q i : I) (a : ℝ) : ℝ :=
  1 + (if i = p then a else 0) - (if i = q then a else 0)

variable (n : ℕ) (a : ℝ)

def u : Matrix (Idx n) Unit ℝ :=
  .of fun i _ => profile (.inr 0) (.inr 1) i a

def v : Matrix Unit (Idx n) ℝ :=
  .of fun _ j => profile (.inr 2) (.inr 3) j a / (n+4 : ℝ)

def e : Matrix (Fin n) Unit ℝ := .of fun _ _ => 1
def p : Matrix Unit (Fin n) ℝ := .of fun _ _ => 1 / (n:ℝ)
def J := e n * p n

def P : Matrix (Idx n) (Fin n) ℝ := .of fun i j =>
  match i with
  | .inl k => if k = j then 1 else 0
  | .inr k => ![0,0, -1/2 + (n+4:ℝ)/(2*a*n), -1/2 - (n+4:ℝ)/(2*a*n)] k

def Q : Matrix (Fin n) (Idx n) ℝ := .of fun i j =>
  match j with
  | .inl k => if i = k then 1 else 0
  | .inr k => ![-1/2 + 1/(2*a), -1/2 - 1/(2*a), 0, 0] k

def lift (A : Matrix (Fin n) (Fin n) ℝ) :=
  u n a * v n a + P n a * (A - J n) * Q n a

theorem qp : Q n a * P n a = 1 := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Q, P, Matrix.one_apply]

theorem qu (ha : 0 < a) : Q n a * u n a = e n := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Q, u, e, profile]
  field_simp
  ring

theorem vu : v n a * u n a = 1 := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, u, v, profile]
  field_simp
  ring

theorem vp [NeZero n] (ha : 0 < a) : v n a * P n a = p n := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, v, P, p, profile]
  field_simp
  ring

theorem colP (j : Fin n) : ∑ i, P n a i j = 0 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_four, P]

theorem rowQ (i : Fin n) : ∑ j, Q n a i j = 0 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_four, Q]

theorem colU : ∑ i, u n a i () = (n:ℝ) + 4 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_four, u, profile]
  ring

theorem rowV : ∑ j, v n a () j = 1 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_four, v, profile]
  field_simp
  ring

variable (A B : Matrix (Fin n) (Fin n) ℝ)

theorem row (i : Idx n) :
    ∑ j, lift n a A i j = profile (.inr 0) (.inr 1) i a := by
  have hz : ∑ j, (P n a * (A - J n) * Q n a) i j = 0 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, rowQ, mul_zero, Finset.sum_const_zero]
  simp only [lift, Matrix.add_apply, Finset.sum_add_distrib, hz, add_zero]
  simp only [Matrix.mul_apply, Fintype.sum_unique, ← Finset.mul_sum]
  change u n a i () * (∑ j, v n a () j) = _
  rw [rowV,mul_one]
  rfl

theorem col (j : Idx n) :
    ∑ i, lift n a A i j = profile (.inr 2) (.inr 3) j a := by
  have hz : ∑ i, (P n a * (A - J n) * Q n a) i j = 0 := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, colP, zero_mul, Finset.sum_const_zero]
  simp only [lift, Matrix.add_apply, Finset.sum_add_distrib, hz, add_zero]
  simp only [Matrix.mul_apply, Fintype.sum_unique, ← Finset.sum_mul, colU, v, Matrix.of_apply]
  field_simp

theorem affine (t : ℝ) :
    lift n a ((1-t) • A + t • B) = (1-t) • lift n a A + t • lift n a B := by
  simp only [lift, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem rational (q : ℚ) (hA : RationalMatrix A) :
    RationalMatrix (lift n q A) := by
  have hu : RationalMatrix (u n q) := by
    intro i j
    refine ⟨1 + (if i = .inr 0 then q else 0) - (if i = .inr 1 then q else 0), ?_⟩
    simp [u, profile, apply_ite Rat.cast]
  have hv : RationalMatrix (v n q) := by
    intro i j
    refine ⟨(1 + (if j = .inr 2 then q else 0) - (if j = .inr 3 then q else 0))/(n+4), ?_⟩
    simp [v, profile, apply_ite Rat.cast]
  have hp : RationalMatrix (P n q) := by
    rintro (i|i) j
    · exact ⟨if i = j then 1 else 0,by simp [P,apply_ite Rat.cast]⟩
    refine ⟨![0,0, -1/2 + (n+4:ℚ)/(2*q*n), -1/2 - (n+4:ℚ)/(2*q*n)] i,?_⟩
    fin_cases i <;> simp [P]
  have hq : RationalMatrix (Q n q) := by
    rintro i (j|j)
    · exact ⟨if i = j then 1 else 0,by simp [Q,apply_ite Rat.cast]⟩
    refine ⟨![-1/2 + 1/(2*q), -1/2 - 1/(2*q), 0, 0] j,?_⟩
    fin_cases j <;> simp [Q]
  have hj : RationalMatrix (J n) := by
    intro i j
    exact ⟨1/(n:ℚ),by simp [J, e, p, Matrix.mul_apply]⟩
  exact (hu.mul hv).add ((hp.mul (hA.sub hj)).mul hq)

variable [NeZero n]

theorem pe : p n * e n = 1 := by
  ext
  simp [p,e,Matrix.mul_apply]

theorem compress (ha : 0 < a) : Q n a * lift n a A * P n a = A := by
  rw [lift, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, qu n a ha,
    Matrix.mul_assoc, vp n a ha, ← Matrix.mul_assoc (Q n a),
    ← Matrix.mul_assoc (Q n a), qp, Matrix.one_mul, Matrix.mul_assoc, qp,
    Matrix.mul_one, ← J]
  abel

theorem insert (ha : 0 < a) :
    lift n a A * P n a * Q n a * lift n a B = lift n a A * lift n a B := by
  have h : lift n a A * P n a * Q n a * u n a = lift n a A * u n a := by
    rw [Matrix.mul_assoc, qu n a ha, lift, Matrix.add_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.mul_assoc (u n a), vp n a ha, Matrix.mul_assoc _ (Q n a),
      qp, Matrix.mul_one, Matrix.mul_assoc (u n a), pe, Matrix.mul_assoc (u n a),
      vu, Matrix.mul_assoc _ (Q n a), qu n a ha]
  unfold lift at *
  rw [Matrix.mul_add, Matrix.mul_add (u n a * v n a + _), ← Matrix.mul_assoc, h,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Q n a), qp,
    Matrix.mul_one]
  simp only [Matrix.mul_assoc]

end StrictStability.Margins
