module

public import StrictStability.CodingWindow
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! Walsh coordinates for the binary decoder. An unweighted shift sends
a character to zero or to a linear combination of two characters. Their
indices agree except at the tested bit. -/

@[expose] public section
noncomputable section
open Classical

namespace StrictStability.Coding.Walsh

variable {h : ℕ}

abbrev last (h : ℕ) := 2*h+1
abbrev center (h : ℕ) : Fin (2*h+2) := ⟨h+1, by omega⟩

def empty (h : ℕ) : Window h := fun _ => false

def sign (a b : Bool) : ℝ := if a && b then -1 else 1

def W (h : ℕ) : Matrix (Window h) (Window h) ℝ :=
  Matrix.of fun i x => ∏ q, sign (i q) (x q)

theorem bit_orthogonal (a b : Bool) :
    ∑ z : Bool, sign a z * sign z b = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [Fintype.sum_bool, sign]

theorem square (h : ℕ) :
    W h * W h = (Fintype.card (Window h) : ℝ) • (1 : Matrix (Window h) (Window h) ℝ) := by
  ext i j
  have he := Fintype.prod_sum (κ := fun _ : Fin (2*h+2) => Bool)
    (fun q x => sign (i q) x * sign x (j q))
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [W, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← he]
  simp only [bit_orthogonal]
  by_cases h' : i = j
  · subst j
    simp [Window]
  rw [ite_eq_right h', mul_zero]
  obtain ⟨q, hq⟩ := Function.ne_iff.mp h'
  exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

def walsh (h : ℕ) : (Matrix (Window h) (Window h) ℝ)ˣ where
  val := W h
  inv := (Fintype.card (Window h) : ℝ)⁻¹ • W h
  val_inv := by rw [Matrix.mul_smul, square, inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]
  inv_val := by rw [Matrix.smul_mul, square, inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]

def unweighted (h : ℕ) (b : Bool) : Matrix (Window h) (Window h) ℝ :=
  Matrix.of fun x y => if step h b x y then 1 else 0

def nextWindow (x : Window h) (a : Bool) : Window h :=
  Fin.snoc (α := fun _ => Bool) (fun j : Fin (last h) => x j.succ) a

def shift (i : Window h) : Window h :=
  Fin.cons (α := fun _ => Bool) false (fun j : Fin (last h) => i j.castSucc)

def flip (i : Window h) : Window h :=
  fun j => if j = center h then !(i j) else i j

theorem next_legal (x : Window h) (a : Bool) : step h (x (center h)) x (nextWindow x a) := by
  refine ⟨rfl, ?_⟩
  intro j hj
  let k : Fin (last h) := ⟨j,Nat.lt_of_succ_lt_succ hj⟩
  change x k.succ = nextWindow x a k.castSucc
  rw [nextWindow, Fin.snoc_castSucc]

theorem next_unique {x y : Window h} {b : Bool} (hs : step h b x y) :
    y = nextWindow x (y (Fin.last (last h))) := by
  have he : Fin.init y = (fun j : Fin (last h) => x j.succ) := by
    funext j
    exact (hs.2 j.val (Nat.succ_lt_succ j.isLt)).symm
  rw [nextWindow, ← he, Fin.snoc_init_self]

theorem step_sum (x : Window h) (f : Window h → ℝ) (b : Bool) :
    ∑ y, unweighted h b x y * f y =
      if x (center h) = b then f (nextWindow x true) + f (nextWindow x false) else 0 := by
  by_cases h₀ : x (center h) = b
  · subst b
    rw [ite_eq_left rfl]
    have hf (y : Window h) :
        unweighted h (x (center h)) x y * f y =
          (if y = nextWindow x true then f y else 0) +
          (if y = nextWindow x false then f y else 0) := by
      have hn : nextWindow x true ≠ nextWindow x false := by
        intro he
        have := congrFun he (Fin.last (last h))
        simp [nextWindow] at this
      by_cases ht : y = nextWindow x true
      · subst y
        simp [unweighted, next_legal, hn]
      by_cases hz : y = nextWindow x false
      · subst y
        simp [unweighted, next_legal, ht]
      have he : ¬ step h (x (center h)) x y := by
        intro hs
        have hu := next_unique hs
        cases hq : y (Fin.last (last h)) <;> rw [hq] at hu
        · exact hz hu
        exact ht hu
      simp [unweighted, ht, hz, he]
    simp_rw [hf]
    rw [Finset.sum_add_distrib]
    simp
  rw [ite_eq_right h₀]
  exact Finset.sum_eq_zero fun y _ => by
    have hn : ¬step h b x y := fun hs => h₀ hs.1
    simp [unweighted,hn]

theorem W_shift (x i : Window h) (a : Bool) :
    W h (nextWindow x a) i = W h x (shift i) * sign a (i (Fin.last (last h))) := by
  rw [W, Matrix.of_apply, Matrix.of_apply, Fin.prod_univ_castSucc,
    Fin.prod_univ_succ (fun q => sign (x q) (shift i q))]
  simp [nextWindow, shift, sign, last]

theorem W_flip (x i : Window h) :
    W h x (flip i) = sign (x (center h)) true * W h x i := by
  have he (q : Fin (2*h+2)) :
      sign (x q) (flip i q) =
        (if q = center h then sign (x q) true else 1) * sign (x q) (i q) := by
    by_cases hq : q = center h
    · simp only [flip, ite_eq_left hq]
      cases x q <;> cases i q <;> norm_num [sign]
    simp [flip,hq]
  simp only [W, Matrix.of_apply, he, Finset.prod_mul_distrib]
  simp

theorem shift_character (b : Bool) (x i : Window h) :
    (unweighted h b * W h) x i =
      if i (Fin.last (last h)) then 0
      else W h x (shift i) + sign b true * W h x (flip (shift i)) := by
  rw [Matrix.mul_apply, step_sum x (fun y => W h y i), W_shift, W_shift, W_flip]
  cases b <;> cases i (Fin.last (last h)) <;> cases x (center h) <;> simp [sign]

def transformed (h : ℕ) (b : Bool) :=
  (↑(walsh h)⁻¹ : Matrix (Window h) (Window h) ℝ) * unweighted h b *
    (walsh h : Matrix (Window h) (Window h) ℝ)

theorem transformed_entry (h : ℕ) (b : Bool) (j i : Window h) :
    transformed h b j i =
      if i (Fin.last (last h)) then 0
      else (if j = shift i then 1 else 0) + sign b true * (if j = flip (shift i) then 1 else 0) := by
  let A : Matrix (Window h) (Window h) ℝ := ↑(walsh h)⁻¹
  have hw (q : Window h) : ∑ x, A j x * W h x q = if j = q then 1 else 0 := by
    change (A * (walsh h : Matrix (Window h) (Window h) ℝ)) j q = _
    rw [show A * (walsh h : Matrix (Window h) (Window h) ℝ) = 1 by exact Units.inv_mul _, Matrix.one_apply]
  rw [transformed, mul_assoc]
  change (A * (unweighted h b * W h)) j i = _
  rw [Matrix.mul_apply]
  cases he : i (Fin.last (last h))
  · simp only [shift_character, he, Bool.false_eq_true, ite_eq_right, not_false_eq_true, mul_add,
      Finset.sum_add_distrib, hw]
    simp_rw [mul_left_comm (A j _) (sign b true)]
    rw [← Finset.mul_sum, hw]
  simp [shift_character, he]

/-- The center has grade -1. Every step to the right costs two units.
Flipping the center can restore at most one unit. -/
def grade (i : Window h) : ℤ :=
  ∑ j, if i j then (2 * (h:ℤ) + 1 - 2 * (j.val:ℤ)) else 0

theorem grade_shift {i : Window h} (hl : i (Fin.last (last h)) = false)
    (hi : i ≠ empty h) : grade (shift i) + 2 ≤ grade i := by
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hi
  have hx : ∃ j : Fin (last h), i j.castSucc = true := by
    cases q using Fin.lastCases with
    | last => exact False.elim (hq hl)
    | cast j => exact ⟨j,Bool.eq_true_of_not_eq_false hq⟩
  obtain ⟨k,hk⟩ := hx
  let f (j : Fin (last h)) := if i j.castSucc then (2 * (h:ℤ) + 1 - 2 * (j.val:ℤ)) else 0
  let g (j : Fin (last h)) := if i j.castSucc then (2 * (h:ℤ) + 1 - 2 * (j.succ.val:ℤ)) else 0
  have he : (∑ j, g j) + 2 ≤ ∑ j, f j := by
    rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
    have hn (j : Fin (last h)) : 0 ≤ f j - g j := by
      unfold f g
      split <;> simp
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => f j - g j)
      (fun j _ => hn j) (Finset.mem_univ k))
    simp [f, g, hk]
    omega
  unfold grade
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j =>
    if i j then (2 * (h:ℤ) + 1 - 2 * (j.val:ℤ)) else 0)]
  simpa only [shift, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, zero_add,
    Fin.cons_succ, hl, add_zero, Fin.val_castSucc] using he

theorem grade_flip (i : Window h) : grade (flip i) ≤ grade i + 1 := by
  unfold grade
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single (center h)]
  · simp [flip,center]
    split <;> omega
  · intro j _ hj
    simp [flip,hj]
  simp

theorem shift_empty (h : ℕ) : shift (empty h) = empty h := by
  funext j
  cases j using Fin.cases <;> simp [shift, empty]

theorem flip_empty (h : ℕ) : flip (empty h) ≠ empty h := by
  intro he
  have := congrFun he (center h)
  simp [flip, empty] at this

theorem grade_empty (h : ℕ) : grade (empty h) = 0 := by simp [grade,empty]

theorem grade_flip_empty (h : ℕ) : grade (flip (empty h)) = -1 := by
  rw [grade, Finset.sum_eq_single (center h)]
  · simp [flip, empty, center]
    omega
  · intro j _ hj
    simp [flip,empty,hj]
  simp

theorem transformed_empty (h : ℕ) (b : Bool) :
    transformed h b (empty h) (empty h) = 1 := by
  rw [transformed_entry, shift_empty, ite_eq_right (Ne.symm (flip_empty h))]
  simp [empty]

theorem grade_drop (b : Bool) {j i : Window h} (hne : transformed h b j i ≠ 0)
    (hpair : ¬ (j = empty h ∧ i = empty h)) : grade j < grade i := by
  rw [transformed_entry] at hne
  cases hl : i (Fin.last (last h))
  case true => simp [hl] at hne
  by_cases hj : j = shift i
  · have hi : i ≠ empty h := by
      intro he
      exact hpair ⟨by rw [hj,he,shift_empty],he⟩
    rw [hj]
    have := grade_shift hl hi
    omega
  have hf : j = flip (shift i) := by
    by_contra h'
    simp [hl, hj, h'] at hne
  rw [hf]
  by_cases hi : i = empty h
  · rw [hi,shift_empty,grade_flip_empty,grade_empty]
    decide
  have := grade_shift hl hi
  have := grade_flip (shift i)
  omega

end StrictStability.Coding.Walsh
