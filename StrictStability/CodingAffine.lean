module

public import StrictStability.Coding
public import StrictStability.CodingDecoder

/-! Place the two affine factors on the final zeros of the code. The inner
change of basis puts complete letters and the filler in the same coordinates.
The outer similarity acts on the whole binary decoder. -/

@[expose] public section
noncomputable section
namespace StrictStability.Coding

variable {m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
variable (P : Fin m → Quadratic d) (i : d) (u ω v : ℝ)

def position (t : ℝ) (a : Fin m) (j : ℕ) : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  if j < m+3 then scale (Sum.inl i) v
  else if j = m+3 then scale (Sum.inl i) v⁻¹ ^ (m+3) * F (P a) i u ω t
  else G i u ω t

theorem position_list (t : ℝ) (a : Fin m) :
    (read id (m+5)).map (position P i u ω v t a) = weights (P a) i (m+3) u ω v t := by
  change (read id ((m+3)+2)).map _ = _
  rw [read_add, List.map_append, weights]
  congr 1
  · rw [read, List.map_ofFn, ← List.ofFn_const]
    apply congrArg List.ofFn
    funext j
    simp [position, j.isLt]
  simp [read_succ, tail, position]

variable (S : (Matrix (d ⊕ d) (d ⊕ d) ℝ)ˣ)

def inner (t : ℝ) (a : Fin m) := conjugate (position P i u ω v t a) S

def family (t : ℝ) := conjugate (fun a => pad (eval (P a) t)) S

theorem letters_inner (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ) :
    letters (inner P i u ω v S t) = family P S t := by
  funext a
  rw [letters, inner, conjugate_word, word, position_list, weights_prod _ _ _ hu hω hv]
  rfl

theorem position_affine (a : Fin m) (q : ℕ) (t : ℝ) :
    position P i u ω v t a q = (1-t) • position P i u ω v 0 a q +
      t • position P i u ω v 1 a q := by
  have he (X Y : Matrix (d ⊕ d) (d ⊕ d) ℝ) :
      X + t • Y = (1-t) • X + t • (X + Y) := by
    rw [sub_smul, one_smul, smul_add, ← add_assoc, sub_add_cancel]
  unfold position
  split
  · rw [← add_smul, sub_add_cancel, one_smul]
  split
  · rw [F_affine _ _ _ _ t, F_affine _ _ _ _ 1, one_smul, mul_add, mul_add, Matrix.mul_smul]
    exact he _ _
  rw [G_affine _ _ _ t, G_affine _ _ _ 1, one_smul]
  exact he _ _

theorem inner_affine (a : Fin m) (q : ℕ) (t : ℝ) :
    inner P i u ω v S t a q = (1-t) • inner P i u ω v S 0 a q +
      t • inner P i u ω v S 1 a q := by
  unfold inner conjugate
  rw [position_affine _ _ _ _ _ _ _ t, mul_add, add_mul]
  simp

theorem hit_one {x : State m} (hx : x ⟨m+5, by omega⟩ = true) {a : Fin m × ℕ}
    (ha : Hit x a) : a.2 < m+3 := by
  have hq := ha.1
  have he := ha.2 a.2 hq
  rw [Nat.sub_add_cancel hq.le, extend, dite_eq_left (by omega), hx] at he
  simp [bit] at he
  omega

variable (γ : ℝ)
variable (U : (Matrix (State m × (d ⊕ d)) (State m × (d ⊕ d)) ℝ)ˣ)

def pair (t : ℝ) :=
  conjugate (binary (inner P i u ω v S t) (filler (d ⊕ d) γ)) U

theorem pair_one (t : ℝ) :
    pair P i u ω v S γ U t true = pair P i u ω v S γ U 0 true := by
  have h : binary (inner P i u ω v S t) (filler (d ⊕ d) γ) true =
      binary (inner P i u ω v S 0) (filler (d ⊕ d) γ) true := by
    ext x y
    simp only [binary, decoder, Matrix.of_apply]
    split
    next he =>
      by_cases hh : ∃ a, Hit x.1 a
      · rw [weight_hit _ _ hh.choose_spec, weight_hit _ _ hh.choose_spec]
        simp only [inner, conjugate, position, ite_eq_left (hit_one he.1 hh.choose_spec)]
      simp [weight, hh]
    rfl
  unfold pair conjugate
  rw [h]

theorem pair_closed (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ) :
    ClosedWalk (family P S t) (filler (d ⊕ d) γ) (pair P i u ω v S γ U t) (m+5) := by
  rw [← letters_inner P i u ω v S hu hω hv]
  exact decoder_conjugate _ _ _

theorem pair_zero (t : ℝ) :
    pair P i u ω v S γ U t false = (1-t) • pair P i u ω v S γ U 0 false +
      t • pair P i u ω v S γ U 1 false := by
  let A (t : ℝ) := binary (inner P i u ω v S t) (filler (d ⊕ d) γ) false
  have h : A t = (1-t) • A 0 + t • A 1 := by
    ext x y
    simp only [A, binary, decoder, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply]
    split
    · by_cases hh : ∃ a, Hit x.1 a
      · rw [weight_hit _ _ hh.choose_spec, weight_hit _ _ hh.choose_spec,
          weight_hit _ _ hh.choose_spec, inner_affine _ _ _ _ _ _ _ _ t]
        rfl
      simp only [weight, dite_eq_right hh]
      rw [← add_smul, sub_add_cancel, one_smul]
    simp
  change (U : Matrix _ _ ℝ) * A t * (↑U⁻¹ : Matrix _ _ ℝ) = _
  simp only [h, Matrix.mul_add, Matrix.add_mul]
  simp [A, pair, conjugate]

variable [NeZero m] [Nonempty d]

theorem pair_radius (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ)
    {a ε : ℝ} (hA : Near (family P S t) a) (hD : Near (pair P i u ω v S γ U t) ε)
    (hγ : γ ≤ 1) (hl : (1 - γ) * ((1+a)/(1-a)) < 1-a) :
    jsr (pair P i u ω v S γ U t) = jsr (family P S t) ^ (((m+5 : ℕ) : ℝ)⁻¹) :=
  (pair_closed P i u ω v S γ U hu hω hv t).near_radius hA hD (by omega) hγ hl

theorem pair_schur (hu : u ≠ 0) (hω : ω ≠ 0) (hv : v ≠ 0) (t : ℝ)
    {a ε : ℝ} (hA : Near (family P S t) a) (hD : Near (pair P i u ω v S γ U t) ε)
    (hγ : γ ≤ 1) (hl : (1 - γ) * ((1+a)/(1-a)) < 1-a)
    (hs : ∀ w, w ≠ [] → ∀ z ∈ spectrum ℂ ((word (family P S t) w).map Complex.ofReal),
      ‖z‖ < 1) (w : List Bool) (hw : w ≠ []) :
    ∀ z ∈ spectrum ℂ ((word (pair P i u ω v S γ U t) w).map Complex.ofReal), ‖z‖ < 1 :=
  (pair_closed P i u ω v S γ U hu hω hv t).near_schur hA hD hγ hl hs w hw

end StrictStability.Coding
