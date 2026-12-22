module

public import StrictStability.Main

/-! # Transfer of the affine reduction under a rational affine lift

The conclusion identifies every lifted matrix, including at parameters
outside the unit interval. This makes entrywise identities such as
prescribed row and column sums available after relabelling. -/

@[expose] public section
noncomputable section
namespace StrictStability
open Coding RationalFamily

/-- Retain the scale, all decision results and the exact affine line
under a lift which preserves strict stability on the unit interval. -/
theorem transfer_line {n : ℕ} [NeZero n] {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {ε : ℚ} (he : 0 < ε) (he' : ε < 1) (X : Data 3 n) (s : ℕ)
    (hpos : 0 < s) (hs : Affine.Simulates X s) (L : Matrix (Fin n) (Fin n) ℝ → Matrix D D ℝ)
    (hmix : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ),
      L ((1-t) • A + t • B) = (1-t) • L A + t • L B)
    (hrat : ∀ A, RationalMatrix A → RationalMatrix (L A))
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ a i j,
      (1 - (↑(min ε (1/2)) : ℝ)) / Fintype.card D < L (Affine.family X t a) i j ∧
      L (Affine.family X t a) i j < (1 + (↑(min ε (1/2)) : ℝ)) / Fintype.card D)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, let A := Affine.family X t
      let B := fun a => L (A a)
      jsr B ≤ 1 ∧ SchurWords B ∧ (jsr A < 1 ↔ jsr B < 1)) :
    ∃ Y : Data 3 (Fintype.card D), Affine.LineConclusions ε Y s ∧
      ∀ t a, Affine.family Y t a = Matrix.reindex (Fintype.equivFin D)
        (Fintype.equivFin D) (L (Affine.family X t a)) := by
  let e := Fintype.equivFin D
  -- Only the three endpoints need rational encodings.
  have nonneg (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (a : Fin 2) :
      Entrywise (L (Affine.family X t a)) := by
    have small : (↑(min ε (1/2)) : ℝ) < 1 := by
      exact_mod_cast lt_of_le_of_lt (min_le_left ε (1/2)) he'
    intro i j
    exact le_trans (div_nonneg (sub_nonneg.mpr small.le) (Nat.cast_nonneg _))
      (hn t ht a i j).1.le
  have rat (a : Fin 3) : RationalNN (L (decode X a)) := by
    apply RationalMatrix.toNN (hrat _ ?_)
    · fin_cases a
      · exact nonneg 0 ⟨le_rfl, zero_le_one⟩ 0
      · simpa [Affine.family] using nonneg 0 ⟨le_rfl, zero_le_one⟩ 1
      · simpa [Affine.family] using nonneg 1 ⟨zero_le_one, le_rfl⟩ 1
    · intro i j
      exact ⟨(X.1 a i j : ℚ) / denom X, by simp [decode]⟩
  obtain ⟨Y,hY⟩ := exists_data (fun a => Matrix.reindex e e (L (decode X a)))
    (fun a i j => rat a (e.symm i) (e.symm j))
  have eq (t : ℝ) : Affine.family Y t =
      fun a => Matrix.reindex e e (L (Affine.family X t a)) := by
    funext a
    simp only [Affine.family,hY]
    split
    · rfl
    · rw [hmix]
      rfl
  -- Permuting the coordinates preserves the joint radius and the Schur test.
  let B := fun (t : ℝ) (a : Fin 2) => L (Affine.family X t a)
  have radius (t : ℝ) : jsr (Affine.family Y t) = jsr (B t) := by
    rw [eq]
    exact jsr_reindex (B t) (Equiv.refl _) e
  have bounded : Affine.Controlled (min ε (1/2)) Y := by
    intro t ht ht'
    obtain ⟨bound, schur, _⟩ := hc t ⟨ht,ht'⟩
    rw [radius,eq]
    exact ⟨fun a i j => hn t ⟨ht,ht'⟩ a (e.symm i) (e.symm j), bound,
      schur_reindex (B t) (Equiv.refl _) e schur⟩
  have sim : Affine.Simulates Y s := by
    intro c
    have ht := Affine.interval (Affine.address s (Encodable.encode c))
    rw [Affine.address_spec] at ht
    rw [radius]
    exact (hs c).trans (hc _ ⟨ht.1.le, ht.2⟩).2.2
  exact ⟨Y,Affine.line_conclusions he he'
    (Affine.tight_promise bounded (min_le_right _ _) (min_le_left _ _)) sim
    hpos,fun t a => congrFun (eq t) a⟩

end StrictStability
