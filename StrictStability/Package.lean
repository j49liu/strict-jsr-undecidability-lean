module

public import StrictStability.Denominators
public import StrictStability.Reindex
public import StrictStability.CodingBasis
public import StrictStability.Statements

/-! # Packaging a positive affine decoder as three integer tables -/

@[expose] public section
noncomputable section
namespace StrictStability.Affine
open RationalFamily
open Nat.Partrec (Code)

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The bit true selects the constant letter. -/
def bit : Fin 2 ≃ Bool := finTwoEquiv.trans (Equiv.swap true false)

theorem bit_zero : bit 0 = true := by decide
theorem bit_one : bit 1 = false := by decide

def relabel (D : Bool → Matrix d d ℝ) (a : Fin 2) :=
  Matrix.reindex (Fintype.equivFin d) (Fintype.equivFin d) (D (bit a))

theorem jsr_relabel (D : Bool → Matrix d d ℝ) : jsr (relabel D) = jsr D :=
  jsr_reindex D bit (Fintype.equivFin d)

theorem schur_relabel {D : Bool → Matrix d d ℝ} (h : SchurWords D) : AllSchur (relabel D) :=
  schur_reindex D bit (Fintype.equivFin d) h

/-- Only the three distinct endpoint matrices require rationality. -/
structure Endpoints (D : ℝ → Bool → Matrix d d ℝ) : Prop where
  constant : ∀ t, D t true = D 0 true
  mix : ∀ t, D t false = (1-t) • D 0 false + t • D 1 false
  rational : RationalNN (D 0 true) ∧ RationalNN (D 0 false) ∧ RationalNN (D 1 false)

variable {D : ℝ → Bool → Matrix d d ℝ}

omit [DecidableEq d] in
theorem Endpoints.data (h : Endpoints D) :
    ∃ X : Data 3 (Fintype.card d), ∀ t, family X t = relabel (D t) := by
  let J := Fintype.equivFin d
  let B := ![D 0 true, D 0 false, D 1 false]
  have hr (a : Fin 3) : RationalNN (B a) := by
    fin_cases a
    · exact h.rational.1
    · exact h.rational.2.1
    · exact h.rational.2.2
  obtain ⟨X,hX⟩ := exists_data (fun a => Matrix.reindex J J (B a))
    (fun a i j => hr a (J.symm i) (J.symm j))
  refine ⟨X, fun t => ?_⟩
  funext a
  have ha : a = 0 ∨ a = 1 := by omega
  rcases ha with rfl | rfl
  · rw [family, ite_eq_left rfl, hX, relabel, bit_zero, h.constant t]
    rfl
  · rw [family, ite_eq_right (by decide : (1:Fin 2) ≠ 0), hX, relabel, bit_one, h.mix t]
    rfl

variable [Nonempty d]

/-- The closed entry bounds with margin b give the strict bounds with
margin ε. Both entries and spectral conditions hold for every real t. -/
theorem package {ε : ℚ} {b : ℝ} {s : ℕ} (he : b < ε)
    (h : Endpoints D)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1,
      Coding.Near (D t) b ∧ jsr (D t) ≤ 1 ∧ SchurWords (D t))
    (hs : ∀ c : Code, Halts c ↔
      jsr (D (((4:ℝ)^s)⁻¹ ^ spacing (Encodable.encode c))) < 1) :
    ∃ X : Data 3 (Fintype.card d), Controlled ε X ∧ Simulates X s := by
  obtain ⟨X,hX⟩ := h.data
  refine ⟨X, ?_, ?_⟩
  · intro t ht ht'
    obtain ⟨hn,hu,hw⟩ := hc t ⟨ht,ht'⟩
    rw [hX, jsr_relabel]
    refine ⟨?_, hu, schur_relabel hw⟩
    intro a i j
    have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
    let J := Fintype.equivFin d
    have h₁ := hn.entries (bit a) (J.symm i) (J.symm j)
    exact ⟨lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith only [he]) hd) h₁.1,
      lt_of_le_of_lt h₁.2 (div_lt_div_of_pos_right (by linarith only [he]) hd)⟩
  · intro c
    rw [hX, jsr_relabel]
    exact hs c

end StrictStability.Affine
