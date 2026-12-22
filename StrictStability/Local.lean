module

public import StrictStability.MarginBound

/-! # Strict stability in every neighborhood of the averaging pair

For every sufficiently large order, the line has prescribed common row
sums and common column sums. The four exceptional indices are distinct. -/

@[expose] public section
namespace StrictStability
open RationalFamily

namespace Margins

/-- The same four coordinates work for both letters and every parameter. -/
def Prescribed {d : ℕ} (a : ℚ) (Y : Data 3 d) : Prop :=
  ∃ f : Fin 4 → Fin d, Function.Injective f ∧
    ∀ (t : ℝ) (b : Fin 2) (i : Fin d),
      (∑ j, Affine.family Y t b i j) = profile (f 0) (f 1) i a ∧
      (∑ j, Affine.family Y t b j i) = profile (f 2) (f 3) i a

variable {n : ℕ} {a : ℚ}

private theorem prescribed {Y : Data 3 (Fintype.card (Idx n))} {X : Data 3 n}
    (h : ∀ t b, Affine.family Y t b =
      Matrix.reindex (Fintype.equivFin (Idx n)) (Fintype.equivFin (Idx n))
        (lift n a (Affine.family X t b))) : Prescribed a Y := by
  let E := Fintype.equivFin (Idx n)
  refine ⟨fun j => E (.inr j), E.injective.comp Sum.inr_injective, ?_⟩
  intro t b i
  rw [h]
  let A := Affine.family X t b
  constructor
  · change ∑ j, lift n a A (E.symm i) (E.symm j) = _
    rw [Equiv.sum_comp E.symm (fun j => lift n a A (E.symm i) j), row]
    simp only [profile, Equiv.symm_apply_eq]
  · change ∑ j, lift n a A (E.symm j) (E.symm i) = _
    rw [Equiv.sum_comp E.symm (fun j => lift n a A j (E.symm i)), col]
    simp only [profile, Equiv.symm_apply_eq]

theorem add_margins [NeZero n] {ε δ : ℚ}
    (he : 0 < ε) (he' : ε < 1) (ha : 0 < a)
    {X : Data 3 n} {s : ℕ} (hx : Affine.LineConclusions δ X s)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ b i j,
      (1 - (↑(min ε (1/2)) : ℝ)) / Fintype.card (Idx n) < lift n a (Affine.family X t b) i j ∧
      lift n a (Affine.family X t b) i j < (1 + (↑(min ε (1/2)) : ℝ)) / Fintype.card (Idx n)) :
    ∃ Y : Data 3 (n+4), Affine.LineConclusions ε Y s ∧ Prescribed a Y := by
  have hpos : 0 < (a:ℝ) := by exact_mod_cast ha
  have hspec (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :=
    through (Affine.family X t) (fun b => lift n a (Affine.family X t b))
      (Q n a) (P n a) (qp n a)
      (fun _ => compress n a _ hpos) (fun _ _ => insert n a _ _ hpos)
      (hx.promise t ht.1 ht.2).radius (hx.promise t ht.1 ht.2).schur
  obtain ⟨Y,hy,heq⟩ := transfer_line he he' X s hx.scale hx.simulates (lift n a)
    (affine n a) (fun A => rational n A a) hn hspec
  have card : Fintype.card (Idx n) = n + 4 := by simp [Idx]
  rw [← card]
  exact ⟨Y,hy,prescribed heq⟩

end Margins

/-- All sufficiently large dimensions admit a line with fixed margins.
Choose the dimension before both the entry tolerance and the excess. -/
theorem local_lines :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d ≥ d₀, ∀ ε a : ℚ, 0 < ε → ε < 1 → 0 < a → a ≤ ε/16 →
      ∃ (X : Data 3 d) (s : ℕ), Affine.LineConclusions ε X s ∧ Margins.Prescribed a X := by
  obtain ⟨m,hm,lines⟩ := eventual_order_lines
  refine ⟨m+4, by omega, ?_⟩
  intro d hd ε a he he' ha ha'
  let n := d - 4
  have hmn : m ≤ n := by omega
  have hd' : d = n + 4 := by omega
  let _ : NeZero n := ⟨by omega⟩
  have ha'' : a ≤ min ε (1/2) / 8 := by
    rcases le_total ε (1/2) with h | h
    · rw [min_eq_left h]
      linarith
    rw [min_eq_right h]
    linarith
  obtain ⟨δ,hδ,hδ',hn⟩ := Margins.tolerance n (min ε (1/2)) a
    (lt_min he (by norm_num)) (lt_of_le_of_lt (min_le_left _ _) he') ha ha''
  obtain ⟨X,s,hX⟩ := lines n hmn δ hδ hδ'
  obtain ⟨Y,hY,hy⟩ := Margins.add_margins he he' ha hX
    (fun t ht b => hn _ ((hX.controlled t ht.1 ht.2).1 b))
  rw [hd']
  exact ⟨Y,s,hY,hy⟩

end StrictStability
