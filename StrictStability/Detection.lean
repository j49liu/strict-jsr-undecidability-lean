module

public import StrictStability.Language
public import StrictStability.Tensor

/-! Matrix products recognizing finite factors. The bounded number of bad
disjoint blocks is stable under tensor products and variable-length coding. -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator Kronecker
namespace StrictStability
variable {ι κ d e : Type}

open Classical in
def bad (F : List ι → Prop) (blocks : List (List ι)) : ℕ :=
  blocks.countP fun b => decide (¬ F b)

open Classical in
theorem bad_cons (F : List ι → Prop) (b : List ι) (bs : List (List ι)) :
    bad F (b :: bs) = bad F bs + if F b then 0 else 1 := by
  by_cases h : F b <;> simp [bad, h]

theorem bad_and (F G : List ι → Prop) (bs : List (List ι)) :
    bad (fun b => F b ∧ G b) bs ≤ bad F bs + bad G bs := by
  induction bs with
  | nil => simp [bad]
  | cons b bs ih =>
    rw [bad_cons, bad_cons, bad_cons]
    by_cases hf : F b <;> by_cases hg : G b <;> simp [hf, hg] <;> omega

theorem bad_lt (F : List ι → Prop) (bs : List (List ι)) (h : bad F bs < bs.length) :
    ∃ b ∈ bs, F b := by
  classical
  by_contra! h'
  have he : bad F bs = bs.length := List.countP_eq_length.mpr (by simpa using h')
  omega

variable [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

/-- A form of Proposition 2.2 adapted to simultaneous tracks.
Every block in a partition has bounded length. Only a bounded number of
blocks can be forbidden, independent of the length of the whole word. -/
structure Detects (A : ι → Matrix d d ℝ) (F : List ι → Prop) : Prop where
  factorial : Factorial F
  bounded : ∃ K : ℝ, 0 < K ∧ ∀ w, ‖word A w‖ ≤ K
  lower : ∃ c : ℝ, 0 < c ∧ ∀ w, F w → c ≤ ‖word A w‖
  defects : ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, ∃ K : ℕ, ∀ bs : List (List ι),
    (∀ b ∈ bs, b.length ≤ L) → δ ≤ ‖word A bs.flatten‖ → bad F bs ≤ K

namespace Detects
variable {A : ι → Matrix d d ℝ} {F : List ι → Prop}

theorem jsr_le_one [Fintype ι] [Nonempty ι] (h : Detects A F) : jsr A ≤ 1 := by
  obtain ⟨_, _, hu⟩ := h.bounded
  exact jsr_le_one_of_bounded A hu

/-- The two-sided compactness step of Proposition 2.3. -/
theorem jsr_eq_one_iff [Fintype ι] [Nonempty ι] (h : Detects A F) :
    jsr A = 1 ↔ Admits F := by
  rw [admits_iff h.factorial]
  constructor
  · intro he n
    obtain ⟨K, hK⟩ := h.defects 1 one_pos n
    let N := (K+1)*n
    have hp : 1 ≤ peak A N := by
      by_cases hn : N = 0
      · have hI : 1 ≤ peak A 0 := by
          have h1 := jsr_pow_le_peak A (Nat.succ_pos 0)
          rw [he, one_pow] at h1
          have h0 := peak_add A 0 1
          rw [Nat.zero_add] at h0
          exact le_of_mul_le_mul_right (by simpa using h0 : 1 * peak A 1 ≤ peak A 0 * peak A 1)
            (zero_lt_one.trans_le h1)
        exact hn.symm ▸ hI
      simpa [he] using jsr_pow_le_peak A (Nat.pos_of_ne_zero hn)
    obtain ⟨w, hw, hw'⟩ := peak_attained A N
    obtain ⟨bs, hbs, hlen, hb⟩ := partition_word w (K+1) n hw
    have hbad := hK bs (fun b hmem => (hb b hmem).le) (by rw [hbs, ← hw']; exact hp)
    obtain ⟨b, hm, hf⟩ := bad_lt F bs (by omega)
    exact ⟨b, hb b hm, hf⟩
  · intro hw
    apply le_antisymm h.jsr_le_one
    by_contra! hs
    obtain ⟨C, r, hC, _, hr, hub⟩ := (strict_stability_iff_exponential A).mp hs
    obtain ⟨c, hc, hl⟩ := h.lower
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hc hC) hr
    obtain ⟨w, he, hf⟩ := hw n
    have hu := (hl w hf).trans (hub w)
    rw [he, mul_comm] at hu
    exact (not_lt_of_ge hu) ((lt_div_iff₀ hC).mp hn)

theorem tensor [Nonempty d] [Nonempty e] {B : ι → Matrix e e ℝ} {G : List ι → Prop}
    (h : Detects A F) (g : Detects B G) :
    Detects (fun i => A i ⊗ₖ B i) (fun w => F w ∧ G w) := by
  obtain ⟨U, hU, hu⟩ := h.bounded
  obtain ⟨V, hV, hv⟩ := g.bounded
  obtain ⟨x, hx, hX⟩ := h.lower
  obtain ⟨y, hy, hY⟩ := g.lower
  constructor
  · exact fun _ _ hw hfg => ⟨h.factorial hw hfg.1, g.factorial hw hfg.2⟩
  · refine ⟨U*V, mul_pos hU hV, fun w => ?_⟩
    rw [tensor_word, tensor_norm]
    exact mul_le_mul (hu _) (hv _) (norm_nonneg _) hU.le
  · refine ⟨x*y, mul_pos hx hy, fun w hw => ?_⟩
    rw [tensor_word, tensor_norm]
    exact mul_le_mul (hX w hw.1) (hY w hw.2) hy.le (norm_nonneg _)
  · intro δ hδ L
    obtain ⟨K, hK⟩ := h.defects _ (div_pos hδ hV) L
    obtain ⟨M, hM⟩ := g.defects _ (div_pos hδ hU) L
    refine ⟨K+M, fun bs hl hp => ?_⟩
    rw [tensor_word, tensor_norm] at hp
    apply (bad_and F G bs).trans
    apply Nat.add_le_add (hK bs hl _) (hM bs hl _)
    · rw [div_le_iff₀ hV]
      exact hp.trans (mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _))
    · rw [div_le_iff₀ hU, mul_comm]
      exact hp.trans (mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _))

theorem substitute_word (A : ι → Matrix d d ℝ) (l : κ → List ι) (w : List κ) :
    word (fun i => word A (l i)) w = word A (w.flatMap l) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih]

theorem substitute [Fintype κ] (h : Detects A F) (l : κ → List ι) :
    Detects (fun i => word A (l i)) (fun w => F (w.flatMap l)) := by
  constructor
  · exact fun _ _ hsub hp => h.factorial (hsub.flatMap l) hp
  · obtain ⟨K, hk, hu⟩ := h.bounded
    exact ⟨K, hk, fun w => by rw [substitute_word]; exact hu _⟩
  · obtain ⟨c, hc, hl⟩ := h.lower
    exact ⟨c, hc, fun w hw => by rw [substitute_word]; exact hl _ hw⟩
  · intro δ hδ L
    let D := Finset.univ.sup fun i => (l i).length
    have hlen (w : List κ) : (w.flatMap l).length ≤ w.length * D := by
      induction w with
      | nil => simp
      | cons i w ih =>
        have hi : (l i).length ≤ D := Finset.le_sup (f := fun i => (l i).length) (Finset.mem_univ i)
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        omega
    obtain ⟨K, hK⟩ := h.defects δ hδ (L*D)
    refine ⟨K, fun bs hl hp => ?_⟩
    have hflat : (bs.map (List.flatMap l)).flatten = bs.flatten.flatMap l := by
      clear hp hl
      induction bs with
      | nil => rfl
      | cons b bs ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_append, ih]
    have hbad : bad (fun w => F (w.flatMap l)) bs = bad F (bs.map (List.flatMap l)) := by
      simp [bad, List.countP_map, Function.comp_def]
    rw [hbad]
    apply hK
    · intro b hm
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
      exact (hlen w).trans (Nat.mul_le_mul_right D (hl w hw))
    · rw [hflat, ← substitute_word]
      exact hp

end Detects
end StrictStability
