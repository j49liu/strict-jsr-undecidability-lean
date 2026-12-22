module

public import StrictStability.Aperiodicity

/-!
# Fourth powers and a common exponent for short periods

Decimating at the even arguments halves any even candidate period.
For an odd period, two copies of the period flip the shallow sign.
-/

@[expose] public section
namespace StrictStability
open scoped Matrix.Norms.Operator

namespace Paperfolding
open Phase

theorem no_double_period {z : ℤ} {b : Directive} {x : ℤ → Bool} (hx : Fits z b x)
    (n : ℕ) (hn : 0 < n) :
    ¬ ∀ i : ℤ, 0 ≤ i → i < 2*n → x i = x (2*n + i) := by
  induction n using Nat.strong_induction_on generalizing x z b with
  | h n ih =>
    intro he
    by_cases h : n%2 = 0
    · let a := z%2
      have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; omega
      have h' : (z+a)%2 = 0 := by unfold a; omega
      apply ih (n/2) (by omega) (hx.half h') (by omega)
      intro j hj hj'
      have e := he (2*j+a) (by omega) (by omega)
      rw [show 2*(n:ℤ)+(2*j+a) = 2*(2*((n/2:ℕ):ℤ)+j)+a by omega] at e
      exact e
    · let i := (1-z)%2
      have hi : 0 ≤ i ∧ i ≤ 1 := by unfold i; omega
      have ho : (z+i)%2 ≠ 0 := by unfold i; omega
      have hf : chi (z+(2*(n:ℤ)+i)) = !chi (z+i) := by
        rw [← chi_move ho]
        unfold chi
        rw [show (z+(2*(n:ℤ)+i))%4 = (z+i+2)%4 by omega]
      have e := he i hi.1 (by omega)
      rw [hx i 0 (z+i) (by simp) ho, hx _ 0 (z+(2*(n:ℤ)+i)) (by simp) (by omega), hf] at e
      cases b 0 <;> simp_all

theorem fourth_power_free (w : List Bool) (hw : w ≠ []) : ¬ Factor (copies w 4) := by
  rintro ⟨z,b,x,hx,he⟩
  have ha : copies w 4 = copies w 2 ++ copies w 2 := by
    simp [show 4 = 2+2 from rfl, copies]
  rw [ha, List.length_append, segment_add, zero_add] at he
  have h₀ := congrArg (List.take (copies w 2).length) he
  have h₁ := congrArg (List.drop (copies w 2).length) he
  simp at h₀
  simp at h₁
  have eq := h₀.trans h₁.symm
  apply no_double_period hx w.length (List.length_pos_iff.mpr hw)
  intro i hi ht
  have h : i.toNat < 2*w.length := by omega
  simpa [Int.toNat_of_nonneg hi] using congrFun (List.ofFn_injective eq) ⟨i.toNat,h⟩

end Paperfolding

namespace Detects
variable {d : Type} [Fintype d] [DecidableEq d] {A : Bool → Matrix d d ℝ}

/-- If K bounds disjoint forbidden blocks of length at most 4L, then
4(K+1) repeats drive every product of period at most L below δ. -/
theorem short_periods {L K : ℕ} {δ : ℝ}
    (bound : ∀ bs : List (List Bool), (∀ b ∈ bs, b.length ≤ 4*L) →
      δ ≤ ‖word A bs.flatten‖ → bad Paperfolding.Factor bs ≤ K)
    (w : List Bool) (hw : w ≠ []) (hl : w.length ≤ L) :
    ‖word A w ^ (4*(K+1))‖ < δ := by
  rw [pow_mul, ← word_copies, ← word_copies]
  by_contra! hg
  have hb := bound (List.replicate (K+1) (copies w 4)) (by
    intro b h
    rw [(List.mem_replicate.mp h).2, copies_length]
    omega) hg
  obtain ⟨b,hb',hf⟩ := bad_lt Paperfolding.Factor
    (List.replicate (K+1) (copies w 4)) (by simp; omega)
  exact Paperfolding.fourth_power_free w hw ((List.mem_replicate.mp hb').2 ▸ hf)

theorem common_power (h : Detects A Paperfolding.Factor) (L : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∀ w : List Bool, w ≠ [] → w.length ≤ L → ‖word A w ^ n‖ < δ := by
  obtain ⟨K,hK⟩ := h.defects δ hd (4*L)
  exact ⟨4*(K+1), by omega, short_periods hK⟩

end Detects
end StrictStability
