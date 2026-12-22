module

public import StrictStability.FoldingLanguage

/-! # Counting overlapping forbidden blocks from disjoint defects -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability.Folding

theorem starts_drop (F : Signs → Prop) (l k : ℕ) (w : Signs) :
    starts F l w ≤ k + starts F l (w.drop k) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil => simp [starts]
    | cons a u =>
      rw [starts,List.drop_succ_cons]
      have := ih u
      have := miss_le F ((a::u).take l)
      omega

/-- Skip one letter at a good start and a whole block at a bad start.
The latter choice accounts for at most l overlapping starts. -/
theorem greedy_blocks (F : Signs → Prop) {l : ℕ} (hl : 0 < l) (w : Signs) :
    ∃ bs : List Signs, bs.flatten = w ∧ (∀ b ∈ bs, b.length ≤ l) ∧
      starts F l w ≤ l * bad F bs := by
  classical
  match w with
  | [] => exact ⟨[],rfl,by simp,by simp [starts]⟩
  | a :: u =>
    by_cases h : F ((a::u).take l)
    · obtain ⟨bs,hb,hs,hc⟩ := greedy_blocks F hl u
      refine ⟨[a]::bs,by simp [hb],by simp; exact ⟨hl,hs⟩,?_⟩
      rw [starts,bad_cons]
      simp only [miss,h,ite_true,zero_add]
      exact hc.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    · have : ((a::u).drop l).length < (a::u).length := by simp; omega
      obtain ⟨bs,hb,hs,hc⟩ := greedy_blocks F hl ((a::u).drop l)
      refine ⟨(a::u).take l::bs, by simp [hb],by simp; exact hs,?_⟩
      rw [bad_cons, ite_eq_right h, Nat.mul_add, Nat.mul_one, add_comm]
      exact (starts_drop F l l (a::u)).trans (Nat.add_le_add_left hc _)
termination_by w.length

theorem overlapping {d : Type} [Fintype d] [DecidableEq d]
    {A : Bool → Matrix d d ℝ} {F : Signs → Prop} (h : Detects A F)
    (l : ℕ) (hl : 0 < l) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℕ, ∀ w, δ ≤ ‖word A w‖ → starts F l w ≤ C := by
  obtain ⟨K,hK⟩ := h.defects δ hδ l
  refine ⟨l*K,fun w hw => ?_⟩
  obtain ⟨bs,he,hs,hc⟩ := greedy_blocks F hl w
  exact hc.trans (Nat.mul_le_mul_left l (hK bs hs (he.symm ▸ hw)))

end StrictStability.Folding
