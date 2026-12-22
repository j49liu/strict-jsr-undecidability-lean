module

public import StrictStability.FoldingDefects

/-!
# Controlling the new distance-one defects

Read coarse letters at odd offsets of a retained block. Each occurrence
of a b a b away from the final four starts forces either 000000 or
101010 in the fine defect bits. The distinct starts use distinct odd
offsets, so a summation bounds the new count without any multiplicity.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Cycle

open Finset

variable (w : Cycle)

theorem no_selected_defect (j : ℕ) (h : w.state j % 2 = 0) :
    d w.u j = 0 := by
  have hs : w.selected j = true := by
    cases he : w.selected j
    · cases hu : w.u (j+1) <;> simp [state, he, hu] at h
    · rfl
  simp [selected, active] at hs
  exact hs.1

theorem selected_clean {a n : ℕ} (h : w.Clean a n) (hs : w.state a = 0)
    (j : ℕ) (hj : 2*j < n) : d w.u (a+2*j) = 0 := by
  apply w.no_selected_defect
  rw [w.state_run h _ hj, hs]
  omega

def conflict (i : ℕ) : ℤ := d w.u i * d w.u (i+1)

theorem conflict_cases (i : ℕ) : w.conflict i = 0 ∨
    (w.conflict i = 1 ∧ w.u i = w.u (i+2) ∧ w.u (i+1) = w.u (i+3)) := by
  unfold conflict d
  split <;> split <;> simp_all

theorem conflict_le (i : ℕ) : w.conflict i ≤ 1 :=
  (w.conflict_cases i).elim (fun h => h.trans_le (by decide)) (fun h => h.1.le)

theorem conflict_charge {a k : ℕ} (hk : 0 < k) (h : w.Clean a (2*k))
    (hs : w.state a = 0) (i : ℕ) (hi : i+4 < k) :
    (w.coarse a k hk).conflict i ≤ (w.charge (a+2*i+1) : ℤ) := by
  rcases (w.coarse a k hk).conflict_cases i with hz | ⟨ho,h₁,h₂⟩
  · rw [hz]; exact Nat.cast_nonneg _
  rw [coarse_at w _ _ _ _ (by omega), coarse_at w _ _ _ _ (by omega)] at h₁ h₂
  let t := a+2*i+1
  have he : w.u (t+4) = w.u t := by
    rw [show t+4 = a+2*(i+2)+1 by dsimp [t]; omega]
    exact h₁.symm
  have hf : w.u (t+6) = w.u (t+2) := by
    rw [show t+6 = a+2*(i+3)+1 by dsimp [t]; omega,
      show t+2 = a+2*(i+1)+1 by dsimp [t]; omega]
    exact h₂.symm
  have h₀ : d w.u (t+2) = d w.u t := by
    simp only [d, show t+2+2 = t+4 by omega, he, beq_iff_eq]
    cases w.u t <;> cases w.u (t+2) <;> decide
  have h₄ : d w.u (t+4) = d w.u t := by
    simp only [d, show t+4+2 = t+6 by omega, he, hf]
  have ha : d w.u (t+1) = 0 := by
    rw [show t+1 = a+2*(i+1) by dsimp [t]; omega]
    exact w.selected_clean h hs _ (by omega)
  have hb : d w.u (t+3) = 0 := by
    rw [show t+3 = a+2*(i+2) by dsimp [t]; omega]
    exact w.selected_clean h hs _ (by omega)
  have hc : d w.u (t+5) = 0 := by
    rw [show t+5 = a+2*(i+3) by dsimp [t]; omega]
    exact w.selected_clean h hs _ (by omega)
  rw [ho, charge_cast]
  change (1 : ℤ) ≤ w.localScore t
  rw [localScore, ha, hb, hc, h₀, h₄]
  have hb' : d w.u t = 0 ∨ d w.u t = 1 := by unfold d; split <;> simp
  rcases hb' with h' | h' <;> rw [h'] <;> decide

theorem sum_odd_charge (a n : ℕ) :
    (∑ i ∈ range n, w.charge (a+2*i+1)) ≤ w.budget a (2*n) := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    rw [sum_range_succ, show 2*(n+1) = 2*n+1+1 by omega,
      budget_succ, budget_succ, ← Nat.add_assoc]
    omega

theorem budget_mono (a : ℕ) {k n : ℕ} (h : k ≤ n) : w.budget a k ≤ w.budget a n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [budget_add]
  omega

theorem coarse_bound {a k : ℕ} (hk : 0 < k) (h : w.Clean a (2*k)) (hs : w.state a = 0) :
    (w.coarse a k hk).N 1 ≤ (w.budget a (2*k) : ℝ) + 4 := by
  let v := w.coarse a k hk
  let l := k-4
  have hb : (∑ i ∈ range l, v.conflict i) ≤ (w.budget a (2*k) : ℤ) := by
    calc
      _ ≤ ∑ i ∈ range l, (w.charge (a+2*i+1) : ℤ) := by
        exact sum_le_sum fun i hi => w.conflict_charge hk h hs i (by
          have := mem_range.mp hi
          dsimp [l] at this
          omega)
      _ = ((∑ i ∈ range l, w.charge (a+2*i+1) : ℕ) : ℤ) := by rw [Nat.cast_sum]
      _ ≤ _ := by
        exact_mod_cast (w.sum_odd_charge a l).trans
          (w.budget_mono a (by dsimp [l]; omega : 2*l ≤ 2*k))
  have ht : (∑ i ∈ range (k-l), v.conflict (l+i)) ≤ (4 : ℤ) := by
    apply (sum_le_sum (s := range (k-l)) (fun i _ => v.conflict_le (l+i))).trans
    simp
    dsimp [l]
    omega
  have he : nLag v.u v.len 1 = (∑ i ∈ range l, v.conflict i) +
      (∑ i ∈ range (k-l), v.conflict (l+i)) := by
    rw [← sum_range_add, show l + (k-l) = v.len by simp [v,l]]
    rfl
  have hsum : nLag v.u v.len 1 ≤ (w.budget a (2*k) : ℤ) + 4 :=
    he.trans_le (add_le_add hb ht)
  unfold N
  exact_mod_cast hsum

end StrictStability.Folding.Cycle
