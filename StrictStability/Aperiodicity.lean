module

public import StrictStability.Track
public import StrictStability.FoldingBridge

/-! A separate proof that the paperfolding detector cannot have a non-Schur
product. It uses finite phase recognition and does not assume additivity of
spectral loss under repetition. -/

@[expose] public section
open scoped Matrix.Norms.Operator
namespace StrictStability

variable {ι d : Type}

def copies (w : List ι) (n : ℕ) := (List.replicate n w).flatten

@[simp] theorem copies_zero (w : List ι) : copies w 0 = [] := rfl
theorem copies_succ (w : List ι) (n : ℕ) : copies w (n+1) = w ++ copies w n := by
  simp [copies, List.replicate_succ]

theorem copies_snoc (w : List ι) (n : ℕ) : copies w (n+1) = copies w n ++ w := by
  induction n with
  | zero => simp [copies_succ]
  | succ n ih => rw [copies_succ _ (n+1), ih, ← List.append_assoc, ← copies_succ, ← ih]

@[simp] theorem copies_length (w : List ι) (n : ℕ) :
    (copies w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_snoc, List.length_append, ih, Nat.succ_mul]

theorem word_copies [Fintype d] [DecidableEq d] (A : ι → Matrix d d ℝ)
    (w : List ι) (n : ℕ) : word A (copies w n) = word A w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_snoc, word_append, ih, pow_succ]

namespace Paperfolding

/-- A period p cannot persist for 8·2^a further signs unless 2^(a+1) divides p. -/
theorem period_divides {w : List Bool} {m a : ℕ}
    (hf : Factor (copies w (m+1))) (hlen : 8 * 2^a ≤ m*w.length) :
    (2:ℤ)^(a+1) ∣ (w.length:ℤ) := by
  obtain ⟨z,b,x,h,he⟩ := hf
  let n := m*w.length
  have h1 : segment x 0 n = copies w m := by
    rw [copies_snoc, List.length_append, copies_length, segment_add] at he
    simpa [n, List.take_append_of_le_length] using congrArg (List.take n) he
  have h2 : segment x w.length n = copies w m := by
    rw [copies_succ, List.length_append, copies_length, segment_add, zero_add] at he
    simpa [n, List.drop_append_of_le_length] using congrArg (List.drop w.length) he
  have eq := h1.trans h2.symm
  have hlen' : 8 * 2^a ≤ n := hlen
  have he' : segment x 0 (8*2^a) = segment x w.length (8*2^a) := by
    have ht := congrArg (List.take (8*2^a)) eq
    rw [show n = 8*2^a+(n-8*2^a) by omega, segment_add, segment_add] at ht
    simpa [List.take_append_of_le_length] using ht
  have hh := window_unique (h.shift w.length) h a (by simpa [segment] using he'.symm)
  simpa using hh

theorem forbidden_power (w : List Bool) (hw : w ≠ []) :
    ∃ m : ℕ, 0 < m ∧ ¬ Factor (copies w m) := by
  let n := 8*2^w.length
  refine ⟨n+1, Nat.succ_pos _, fun h => ?_⟩
  have hle : 8*2^w.length ≤ n*w.length :=
    Nat.le_mul_of_pos_right n (List.length_pos_iff.mpr hw)
  have hd := period_divides h hle
  have hl : w.length < 2^(w.length+1) := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa [Int.natAbs_pow] using hl)
  exact hw (List.length_eq_zero_iff.mp (by exact_mod_cast hz))

theorem admits : Admits Factor := by
  obtain ⟨z,b,x,hx,_⟩ := factor_closed.empty
  exact ⟨x, (fits2_iff x).mp ⟨ofInt z,b,ofInt_iff.mpr hx⟩⟩

end Paperfolding

namespace Detects
variable [Fintype d] [DecidableEq d]

theorem contracts_forbidden {A : ι → Matrix d d ℝ} {F : List ι → Prop} (h : Detects A F)
    {w : List ι} (hw : ¬ F w) : ∃ n : ℕ, 0 < n ∧ ‖word A w ^ n‖ < 1 := by
  obtain ⟨K,hK⟩ := h.defects 1 one_pos w.length
  refine ⟨K+1, Nat.succ_pos _, lt_of_not_ge fun he => ?_⟩
  rw [← word_copies] at he
  have hb := hK (List.replicate (K+1) w) (by simp) he
  obtain ⟨b,hm,hf⟩ := bad_lt F (List.replicate (K+1) w) (by simp; omega)
  exact hw ((List.mem_replicate.mp hm).2 ▸ hf)

theorem schur_of_forbidden_powers {A : ι → Matrix d d ℝ} {F : List ι → Prop}
    (h : Detects A F) (hf : ∀ w : List ι, w ≠ [] → ∃ m, 0 < m ∧ ¬ F (copies w m)) :
    SchurWords A := by
  intro w hw
  obtain ⟨m, hm, hv⟩ := hf w hw
  obtain ⟨k, hk, hub⟩ := h.contracts_forbidden hv
  rw [word_copies, ← pow_mul] at hub
  exact (schur_iff_exists_norm_pow_lt_one _).mpr ⟨m*k,Nat.mul_pos hm hk,hub⟩

theorem folding_boundary {A : Bool → Matrix d d ℝ} (h : Detects A Paperfolding.Factor) :
    jsr A = 1 ∧ SchurWords A :=
  ⟨h.jsr_eq_one_iff.mpr Paperfolding.admits,
    h.schur_of_forbidden_powers Paperfolding.forbidden_power⟩

end Detects
end StrictStability
