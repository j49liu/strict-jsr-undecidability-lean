module

public import StrictStability.CodingWindow
public import StrictStability.CodingBounds

/-! Parse a weighted periodic sequence at its complete code occurrences.
At most one code can cover a given position. -/

@[expose] public section
noncomputable section
namespace StrictStability.Coding

variable {ι V d : Type} [Fintype d] [DecidableEq d]
variable {A : ι → Matrix d d ℝ} {B : Matrix d d ℝ}
variable {x : ℕ → V} {W : V → Matrix d d ℝ} {h n : ℕ}

/-- No code beginning earlier extends across position k. -/
def Boundary (S : ℕ → ι → Prop) (h k : ℕ) : Prop :=
  ∀ p i, S p i → p < k → p+h ≤ k

def segment (W : V → Matrix d d ℝ) (x : ℕ → V) (k n : ℕ) :=
  word W (read (fun j => x (k+j)) n)

structure Runs (S : ℕ → ι → Prop) (h : ℕ) (W : V → Matrix d d ℝ) (x : ℕ → V)
    (A : ι → Matrix d d ℝ) (B : Matrix d d ℝ) : Prop where
  pos : 0 < h
  separated : ∀ k i, S k i → Boundary S h k
  complete : ∀ k i, S k i → segment W x k h = A i
  filler : ∀ k, h ≤ k → Boundary S h k → (∀ i, ¬ S k i) → W (x k) = B

variable {S : ℕ → ι → Prop}

theorem segment_add (W : V → Matrix d d ℝ) (x : ℕ → V) (k p q : ℕ) :
    segment W x k (p+q) = segment W x k p * segment W x (k+p) q := by
  simp [segment, read_add, Nat.add_assoc]

theorem Runs.cut (H : Runs S h W x A B) (k n : ℕ) (hb : h ≤ k)
    (h₀ : Boundary S h k) (h₁ : Boundary S h (k+n)) :
    ∃ v, cost h v = n ∧ segment W x k n = word (token A B) v := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨[], by simp [cost, codes, gaps, hn], by simp [segment, hn]⟩
    by_cases he : ∃ i, S k i
    · obtain ⟨i, hi⟩ := he
      have hh := H.pos
      have hle := h₁ k i hi (by omega)
      have hk : Boundary S h (k+h) := by
        intro p j hp hp'
        by_cases hpk : p ≤ k
        · omega
        exact False.elim ((Nat.not_le_of_gt hp') (H.separated p j hp k i hi (by omega)))
      obtain ⟨v, hv, hw⟩ := ih (n-h) (by omega) (k+h) (by omega) hk
        (by rwa [show k+h+(n-h) = k+n by omega])
      refine ⟨some i :: v, ?_, ?_⟩
      · simp only [cost, gaps, codes, Nat.mul_succ] at hv ⊢
        omega
      rw [show n = h+(n-h) by omega, segment_add, H.complete k i hi, hw, word_cons, token]
    · have hk : Boundary S h (k+1) := by
        intro p j hp hp'
        have hne : p ≠ k := fun h => he ⟨j, h ▸ hp⟩
        exact (h₀ p j hp (by omega)).trans (by omega)
      obtain ⟨v, hv, hw⟩ := ih (n-1) (by omega) (k+1) (by omega) hk
        (by rwa [show k+1+(n-1) = k+n by omega])
      refine ⟨none :: v, ?_, ?_⟩
      · simp only [cost, gaps, codes] at hv ⊢
        omega
      rw [show n = 1+(n-1) by omega, segment_add, hw, word_cons, token]
      have hs : segment W x k 1 = B := by
        rw [segment, read_succ, read_zero, word_cons, word_nil, mul_one, Nat.add_zero]
        exact H.filler k hb h₀ (not_exists.mp he)
      rw [hs]

theorem rotate_trace (P Q : Matrix d d ℝ) (m : ℕ) :
    Matrix.trace ((P * Q) ^ m) = Matrix.trace ((Q * P) ^ m) := by
  have he (k : ℕ) : (P * Q) ^ k * P = P * (Q * P) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (P * Q), mul_assoc, ih, pow_succ' (Q * P)]
      simp only [mul_assoc]
  cases m with
  | zero => rfl
  | succ m =>
    rw [pow_succ, ← mul_assoc, he, Matrix.trace_mul_comm, ← mul_assoc, ← pow_succ']

theorem segment_trace (W : V → Matrix d d ℝ) (hn : 0 < n)
    (hx : ∀ k, x (k+n) = x k) (k m : ℕ) :
    Matrix.trace (word W (read x n) ^ m) = Matrix.trace (segment W x k n ^ m) := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [ih]
    have he : segment W x (k+1+(n-1)) 1 = segment W x k 1 := by
      rw [show k+1+(n-1) = k+n by omega]
      simp [segment, read_succ, hx]
    conv_lhs => rw [show n = 1+(n-1) by omega, segment_add]
    conv_rhs => rw [show n = (n-1)+1 by omega, segment_add, he]
    exact rotate_trace _ _ _

theorem Runs.period (H : Runs S h W x A B) (hn : 0 < n)
    (hx : ∀ k, x (k+n) = x k) (hs : ∀ k i, S k i → S (k+n) i) :
    ∃ v, cost h v = n ∧ ∀ m : ℕ, Matrix.trace (word W (read x n) ^ m) =
      Matrix.trace (word (token A B) v ^ m) := by
  have he : ∃ k, h ≤ k ∧ Boundary S h k ∧ Boundary S h (k+n) := by
    by_cases hS : ∃ k i, S k i
    · obtain ⟨k,i,hi⟩ := hS
      have hu (r : ℕ) : S (k+r*n) i := by
        induction r with
        | zero => simpa using hi
        | succ r ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact hs _ i ih
      have hle : h ≤ h*n := Nat.le_mul_of_pos_right h hn
      exact ⟨k+h*n, by omega, H.separated _ i (hu h), H.separated _ i (hs _ i (hu h))⟩
    have hb (k : ℕ) : Boundary S h k := fun p i hp => False.elim (hS ⟨p,i,hp⟩)
    exact ⟨h, le_rfl, hb _, hb _⟩
  obtain ⟨k,hk,h₀,h₁⟩ := he
  obtain ⟨v,hv,hw⟩ := H.cut k n hk h₀ h₁
  exact ⟨v, hv, fun m => by rw [segment_trace W hn hx k m, hw]⟩

end StrictStability.Coding
