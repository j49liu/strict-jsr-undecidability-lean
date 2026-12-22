module

public import StrictStability.Growth
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Matrix products along unique closed walks in the weighted binary decoder.
We keep a time origin. Each transition weight depends on its source state. -/

@[expose] public section
noncomputable section
open Classical
namespace StrictStability.Coding

variable {V d ι : Type}

def read (x : ℕ → ι) (n : ℕ) : List ι := List.ofFn fun i : Fin n => x i.val

def tail (x : ℕ → ι) (k : ℕ) := x (k+1)

def push (s : ι) (x : ℕ → ι) : ℕ → ι
  | 0 => s
  | k+1 => x k

@[simp] theorem read_zero (x : ℕ → ι) : read x 0 = [] := rfl

theorem read_succ (x : ℕ → ι) (n : ℕ) :
    read x (n+1) = x 0 :: read (tail x) n := by
  rw [read, List.ofFn_succ]; rfl

def Walk (R : Bool → V → V → Prop) (b : ℕ → Bool) (n : ℕ) (x : ℕ → V) : Prop :=
  ∀ k, k < n → R (b k) (x k) (x (k+1))

variable {R : Bool → V → V → Prop} {b : ℕ → Bool} {n : ℕ} {x : ℕ → V}

theorem Walk.push {s : V} (h : Walk R (tail b) n x) (hs : R (b 0) s (x 0)) :
    Walk R b (n+1) (push s x) := by
  rintro (_ | k) hk
  · exact hs
  exact h k (by omega)

theorem Walk.tail (h : Walk R b (n+1) x) : Walk R (tail b) n (tail x) :=
  fun k hk => h (k+1) (by omega)

def decoder (R : Bool → V → V → Prop) (W : V → Matrix d d ℝ) (a : Bool) :
    Matrix (V × d) (V × d) ℝ :=
  Matrix.of fun p q => if R a p.1 q.1 then W p.1 p.2 q.2 else 0

def block (M : Matrix (V × d) (V × d) ℝ) (s t : V) : Matrix d d ℝ :=
  Matrix.of fun i j => M (s,i) (t,j)

variable [Fintype V] [DecidableEq V] [Fintype d] [DecidableEq d]
variable {W : V → Matrix d d ℝ}

omit [DecidableEq V] [DecidableEq d] in
theorem block_step (R : Bool → V → V → Prop) (W : V → Matrix d d ℝ)
    (a : Bool) (M : Matrix (V × d) (V × d) ℝ) (s t : V) :
    block (decoder R W a * M) s t =
      ∑ u, if R a s u then W s * block M u t else 0 := by
  ext i j
  simp only [block, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    decoder, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : R a s u <;> simp [hu, Matrix.mul_apply]

omit [Fintype V] [Fintype d] in
theorem block_id (s t : V) :
    block (1 : Matrix (V × d) (V × d) ℝ) s t = if s = t then 1 else 0 := by
  ext i j
  by_cases h : s = t <;> simp [block, h, Matrix.one_apply]

theorem block_support {s t : V} (h : block (word (decoder R W) (read b n)) s t ≠ 0) :
    ∃ x, Walk R b n x ∧ x 0 = s ∧ x n = t := by
  induction n generalizing s b with
  | zero =>
    rw [read_zero, word_nil, block_id] at h
    have he : s = t := by by_contra hn; simp [hn] at h
    exact ⟨fun _ => s, by intro k hk; omega, rfl, he⟩
  | succ n ih =>
    rw [read_succ, word_cons, block_step] at h
    by_contra he
    apply h
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : R (b 0) s u
    · rw [ite_eq_left hu]
      suffices hz : block (word (decoder R W) (read (tail b) n)) u t = 0 by
        rw [hz, mul_zero]
      by_contra hn
      obtain ⟨y, hy, hy0, hyn⟩ := ih hn
      exact he ⟨push s y, hy.push (hy0.symm ▸ hu), rfl, hyn⟩
    rw [ite_eq_right hu]

theorem block_unique (W : V → Matrix d d ℝ) (hx : Walk R b n x)
    (hu : ∀ y, Walk R b n y → y 0 = x 0 → y n = x n → ∀ i ≤ n, y i = x i) :
    block (word (decoder R W) (read b n)) (x 0) (x n) = word W (read x n) := by
  induction n generalizing b x with
  | zero => simp [block_id]
  | succ n ih =>
    have htail : ∀ y, Walk R (tail b) n y → y 0 = tail x 0 → y n = tail x n →
        ∀ i ≤ n, y i = tail x i := by
      intro y hy hy0 hyn i hi
      have he : R (b 0) (x 0) (y 0) := by rw [hy0]; exact hx 0 (by omega)
      exact hu (push (x 0) y) (hy.push he) rfl hyn (i+1) (by omega)
    rw [read_succ, read_succ, word_cons, word_cons, block_step,
      Finset.sum_eq_single (x 1)]
    · rw [ite_eq_left (hx 0 (by omega))]
      exact congrArg (W (x 0) * ·) (ih hx.tail htail)
    · intro u _ hn
      by_cases he : R (b 0) (x 0) u
      · rw [ite_eq_left he]
        suffices hz : block (word (decoder R W) (read (tail b) n)) u (x (n+1)) = 0 by
          rw [hz, mul_zero]
        by_contra h
        obtain ⟨y, hy, hy0, hyn⟩ := block_support h
        have hy' : R (b 0) (x 0) (y 0) := hy0.symm ▸ he
        exact hn (hy0.symm.trans (hu (push (x 0) y) (hy.push hy') rfl hyn 1 (by omega)))
      rw [ite_eq_right he]
    · simp

theorem trace_unique (W : V → Matrix d d ℝ) (hx : Walk R b n x)
    (he : x n = x 0)
    (hu : ∀ y, Walk R b n y → y n = y 0 → ∀ i ≤ n, y i = x i) :
    Matrix.trace (word (decoder R W) (read b n)) = Matrix.trace (word W (read x n)) := by
  have ht (M : Matrix (V × d) (V × d) ℝ) :
      Matrix.trace M = ∑ s, Matrix.trace (block M s s) := by
    simp [Matrix.trace, Fintype.sum_prod_type, block]
  rw [ht, Finset.sum_eq_single (x 0)]
  · have h := block_unique W hx (fun y hy hy0 hyn =>
      hu y hy (hyn.trans (he.trans hy0.symm)))
    rw [he] at h
    rw [h]
  · intro u _ hn
    suffices hz : block (word (decoder R W) (read b n)) u u = 0 by simp [hz]
    by_contra h
    obtain ⟨y, hy, hy0, hyn⟩ := block_support h
    exact hn (hy0.symm.trans (hu y hy (hyn.trans hy0.symm) 0 (Nat.zero_le _)))
  · simp

end StrictStability.Coding
