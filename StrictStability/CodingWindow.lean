module

public import StrictStability.CodingWalk

/-! The period of the bit word forces every bit of the windows on a
closed walk. We index a half-window of positive length by h+1. -/

@[expose] public section

noncomputable section
namespace StrictStability.Coding

abbrev Window (h : ℕ) := Fin (2*h+2) → Bool

def step (h : ℕ) (b : Bool) (x y : Window h) : Prop :=
  x ⟨h+1, by omega⟩ = b ∧
    ∀ j (hj : j+1 < 2*h+2), x ⟨j+1, hj⟩ = y ⟨j, by omega⟩

variable {h n : ℕ} {b : ℕ → Bool}

theorem window_unique {x y : ℕ → Window h} (hn : 0 < n)
    (hx : Walk (step h) b n x) (he : x n = x 0)
    (hy : Walk (step h) b n y) (hf : y n = y 0) :
    ∀ i ≤ n, y i = x i := by
  have aux (j : ℕ) (hj : j < 2*h+2) :
      ∀ i ≤ n, y i ⟨j,hj⟩ = x i ⟨j,hj⟩ := by
    induction j using WellFounded.induction
        (measure (fun j : ℕ => (h+1-j) + (j-(h+1)))).wf with
    | h j ih =>
      intro i hi
      rcases lt_trichotomy j (h+1) with hlt | heq | hgt
      · have hj' : j+1 < 2*h+2 := by omega
        have aux (k : ℕ) (hk : k < n) :
            y (k+1) ⟨j,hj⟩ = x (k+1) ⟨j,hj⟩ := by
          rw [← (hy k hk).2 j hj', ← (hx k hk).2 j hj']
          apply ih (j+1) _ hj' k hk.le
          change (h+1-(j+1)) + (j+1-(h+1)) < (h+1-j)+(j-(h+1))
          omega
        cases i with
        | zero =>
          rw [← hf, ← he]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
          exact aux k (by omega)
        | succ k => exact aux k (by omega)
      · subst j
        rcases hi.eq_or_lt with rfl | hi
        · rw [hf, he, (hy 0 hn).1, (hx 0 hn).1]
        rw [(hy i hi).1, (hx i hi).1]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have aux (s : ℕ) (hs : s < n) :
            y s ⟨k+1,hj⟩ = x s ⟨k+1,hj⟩ := by
          rw [(hy s hs).2 k hj, (hx s hs).2 k hj]
          apply ih k _ (by omega) (s+1) (by omega)
          change (h+1-k) + (k-(h+1)) < (h+1-(k+1))+(k+1-(h+1))
          omega
        rcases hi.eq_or_lt with rfl | hi
        · rw [hf, he]
          exact aux 0 hn
        exact aux i hi
  intro i hi
  funext j
  exact aux j.val j.isLt i hi

theorem periodic_mul {V : Type} {x : ℕ → V} (hb : ∀ k, x (k+n) = x k)
    (m k : ℕ) : x (k+m*n) = x k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hb, ih]

/-- Shift the origin by a multiple of n to avoid negative indices. -/
def windows (h n : ℕ) (b : ℕ → Bool) (k : ℕ) : Window h :=
  fun j => b (k + j.val + (h+1)*(n-1))

theorem windows_periodic (hb : ∀ k, b (k+n) = b k) (h k : ℕ) :
    windows h n b (k+n) = windows h n b k := by
  funext j
  unfold windows
  rw [show k+n+j.val+(h+1)*(n-1) = k+j.val+(h+1)*(n-1)+n by omega, hb]

theorem windows_walk (hn : 0 < n) (hb : ∀ k, b (k+n) = b k) (h m : ℕ) :
    Walk (step h) b m (windows h n b) := by
  intro k _
  constructor
  · unfold windows
    change b (k + (h+1) + (h+1)*(n-1)) = b k
    rw [Nat.add_assoc, Nat.add_comm (h+1), ← Nat.mul_succ, show (n-1).succ = n by omega]
    exact periodic_mul hb _ _
  intro j hj
  unfold windows
  change b (k + (j+1) + _) = b (k+1 + j + _)
  rw [show k+(j+1) = k+1+j by omega]

theorem read_add {V : Type} (x : ℕ → V) (n m : ℕ) :
    read x (n+m) = read x n ++ read (fun j => x (n+j)) m := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, read_succ, read_succ, ih]
    simp [tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

variable {V d : Type} [Fintype d] [DecidableEq d]

theorem periodic_power {x : ℕ → V} (hx : ∀ k, x (k+n) = x k)
    (A : V → Matrix d d ℝ) (m : ℕ) :
    word A (read x n) ^ m = word A (read x (m*n)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Nat.succ_mul, read_add, word_append]
    have he : (fun j => x (m*n+j)) = x := by
      funext j
      rw [Nat.add_comm, periodic_mul hx]
    rw [he]

theorem window_trace (hn : 0 < n) (hb : ∀ k, b (k+n) = b k)
    (W : Window h → Matrix d d ℝ) (m : ℕ) (hm : 0 < m) :
    Matrix.trace (word (decoder (step h) W) (read b n) ^ m) =
      Matrix.trace (word W (read (windows h n b) n) ^ m) := by
  have hp := windows_periodic hb h
  rw [periodic_power hb, periodic_power hp]
  have he : windows h n b (m*n) = windows h n b 0 := by simpa using periodic_mul hp m 0
  have hx := windows_walk hn hb h (m*n)
  exact trace_unique W hx he (fun _ hy hf => window_unique (Nat.mul_pos hm hn) hx he hy hf)

end StrictStability.Coding
