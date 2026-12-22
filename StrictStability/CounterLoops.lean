module

public import StrictStability.QueueCounter
public import Mathlib.Computability.PartrecCode

/-! # Total subroutines for a register machine

An instruction in a loop tests a register, subtracting one only on the
positive branch. The representation of a store by a function on ℕ is
temporary. Every compiled program addresses finitely many registers. -/

@[expose] public section
namespace StrictStability.Queue.Counter

abbrev Store := ℕ → ℕ

def put (v : Store) (i x : ℕ) : Store := fun j => if j = i then x else v j

@[simp] theorem put_same (v : Store) (i x : ℕ) : put v i x i = x := by simp [put]
@[simp] theorem put_other (v : Store) {i j : ℕ} (h : j ≠ i) (x : ℕ) :
    put v i x j = v j := by simp [put,h]

inductive Cmd where
  | skip
  | inc (i : ℕ)
  | seq (a b : Cmd)
  | loop (i : ℕ) (a : Cmd)

infixr:65 " ;;ₘ " => Cmd.seq

inductive Exec : Cmd → Store → Store → Prop where
  | skip (v) : Exec .skip v v
  | inc (i v) : Exec (.inc i) v (put v i (v i+1))
  | seq {a b u v w} : Exec a u v → Exec b v w → Exec (a ;;ₘ b) u w
  | done {i a v} : v i = 0 → Exec (.loop i a) v v
  | step {i a u v w} : 0 < u i → Exec a (put u i (u i-1)) v →
    Exec (.loop i a) v w → Exec (.loop i a) u w

namespace Cmd

def clear (i : ℕ) := loop i skip

theorem run_clear (i : ℕ) (v : Store) : Exec (clear i) v (put v i 0) := by
  generalize h : v i = n
  induction n generalizing v with
  | zero =>
    have e : put v i 0 = v := by funext j; by_cases e : j=i <;> simp [put,e,h]
    rw [e]
    exact .done h
  | succ n ih =>
    apply Exec.step (by omega : 0 < v i) (.skip _)
    have e : put (put v i (v i - 1)) i 0 = put v i 0 := by
      funext j
      by_cases e : j=i <;> simp [put,e]
    exact e ▸ ih (put v i (v i - 1)) (by simp [h])

/-- Loop rule with a counter recording the number of completed iterations. -/
theorem iterate {i : ℕ} {body : Cmd} (v : Store) (P : ℕ → Store → Prop) (base : P 0 v)
    (step : ∀ j u, P j u → j < v i → u i = v i - j →
      ∃ w, Exec body (put u i (u i - 1)) w ∧ P (j+1) w ∧ w i = u i - 1) :
    ∃ w, Exec (loop i body) v w ∧ P (v i) w ∧ w i = 0 := by
  suffices aux : ∀ k j u, k + j = v i → u i = k → P j u →
      ∃ w, Exec (loop i body) u w ∧ P (v i) w ∧ w i = 0 from
    aux (v i) 0 v rfl rfl base
  intro k
  induction k with
  | zero =>
    intro j u e h p
    exact ⟨u,.done h,by rwa [show v i = j by omega],h⟩
  | succ k ih =>
    intro j u e h p
    obtain ⟨w,hw,pw,ew⟩ := step j u p (by omega) (by omega)
    obtain ⟨z,hz,pz,ez⟩ := ih (j+1) w (by omega) (by omega) pw
    exact ⟨z,.step (by omega) hw hz,pz,ez⟩

/-- Transfer the contents of i to j, adding them to the old value of j. -/
def move (i j : ℕ) := loop i (inc j)

theorem run_move {i j : ℕ} (h : i ≠ j) (v : Store) :
    ∃ w, Exec (move i j) v w ∧ w i = 0 ∧ w j = v j + v i ∧
      ∀ k, k ≠ i → k ≠ j → w k = v k := by
  let P := fun (n : ℕ) (u : Store) =>
    u j = v j + n ∧ ∀ k, k ≠ i → k ≠ j → u k = v k
  have hs (n) (u : Store) (p : P n u) (_ : n < v i) (_ : u i = v i - n) :
      ∃ w, Exec (inc j) (put u i (u i - 1)) w ∧ P (n+1) w ∧ w i = u i - 1 := by
    refine ⟨_,.inc _ _, ⟨?_,?_⟩,?_⟩
    · simp [h.symm,p.1,Nat.add_assoc]
    · intro k hi hj
      simp [hi,hj,p.2 k hi hj]
    · simp [h]
  obtain ⟨w,hw,⟨hj,eq⟩,hi⟩ := iterate v P ⟨rfl, fun _ _ _ => rfl⟩ hs
  exact ⟨w,hw,hi,hj,eq⟩

def copy (i j : ℕ) :=
  clear j ;;ₘ clear (j+1) ;;ₘ loop i (inc j ;;ₘ inc (j+1)) ;;ₘ move (j+1) i

theorem run_copy {i j : ℕ} (h : i < j) (v : Store) :
    ∃ w, Exec (copy i j) v w ∧ w j = v i ∧ ∀ k, k < j → w k = v k := by
  let u := put (put v j 0) (j+1) 0
  let P := fun (n : ℕ) (w : Store) =>
    w j = n ∧ w (j+1) = n ∧ ∀ k, k < j → k ≠ i → w k = v k
  have h₀ : P 0 u := by
    refine ⟨by simp [u],by simp [u],?_⟩
    intro k hk _
    simp [u,put,show k ≠ j+1 by omega, hk.ne]
  have hs (n) (w : Store) (p : P n w) (_ : n < u i) (_ : w i = u i - n) :
      ∃ z, Exec (inc j ;;ₘ inc (j+1)) (put w i (w i - 1)) z ∧ P (n+1) z ∧ z i = w i - 1 := by
    have he : j+1 ≠ i := by omega
    refine ⟨_,.seq (.inc _ _) (.inc _ _), ⟨?_,?_,?_⟩,?_⟩
    · simp [h.ne',p.1]
    · simp [he,p.2.1]
    · intro k hk hi
      simp [show k ≠ j+1 by omega, hk.ne, hi, p.2.2 k hk hi]
    · simp [h.ne,he.symm]
  obtain ⟨w,hw,⟨hj,hj',eq⟩,hi⟩ := iterate u P h₀ hs
  obtain ⟨z,hz,_,zi,ze⟩ := run_move (i := j+1) (j := i) (by omega) w
  refine ⟨z,.seq (run_clear _ _) (.seq (run_clear _ _) (.seq hw hz)),?_,?_⟩
  · rw [ze j (by omega) h.ne',hj]
    simp [u,h.ne,show i ≠ j+1 by omega]
  intro k hk
  by_cases e : k = i
  · subst k
    rw [zi,hi,hj',Nat.zero_add]
    simp [u,h.ne,show i ≠ j+1 by omega]
  · rw [ze k (by omega) e,eq k hk e]

end Cmd
end StrictStability.Queue.Counter
