module

public import StrictStability.SimFinite

/-! A four-sign register at successive marks implements the residue test.
Four signs suffice since one of the two adjacent pairs at distance two
starts on the shallow parity. -/

@[expose] public section
namespace StrictStability.Simulation
open Phase Paperfolding

theorem period_pos (N : ℕ) : 0 < period N := by unfold period; positivity

def slot (N n : ℕ) : ℤ := n + (-(n:ℤ))%(period N)

def memory (x : ℤ → Bool) (N n : ℕ) (i : Fin 4) := x (slot N n + (period N:ℤ)*i.val)

theorem slot_step (N n : ℕ) :
    (marked N n = true → slot N n = n ∧ slot N (n+1) = slot N n + period N) ∧
    (marked N n ≠ true → slot N (n+1) = slot N n) := by
  let L : ℤ := period N
  have hl : 0 < L := by dsimp [L]; exact_mod_cast period_pos N
  have hm : marked N n = true ↔ (-(n:ℤ))%L = 0 := by
    rw [← Int.dvd_iff_emod_eq_zero,Int.dvd_neg,Int.natCast_dvd_natCast]
    exact decide_eq_true_iff
  have next : slot N (n+1) = n+1+((-(n:ℤ))%L-1)%L := by
    unfold slot
    rw [Int.emod_sub_emod, Nat.cast_succ, show -((n:ℤ)+1) = -n-1 by omega]
  have low := Int.emod_nonneg (-(n:ℤ)) hl.ne'
  have high := Int.emod_lt_of_pos (-(n:ℤ)) hl
  rw [hm,next]
  change (_ → (n:ℤ)+(-n)%L = n ∧ _ = n+(-n)%L+L) ∧ (_ → _ = n+(-n)%L)
  constructor
  · intro eq
    have minus : ((0:ℤ)-1)%L = L-1 := by
      rw [← Int.add_emod_right (0-1) L, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [eq,minus]
    omega
  · intro ne
    have pos : 0 < (-(n:ℤ))%L := lt_of_le_of_ne low (Ne.symm (fun e => ne (hm.mpr e)))
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ (-(n:ℤ))%L-1) (by omega)]
    omega

theorem mem_spec {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x) (N n : ℕ) :
    (marked N n = true → memory x N n 0 = x n ∧ Change (memory x N n) ∧
      Shifts (memory x N n) (memory x N (n+1))) ∧
    (marked N n ≠ true → memory x N (n+1) = memory x N n) := by
  constructor
  · intro m
    obtain ⟨atN,next⟩ := (slot_step N n).1 m
    refine ⟨by simp [memory,atN],?_,?_⟩
    · have hd : (2:ℤ)^(2*N-1) ∣ slot N n := by
        rw [atN]
        exact_mod_cast (show 2^(2*N-1) ∣ n from of_decide_eq_true m)
      apply by_contra
      intro bad
      apply (grid_active hx (u := 1) (by decide) (n := 4) (by decide) _ _).mpr hd
      unfold Change at bad
      push Not at bad
      have eq (i : Fin 4) : memory x N n i = grid x (slot N n) (2*N-1) 1 i.val := by
        simp [memory,grid,period]
      intro i lo hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact (eq 2).symm.trans (bad.1.trans (eq 0))
      · exact (eq 3).symm.trans (bad.2.trans (eq 1))
    · intro i hi
      unfold memory
      rw [next]
      push_cast
      congr 1
      ring
  · intro ne
    funext i
    rw [memory,memory,(slot_step N n).2 ne]

def Residue (m : ℕ → Bool) (N : ℕ) :=
  ∃ r : ℕ, r < period N ∧
    ∀ n : ℕ, m n = true ↔ (period N:ℤ) ∣ (n:ℤ) - r

theorem marks_centered {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    {s : ℕ → Vertex} {m : ℕ → Bool} {N : ℕ}
    (up : ∀ n, Update (s n) (s (n+1)) (m n)) (view : ∀ n, (s n).view 0 = x n)
    (per : Residue m N) : ∀ n, m n = marked N n := by
  obtain ⟨r,hr,hm⟩ := per
  let L := period N
  have lp : 0 < L := period_pos N
  have full (j : ℕ) : m (r+L*j) = true := by
    rw [hm]
    refine ⟨j,?_⟩
    push_cast
    change _ = (L:ℤ)*j
    ring
  have advance (j : ℕ) :
      Shifts (s (r+L*j)).mem (s (r+L*(j+1))).mem := by
    let t := r+L*j
    have keep (i : ℕ) (lo : 0 < i) (hi : i ≤ L) : (s (t+i)).mem = (s (t+1)).mem := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases z : i = 0
        · subst i; rfl
        have no : m (t+i) ≠ true := by
          intro mark
          have hd := Int.dvd_sub ((hm _).mp mark) ((hm _).mp (full j))
          have di : (L:ℤ) ∣ (i:ℤ) := by
            dsimp [t] at hd
            convert hd using 1
            ring
          have := Int.le_of_dvd (by omega) di
          omega
        rw [← Nat.add_assoc, (up _).keep no,ih (by omega) (by omega)]
    rw [Nat.mul_succ,← Nat.add_assoc]
    rw [keep L lp le_rfl]
    exact ((up _).sample (full j)).2.2
  have val (j : ℕ) (i : Fin 4) : (s (r+L*j)).mem i = x ((r+L*(j+i.val):ℕ):ℤ) := by
    obtain ⟨i,hi⟩ := i
    induction i generalizing j with
    | zero => exact ((up _).sample (full j)).1.trans (view _)
    | succ i ih =>
      rw [advance j i hi, ih (j+1) (by omega)]
      simp only [show j+1+i = j+(i+1) by omega]
  have gridEq (i : Fin 4) : (s (r+L*0)).mem i = grid x r (2*N-1) 1 i.val := by
    rw [val]
    simp [grid,L,period]
  have active : ¬ Skip (grid x r (2*N-1) 1) 4 := by
    intro skip
    rcases ((up _).sample (full 0)).2.1 with h | h
    · exact h ((gridEq 2).trans ((skip 0 (by decide) (by decide)).trans (gridEq 0).symm))
    · exact h ((gridEq 3).trans ((skip 1 (by decide) (by decide)).trans (gridEq 1).symm))
  have div : period N ∣ r := by
    unfold period
    exact_mod_cast (grid_active hx (u := 1) (by decide) (n := 4) (by decide) _ _).mp active
  obtain rfl := Nat.eq_zero_of_dvd_of_lt div hr
  intro n
  rw [Bool.eq_iff_iff,hm]
  simp [marked, Int.natCast_dvd_natCast]

end StrictStability.Simulation
