module

public import StrictStability.PhaseChecks

/-! Arithmetic progressions in a centered paperfolding track. The
two-step periodicity test covers constant and alternating strings. -/

@[expose] public section
namespace StrictStability.Phase
open Paperfolding

/-- The progression starts at z. For a row array, z includes the shift
to row one. For a marker sequence, z is the offset of the first mark. -/
def grid (x : ℤ → Bool) (z : ℤ) (j : ℕ) (u i : ℤ) : Bool := x (z + 2^j*u*i)

def Skip (y : ℤ → Bool) (n : ℕ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i+2 < n → y (i+2) = y i

theorem odd_mul {s t : ℤ} (hs : s%2 ≠ 0) (ht : t%2 ≠ 0) : (s*t)%2 ≠ 0 := by
  rw [Int.mul_emod, show s%2 = 1 by omega, show t%2 = 1 by omega]
  decide

theorem chi_mul {s t : ℤ} (hs : s%2 ≠ 0) (ht : t%2 ≠ 0) :
    chi (s*t) = (chi s ^^ chi t) := by
  unfold chi
  rw [Int.mul_emod]
  have left : s%4 = 1 ∨ s%4 = 3 := by omega
  have right : t%4 = 1 ∨ t%4 = 3 := by omega
  rcases left with a | a <;> rcases right with b | b <;> rw [a,b] <;> decide

theorem cancel_odd {u z : ℤ} (hu : u%2 ≠ 0) (k : ℕ) (h : (2:ℤ)^k ∣ u*z) :
    (2:ℤ)^k ∣ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨s,rfl⟩ := ih ((pow_dvd_pow 2 (Nat.le_succ k)).trans h)
    rw [pow_succ, mul_left_comm, Int.mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))] at h
    have hs : 2 ∣ s := by
      by_contra! bad
      exact odd_mul hu (fun ev => bad (Int.dvd_iff_emod_eq_zero.mpr ev))
        (Int.dvd_iff_emod_eq_zero.mp h)
    rw [pow_succ]
    exact mul_dvd_mul_left _ hs

theorem divide_odd {u : ℤ} (hu : u%2 ≠ 0) (z : ℤ) (k : ℕ) :
    ∃ t : ℤ, (2:ℤ)^k ∣ z-u*t := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,s,e⟩ := ih
    by_cases he : s%2 = 0
    · exact ⟨t,s/2, by rw [e,pow_succ,mul_assoc,show 2*(s/2)=s by omega]⟩
    · refine ⟨t+2^k,(s-u)/2, ?_⟩
      rw [pow_succ,mul_assoc,show 2*((s-u)/2) = s-u by omega,
        mul_sub, ← e]
      ring

/-- Solve u·q = z in compatible integer representatives. -/
theorem phase_division {u : ℤ} (hu : u%2 ≠ 0) (z : ℤ) :
    ∃ q : Phase2, ∀ k : ℕ, (2:ℤ)^k ∣ z-u*q.rep k := by
  choose t ht using divide_odd hu z
  refine ⟨⟨t,?_⟩,ht⟩
  intro i j le
  apply cancel_odd hu
  convert Int.dvd_sub (ht i) ((pow_dvd_pow (2:ℤ) le).trans (ht j)) using 1
  ring

/-- A congruence at relative depth d in the quotient phase locates the
physical sample through depth j+d and its two odd-part bits. -/
theorem grid_congruence {u z : ℤ} {q : Phase2}
    (hq : ∀ k : ℕ, (2:ℤ)^k ∣ z-u*q.rep k) (j d : ℕ) (i t : ℤ)
    (he : (2:ℤ)^(d+2) ∣ q.rep (d+2)+i-2^d*t) :
    (2:ℤ)^(j+d+2) ∣ 2^j*z+2^j*u*i-2^(j+d)*(u*t) := by
  obtain ⟨v,hv⟩ := Int.dvd_add (hq (d+2)) (dvd_mul_of_dvd_right he u)
  refine ⟨v,?_⟩
  rw [Nat.add_assoc, pow_add _ j (d+2), mul_assoc _ _ v, ← hv, pow_add]
  ring

theorem grid_fold {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    {u z : ℤ} (hu : u%2 ≠ 0) {q : Phase2}
    (hq : ∀ k : ℕ, (2:ℤ)^k ∣ z-u*q.rep k) (j : ℕ) :
    Fits2 q (fun d => b (j+d) ^^ chi u) (grid x (2^j*z) j u) := by
  intro i d t he ht
  unfold grid
  rw [(ofInt_iff.mpr hx) _ (j+d) (u*t) _ (odd_mul hu ht), chi_mul hu ht, Bool.xor_assoc]
  simpa [ofInt] using grid_congruence hq j d i t he

theorem grid_depth {u z : ℤ} (hu : u%2 ≠ 0) {q : Phase2}
    (hq : ∀ k : ℕ, (2:ℤ)^k ∣ z-u*q.rep k) (j d : ℕ) (i t : ℤ)
    (he : (2:ℤ)^(d+2) ∣ q.rep (d+2)+i-2^d*t) (ht : t%2 ≠ 0) :
    Depth (2^j*z+2^j*u*i) (j+d) := by
  obtain ⟨v,hv⟩ := grid_congruence hq j d i t he
  have odd := odd_mul hu ht
  refine ⟨u*t+4*v,?_,by omega⟩
  rw [eq_add_of_sub_eq hv,pow_add _ (j+d) 2]
  ring

theorem lower_depth {z : ℤ} {j : ℕ} (h : ¬ (2:ℤ)^j ∣ z) :
    ∃ k : ℕ, k < j ∧ Depth z k := by
  induction j with
  | zero => simp at h
  | succ j ih =>
    by_cases g : (2:ℤ)^j ∣ z
    · obtain ⟨s,rfl⟩ := g
      rw [pow_succ, Int.mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))] at h
      exact ⟨j,Nat.lt_succ_self j,s,rfl,fun he => h (Int.dvd_iff_emod_eq_zero.mpr he)⟩
    obtain ⟨k,hk,d⟩ := ih g
    exact ⟨k, by omega,d⟩

theorem skip_grid {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    {z : ℤ} {j : ℕ} (bad : ¬ (2:ℤ)^j ∣ z) (u : ℤ) (n : ℕ) :
    Skip (grid x z j u) n := by
  obtain ⟨k,hk,hz⟩ := lower_depth bad
  obtain ⟨t,ht⟩ := pow_dvd_pow (2:ℤ) hk
  intro i _ _
  obtain ⟨s,hs,os⟩ := hz.shift hk (u*i)
  have eq : z + 2^j*u*(i+2) = 2^k*(s+4*(t*u)) := by
    rw [mul_add _ i, ← add_assoc, mul_add (2^k), ← hs, ht, pow_succ]
    ring
  unfold grid
  rw [hx _ k _ (by rw [zero_add]; exact eq) (by omega), hx _ k s
    (by rw [zero_add, mul_assoc]; exact hs) os]
  simp [chi, show (s+4*(t*u))%4 = s%4 by omega]

theorem folded_active {x : ℤ → Bool} {q : Phase2} {b : Directive} (hx : Fits2 q b x)
    {n : ℕ} (hn : 4 ≤ n) : ¬ Skip x n := by
  let i := (1-q.rep 2)%2
  have hi : 0 ≤ i ∧ i < 2 := by dsimp [i]; omega
  have ho : (q.rep 2+i)%2 ≠ 0 := by dsimp [i]; omega
  intro skip
  have eq := skip i hi.1 (by omega)
  rw [hx _ 0 (q.rep 2+i+2) (by simp [add_assoc]) (by omega),
      hx _ 0 (q.rep 2+i) (by simp) ho, chi_move ho] at eq
  cases b 0 <;> cases chi (q.rep 2+i) <;> simp_all

theorem grid_active {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    {u : ℤ} (hu : u%2 ≠ 0) {n : ℕ} (hn : 4 ≤ n) (z : ℤ) (j : ℕ) :
    ¬ Skip (grid x z j u) n ↔ (2:ℤ)^j ∣ z := by
  constructor
  · intro h
    by_contra bad
    exact h (skip_grid hx bad u n)
  · rintro ⟨v,rfl⟩
    obtain ⟨q,hq⟩ := phase_division hu v
    exact folded_active (grid_fold hx hu hq j) hn

theorem forced_mark_residue {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    {j : ℕ} {z : ℤ} (lo : 0 ≤ z) (hi : z < 2^j) :
    ¬ Skip (fun i => x (z + 2^j*i)) 8 ↔ z = 0 := by
  have active := grid_active hx (u := 1) (by decide) (n := 8) (by decide) z j
  rw [show grid x z j 1 = fun i => x (z + 2^j*i) by funext i; simp [grid]] at active
  rw [active, Int.dvd_iff_emod_eq_zero, Int.emod_eq_of_lt lo hi]

end StrictStability.Phase
