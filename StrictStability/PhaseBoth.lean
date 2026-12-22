module

public import StrictStability.PhaseDepths

/-! # One choice of directives works on both sides of the origin -/

@[expose] public section
namespace StrictStability.Phase
open Paperfolding

def Track.observe (A : Track) (n a : ℤ) := A.word (16*A.linear*n + a)

theorem Track.observe_odd (A : Track) (ha : Centered A.phase) {k : ℕ} {n u : ℤ}
    (hn : (2:ℤ)^k ∣ n) (hu : u%2 ≠ 0) :
    A.observe n (2^k*u) = (A.instruction k ^^ chi u) := by
  obtain ⟨j,rfl⟩ := hn
  have e := ha.fits A.fits (16*A.linear*(2^k*j)+2^k*u) k (16*A.linear*j+u)
    (by ring) (by rw [mul_assoc 16]; omega)
  have eq : chi (16*A.linear*j+u) = chi u := by
    unfold chi
    rw [show 16*A.linear*j = 16*(A.linear*j) by ring]
    simp only [decide_eq_decide]
    omega
  rwa [eq] at e

theorem reversed_obs (A B : Track) (ha : Centered A.phase) (hb : Centered B.phase)
    {s : ℤ} (hs : Sign s) {n : ℤ} {k : ℕ} (hn : (2:ℤ)^k ∣ n)
    {x y : ℤ} (hx : Depth x k) (hy : Depth y k) :
    (A.observe (-n) (-s*y) ^^ B.observe (-n) (s*x)) =
      !(A.observe n x ^^ B.observe n y) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  rw [A.observe_odd ha hn hu,B.observe_odd hb hn hv]
  have identity (a b c d : Bool) : ((a ^^ !d) ^^ (b ^^ c)) = !((a ^^ c) ^^ (b ^^ d)) ∧
      ((a ^^ d) ^^ (b ^^ !c)) = !((a ^^ c) ^^ (b ^^ d)) := by
    revert a b c d
    decide
  rcases hs with rfl | rfl
  · rw [neg_one_mul,one_mul,← mul_neg,A.observe_odd ha (dvd_neg.mpr hn) (by omega),
      B.observe_odd hb (dvd_neg.mpr hn) hu,chi_neg hv]
    exact (identity _ _ _ _).1
  · rw [neg_neg,one_mul,neg_one_mul,← mul_neg,A.observe_odd ha (dvd_neg.mpr hn) hv,
      B.observe_odd hb (dvd_neg.mpr hn) (by omega),chi_neg hu]
    exact (identity _ _ _ _).2

theorem both_signs {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    (A B : Track) (ha : Centered A.phase) (hb : Centered B.phase)
    {s : ℤ} (hs : Sign s) {R T : ℕ → ℤ} {n k : ℕ} (hn : 0 < n) (hd : (2:ℤ)^k ∣ n)
    (hr : Depth (R n) k) (ht : Depth (T n) k)
    (he : x n = (A.atTime n (R n) ^^ B.atTime n (T n))) {z : ℤ} (hz : z = n ∨ z = -n) :
    x z = (A.observe z (reflect s R T z) ^^ B.observe z (reflect (-s) T R z)) := by
  rcases hz with rfl | rfl
  · rw [reflect_nat,reflect_nat]
    exact he
  rw [reflect_neg _ _ _ _ hn,reflect_neg _ _ _ _ hn,neg_neg,
    reversed_obs A B ha hb hs hd hr ht,opposite hx _ (by omega),he]
  rfl

theorem four_dvd (k n : ℕ) : (2:ℤ)^k ∣ ((4^k*n:ℕ):ℤ) := by
  push_cast
  rw [show (4:ℤ)^k = 2^k*2^k by rw [← mul_pow]; rfl]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

namespace Integrated

variable (G : Integrated) {h s : ℤ} {x : ℤ → Bool} {b : Directive}

theorem choices_integer (hx : Fits 0 b x) (sg : Sign h) (k : ℕ) :
    ∃ a d : Bool, ∀ A B : Track, Centered A.phase → Centered B.phase →
      ∀ s : ℤ, Sign s → ∀ u : ℤ, u%2 ≠ 0 →
      (let t := (4:ℤ)^k*u
       (A.instruction k ^^ B.instruction k) = a →
        x t = (A.observe t (G.Rz h s t) ^^ B.observe t (G.Tz h s t))) ∧
      (let t := (4:ℤ)^k*(2*u)
       (A.instruction k ^^ B.instruction k) = d →
        x t = (A.observe t (G.Uz h s t) ^^ B.observe t (G.Vz h s t))) := by
  obtain ⟨a,d,he⟩ := G.choices hx sg k
  refine ⟨a,d,fun A B ha hb s hs u hu => ?_⟩
  have abs : u = (u.natAbs:ℤ) ∨ u = -(u.natAbs:ℤ) := by omega
  have hp : 0 < u.natAbs := by omega
  have ht := he A B ha hb u.natAbs (by omega)
  constructor
  · intro t eq
    have hv := Simulation.base_even G sg k u.natAbs (by omega)
    refine both_signs hx A B ha hb hs (by positivity) (four_dvd k u.natAbs)
      (hv false) (hv true) (ht.1 eq) ?_
    unfold t
    push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact abs.imp (fun e => congrArg ((4:ℤ)^k * ·) e)
      (fun e => by rw [← mul_neg]; exact congrArg ((4:ℤ)^k * ·) e)
  intro t eq
  have hv := G.depths_UV sg hs k (u.natAbs:ℤ) (by omega)
  rw [show (4:ℤ)^k*(2*(u.natAbs:ℤ)) = ((4^k*(2*u.natAbs):ℕ):ℤ) by push_cast; rfl] at hv
  simp only [Uz,Vz,reflect_nat] at hv
  unfold Uz Vz
  have hz : t = ((4^k*(2*u.natAbs):ℕ):ℤ) ∨ t = -((4^k*(2*u.natAbs):ℕ):ℤ) := by
    unfold t
    push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact abs.imp (fun e => congrArg (fun y => (4:ℤ)^k*(2*y)) e)
      (fun e => by rw [← mul_neg,← mul_neg]; exact congrArg (fun y => (4:ℤ)^k*(2*y)) e)
  simpa only [neg_neg] using both_signs hx A B ha hb hs.minus (by positivity)
    (four_dvd k (2*u.natAbs)) hv.1 hv.2 (ht.2 eq) hz

end Integrated
end StrictStability.Phase
