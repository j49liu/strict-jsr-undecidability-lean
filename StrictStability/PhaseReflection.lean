module

public import StrictStability.SimRealize

/-! # Reflection at the exceptional source site

The recurrence gives r(-1-i) = x(0)(-1)^i r(i). Thus negative partial
sums interchange the two components of each pair and reverse one sign.
We describe both half-lines by one pair of natural-indexed sums. -/

@[expose] public section
namespace StrictStability.Phase
open Paperfolding

def reflect (s : ℤ) (R T : ℕ → ℤ) (i : ℤ) :=
  if 0 ≤ i then R i.toNat else -s * T (-i).toNat

@[simp] theorem reflect_nat (s : ℤ) (R T : ℕ → ℤ) (n : ℕ) :
    reflect s R T n = R n := by simp [reflect]

theorem reflect_neg (s : ℤ) (R T : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    reflect s R T (-n) = -s*T n := by simp [reflect,hn.ne']

theorem opposite {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x) (i : ℤ) (hi : i ≠ 0) :
    x (-i) = !(x i) := by
  obtain ⟨k,u,he,ho⟩ := Simulation.depth_of_ne hi
  rw [hx i k u (by simpa using he) ho,hx (-i) k (-u) (by simp [he]) (by omega),chi_neg ho]
  simp

theorem reverse_state {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    {r : ℤ → ℤ} (step : ∀ i, r i = value (x i)*r (i-1)) (n : ℕ) :
    r (-(n:ℤ)-1) = value (x 0)*alt n*r n := by
  have back (i : ℤ) : r (i-1) = value (x i) * r i := by
    have e := step i
    rcases value_sign (x i) with h | h <;> rw [h] at e ⊢ <;> omega
  induction n with
  | zero => simpa [alt] using back 0
  | succ n ih =>
    have hh : value (x (-((n+1:ℕ):ℤ))) = -value (x ((n+1:ℕ):ℤ)) := by
      rw [opposite hx _ (by omega)]
      cases x ((n+1:ℕ):ℤ) <;> rfl
    have he : alt ((n+1:ℕ):ℤ) = -alt n := by
      unfold alt
      split_ifs <;> omega
    rw [back,hh,he,step ((n+1:ℕ):ℤ),show -((n+1:ℕ):ℤ) = -(n:ℤ)-1 by omega,
      show ((n+1:ℕ):ℤ)-1 = n by omega,ih]
    ring

namespace Integrated
variable (G : Integrated) {h : ℤ} {x : ℤ → Bool} {b : Directive}

def Rz (h s : ℤ) := reflect s G.R (G.T h)
def Tz (h s : ℤ) := reflect (-s) (G.T h) G.R
def Uz (h s : ℤ) := reflect (-s) (G.U h) (G.V h)
def Vz (h s : ℤ) := reflect s (G.V h) (G.U h)

theorem signed_sums (hx : Fits 0 b x) (sg : Sign h)
    {r : ℤ → ℤ} (step : ∀ i, r i = value (x i)*r (i-1))
    (hg : ∀ n : ℕ, G.g 0 n = r n) :
    let s := value (x 0)*h
    G.Rz h s 0 = 0 ∧ G.Tz h s 0 = 0 ∧
    ∀ i : ℤ, G.Rz h s (i+1) = G.Rz h s i + r i ∧
      G.Tz h s (i+1) = G.Tz h s i + h*alt i*r i := by
  intro s
  have zr : G.R 0 = 0 := rfl
  have zt : G.T h 0 = 0 := by simp [T,D,E,O]
  refine ⟨zr,zt,?_⟩
  intro i
  rcases le_or_gt 0 i with hi | hi
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [← Nat.cast_succ]
    simp only [Rz,Tz,reflect_nat,G.R_next,G.T_next,hg,and_self]
  let n := (-i-1).toNat
  have eq : i = -(n:ℤ)-1 := by unfold n; omega
  have neg (m : ℕ) : G.Rz h s (-m) = -s*G.T h m ∧ G.Tz h s (-m) = s*G.R m := by
    cases m with
    | zero => simp [Rz,Tz,reflect,zr,zt]
    | succ m => simp only [Rz,Tz,reflect_neg _ _ _ _ (Nat.succ_pos _), neg_neg, and_self]
  have hp : alt i = -alt n := by unfold alt; split_ifs <;> omega
  have hrev : r i = value (x 0)*alt n*r n := eq ▸ reverse_state hx step n
  rw [hp,hrev,show i+1 = -(n:ℤ) by omega, (neg n).1,(neg n).2,
    show i = -((n+1:ℕ):ℤ) by omega,(neg (n+1)).1,(neg (n+1)).2,G.T_next,G.R_next,hg]
  unfold s
  rcases sg with rfl | rfl <;> rcases alt_sign n with e | e <;> rw [e] <;> constructor <;> ring

theorem signed_halves (sg : Sign h) (s : ℤ) (hs : Sign s) (i : ℤ) :
    G.Uz h s i = (G.Rz h s i + G.Tz h s i)/2 ∧
    G.Vz h s i = (G.Rz h s i - G.Tz h s i)/2 := by
  unfold Uz Vz Rz Tz reflect U V R T S D
  split_ifs <;> rcases sg with rfl | rfl <;> rcases hs with rfl | rfl <;> simp only [neg_neg,neg_mul,one_mul,and_self] <;> omega

end Integrated
end StrictStability.Phase
