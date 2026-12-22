module

public import StrictStability.PhaseReflection

/-! # The valuations at the two classes of source times -/

@[expose] public section
namespace StrictStability.Phase
open Paperfolding

theorem Depth.sign_mul {x s : ℤ} {k : ℕ} (h : Depth x k) (hs : Sign s) : Depth (s*x) k := by
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨s*u,by ring,odd_mul (by unfold Sign at hs; omega) hu⟩

theorem Sign.minus {s : ℤ} (hs : Sign s) : Sign (-s) := by unfold Sign at *; omega

theorem reflect_pair {R T : ℕ → ℤ} {s : ℤ} {k : ℕ} (hs : Sign s)
    {n : ℤ} (hr : Depth (R n.natAbs) k) (ht : Depth (T n.natAbs) k) :
    Depth (reflect s R T n) k ∧ Depth (reflect (-s) T R n) k := by
  by_cases hp : 0 ≤ n
  · simpa [reflect,hp,show n.natAbs = n.toNat by omega] using And.intro hr ht
  rw [show n = -(n.natAbs:ℤ) by omega,reflect_neg _ _ _ _ (by omega),
    reflect_neg _ _ _ _ (by omega), neg_neg]
  exact ⟨ht.sign_mul hs.minus, hr.sign_mul hs⟩

theorem depth_split {u v : ℤ} {k : ℕ} (hu : Depth u k) (hv : Depth v k) :
    (Depth (u+v) (k+1) ∧ (2:ℤ)^(k+2) ∣ (u-v)) ∨
    (Depth (u-v) (k+1) ∧ (2:ℤ)^(k+2) ∣ (u+v)) := by
  obtain ⟨a,rfl,ha⟩ := hu
  obtain ⟨b,rfl,hb⟩ := hv
  rw [← mul_add,← mul_sub]
  have two (w : ℤ) (hw : w%4 = 2) : Depth (2^k*w) (k+1) :=
    ⟨w/2,by rw [pow_succ,mul_assoc,show 2*(w/2) = w by omega],by omega⟩
  have four (w : ℤ) (hw : w%4 = 0) : (2:ℤ)^(k+2) ∣ 2^k*w :=
    ⟨w/4,by rw [pow_add,mul_assoc,show 2^2*(w/4) = w by omega]⟩
  by_cases h : (a+b)%4 = 2
  · exact Or.inl ⟨two _ h,four _ (by omega)⟩
  · exact Or.inr ⟨two _ (by omega),four _ (by omega)⟩

namespace Integrated
variable (G : Integrated) {s h : ℤ}

theorem depths_RT (sg : Sign h) (hs : Sign s) (k : ℕ) (u : ℤ) (hu : u%2 ≠ 0) :
    let t := (4:ℤ)^k*u
    Depth (G.Rz h s t) k ∧ Depth (G.Tz h s t) k := by
  intro t
  have eq : t.natAbs = 4^k*u.natAbs := by simp [t,Int.natAbs_mul,Int.natAbs_pow]
  have hp := Simulation.base_even G sg k u.natAbs (by omega)
  apply reflect_pair hs
  · rw [eq]; exact hp false
  · rw [eq]; exact hp true

theorem depths_UV (sg : Sign h) (hs : Sign s) (k : ℕ) (u : ℤ) (hu : u%2 ≠ 0) :
    let t := (4:ℤ)^k*(2*u)
    Depth (G.Uz h s t) k ∧ Depth (G.Vz h s t) k := by
  intro t
  have eq : t.natAbs = 4^k*(2*u.natAbs) := by simp [t,Int.natAbs_mul,Int.natAbs_pow]
  have hp := G.parities (2*k) (2*u.natAbs)
  have hd {a w : ℤ} (ha : Sign a) (hw : w%2 ≠ 0) : Depth (2^k*a*w) k :=
    ⟨a*w,mul_assoc _ _ _,odd_mul (by unfold Sign at ha; omega) hw⟩
  obtain ⟨a,b,ha,hb,he⟩ := G.scale_UV h sg k
  have e : Depth (G.U h t.natAbs) k ∧ Depth (G.V h t.natAbs) k := by
    rw [eq]
    rcases he with he | he <;> dsimp only at he <;> rw [(he (2*u.natAbs)).1,(he (2*u.natAbs)).2] <;>
      exact ⟨hd ha (by omega),hd hb (by omega)⟩
  simpa only [Uz,Vz,neg_neg] using
    (reflect_pair hs.minus (n := t) e.1 e.2)

theorem sum_diff (sg : Sign h) (hs : Sign s) (i : ℤ) :
    G.Uz h s i + G.Vz h s i = G.Rz h s i ∧
    G.Uz h s i - G.Vz h s i = G.Tz h s i := by
  unfold Uz Vz Rz Tz reflect U V R T S D
  split_ifs <;> rcases sg with rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp only [neg_neg,neg_mul,one_mul] <;> omega

theorem odd_depths (sg : Sign h) (hs : Sign s) (k : ℕ) (u : ℤ) (hu : u%2 ≠ 0) :
    let t := (4:ℤ)^k*(2*u)
    (Depth (G.Rz h s t) (k+1) ∧ (2:ℤ)^(k+2) ∣ G.Tz h s t) ∨
    (Depth (G.Tz h s t) (k+1) ∧ (2:ℤ)^(k+2) ∣ G.Rz h s t) := by
  obtain ⟨a,b⟩ := G.depths_UV sg hs k u hu
  have hh := depth_split a b
  rwa [(G.sum_diff sg hs _).1,(G.sum_diff sg hs _).2] at hh

theorem unit_odd (sg : Sign h) (k : ℕ) :
    let t := sampleTime k 1
    (G.R t = 0 ∧ ∃ a : ℤ, Sign a ∧ G.T h t = 2^(k+1)*a) ∨
    (G.T h t = 0 ∧ ∃ a : ℤ, Sign a ∧ G.R t = 2^(k+1)*a) := by
  obtain ⟨x,y,hx,hy,he⟩ := G.scale_UV h sg k
  obtain ⟨p,q⟩ := G.at_two (2*k)
  have hu : ∃ a b : ℤ, Sign a ∧ Sign b ∧
      G.U h (4^k*2) = 2^k*a ∧ G.V h (4^k*2) = 2^k*b := by
    rcases he with he | he <;> dsimp only at he
    · exact ⟨_,_,hx.mul p,hy.mul q,by rw [(he 2).1,mul_assoc],by rw [(he 2).2,mul_assoc]⟩
    · exact ⟨_,_,hx.mul q,hy.mul p,by rw [(he 2).1,mul_assoc],by rw [(he 2).2,mul_assoc]⟩
  obtain ⟨a,b,ha,hb,h1,h2⟩ := hu
  have hs := G.sum_diff sg (s := 1) (Or.inl rfl) ((4^k*2:ℕ) : ℤ)
  simp only [Uz,Vz,Rz,Tz,reflect_nat,h1,h2] at hs
  simp only [sampleTime,mul_one,← hs.1,← hs.2]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inr ⟨by ring,1,Or.inl rfl,by ring⟩
  · exact Or.inl ⟨by ring,1,Or.inl rfl,by ring⟩
  · exact Or.inl ⟨by ring,-1,Or.inr rfl,by ring⟩
  · exact Or.inr ⟨by ring,-1,Or.inr rfl,by ring⟩

end Integrated
end StrictStability.Phase
