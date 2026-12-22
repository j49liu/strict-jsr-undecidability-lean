module

public import StrictStability.PhaseBoth

/-! # The free directives in the two-sided comparison -/

@[expose] public section
noncomputable section
namespace StrictStability.Phase
open Paperfolding

def chosen (c : Directive) (j : ℤ) (z : Bool) : Track where
  phase := ofInt 0
  instruction := c
  word i := if i = 0 then z else Simulation.sequence c i
  linear := j
  fits := by
    apply ofInt_iff.mpr
    intro i k u h hu
    have hi : i ≠ 0 := by
      rw [zero_add] at h
      rw [h]
      exact mul_ne_zero (by positivity) (by omega)
    simp only [ite_eq_right hi]
    exact Simulation.sequence_fits c i k u h hu

theorem chosen_centered (c : Directive) (j : ℤ) (z : Bool) : Centered (chosen c j z).phase :=
  fun _ => dvd_zero _

theorem classify_integer (i : ℤ) (hi : i ≠ 0) :
    ∃ k : ℕ, ∃ u : ℤ, u%2 ≠ 0 ∧ (i = 4^k*u ∨ i = 4^k*(2*u)) := by
  obtain ⟨k,u,hu,e⟩ := Simulation.classify i.natAbs (by omega)
  rcases le_or_gt 0 i with h | h
  · refine ⟨k,u,by omega,?_⟩
    rw [show i = (i.natAbs:ℤ) by omega]
    rcases e with e | e
    · left; rw [e]; push_cast; rfl
    · right; rw [e,sampleTime]; push_cast; rfl
  refine ⟨k,-u,by omega,?_⟩
  rw [show i = -(i.natAbs:ℤ) by omega]
  rcases e with e | e
  · left; rw [e]; simp
  · right; rw [e,sampleTime]; simp

/-- The directives for R and U are free. The partners are chosen
before any of the four linear speeds. The signs at zero account for
the exceptional comparison at the origin. -/
theorem Integrated.free_directives (G : Integrated) {h : ℤ} (sg : Sign h)
    {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x) (r u : Directive) :
    ∃ t v : Directive, ∀ j₁ j₂ j₃ j₄ : ℤ, ∀ i : ℤ,
      let s := value (x 0)*h
      x i = ((chosen r j₁ false).observe i (G.Rz h s i) ^^
             (chosen t j₂ (x 0)).observe i (G.Tz h s i)) ∨
      x i = ((chosen u j₃ false).observe i (G.Uz h s i) ^^
             (chosen v j₄ false).observe i (G.Vz h s i)) := by
  choose a d he using G.choices_integer hx sg
  let t k := r k ^^ a k
  let v k := u k ^^ d k
  refine ⟨t,v,fun j₁ j₂ j₃ j₄ i => ?_⟩
  have hs := (value_sign (x 0)).mul sg
  by_cases hz : i = 0
  · subst i
    left
    simp [Rz,Tz,R,T,S,D,E,O,reflect,Track.observe,chosen]
  obtain ⟨k,w,hw,h⟩ := classify_integer i hz
  rcases h with rfl | rfl
  · left
    apply (he k (chosen r j₁ false) (chosen t j₂ (x 0))
      (chosen_centered _ _ _) (chosen_centered _ _ _) _ hs w hw).1
    simp [chosen,t]
  right
  apply (he k (chosen u j₃ false) (chosen v j₄ false)
    (chosen_centered _ _ _) (chosen_centered _ _ _) _ hs w hw).2
  simp [chosen,v]

end StrictStability.Phase
