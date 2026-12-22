module

public import StrictStability.Approach
public import StrictStability.CodingExistence

/-! # Choosing rational weights for the edges

Let the junction weight, the square root of the base and the track
parameters go to zero together. The tolerance in the decoder is uniform
for a fixed graph and fixed track dimension. -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology Kronecker Matrix.Norms.Operator
namespace StrictStability
open Coding

namespace Junction
variable {V : Type} [DecidableEq V]

theorem rational (t : ℚ) (p : V × V) : RationalMatrix (J t p) := by
  rintro (_|i) (_|j)
  · exact ⟨1-t^2, by simp [J,Matrix.vecMulVec,left,right]⟩
  · exact ⟨if j = p.2 then t else 0,by simp [J,Matrix.vecMulVec,left,right,apply_ite Rat.cast]⟩
  · exact ⟨(if i = p.1 then t else 0)*(1-t^2),by
      simp [J,Matrix.vecMulVec,left,right,apply_ite Rat.cast]⟩
  · exact ⟨(if i = p.1 then t else 0)*(if j = p.2 then t else 0),by
      simp [J,Matrix.vecMulVec,left,right,apply_ite Rat.cast]⟩

theorem limit (p : V × V) :
    Tendsto (fun n => J (shrink n) p) atTop (𝓝 (scale none 0)) := by
  have hl (i : Option V) : Tendsto (fun n => left (shrink n) p.1 i) atTop
      (𝓝 (if i = none then 1 else 0)) := by
    cases i with
    | none => exact tendsto_const_nhds
    | some j =>
      by_cases h : j = p.1
      · simpa [left,h] using shrink_limit
      simp [left,h]
  have hr (i : Option V) : Tendsto (fun n => right (shrink n) p.2 i) atTop
      (𝓝 (if i = none then 1 else 0)) := by
    cases i with
    | none => simpa [right] using (shrink_limit.pow 2).const_sub 1
    | some j =>
      by_cases h : j = p.2
      · simpa [right,h] using shrink_limit
      simp [right,h]
  apply matrix_limit
  intro i j
  have h := (hl i).mul (hr j)
  have he : scale (none : Option V) 0 i j =
      (if i = none then (1:ℝ) else 0) * (if j = none then 1 else 0) := by
    cases i <;> cases j <;> simp [scale,Matrix.diagonal_apply]
  rw [he]
  exact h

end Junction
namespace Marker

def base (n : ℕ) : ℝ := ((4:ℝ)^(n+1))⁻¹

theorem base_limit : Tendsto base atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 < 1)
  unfold base
  simpa [one_div,inv_pow] using (tendsto_add_atTop_iff_nat 1).mpr h

theorem rational_letter {β : ℝ} {p : ℚ} (hp : 0 ≤ (p:ℝ)) (he : β = (p:ℝ)^2)
    (t : ℚ) (b : Bool) : RationalMatrix (letter β t b) := by
  let r := p^2
  let q' := 1-r*t^2
  have h : β = (r:ℝ) := by simp [r,he]
  have hq : q (r:ℝ) t = (q':ℝ) := by simp [q,q']
  have hs : Real.sqrt β = (p:ℝ) := by rw [he,Real.sqrt_sq hp]
  intro i j
  cases b
  · let M : Matrix (Fin 5) (Fin 5) ℚ :=
      !![q',0,0,0,0; 0,r,r*q',0,0; 0,0,r*q',0,0; 0,0,0,r^2,r^2*q'; 0,0,0,0,r^2*q']
    refine ⟨M i j,?_⟩
    fin_cases i <;> fin_cases j <;> simp [letter,M0,hq,h,M]
  · let a : Fin 5 → ℚ := ![1,p,p,p,p]
    let c : Fin 5 → ℚ := ![q',2*t*r*p,0,-(r^2*p),0]
    have hu : u β i = (a i:ℝ) := by fin_cases i <;> simp [a,u,hs]
    rw [h] at hs
    have hv : v β t j = (c j:ℝ) := by fin_cases j <;> simp [c,v,hq,hs,h]
    exact ⟨a i * c j,by simp [letter,M1,Matrix.vecMulVec,hu,hv]⟩

theorem rational_base (n : ℕ) (b : Bool) : RationalQuadratic (polynomial (base n) b) := by
  have h (t : ℚ) : RationalMatrix (letter (base n) (t:ℝ) b) := by
    apply rational_letter (p := (1/2:ℚ)^(n+1)) _ _ t b
    · push_cast; positivity
    · push_cast
      rw [base,← pow_mul,Nat.mul_comm,pow_mul,show ((1:ℝ)/2)^2 = 4⁻¹ by norm_num,inv_pow]
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  norm_num at h₀ h₁ h₂
  exact ⟨h₀,by simpa [polynomial] using (h₁.sub h₂).smul (1/2),by simpa [polynomial] using
    (((h₁.add h₂).smul (1/2)).sub h₀)⟩

theorem limit_letter (t : ℝ) (b : Bool) :
    Tendsto (fun n => letter (base n) t b) atTop (𝓝 (scale 0 0)) := by
  have h : Continuous (fun r => letter r t b) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    cases b
    · fin_cases i <;> fin_cases j <;> simp [letter,M0,q] <;> fun_prop
    · simp only [letter,ite_true,M1,Matrix.vecMulVec_apply]
      apply Continuous.mul
      · fin_cases i <;> simp [u] <;> fun_prop
      · fin_cases j <;> simp [v,q] <;> fun_prop
  have he : letter 0 t b = scale 0 0 := by
    ext i j
    cases b <;> fin_cases i <;> fin_cases j <;>
      norm_num [letter,M0,M1,u,v,Matrix.vecMulVec,scale,Matrix.diagonal_apply,q]
  rw [← he]
  exact (h.tendsto _).comp base_limit

end Marker
end StrictStability
