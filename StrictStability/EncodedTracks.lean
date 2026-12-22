module

public import StrictStability.EdgeLimit

/-! # From a rational folding detector to encodable tracks -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology Kronecker Matrix.Norms.Operator
namespace StrictStability
open Coding

namespace Marker

theorem coefficients (b : Bool) :
    Tendsto (fun n => (polynomial (base n) b).B₀) atTop (𝓝 (scale 0 0)) ∧
    Tendsto (fun n => (polynomial (base n) b).B₁) atTop (𝓝 0) ∧
    Tendsto (fun n => (polynomial (base n) b).B₂) atTop (𝓝 0) := by
  refine ⟨limit_letter 0 b,?_,?_⟩
  · simpa only [polynomial,sub_self,smul_zero] using
      ((limit_letter 1 b).sub (limit_letter (-1) b)).const_smul (1/2:ℝ)
  · have h := (((limit_letter 1 b).add (limit_letter (-1) b)).const_smul (1/2:ℝ)).sub
      (limit_letter 0 b)
    simpa only [polynomial,← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
      one_smul,sub_self] using h

end Marker

namespace MarkerPath
variable {m : ℕ} [NeZero m] {V d : Type} [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] (ends : Fin m → V × V) (mark : Fin m → Bool)
  {A : ℕ → Fin m → Matrix d d ℝ}

def sequence (A : ℕ → Fin m → Matrix d d ℝ) (n : ℕ) :=
  polynomial ends mark (shrink n) (Marker.base n) (A n)

omit [NeZero m] [Fintype V] [Fintype d] [DecidableEq d] in
theorem rational_sequence (ha : ∀ n a, RationalMatrix (A n a)) (n : ℕ) (a : Fin m) :
    RationalQuadratic (sequence ends mark A n a) := by
  have hj := Junction.rational (shrink n) (ends a)
  obtain ⟨h₀,h₁,h₂⟩ := Marker.rational_base n (mark a)
  exact ⟨(hj.tensor h₀).tensor (ha n a),(hj.tensor h₁).tensor (ha n a),
    (hj.tensor h₂).tensor (ha n a)⟩

omit [NeZero m] in
theorem sequence_error {i : d} (ha : ∀ a, Tendsto (fun n => A n a) atTop (𝓝 (scale i 0)))
    (a : Fin m) :
    Tendsto (fun n => let B := sequence ends mark A n a
      ‖B.B₀ - scale ((none,0),i) 0‖ + ‖B.B₁‖ + ‖B.B₂‖) atTop (𝓝 0) := by
  have hj := Junction.limit (ends a)
  obtain ⟨h₀,h₁,h₂⟩ := Marker.coefficients (mark a)
  have h := limit_tensor (limit_tensor hj h₀) (ha a)
  rw [tensor_scale,tensor_scale] at h
  have ht := (((h.sub_const (scale (((none:Option V),(0:Fin 5)),i) 0)).norm).add
    (limit_tensor (limit_tensor hj h₁) (ha a)).norm).add
    (limit_tensor (limit_tensor hj h₂) (ha a)).norm
  simpa only [sequence,polynomial,sub_self,Matrix.kronecker_zero,Matrix.zero_kronecker,norm_zero,add_zero] using ht

variable (ls : List (Fin m → List Bool))

omit [NeZero m] in
/-- The only matrix input here is a sequence of rational detectors for
one sign track whose two letters tend to a coordinate projection. -/
theorem encodable (hne : ls ≠ []) (hl : ∀ l ∈ ls, ∀ i, l i ≠ [])
    (h : Approaches Paperfolding.Factor) : EncodableTracks ends mark ls := by
  obtain ⟨D,_,_,i,B,hr,hs,hd,ht⟩ := h.all_tracks ls hne hl
  let _ : Nonempty D := ⟨i⟩
  intro ε hε hε'
  let j : Index V D := ((none,0),i)
  obtain ⟨δ,hδ,works⟩ := parameters_exist m j ε hε hε'
  have he : ∀ᶠ n in atTop, ∀ a, let M := sequence ends mark B n a
      ‖M.B₀ - scale j 0‖ + ‖M.B₁‖ + ‖M.B₂‖ ≤ δ := by
    rw [eventually_all]
    intro a
    exact ((sequence_error ends mark ht a).eventually (gt_mem_nhds hδ)).mono
      (fun _ h => le_of_lt h)
  obtain ⟨n,hn⟩ := he.exists
  exact ⟨D,inferInstance,inferInstance,⟨i⟩,B n,hd n,hs n,n+1,by omega,
    (shrink n:ℝ),⟨shrink_pos n,shrink_le_one n⟩,
    works _ (rational_sequence ends mark hr n) hn⟩

theorem realization_of_detector (hne : ls ≠ []) (hl : ∀ l ∈ ls, ∀ i, l i ≠ [])
    (hg : Universal ends mark ls) (h : Approaches Paperfolding.Factor) :
    Affine.Realization :=
  realization ends mark ls hl hg (encodable ends mark ls hne hl h)

end MarkerPath
end StrictStability
