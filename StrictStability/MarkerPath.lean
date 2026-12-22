module

public import StrictStability.Marker
public import StrictStability.Junction

/-! Extract long graph paths with a specified marker spacing. -/

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability.MarkerPath

variable {ι d V : Type} [Fintype d] [DecidableEq d] [Fintype V] [DecidableEq V]
variable {β η : ℝ}

/-- The two exterior pieces can lose at most the square of the uniform bound. -/
theorem factor_norm (A : ι → Matrix d d ℝ) {C : ℝ} (hC : 0 < C)
    (hA : ∀ w, ‖word A w‖ ≤ C) (p u s : List ι) :
    ‖word A (p ++ u ++ s)‖ / C^2 ≤ ‖word A u‖ := by
  rw [div_le_iff₀ (by positivity), word_append, word_append]
  calc
    _ ≤ ‖word A p * word A u‖ * ‖word A s‖ := norm_mul_le _ _
    _ ≤ (‖word A p‖ * ‖word A u‖) * ‖word A s‖ := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ (C * ‖word A u‖) * C := by gcongr <;> apply hA
    _ = _ := by ring

def legal (ends : ι → V × V) (mark : ι → Bool) (k : ℕ) (w : List ι) : Prop :=
  List.IsChain (fun e f => (ends e).2 = (ends f).1) w ∧ Marker.Spaced k (w.map mark)

omit [Fintype V] [DecidableEq V] in
private lemma lift_factor (mark : ι → Bool) (w : List ι) {x y z : List Bool}
    (h : w.map mark = x ++ y ++ z) :
    ∃ p u s, w = p ++ u ++ s ∧ u.map mark = y := by
  obtain ⟨l,s,rfl,hl,_⟩ := List.map_eq_append_iff.mp h
  obtain ⟨p,u,rfl,_,hu⟩ := List.map_eq_append_iff.mp hl
  exact ⟨p,u,s,rfl,hu⟩

theorem legal_lower (hb : β ∈ Set.Ioc (0:ℝ) (1/4)) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    {ends : ι → V × V} {mark : ι → Bool} {k : ℕ} {w : List ι}
    (hw : legal ends mark k w) :
    1 ≤ ‖word (Junction.J η ∘ ends) w‖ ∧
    Marker.q β (Marker.address β k) ^ (2*k+1) ≤
      ‖word (Marker.letter β (Marker.address β k) ∘ mark) w‖ := by
  have hj : Junction.mismatches (w.map ends) = 0 :=
    (Junction.compatible_iff _).mpr ((List.isChain_map ends).mpr hw.1)
  simpa only [word,List.map_map] using
    And.intro (Junction.matched_lower ⟨hη.1.le,hη.2⟩ hj) (Marker.spaced_lower hb hw.2)

/-- Every long word on which both auxiliary matrix products retain positive
norm contains a long compatible path of spacing k+1. -/
theorem extract (hb : β ∈ Set.Ioc (0:ℝ) (1/4)) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (ends : ι → V × V) (mark : ι → Bool) (k n : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ w : List ι, N ≤ w.length → ε ≤ ‖word (Junction.J η ∘ ends) w‖ →
      δ ≤ ‖word (Marker.letter β (Marker.address β k) ∘ mark) w‖ →
      ∃ p u s, w = p ++ u ++ s ∧ n ≤ u.length ∧ legal ends mark k u := by
  let A := Marker.letter β (Marker.address β k)
  have hA : ∀ w, ‖word (A ∘ mark) w‖ ≤ 4 := by
    intro w
    simpa only [word,List.map_map] using
      Marker.norm_word_le_four hb (Marker.address_mem hb k) (w.map mark)
  obtain ⟨M,hM⟩ := Marker.long_spaced_factor hb k n (show 0 < δ/(4:ℝ)^2 by positivity)
  obtain ⟨N,hN⟩ := Junction.long_path_factor hη hε ends M
  refine ⟨N, ?_⟩
  intro w hw hJ hW
  obtain ⟨p,v,s,rfl,hv,hpath⟩ := hN w hw hJ
  have hm : δ/(4:ℝ)^2 ≤ ‖word A (v.map mark)‖ := by
    have h := (div_le_div_of_nonneg_right hW (by norm_num : (0:ℝ) ≤ 4^2)).trans
      (factor_norm (A ∘ mark) (by norm_num) hA p v s)
    simpa only [word,List.map_map] using h
  obtain ⟨x,z,hxz⟩ := hM (v.map mark) (by simpa using hv) hm
  obtain ⟨p',u,s',rfl,hu⟩ := lift_factor mark v hxz
  refine ⟨p++p',u,s'++s,by simp,?_,hpath.left_of_append.right_of_append,?_⟩
  · have hl := congrArg List.length hu
    rw [List.length_map, Marker.length_marked, List.length_replicate] at hl
    omega
  · rw [hu]
    exact .inr ⟨0,0,n,Nat.zero_le _,Nat.zero_le _,rfl⟩

end StrictStability.MarkerPath
