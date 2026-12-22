module

public import StrictStability.Main

/-! One ambient dimension for all neighborhoods of the averaging pair.
This proof retains the dimension in the last steps of
Assembly.lean and EncodedTracks.lean. -/

@[expose] public section
open Filter
open scoped Matrix.Norms.Operator
namespace StrictStability
open MarkerPath Coding

/-- One dimension works for every rational tolerance. The endpoints
and the spacing scale can depend on the tolerance. -/
theorem uniform_order_lines :
    ∃ d : ℕ, 0 < d ∧ ∀ ε : ℚ, 0 < ε → ε < 1 →
      ∃ (X : RationalFamily.Data 3 d) (s : ℕ), Affine.LineConclusions ε X s := by
  obtain ⟨m,_,V,_,_,ends,mark,ls,hne,hl,hg⟩ := Simulation.universal
  obtain ⟨D,_,_,i,B,hr,hs,hd,ht⟩ := Folding.approaches.all_tracks ls hne hl
  let _ : Nonempty D := ⟨i⟩
  let I := State m × (Index V D ⊕ Index V D)
  refine ⟨Fintype.card I, Fintype.card_pos, ?_⟩
  intro ε hε hε'
  let e := min ε (1/2)
  let j : Index V D := ((none,0),i)
  obtain ⟨δ,hδ,works⟩ := parameters_exist m j e (lt_min hε (by norm_num))
    (lt_of_le_of_lt (min_le_left _ _) hε')
  have he : ∀ᶠ n in atTop, ∀ a, let M := sequence ends mark B n a
      ‖M.B₀ - scale j 0‖ + ‖M.B₁‖ + ‖M.B₂‖ ≤ δ := by
    rw [eventually_all]
    intro a
    exact ((sequence_error ends mark ht a).eventually (gt_mem_nhds hδ)).mono
      (fun _ h => le_of_lt h)
  obtain ⟨n,hn⟩ := he.exists
  obtain ⟨p⟩ := works _ (rational_sequence ends mark hr n) hn
  have pos : 0 < n + 1 := Nat.succ_pos _
  have shrink_mem : (shrink n : ℝ) ∈ Set.Ioc (0:ℝ) 1 := ⟨shrink_pos n,shrink_le_one n⟩
  obtain ⟨hc,ht'⟩ := polynomial_simulation ends mark ls hl hg pos shrink_mem (hd n) (hs n)
  obtain ⟨X,hX,hS⟩ := p.compileAtOrder hc ht'
  exact ⟨X,n+1,Affine.line_conclusions hε hε'
    (Affine.tight_promise hX (min_le_right _ _) (min_le_left _ _)) hS pos⟩

end StrictStability
