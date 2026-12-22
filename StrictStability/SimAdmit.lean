module

public import StrictStability.SimRay
public import StrictStability.MarkerPeriod

/-! Compactness gives a two-sided admissible path from the ray of physical
words. Its edge type can be replaced by any finite enumeration. -/

@[expose] public section
namespace StrictStability.Simulation
open Phase Paperfolding Queue

variable {D S Γ : Type} {T : Table D S Γ} {d : Initial D} {θ : D → Bool} {N : ℕ}
  {ι : Type} (E : ι ≃ Edge T d θ)

theorem factor_ray {l : ι → List Bool} {x : ℤ → ι} {y : ℤ → Bool}
    {c : Directive} {p : ℕ → ℤ} (hy : Fits 0 c y)
    (next : ∀ i : ℕ, p (i+1) = p i + (l (x i)).length)
    (put : ∀ i : ℕ, l (x i) = segment y (p i) (l (x i)).length)
    (n : ℕ) : Factor (Track.output l x 0 n) := by
  have atN (j : ℕ) : p j = p 0 + (Track.output l x 0 j).length := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [next,ih,Track.output_add,Track.output_one,List.length_append,zero_add]
      omega
  have fit : Track.output l x 0 n = segment y (p 0) (Track.output l x 0 n).length := by
    induction n with
    | zero => simp [segment]
    | succ j ih =>
      rw [Track.output_add,Track.output_one,List.length_append,segment_add,zero_add,←atN j]
      exact congrArg₂ (· ++ ·) ih (put j)
  rw [fit]
  exact (fits2_iff y).mp ⟨_,_,ofInt_iff.mpr hy⟩ _ _

theorem path_ray {V : Type} (a : ι → V × V) (x : ℤ → ι)
    (h : ∀ i : ℕ, (a (x i)).2 = (a (x ((i+1:ℕ):ℤ))).1) (j n : ℕ) :
    Graph.path a (segment x j n) := by
  have split (i k : ℕ) : segment x i (k+1) = x i :: segment x ((i+1:ℕ):ℤ) k := by
    rw [Nat.add_comm k 1, segment_add]
    simp [segment]
  induction n generalizing j with
  | zero => simp [Graph.path,segment]
  | succ n ih =>
    rw [split]
    cases n with
    | zero => simp [Graph.path,segment]
    | succ n =>
      have more := ih (j+1)
      rw [split] at more ⊢
      exact List.isChain_cons_cons.mpr ⟨h j,more⟩

theorem count_period (N : ℕ) : ((period N - 1:ℕ):ℤ) + 1 = period N := by
  have := period_pos N
  omega

theorem admit_ray [Fintype D] [Finite ι] (run : Ray T d θ N) :
    MarkerPath.Admissible (ends E) (flag E) (period N - 1) (tracks E) := by
  obtain ⟨e,chain,mk,physical⟩ := run
  let x : ℤ → ι := fun i => E.symm (e i.toNat)
  have atN (i : ℕ) : E (x i) = e i := by simp [x]
  have : Nonempty ι := ⟨x 0⟩
  rw [MarkerPath.admissible_iff _ _ _ _ (outputs_nonempty E)]
  apply (admits_iff ?_).mpr
  · intro n
    refine ⟨segment x 0 n,segment_length _ _ _,?_,?_⟩
    · apply (MarkerPath.factors_iff _ _ _ _).mpr
      constructor
      · apply path_ray (ends E) x _ 0 n
        intro i
        rw [ends,ends,atN,atN]
        exact chain i
      · apply Marker.spaced_iff_phase.mpr
        refine ⟨-1-0,(MarkerPath.phase_segment _ _ x 0 n (-1)).mpr ?_⟩
        intro t ht _
        obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le ht
        rw [flag,atN,mk,Int.modEq_iff_dvd,count_period,
          show (-1:ℤ)-i = -((i+1:ℕ):ℤ) by omega, Int.dvd_neg, Int.natCast_dvd_natCast]
        exact decide_eq_true_iff
    · intro l hl
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
      obtain ⟨y,c,p,hy,next,put⟩ := physical q
      exact factor_ray (l := output E q) (x := x) (p := p) hy
        (fun i => by rw [output,atN]; exact next i)
        (fun i => by rw [output,atN]; exact put i) n
  · rintro u w hw ⟨⟨v,hv,sub⟩,phys⟩
    exact ⟨⟨v,hv,hw.trans sub⟩,fun l hl => factorial (hw.flatMap l) (phys l hl)⟩

end StrictStability.Simulation
