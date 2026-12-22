module

public import StrictStability.Selection
public import Mathlib.Data.Int.ModEq

/-! Periodic marks on bi-infinite paths. The finite language of correctly
spaced words is already closed under taking factors. An interval of length
k+1 fixes the same phase on all larger intervals. -/

@[expose] public section

namespace StrictStability
namespace Marker

variable {k a b : ℕ} {u v w : List Bool} {z : ℤ}

/-- A finite Boolean word carries a mark exactly at the specified residue. -/
def Phase (k : ℕ) (w : List Bool) (z : ℤ) : Prop :=
  ∀ j : ℕ, ∀ hj : j < w.length, w[j] = true ↔ (j : ℤ) ≡ z [ZMOD (k:ℤ)+1]

theorem Phase.change {r : ℤ} (h : Phase k w z) (hr : z ≡ r [ZMOD (k:ℤ)+1]) :
    Phase k w r := fun j hj =>
  (h j hj).trans ⟨fun h' => h'.trans hr, fun h' => h'.trans hr.symm⟩

theorem shift_mod (s j z n : ℤ) : s + j ≡ z [ZMOD n] ↔ j ≡ z - s [ZMOD n] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  rw [show z - (s + j) = z - s - j by omega]

theorem phase_append :
    Phase k (u ++ v) z ↔ Phase k u z ∧ Phase k v (z - u.length) := by
  constructor
  · intro h
    constructor
    · intro j hj
      have he := h j (by simp; omega)
      rwa [List.getElem_append_left hj] at he
    intro j hj
    have he := h (u.length+j) (by simp [hj])
    rw [List.getElem_append_right (by omega), Nat.cast_add, shift_mod] at he
    simpa only [Nat.add_sub_cancel_left] using he
  rintro ⟨h₁,h₂⟩ j hj
  by_cases h : j < u.length
  · rw [List.getElem_append_left h]
    exact h₁ j h
  rw [List.getElem_append_right (by omega)]
  have hj' : j - u.length < v.length := by simp only [List.length_append] at hj; omega
  rw [h₂ _ hj', ← shift_mod, Nat.cast_sub (by omega), add_sub_cancel]

theorem phase_unmarked (ha : a ≤ k) : Phase k (List.replicate a false) a := by
  intro j hj
  simp only [List.length_replicate] at hj
  rw [List.getElem_replicate]
  simp only [Bool.false_eq_true, false_iff, Int.ModEq]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem Phase.unmarked_le (h : Phase k (List.replicate a false) z) : a ≤ k := by
  obtain ⟨j, hj, he⟩ := Int.existsUnique_equiv_nat z (by omega : (0 : ℤ) < (k : ℤ)+1)
  by_contra! hn
  have hc := (h j (by simp only [List.length_replicate]; omega)).mpr he
  simp at hc

theorem Phase.first {w : List Bool} (h : Phase k (true :: w) z) :
    0 ≡ z [ZMOD (k:ℤ)+1] := by
  simpa using (h 0 (by simp)).mp rfl

theorem phase_block (hb : b ≤ k) : Phase k (true :: List.replicate b false) 0 := by
  rintro (_ | j) hj
  · simp
  simp only [List.length_cons, List.length_replicate] at hj
  rw [List.getElem_cons_succ, List.getElem_replicate]
  simp only [Bool.false_eq_true, false_iff, Int.ModEq, Int.zero_emod]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem fromMark_succ (b k : ℕ) (g : List ℕ) :
    fromMark b (k :: g) = (true :: List.replicate k false) ++ fromMark b g := by
  simp [fromMark]

theorem phase_fromMark (hb : b ≤ k) (n : ℕ) :
    Phase k (fromMark b (List.replicate n k)) 0 := by
  induction n with
  | zero => exact phase_block hb
  | succ n ih =>
    rw [List.replicate_succ, fromMark_succ, phase_append]
    refine ⟨phase_block le_rfl, ih.change ?_⟩
    rw [List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_one,
      Int.modEq_sub_modulus_iff]

theorem Phase.block_le (h : Phase k (true :: List.replicate b false) z) : b ≤ k :=
  (phase_append.mp (show Phase k ([true] ++ List.replicate b false) z from h)).2.unmarked_le

theorem Phase.fromMark_inv {g : List ℕ} (h : Phase k (fromMark b g) z) :
    b ≤ k ∧ ∃ n, g = List.replicate n k := by
  induction g generalizing z with
  | nil => exact ⟨Phase.block_le h,0,rfl⟩
  | cons m g ih =>
    rw [fromMark_succ, phase_append] at h
    obtain ⟨hb,n,hn⟩ := ih h.2
    have hle := h.1.block_le
    have h₀ := h.1.first
    have h₁ : 0 ≡ z - (m+1 : ℤ) [ZMOD (k:ℤ)+1] := by
      have he : 0 ≡ z - ((true :: List.replicate m false).length : ℤ) [ZMOD (k:ℤ)+1] := by
        cases g <;> exact Phase.first h.2
      simpa using he
    rw [← shift_mod, add_zero] at h₁
    have he := (h₁.trans h₀.symm).eq
    have hm : m = k := by
      by_contra! hne
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.zero_emod] at he
      omega
    exact ⟨hb,n+1,by rw [hn,hm,List.replicate_succ]⟩

theorem spaced_iff_phase : Spaced k w ↔ ∃ z, Phase k w z := by
  constructor
  · rintro (⟨a,ha,rfl⟩ | ⟨a,b,n,ha,hb,rfl⟩)
    · exact ⟨a,phase_unmarked ha⟩
    refine ⟨a,phase_append.mpr ⟨phase_unmarked ha,?_⟩⟩
    simpa only [List.length_replicate, sub_self] using phase_fromMark hb n
  rintro ⟨z,h⟩
  rcases decompose w with ⟨a,rfl⟩ | ⟨a,b,g,rfl⟩
  · exact Or.inl ⟨a,h.unmarked_le,rfl⟩
  rw [marked, phase_append] at h
  obtain ⟨hb,n,hn⟩ := h.2.fromMark_inv
  exact Or.inr ⟨a,b,n,h.1.unmarked_le,hb,by rw [hn]⟩

theorem spaced_factorial (k : ℕ) : Factorial (Spaced k) := by
  rintro w u ⟨p,s,rfl⟩ h
  obtain ⟨z,hz⟩ := spaced_iff_phase.mp h
  exact spaced_iff_phase.mpr ⟨_,(phase_append.mp (phase_append.mp hz).1).2⟩

end Marker

namespace MarkerPath

variable {ι V : Type} (ends : ι → V × V) (mark : ι → Bool) (k : ℕ)

/-- The same residue works for all positive and negative times. -/
def PeriodicMarks (x : ℤ → ι) : Prop :=
  ∃ r : ℕ, r ≤ k ∧ ∀ t : ℤ, mark (x t) = true ↔ t ≡ (r : ℤ) [ZMOD (k:ℤ)+1]

theorem factors_iff (w : List ι) :
    factorsOf (legal ends mark k) w ↔ legal ends mark k w := by
  constructor
  · rintro ⟨v,⟨hv,hs⟩,hw⟩
    exact ⟨hv.infix hw, Marker.spaced_factorial k (hw.map mark) hs⟩
  intro hw
  exact ⟨w,hw,⟨[],[],by simp⟩⟩

theorem phase_segment (x : ℤ → ι) (a : ℤ) (n : ℕ) (z : ℤ) :
    Marker.Phase k ((segment x a n).map mark) (z-a) ↔
      ∀ t : ℤ, a ≤ t → t < a+n → (mark (x t) = true ↔ t ≡ z [ZMOD (k:ℤ)+1]) := by
  constructor
  · intro h t ht hn
    have hj : (t-a).toNat < ((segment x a n).map mark).length := by
      rw [List.length_map, segment_length]
      omega
    have he := h (t-a).toNat hj
    rw [← Marker.shift_mod] at he
    simpa [segment, Int.toNat_of_nonneg (by omega : 0 ≤ t-a)] using he
  intro h j hj
  rw [← Marker.shift_mod]
  rw [List.length_map, segment_length] at hj
  simpa only [List.getElem_map, segment, List.getElem_ofFn] using
    h (a+j) (by omega) (by omega)

theorem periodic_iff (x : ℤ → ι) :
    (∀ a n, Marker.Spaced k ((segment x a n).map mark)) ↔ PeriodicMarks mark k x := by
  constructor
  · intro h
    have local_phase (a : ℤ) (n : ℕ) :
        ∃ z : ℤ, ∀ t : ℤ, a ≤ t → t < a+n →
          (mark (x t) = true ↔ t ≡ z [ZMOD (k:ℤ)+1]) := by
      obtain ⟨r, hr⟩ := Marker.spaced_iff_phase.mp (h a n)
      exact ⟨r+a,(phase_segment mark k x a n (r+a)).mp (by rwa [add_sub_cancel_right])⟩
    obtain ⟨z, hz⟩ := local_phase 0 (k+1)
    obtain ⟨r,hr,he⟩ := Int.existsUnique_equiv_nat z (by omega : (0:ℤ) < (k:ℤ)+1)
    have hm := (hz r (by omega) (by omega)).mpr he
    refine ⟨r,by omega,fun t => ?_⟩
    let a := min t (r:ℤ)
    let n := (max t (r:ℤ) - a).toNat + 1
    obtain ⟨q,hq⟩ := local_phase a n
    have hrq := (hq r (by unfold a; omega) (by unfold n a; omega)).mp hm
    exact (hq t (by unfold a; omega) (by unfold n a; omega)).trans
      ⟨fun ht => ht.trans hrq.symm, fun ht => ht.trans hrq⟩
  rintro ⟨r,_,hr⟩ a n
  exact Marker.spaced_iff_phase.mpr
    ⟨_,(phase_segment mark k x a n r).mpr (fun t _ _ => hr t)⟩

theorem segments_iff (x : ℤ → ι) :
    (∀ a n, factorsOf (legal ends mark k) (segment x a n)) ↔
      (∀ t, (ends (x t)).2 = (ends (x (t+1))).1) ∧ PeriodicMarks mark k x := by
  simp only [factors_iff, legal]
  rw [← Graph.chain_iff ends x, ← periodic_iff mark k x]
  exact ⟨fun h => ⟨fun a n => (h a n).1, fun a n => (h a n).2⟩,
    fun h a n => ⟨h.1 a n,h.2 a n⟩⟩

theorem admits_iff_periodic (F : List ι → Prop) :
    Admits (fun w => factorsOf (legal ends mark k) w ∧ F w) ↔
      ∃ x : ℤ → ι, (∀ t, (ends (x t)).2 = (ends (x (t+1))).1) ∧
        PeriodicMarks mark k x ∧ ∀ a n, F (segment x a n) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨h₁,h₂⟩ := (segments_iff ends mark k x).mp (fun a n => (hx a n).1)
    exact ⟨x,h₁,h₂,fun a n => (hx a n).2⟩
  rintro ⟨x,h₁,h₂,hx⟩
  exact ⟨x,fun a n => ⟨(segments_iff ends mark k x).mpr ⟨h₁,h₂⟩ a n,hx a n⟩⟩

variable [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
  {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  {A : ι → Matrix d d ℝ} {F : List ι → Prop} {β η : ℝ}

theorem edge_radius_iff_periodic (hb : β ∈ Set.Ioc (0:ℝ) (1/4))
    (hη : η ∈ Set.Ioc (0:ℝ) 1) (hA : Detects A F) :
    jsr (edge ends mark η β (Marker.address β k) A) = 1 ↔
      ∃ x : ℤ → ι, (∀ t, (ends (x t)).2 = (ends (x (t+1))).1) ∧
        PeriodicMarks mark k x ∧ ∀ a n, F (segment x a n) :=
  (edge_radius ends mark hb hη k hA).trans (admits_iff_periodic ends mark k F)


variable (ls : List (ι → List Bool))

/-- A single graph path carries the periodic mark and all physical tracks. -/
def Admissible : Prop :=
  ∃ x : ℤ → ι, (∀ t, (ends (x t)).2 = (ends (x (t+1))).1) ∧
    PeriodicMarks mark k x ∧ ∀ l ∈ ls, Track.Reads l x

def Physical (w : List ι) := ∀ l ∈ ls, Paperfolding.Factor (w.flatMap l)

omit [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι] in
theorem admissible_iff (hl : ∀ l ∈ ls, ∀ i, l i ≠ []) :
    Admissible ends mark k ls ↔
      Admits (fun w => factorsOf (legal ends mark k) w ∧ Physical ls w) := by
  rw [admits_iff_periodic]
  constructor
  · rintro ⟨x,hx,hm,ht⟩
    exact ⟨x,hx,hm,fun a n l h =>
      (Track.reads_iff l x (hl l h)).mp (ht l h) a n⟩
  rintro ⟨x,hx,hm,ht⟩
  exact ⟨x,hx,hm,fun l h =>
    (Track.reads_iff l x (hl l h)).mpr (fun a n => ht a n l h)⟩

theorem edge_radius_iff_admissible (hl : ∀ l ∈ ls, ∀ i, l i ≠ [])
    (hb : β ∈ Set.Ioc (0:ℝ) (1/4)) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hA : Detects A (Physical ls)) :
    jsr (edge ends mark η β (Marker.address β k) A) = 1 ↔ Admissible ends mark k ls :=
  (edge_radius ends mark hb hη k hA).trans (admissible_iff ends mark k ls hl).symm

/-- One physical family works for every spacing and all admissible scalar
parameters. The single-track realization is the only matrix hypothesis. -/
theorem marked_graph_reduction (hne : ls ≠ []) (hl : ∀ l ∈ ls, ∀ i, l i ≠ [])
    (h : Realizes Paperfolding.Factor) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D), Nonempty D ∧
      ∃ A : ι → Matrix D D ℝ, (∀ a, RationalNN (A a)) ∧ SchurWords A ∧
        Detects A (Physical ls) ∧
        ∀ β ∈ Set.Ioc (0:ℝ) (1/4), ∀ η ∈ Set.Ioc (0:ℝ) 1,
          (∀ t ∈ Set.Icc (0:ℝ) 1, jsr (edge ends mark η β t A) ≤ 1 ∧
            SchurWords (edge ends mark η β t A)) ∧
          (∀ k, (jsr (edge ends mark η β (Marker.address β k) A) = 1 ↔
            Admissible ends mark k ls) ∧
            (jsr (edge ends mark η β (Marker.address β k) A) < 1 ↔
              ¬ Admissible ends mark k ls)) := by
  obtain ⟨D,_,_,hD,A,hq,hs,hA⟩ := h.all_tracks ls hne hl
  refine ⟨D, inferInstance, inferInstance, hD, A, hq, hs, hA, ?_⟩
  intro β hb η hη
  refine ⟨fun t ht => edge_bounds ends mark hb hη ht hA hs, ?_⟩
  intro k
  have hu := (edge_bounds ends mark hb hη (Marker.address_mem hb k) hA hs).1
  have he := edge_radius_iff_admissible ends mark k ls hl hb hη hA
  exact ⟨he, fun hlt hp => hlt.ne (he.mpr hp),
    fun hn => lt_of_le_of_ne hu (mt he.mp hn)⟩

end MarkerPath
end StrictStability
