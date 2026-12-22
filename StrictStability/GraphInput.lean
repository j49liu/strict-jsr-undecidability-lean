module

public import StrictStability.GraphReduction
public import StrictStability.WordSearch

/-! # A uniform finite input for the track problem

Edges are indexed by positions in the endpoint list. A track is a list
of sign words in the same order. Vertices are natural numbers. Empty
edge lists are allowed. -/

@[expose] public section
namespace StrictStability.Graph.Input

abbrev TrackTable := List (List Bool)
abbrev Table := List (ℕ × ℕ) × List TrackTable
abbrev Edge (g : Table) := Fin g.1.length

def ends (g : Table) (i : Edge g) := g.1.getD i.val (0,0)

def track (g : Table) (t : TrackTable) (i : Edge g) := t.getD i.val []

def tracks (g : Table) := g.2.map (track g)

def Valid (g : Table) : Prop :=
  ∀ t ∈ g.2, ∀ i : Edge g, t.getD i.val [] ≠ []

def Accepts (g : Table) : Prop :=
  Admissible (ends g) (tracks g)

def connected (g : Table) (w : List ℕ) : Prop :=
  ∀ i < w.length - 1,
    (g.1.getD (w.getD i 0) (0,0)).2 = (g.1.getD (w.getD (i+1) 0) (0,0)).1

def test (g : Table) (w : List ℕ) : Prop :=
  connected g w ∧ ∀ t ∈ g.2, Paperfolding.Factor (w.flatMap fun j => t.getD j [])

theorem connected_iff (g : Table) (w : List (Edge g)) :
    connected g (w.map Fin.val) ↔ path (ends g) w := by
  unfold connected path ends
  rw [List.isChain_iff_getElem,List.length_map]
  have he (i : ℕ) (hi : i < w.length) : (w.map Fin.val).getD i 0 = w[i].val := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  constructor
  · intro h i hi
    have hh := h i (by omega)
    rwa [he i (by omega),he _ hi] at hh
  intro h i hi
  rw [he i (by omega),he (i+1) (by omega)]
  exact h i (by omega)

theorem test_iff (g : Table) (w : List (Edge g)) :
    test g (w.map Fin.val) ↔ legal (ends g) (tracks g) Paperfolding.Factor w := by
  unfold test legal
  rw [connected_iff]
  simp only [tracks,List.forall_mem_map,List.flatMap_map]
  rfl

theorem feasible_iff (g : Table) (n : ℕ) :
    (∃ w : List ℕ, w.length = n ∧ (∀ a ∈ w, a < g.1.length) ∧ test g w) ↔
    ∃ w : List (Edge g), w.length = n ∧ legal (ends g) (tracks g) Paperfolding.Factor w := by
  constructor
  · rintro ⟨w,hn,hb,ht⟩
    let v : List (Edge g) := w.attach.map (fun a => ⟨a.val,hb _ a.property⟩)
    have he : v.map Fin.val = w := by simp [v,Function.comp_def]
    refine ⟨v,by simp [v,hn], (test_iff g v).mp ?_⟩
    rwa [he]
  rintro ⟨w,hn,h⟩
  refine ⟨w.map Fin.val,by simp [hn],?_,(test_iff g w).mpr h⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact i.isLt

theorem accepts_iff (g : Table) (hv : Valid g) :
    Accepts g ↔ ∀ n, ∃ w : List ℕ, w.length = n ∧ (∀ a ∈ w, a < g.1.length) ∧ test g w := by
  simp_rw [feasible_iff]
  have hl : ∀ l ∈ tracks g, ∀ i, l i ≠ [] := by
    intro l hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact hv t ht
  rw [Accepts,admissible_iff _ _ hl]
  cases isEmpty_or_nonempty (Edge g) with
  | inl h =>
    constructor
    · rintro ⟨x,_⟩
      exact isEmptyElim (x 0)
    · intro h'
      obtain ⟨w,hw,_⟩ := h' 1
      cases w with
      | nil => simp at hw
      | cons a _ => exact isEmptyElim a
  | inr h =>
    apply admits_iff
    rintro u w hu ⟨hc,ht⟩
    exact ⟨List.IsChain.infix hc hu,fun l hl => Paperfolding.factorial (hu.flatMap l) (ht l hl)⟩

end StrictStability.Graph.Input
