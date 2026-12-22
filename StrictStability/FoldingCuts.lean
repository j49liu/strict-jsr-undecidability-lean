module

public import StrictStability.FoldingCoarse

/-!
# Cutting a cyclic word into folded pieces

A segment ending at a positive charge splits into clean intervals.
Each uses at most one retained block and six discarded letters. The
weaker allowance of eight letters agrees with the manuscript.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding

@[simp] theorem Cycle.length_letters (w : Cycle) : w.letters.length = w.len :=
  List.length_ofFn

theorem Cycle.letters_ne_nil (w : Cycle) : w.letters ≠ [] := by
  simp [List.ne_nil_iff_length_pos, w.pos]

/-- A discarded letter or a retained folded cycle. -/
inductive Chunk where
  | discard (x : Bool)
  | keep (v : Cycle)

namespace Chunk

def piece : Chunk → Piece
  | discard x => ⟨x, []⟩
  | keep v => ⟨false, v.letters⟩

def Valid (w : Cycle) : Chunk → Prop
  | discard _ => True
  | keep v => Even v.letters.length ∧ v.len < w.len

theorem valid_piece {w : Cycle} {c : Chunk} (h : c.Valid w) : c.piece.Valid := by
  cases c with
  | discard _ => exact Or.inl rfl
  | keep v => exact Or.inr ⟨rfl,h.1⟩

def kept (cs : List Chunk) : List Cycle :=
  cs.filterMap (fun c => match c with
    | keep v => some v
    | discard _ => none)

def text (cs : List Chunk) : Signs := expandAll (cs.map piece)

def count (cs : List Chunk) : ℝ := ((kept cs).map (fun v => v.N 1)).sum

@[simp] theorem kept_nil : kept [] = [] := rfl

@[simp] theorem kept_discard (x : Bool) (cs : List Chunk) :
    kept (discard x :: cs) = kept cs := rfl

@[simp] theorem kept_keep (v : Cycle) (cs : List Chunk) :
    kept (keep v :: cs) = v :: kept cs := rfl

@[simp] theorem kept_append (cs ds : List Chunk) :
    kept (cs ++ ds) = kept cs ++ kept ds := List.filterMap_append

@[simp] theorem kept_all (xs : Signs) : kept (xs.map discard) = [] := by
  induction xs <;> simp_all

@[simp] theorem text_nil : text [] = [] := rfl

@[simp] theorem text_discard (x : Bool) (cs : List Chunk) :
    text (discard x :: cs) = x :: text cs := by
  simp [text, expandAll, piece, Piece.expand]

@[simp] theorem text_keep (v : Cycle) (cs : List Chunk) :
    text (keep v :: cs) = insertSigns false v.letters ++ text cs := by
  simp [text, expandAll, piece, Piece.expand, v.letters_ne_nil]

@[simp] theorem text_append (cs ds : List Chunk) :
    text (cs ++ ds) = text cs ++ text ds := by
  simp [text, expandAll]

@[simp] theorem text_all (xs : Signs) : text (xs.map discard) = xs := by
  induction xs <;> simp_all

@[simp] theorem count_append (cs ds : List Chunk) :
    count (cs ++ ds) = count cs + count ds := by
  simp [count]

theorem kept_valid {w : Cycle} {cs : List Chunk} (h : ∀ c ∈ cs, c.Valid w)
    (v : Cycle) (hv : v ∈ kept cs) : Even v.letters.length ∧ v.len < w.len := by
  obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hv
  cases c with
  | discard _ => contradiction
  | keep u =>
    have e : u = v := Option.some.inj he
    exact e ▸ h (keep u) hc

end Chunk

namespace Cycle

open Chunk Finset

structure Controlled (w : Cycle) (a n : ℕ) (cs : List Chunk) : Prop where
  expand : text cs = w.block a n
  valid : ∀ c ∈ cs, c.Valid w
  num : (kept cs).length ≤ w.budget a n
  discard : cs.length ≤ (kept cs).length + 8*w.budget a n
  coarse : count cs ≤ 5*(w.budget a n : ℝ)

theorem Controlled.append {w : Cycle} {a m n : ℕ} {cs ds : List Chunk}
    (h : w.Controlled a m cs) (g : w.Controlled (a+m) n ds) :
    w.Controlled a (m+n) (cs ++ ds) := by
  constructor
  · rw [text_append, h.expand, g.expand, block_add]
  · simpa only [List.forall_mem_append] using And.intro h.valid g.valid
  · rw [kept_append, List.length_append, budget_add]
    exact Nat.add_le_add h.num g.num
  · rw [kept_append, List.length_append, List.length_append, budget_add]
    have := h.discard
    have := g.discard
    omega
  · rw [count_append, budget_add, Nat.cast_add, mul_add]
    exact add_le_add h.coarse g.coarse

variable (w : Cycle)

theorem valid_discard_all (xs : Signs) :
    ∀ c ∈ xs.map Chunk.discard, c.Valid w := by
  intro c hc
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
  trivial

theorem clean_controlled {a n : ℕ} (h : w.Clean a n) (hn : n ≤ w.len)
    (hp : 0 < w.budget a n) : ∃ cs, w.Controlled a n cs := by
  by_cases hs : n ≤ 6
  · refine ⟨(w.block a n).map Chunk.discard, by simp, ?_, by simp, ?_, ?_⟩
    · exact valid_discard_all w _
    · simp; omega
    · simp [count]
  let t := (4-w.state a)%4
  let k := 2*((n-t)/4)
  let r := n-t-2*k
  have ht : t ≤ 3 := by dsimp [t]; omega
  have hk : 0 < k := by dsimp [k]; omega
  have he : Even k := ⟨(n-t)/4, two_mul _⟩
  have hr : r ≤ 3 := by dsimp [r,k]; omega
  have hl : t+2*k+r = n := by dsimp [r,k]; omega
  have hz : w.state (a+t) = 0 := by
    rw [w.state_run h _ (by omega)]
    have := w.state_lt a
    dsimp [t]
    omega
  have hc : w.Clean (a+t) (2*k) := by
    intro i hi
    rw [Nat.add_assoc]
    exact h (t+i) (by omega)
  let v := w.coarse (a+t) k hk
  have hv : Valid w (keep v) := by
    change Even v.letters.length ∧ v.len < w.len
    rw [length_letters]
    dsimp [v]
    rw [coarse_len]
    exact ⟨he, by omega⟩
  refine ⟨(w.block a t).map Chunk.discard ++ [keep v] ++
      (w.block (a+t+2*k) r).map Chunk.discard, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hl, block_add, block_add, Nat.add_assoc, w.block_fold hc hz]
    simp [v]
  · rw [List.forall_mem_append, List.forall_mem_append]
    exact ⟨⟨valid_discard_all w _, by simpa using hv⟩, valid_discard_all w _⟩
  · simpa using (show 1 ≤ w.budget a n from hp)
  · simp; omega
  · have hb := w.budget_mono a (show t+2*k ≤ n by omega)
    rw [budget_add] at hb
    have hb' : (w.budget (a+t) (2*k) : ℝ) ≤ w.budget a n := by
      exact_mod_cast (show w.budget (a+t) (2*k) ≤ w.budget a n by omega)
    have hp' : (1 : ℝ) ≤ w.budget a n := by exact_mod_cast hp
    simp only [count, kept_append, kept_all, kept_keep, kept_nil, List.nil_append,
      List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change (w.coarse (a+t) k hk).N 1 ≤ _
    linarith only [w.coarse_bound hk hc hz, hb', hp']

theorem interval_controlled {a n : ℕ} (hn : 0 < n) (hl : n ≤ w.len)
    (hp : 0 < w.charge (a+n-1)) : ∃ cs, w.Controlled a n cs := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hc : w.Clean a n
    · apply w.clean_controlled hc hl
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [budget_succ]
      rw [show a+k.succ-1 = a+k by omega] at hp
      omega
    unfold Clean at hc
    push Not at hc
    obtain ⟨j,hj,hpos⟩ := hc
    let l := n-(j+1)
    have he : j+1+l = n := by dsimp [l]; omega
    obtain ⟨cs,hcs⟩ := ih (j+1) hj (a := a) (by omega) (by omega) (by
      rw [show a+(j+1)-1 = a+j by omega]
      omega)
    obtain ⟨ds,hds⟩ := ih l (by omega) (a := a+(j+1)) (by omega) (by omega) (by
      rw [Nat.add_assoc, he]
      exact hp)
    exact ⟨cs ++ ds, by rw [← he]; exact hcs.append hds⟩

/-- Place the first letter just after a site with positive charge. -/
theorem positive_cut (h : 0 < w.defects) : ∃ a cs, w.Controlled a w.len cs := by
  have hex : ∃ j : ℕ, 0 < w.charge j := by
    by_contra! he
    have hz : ∀ j, w.charge j = 0 := fun j => Nat.eq_zero_of_le_zero (he j)
    rw [← budget_defects, budget] at h
    simp [hz] at h
  obtain ⟨j,hj⟩ := hex
  refine ⟨j+1, w.interval_controlled w.pos le_rfl ?_⟩
  rw [show j+1+w.len-1 = j+w.len by omega, periodic_charge]
  exact hj

theorem piece_count_cycle : ∃ (p q : Signs) (ps : List Piece),
    w.letters = p ++ q ∧ expandAll ps = q ++ p ∧
    (ps.length : ℝ) ≤ 1 + 9*w.defects ∧ ∀ z ∈ ps, z.Valid := by
  by_cases hz : w.defects = 0
  · obtain ⟨p,q,v,hp,hq,he,_⟩ := w.whole_piece hz
    refine ⟨p,q,[(keep v).piece],hp,?_,?_,?_⟩
    · change text [keep v] = q ++ p
      simp [hq]
    · simp [hz]
    · simpa using (show (keep v).piece.Valid from Or.inr ⟨rfl,he⟩)
  have hp : 0 < w.defects := by
    rw [← budget_defects] at hz ⊢
    exact lt_of_le_of_ne (by positivity) (Ne.symm hz)
  obtain ⟨a,cs,hcs⟩ := w.positive_cut hp
  obtain ⟨p,q,hp,hq⟩ := w.block_rotate a
  refine ⟨p,q,cs.map piece,hp,hcs.expand.trans hq,?_,?_⟩
  · rw [List.length_map, ← budget_defects, ← budget_period w a]
    have h₁ := hcs.num
    have h₂ := hcs.discard
    exact_mod_cast (show cs.length ≤ 1 + 9*w.budget a w.len by omega)
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    exact valid_piece (hcs.valid c hc)

end Cycle

theorem piece_count : PieceCount := by
  intro w hw
  simpa only [Cycle.ofList_letters] using (Cycle.ofList w hw).piece_count_cycle

end StrictStability.Folding
