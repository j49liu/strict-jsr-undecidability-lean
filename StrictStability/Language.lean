module

public import Mathlib.Data.List.Infix
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Constructions

/-! Compactness for the graph construction. No vertex or phase is fixed at time zero. -/

@[expose] public section

namespace StrictStability

variable {ι : Type}

/-- Block beginning at time a, including its first site. -/
def segment (x : ℤ → ι) (a : ℤ) (n : ℕ) : List ι :=
  List.ofFn fun i : Fin n => x (a + i.val)

@[simp] theorem segment_length (x : ℤ → ι) (a : ℤ) (n : ℕ) :
    (segment x a n).length = n := List.length_ofFn

theorem segment_add (x : ℤ → ι) (a : ℤ) (n m : ℕ) :
    segment x a (n+m) = segment x a n ++ segment x (a+n) m := by
  unfold segment
  rw [List.ofFn_add]
  simp [Fin.natAdd, add_assoc]

theorem segment_infix (x : ℤ → ι) {a b : ℤ} {n m : ℕ} (hl : a ≤ b)
    (hr : b+n ≤ a+m) : segment x b n <:+: segment x a m := by
  let l := (b-a).toNat
  have he : a + l = b := by dsimp [l]; omega
  have hm : m = l + (n + (m-l-n)) := by dsimp [l]; omega
  conv => rhs; rw [hm, segment_add, he, segment_add, ← List.append_assoc]
  exact List.infix_append _ _ _

/-- Closure under contiguous subwords, including the empty word. -/
def Factorial (F : List ι → Prop) := ∀ ⦃u w⦄, u <:+: w → F w → F u

def Admits (F : List ι → Prop) := ∃ x : ℤ → ι, ∀ a n, F (segment x a n)

theorem embed_segment [Nonempty ι] (w : List ι) (a : ℤ) :
    ∃ x : ℤ → ι, segment x a w.length = w := by
  classical
  refine ⟨fun t => w[(t-a).toNat]?.getD (Classical.arbitrary ι), ?_⟩
  apply List.ext_getElem
  · simp
  intro i _ hi
  simp [segment]

theorem admits_iff [Finite ι] [Nonempty ι] {F : List ι → Prop} (hf : Factorial F) :
    Admits F ↔ ∀ n, ∃ w, w.length = n ∧ F w := by
  constructor
  · rintro ⟨x,hx⟩ n
    exact ⟨_, segment_length x 0 n, hx 0 n⟩
  intro h
  let _ : TopologicalSpace ι := ⊥
  let _ : DiscreteTopology ι := ⟨rfl⟩
  let S := fun n : ℕ => {x : ℤ → ι | F (segment x (-(n:ℤ)) (n+n))}
  have hclosed (n : ℕ) : IsClosed (S n) := by
    let f := fun (x : ℤ → ι) (i : Fin (n+n)) => x (- (n:ℤ) + i.val)
    have hcont : Continuous f := continuous_pi fun _ => continuous_apply _
    exact (isClosed_discrete {v : Fin (n+n) → ι | F (List.ofFn v)}).preimage hcont
  have hne (n : ℕ) : (S n).Nonempty := by
    obtain ⟨w, hw, hw'⟩ := h (n+n)
    obtain ⟨x,hx⟩ := embed_segment w (-(n:ℤ))
    rw [hw] at hx
    exact ⟨x, show F (segment x (-(n:ℤ)) (n+n)) from hx.symm ▸ hw'⟩
  have hmono (n : ℕ) : S (n+1) ⊆ S n := by
    intro x hx
    exact hf (segment_infix x (by omega) (by omega)) hx
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hmono hne (hclosed 0).isCompact hclosed
  refine ⟨x, fun a n => ?_⟩
  have hw := Set.mem_iInter.mp hx (a.natAbs + n)
  exact hf (segment_infix x (by omega) (by omega)) hw

/-- A factorization into blocks at a prescribed length. -/
theorem partition_word (w : List ι) (k n : ℕ) (hw : w.length = k*n) :
    ∃ bs : List (List ι), bs.flatten = w ∧ bs.length = k ∧ ∀ b ∈ bs, b.length = n := by
  induction k generalizing w with
  | zero =>
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hw
    exact ⟨[], hw.symm, rfl, by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hw
    obtain ⟨bs, hb, hk, hn⟩ := ih (w.drop n) (by simp [hw])
    refine ⟨w.take n :: bs, by simp [hb], by simp [hk], ?_⟩
    simp only [List.mem_cons]
    rintro b (rfl | h)
    · exact List.length_take_of_le (by omega)
    · exact hn b h

end StrictStability
