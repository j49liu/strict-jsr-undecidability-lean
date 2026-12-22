module

public import StrictStability.Compact
public import StrictStability.Graph

/-! Gluing a bi-infinite track. The offsets are determined by the lengths of
edge outputs. The origin is the first sign of edge zero. -/

@[expose] public section
namespace StrictStability.Track
open Paperfolding
variable {ι : Type} (l : ι → List Bool) (x : ℤ → ι)

def output (i : ℤ) (n : ℕ) := (segment x i n).flatMap l

theorem output_add (i : ℤ) (n m : ℕ) :
    output l x i (n+m) = output l x i n ++ output l x (i+n) m := by
  simp [output, segment_add]

@[simp] theorem output_zero (i : ℤ) : output l x i 0 = [] := by
  simp [output,segment]

@[simp] theorem output_one (i : ℤ) : output l x i 1 = l (x i) := by
  simp [output,segment]

/-- Reading position at the beginning of an edge, allowing negative times. -/
def cut : ℤ → ℤ
  | .ofNat n => (output l x 0 n).length
  | .negSucc n => -((output l x (Int.negSucc n) (n+1)).length:ℤ)

@[simp] theorem cut_zero : cut l x 0 = 0 := rfl

theorem cut_neg (n : ℕ) :
    cut l x (-n) = -((output l x (-n) n).length:ℤ) := by
  cases n with
  | zero => simp
  | succ n => rfl

theorem cut_next (i : ℤ) :
    cut l x (i+1) = cut l x i + (l (x i)).length := by
  cases i with
  | ofNat n =>
    change ((output l x 0 (n+1)).length:ℤ) = ((output l x 0 n).length:ℤ) + (l (x n)).length
    simp [output_add]
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega, show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega,
      cut_neg, cut_neg, Nat.add_comm n 1, output_add, output_one, List.length_append]
    rw [show -((1+n:ℕ):ℤ)+(1:ℕ) = -(n:ℤ) by omega]
    omega

theorem cut_add (i : ℤ) (n : ℕ) :
    cut l x (i+n) = cut l x i + (output l x i n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, cut_next, ih, output_add, output_one, List.length_append]
    omega

theorem length_lower (hl : ∀ a, l a ≠ []) (i : ℤ) (n : ℕ) :
    n ≤ (output l x i n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [output_add, output_one, List.length_append]
    have := List.length_pos_iff.mpr (hl (x (i+n)))
    omega

def Placed (y : ℤ → Bool) (i : ℤ) (n : ℕ) :=
  segment y (cut l x i) (output l x i n).length = output l x i n

theorem placed_sub {y : ℤ → Bool} {i j : ℤ} {n m : ℕ} (h : Placed l x y i n)
    (hi : i ≤ j) (hj : j + m ≤ i+n) : Placed l x y j m := by
  let a := (j-i).toNat
  have he : i+a = j := by dsimp [a]; omega
  have hn : n = a + (m + (n-a-m)) := by dsimp [a]; omega
  unfold Placed at h ⊢
  rw [hn, output_add, output_add, List.length_append, List.length_append,
    segment_add, ← cut_add, he, segment_add] at h
  have h₁ := congrArg (fun w => (w.drop (output l x i a).length).take (output l x j m).length) h
  simpa [List.drop_append_of_le_length] using h₁

/-- A single sequence contains all the edge words at the specified cuts. -/
theorem glue : ∃ y, ∀ i n, Placed l x y i n := by
  let S := fun n : ℕ => {y | Placed l x y (-(n:ℤ)) (n+n)}
  have hne (n : ℕ) : (S n).Nonempty := by
    obtain ⟨y,hy⟩ := embed_segment (output l x (-n) (n+n)) (cut l x (-n))
    exact ⟨y,hy⟩
  have hmono (n : ℕ) : S (n+1) ⊆ S n := by
    intro y hy
    exact placed_sub l x hy (by omega) (by omega)
  have hclosed (n : ℕ) : IsClosed (S n) := by
    let w := output l x (-n) (n+n)
    let f := fun (y : ℤ → Bool) (i : Fin w.length) => y (cut l x (-n) + i.val)
    have hc : Continuous f := continuous_pi fun i => continuous_apply _
    exact (isClosed_discrete {v : Fin w.length → Bool | List.ofFn v = w}).preimage hc
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hmono hne (hclosed 0).isCompact hclosed
  exact ⟨y, fun i n => placed_sub l x (Set.mem_iInter.mp hy (i.natAbs+n))
    (by omega) (by omega)⟩

def Reads : Prop :=
  ∃ y z b, Fits2 z b y ∧ ∀ i, segment y (cut l x i) (l (x i)).length = l (x i)

theorem reads_iff (hl : ∀ a, l a ≠ []) :
    Reads l x ↔ ∀ i n, Factor (output l x i n) := by
  constructor
  · rintro ⟨y,z,b,hf,hr⟩ i n
    have he : Placed l x y i n := by
      unfold Placed
      induction n with
      | zero => simp [segment]
      | succ n ih =>
        rw [output_add, output_one, List.length_append, segment_add, ← cut_add, ih, hr]
    exact he ▸ (fits2_iff y).mp ⟨z,b,hf⟩ _ _
  intro hw
  obtain ⟨y,hy⟩ := glue l x
  have hf : ∀ i n, Factor (segment y i n) := by
    intro i n
    let m := i.natAbs + n
    have hleft : cut l x (-m) ≤ i := by
      rw [cut_neg]
      have := length_lower l x hl (-m) m
      dsimp [m] at *
      omega
    have hright : i+n ≤ cut l x (-m) + (output l x (-m) (m+m)).length := by
      rw [← cut_add, show -(m:ℤ) + ((m+m:ℕ):ℤ) = (m:ℤ) by omega]
      change i+n ≤ ((output l x 0 m).length:ℤ)
      have := length_lower l x hl 0 m
      dsimp [m] at *
      omega
    apply factorial (segment_infix y hleft hright)
    rw [show segment y (cut l x (-m)) _ = _ from hy (-m) (m+m)]
    exact hw _ _
  obtain ⟨z,b,h⟩ := (fits2_iff y).mpr hf
  exact ⟨y,z,b,h,fun i => by simpa [Placed] using hy i 1⟩

end StrictStability.Track
