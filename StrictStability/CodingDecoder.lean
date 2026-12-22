module

public import StrictStability.CodingBits

/-! The concrete binary decoder satisfies the two periodic trace identities
for every assignment of matrix weights and every common similarity. -/

@[expose] public section
noncomputable section
namespace StrictStability.Coding

variable {m n : ℕ} {b : ℕ → Bool} {d ι : Type}

def bits (v : List (Fin m)) := (v.map fun i => read (bit i) (m+5)).flatten

theorem bits_length (v : List (Fin m)) : (bits v).length = (m+5) * v.length := by
  induction v with
  | nil => simp [bits]
  | cons i v ih =>
    rw [bits, List.map_cons, List.flatten_cons, List.length_append]
    rw [bits] at ih
    rw [ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
    simp [read]

theorem periodic_extension (w : List Bool) (hw : w ≠ []) :
    ∃ b : ℕ → Bool, read b w.length = w ∧ ∀ k, b (k+w.length) = b k := by
  let b (k : ℕ) := w.get ⟨k % w.length, Nat.mod_lt _ (List.length_pos_iff.mpr hw)⟩
  refine ⟨b, ?_, fun k => by simp [b]⟩
  have he : (fun i : Fin w.length => b i.val) = w.get := by
    funext i
    simp [b, Nat.mod_eq_of_lt i.isLt]
  rw [read, he, List.ofFn_get]

variable [Fintype d] [DecidableEq d]

theorem runs_bits {W : State m → Matrix d d ℝ} {A : Fin m → Matrix d d ℝ}
    {B : Matrix d d ℝ} {x : ℕ → State m} (H : Runs (Match b) (m+5) W x A B)
    (v : List (Fin m)) (k : ℕ)
    (h : read (fun j => b (k+j)) ((m+5)*v.length) = bits v) :
    segment W x k ((m+5)*v.length) = word A v := by
  induction v generalizing k with
  | nil => simp [segment]
  | cons i v ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, read_add, bits,
      List.map_cons, List.flatten_cons] at h
    have h₁ := List.append_inj_left h (by simp [read])
    have h₂ := List.append_inj_right h (by simp [read])
    have hi : Match b k i := fun q hq => congrFun (List.ofFn_injective h₁) ⟨q,hq⟩
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, segment_add, H.complete k i hi,
      word_cons, ih (k+(m+5))]
    simpa only [Nat.add_assoc, bits] using h₂

def binary (F : Fin m → ℕ → Matrix d d ℝ) (B : Matrix d d ℝ) :=
  decoder (step (m+4)) (weight F B)

theorem decoder_closed (F : Fin m → ℕ → Matrix d d ℝ) (B : Matrix d d ℝ) :
    ClosedWalk (letters F) B (binary F B) (m+5) := by
  constructor
  · intro w hw
    obtain ⟨b, he, hb⟩ := periodic_extension w hw
    have hn := List.length_pos_iff.mpr hw
    have hs (k : ℕ) (i : Fin m) (hi : Match b k i) : Match b (k+w.length) i := by
      intro j hj
      rw [show k+w.length+j = k+j+w.length by omega, hb]
      exact hi j hj
    obtain ⟨v,hv,ht⟩ := (runs F B hn hb).period hn (windows_periodic hb _) hs
    refine ⟨v,hv,fun p hp => ?_⟩
    have hh := window_trace hn hb (weight F B) p hp
    rw [he] at hh
    exact hh.trans (ht p)
  intro v hv
  have hn : 0 < (bits v).length := by
    rw [bits_length]
    exact Nat.mul_pos (by omega) (List.length_pos_iff.mpr hv)
  obtain ⟨b, he, hb⟩ := periodic_extension (bits v) (List.length_pos_iff.mp hn)
  refine ⟨bits v, bits_length v, ?_⟩
  have hh := window_trace hn hb (weight F B) 1 Nat.one_pos
  rw [he, pow_one, pow_one] at hh
  have hs := runs_bits (runs F B hn hb) v 0 (by simpa [bits_length] using he)
  simp only [segment, Nat.zero_add, ← bits_length v] at hs
  exact hh.trans (congrArg Matrix.trace hs)

def conjugate (A : ι → Matrix d d ℝ) (U : (Matrix d d ℝ)ˣ) (i : ι) : Matrix d d ℝ :=
  (U : Matrix d d ℝ) * A i * (↑U⁻¹ : Matrix d d ℝ)

theorem conjugate_word (A : ι → Matrix d d ℝ) (U : (Matrix d d ℝ)ˣ) (w : List ι) :
    word (conjugate A U) w = (U : Matrix d d ℝ) * word A w * (↑U⁻¹ : Matrix d d ℝ) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [word_cons, word_cons, ih, conjugate]
    simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem conjugate_trace (A : ι → Matrix d d ℝ) (U : (Matrix d d ℝ)ˣ) (w : List ι)
    (n : ℕ) :
    Matrix.trace (word (conjugate A U) w ^ n) = Matrix.trace (word A w ^ n) := by
  rw [pow_word, pow_word, conjugate_word, Matrix.trace_units_conj]

theorem decoder_conjugate (F : Fin m → ℕ → Matrix d d ℝ) (B : Matrix d d ℝ)
    (U : (Matrix (State m × d) (State m × d) ℝ)ˣ) :
    ClosedWalk (letters F) B (conjugate (binary F B) U) (m+5) := by
  have H := decoder_closed F B
  constructor
  · intro w hw
    obtain ⟨v, hv, ht⟩ := H.parse w hw
    exact ⟨v, hv, fun p hp => (conjugate_trace _ U w p).trans (ht p hp)⟩
  intro v hv
  obtain ⟨w, hw, ht⟩ := H.encode v hv
  exact ⟨w,hw,by rw [conjugate_word, Matrix.trace_units_conj, ht]⟩

end StrictStability.Coding
