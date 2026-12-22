module

public import StrictStability.FoldingCuts

/-!
# Comparing sums of local terms after cutting

Only the last j starts of a retained block can change a window of j+1
signs. The bounds below allow windows longer than the entire cycle.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Cycle

open Finset Chunk

variable (w : Cycle)

def doubled : Cycle :=
  ofList (insertSigns false w.letters) (by
    have h := w.letters_ne_nil
    cases he : w.letters with
    | nil => contradiction
    | cons _ _ => simp [insertSigns])

@[simp] theorem doubled_letters : w.doubled.letters = insertSigns false w.letters := by
  simp [doubled]

theorem split_block {xs ys : Signs} {a n : ℕ} (h : xs ++ ys = w.block a n) :
    n = xs.length + ys.length ∧ xs = w.block a xs.length ∧
      ys = w.block (a+xs.length) ys.length := by
  have hl : n = xs.length + ys.length := by
    simpa using congrArg List.length h.symm
  rw [hl, block_add] at h
  refine ⟨hl, ?_, ?_⟩
  · simpa using congrArg (List.take xs.length) h
  · simpa using congrArg (List.drop xs.length) h

theorem inside_block {a n i j : ℕ} (h : i+j ≤ n) :
    ((w.block a n).drop i).take j = w.block (a+i) j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc, block_add, block_add w (a+i)]
  simp

def localSum (a n j : ℕ) (g : Signs → ℝ) : ℝ :=
  ∑ i ∈ range n, g (w.block (a+i) (j+1))

def windowSum (j : ℕ) (g : Signs → ℝ) := w.localSum 0 w.len j g

theorem localSum_add (a m n j : ℕ) (g : Signs → ℝ) :
    w.localSum a (m+n) j g = w.localSum a m j g + w.localSum (a+m) n j g := by
  simp only [localSum, sum_range_add, Nat.add_assoc]

theorem localSum_period (a j : ℕ) (g : Signs → ℝ) :
    w.localSum a w.len j g = w.windowSum j g := by
  have he := w.localSum_add 0 a w.len j g
  rw [Nat.add_comm a, localSum_add, Nat.zero_add, Nat.zero_add] at he
  have hp : w.localSum w.len a j g = w.localSum 0 a j g := by
    simp [localSum, block_period]
  unfold windowSum
  linarith only [hp,he]

variable {j : ℕ} {g : Signs → ℝ} {M : ℝ}

theorem localSum_bound (hg : ∀ v : Cycle, ∀ i, |g (v.block i (j+1))| ≤ M) (a n : ℕ) :
    |w.localSum a n j g| ≤ n*M := by
  unfold localSum
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa using (sum_le_sum (s := range n) (fun i _ => hg w (a+i))))

theorem localSum_compare (hM : 0 ≤ M)
    (hg : ∀ v : Cycle, ∀ i, |g (v.block i (j+1))| ≤ M)
    {a : ℕ} {v : Cycle} (h : v.letters = w.block a v.len) :
    |w.localSum a v.len j g - v.windowSum j g| ≤ 2*j*M := by
  let n := v.len-j
  have hi : w.localSum a n j g = v.localSum 0 n j g := by
    apply sum_congr rfl
    intro i hmem
    have he : i+(j+1) ≤ v.len := by
      have := mem_range.mp hmem
      dsimp [n] at this
      omega
    rw [← w.inside_block he, ← v.inside_block he, block_zero, h]
  let k := v.len - n
  have hk : (k : ℝ) ≤ j := by exact_mod_cast (show k ≤ j by dsimp [k,n]; omega)
  have hend : n+k = v.len := by dsimp [k,n]; omega
  unfold windowSum
  conv => lhs; rw [← hend, localSum_add, localSum_add, hi, add_sub_add_left_eq_sub]
  exact (abs_sub _ _).trans (by
    linarith only [w.localSum_bound hg (a+n) k, v.localSum_bound hg (0+n) k,
      mul_le_mul_of_nonneg_right hk hM])

theorem localSum_chunks (hM : 0 ≤ M)
    (hg : ∀ v : Cycle, ∀ i, |g (v.block i (j+1))| ≤ M)
    {a n : ℕ} {cs : List Chunk} (h : text cs = w.block a n) :
    |w.localSum a n j g - ((kept cs).map fun v => v.doubled.windowSum j g).sum| ≤
      (cs.length - ((kept cs).length : ℝ) + (kept cs).length * (2*j)) * M := by
  induction cs generalizing a n with
  | nil =>
    have hn : n = 0 := by simpa using congrArg List.length h.symm
    simp [hn,localSum]
  | cons c cs ih =>
    cases c with
    | discard x =>
      rw [text_discard] at h
      obtain ⟨hn,_,ht⟩ := w.split_block (xs := [x]) (ys := text cs) h
      rw [hn, localSum_add, kept_discard, add_sub_assoc]
      have hb := w.localSum_bound hg a [x].length
      simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_add,Nat.cast_one,one_mul] at hb ht ⊢
      exact (abs_add_le ..).trans (by linarith only [hb, ih ht])
    | keep v =>
      rw [text_keep, ← doubled_letters] at h
      obtain ⟨hn,hv,ht⟩ := w.split_block h
      rw [length_letters] at hn hv ht
      rw [hn, localSum_add, kept_keep, List.map_cons, List.sum_cons, add_sub_add_comm,
        List.length_cons, List.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact (abs_add_le ..).trans (by
        linarith only [w.localSum_compare hM hg hv, ih ht])

theorem Controlled.windowSum_compare {w : Cycle} {a : ℕ} {cs : List Chunk}
    (h : w.Controlled a w.len cs) (hM : 0 ≤ M)
    (hg : ∀ v : Cycle, ∀ i, |g (v.block i (j+1))| ≤ M) :
    |w.windowSum j g - ((kept cs).map fun v => v.doubled.windowSum j g).sum| ≤
      (8+2*(j:ℝ))*w.defects*M := by
  rw [← localSum_period w a]
  apply (w.localSum_chunks hM hg h.expand).trans
  apply mul_le_mul_of_nonneg_right _ hM
  rw [← budget_defects, ← w.budget_period a]
  have h₁ : ((kept cs).length:ℝ) ≤ w.budget a w.len := by exact_mod_cast h.num
  have h₂ : (cs.length:ℝ) ≤ (kept cs).length + 8*(w.budget a w.len:ℝ) := by
    exact_mod_cast h.discard
  linarith only [h₂, mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

end StrictStability.Folding.Cycle
