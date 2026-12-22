module

public import StrictStability.CodingLoss
public import StrictStability.Spectral

/-! Transfer from the periodic trace identities of the binary decoder
to its exact joint radius and strict spectral inequalities. -/

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator Topology
open Filter
namespace StrictStability.Coding

variable {ι d e : Type} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
variable {A : ι → Matrix d d ℝ} {B : Matrix d d ℝ} {D : Bool → Matrix e e ℝ}
variable {h : ℕ} {C K : ℝ}

/-- Periodic reading after rotating a word to a boundary. The trace of each
power is used to transfer the strict spectral bound on each word. -/
structure ClosedWalk (A : ι → Matrix d d ℝ) (B : Matrix d d ℝ)
    (D : Bool → Matrix e e ℝ) (h : ℕ) : Prop where
  parse : ∀ w : List Bool, w ≠ [] → ∃ v : List (Option ι), cost h v = w.length ∧
    ∀ n : ℕ, 0 < n →
      Matrix.trace (word D w ^ n) = Matrix.trace (word (token A B) v ^ n)
  encode : ∀ v : List ι, v ≠ [] → ∃ w : List Bool, w.length = h * v.length ∧
    Matrix.trace (word D w) = Matrix.trace (word A v)

theorem pow_word (w : List ι) (n : ℕ) :
    word A w ^ n = word A (List.replicate n w).flatten := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', List.replicate_succ, List.flatten_cons, word_append, ih]

theorem pow_nonempty {w : List ι} (hw : w ≠ []) {n : ℕ} (hn : 0 < n) :
    (List.replicate n w).flatten ≠ [] := by
  cases n with
  | zero => contradiction
  | succ n => simp [List.replicate_succ, hw]

theorem counts (w v : List (Option ι)) :
    gaps (w ++ v) = gaps w + gaps v ∧ codes (w ++ v) = codes w + codes v := by
  induction w with
  | nil => simp [gaps, codes]
  | cons a w ih =>
    cases a <;> simp [gaps, codes, ih.1, ih.2, Nat.add_comm, Nat.add_left_comm]

theorem pow_counts (w : List (Option ι)) (n : ℕ) :
    gaps (List.replicate n w).flatten = gaps w * n ∧
    codes (List.replicate n w).flatten = codes w * n := by
  induction n with
  | zero => simp [gaps, codes]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, (counts _ _).1, (counts _ _).2,
      ih.1, ih.2, Nat.mul_succ, Nat.mul_succ]
    omega

theorem covered {v : List (Option ι)} (hv : gaps v = 0) :
    ∃ u : List ι, v = u.map some := by
  induction v with
  | nil => exact ⟨[], rfl⟩
  | cons a v ih =>
    cases a with
    | none => simp [gaps] at hv
    | some a =>
      obtain ⟨u, rfl⟩ := ih hv
      exact ⟨a :: u, rfl⟩

theorem covered_word (u : List ι) : word (token A B) (u.map some) = word A u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons, word_cons, ih]; rfl

variable [Nonempty d] [Nonempty e] [Fintype ι] [Nonempty ι]

omit [Nonempty d] in
theorem jsr_le_of_geometric {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ w, w ≠ [] → ‖word A w‖ ≤ C * r ^ w.length) : jsr A ≤ r := by
  have h (n : ℕ) (hn : 0 < n) : jsr A ^ n ≤ C * r ^ n := by
    obtain ⟨w, rfl, hw⟩ := peak_attained A n
    exact (jsr_pow_le_peak A hn).trans
      (hw.le.trans (hb w (List.length_pos_iff.mp hn)))
  by_cases h0 : r = 0
  · simpa [h0] using h 1 Nat.one_pos
  have hr' := hr.lt_of_ne (Ne.symm h0)
  by_contra! hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max C 1) ((one_lt_div hr').mpr hlt)
  have hn' : 0 < n := Nat.pos_of_ne_zero (by
    intro he
    rw [he, pow_zero] at hn
    exact (not_lt_of_ge (le_max_right C 1)) hn)
  rw [div_pow, lt_div_iff₀ (pow_pos hr' n)] at hn
  exact hn.not_ge ((h n hn').trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hr n)))

omit [Fintype d] [DecidableEq d] [Nonempty d] [Fintype ι] [Nonempty ι] in
theorem token_nonneg (H : Ratio A C) (hb : Entrywise B) :
    ∀ a, Entrywise (token A B a)
  | none => hb
  | some i => H.nonneg i

theorem ClosedWalk.upper (W : ClosedWalk A B D h) (H : Ratio A C) (J : Ratio D K)
    (hb : Entrywise B) {r : ℝ} (hr : 0 ≤ r) (hR : jsr A = r ^ h)
    (hl : ‖B‖ * C ≤ r) : jsr D ≤ r := by
  have hk := zero_le_one.trans J.one_le
  refine jsr_le_of_geometric (C := K * (Fintype.card d * C)) hr ?_
  intro w hw
  obtain ⟨v, hv, ht⟩ := W.parse w hw
  have he := ht 1 Nat.one_pos
  rw [pow_one, pow_one] at he
  refine (J.norm_le_trace w hw).trans ?_
  rw [he, ← hv, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((trace_bound (entrywise_word (token_nonneg H hb) v)).trans
      (mul_le_mul_of_nonneg_left (H.encoded_bound le_rfl hr hR hl v) (by positivity))) hk

theorem ClosedWalk.lower (W : ClosedWalk A B D h) (H : Ratio A C) (J : Ratio D K)
    (hh : 0 < h) : jsr A ≤ jsr D ^ h := by
  have hc := zero_le_one.trans H.one_le
  refine jsr_le_of_geometric (C := C * (Fintype.card e * K))
    (pow_nonneg (jsr_nonneg D) h) ?_
  intro v hv
  obtain ⟨w, hw, ht⟩ := W.encode v hv
  have hw' : w ≠ [] := List.length_pos_iff.mp (hw.symm ▸ Nat.mul_pos hh
    (List.length_pos_iff.mpr hv))
  refine (H.norm_le_trace v hv).trans ?_
  rw [← ht, ← pow_mul, ← hw, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((trace_bound (entrywise_word J.nonneg w)).trans
      (mul_le_mul_of_nonneg_left (J.run w) (by positivity))) hc

theorem ClosedWalk.radius (W : ClosedWalk A B D h) (H : Ratio A C) (J : Ratio D K)
    (hh : 0 < h) (hb : Entrywise B)
    (hl : ‖B‖ * C ≤ jsr A ^ ((h : ℝ)⁻¹)) : jsr D = jsr A ^ ((h : ℝ)⁻¹) := by
  have hr := Real.rpow_nonneg (jsr_nonneg A) ((h : ℝ)⁻¹)
  have he := Real.rpow_inv_natCast_pow (jsr_nonneg A) hh.ne'
  refine le_antisymm (W.upper H J hb hr he.symm hl) ?_
  exact (pow_le_pow_iff_left₀ hr (jsr_nonneg D) hh.ne').mp (he.le.trans (W.lower H J hh))

/-- One uncovered position per period suffices for exponential decay. -/
theorem Ratio.uncovered (H : Ratio A C) (hl : ‖B‖ * C < 1) (hR : jsr A ≤ 1)
    (v : List (Option ι)) (hv : 0 < gaps v) (n : ℕ) :
    ‖word (token A B) v ^ n‖ ≤ C * (‖B‖ * C) ^ n := by
  have hc := zero_le_one.trans H.one_le
  have hq := mul_nonneg (norm_nonneg B) hc
  rw [pow_word]
  refine (H.tokens (B := B) le_rfl _).trans ?_
  rw [(pow_counts _ _).1]
  refine (mul_le_of_le_one_right (mul_nonneg hc (pow_nonneg hq _))
    (pow_le_one₀ (jsr_nonneg A) hR)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hl.le
    (Nat.le_mul_of_pos_left n hv)) hc

theorem Ratio.token_schur (H : Ratio A C) (hl : ‖B‖ * C < 1) (hR : jsr A ≤ 1)
    (hs : ∀ u, u ≠ [] → ∀ z ∈ spectrum ℂ ((word A u).map Complex.ofReal), ‖z‖ < 1)
    (v : List (Option ι)) (hv : v ≠ []) :
    Tendsto (fun n : ℕ => ‖word (token A B) v ^ n‖) atTop (𝓝 0) := by
  by_cases hg : gaps v = 0
  · obtain ⟨u, rfl⟩ := covered hg
    have hu : u ≠ [] := fun he => hv (by rw [he]; rfl)
    simp_rw [covered_word]
    exact (schur_iff_norm_pow_tendsto_zero _).mp (hs _ hu)
  have hq := mul_nonneg (norm_nonneg B) (zero_le_one.trans H.one_le)
  refine squeeze_zero (fun _ => norm_nonneg _) (H.uncovered hl hR v (Nat.pos_of_ne_zero hg)) ?_
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).const_mul C

theorem Ratio.jsr_le_one (H : Ratio A C)
    (hs : ∀ u, u ≠ [] → ∀ z ∈ spectrum ℂ ((word A u).map Complex.ofReal), ‖z‖ < 1) :
    jsr A ≤ 1 := by
  refine jsr_le_one_of_bounded A (C := C) ?_
  rintro (_ | ⟨a, w⟩)
  · simpa using H.one_le
  have hp := entrywise_word H.nonneg (a :: w)
  obtain ⟨i, hi⟩ := hp.norm_attained
  obtain ⟨m, _, hm⟩ :=
    (schur_iff_exists_norm_pow_lt_one _).mp (hs (a :: w) (List.cons_ne_nil _ _))
  by_contra! hg
  have hc := zero_lt_one.trans_le H.one_le
  have hl (j : d) : 1 ≤ rowsum (word A (a :: w)) j := by
    apply le_of_mul_le_mul_left _ hc
    rw [mul_one]
    refine hg.le.trans ?_
    rw [hi, word_cons, rowsum_mul, rowsum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (H.compare a i j k)
      ((entrywise_word H.nonneg w).rowsum_nonneg k)
  have hb := (rowsum_pow hp zero_le_one hl m i).trans ((entrywise_pow hp m).rowsum_le i)
  rw [one_pow] at hb
  exact hm.not_ge hb

theorem ClosedWalk.schur (W : ClosedWalk A B D h) (H : Ratio A C) (J : Ratio D K)
    (hb : Entrywise B) (hl : ‖B‖ * C < 1)
    (hs : ∀ u, u ≠ [] → ∀ z ∈ spectrum ℂ ((word A u).map Complex.ofReal), ‖z‖ < 1)
    (w : List Bool) (hw : w ≠ []) :
    ∀ z ∈ spectrum ℂ ((word D w).map Complex.ofReal), ‖z‖ < 1 := by
  obtain ⟨v, hv, ht⟩ := W.parse w hw
  have hv' : v ≠ [] := by
    intro he
    simp [he, cost, gaps, codes] at hv
    exact (List.length_pos_iff.mpr hw).ne hv
  have hlim : Tendsto (fun n : ℕ =>
      K * (Fintype.card d * ‖word (token A B) v ^ n‖)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((H.token_schur hl (H.jsr_le_one hs) hs v hv').const_mul (Fintype.card d : ℝ)).const_mul K
  obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
  apply (schur_iff_exists_norm_pow_lt_one _).mpr
  refine ⟨n, hn, lt_of_le_of_lt ?_ hlt⟩
  have hu := J.norm_le_trace _ (pow_nonempty hw hn)
  rw [← pow_word, ht n hn] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left
    (trace_bound (entrywise_pow (entrywise_word (token_nonneg H hb) v) n))
    (zero_le_one.trans J.one_le))

end StrictStability.Coding
