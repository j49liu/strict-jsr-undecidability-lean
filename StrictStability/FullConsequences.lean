module

public import StrictStability.Reduction

/-! Theorems 1.1 and 1.2 and the consequences in Section 7, with one
choice of the three rational endpoint matrices for each tolerance.
Both branches of every reduction satisfy the stated promise. -/

@[expose] public section
namespace StrictStability

open scoped Matrix.Norms.Operator
open RationalFamily
open Nat.Partrec (Code)

namespace Affine

variable {d : ℕ} {ε δ : ℚ} {X : Data 3 d} {s : ℕ}

/-- A strengthened promise on rational pairs. The bound includes the
empty product. The entry bounds apply separately to both generators. -/
structure PairPromise (ε : ℚ) (A : Fin 2 → Matrix (Fin d) (Fin d) ℝ) : Prop where
  positive : ∀ a i j, 0 < A a i j
  entries : ∀ a i j, (1 - (ε:ℝ)) / d < A a i j ∧ A a i j < (1 + (ε:ℝ)) / d
  bounded : ∀ w, ‖word A w‖ ≤ 3
  schur : AllSchur A
  radius : jsr A ≤ 1

/-- Attainment written without a root. For a nonempty product both sides
are nonnegative, so taking its length-th root is equivalent. -/
def Attains (A : Fin 2 → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ w : List (Fin 2), w ≠ [] ∧
    (spectralRadius ℂ ((word A w).map Complex.ofReal)).toReal = jsr A ^ w.length

theorem PairPromise.boundary [NeZero d] {A : Fin 2 → Matrix (Fin d) (Fin d) ℝ}
    (h : PairPromise ε A) (hu : jsr A = 1) : ¬ Attains A := by
  rintro ⟨w,hw,eq⟩
  obtain ⟨z,hz,hs⟩ := spectrum.exists_nnnorm_eq_spectralRadius ((word A w).map Complex.ofReal)
  rw [hu,one_pow,← hs,ENNReal.coe_toReal,coe_nnnorm] at eq
  exact (h.schur w hw z hz).ne eq

theorem tight_promise [NeZero d] (hc : Controlled δ X) (hδ : δ ≤ 1/2) (he : δ ≤ ε)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : PairPromise ε (family X t) := by
  obtain ⟨entry,le,schur⟩ := hc t ht ht'
  have dl : (δ:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hδ
  have de : (δ:ℝ) ≤ ε := by exact_mod_cast he
  have dp : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have pos (a i j) : 0 < family X t a i j :=
    (div_pos (by linarith : 0 < 1-(δ:ℝ)) dp).trans (entry a i j).1
  have nn (a) : Entrywise (family X t a) := fun i j => (pos a i j).le
  have ratio' (a i j k) : family X t a i k ≤ 3*family X t a j k := by
    apply (entry a i k).2.le.trans
    apply (div_le_div_of_nonneg_right (by linarith : 1+(δ:ℝ) ≤ 3*(1-δ)) dp.le).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (entry a j k).1.le (by norm_num)
  refine ⟨pos,?_,?_,schur,le⟩
  · intro a i j
    exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) dp.le) (entry a i j).1,
      lt_of_lt_of_le (entry a i j).2 (div_le_div_of_nonneg_right (by linarith) dp.le)⟩
  · intro w
    cases w with
    | nil =>
      obtain ⟨i,eq⟩ := (entrywise_word nn []).norm_attained
      rw [eq]
      simp [rowsum,Matrix.one_apply]
    | cons a w =>
      apply (word_bound_of_row_ratio _ nn (by norm_num : (0:ℝ) < 3)
        ratio' (a::w) (by simp)).trans
      simpa using mul_le_mul_of_nonneg_left
        (pow_le_one₀ (jsr_nonneg _) le (n := (a::w).length)) (by norm_num : (0:ℝ) ≤ 3)

/-- The primitive recursive rational table at the parameter coding c. -/
def instanceAt (X : Data 3 d) (s : ℕ) (c : Code) :=
  data X (address s (Encodable.encode c))

theorem instance_primrec (X : Data 3 d) (s : ℕ) : Primrec (instanceAt X s) :=
  (data_primrec X).comp ((address_primrec s).comp Primrec.encode)

def Bounds (ε : ℚ) (X : Data 3 d) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → PairPromise ε (family X t)

theorem Bounds.dyadic (hb : Bounds ε X) (z : Input) : PairPromise ε (decode (data X z)) := by
  rw [data_correct]
  exact hb _ (interval z).1.le (interval z).2

theorem Bounds.controlled (hb : Bounds ε X) : Controlled ε X := by
  intro t ht ht'
  have h := hb t ht ht'
  exact ⟨h.entries,h.radius,h.schur⟩

def CodeCases (ε : ℚ) (X : Data 3 d) (s : ℕ) : Prop :=
  ∀ c : Code, let A := decode (instanceAt X s c)
    PairPromise ε A ∧ (Halts c ↔ jsr A < 1) ∧ (¬ Halts c ↔ jsr A = 1)

theorem code_cases (hb : Bounds ε X) (hs : Simulates X s) : CodeCases ε X s := by
  intro c A
  have pr : PairPromise ε A := hb.dyadic _
  have eq : Halts c ↔ jsr A < 1 := by
    unfold A instanceAt
    rw [data_correct,address_spec]
    exact hs c
  exact ⟨pr,eq,⟨fun h => le_antisymm pr.radius (not_lt.mp (mt eq.mpr h)),
    fun h hc => h.not_lt (eq.mp hc)⟩⟩

/-- On the promise, a recognizer may have arbitrary behavior off the
promise. Hardness reductions always land on the same dyadic line. -/
structure PromiseConclusions (ε : ℚ) (X : Data 3 d) : Prop where
  recognize : REPred (fun y : Data 2 d => jsr (decode y) < 1)
  hard : ∀ q : ℕ → Prop, REPred q → ∃ f : ℕ → Input, Computable f ∧
    ∀ n, let A := decode (data X (f n))
      PairPromise ε A ∧ (q n ↔ jsr A < 1) ∧ (¬ q n ↔ jsr A = 1)
  equalityHard : ∀ q : ℕ → Prop, REPred (fun n => ¬ q n) →
    ∃ f : ℕ → Input, Computable f ∧ ∀ n, let A := decode (data X (f n))
      PairPromise ε A ∧ (q n ↔ jsr A = 1)
  noEqualityRecognizer : ¬ ∃ p : Data 2 d → Prop, REPred p ∧
    ∀ y, PairPromise ε (decode y) → (p y ↔ jsr (decode y) = 1)
  undecidable : ¬ ∃ p : Data 2 d → Prop, ComputablePred p ∧
    ∀ y, PairPromise ε (decode y) → (p y ↔ jsr (decode y) < 1)

theorem promise_conclusions [NeZero d] (hb : Bounds ε X) (hs : Simulates X s) :
    PromiseConclusions ε X := by
  have no : ¬ ∃ p : Data 2 d → Prop, REPred p ∧
      ∀ y, PairPromise ε (decode y) → (p y ↔ jsr (decode y) = 1) := by
    rintro ⟨p,hp,eq⟩
    apply equality_not_re hb.controlled hs
    have pre : REPred (fun z => p (data X z)) := by
      unfold REPred at hp ⊢
      exact hp.comp (data_primrec X).to_comp
    apply pre.of_eq
    intro z
    rw [eq _ (hb.dyadic z),data_correct]
  refine ⟨RationalFamily.stability_re,?_,?_,no,?_⟩
  · intro q hq
    obtain ⟨f,hf,eq⟩ := (complete hs).2 q hq
    refine ⟨f,hf,?_⟩
    intro n A
    have pr : PairPromise ε A := hb.dyadic _
    have he : q n ↔ jsr A < 1 := (eq n).trans (stable_iff_data X (f n))
    exact ⟨pr,he,⟨fun h => le_antisymm pr.radius (not_lt.mp (mt he.mpr h)),
      fun h hc => h.not_lt (he.mp hc)⟩⟩
  · intro q hq
    obtain ⟨f,hf,eq⟩ := (equality_complete hb.controlled hs).2 q hq
    exact ⟨f,hf,fun n => ⟨hb.dyadic _,by rw [data_correct]; exact eq n⟩⟩
  · rintro ⟨p,hp,eq⟩
    apply no
    refine ⟨fun y => ¬ p y,hp.not.to_re,fun y h => ?_⟩
    dsimp only
    rw [eq _ h,not_lt]
    exact ⟨fun he => le_antisymm h.radius he,fun he => he.ge⟩


/-- Each periodic product decays exponentially under repetition. The
constants here may depend on the repeated word. -/
theorem periodic_decay [NeZero d] {A : Fin 2 → Matrix (Fin d) (Fin d) ℝ}
    (h : AllSchur A) (w : List (Fin 2)) (hw : w ≠ []) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ n : ℕ, ‖word A w ^ n‖ ≤ C * r^n := by
  let B := fun _ : Unit => word A w
  have eq (v : List Unit) : word B v = word A w ^ v.length := by
    induction v with
    | nil => simp
    | cons i v ih => rw [word_cons,ih,List.length_cons,pow_succ']
  obtain ⟨k,hk,small⟩ := (schur_iff_exists_norm_pow_lt_one _).mp (h w hw)
  have hs : jsr B < 1 := (strict_stability_iff B).mpr
    ⟨k,hk,fun v hv => by rw [eq,hv]; exact small⟩
  obtain ⟨C,r,hC,hr,lt,p⟩ := (strict_stability_iff_exponential B).mp hs
  exact ⟨C,r,hC,hr,lt,fun n => by simpa only [eq,List.length_replicate] using p (List.replicate n ())⟩

/-- All properties of a single line. In the last field only the denominator
function needs to be computable. -/
structure LineConclusions (ε : ℚ) (X : Data 3 d) (s : ℕ) : Prop where
  scale : 0 < s
  simulates : Simulates X s
  controlled : Controlled ε X
  promise : Bounds ε X
  periodic : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ w : List (Fin 2), w ≠ [] →
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ n : ℕ, ‖word (family X t) w ^ n‖ ≤ C * r^n
  boundary : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → jsr (family X t) = 1 → ¬ Attains (family X t)
  nonattainment : ∃ z : Input, jsr (family X (parameter z)) = 1 ∧ ¬ Attains (family X (parameter z))
  translation : Primrec (instanceAt X s)
  codeCases : CodeCases ε X s
  promised : PromiseConclusions ε X
  stableComplete : CEComplete (StableAt X)
  stableUndecidable : ¬ ComputablePred (StableAt X)
  equalityComplete : CoCEComplete (fun z => jsr (family X (parameter z)) = 1)
  equalityNotRE : ¬ REPred (fun z => jsr (family X (parameter z)) = 1)
  equalityUndecidable : ¬ ComputablePred (fun z => jsr (family X (parameter z)) = 1)
  noCutoff : ∀ b : ℕ → ℕ, Computable b → ∃ e : ℕ, let z := address s e
    StableAt X z ∧ ∀ n ≤ b (bits z), 0 < n → 1 ≤ peak (family X (parameter z)) n
  noGap : ∀ p q : ℕ → ℕ, Computable q → (∀ n, 0 < p n) → (∀ n, 0 < q n) →
    ∃ e : ℕ, let z := address s e
      StableAt X z ∧ 1 - jsr (family X (parameter z)) < (p (bits z) : ℝ) / q (bits z)

theorem line_conclusions [NeZero d] (he : 0 < ε) (he' : ε < 1)
    (hb : Bounds ε X) (hs : Simulates X s) (pos : 0 < s) : LineConclusions ε X s := by
  have hc := hb.controlled
  have ne := equality_not_re hc hs
  refine ⟨pos,hs,hc,hb,fun t ht ht' => periodic_decay (hb t ht ht').schur,
    fun t ht ht' => (hb t ht ht').boundary,?_,instance_primrec X s,code_cases hb hs,
    promise_conclusions hb hs,complete hs,undecidable hs,equality_complete hc hs,ne,
    fun h => ne h.to_re,no_length_by_bits hs,no_gap_by_bits hc he' he hs⟩
  obtain ⟨c,inf⟩ := Simulation.nonhalting
  let z := address s (Encodable.encode c)
  have eq : jsr (family X (parameter z)) = 1 := by
    rw [← data_correct]
    exact (code_cases hb hs c).2.2.mp inf
  exact ⟨z,eq,(hb _ (interval z).1.le (interval z).2).boundary eq⟩

end Affine

/-- For every requested tolerance the final field keeps the same rational
line for all reductions, product estimates and finite-test obstructions. -/
structure AllConclusions : Prop where
  main : MainReduction
  fixed : Affine.FixedLine
  lines : ∀ ε : ℚ, 0 < ε → ε < 1 → ∃ d : ℕ, 0 < d ∧
    ∃ (X : Data 3 d) (s : ℕ), Affine.LineConclusions ε X s

theorem all_of_realization (h : Affine.Realization) : AllConclusions := by
  refine ⟨Affine.main_of_realization h,Affine.fixedLine_of_realization h,?_⟩
  intro ε he he'
  let δ := min ε (1/2)
  have small : δ ≤ 1/2 := min_le_right _ _
  have le : δ ≤ ε := min_le_left _ _
  obtain ⟨n,hn,X,hX,s,hs,sim⟩ := h δ (lt_min he (by norm_num)) (lt_of_le_of_lt le he')
  let _ : NeZero n := ⟨hn.ne'⟩
  exact ⟨n,hn,X,s,Affine.line_conclusions he he' (Affine.tight_promise hX small le) sim hs⟩

end StrictStability
