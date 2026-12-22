module

public import StrictStability.SimExtract

/-! Constructing all target tracks from a marked queue labeling. -/

@[expose] public section
noncomputable section
namespace StrictStability.Simulation
open Phase Paperfolding Queue

variable {D S Γ : Type} {T : Table D S Γ} {d : Initial D} {θ : D → Bool} {N : ℕ}
  {F : Target D → Phase.Track} {x : ℤ → Bool} {b : Directive} {h : ℤ} {G : Integrated}
  {a : ℕ → D}

open Classical in
def sequence (b : Directive) (z : ℤ) :=
  decide (∃ (k : ℕ) (t : ℤ), z = 2^k*t ∧ t%2 ≠ 0 ∧ (b k ^^ chi t) = true)

theorem sequence_fits (b : Directive) : Fits 0 b (sequence b) := by
  classical
  intro i k t he ht
  rw [zero_add] at he
  apply Bool.eq_iff_iff.mpr
  unfold sequence
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨l,s,hs,ho,f⟩
    obtain ⟨rfl,rfl⟩ := unique_depth ht ho (he.symm.trans hs)
    exact f
  · exact fun f => ⟨k,t,he,ht,f⟩

open Classical in
def code (v : D) : Row D
  | none => false
  | some i => decide (v = i)

theorem code_reads (v : D) : Reads (code v) v := by
  intro i
  simp [code]

def instructions (a : ℕ → D) (A B : Directive) : Target D → Directive
  | .inl (false,_,i) => fun k => code (a k) i
  | .inl (true,_,i) => fun k => code (a k) i ^^ A k
  | .inr false => fun _ => false
  | .inr true => B

def realize (a : ℕ → D) (A B : Directive) (t : Target D) : Phase.Track :=
  let c := instructions a A B t
  ⟨ofInt 0,c,sequence c,speed t,ofInt_iff.mpr (sequence_fits c)⟩

theorem realize_valid (a : ℕ → D) (A B : Directive) : Valid (realize a A B) :=
  fun _ => ⟨rfl,fun _ => dvd_zero _⟩

theorem realize_carries (a : ℕ → D) (A B : Directive) : Carries (realize a A B) a := by
  intro k t
  cases t
  · exact ⟨fun _ => rfl,code_reads _⟩
  · exact ⟨fun _ => rfl,(reads_twist (code (a k)) (a k) (A k)).mpr (code_reads _)⟩

theorem required_of_labeling (hx : Fits 0 b x) (ha : T.Labeling d a)
    (k u : ℕ) (hu : u%2 = 1) :
    Required T d (window x (4^k*u)) (a k) := by
  have eq (l : ℕ) (hl : l ≤ 5) (hd : HasDepth (window x (4^k*u)) (2*l)) : k = l := by
    have e := (even_depth k u hu).unique ((depth_iff hx _ (by omega)).mp hd)
    omega
  refine ⟨fun p => ?_,fun p => ?_,fun p => ?_,fun p => ?_,fun p => ?_⟩
  · rw [eq 1 (by decide) p]; exact ha.first
  · rw [eq 2 (by decide) p]; exact ha.second
  · rw [eq 3 (by decide) p]; exact ha.third
  · rw [eq 4 (by decide) p]; exact ha.fourth
  · rw [eq 5 (by decide) p,← ha.fourth]; exact ha.horizontal 4 (by decide)

theorem uniform_skip {Y Z : ArraySign D} {m : Bool} {v : D} (hy : Uniform Y v) :
    Inspect T θ m Y Z := by
  intro p ma
  exfalso
  apply active_of_matches ma
  intro i _ _
  unfold ref
  rw [hy.1,hy.1 ⟨i.toNat%32,_⟩]

theorem inspect_odd (hn : 1 ≤ N) (sg : Sign h) (ha : T.Labeling d a)
    (bit : ∀ l : ℕ, 1 ≤ l → (θ (a l) = true ↔ N ≤ l))
    (A B : Directive) (k u : ℕ) (hu : u%2 = 1) (t : Bool) :
    let n := sampleTime k u
    let v := observed (realize a A B) G h n
    Inspect T θ (marked N n) (array v t) (array v (!t)) := by
  intro n v p ma
  let F := realize a A B
  have hv := realize_valid a A B
  have hc := realize_carries a A B
  let z := base G h n t
  let X := F (.inl (t,0,none))
  have hx := (hv (.inl (t,0,none))).2.fits X.fits
  have eq (c : Fin 32) : array v t c none = rows X.word z n c.val := by
    dsimp only [v]
    rw [observed_eq hv]
    cases t <;> rfl
  have mx := (matches_iff eq p).mp ma
  have active := active_of_matches mx
  have hd := (rows_active hx z k u hu).mp active
  have parent := other_depth G sg k u hu t hd
  let j := 2*(k+1)+3
  have each (l : ℕ) (hl : l ≤ 2) : AtLabel (array v t) p l (a (j+l)) := by
    intro i hi
    exact reads_at hv hc G h n t i _
      ((rows_decode hx hu active).2 p mx i.val l hl hi)
  refine ⟨a (k+1),a j,a (j+1),a (j+2),
    reads_at hv hc G h n (!t) 0 _ (parent_depth parent _),
    each 0 (by decide),each 1 (by decide),each 2 (by decide),
    ⟨ha.horizontal j (by unfold j; omega),ha.horizontal (j+1) (by omega),ha.children (k+1) (by omega)⟩,
    ?_⟩
  exact ((bit_iff N hn a θ).mpr bit k u hu).trans decide_eq_true_iff.symm

/-- The target directives work at every positive time, including all
noncanonical samples of odd source depth. -/
theorem produce (hn : 1 ≤ N) (hx : Fits 0 b x) (G : Integrated) (sg : Sign h)
    (sol : Solution T d θ N) :
    ∃ F : Target D → Phase.Track, Valid F ∧ Positive T d θ N x F G h := by
  obtain ⟨a,ha,bit⟩ := sol
  choose A B products using G.choices hx sg
  let F := realize a A B
  have hv := realize_valid a A B
  have hc := realize_carries a A B
  refine ⟨F,hv,?_⟩
  intro n pos
  obtain ⟨k,u,hu,eq⟩ := classify n pos
  rcases eq with rfl | rfl
  · have uni (t : Bool) := (even_read hv G sg k u hu t (a k)).mpr (hc k t)
    refine ⟨fun c i => Or.inl ?_, fun _ =>
      ⟨a k, required_of_labeling hx ha k u hu,uni⟩, fun t => uniform_skip (uni t)⟩
    rw [show window x (4^k*u) 0 = x ((4^k*u:ℕ):ℤ) by simp [window]]
    have r := products k (F (.inl (false,c,i))) (F (.inl (true,c,i)))
      (hv _).2 (hv _).2 u hu
    apply r.1
    change (code (a k) i ^^ (code (a k) i ^^ A k)) = A k
    cases code (a k) i <;> simp
  · have aux_eq : window x (sampleTime k u) 0 =
        aux (observed F G h (sampleTime k u)) := by
      rw [show window x (sampleTime k u) 0 = x (sampleTime k u) by simp [window]]
      have r := products k (F (.inr false)) (F (.inr true)) (hv _).2 (hv _).2 u hu
      apply r.2
      exact Bool.false_xor _
    exact ⟨fun _ _ => Or.inr aux_eq,fun ne => (ne aux_eq).elim,
      fun t => inspect_odd hn sg ha bit A B k u hu t⟩

end StrictStability.Simulation
