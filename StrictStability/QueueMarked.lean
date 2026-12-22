module

public import StrictStability.Queue

/-! # Supplying a unary input to a fixed queue

At step N the required bit changes. The dummy transition before the
switch and the first transition after it have the same state and front
symbol. Determinism of the unmarked transition table is therefore an
inappropriate hypothesis. Only the zero-bit transition must be unique.
-/

@[expose] public section
namespace StrictStability.Queue.Table
variable {D S Γ : Type*} (T : Table D S Γ) (θ : D → Bool) (tick : D)

/-- The zero-bit transition copies the front dummy and writes one more. -/
structure Dummy : Prop where
  bit : θ tick = false
  stay : T.target tick = T.source tick
  write : T.output tick = (T.input tick,T.input tick)
  unique : ∀ a, θ a = false → a = tick

def initialTicks : Initial D := ⟨tick,tick,tick,tick⟩

def waiting (n : ℕ) : S × List Γ :=
  (T.source tick, List.replicate (n+3) (T.input tick))

/-- Only the transitions requiring bit one remain after the switch.
The continuation is indexed from zero. -/
def Continues (N : ℕ) : Prop :=
  ∃ (a : ℕ → D) (c : ℕ → S × List Γ), c 0 = T.waiting tick N ∧
    ∀ j, θ (a j) = true ∧ T.Step (c j) (a j) (c (j+1))

def BitRule (N : ℕ) (a : ℕ → D) : Prop :=
  ∀ n, 1 ≤ n → (θ (a n) = true ↔ N ≤ n)

variable {T θ tick} {N : ℕ}

theorem Dummy.step (h : T.Dummy θ tick) (n : ℕ) :
    T.Step (T.waiting tick n) tick (T.waiting tick (n+1)) := by
  refine ⟨rfl,h.stay.symm,List.replicate (n+2) (T.input tick),?_,?_⟩
  · exact List.replicate_succ
  · rw [h.write]
    change List.replicate (n+2+2) (T.input tick) = _
    rw [List.replicate_add]
    rfl

theorem Step.unique {a : D} {x y z : S × List Γ}
    (hy : T.Step x a y) (hz : T.Step x a z) : y = z := by
  obtain ⟨_,sy,u,hu,ey⟩ := hy
  obtain ⟨_,sz,v,hv,ez⟩ := hz
  have he := (List.cons.inj (hu.symm.trans hv)).2
  exact Prod.ext (sy.trans sz.symm) (by rw [ey,ez,he])

theorem Dummy.prefix (h : T.Dummy θ tick) {a : ℕ → D} {c : ℕ → S × List Γ}
    (ha : BitRule θ N a) (hc : c 1 = T.start (initialTicks tick)) (hr : T.Executes a c)
    (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ N) : c n = T.waiting tick n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      exact hc
    have he := hr n (by omega)
    have hf : θ (a n) = false := Bool.eq_false_iff.mpr (mt (ha n (by omega)).mp (by omega))
    rw [ih (by omega) (by omega),h.unique _ hf] at he
    exact he.unique (h.step n)

/-- The initial four labels and all subsequent depth constraints hold
exactly when a bit-one run is possible from N+3 dummy symbols. -/
theorem Dummy.labeling_iff (h : T.Dummy θ tick) (hn : 4 < N) :
    (∃ a, T.Labeling (initialTicks tick) a ∧ BitRule θ N a) ↔ T.Continues θ tick N := by
  constructor
  · rintro ⟨a,lab,ha⟩
    obtain ⟨c,hc,hr⟩ := lab.runs
    refine ⟨fun j => a (N+j),fun j => c (N+j),h.prefix ha hc hr N (by omega) (Nat.le_refl _),?_⟩
    intro j
    exact ⟨(ha _ (by omega)).mpr (by omega),hr (N+j) (by omega)⟩
  rintro ⟨a,c,hc,hr⟩
  let b (n : ℕ) := if n < N then tick else a (n-N)
  let y (n : ℕ) := if n < N then T.waiting tick n else c (n-N)
  have hy (n : ℕ) (h' : n ≤ N) : y n = T.waiting tick n := by
    rcases (show n = N ∨ n < N by omega) with he | he
    · subst n
      simp [y,hc]
    · exact ite_eq_left he
  have ex : T.Executes b y := by
    intro n _
    by_cases h' : n < N
    · rw [hy _ (show n ≤ N by omega),hy _ h',show b n = tick from ite_eq_left h']
      exact h.step n
    · simp only [y,b,ite_eq_right h',ite_eq_right (show ¬ n+1 < N by omega),
        show n+1-N = n-N+1 by omega]
      exact (hr (n-N)).2
  have len : (y 1).2.length = 4 := by rw [hy _ (by omega)]; simp [waiting]
  refine ⟨b,⟨ite_eq_left (show 1 < N by omega),ite_eq_left (show 2 < N by omega),
    ite_eq_left (show 3 < N by omega),ite_eq_left hn,ex.horizontal,ex.children len⟩,?_⟩
  intro n _
  by_cases h' : n < N
  · simp [b,h',h.bit,show ¬ N ≤ n by omega]
  · simp [b,h',(hr _).1,show N ≤ n by omega]

end StrictStability.Queue.Table
