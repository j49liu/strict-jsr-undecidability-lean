module

public import StrictStability.QueueMarked
public import StrictStability.CounterFinite

/-! # Initializing the fixed universal queue

The waiting symbol is itself a tally of register zero. At the first
one-bit transition replace the leading tally by a delimiter and padding.
The remaining tallies already encode the required input plus ten. -/

@[expose] public section
namespace StrictStability.Queue

namespace Table
variable {D S Γ : Type} (T : Table D S Γ) (q : S) (x y z : Γ)

/-- The two extra labels wait for the bit switch and enter the original
transition table. The state none occurs only before entry. -/
def gated : Table (D ⊕ Bool) (Option S) Γ where
  source := Sum.elim (fun a => some (T.source a)) (fun _ => none)
  target := Sum.elim (fun a => some (T.target a)) (fun b => if b then some q else none)
  input := Sum.elim T.input (fun _ => x)
  output := Sum.elim T.output (fun b => if b then (y,z) else (x,x))

def required : D ⊕ Bool → Bool := Sum.elim (fun _ => true) id

theorem gated_dummy : (T.gated q x y z).Dummy required (.inr false) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  rintro (a | b) h
  · contradiction
  · exact congrArg Sum.inr h

theorem gated_ready : (T.gated q x y z).Ready (initialTicks (.inr false)) := ⟨rfl,rfl,rfl⟩

def liftCfg (s : S × List Γ) : Option S × List Γ := (some s.1,s.2)

theorem lift_step {a : D} {u v : S × List Γ} (h : T.Step u a v) :
    (T.gated q x y z).Step (liftCfg u) (.inl a) (liftCfg v) :=
  ⟨congrArg some h.1,congrArg some h.2.1,h.2.2⟩

theorem lower_step {a : D ⊕ Bool} {u : S × List Γ} {w : Option S × List Γ}
    (h : (T.gated q x y z).Step (liftCfg u) a w) :
    ∃ b v, T.Step u b v ∧ w = liftCfg v := by
  rcases a with b | bit
  · refine ⟨b,(T.target b,w.2),⟨Option.some.inj h.1,rfl,h.2.2⟩,Prod.ext h.2.1 rfl⟩
  · have := h.1
    contradiction

theorem gated_continues (N : ℕ) :
    (T.gated q x y z).Continues required (.inr false) N ↔
      T.Forever (q,List.replicate (N+2) x ++ [y,z]) := by
  let U := T.gated q x y z
  let start := U.waiting (.inr false) N
  let after : S × List Γ := (q,List.replicate (N+2) x ++ [y,z])
  have first : U.Step start (.inr true) (liftCfg after) :=
    ⟨rfl,rfl,_,List.replicate_succ,rfl⟩
  constructor
  · rintro ⟨a,c,hc,run⟩
    have he : a 0 = .inr true := by
      obtain ⟨hb,hs⟩ := run 0
      rw [hc] at hs
      cases ha : a 0 with
      | inl d =>
        rw [ha] at hs
        have := hs.1
        contradiction
      | inr b => rw [ha] at hb; exact congrArg Sum.inr hb
    have h₁ := (run 0).2
    rw [hc,he] at h₁
    have init : c 1 = liftCfg after := h₁.unique first
    apply forever_of_progress (fun v => ∃ i, c i = liftCfg v) ⟨1,init⟩
    rintro v ⟨i,hi⟩
    have h := (run i).2
    rw [hi] at h
    obtain ⟨d,w,step,eq⟩ := T.lower_step q x y z h
    exact ⟨d,w,step,i+1,eq⟩
  rintro ⟨a,c,hc,run⟩
  let l : ℕ → D ⊕ Bool
    | 0 => .inr true
    | i+1 => .inl (a (i+1))
  let s : ℕ → Option S × List Γ
    | 0 => start
    | i+1 => liftCfg (c (i+1))
  refine ⟨l,s,rfl,?_⟩
  rintro (_ | i)
  · change required (Sum.inr (α := D) true) = true ∧ U.Step start (.inr true) (liftCfg (c 1))
    rw [hc]
    exact ⟨rfl,first⟩
  · exact ⟨rfl,T.lift_step q x y z (run (i+1) (by omega))⟩

end Table
namespace Counter
variable {n : ℕ} [NeZero n]

def marked (P : Program (Fin n) (Fin n)) :=
  (table P).gated (0,false) (tally 0) stop none

theorem marked_iff (P : Program (Fin n) (Fin n)) (e : ℕ) :
    (∃ a, (marked P).Labeling (Table.initialTicks (.inr false)) a ∧
      Table.BitRule Table.required (e+8) a) ↔
    ¬ Halts P 0 (fun i => if i = 0 then e+10 else 0) := by
  let xs : List (Letter (Fin n)) := List.replicate (e+10) (tally 0) ++ [stop,none]
  have valid : Valid xs := by
    exact ⟨_,1,by simp [List.mem_replicate,stop,tally],rfl⟩
  have cnt : counts xs = fun i => if i = 0 then e+10 else 0 := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [xs,counts,List.count_append,tally,stop]
    · simp [xs,counts,List.count_append,List.count_replicate,tally,stop,hi,Ne.symm hi]
  unfold marked
  rw [Table.Dummy.labeling_iff (Table.gated_dummy _ _ _ _ _) (by omega),Table.gated_continues,
    ← runs_iff_not_halts,← cnt]
  exact ⟨runs_of_forever valid,forever_of_runs valid⟩

end Counter

/-- A fixed finite queue table for every partial recursive code. Only the
time at which the required bit changes depends on the input. -/
theorem universal : ∃ (D S Γ : Type) (_ : Fintype D) (_ : Fintype S) (_ : Fintype Γ)
    (T : Table D S Γ) (d : Initial D) (θ : D → Bool), T.Ready d ∧
    ∀ c : Nat.Partrec.Code,
      (∃ a, T.Labeling d a ∧ ∀ l : ℕ, 1 ≤ l → (θ (a l) = true ↔ Encodable.encode c + 8 ≤ l))
        ↔ ¬ StrictStability.Halts c := by
  classical
  obtain ⟨n,_,P,h⟩ := Counter.universal
  let _ := Fintype.ofFinite (Counter.Label P ⊕ Bool)
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,Counter.marked P,
    Table.initialTicks (.inr false),Table.required,Table.gated_ready _ _ _ _ _,fun c => ?_⟩
  exact (Counter.marked_iff P (Encodable.encode c)).trans (not_congr (h c))

end StrictStability.Queue
