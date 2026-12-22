module

public import StrictStability.CounterSearch

/-! # A fixed finite control and a fixed finite set of registers

Take one common bound for every register and jump destination in the
finite instruction list. Restriction to that interval commutes with
each instruction, in both directions of the termination proof. -/

@[expose] public section
namespace StrictStability.Queue.Counter
open Nat.Partrec (Code)

def Inside (n : ℕ) (o : Inst) : Prop :=
  o.index < n ∧ o.next < n ∧ o.zero.getD 0 < n

theorem bounded (l : List Inst) : ∃ n : ℕ, 0 < n ∧ ∀ o ∈ l, Inside n o := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons a l ih =>
    obtain ⟨n,hn,hl⟩ := ih
    refine ⟨n + a.index + a.next + a.zero.getD 0,by omega,?_⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | h
    · unfold Inside; omega
    · have := hl o h
      unfold Inside at *
      omega

variable {n : ℕ} [NeZero n]

def shrink (n : ℕ) [NeZero n] (o : Inst) : Op (Fin n) (Fin n) :=
  ⟨Fin.ofNat n o.index,Fin.ofNat n o.next,o.zero.map (Fin.ofNat n)⟩

def restrict (n : ℕ) [NeZero n] (P : Machine) : Program (Fin n) (Fin n) :=
  fun q => (P q.val).map (shrink n)

def cut (n : ℕ) (v : Store) : Fin n → ℕ := fun i => v i.val

def liftState (s : Fin n × (Fin n → ℕ)) : ℕ × (Fin n → ℕ) := (s.1.val,s.2)

theorem index_val {k : ℕ} (h : k < n) : (Fin.ofNat n k).val = k :=
  Nat.mod_eq_of_lt h

theorem commutes {o : Inst} (h : Inside n o) (v : Store) :
    liftState ((shrink n o).advance (cut n v)) =
      ((o.advance v).1,cut n (o.advance v).2) := by
  obtain ⟨i,p,z⟩ := o
  obtain ⟨hi,hp,hz⟩ := h
  change i < n at hi
  change p < n at hp
  apply Prod.ext
  · cases z with
    | none => simp [liftState,shrink,Op.advance,Op.branch,Nat.mod_eq_of_lt hp]
    | some j =>
      change j < n at hz
      simp only [liftState,shrink,Op.advance,Op.branch,Option.map_some,
        Option.getD_some,cut,index_val hi]
      split <;> simp [Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hz]
  · funext j
    have e : j = Fin.ofNat n i ↔ j.val = i := by rw [Fin.ext_iff,index_val hi]
    simp only [liftState,shrink,Op.advance,Op.update,cut,e,Option.isSome_map]

variable {P : Machine} (hp : ∀ q o, P q = some o → Inside n o)
include hp

theorem halt_down {q : ℕ} {v : Store} (h : Halts P q v) (i : Fin n) (e : i.val = q) :
    Halts (restrict n P) i (cut n v) := by
  induction h generalizing i with
  | done a => exact .done (by simp [restrict,e,a])
  | @step q v op a _ ih =>
    have ho : restrict n P i = some (shrink n op) := by simp [restrict,e,a]
    apply Halts.step ho
    have eq := commutes (hp q op a) v
    have hs := congrArg Prod.fst eq
    have hv : ((shrink n op).advance (cut n v)).2 = cut n (op.advance v).2 :=
      congrArg Prod.snd eq
    rw [hv]
    exact ih _ hs

theorem halt_up {i : Fin n} {w : Fin n → ℕ} (h : Halts (restrict n P) i w)
    (v : Store) (e : w = cut n v) : Halts P i.val v := by
  induction h generalizing v with
  | @done i w a => exact .done (by simpa [restrict] using a)
  | @step i w op a _ ih =>
    obtain ⟨o,ho,he⟩ := Option.map_eq_some_iff.mp a
    subst op w
    have eq := commutes (hp _ _ ho) v
    have hs : ((shrink n o).advance (cut n v)).1.val = (o.advance v).1 := congrArg Prod.fst eq
    refine .step ho ?_
    rw [← hs]
    exact ih _ (congrArg Prod.snd eq)

omit hp in
theorem universal : ∃ n : ℕ, ∃ _ : NeZero n, ∃ P : Program (Fin n) (Fin n), ∀ c : Code,
    Halts P 0 (fun i => if i = 0 then Encodable.encode c + 10 else 0) ↔
      StrictStability.Halts c := by
  obtain ⟨l,hl⟩ := program_exists
  obtain ⟨k,hk,hb⟩ := bounded l
  let _ : NeZero k := ⟨hk.ne'⟩
  have h : ∀ q o, machine l q = some o → Inside k o := by
    intro q o ho
    obtain ⟨h₀,rfl⟩ := List.getElem?_eq_some_iff.mp ho
    exact hb _ (List.getElem_mem h₀)
  refine ⟨k,inferInstance,restrict k (machine l),fun c => ?_⟩
  have eq : (fun i : Fin k => if i = 0 then Encodable.encode c + 10 else 0) =
      cut k (unary (Encodable.encode c + 10)) := by
    funext i
    simp only [cut,unary,Fin.ext_iff,Fin.val_zero]
  rw [eq,← hl]
  exact ⟨fun halt => halt_up h halt _ rfl,fun halt => halt_down h halt 0 rfl⟩

end StrictStability.Queue.Counter
