module

public import StrictStability.CounterCompiler
public import StrictStability.Decision

/-! # A single register program for the halting predicate

Register zero holds the input plus ten. Register one increases through
all possible evaluation bounds. The body returns in register two and may
reuse the rest of the store. -/

@[expose] public section
namespace StrictStability.Queue.Counter
open Nat.Partrec (Code)

def machine (l : List Inst) : Machine := fun i => l[i]?

theorem machine_at (l : List Inst) : At (machine l) 0 l := by
  intro i hi
  simp [machine,List.getElem?_eq_getElem hi]

def search (b : Cmd) : List Inst :=
  b.compile 0 b.width ++ [down 2 (b.width+2) (b.width+1),up 1 0]

def TestBody (b : Cmd) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ v : Store, ∃ w, Exec b v w ∧ w 0 = v 0 ∧ w 1 = v 1 ∧ w 2 = f (v 0) (v 1)

variable {b : Cmd} {f : ℕ → ℕ → ℕ}

theorem TestBody.pass (h : TestBody b f) (v : Store) :
    ∃ w, Trace (machine (search b)) 0 v b.width w ∧
      w 0 = v 0 ∧ w 1 = v 1 ∧ w 2 = f (v 0) (v 1) := by
  obtain ⟨w,hw,he⟩ := h v
  exact ⟨w,hw.compiled ((machine_at (search b)).append.1),he⟩

theorem branch_at (b : Cmd) :
    At (machine (search b)) b.width [down 2 (b.width+2) (b.width+1),up 1 0] := by
  simpa using (machine_at (search b)).append.2

theorem search_end (b : Cmd) : machine (search b) (b.width+2) = none := by
  simp [machine,search]

theorem TestBody.halt (h : TestBody b f) (n : ℕ) (v : Store)
    (hf : 0 < f (v 0) (v 1 + n)) : Halts (machine (search b)) 0 v := by
  induction n generalizing v with
  | zero =>
    obtain ⟨w,tr,_,_,e₂⟩ := h.pass v
    apply tr.back
    refine .step (branch_at b).head ?_
    have hw : 0 < w 2 := by rw [e₂]; exact hf
    rw [advance_down hw]
    exact .done (search_end b)
  | succ m ih =>
    obtain ⟨w,tr,e₀,e₁,_⟩ := h.pass v
    apply tr.back
    refine .step (branch_at b).head ?_
    by_cases hw : 0 < w 2
    · rw [advance_down hw]
      exact .done (search_end b)
    have hz : w 2 = 0 := by omega
    rw [advance_zero hz]
    refine .step (branch_at b).tail.head ?_
    rw [advance_up]
    apply ih
    simpa [e₀,e₁,Nat.add_assoc,Nat.add_comm 1 m] using hf

theorem TestBody.necessary (h : TestBody b f) (n : ℕ) (v : Store)
    (hh : Fuel (machine (search b)) 0 v n) : ∃ k, 0 < f (v 0) k := by
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    obtain ⟨w,tr,e₀,_,e₂⟩ := h.pass v
    obtain ⟨k,hk,bound⟩ := tr.forward hh
    by_cases hw : 0 < w 2
    · exact ⟨v 1,e₂ ▸ hw⟩
    have hz : w 2 = 0 := by omega
    obtain ⟨l,hl,next⟩ := bound.next (branch_at b).head (advance_zero hz)
    obtain ⟨m,hm,step⟩ := next.next (branch_at b).tail.head (advance_up _ _ _)
    simpa [e₀] using ih m (by omega) _ step

def trial (x n : ℕ) : ℕ :=
  bif (Code.evaln n (Denumerable.ofNat Code (x-10)) 0).isSome then 1 else 0

theorem trial_body : ∃ b, TestBody b trial := by
  let g (x : List.Vector ℕ 2) := trial (x.get 0) (x.get 1)
  have hg : Primrec g := by
    have hv (i : Fin 2) : Primrec fun x : List.Vector ℕ 2 => x.get i :=
      Primrec.vector_get.comp Primrec.id (Primrec.const i)
    have hc := (Primrec.ofNat Code).comp (Primrec.nat_sub.comp (hv 0) (Primrec.const 10))
    exact (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      (((hv 1).pair hc).pair (Primrec.const 0)))).cond (Primrec.const 1) (Primrec.const 0)
  obtain ⟨b,hb⟩ := computes_primrec (Nat.Primrec'.of_prim hg) Fin.val 2 (fun i => i.isLt)
  refine ⟨b,fun v => ?_⟩
  obtain ⟨w,hw,hg',he⟩ := hb v
  exact ⟨w,hw,he 0 (by decide),he 1 (by decide),by simpa [g,read] using hg'⟩

theorem trial_iff (c : Code) :
    (∃ n, 0 < trial (Encodable.encode c + 10) n) ↔ StrictStability.Halts c := by
  rw [StrictStability.Halts,Part.dom_iff_mem]
  simp only [trial, Nat.add_sub_cancel, Denumerable.ofNat_encode,Code.evaln_complete]
  rw [show (∃ y, ∃ k, y ∈ Code.evaln k c 0) ↔ (∃ k, ∃ y, y ∈ Code.evaln k c 0)
    from exists_comm]
  apply exists_congr
  intro k
  cases Code.evaln k c 0 <;> simp

def unary (x : ℕ) : Store := fun i => if i = 0 then x else 0

theorem program_exists : ∃ l : List Inst, ∀ c : Code,
    Halts (machine l) 0 (unary (Encodable.encode c + 10)) ↔ StrictStability.Halts c := by
  obtain ⟨b,hb⟩ := trial_body
  refine ⟨search b,fun c => (Iff.trans ?_ (trial_iff c))⟩
  constructor
  · intro h
    obtain ⟨n,hn⟩ := fuel_of_halts h
    exact hb.necessary n _ hn
  · rintro ⟨k,hk⟩
    apply hb.halt k
    simpa [unary] using hk

end StrictStability.Queue.Counter
