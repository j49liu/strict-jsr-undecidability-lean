module

public import StrictStability.Main
public import StrictStability.QueueLemma

/-! # The reductions with the program and input given separately -/

@[expose] public section
namespace StrictStability

open Nat.Partrec (Code)
open Queue.FiniteTables

def specialize (z : Code × ℕ) : Code := Code.comp z.1 (Code.const z.2)

theorem specialize_primrec : Primrec specialize :=
  Code.primrec₂_comp.comp Primrec.fst (Code.primrec_const.comp Primrec.snd)

set_option backward.isDefEq.respectTransparency.types false in
theorem specialize_iff (z : Code × ℕ) : Halts (specialize z) ↔ (z.1.eval z.2).Dom := by
  unfold Halts specialize
  rw [Code.eval]
  change ((Code.const z.2).eval 0 >>= z.1.eval).Dom ↔ _
  rw [Code.eval_const]
  simp [Part.bind_eq_bind]

theorem queue_input :
    ∃ m : ℕ, 0 < m ∧ ∃ f : Code × ℕ → Description m, Primrec f ∧
      ∀ z, WellFormed (f z) ∧ (Solvable (f z) ↔ ¬ (z.1.eval z.2).Dom) := by
  obtain ⟨m,hm,f,hf,he⟩ := Queue.finite_tables
  refine ⟨m,hm,fun z => f (specialize z),hf.comp specialize_primrec,fun z => ?_⟩
  simpa only [specialize_iff] using he (specialize z)

/-- The matrix order and the translation are uniform in both inputs. -/
theorem program_input (ε : ℚ) (he : 0 < ε) (he' : ε < 1) :
    ∃ d : ℕ, 0 < d ∧ ∃ f : Code × ℕ → RationalFamily.Data 2 d, Primrec f ∧
      ∀ z, let A := RationalFamily.decode (f z)
           Affine.PairPromise ε A ∧ ((z.1.eval z.2).Dom ↔ jsr A < 1) ∧
             (¬ (z.1.eval z.2).Dom ↔ jsr A = 1) := by
  obtain ⟨d,hd,X,s,h⟩ := all_conclusions.lines ε he he'
  refine ⟨d,hd,fun z => Affine.instanceAt X s (specialize z),
    h.translation.comp specialize_primrec,fun z => ?_⟩
  simpa only [specialize_iff] using h.codeCases (specialize z)

end StrictStability
