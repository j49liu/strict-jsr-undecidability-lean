module

public import StrictStability.Recognition

/-! Bounded word search when the alphabet size depends on the input. -/

@[expose] public section

namespace StrictStability
open Primrec

def boundedWords (k : ℕ) (n : ℕ) : List (List ℕ) :=
  n.rec (motive := fun _ => List (List ℕ)) [[]]
    fun _ ws => (List.range k).flatMap fun a => ws.map (List.cons a)

theorem mem_boundedWords (k n : ℕ) (w : List ℕ) :
    w ∈ boundedWords k n ↔ w.length = n ∧ ∀ a ∈ w, a < k := by
  induction n generalizing w with
  | zero => cases w <;> simp [boundedWords]
  | succ n ih =>
    change w ∈ (List.range k).flatMap (fun a => (boundedWords k n).map (List.cons a)) ↔ _
    cases w <;> simp [List.mem_flatMap,ih,and_assoc,and_comm,and_left_comm]

theorem boundedWords_primrec : Primrec₂ boundedWords := by
  refine nat_rec (Primrec.const [[]]) (g := fun k v =>
    (List.range k).flatMap fun a => v.2.map (List.cons a)) ?_
  apply Primrec₂.mk
  apply list_flatMap (list_range.comp fst)
  apply Primrec₂.mk
  apply list_map (snd.comp (snd.comp fst))
  exact (list_cons.comp (snd.comp fst) snd).to₂

/-- The existence of a length with no admissible word is computably
enumerable, including for the empty alphabet. -/
theorem empty_words_re {α : Type} [Primcodable α] {p : α → List ℕ → Prop}
    (hp : PrimrecRel p) {k : α → ℕ} (hk : Primrec k) :
    REPred (fun x => ∃ n : ℕ, ¬ ∃ w : List ℕ, w.length = n ∧ (∀ a ∈ w, a < k x) ∧ p x w) := by
  apply Recursion.re_exists
  have h : PrimrecPred (fun z : α × ℕ => ∃ w ∈ boundedWords (k z.1) z.2, p z.1 w) :=
    hp.swap.exists_mem_list.comp (boundedWords_primrec.comp (hk.comp fst) snd) fst
  exact h.not.of_eq fun z => by simp only [mem_boundedWords,and_assoc]

end StrictStability
