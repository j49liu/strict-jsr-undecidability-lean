module

public import StrictStability.GraphInput
public import StrictStability.FactorPrimrec
public import StrictStability.Main

/-! # Effective reduction on graphs of variable size

Failure of admissibility has a finite witness length. A single program
searches for this length in the input table. We translate the program
into a rational pair on the fixed line. -/

@[expose] public section
namespace StrictStability.Graph.Input
open Primrec
open Nat.Partrec (Code)

theorem connected_primrec : PrimrecRel connected := by
  let edge (i : ℕ) (x : Table × List ℕ) := x.1.1.getD (x.2.getD i 0) (0,0)
  have he : Primrec₂ edge :=
    ((list_getD (0,0)).comp (fst.comp (fst.comp snd))
      ((list_getD 0).comp (snd.comp snd) fst)).to₂
  have h : PrimrecRel (fun i (x : Table × List ℕ) => (edge i x).2 = (edge (i+1) x).1) :=
    Primrec.eq.comp (snd.comp (he.comp fst snd))
      (fst.comp (he.comp (nat_add.comp fst (const 1)) snd))
  exact (h.forall_mem_list.comp
    (list_range.comp (nat_sub.comp (list_length.comp snd) (const 1))) Primrec.id).of_eq
      fun x => by simp [connected,edge]

theorem test_primrec : PrimrecRel test := by
  have ht : PrimrecRel (fun t : TrackTable => fun w : List ℕ =>
      Paperfolding.Factor (w.flatMap fun j => t.getD j [])) := by
    apply Paperfolding.factor_primrec.comp
    exact list_flatMap snd (((list_getD []).comp (fst.comp fst) snd).to₂)
  exact PrimrecPred.and connected_primrec (ht.forall_mem_list.comp (snd.comp fst) snd)

def Blocks (g : Table) : Prop :=
  ∃ n : ℕ, ¬ ∃ w : List ℕ, w.length = n ∧ (∀ a ∈ w, a < g.1.length) ∧ test g w

theorem blocks_re : REPred Blocks :=
  empty_words_re test_primrec (list_length.comp fst)

theorem blocks_iff (g : Table) (hv : Valid g) : Blocks g ↔ ¬Accepts g := by
  rw [accepts_iff _ hv,not_forall]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem blocks_reduction :
    ∃ p : Table → Code, Primrec p ∧ ∀ g, Blocks g ↔ Halts (p g) := by
  let unpack (n : ℕ) := (Encodable.decode (α := Table) n).getD ([],[])
  have hu : Primrec unpack := option_getD.comp Primrec.decode (const _)
  have hp : REPred (fun n => Blocks (unpack n)) := Partrec.comp blocks_re hu.to_comp
  unfold REPred at hp
  have h := hp.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨fun x => Code.comp c (Code.const (Encodable.encode x)),
    Code.primrec₂_comp.comp (const _) (Code.primrec_const.comp Primrec.encode),fun x => ?_⟩
  unfold Halts
  rw [Code.eval]
  change Blocks x ↔ ((Code.const (Encodable.encode x)).eval 0 >>= c.eval).Dom
  rw [Code.eval_const,hc]
  simp [Part.bind_eq_bind,Part.assert,Part.map,unpack]

/-- The whole table varies, including all endpoints, track words and
finite sizes. Even the output dimension can be kept fixed. -/
theorem compile :
    ∃ d : ℕ, 0 < d ∧ ∃ f : Table → RationalFamily.Data 2 d, Primrec f ∧
      ∀ g, Valid g → let A := RationalFamily.decode (f g)
                    Affine.PairPromise (1/2) A ∧
                    (jsr A = 1 ↔ Accepts g) ∧ (jsr A < 1 ↔ ¬Accepts g) := by
  obtain ⟨p,hp,he⟩ := blocks_reduction
  obtain ⟨d,hd,X,s,hx⟩ := all_conclusions.lines (1/2) (by norm_num) (by norm_num)
  refine ⟨d,hd,fun g => Affine.instanceAt X s (p g),hx.translation.comp hp,?_⟩
  intro g hv
  obtain ⟨ha,hb,hc⟩ := hx.codeCases (p g)
  have hh := (he g).symm.trans (blocks_iff g hv)
  exact ⟨ha,hc.symm.trans ((not_congr hh).trans not_not),hb.symm.trans hh⟩

end StrictStability.Graph.Input
