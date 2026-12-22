module

public import StrictStability.GaloisPolynomial
public import Mathlib.Computability.Primrec.Basic

/-! A signed numerator is represented by a pair of natural numbers.
The common-denominator rules for polynomial evaluation require only
primitive recursive operations on natural numbers. -/

@[expose] public section
noncomputable section

namespace StrictStability.Descent
open Primrec Polynomial

private def Effective (g : ℝ → ℝ) : Prop :=
  ∃ f : ℕ × ℕ → (ℕ × ℕ) × ℕ, Primrec f ∧ ∀ z : ℕ × ℕ, 0 < z.2 →
    0 < (f z).2 ∧ g ((z.1:ℝ) / z.2) = (((f z).1.1:ℝ) - (f z).1.2) / (f z).2

private theorem Effective.rat (r : ℚ) : Effective (fun _ => (r:ℝ)) := by
  refine ⟨_,Primrec.const ((r.num.toNat,(-r.num).toNat),r.den),fun _ _ => ⟨r.den_pos,?_⟩⟩
  dsimp only
  rw [Rat.cast_def]
  congr 1
  exact_mod_cast r.num.toNat_sub_toNat_neg.symm

private theorem Effective.input : Effective (fun t => t) := by
  refine ⟨_,((fst.pair (Primrec.const 0)).pair snd),fun z hz => ⟨hz,?_⟩⟩
  simp

private theorem Effective.add {p q : ℝ → ℝ} (hp : Effective p) (hq : Effective q) :
    Effective (fun t => p t + q t) := by
  obtain ⟨f,hf,he⟩ := hp
  obtain ⟨g,hg,hu⟩ := hq
  have hf₁ := fst.comp (fst.comp hf)
  have hf₂ := snd.comp (fst.comp hf)
  have hd := snd.comp hf
  have hg₁ := fst.comp (fst.comp hg)
  have hg₂ := snd.comp (fst.comp hg)
  have hd' := snd.comp hg
  refine ⟨_,((nat_add.comp (nat_mul.comp hf₁ hd') (nat_mul.comp hg₁ hd)).pair
    (nat_add.comp (nat_mul.comp hf₂ hd') (nat_mul.comp hg₂ hd))).pair
      (nat_mul.comp hd hd'),fun z hz => ?_⟩
  obtain ⟨h,hp'⟩ := he z hz
  obtain ⟨h',hq'⟩ := hu z hz
  refine ⟨Nat.mul_pos h h',?_⟩
  dsimp only
  rw [hp',hq']
  push_cast
  field_simp
  ring

private theorem Effective.mul {p q : ℝ → ℝ} (hp : Effective p) (hq : Effective q) :
    Effective (fun t => p t * q t) := by
  obtain ⟨f,hf,he⟩ := hp
  obtain ⟨g,hg,hu⟩ := hq
  have hf₁ := fst.comp (fst.comp hf)
  have hf₂ := snd.comp (fst.comp hf)
  have hg₁ := fst.comp (fst.comp hg)
  have hg₂ := snd.comp (fst.comp hg)
  refine ⟨_,((nat_add.comp (nat_mul.comp hf₁ hg₁) (nat_mul.comp hf₂ hg₂)).pair
    (nat_add.comp (nat_mul.comp hf₁ hg₂) (nat_mul.comp hf₂ hg₁))).pair
      (nat_mul.comp (snd.comp hf) (snd.comp hg)),fun z hz => ?_⟩
  obtain ⟨h,hp'⟩ := he z hz
  obtain ⟨h',hq'⟩ := hu z hz
  refine ⟨Nat.mul_pos h h',?_⟩
  dsimp only
  rw [hp',hq',div_mul_div_comm]
  push_cast
  ring

private theorem Effective.polynomial (p : Polynomial ℚ) :
    Effective (fun t => (p.map (algebraMap ℚ ℝ)).eval t) := by
  induction p using Polynomial.induction_on with
  | C r =>
    simp only [map_C,eval_C]
    exact Effective.rat r
  | add p q hp hq =>
    simp only [Polynomial.map_add,eval_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simpa only [Polynomial.map_mul, map_X, eval_mul, eval_X] using ih.mul Effective.input

/-- Each coordinate can be evaluated exactly by a primitive recursive
map of the numerator and denominator of the parameter. -/
theorem PolyRat.computable {d : Type} {Q : ℝ → Bool → Matrix d d ℝ} (h : PolyRat Q)
    (b : Bool) (i j : d) :
    ∃ f : ℕ × ℕ → (ℕ × ℕ) × ℕ, Primrec f ∧ ∀ z : ℕ × ℕ, 0 < z.2 →
      0 < (f z).2 ∧ Q ((z.1:ℝ) / z.2) b i j =
        (((f z).1.1:ℝ) - (f z).1.2) / (f z).2 := by
  obtain ⟨p,hp⟩ := h b i j
  simp only [hp]
  exact Effective.polynomial p

end StrictStability.Descent
