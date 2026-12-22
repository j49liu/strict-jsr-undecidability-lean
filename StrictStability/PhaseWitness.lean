module

public import StrictStability.PhaseLimit

/-! At the two witness times the actual second product takes opposite signs. -/

@[expose] public section
namespace StrictStability.Phase
open Paperfolding

theorem Track.read_centered (A : Track) (k : ℕ) (ha : Centered A.phase)
    (s : ℤ) (hs : Sign s) (n : ℕ) (u : ℤ) (hu : u%8 ≠ 0) :
    A.atTime (4^k*n) (2^k*s*u) =
      fold (fun j => A.instruction (k+j) ^^ decide (s = -1)) u := by
  have e : A.atTime (4^k*n) (2^k*s*u) =
      fold (fun j => A.instruction (k+j)) (s*u) := by
    apply extract_fold A.fits (k := k)
    · rw [add_sub_assoc]
      apply Int.dvd_add (ha (k+4))
      refine ⟨A.linear * 2^k * n, ?_⟩
      rw [pow_add]
      push_cast
      rw [show (4:ℤ)^k = (2:ℤ)^k * 2^k by rw [← mul_pow]; rfl]
      ring
    · rcases hs with rfl | rfl <;> omega
  rw [e]
  rcases hs with rfl | rfl
  · simp
  · simp [fold_neg _ hu]

theorem Track.read_centered_pair (A B : Track) (k : ℕ)
    (ha : Centered A.phase) (hb : Centered B.phase) (R T x y : ℕ → ℤ)
    (scale : SignedPair (2^k) R T x y) :
    ∃ (c d : Directive), ∀ n : ℕ, x n%8 ≠ 0 → y n%8 ≠ 0 →
        (A.atTime (4^k*n) (R n) ^^ B.atTime (4^k*n) (T n)) =
          pair c d (x n) (y n) := by
  obtain ⟨u,v,hu,hv,e⟩ := scale
  let c := fun j => A.instruction (k+j) ^^ decide (u = -1)
  let d := fun j => B.instruction (k+j) ^^ decide (v = -1)
  rcases e with e | e
  · refine ⟨c,d,fun n hr hs => ?_⟩
    rw [(e n).1, (e n).2, A.read_centered k ha u hu n _ hr, B.read_centered k hb v hv n _ hs]
    rfl
  · refine ⟨d,c,fun n hr hs => ?_⟩
    rw [(e n).1, (e n).2, A.read_centered k ha u hu n _ hs, B.read_centered k hb v hv n _ hr,
      Bool.xor_comm]
    rfl

namespace Integrated
variable (G : Integrated)

/-- The two actual observations on the U,V tracks change product at every
level k independently of the directives and linear speeds. -/
theorem product_witness {h : ℤ} (hs : Sign h) {A B : Track}
    (ha : Centered A.phase) (hb : Centered B.phase) (k : ℕ) :
    (A.atTime (4^k*7) (G.U h (4^k*7)) ^^ B.atTime (4^k*7) (G.V h (4^k*7))) ≠
    (A.atTime (4^k*39) (G.U h (4^k*39)) ^^ B.atTime (4^k*39) (G.V h (4^k*39))) := by
  obtain ⟨c,d,read⟩ := A.read_centered_pair B k ha hb _ _ _ _ (G.scale_UV h hs k)
  obtain ⟨e,f,o,p,ne⟩ := G.witness (2*k)
  rw [read 7 (by omega) (by omega), read 39 (by omega) (by omega)]
  have cancel (a b x y z w : Bool) (diff : (x ^^ y) ≠ (z ^^ w)) :
      ((a ^^ x) ^^ (b ^^ y)) ≠ ((a ^^ z) ^^ (b ^^ w)) := by
    revert a b x y z w
    decide
  simp [pair, fold, e, f, o, p, show G.E (2*k) 7 % 2 = 0 by omega,
    show G.E (2*k) 39 % 2 = 0 by omega]
  simpa using cancel (c 1) (d 0) _ _ _ _ ne

/-- At one of the two times the second product must fail the test. -/
theorem observed_witness {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    {h : ℤ} (hs : Sign h) {A B : Track}
    (ha : Centered A.phase) (hb : Centered B.phase) (k : ℕ) :
    ∃ n : ℕ, (n = 4^k*7 ∨ n = 4^k*39) ∧
      x n ≠ (A.atTime n (G.U h n) ^^ B.atTime n (G.V h n)) := by
  have w := G.witness (2*k)
  have eq : x ((4^k*7:ℕ) : ℤ) = x ((4^k*39:ℕ) : ℤ) := by
    rw [G.sample hx k 7 (by omega), G.sample hx k 39 (by omega)]
    simp [selected, chi]
  by_contra! bad
  apply G.product_witness hs ha hb k
  rw [← bad _ (.inl rfl), ← bad _ (.inr rfl)]
  exact eq

end Integrated
end StrictStability.Phase
