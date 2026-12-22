module

public import StrictStability.PhaseWitness

/-! Product prescriptions for the target directives. -/

@[expose] public section
namespace StrictStability.Phase
open Paperfolding

theorem SignedPair.read_odd {k : ℕ} {R T x y : ℕ → ℤ}
    (scale : SignedPair (2^k) R T x y) :
    ∃ e : Bool, ∀ A B : Track, Centered A.phase → Centered B.phase →
      ∀ n : ℕ, x n%2 ≠ 0 → y n%2 ≠ 0 →
        (A.atTime (4^k*n) (R n) ^^ B.atTime (4^k*n) (T n)) =
          ((A.instruction k ^^ B.instruction k) ^^ e ^^ (chi (x n) ^^ chi (y n))) := by
  obtain ⟨u,v,hu,hv,eq⟩ := scale
  refine ⟨decide (u = -1) ^^ decide (v = -1), ?_⟩
  intro A B ha hb n hx hy
  have mix (a b c d i j : Bool) :
      ((a ^^ c ^^ i) ^^ (b ^^ d ^^ j)) = ((a ^^ b) ^^ (c ^^ d) ^^ (i ^^ j)) := by
    revert a b c d i j
    decide
  rcases eq with eq | eq
  · rw [(eq n).1, (eq n).2, A.read_centered k ha u hu n _ (by omega),
      B.read_centered k hb v hv n _ (by omega)]
    simp only [fold, ite_eq_left hx, ite_eq_left hy, Nat.add_zero]
    exact mix _ _ _ _ _ _
  · rw [(eq n).1, (eq n).2, A.read_centered k ha u hu n _ (by omega),
      B.read_centered k hb v hv n _ (by omega)]
    simp only [fold, ite_eq_left hx, ite_eq_left hy, Nat.add_zero]
    rw [mix, Bool.xor_comm (chi (y n))]

namespace Integrated
variable (G : Integrated)

theorem odd_character (k n : ℕ) (hn : n%2 = 1) :
    G.S k n%2 ≠ 0 ∧ G.D k n%2 ≠ 0 ∧
    (chi (G.S k n) ^^ chi (G.D k n)) = chi n := by
  have hp := G.parities k n
  unfold S D
  refine ⟨by omega, by omega, ?_⟩
  rw [chi_pair (by omega) (by omega)]
  simp only [chi, decide_eq_decide]
  omega

/-- Each of the two prescribed products is independent of the target tracks. -/
theorem choices {x : ℤ → Bool} {b : Directive} (hx : Fits 0 b x)
    {h : ℤ} (sg : Sign h) (k : ℕ) :
    ∃ a d : Bool, ∀ A B : Track, Centered A.phase → Centered B.phase →
      ∀ u : ℕ, u%2 = 1 →
      ((A.instruction k ^^ B.instruction k) = a →
        x ((4^k*u:ℕ) : ℤ) =
        (A.atTime (4^k*u) (G.R (4^k*u)) ^^ B.atTime (4^k*u) (G.T h (4^k*u)))) ∧
      ((A.instruction k ^^ B.instruction k) = d →
        x ((4^k*(2*u):ℕ) : ℤ) =
        (A.atTime (4^k*(2*u)) (G.U h (4^k*(2*u))) ^^
         B.atTime (4^k*(2*u)) (G.V h (4^k*(2*u))))) := by
  obtain ⟨a,first⟩ := (G.scale_RT h sg k).read_odd
  obtain ⟨d,second⟩ := (G.scale_UV h sg k).read_odd
  refine ⟨b (2*k) ^^ a, b (2*k+1) ^^ decide (G.beta (2*k) = -1) ^^ d, ?_⟩
  intro A B ha hb u hu
  constructor
  · intro eq
    have hp := G.parities (2*k) u
    obtain ⟨hs,hd,hc⟩ := G.odd_character (2*k) u hu
    rw [G.sample hx k u (by omega), first A B ha hb u hs hd, eq, hc]
    simp [selected, hu]
  · intro eq
    have hp := G.parities (2*k) (2*u)
    rw [G.sample hx k (2*u) (by omega),
      second A B ha hb (2*u) (by omega) (by omega), eq, G.character (2*k) u hu]
    have cancel (q r s t : Bool) : (q ^^ t) = (q ^^ r ^^ s ^^ s ^^ (r ^^ t)) := by
      revert q r s t
      decide
    unfold selected
    rw [ite_eq_right (show ¬2*u%2 = 1 by omega), show ((2*u:ℕ):ℤ)/2 = u by omega]
    exact cancel _ _ _ _

end Integrated
end StrictStability.Phase
