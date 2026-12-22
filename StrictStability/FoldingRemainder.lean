module

public import StrictStability.FoldingWindows

/-!
# The remainder estimate from a local expansion

The local terms may depend on the parameter. This covers both a Taylor
series with the powers included in its terms and telescoping sequences
of successively longer truncations of the local recursion.
-/

@[expose] public section
noncomputable section
namespace StrictStability.Folding

open Chunk Filter Topology

/-- The local remainder proved in FoldingExpansion. For small positive s the tail beyond
degree eight is a series of local terms, uniformly in the cyclic word. -/
def LocalTail (F : ℝ → Cycle → ℝ) : Prop :=
  ∀ s, Small s → ∃ g : ℕ → Signs → ℝ,
    (∀ j, 9 ≤ j → ∀ w : Cycle, ∀ i, |g j (w.block i (j+1))| ≤ 16*(100*s)^j) ∧
    ∀ w : Cycle, HasSum (fun n : ℕ => w.windowSum (n+9) (g (n+9)))
      (F s w - w.taylor8 s)

namespace LocalTail

variable {F : ℝ → Cycle → ℝ} {s : ℝ}

private theorem geometric_term (hs : Small s) (n : ℕ) :
    (8+2*((n+9:ℕ):ℝ)) * (16*(100*s)^(n+9)) ≤
      (416*(100*s)^9)*(1/2:ℝ)^n := by
  have hp := hs.1
  induction n with
  | zero => norm_num; linarith
  | succ n ih =>
    have h : (8+2*((n+1+9:ℕ):ℝ)) * (100*s) ≤ (8+2*((n+9:ℕ):ℝ))*(1/2) := by
      push_cast
      have he : 100*s ≤ 1/4 := by linarith only [hs.2]
      linarith only [he, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n : (0:ℝ) ≤ n),
        (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    rw [pow_succ (1/2:ℝ), ← mul_assoc (416*_ : ℝ), show n+1+9 = n+9+1 by omega, pow_succ (100*s)]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/2))
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 16*(100*s)^(n+9) by positivity)]

theorem geometric_bound (hs : Small s) {f : ℕ → ℝ} {x b : ℝ} (hb : 0 ≤ b)
    (hf : HasSum f x)
    (he : ∀ n, |f n| ≤ (8+2*((n+9:ℕ):ℝ))*b*(16*(100*s)^(n+9))) :
    |x| ≤ 10^21*b*s^9 := by
  have hsum := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (b*(416*(100*s)^9))
  rw [← Real.norm_eq_abs]
  apply (hf.norm_le_of_bounded hsum (fun n => ?_)).trans
  · have hp := hs.1
    norm_num
    linarith only [show 0 ≤ b*s^9 by positivity]
  · rw [Real.norm_eq_abs]
    apply (he n).trans
    linarith only [mul_le_mul_of_nonneg_left (geometric_term hs n) hb]

theorem bound (h : LocalTail F) (w : Cycle) (hs : Small s) :
    |F s w - w.taylor8 s| ≤ 10^21*w.len*s^9 := by
  obtain ⟨g,hg,hh⟩ := h s hs
  apply geometric_bound hs (Nat.cast_nonneg _) (hh w)
  intro n
  have hp := hs.1
  apply (w.localSum_bound (hg (n+9) (by omega)) 0 w.len).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem hasSum_list {f : ℕ → Cycle → ℝ} {G : Cycle → ℝ}
    (hh : ∀ w, HasSum (fun n => f n w) (G w)) (vs : List Cycle) :
    HasSum (fun n => (vs.map (f n)).sum) (vs.map G).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simpa only [List.map_cons, List.sum_cons] using (hh v).add ih

theorem cut_bound (h : LocalTail F) {w : Cycle} {a : ℕ} {cs : List Chunk}
    (hc : w.Controlled a w.len cs) (hs : Small s) :
    |F s w - w.taylor8 s -
      ((kept cs).map fun v => F s v.doubled - v.doubled.taylor8 s).sum| ≤
        10^21*w.defects*s^9 := by
  obtain ⟨g,hg,hh⟩ := h s hs
  have hd := hasSum_list
    (f := fun n v => v.doubled.windowSum (n+9) (g (n+9)))
    (G := fun v => F s v.doubled - v.doubled.taylor8 s)
    (fun v => hh v.doubled) (kept cs)
  apply geometric_bound hs w.defects_nonneg ((hh w).sub hd)
  intro n
  have hp := hs.1
  exact hc.windowSum_compare (by positivity) (hg (n+9) (by omega))

private theorem vanish {C : ℝ} {n : ℕ} (hn : n < 9) (q : ℝ → ℝ)
    (hq : Continuous q) (h : ∀ s, Small s → |q s * s^n| ≤ C*s^9) : q 0 = 0 := by
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), |q s| ≤ C*s^(9-n) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/10^40)] with s hs
    have hh := h s hs
    rw [abs_mul, abs_of_pos (pow_pos hs.1 _)] at hh
    apply le_of_mul_le_mul_right _ (pow_pos hs.1 n)
    rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hn.le]
  have h₁ : Tendsto (fun s => |q s|) (𝓝[>] (0:ℝ)) (𝓝 |q 0|) :=
    hq.abs.continuousWithinAt
  have h₂ : Tendsto (fun s => C*s^(9-n)) (𝓝[>] (0:ℝ)) (𝓝 (C*0^(9-n))) :=
    (show Continuous (fun s : ℝ => C*s^(9-n)) by fun_prop).continuousWithinAt
  have hl := le_of_tendsto_of_tendsto h₁ h₂ he
  simpa [zero_pow (by omega : 9-n ≠ 0)] using hl

private theorem polynomial_unique {a b c d e C : ℝ}
    (h : ∀ s, Small s → |a*s^4+b*s^5+c*s^6+d*s^7+e*s^8| ≤ C*s^9) :
    ∀ s : ℝ, a*s^4+b*s^5+c*s^6+d*s^7+e*s^8 = 0 := by
  have ha : a = 0 := by
    have hh := vanish (C := C) (by decide : 4 < 9) (fun x => a+b*x+c*x^2+d*x^3+e*x^4)
      (by fun_prop) (by intro s hs; convert h s hs using 2; ring)
    simpa using hh
  subst a
  have hb : b = 0 := by
    have hh := vanish (C := C) (by decide : 5 < 9) (fun x => b+c*x+d*x^2+e*x^3)
      (by fun_prop) (by intro s hs; convert h s hs using 2; ring)
    simpa using hh
  subst b
  have hc : c = 0 := by
    have hh := vanish (C := C) (by decide : 6 < 9) (fun x => c+d*x+e*x^2)
      (by fun_prop) (by intro s hs; convert h s hs using 2; ring)
    simpa using hh
  subst c
  have hd : d = 0 := by
    have hh := vanish (C := C) (by decide : 7 < 9) (fun x => d+e*x)
      (by fun_prop) (by intro s hs; convert h s hs using 2; ring)
    simpa using hh
  subst d
  have he : e = 0 := by
    exact vanish (C := C) (by decide : 8 < 9) (fun _ => e)
      continuous_const (by intro s hs; simpa using h s hs)
  simp [he]

private theorem bound4 (h : LocalTail F) (v : Cycle) (hs : Small s) :
    |F (s^2) v - v.taylor4 (s^2)| ≤
      (10^21*v.len + |v.f 5| + |v.f 6| + |v.f 7| + |v.f 8|) * s^9 := by
  have hp := hs.1
  have step (n : ℕ) (hn : 5 ≤ n) : (s^2)^n ≤ s^9 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hp.le (hs.2.trans (by norm_num)) (by omega)
  have extra (n : ℕ) (hn : 5 ≤ n) : |v.f n * (s^2)^n| ≤ |v.f n| * s^9 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s^2)^n)]
    exact mul_le_mul_of_nonneg_left (step n hn) (abs_nonneg _)
  have ht := (h.bound v hs.sq).trans
    (mul_le_mul_of_nonneg_left (step 9 (by decide)) (by positivity))
  unfold Cycle.taylor8 at ht
  rw [abs_le] at ht ⊢
  have h₅ := abs_le.mp (extra 5 (by decide))
  have h₆ := abs_le.mp (extra 6 (by decide))
  have h₇ := abs_le.mp (extra 7 (by decide))
  have h₈ := abs_le.mp (extra 8 (by decide))
  constructor <;> linarith only [ht, h₅, h₆, h₇, h₈]

variable {f : Identity.Factors}

theorem doubled_potential (f : Identity.Factors) (v : Cycle) (hv : Even v.letters.length)
    (hs : Small s) : f.potential s v.doubled = f.potential (s^2) v := by
  unfold Identity.Factors.potential
  rw [Cycle.doubled_letters, f.fold s hs.1 (hs.2.trans_lt (by norm_num)) _ hv]

/-- The Taylor polynomials agree under the exact folding identity.
Uniqueness needs only one-sided estimates at small positive s. -/
theorem doubled_taylor (h : LocalTail f.potential) (v : Cycle) (hv : Even v.letters.length)
    (s : ℝ) : v.doubled.taylor8 s = v.taylor4 (s^2) := by
  let C := 10^21*v.doubled.len +
    (10^21*v.len + |v.f 5| + |v.f 6| + |v.f 7| + |v.f 8| : ℝ)
  have he (x : ℝ) : v.doubled.taylor8 x - v.taylor4 (x^2) =
      (-4*v.doubled.N 1)*x^4+v.doubled.f 5*x^5+v.doubled.f 6*x^6+v.doubled.f 7*x^7+
        (v.doubled.f 8+4*v.N 1)*x^8 := by
    rw [Cycle.taylor8, Cycle.four, Cycle.four]
    ring
  rw [← sub_eq_zero, he]
  apply polynomial_unique (C := C) _ s
  intro x hx
  rw [← he]
  have hd := h.bound v.doubled hx
  rw [doubled_potential f v hv hx] at hd
  have ht := h.bound4 v hx
  dsimp [C]
  rw [abs_le] at hd ht ⊢
  constructor <;> linarith only [hd,ht]

private theorem sum_get (xs : List Cycle) (g : Cycle → ℝ) :
    ∑ i, g (xs.get i) = (xs.map g).sum := by
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using
    congrArg (fun l => (l.map g).sum) (List.ofFn_get xs)

/-- Both cutting estimates now follow from the analytic local expansion. -/
theorem cutEstimates (h : LocalTail f.potential) : CutEstimates f.potential := by
  refine ⟨f.zero_defect, ?_⟩
  intro w s hs hw
  obtain ⟨a,cs,hc⟩ := w.positive_cut hw
  refine ⟨(kept cs).length, (kept cs).get, ?_, ?_, ?_⟩
  · intro i
    exact (kept_valid hc.valid _ (List.get_mem _ _)).2
  · rw [sum_get (kept cs) (fun v => v.N 1), ← Cycle.budget_defects, ← w.budget_period a]
    exact hc.coarse
  · have he := le_trans (le_abs_self _) (h.cut_bound hc hs)
    have hm : ((kept cs).map fun v => f.potential s v.doubled - v.doubled.taylor8 s) =
        ((kept cs).map fun v => f.potential (s^2) v - v.taylor4 (s^2)) := by
      apply List.map_congr_left
      intro v hv
      have hg := (kept_valid hc.valid v hv).1
      rw [doubled_potential f v hg hs, h.doubled_taylor v hg]
    rw [hm] at he
    rw [sum_get (kept cs) (fun v => f.potential (s^2) v - v.taylor4 (s^2))]
    linarith only [he]

end LocalTail
end StrictStability.Folding
