module

public import StrictStability.RationalFolding
public import StrictStability.FoldingRows
public import StrictStability.Sliding

/-! # The positive rational paperfolding family

Rescale the polynomial argument once by a small positive rational.
The same change of basis and the same polynomials then work on (0,1].
-/

@[expose] public section
noncomputable section
namespace StrictStability.Descent
open Coding Folding Polynomial
open scoped Matrix.Norms.Operator

variable {d : Type} [Fintype d] [DecidableEq d] {Q : ℝ → Bool → Matrix d d ℝ}

omit [Fintype d] [DecidableEq d] in
theorem PolyRat.rescale (hp : PolyRat Q) (q : ℚ) :
    PolyRat (fun t => Q (q*t)) := by
  intro b j k
  obtain ⟨p,h⟩ := hp b j k
  exact ⟨p.comp (C q * X),fun t => by simp [h,map_comp,eval_comp]⟩

theorem PolyRat.positive_basis (hp : PolyRat Q) (i : d) :
    PolyRat (fun t => Coding.conjugate (Q t) (basis i)) := by
  intro b j k
  choose p he using hp b
  choose a ha using (rational_basis i).1
  choose c hc using (rational_basis i).2
  refine ⟨∑ l, (∑ r, C (a j r) * p r l) * C (c l k),fun x => ?_⟩
  simp only [Coding.conjugate,Matrix.mul_apply,ha,hc,he]
  simp

theorem positive_near (hp : PolyRat Q) (i : d) (hz : ∀ b, Q 0 b = Matrix.single i i 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → ∀ b j k,
      0 < conjugate (Q t) (basis i) b j k := by
  let _ : Nonempty d := ⟨i⟩
  obtain ⟨M,δ,hm,hδ,hl⟩ := (hp.conjugate i).linear_bound
  let z : ℝ := 1 / Fintype.card d
  have hzp : 0 < z := by unfold z; positivity
  refine ⟨min δ (z / M),by positivity,fun t ht ht' b j k => ?_⟩
  rw [lt_min_iff] at ht'
  have h := (abs_le.mp (hl t ht ht'.1 b j k)).1
  have he : conjugate (Q 0) (basis i) b j k = z := by
    simp only [conjugate,hz,single_scale,uniform,filler,Matrix.of_apply,z]
    ring
  rw [he] at h
  linarith [(lt_div_iff₀ hm).mp ht'.2]

theorem detect_conjugate (i : d) {A : Bool → Matrix d d ℝ}
    (h : Detects A Paperfolding.Factor) :
    Detects (conjugate A (basis i)) Paperfolding.Factor := by
  apply pullback_detection (basis i)⁻¹
  have he : conjugate (conjugate A (basis i)) (basis i)⁻¹ = A := by
    funext b
    simp only [conjugate,inv_inv,← mul_assoc,Units.inv_mul,one_mul]
    rw [mul_assoc,Units.inv_mul,mul_one]
  rwa [he]

/-- A single similarity and a single positive rational rescaling suffice
for all rational parameters between zero and one. -/
theorem positive_family (hp : PolyRat Q) (i : d) (hz : ∀ b, Q 0 b = Matrix.single i i 1)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℚ, 0 < (x:ℝ) → (x:ℝ) < δ →
      Detects (Q x) Paperfolding.Factor) :
    ∃ V : ℝ → Bool → Matrix d d ℝ, PolyRat V ∧ (∀ b, V 0 b = Matrix.single i i 1) ∧
      ∀ x : ℚ, 0 < x → x ≤ 1 →
        (∀ b j k, 0 < conjugate (V x) (basis i) b j k) ∧
        Detects (conjugate (V x) (basis i)) Paperfolding.Factor := by
  obtain ⟨δ,hδ,hd⟩ := h
  obtain ⟨η,hη,he⟩ := positive_near hp i hz
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hδ hη)
  refine ⟨fun t => Q (q*t),hp.rescale q,by simpa using hz,fun x hx hx' => ?_⟩
  have ht : 0 < (q:ℝ)*x := mul_pos hq (by exact_mod_cast hx)
  have hu : (q:ℝ)*x < min δ η :=
    (mul_le_of_le_one_right hq.le (by exact_mod_cast hx')).trans_lt hq'
  refine ⟨he _ ht.le (lt_min_iff.mp hu).2,detect_conjugate i ?_⟩
  change Detects (Q ((q:ℝ)*x)) Paperfolding.Factor
  rw [← Rat.cast_mul]
  exact hd _ (by rwa [Rat.cast_mul]) (by rw [Rat.cast_mul]; exact (lt_min_iff.mp hu).1)

end StrictStability.Descent
