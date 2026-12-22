module

public import StrictStability.Margins

/-! # A sign test when exceptional row and column indices overlap

A product applied to the constant vector stays close to its mean.
The common row sums then determine the ordering of two coordinates,
and the common column sums turn this ordering into a test for decay. -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator
namespace StrictStability
open Margins
namespace Overlap

variable {ι d : Type} [Fintype d] [Nonempty d] [DecidableEq d]
  (A : ι → Matrix d d ℝ) (i j k l : d) (a : ℝ)
  (ha : 0 < a) (ha' : a < 1)
  (hnear : ∀ b p q, |A b p q - 1 / (Fintype.card d : ℝ)| ≤
    1 / (16 * Fintype.card d : ℝ))
  (hr : ∀ b p, rowsum (A b) p = profile i j p a)
  (hc : ∀ b q, ∑ p, A b p q = profile k l q a)

private def x (w : List ι) (p : d) := rowsum (word A w) p

private def avg (w : List ι) := (∑ p, x A w p) / (Fintype.card d : ℝ)

private lemma card_pos (d : Type) [Fintype d] [Nonempty d] :
    0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos

private lemma total (w : List ι) : ∑ p, x A w p = (Fintype.card d : ℝ) * avg A w := by
  unfold avg
  field_simp [(card_pos d).ne']

private lemma avg_nil : avg A [] = 1 := by
  simp [avg, x, rowsum, Matrix.one_apply, (card_pos d).ne']

omit [Nonempty d] in
include hc in
private lemma avg_step (b : ι) (w : List ι) :
    avg A (b :: w) = avg A w + a * (x A w k - x A w l) / (Fintype.card d : ℝ) := by
  have ht : ∑ p, x A (b :: w) p =
      ∑ q, profile k l q a * x A w q := by
    simp only [x,word_cons,rowsum_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hc]
  unfold avg
  rw [ht]
  simp only [profile, sub_mul,add_mul,one_mul,ite_mul,zero_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

include ha ha' hnear hr in
private lemma approx (w : List ι) :
    0 ≤ avg A w ∧ (∀ p, |x A w p - avg A w| ≤ 2 * a * avg A w) ∧
    ∀ b, (∀ p, |x A (b::w) p - profile i j p a * avg A w| ≤ a * avg A w / 8) ∧
      |avg A (b::w) - avg A w| ≤ a * avg A w / 8 := by
  have dc := card_pos d
  have step (v : List ι)
      (bound : ∀ p, |x A v p - avg A v| ≤ 2 * a * avg A v) (b : ι) :
      (∀ p, |x A (b::v) p - profile i j p a * avg A v| ≤ a * avg A v / 8) ∧
      |avg A (b::v) - avg A v| ≤ a * avg A v / 8 := by
    have zero : ∑ q, (x A v q - avg A v) = 0 := by
      rw [Finset.sum_sub_distrib,total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_self]
    have err (p : d) :
        |x A (b::v) p - profile i j p a * avg A v| ≤ a * avg A v / 8 := by
      have eq : x A (b::v) p - profile i j p a * avg A v =
          ∑ q, (A b p q - 1 / (Fintype.card d : ℝ)) * (x A v q - avg A v) := by
        simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,zero,mul_zero,sub_zero]
        rw [← hr b p, x, word_cons, rowsum_mul]
        simp only [x,rowsum,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
      rw [eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _q : d, 1 / (16 * Fintype.card d : ℝ) * (2 * a * avg A v) := by
          apply Finset.sum_le_sum
          intro q _
          rw [abs_mul]
          exact mul_le_mul (hnear b p q) (bound q) (abs_nonneg _) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]; field_simp; ring
    refine ⟨err, ?_⟩
    have sum_profile : ∑ p, profile i j p a = (Fintype.card d : ℝ) := by
      simp [profile,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have h := (Finset.abs_sum_le_sum_abs
      (fun p => x A (b::v) p - profile i j p a * avg A v) Finset.univ).trans
        (Finset.sum_le_sum (fun p _ => err p))
    rw [Finset.sum_sub_distrib,total,← Finset.sum_mul,sum_profile,← mul_sub,abs_mul,
      abs_of_pos dc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    exact (mul_le_mul_iff_right₀ dc).mp h
  induction w with
  | nil =>
    have bound (p : d) : |x A [] p - avg A []| ≤ 2 * a * avg A [] := by
      rw [avg_nil]
      simp [x,rowsum,Matrix.one_apply,ha.le]
    exact ⟨(avg_nil A).symm ▸ zero_le_one, bound, step _ bound⟩
  | cons b v ih =>
    obtain ⟨m,_,h⟩ := ih
    have m' := abs_le.mp (h b).2
    have small := mul_le_of_le_one_left m ha'.le
    have good (p : d) : |x A (b::v) p - avg A (b::v)| ≤ 2 * a * avg A (b::v) := by
      have mm := mul_le_mul_of_nonneg_left (show 7 * avg A v / 8 ≤ avg A (b::v) by
        linarith) ha.le
      have pp : 1 - a ≤ profile i j p a ∧ profile i j p a ≤ 1 + a := by
        unfold profile
        split_ifs <;> constructor <;> linarith
      have low := mul_le_mul_of_nonneg_right pp.1 m
      have up := mul_le_mul_of_nonneg_right pp.2 m
      have err := abs_le.mp ((h b).1 p)
      apply abs_le.mpr
      constructor <;> linarith
    exact ⟨by linarith, good, step _ good⟩

include ha ha' hnear hr in
private lemma gap (w : List ι) (hw : w ≠ []) (h : profile i j k a + a ≤ profile i j l a) :
    x A w k - x A w l ≤ -(a * avg A w / 2) := by
  cases w with
  | nil => contradiction
  | cons b v =>
    obtain ⟨m,_,ht⟩ := approx A i j a ha ha' hnear hr v
    have bound := mul_le_mul_of_nonneg_right h m
    have hu := (abs_le.mp ((ht b).1 k)).2
    have hl := (abs_le.mp ((ht b).1 l)).1
    have hav := (abs_le.mp (ht b).2).2
    have m' : avg A (b::v) ≤ 9 * avg A v / 8 := by
      linarith [mul_le_of_le_one_left m ha'.le]
    linarith [mul_le_mul_of_nonneg_left m' ha.le, mul_nonneg ha.le m]

omit [DecidableEq d] in
include hnear in
private lemma nn (b : ι) : Entrywise (A b) := by
  intro p q
  have hh := (abs_le.mp (hnear b p q)).1
  have dc := card_pos d
  have h : 1 / (16 * Fintype.card d : ℝ) ≤ 1 / (Fintype.card d : ℝ) :=
    one_div_le_one_div_of_le dc (by linarith)
  linarith

variable [Fintype ι] [Nonempty ι]

include ha ha' hnear hr hc in
private lemma decays (h : profile i j k a + a ≤ profile i j l a) : jsr A < 1 := by
  have dc := card_pos d
  let r := 1 - a ^ 2 / (2 * Fintype.card d : ℝ)
  have rpos : 0 < r := by
    have lo : (1:ℝ) ≤ Fintype.card d := by exact_mod_cast Fintype.card_pos (α := d)
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  have rlt : r < 1 := sub_lt_self _ (by positivity)
  have hav (w : List ι) : avg A w ≤ r ^ (w.length - 1) := by
    induction w with
    | nil => simp [avg_nil]
    | cons b v ih =>
      rw [avg_step A k l a hc]
      by_cases hv : v = []
      · simp [hv,avg_nil,x,rowsum,Matrix.one_apply]
      have hlen : (b :: v).length - 1 = v.length - 1 + 1 := by
        have := List.length_pos_iff.mpr hv
        simp only [List.length_cons]
        omega
      rw [hlen,pow_succ']
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih rpos.le)
      have hgap := gap A i j k l a ha ha' hnear hr v hv h
      have mulgap := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgap ha.le) dc.le
      unfold r
      exact (add_le_add le_rfl mulgap).trans_eq (by ring)
  refine lt_of_le_of_lt (Coding.jsr_le_of_geometric (A := A) (C := 3 / r) rpos.le ?_) rlt
  intro w hw
  obtain ⟨p,hp⟩ := (entrywise_word (nn A hnear) w).norm_attained
  rw [hp]
  change x A w p ≤ _
  obtain ⟨m,bound,_⟩ := approx A i j a ha ha' hnear hr w
  have hi := (abs_le.mp (bound p)).2
  calc
    _ ≤ 3 * avg A w := by linarith [mul_le_of_le_one_left m ha'.le]
    _ ≤ 3 * r ^ (w.length - 1) := by gcongr; exact hav w
    _ = _ := by
      have eq : r ^ w.length = r ^ (w.length - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel (List.length_pos_iff.mpr hw)]
      rw [eq]
      field_simp

include ha ha' hnear hr hc in
private lemma persists (h : profile i j l a + a ≤ profile i j k a) : ¬ jsr A < 1 := by
  have dc := card_pos d
  have hav (w : List ι) : 1 ≤ avg A w := by
    induction w with
    | nil => simp [avg_nil]
    | cons b v ih =>
      rw [avg_step A k l a hc]
      have hd : 0 ≤ x A v k - x A v l := by
        by_cases hv : v = []
        · simp [hv,x,rowsum,Matrix.one_apply]
        have hgap := gap A i j l k a ha ha' hnear hr v hv h
        linarith [mul_le_mul_of_nonneg_left ih ha.le]
      exact ih.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg ha.le hd) dc.le))
  intro hlt
  obtain ⟨n,_,hall⟩ := (strict_stability_iff A).mp hlt
  obtain ⟨w,hw,_⟩ := peak_attained A n
  refine (hall w hw).not_ge ((hav w).trans ?_)
  unfold avg
  apply (div_le_iff₀ dc).mpr
  simpa [mul_comm] using Finset.sum_le_sum
    (s := Finset.univ) (f := x A w) (g := fun _ => ‖word A w‖)
    (fun p _ => (entrywise_word (nn A hnear) w).rowsum_le p)

end Overlap

/-- When the two exceptional rows and columns intersect, the sign at an
overlapping index decides strict stability. Opposite signs imply decay. -/
theorem overlap_iff {ι d : Type} [Fintype ι] [Nonempty ι] [Fintype d] [Nonempty d]
    [DecidableEq d] (A : ι → Matrix d d ℝ) (i j k l : d) (a : ℝ)
    (ha : 0 < a) (ha' : a < 1) (hij : i ≠ j) (hkl : k ≠ l)
    (ho : i = k ∨ i = l ∨ j = k ∨ j = l)
    (hnear : ∀ b p q, |A b p q - 1 / (Fintype.card d : ℝ)| ≤
      1 / (16 * Fintype.card d : ℝ))
    (hr : ∀ b p, rowsum (A b) p = profile i j p a)
    (hc : ∀ b q, ∑ p, A b p q = profile k l q a) :
    jsr A < 1 ↔ i = l ∨ j = k := by
  constructor
  · intro stable
    by_contra! h
    refine Overlap.persists A i j k l a ha ha' hnear hr hc ?_ stable
    obtain ⟨hi,hj⟩ := h
    rcases ho with rfl | e | e | rfl
    · simp [profile,hij,hkl.symm]
      split <;> linarith
    · contradiction
    · contradiction
    · simp [profile,hij.symm,hkl]
      split <;> linarith
  · intro h
    apply Overlap.decays A i j k l a ha ha' hnear hr hc
    rcases h with rfl | rfl
    · simp [profile,hij,hkl]
      split <;> linarith
    · simp [profile,hij.symm,hkl.symm]
      split <;> linarith

end StrictStability
