module

public import StrictStability.GraphReduction
public import StrictStability.MarkerPath

/-! The matrix selection argument for marked graph paths in Section 6.
The auxiliary matrices need only produce one long valid factor from each
large product. The detector enforces the other constraints inside it. -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator Kronecker
namespace StrictStability
variable {ι d e : Type} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

/-- All contiguous subwords of legal finite paths. -/
def factorsOf (G : List ι → Prop) (u : List ι) := ∃ w, G w ∧ u <:+: w

theorem factorsOf_closed (G : List ι → Prop) : Factorial (factorsOf G) := by
  rintro u v huv ⟨w, hw, hvw⟩
  exact ⟨w,hw,huv.trans hvw⟩

structure Selects (B : ι → Matrix e e ℝ) (G : List ι → Prop) : Prop where
  bounded : ∃ U : ℝ, 0 < U ∧ ∀ w, ‖word B w‖ ≤ U
  lower : ∃ c : ℝ, 0 < c ∧ ∀ w, G w → c ≤ ‖word B w‖
  extract : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∃ N : ℕ, ∀ w : List ι,
    N ≤ w.length → δ ≤ ‖word B w‖ → ∃ u, u <:+: w ∧ n ≤ u.length ∧ G u

theorem infix_norm {A : ι → Matrix d d ℝ} {C : ℝ} (hC : 0 < C)
    (hu : ∀ w, ‖word A w‖ ≤ C) {u v : List ι} (hw : u <:+: v) :
    ‖word A v‖ / C^2 ≤ ‖word A u‖ := by
  obtain ⟨p,s,rfl⟩ := hw
  exact MarkerPath.factor_norm A hC hu p u s

namespace Selects
variable [Fintype ι] [Nonempty ι] [Nonempty d] [Nonempty e]
  {A : ι → Matrix d d ℝ} {B : ι → Matrix e e ℝ} {F G : List ι → Prop}

theorem radius (hB : Selects B G) (hA : Detects A F) :
    jsr (fun a => B a ⊗ₖ A a) = 1 ↔ Admits (fun w => factorsOf G w ∧ F w) := by
  obtain ⟨U,hu,hU⟩ := hB.bounded
  obtain ⟨V,hv,hV⟩ := hA.bounded
  let D := fun a => B a ⊗ₖ A a
  have hD (w : List ι) : ‖word D w‖ = ‖word B w‖ * ‖word A w‖ := by
    unfold D
    rw [tensor_word, tensor_norm]
  have hf : Factorial (fun w => factorsOf G w ∧ F w) :=
    fun _ _ hin hw => ⟨factorsOf_closed G hin hw.1,hA.factorial hin hw.2⟩
  rw [admits_iff hf]
  constructor
  · intro he n
    obtain ⟨k,hk⟩ := hA.defects _ (div_pos (one_div_pos.mpr hu) (pow_pos hv 2)) n
    let m := (k+1)*n
    obtain ⟨N,hN⟩ := hB.extract _ (one_div_pos.mpr hv) m
    obtain ⟨w,hw,hw'⟩ := peak_attained D (N+1)
    have hlo : 1 ≤ ‖word B w‖ * ‖word A w‖ := by
      rw [← hD, ← hw', ← one_pow (N+1), ← he]
      exact jsr_pow_le_peak D (Nat.succ_pos N)
    have hb : 1 / V ≤ ‖word B w‖ :=
      (div_le_iff₀ hv).mpr (hlo.trans (mul_le_mul_of_nonneg_left (hV w) (norm_nonneg _)))
    have ha : 1 / U ≤ ‖word A w‖ := by
      rw [div_le_iff₀ hu, mul_comm]
      exact hlo.trans (mul_le_mul_of_nonneg_right (hU w) (norm_nonneg _))
    obtain ⟨u, huw, hlen, hg⟩ := hN w (by omega) hb
    have ht : u.take m <:+: u := (List.take_prefix _ _).isInfix
    have hu' := (div_le_div_of_nonneg_right ha (sq_nonneg V)).trans
      (infix_norm hv hV (ht.trans huw))
    obtain ⟨bs,hbs,hk',hb'⟩ := partition_word (u.take m) (k+1) n (List.length_take_of_le hlen)
    have hbad := hk bs (fun b he => (hb' b he).le) (by rw [hbs]; exact hu')
    obtain ⟨b, hmem, hf'⟩ := bad_lt F bs (by omega)
    have hsub : b <:+: bs.flatten := by
      obtain ⟨p,s,he⟩ := List.append_of_mem hmem
      rw [he, List.flatten_append, List.flatten_cons, ← List.append_assoc]
      exact List.infix_append _ _ _
    rw [hbs] at hsub
    exact ⟨b,hb' b hmem,⟨u,hg,hsub.trans ht⟩,hf'⟩
  · intro hall
    apply le_antisymm (jsr_le_one_of_bounded D (C := U*V) (fun w =>
      (hD w).le.trans (mul_le_mul (hU w) (hV w) (norm_nonneg _) hu.le)))
    by_contra! hs
    obtain ⟨C,r,hC,_,hr,hbound⟩ := (strict_stability_iff_exponential D).mp hs
    obtain ⟨a,ha,hA'⟩ := hA.lower
    obtain ⟨b,hb,hB'⟩ := hB.lower
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos
      (div_pos hb (pow_pos hu 2)) ha) hC) hr
    obtain ⟨w,hl,⟨v,hg,hw⟩,hf'⟩ := hall n
    have hb' := (div_le_div_of_nonneg_right (hB' v hg) (sq_nonneg U)).trans (infix_norm hu hU hw)
    have hlim := hbound w
    rw [hl, hD, mul_comm C] at hlim
    exact (not_lt_of_ge ((mul_le_mul hb' (hA' w hf') ha.le (norm_nonneg _)).trans hlim))
      ((lt_div_iff₀ hC).mp hn)

end Selects
end StrictStability
namespace StrictStability.MarkerPath
noncomputable section
open scoped Matrix.Norms.Operator Kronecker
variable {ι V d : Type} [Fintype V] [DecidableEq V]
variable (ends : ι → V × V) (mark : ι → Bool) {η β : ℝ}

def auxiliary (η β t : ℝ) (a : ι) :=
  Junction.J η (ends a) ⊗ₖ Marker.letter β t (mark a)

theorem norm_auxiliary (w : List ι) (η β t : ℝ) :
    ‖word (auxiliary ends mark η β t) w‖ =
      ‖word (Junction.J η ∘ ends) w‖ * ‖word (Marker.letter β t ∘ mark) w‖ := by
  unfold auxiliary
  rw [tensor_word, tensor_norm]
  rfl

theorem vertex_bound (hη : η ∈ Set.Ioc (0:ℝ) 1) (w : List ι) :
    ‖word (Junction.J η ∘ ends) w‖ ≤ 2 := by
  simpa only [word, List.map_map] using
    Junction.norm_word_le_two ⟨hη.1.le,hη.2⟩ (w.map ends)

theorem marker_bound (hb : β ∈ Set.Ioc (0:ℝ) (1/4)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (w : List ι) : ‖word (Marker.letter β t ∘ mark) w‖ ≤ 4 := by
  simpa only [word,List.map_map] using Marker.norm_word_le_four hb ht (w.map mark)

theorem auxiliary_bound (hb : β ∈ Set.Ioc (0:ℝ) (1/4)) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (w : List ι) :
    ‖word (auxiliary ends mark η β t) w‖ ≤ 8 := by
  rw [norm_auxiliary]
  exact le_trans (mul_le_mul (vertex_bound ends hη w) (marker_bound mark hb ht w)
    (norm_nonneg _) (by norm_num)) (by norm_num)

theorem selects (hb : β ∈ Set.Ioc (0:ℝ) (1/4)) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (k : ℕ) :
    Selects (auxiliary ends mark η β (Marker.address β k)) (legal ends mark k) := by
  have ht := Marker.address_mem hb k
  constructor
  · exact ⟨8,by norm_num,auxiliary_bound ends mark hb hη ht⟩
  · refine ⟨_,pow_pos (Marker.q_pos hb ht) (2*k+1),fun w hw => ?_⟩
    rw [norm_auxiliary]
    obtain ⟨hj,hm⟩ := legal_lower hb hη hw
    exact hm.trans (le_mul_of_one_le_left (norm_nonneg _) hj)
  · intro δ hδ n
    obtain ⟨N,hN⟩ := extract hb hη ends mark k n
      (show 0 < δ/4 by positivity) (show 0 < δ/2 by positivity)
    refine ⟨N,fun w hw ha => ?_⟩
    rw [norm_auxiliary] at ha
    have hj := (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
      (ha.trans (mul_le_mul_of_nonneg_left (marker_bound mark hb ht w) (norm_nonneg _)))
    have hm := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (ha.trans ((mul_le_mul_of_nonneg_right (vertex_bound ends hη w) (norm_nonneg _)).trans_eq
        (mul_comm _ _)))
    obtain ⟨p,u,s,he,hl,hg⟩ := hN w hw hj hm
    exact ⟨u, ⟨p,s,he.symm⟩,hl,hg⟩

variable [Fintype ι] [Nonempty ι] [Fintype d] [DecidableEq d] [Nonempty d]
  {A : ι → Matrix d d ℝ} {F : List ι → Prop}

def edge (η β t : ℝ) (A : ι → Matrix d d ℝ) (a : ι) :=
  auxiliary ends mark η β t a ⊗ₖ A a

/-- Proposition 6.2 on the full parameter interval. -/
theorem edge_bounds (hb : β ∈ Set.Ioc (0:ℝ) (1/4)) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hA : Detects A F) (hS : SchurWords A) :
    jsr (edge ends mark η β t A) ≤ 1 ∧ SchurWords (edge ends mark η β t A) := by
  obtain ⟨K, _, hu⟩ := hA.bounded
  have haux := auxiliary_bound ends mark hb hη ht
  constructor
  · apply jsr_le_one_of_bounded _ (C := 8*K)
    intro w
    unfold edge
    rw [tensor_word, tensor_norm]
    exact mul_le_mul (haux w) (hu w) (norm_nonneg _) (by norm_num)
  · intro w hw
    unfold edge
    rw [tensor_word]
    exact tensor_schur_of_bounded
      (fun n => by rw [← word_copies]; exact haux _) (hS w hw)

/-- The marked radius test at the parameter β^(k+1). -/
theorem edge_radius (hb : β ∈ Set.Ioc (0:ℝ) (1/4)) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (k : ℕ) (hA : Detects A F) :
    jsr (edge ends mark η β (Marker.address β k) A) = 1 ↔
    Admits (fun w => factorsOf (legal ends mark k) w ∧ F w) :=
  (selects ends mark hb hη k).radius hA

end
end StrictStability.MarkerPath
