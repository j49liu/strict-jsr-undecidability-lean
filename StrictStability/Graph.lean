module

public import StrictStability.Detection
public import StrictStability.Spectral
public import StrictStability.Junction

/-! Finite directed graphs with any positive number of variable-speed tracks.
Junction.J 1 gives the matrix units with an extra initial coordinate.
Tensoring each track with this vertex factor implements unrestricted switching. -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Operator Kronecker
namespace StrictStability
variable {ι κ V d e : Type}

def RationalNN (P : Matrix d d ℝ) : Prop :=
  ∀ i j, ∃ q : ℚ, 0 ≤ q ∧ P i j = (q : ℝ)

theorem RationalNN.tensor {P : Matrix d d ℝ} {Q : Matrix e e ℝ}
    (hp : RationalNN P) (hq : RationalNN Q) : RationalNN (P ⊗ₖ Q) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  obtain ⟨a, ha, he⟩ := hp i k
  obtain ⟨b, hb, hf⟩ := hq j l
  exact ⟨a*b, mul_nonneg ha hb, by simp [he, hf]⟩

theorem RationalNN.word [Fintype d] [DecidableEq d] {A : ι → Matrix d d ℝ}
    (h : ∀ a, RationalNN (A a)) (w : List ι) : RationalNN (StrictStability.word A w) := by
  induction w with
  | nil =>
    intro i j
    by_cases e : i = j
    · exact ⟨1, zero_le_one, by simp [e]⟩
    · exact ⟨0, le_rfl, by simp [e]⟩
  | cons a w ih =>
    intro i j
    choose p hp he using fun k => h a i k
    choose q hq hf using fun k => ih k j
    exact ⟨∑ k, p k * q k, Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (hq k),
      by simp [Matrix.mul_apply, he, hf]⟩

def SchurWords [Fintype d] [DecidableEq d] (A : ι → Matrix d d ℝ) : Prop :=
  ∀ w, w ≠ [] → ∀ z ∈ spectrum ℂ ((word A w).map Complex.ofReal), ‖z‖ < 1

def Realizes (F : List ι → Prop) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D), Nonempty D ∧
    ∃ A : ι → Matrix D D ℝ, (∀ a, RationalNN (A a)) ∧ SchurWords A ∧ Detects A F

namespace Realizes

theorem addConstraint [Fintype d] [DecidableEq d] [Nonempty d]
    {A : ι → Matrix d d ℝ} {F G : List ι → Prop}
    (h : Detects A F) (hr : ∀ a, RationalNN (A a)) (g : Realizes G) :
    Realizes (fun w => F w ∧ G w) := by
  obtain ⟨D, _, _, hD, B, hb, hs, hg⟩ := g
  let _ := hD
  refine ⟨d × D, inferInstance, inferInstance, inferInstance, fun i => A i ⊗ₖ B i,
    fun i => (hr i).tensor (hb i), ?_, h.tensor hg⟩
  intro w hw
  rw [tensor_word]
  obtain ⟨C, _, hC⟩ := h.bounded
  apply tensor_schur_of_bounded (C := C) _ (hs w hw)
  intro n
  have he : word A (List.replicate n w).flatten = word A w ^ n := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.replicate_succ, List.flatten_cons, word_append, ih, pow_succ']
  rw [← he]
  exact hC _

theorem inter {F G : List ι → Prop} (h : Realizes F) (g : Realizes G) :
    Realizes (fun w => F w ∧ G w) := by
  obtain ⟨_, _, _, _, _, hr, _, ha⟩ := h
  exact addConstraint ha hr g

theorem substitute [Fintype κ] {F : List ι → Prop} (h : Realizes F)
    (l : κ → List ι) (hl : ∀ i, l i ≠ []) :
    Realizes (fun w => F (w.flatMap l)) := by
  obtain ⟨D, _, _, hD, A, hr, hs, ha⟩ := h
  refine ⟨D, inferInstance, inferInstance, hD, fun i => word A (l i),
    fun i => RationalNN.word hr _, ?_, ha.substitute l⟩
  intro w hw
  rw [Detects.substitute_word]
  apply hs
  cases w with
  | nil => contradiction
  | cons a w => simp [hl a]

theorem all_tracks [Fintype κ] {F : List ι → Prop} (h : Realizes F)
    (ls : List (κ → List ι)) (hne : ls ≠ []) (hl : ∀ l ∈ ls, ∀ i, l i ≠ []) :
    Realizes (fun w => ∀ l ∈ ls, F (w.flatMap l)) := by
  induction ls with
  | nil => contradiction
  | cons l ls ih =>
    have ht := h.substitute l (hl l List.mem_cons_self)
    by_cases he : ls = []
    · simpa [he] using ht
    have hg := ih he (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    simpa only [List.forall_mem_cons] using ht.inter hg

end Realizes

namespace Graph
open Junction

variable [DecidableEq V] [Fintype V]

def path (ends : ι → V × V) (w : List ι) :=
  List.IsChain (fun a b => (ends a).2 = (ends b).1) w

omit [Fintype V] in
theorem path_iff (ends : ι → V × V) (w : List ι) :
    path ends w ↔ mismatches (w.map ends) = 0 := by
  rw [compatible_iff, List.isChain_map]
  rfl

theorem vertex_detects (ends : ι → V × V) :
    Detects (fun i => J 1 (ends i)) (path ends) := by
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have he (w : List ι) : word (fun i => J 1 (ends i)) w = word (J 1) (w.map ends) := by
    simp [word, Function.comp_def]
  have hf : Factorial (path ends) := fun _ _ hsub hp => List.IsChain.infix hp hsub
  constructor
  · exact hf
  · exact ⟨2, by norm_num, fun w => by rw [he]; exact norm_word_le_two h1 _⟩
  · exact ⟨1, zero_lt_one, fun w h => by rw [he]; exact matched_lower h1 ((path_iff _ _).mp h)⟩
  · intro δ hδ _
    refine ⟨0, fun bs hlen hp => ?_⟩
    have hh : path ends bs.flatten := by
      rw [path_iff]
      rw [he] at hp
      by_contra han
      have hb := (norm_word_bounds h1 (bs.flatten.map ends)).2
      simp only [one_pow, sub_self, zero_pow han, zero_mul] at hb
      exact hδ.not_ge (hp.trans hb)
    clear hp hlen
    induction bs with
    | nil => simp [bad]
    | cons b bs ih =>
      rw [List.flatten_cons] at hh
      have hleft : path ends b := hf List.infix_append_left hh
      have hright : path ends bs.flatten := hf List.infix_append_right hh
      rw [bad_cons, ite_eq_left hleft, Nat.add_zero]
      exact ih hright

omit [Fintype V] in
theorem vertex_rational (p : V × V) : RationalNN (J 1 p) := by
  intro i j
  have h : J (1:ℝ) p i j = 0 ∨ J (1:ℝ) p i j = 1 := by
    cases i <;> cases j <;> simp [J, Matrix.vecMulVec_apply, left, right] <;>
      (try split_ifs) <;> simp_all [or_comm]
    exact Classical.em _
  rcases h with h | h
  · exact ⟨0, le_rfl, by simpa using h⟩
  · exact ⟨1, zero_le_one, by simpa using h⟩

/-- Each edge block must be composable and its concatenated outputs must be
allowed on all tracks. This definition has no designated starting vertex. -/
def legal (ends : ι → V × V) (ls : List (ι → List κ)) (F : List κ → Prop) (w : List ι) :=
  path ends w ∧ ∀ l ∈ ls, F (w.flatMap l)

variable [Fintype ι]

theorem realizes_graph (ends : ι → V × V) (ls : List (ι → List κ)) (hne : ls ≠ [])
    (hl : ∀ l ∈ ls, ∀ i, l i ≠ []) {F : List κ → Prop} (h : Realizes F) :
    Realizes (legal ends ls F) :=
  Realizes.addConstraint (vertex_detects ends) (fun a => vertex_rational (ends a))
    (h.all_tracks ls hne hl)

/-- Proposition 2.3, existence and radius conclusions for nonempty edge alphabets.
The single-track rational realization is the explicit hypothesis. -/
theorem matrix_reduction [Nonempty ι] (ends : ι → V × V) (ls : List (ι → List κ))
    (hne : ls ≠ []) (hl : ∀ l ∈ ls, ∀ i, l i ≠ []) {F : List κ → Prop} (h : Realizes F) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D), Nonempty D ∧
      ∃ A : ι → Matrix D D ℝ, (∀ a, RationalNN (A a)) ∧ SchurWords A ∧
        (∃ K : ℝ, 0 < K ∧ ∀ w, ‖word A w‖ ≤ K) ∧ jsr A ≤ 1 ∧
        (jsr A = 1 ↔ Admits (legal ends ls F)) := by
  obtain ⟨D, _, _, hd, A, hr, hs, ha⟩ := realizes_graph ends ls hne hl h
  exact ⟨D, inferInstance, inferInstance, hd, A, hr, hs, ha.bounded, ha.jsr_le_one, ha.jsr_eq_one_iff⟩

end Graph
end StrictStability
