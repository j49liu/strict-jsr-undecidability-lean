module

public import StrictStability.PhaseDirectives
public import StrictStability.Queue

/-! Rule 3, the sampling times, and the child and marker indices. -/

@[expose] public section
namespace StrictStability.Phase
open Paperfolding Queue

/-- The sample with parent index k+1 occurs at odd source depth 2k+1.
Taking u=1 gives the canonical sample at that depth. -/
def sampleTime (k u : ℕ) := 4^k * (2*u)

theorem sample_pow (k u : ℕ) : sampleTime k u = 2^(2*k+1)*u := by
  rw [sampleTime, pow_succ, pow_mul, mul_assoc]
  rfl

theorem marker_iff (N k u : ℕ) (hn : 1 ≤ N) (hu : u%2 = 1) :
    2^(2*N-1) ∣ sampleTime k u ↔ N ≤ k+1 := by
  rw [sample_pow]
  constructor
  · intro hd
    by_contra! bad
    have h := (pow_dvd_pow 2 (show 2*k+1+1 ≤ 2*N-1 by omega)).trans hd
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))] at h
    omega
  · exact fun h => dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _

theorem marker_canonical (N l : ℕ) (hn : 1 ≤ N) (hl : 1 ≤ l) :
    2^(2*N-1) ∣ 2*4^(l-1) ↔ N ≤ l := by
  simpa [sampleTime, mul_comm, Nat.sub_add_cancel hl] using
    marker_iff N (l-1) 1 hn (by decide)

def Depth (v : ℤ) (k : ℕ) : Prop := ∃ s : ℤ, v = 2^k*s ∧ s%2 ≠ 0

theorem Depth.unique {v : ℤ} {a b : ℕ} (h : Depth v a) (g : Depth v b) : a = b := by
  obtain ⟨s,hs,os⟩ := h
  obtain ⟨t,ht,ot⟩ := g
  exact (unique_depth os ot (hs.symm.trans ht)).1

theorem Depth.mul {x y : ℤ} {a b : ℕ} (h : Depth x a) (g : Depth y b) :
    Depth (x*y) (a+b) := by
  obtain ⟨s,rfl,os⟩ := h
  obtain ⟨t,rfl,ot⟩ := g
  refine ⟨s*t, by rw [pow_add]; ring, ?_⟩
  rw [Int.mul_emod, show s%2 = 1 by omega, show t%2 = 1 by omega]
  decide

theorem Depth.shift {x : ℤ} {a j : ℕ} (h : Depth x a) (lt : a < j) (y : ℤ) :
    Depth (x + 2^j*y) a := by
  obtain ⟨s,rfl,os⟩ := h
  obtain ⟨q,hq⟩ := pow_dvd_pow (2:ℤ) lt
  refine ⟨s+2*(q*y), ?_, by omega⟩
  rw [hq, pow_succ]
  ring

/-- The reference stride of an array has the index of the first child. -/
theorem stride (k u : ℕ) : 16 * (sampleTime k u : ℤ) = 2^(2*(k+1)+3)*(u:ℤ) := by
  rw [sample_pow, show 2*(k+1)+3 = 2*k+1+4 by omega, pow_add]
  push_cast
  ring

theorem sample_depth {k i : ℕ} {c : ℤ} (hc : Depth c i) :
    Depth (16 * (sampleTime k 1 : ℤ)*c) (2*(k+1)+3+i) := by
  rw [stride]
  exact Depth.mul ⟨1, rfl, by decide⟩ hc

theorem parent_depth {k u : ℕ} {z : ℤ} (h : Depth z (k+1)) (c : ℤ) :
    Depth (z + 16 * (sampleTime k u : ℤ)*c) (k+1) := by
  rw [stride, mul_assoc]
  exact h.shift (by omega) _

theorem Integrated.sample_sums (G : Integrated) {h : ℤ} (sg : Sign h) (k : ℕ) :
    let t := sampleTime k 1
    (G.R t = 0 ∧ Depth (G.T h t) (k+1)) ∨ (G.T h t = 0 ∧ Depth (G.R t) (k+1)) := by
  obtain ⟨a,b,ha,hb,e⟩ := G.scale_RT h sg k
  have pair {a b x y : ℤ} (u : Sign a) (v : Sign b) (r : Sign x) (s : Sign y) :
      (2^k*a*(x+y) = 0 ∧ Depth (2^k*b*(x-y)) (k+1)) ∨
      (2^k*b*(x-y) = 0 ∧ Depth (2^k*a*(x+y)) (k+1)) := by
    have odd {z : ℤ} (hz : Sign z) : (z%2 ≠ 0) ∧ ((-z)%2 ≠ 0) := by
      rcases hz with rfl | rfl <;> decide
    rcases r with rfl | rfl <;> rcases s with rfl | rfl
    · exact Or.inr ⟨by ring, a, by rw [pow_succ]; ring, (odd u).1⟩
    · exact Or.inl ⟨by ring, b, by rw [pow_succ]; ring, (odd v).1⟩
    · exact Or.inl ⟨by ring, -b, by rw [pow_succ]; ring, (odd v).2⟩
    · exact Or.inr ⟨by ring, -a, by rw [pow_succ]; ring, (odd u).2⟩
  obtain ⟨p,q⟩ := G.at_two (2*k)
  simp only [sampleTime, mul_one]
  rcases e with e | e
  · dsimp only at e
    rw [(e 2).1,(e 2).2]
    exact pair ha hb p q
  · dsimp only at e
    rw [(e 2).1,(e 2).2]
    exact (pair hb ha p q).symm


variable {D S Γ : Type*} (T : Table D S Γ)

/-- Rule 3 at an active array. The four arguments are the parent,
the two children and the following label. -/
def Check (f x y z : D) : Prop := T.H x y ∧ T.H y z ∧ T.C f x y

/-- The first four labels and the single adjacency examined by rule 2. -/
structure Prefix (d : Initial D) (a : ℕ → D) : Prop where
  first : a 1 = d.first
  second : a 2 = d.second
  third : a 3 = d.third
  fourth : a 4 = d.fourth
  link : T.H d.fourth (a 5)

/-- The addresses at the canonical sample with index k can be specified
using only the depths of the four actual arguments. -/
def CanonicalChecks (a : ℕ → D) : Prop :=
  ∀ k : ℕ, ∀ z : ℤ, Depth z (k+1) →
    let step := 16 * (sampleTime k 1 : ℤ)
    ∀ f x y w : ℕ, Depth (z+step*1) f → Depth (step*1) x →
      Depth (step*2) y → Depth (step*4) w → Check T (a f) (a x) (a y) (a w)

theorem canonical_iff (a : ℕ → D) :
    CanonicalChecks T a ↔
      ∀ l : ℕ, 1 ≤ l → Check T (a l) (a (2*l+3)) (a (2*l+4)) (a (2*l+5)) := by
  have one : Depth 1 0 := ⟨1, rfl, by decide⟩
  have two : Depth 2 1 := ⟨1, rfl, by decide⟩
  have four : Depth 4 2 := ⟨1, rfl, by decide⟩
  constructor
  · intro h l hl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    have hz : Depth (2^(k+1)*1) (k+1) := ⟨1,rfl,by decide⟩
    exact h k _ hz _ _ _ _ (parent_depth hz 1) (sample_depth one)
      (sample_depth two) (sample_depth four)
  · intro h k z hz step f x y w hf hx hy hw
    rw [hf.unique (parent_depth hz 1), hx.unique (sample_depth one),
        hy.unique (sample_depth two), hw.unique (sample_depth four)]
    exact h (k+1) (by omega)

/-- Rule 3 covers both parities of horizontal starting indices from five
onwards. No other queue constraints are needed. -/
theorem checks_iff_labeling {d : Initial D} (ready : T.Ready d) (a : ℕ → D) :
    Prefix T d a ∧ CanonicalChecks T a ↔ T.Labeling d a := by
  rw [canonical_iff]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p.first, p.second, p.third, p.fourth, ?_, fun l hl => (h l hl).2.2⟩
    intro i hi
    by_cases small : i ≤ 4
    · have hi4 : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl <;> change T.H _ (a (Nat.succ _))
      · rw [p.first, p.second]; exact ready.1
      · rw [p.second, p.third]; exact ready.2.1
      · rw [p.third, p.fourth]; exact ready.2.2
      · rw [p.fourth]; exact p.link
    let l := (i-3)/2
    have test := h l (by dsimp [l]; omega)
    have pair : i = 2*l+3 ∨ i = 2*l+4 := by dsimp [l]; omega
    rcases pair with eq | eq
    · rw [eq]; exact test.1
    · rw [eq]; exact test.2.1
  · intro h
    refine ⟨⟨h.first,h.second,h.third,h.fourth,?_⟩, fun i hi =>
      ⟨h.horizontal _ (by omega), h.horizontal _ (by omega), h.children i hi⟩⟩
    rw [← h.fourth]
    exact h.horizontal 4 (by decide)

theorem bit_iff (N : ℕ) (hn : 1 ≤ N) (a : ℕ → D) (θ : D → Bool) :
    (∀ k u : ℕ, u%2 = 1 →
      (θ (a (k+1)) = true ↔ 2^(2*N-1) ∣ sampleTime k u)) ↔
      ∀ l : ℕ, 1 ≤ l → (θ (a l) = true ↔ N ≤ l) := by
  constructor
  · intro h l hl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    exact (h k 1 (by decide)).trans (marker_iff _ _ _ hn (by decide))
  · intro h k u hu
    exact (h _ (by omega)).trans (marker_iff _ _ _ hn hu).symm

/-- Only the actual parent argument occurs in this test. We use row one
of the parent array, then rows one, two and four of the zero array. -/
def SampleChecks (a : ℕ → D) (G : Integrated) (h : ℤ) : Prop :=
  ∀ k : ℕ, let n := sampleTime k 1
    let step := 16 * (n : ℤ)
    ∀ z : ℤ, (G.R n = 0 ∧ G.T h n = z) ∨ (G.T h n = 0 ∧ G.R n = z) →
      ∀ f x y w : ℕ, Depth (z+step*1) f → Depth (step*1) x →
        Depth (step*2) y → Depth (step*4) w → Check T (a f) (a x) (a y) (a w)

theorem Depth.nonzero {z : ℤ} {k : ℕ} (h : Depth z k) : z ≠ 0 := by
  obtain ⟨s,rfl,odd⟩ := h
  exact mul_ne_zero (pow_ne_zero k (by decide)) (by omega)

theorem samples_iff (a : ℕ → D) (G : Integrated) {h : ℤ} (sg : Sign h) :
    SampleChecks T a G h ↔ CanonicalChecks T a := by
  constructor
  · intro test k z hz step f x y w hf hx hy hw
    have eq := hf.unique (parent_depth hz 1)
    subst f
    rcases G.sample_sums sg k with ⟨left,right⟩ | ⟨right,left⟩
    · exact test k _ (.inl ⟨left,rfl⟩) _ _ _ _ (parent_depth right 1) hx hy hw
    · exact test k _ (.inr ⟨right,rfl⟩) _ _ _ _ (parent_depth left 1) hx hy hw
  · intro test k n step z hz
    apply test k
    rcases G.sample_sums sg k with ⟨_,right⟩ | ⟨_,left⟩
    · rcases hz with ⟨_,rfl⟩ | ⟨he,_⟩
      · exact right
      · exact (right.nonzero he).elim
    · rcases hz with ⟨he,_⟩ | ⟨_,rfl⟩
      · exact (left.nonzero he).elim
      · exact left

/-- The local tests at the indicated physical argument depths suffice for
a real FIFO run. The converse uses determinism as in the queue lemma. -/
theorem sample_iff_runs {d : Initial D} (ready : T.Ready d) (det : T.Deterministic)
    (a : ℕ → D) (G : Integrated) {h : ℤ} (sg : Sign h) :
    Prefix T d a ∧ SampleChecks T a G h ↔ T.Runs (T.start d) a := by
  rw [samples_iff T a G sg, checks_iff_labeling T ready, Table.labeling_iff_runs det ready]

theorem bit_canonical (N : ℕ) (hn : 1 ≤ N) (a : ℕ → D) (θ : D → Bool) :
    (∀ k : ℕ, θ (a (k+1)) = true ↔ 2^(2*N-1) ∣ sampleTime k 1) ↔
      ∀ l : ℕ, 1 ≤ l → (θ (a l) = true ↔ N ≤ l) := by
  constructor
  · intro h l hl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    exact (h k).trans (marker_iff _ _ _ hn (by decide))
  · intro h k
    exact (bit_iff N hn a θ).mpr h k 1 (by decide)

end StrictStability.Phase
