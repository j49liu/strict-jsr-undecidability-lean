module

public import StrictStability.SimDepth

/-! Recovering the marked queue from the observations at positive times. -/

@[expose] public section
namespace StrictStability.Simulation
open Phase Paperfolding Queue

variable {D S Γ : Type} {T : Table D S Γ} {d : Initial D} {θ : D → Bool} {N : ℕ}
  {F : Target D → Phase.Track} {x : ℤ → Bool} {b : Directive} {h : ℤ} {G : Integrated}

def period (N : ℕ) : ℕ := 2^(2*N-1)
def marked (N n : ℕ) : Bool := decide (period N ∣ n)

def window (x : ℤ → Bool) (n : ℕ) : View := fun i => x (n+i.val)

def Positive (T : Table D S Γ) (d : Initial D) (θ : D → Bool) (N : ℕ)
    (x : ℤ → Bool) (F : Target D → Phase.Track) (G : Integrated) (h : ℤ) : Prop :=
  ∀ n : ℕ, 0 < n → Tests T d θ (marked N n) (window x n) (observed F G h n)

theorem valid_of_positive (hx : Fits 0 b x) (sg : Sign h)
    (hs : ∀ t, (F t).linear = speed t) (test : Positive T d θ N x F G h) :
    Valid F := by
  have all (c : Fin 32) (i : Col D) := Phase.centered G hx sg
    (A := F (.inl (false,c,i))) (B := F (.inl (true,c,i)))
    (C := F (.inr false)) (D := F (.inr true)) (by
      intro n hn
      have cmp := (test n hn).compare c i
      rw [show window x n 0 = x n by simp [window]] at cmp
      exact cmp)
  intro t
  refine ⟨hs t,?_⟩
  rcases t with ⟨_|_,c,i⟩ | (_|_)
  · exact (all c i).1
  · exact (all c i).2.1
  · exact (all 0 none).2.2.1
  · exact (all 0 none).2.2.2

theorem recover (hx : Fits 0 b x) (sg : Sign h) (hf : Valid F)
    (test : Positive T d θ N x F G h) :
    ∃ a, Prefix T d a ∧ Carries F a := by
  have each (k : ℕ) :
      ∃ a, (∀ t, Uniform (fun c => rowAt F t c k) a) ∧
        ∃ n : ℕ, Depth n (2*k) ∧ Required T d (window x n) a := by
    obtain ⟨n,hn,bad⟩ := G.observed_witness hx sg
      (hf (.inr false)).2 (hf (.inr true)).2 k
    obtain ⟨u,hu,rfl⟩ : ∃ u, u%2 = 1 ∧ n = 4^k*u := by
      rcases hn with he | he
      · exact ⟨7,by decide,he⟩
      · exact ⟨39,by decide,he⟩
    have hp : 0 < 4^k*u := Nat.mul_pos (by positivity) (by omega)
    obtain ⟨a,req,labels⟩ := (test _ hp).identify (by
      rw [show window x _ 0 = x ((4^k*u:ℕ):ℤ) by simp [window]]
      exact bad)
    exact ⟨a,fun t => (even_read hf G sg k u hu t a).mp (labels t),
      _,even_depth k u hu,req⟩
  choose a labels obs using each
  have atDepth (k : ℕ) (hk : k ≤ 5) :
      ∃ n, HasDepth (window x n) (2*k) ∧ Required T d (window x n) (a k) := by
    obtain ⟨n,hn,req⟩ := obs k
    exact ⟨n,(depth_iff hx n (by omega)).mpr hn,req⟩
  obtain ⟨_,h1,p1⟩ := atDepth 1 (by decide)
  obtain ⟨_,h2,p2⟩ := atDepth 2 (by decide)
  obtain ⟨_,h3,p3⟩ := atDepth 3 (by decide)
  obtain ⟨_,h4,p4⟩ := atDepth 4 (by decide)
  obtain ⟨_,h5,p5⟩ := atDepth 5 (by decide)
  exact ⟨a,⟨p1.1 h1,p2.2.1 h2,p3.2.2.1 h3,p4.2.2.2.1 h4,p5.2.2.2.2 h5⟩,labels⟩

theorem reference_eq (hf : Valid F) {a : ℕ → D} (ha : Carries F a) (t : Bool)
    (c : Fin 32) (z : ℤ) (nz : z ≠ 0) :
    (F (.inl (t,c,none))).word z = (F (.inl (t,0,none))).word z := by
  obtain ⟨k,u,eq,ho⟩ := depth_of_ne nz
  have e : rowAt F t c k = rowAt F t 0 k := (ha k t).1 c
  have left := (hf (.inl (t,c,none))).2.fits (F _).fits
  have right := (hf (.inl (t,0,none))).2.fits (F _).fits
  rw [left _ k u (by rw [zero_add,eq]) ho, right _ k u (by rw [zero_add,eq]) ho]
  exact congrArg (· ^^ chi u) (congrFun e none)

theorem recover_sample (sg : Sign h) (hf : Valid F)
    (test : Positive T d θ N x F G h) {a : ℕ → D} (ha : Carries F a) (k : ℕ) :
    Check T (a (k+1)) (a (2*(k+1)+3)) (a (2*(k+1)+4)) (a (2*(k+1)+5)) ∧
      (θ (a (k+1)) = true ↔ period N ∣ sampleTime k 1) := by
  let n := sampleTime k 1
  have hn : 0 < n := by unfold n sampleTime; positivity
  obtain ⟨t,zero,parent⟩ : ∃ t, base G h n t = 0 ∧ Depth (base G h n (!t)) (k+1) := by
    rcases G.sample_sums sg k with ⟨r,s⟩ | ⟨s,r⟩
    · exact ⟨false,r,s⟩
    · exact ⟨true,s,r⟩
  let A := F (.inl (t,0,none))
  have eq (c : Fin 32) :
      array (observed F G h n) t c none = rows A.word 0 n c.val := by
    rw [observed_eq hf, zero, reference_eq hf ha]
    · rfl
    · unfold argument
      simp only [zero_add]
      positivity
  have ma := (matches_iff eq 1).mpr (canonical_match ((hf _).2.fits A.fits) k)
  obtain ⟨f,u,v,w,hf',hu,hv,hw,chk,bit⟩ := (test n hn).inspect t 1 ma
  have read (c : Fin 32) (j : ℕ) (hc : Depth ((c.val:ℤ)+1) j) :
      Reads (array (observed F G h n) t c) (a (2*(k+1)+3+j)) := by
    apply reads_at hf ha
    rw [zero, argument,zero_add]
    exact sample_depth hc
  have f' := hf'.unique (reads_at hf ha G h n (!t) 0 (k+1) (parent_depth parent _))
  have u' := (hu 0 ⟨1,rfl,by decide⟩).unique (read 0 0 ⟨1,rfl,by decide⟩)
  have v' := (hv 1 ⟨1,rfl,by decide⟩).unique (read 1 1 ⟨1,rfl,by decide⟩)
  have w' := (hw 3 ⟨1,rfl,by decide⟩).unique (read 3 2 ⟨1,rfl,by decide⟩)
  subst f u v w
  exact ⟨chk,bit.trans (decide_eq_true_iff)⟩

theorem extract (ready : T.Ready d) (hn : 1 ≤ N) (hx : Fits 0 b x) (sg : Sign h)
    (hs : ∀ t, (F t).linear = speed t) (test : Positive T d θ N x F G h) :
    Solution T d θ N := by
  have hf := valid_of_positive hx sg hs test
  obtain ⟨a,pre,ha⟩ := recover hx sg hf test
  have atSample := recover_sample sg hf test ha
  refine ⟨a,(checks_iff_labeling T ready a).mp ⟨pre,(canonical_iff T a).mpr ?_⟩,
    (bit_canonical N hn a θ).mp (fun k => (atSample k).2)⟩
  intro l hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact (atSample k).1

end StrictStability.Simulation
