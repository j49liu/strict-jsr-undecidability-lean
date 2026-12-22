module

public import StrictStability.SimAdmit

/-! A single translating filter recenters the genuine physical source and
keeps one common limit of the edge records and mark residue. -/

@[expose] public section
namespace StrictStability.Simulation
open Phase Paperfolding Queue Filter

variable {D S Γ : Type} {T : Table D S Γ} {d : Initial D} {θ : D → Bool} {N : ℕ}
  {ι : Type} {E : ι ≃ Edge T d θ} {x : ℤ → ι}

theorem center_filter (q : Phase2) :
    ∃ f : Ultrafilter ℤ, ∀ k : ℕ, ∀ᶠ t in f, (2:ℤ)^k ∣ q.rep k + t := by
  let g := Filter.map (fun n => -q.rep n) atTop
  refine ⟨Ultrafilter.of g,fun k => ?_⟩
  apply Eventually.filter_mono (Ultrafilter.of_le g)
  apply eventually_map.mpr
  filter_upwards [eventually_ge_atTop k] with n hn
  simpa [sub_eq_add_neg] using Int.dvd_neg.mpr (q.compat k n hn)

theorem source_cut (E : ι ≃ Edge T d θ) (x : ℤ → ι) (i : ℤ) :
    Track.cut (output E none) x i = i := by
  let c := Track.cut (output E none) x
  have next (t : ℤ) : c (t+1) = c t+1 := by
    unfold c
    rw [Track.cut_next]
    rfl
  have add (t : ℤ) (n : ℕ) : c (t+n) = c t+n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← add_assoc,next,ih,add_assoc]
  have hz : c 0 = 0 := rfl
  have hl := add i (-i).toNat
  have hr := add 0 i.toNat
  rw [show i+((-i).toNat:ℤ) = 0+(i.toNat:ℤ) by omega,hr,hz] at hl
  change c i = i
  omega

theorem source_word (r : Track.Reads (output E none) x) :
    ∃ A : Phase.Track, ∀ i, A.word i = (E (x i)).src.view 0 := by
  obtain ⟨y,z,b,h,read⟩ := r
  refine ⟨⟨z,b,y,1,h⟩,?_⟩
  intro i
  have e := read i
  rw [source_cut] at e
  simpa [segment,output,emit] using e

def LimitEdges (E : ι ≃ Edge T d θ) (x : ℤ → ι) (e : ℕ → Edge T d θ)
    (f : Ultrafilter ℤ) : Prop := ∀ n : ℕ, ∀ᶠ t in f, E (x (t+n)) = e n

variable {e : ℕ → Edge T d θ} {f : Ultrafilter ℤ}

theorem limit_residue (he : LimitEdges E x e f)
    (hm : MarkerPath.PeriodicMarks (flag E) (period N - 1) x) :
    Residue (fun n => (e n).mark) N := by
  obtain ⟨r,_,hr⟩ := hm
  have lp : 0 < (period N:ℤ) := by exact_mod_cast period_pos N
  choose a ha using fun t : ℤ => Int.existsUnique_equiv_nat ((r:ℤ)-t) lp
  let slot' (t : ℤ) : Fin (period N) := ⟨a t, by have := (ha t).1; omega⟩
  obtain ⟨p,hp⟩ := finite_choice f slot'
  refine ⟨p.val,p.isLt,fun n => ?_⟩
  obtain ⟨t,te,tp⟩ := ((he n).and hp).exists
  have rel : (p.val:ℤ) ≡ (r:ℤ)-t [ZMOD (period N:ℤ)] := by
    rw [← tp]
    exact (ha t).2
  have now := hr (t+n)
  rw [flag,te,count_period,Int.modEq_iff_dvd] at now
  rw [Int.modEq_iff_dvd] at rel
  constructor
  · intro mark
    convert Int.dvd_sub rel (now.mp mark) using 1
    ring
  · intro hd
    apply now.mpr
    convert Int.dvd_sub rel hd using 1
    ring

theorem limit_source (he : LimitEdges E x e f)
    (chain : ∀ t, (ends E (x t)).2 = (ends E (x (t+1))).1)
    (A : Phase.Track) (word : ∀ i, A.word i = (E (x i)).src.view 0)
    (zero : ∀ k : ℕ, ∀ᶠ t in f, (2:ℤ)^k ∣ A.phase.rep k + t) :
    (∀ n, (e n).dst = (e (n+1)).src) ∧
    ∃ (y : ℤ → Bool) (b : Directive), Fits 0 b y ∧ ∀ n : ℕ, (e n).src.view 0 = y n := by
  constructor
  · intro n
    obtain ⟨t,a,b⟩ := ((he n).and (he (n+1))).exists
    rw [← a,← b,Nat.cast_succ,← add_assoc]
    exact chain _
  obtain ⟨B,_,hy,hz⟩ := A.limit f id
  have centered : Centered B.phase := by
    intro k
    obtain ⟨_,ht,he'⟩ := ((zero k).and (hz k)).exists
    simpa [Vanishes] using Int.dvd_sub ht he'
  refine ⟨_,_,centered.fits B.fits,fun n => ?_⟩
  obtain ⟨t,et,yt⟩ := ((he n).and (hy n)).exists
  rw [← yt, ← et,word]
  rfl

theorem control_limit {y : ℤ → Bool} {b : Directive} (hy : Fits 0 b y)
    (up : ∀ n, Update (e n).src (e (n+1)).src (e n).mark)
    (ye : ∀ n : ℕ, (e n).src.view 0 = y n) :
    ∃ (G : Integrated) (h : ℤ), Sign h ∧ (∀ n, value (e n).src.r = G.g 0 n) ∧
      (∀ n : ℕ, value (e n).src.p = h*alt n) := by
  let r := fun n => value (e n).src.r
  have step (n : ℕ) (hn : 0 < n) : r n = value (y n)*r (n-1) := by
    cases n with
    | zero => omega
    | succ n =>
      unfold r
      rw [(up n).control,ye,value_xor]
      rfl
  let G := (from_signs hy r (fun _ => value_sign _) step).integrated
  refine ⟨G,value (e 0).src.p,value_sign _,fun _ => rfl,?_⟩
  intro n
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    have neg (s : Bool) : value (!s) = -value s := by cases s <;> decide
    rw [(up n).toggle,neg,ih]
    unfold alt
    by_cases hn : (n:ℤ)%2 = 0
    · simp [hn,show ((n:ℤ)+1)%2 ≠ 0 by omega]
    · simp [hn,show ((n:ℤ)+1)%2 = 0 by omega]


theorem limit_target (he : LimitEdges E x e f) {G : Integrated} {h : ℤ} (sg : Sign h)
    (r : ∀ n, value (e n).src.r = G.g 0 n) (p : ∀ n : ℕ, value (e n).src.p = h*alt n)
    (t : Target D) (read : Track.Reads (output E (some t)) x) :
    ∃ B : Phase.Track, B.linear = speed t ∧
      ∀ n : ℕ, (e n).data t 0 = B.atTime n (sum G h n t) := by
  obtain ⟨y,q,b,hq,put⟩ := read
  let A : Phase.Track := ⟨q,b,y,speed t,hq⟩
  let pos := Track.cut (output E (some t)) x
  obtain ⟨B,linear,word,_⟩ := A.limit f pos
  have cut (n : ℕ) : ∀ᶠ s in f,
      pos (s+n) = pos s + (16*B.linear*n + sum G h n t) := by
    induction n with
    | zero => simp [sum_zero]
    | succ n ih =>
      filter_upwards [ih,he n] with s eq et
      rw [Nat.cast_succ, ← add_assoc,show pos (s+n+1) = pos (s+n) +
          (output E (some t) (x (s+n))).length from Track.cut_next _ _ _,
        output,et,emit_length,(length_spec _ _).2.2,r,p,eq,sum_step _ sg,linear]
      dsimp only [A]
      ring
  refine ⟨B,linear,fun n => ?_⟩
  obtain ⟨s,es,cs,ws⟩ :=
    ((he n).and ((cut n).and (word (16*B.linear*n + sum G h n t)))).exists
  have now : A.word (pos (s+n)) = (E (x (s+n))).data t 0 := emit_head (put _)
  rw [cs,es,ws] at now
  exact now.symm

theorem solution_of_admissible [Fintype D] (ready : T.Ready d) (hn : 1 ≤ N)
    (path : MarkerPath.Admissible (ends E) (flag E) (period N - 1) (tracks E)) :
    Solution T d θ N := by
  obtain ⟨x,chain,mk,physical⟩ := path
  obtain ⟨A,word⟩ := source_word (physical _ (mem_tracks E none))
  obtain ⟨f,zero⟩ := center_filter A.phase
  choose e he using fun n : ℕ => finite_choice f (fun s => E (x (s+n)))
  have limit : LimitEdges E x e f := he
  obtain ⟨next,y,b,hy,ye⟩ := limit_source limit chain A word zero
  have up (n : ℕ) : Update (e n).src (e (n+1)).src (e n).mark := by
    rw [← next]
    exact (e n).step
  have mark := marks_centered hy up ye (limit_residue limit mk)
  obtain ⟨G,h,sg,r,p⟩ := control_limit hy up ye
  choose F lin data using fun t => limit_target limit sg r p t (physical _ (mem_tracks E (some t)))
  apply extract ready hn hy sg lin (G := G)
  intro n _
  have w : (e n).src.view = window y n := by
    funext i
    have sh := shift_view (fun n => (e n).src) (fun j => (up j).look) n i
    exact sh.trans ((ye (n+i.val)).trans (by simp [window]))
  have v : (fun t => (e n).data t 0) = observed F G h n := funext fun t => data t n
  rw [← mark,← w,← v]
  exact (e n).pass

theorem admissible_iff_solution [Fintype D] [Finite ι] (E : ι ≃ Edge T d θ)
    (ready : T.Ready d) (hn : 1 ≤ N) :
    MarkerPath.Admissible (ends E) (flag E) (period N - 1) (tracks E) ↔ Solution T d θ N :=
  ⟨solution_of_admissible ready hn,fun h => admit_ray E (ray hn h)⟩

end StrictStability.Simulation
