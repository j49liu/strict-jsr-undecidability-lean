module

public import StrictStability.PhaseSync
public import StrictStability.Compact
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Recenter actual two-sided observations. Ultrafilters select a simultaneous
limit of the translated target phases and the discrete sign sequences. -/

@[expose] public section
namespace StrictStability.Phase
open Paperfolding Filter

theorem finite_choice {I : Type} [Finite I] (f : Ultrafilter ℤ) (v : ℤ → I) :
    ∃ y, ∀ᶠ t in f, v t = y :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)

theorem sign_limit (f : Ultrafilter ℤ) (r : ℤ → ℤ) (hr : ∀ t, Sign (r t)) :
    ∃ s : ℕ → ℤ, (∀ n, Sign (s n)) ∧ ∀ n : ℕ, ∀ᶠ t in f, r (t+n) = s n := by
  choose a ha using fun n : ℕ => finite_choice f (fun t => decide (r (t+n) = -1))
  refine ⟨fun n => value (a n), fun _ => value_sign _, fun n => ?_⟩
  filter_upwards [ha n] with t ht
  rw [← ht]
  rcases hr (t+n) with h | h <;> simp [h, value]

theorem Track.limit (A : Track) (f : Ultrafilter ℤ) (pos : ℤ → ℤ) :
    ∃ B : Track, B.linear = A.linear ∧
      (∀ i, ∀ᶠ t in f, A.word (pos t+i) = B.word i) ∧
      (∀ k, ∀ᶠ t in f, (2:ℤ)^k ∣ A.phase.rep k + pos t - B.phase.rep k) := by
  choose y hy using fun i => finite_choice f (fun t => A.word (pos t+i))
  choose z hz using fun k => finite_choice f (fun t => residue (A.phase.rep k + pos t) k)
  have close (k : ℕ) : ∀ᶠ t in f, (2:ℤ)^k ∣ A.phase.rep k + pos t - (z k).val := by
    filter_upwards [hz k] with t ht
    rw [← ht]
    exact residue_dvd _ k
  have compat (i j : ℕ) (le : i ≤ j) : (2:ℤ)^i ∣ (z j).val - ((z i).val : ℤ) := by
    obtain ⟨t, hi, hj⟩ := ((close i).and (close j)).exists
    have sum := Int.dvd_add hi (A.phase.compat i j le)
    convert Int.dvd_sub sum ((pow_dvd_pow (2:ℤ) le).trans hj) using 1
    ring
  let phase : Phase2 := ⟨fun i => (z i).val, compat⟩
  have fit : Fits2 phase A.instruction y := by
    intro i k u h odd
    obtain ⟨t, he, ht⟩ := ((hy i).and (close (k+2))).exists
    rw [← he]
    apply A.fits _ _ _ _ odd
    change (2:ℤ)^(k+2) ∣ (z (k+2)).val + i - 2^k*u at h
    convert Int.dvd_add ht h using 1
    ring
  exact ⟨⟨phase,A.instruction,y,A.linear,fit⟩,rfl,hy,close⟩

/-- All integer cuts are allowed, with no prescribed cut at the origin. -/
def Speeds (A : Track) (pos inc : ℤ → ℤ) : Prop :=
  ∀ t, pos (t+1) = pos t + 16*A.linear + inc t

theorem track_limit (A : Track) (f : Ultrafilter ℤ) (pos inc : ℤ → ℤ) (v : ℕ → ℤ)
    (h : Speeds A pos inc) (hv : ∀ n : ℕ, ∀ᶠ t in f, inc (t+n) = v n) :
    ∃ (B : Track) (q : ℕ → ℤ), Advances B q v ∧
      (∀ n : ℕ, ∀ᶠ t in f, A.word (pos (t+n)) = B.word (q n)) ∧
      (Centered B.phase → ∀ k : ℕ, ∀ᶠ t in f, (2:ℤ)^k ∣ A.phase.rep k + pos t) := by
  obtain ⟨B, linear, hy, hz⟩ := A.limit f pos
  let q : ℕ → ℤ := Nat.rec 0 (fun n p => p + 16*B.linear + v n)
  have cuts (n : ℕ) : ∀ᶠ t in f, pos (t+n) = pos t + q n := by
    induction n with
    | zero => simp [q]
    | succ n ih =>
      filter_upwards [ih, hv n] with t ht he
      rw [Nat.cast_succ, ← add_assoc, h, ht, he]
      change _ = pos t + (q n + 16*B.linear + v n)
      rw [linear]
      ring
  refine ⟨B, q, ⟨rfl,fun _ => rfl⟩, ?_, ?_⟩
  · intro n
    filter_upwards [cuts n, hy (q n)] with t ht he
    rw [ht, he]
  · intro zero k
    filter_upwards [hz k] with t ht
    simpa using Int.dvd_add ht (zero k)

/-- The four tracks are read from a common two-sided history of state signs.
The linear coefficient on each target is allowed to differ. -/
structure History (X A B C D : Track) (iR iT iU iV r p : ℤ → ℤ) : Prop where
  rsign : ∀ i, Sign (r i)
  psign : ∀ i, Sign (p i)
  step : ∀ i, r i = value (X.word i) * r (i-1)
  parity : ∀ i, p (i+1) = -p i
  speedR : Speeds A iR r
  speedT : Speeds B iT (fun i => p i*r i)
  speedU : Speeds C iU (fun i => (r i + p i*r i)/2)
  speedV : Speeds D iV (fun i => (r i - p i*r i)/2)
  test : ∀ n, X.word n = (A.word (iR n) ^^ B.word (iT n)) ∨
    X.word n = (C.word (iU n) ^^ D.word (iV n))

variable {X A B C D : Track} {iR iT iU iV r p : ℤ → ℤ}

/-- Simultaneous divisibility of the four translated target positions. -/
def Aligned (A B C D : Track) (iR iT iU iV : ℤ → ℤ) (k : ℕ) (t : ℤ) : Prop :=
  (2:ℤ)^k ∣ A.phase.rep k + iR t ∧ (2:ℤ)^k ∣ B.phase.rep k + iT t ∧
  (2:ℤ)^k ∣ C.phase.rep k + iU t ∧ (2:ℤ)^k ∣ D.phase.rep k + iV t

theorem History.limit (H : History X A B C D iR iT iU iV r p) (f : Ultrafilter ℤ)
    (zero : ∀ k : ℕ, ∀ᶠ t in f, (2:ℤ)^k ∣ X.phase.rep k + t) (k : ℕ) :
    ∀ᶠ t in f, Aligned A B C D iR iT iU iV k t := by
  obtain ⟨Y, _, hy, hz⟩ := X.limit f id
  have center : Centered Y.phase := by
    intro j
    obtain ⟨t, ht, he⟩ := ((zero j).and (hz j)).exists
    simpa [Vanishes] using Int.dvd_sub ht he
  obtain ⟨s, sg, hs⟩ := sign_limit f r H.rsign
  obtain ⟨q, qg, hq⟩ := sign_limit f p H.psign
  have next (n : ℕ) (hn : 0 < n) : s n = value (Y.word n) * s (n-1) := by
    obtain ⟨t, he, hp, hw⟩ := ((hs n).and ((hs (n-1)).and (hy n))).exists
    simp only [id_eq] at hw
    rw [← he, ← hp, ← hw, H.step, show t + (n:ℤ) - 1 = t + ((n-1:ℕ):ℤ) by omega]
  have parity (n : ℕ) : q (n+1) = -q n := by
    obtain ⟨t, he, hp⟩ := ((hq (n+1)).and (hq n)).exists
    rw [← he, ← hp, Nat.cast_succ, ← add_assoc, H.parity]
  obtain ⟨A', a, ar, ay, az⟩ := track_limit A f iR r s H.speedR hs
  obtain ⟨B', b, br, by', bz⟩ := track_limit B f iT _ (fun i => q i*s i) H.speedT (by
    intro n
    filter_upwards [hs n, hq n] with t h1 h2
    exact congrArg₂ (· * ·) h2 h1)
  obtain ⟨C', c, cr, cy, cz⟩ := track_limit C f iU _ (fun i => (s i+q i*s i)/2) H.speedU (by
    intro n
    filter_upwards [hs n, hq n] with t h1 h2
    rw [h1, h2])
  obtain ⟨D', d, dr, dy, dz⟩ := track_limit D f iV _ (fun i => (s i-q i*s i)/2) H.speedV (by
    intro n
    filter_upwards [hs n, hq n] with t h1 h2
    rw [h1, h2])
  have tests (n : ℕ) (_ : 0 < n) :
      Y.word n = (A'.word (a n) ^^ B'.word (b n)) ∨
      Y.word n = (C'.word (c n) ^^ D'.word (d n)) := by
    obtain ⟨t,hx,ha,hb,hc,hd⟩ :=
      ((hy n).and ((ay n).and ((by' n).and ((cy n).and (dy n))))).exists
    rw [← hx, ← ha, ← hb, ← hc, ← hd]
    exact H.test (t+n)
  obtain ⟨ha,hb,hc,hd⟩ :=
    synchronize (center.fits Y.fits) s q sg (qg 0) next parity ar br cr dr tests
  exact (az ha k).and ((bz hb k).and ((cz hc k).and (dz hd k)))

/-- Recentring conclusion of Proposition 4.1, for arbitrary limits of
translation times (in particular, along sequences). -/
theorem History.recenter (H : History X A B C D iR iT iU iV r p) (f : Filter ℤ)
    (zero : ∀ k : ℕ, ∀ᶠ t in f, (2:ℤ)^k ∣ X.phase.rep k + t) (k : ℕ) :
    ∀ᶠ t in f, Aligned A B C D iR iT iU iV k t := by
  by_contra bad
  let failures := {t | ¬ Aligned A B C D iR iT iU iV k t}
  let g := f ⊓ principal failures
  have : NeBot g := frequently_iff_neBot.mp (not_eventually.mp bad)
  let u := Ultrafilter.of g
  have le : (u : Filter ℤ) ≤ f := (Ultrafilter.of_le g).trans inf_le_left
  have yes := H.limit u (fun n => (zero n).filter_mono le) k
  have no : ∀ᶠ t in u, ¬ Aligned A B C D iR iT iU iV k t := by
    apply Eventually.filter_mono ((Ultrafilter.of_le g).trans
      (inf_le_right : g ≤ principal failures))
    exact eventually_principal.mpr fun _ ht => ht
  obtain ⟨_, a, b⟩ := (yes.and no).exists
  exact b a

end StrictStability.Phase
