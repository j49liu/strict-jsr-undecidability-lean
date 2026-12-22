module

public import StrictStability.Dyadic
public import StrictStability.FoldingMatrix

/-!
# Folding and unfolding of finite paperfolding factors

A segment starting at an odd argument alternates on every other sign.
Removing that parity yields another paperfolding factor. Conversely an
alternating parity in either orientation may be inserted into any factor.
-/

@[expose] public section

namespace StrictStability.Paperfolding

open Phase Folding

private theorem segment_cons (x : ℤ → Bool) (a : ℤ) (n : ℕ) :
    segment x a (n+1) = x a :: segment x (a+1) n := by
  rw [Nat.add_comm, segment_add]
  simp [segment]

variable {z : ℤ} {b : Directive} {x : ℤ → Bool}

def removed (x : ℤ → Bool) (a : ℤ) (i : ℤ) := x (2*i + (a+1))

theorem removed_tail (x : ℤ → Bool) (a : ℤ) (n : ℕ) :
    segment (removed x a) (0+1) n = segment (removed x (a+2)) 0 n := by
  unfold segment
  apply congrArg List.ofFn
  funext i
  unfold removed
  congr 1
  ring

theorem Fits.insert_segment (h : Fits z b x) (a : ℤ) (ha : (z+a)%2 ≠ 0) (n : ℕ) :
    insertSigns (x a) (segment (removed x a) 0 n) = segment x a (2*n) := by
  induction n generalizing a with
  | zero => simp [segment, insertSigns]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, segment_cons, insertSigns, removed_tail,
        segment_cons, segment_cons, ← h.shallow a ha, ih (a+2) (by omega)]
    simp [removed, show a+1+1 = a+2 by omega]

theorem Fits.surround_segment (h : Fits z b x) (a : ℤ) (ha : (z+a)%2 ≠ 0) (n : ℕ) :
    surround (x a) (segment (removed x a) 0 n) = segment x a (2*n+1) := by
  induction n generalizing a with
  | zero => simp [segment, surround]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, segment_cons, surround, removed_tail,
        segment_cons, segment_cons, ← h.shallow a ha, ih (a+2) (by omega)]
    simp [removed, show a+1+1 = a+2 by omega]

/-- Every four consecutive sites include a plus in the shallow parity. -/
theorem Fits.previous_plus (h : Fits z b x) :
    ∃ a : ℤ, -3 ≤ a ∧ a ≤ 0 ∧ (z+a)%2 ≠ 0 ∧ x a = false := by
  let r := -((z+1)%2)
  have hr : -1 ≤ r ∧ r ≤ 0 ∧ (z+r)%2 ≠ 0 := by dsimp [r]; omega
  cases he : x r with
  | false => exact ⟨r, by omega, hr.2.1, hr.2.2, he⟩
  | true =>
    have hf := h.shallow (r-2) (by omega)
    rw [show r-2+2=r by omega, he] at hf
    exact ⟨r-2, by omega, by omega, by omega, by simpa using hf.symm⟩

theorem factor_extends : ExtendsIntoFold Factor := by
  rintro w ⟨z,b,x,h,hw⟩ _
  obtain ⟨a,ha,ha',hz,hx⟩ := h.previous_plus
  let m := 2*((w.length+(-a).toNat+3)/4)
  let v := segment (removed x a) 0 m
  have hv : v.length = m := segment_length _ _ _
  have hf : Factor v := by
    refine ⟨_, _, removed x a, h.half (a := a+1) (by omega), ?_⟩
    rw [hv]
  refine ⟨v,hf,by dsimp [m] at hv; omega,?_,?_⟩
  · rw [hv]
    exact even_two_mul _
  · have hi := h.insert_segment a hz m
    rw [hx] at hi
    change w <:+: insertSigns false (segment (removed x a) 0 m)
    rw [hi, ← hw]
    exact segment_infix x ha' (by dsimp [m]; omega)

/-- Insert an alternating parity starting at the prescribed sign.
At odd sites the new sequence reads the original sequence. -/
def interleave (z : ℤ) (x : ℤ → Bool) (s : Bool) (i : ℤ) : Bool :=
  if i%2 = 0 then (s ^^ chi (2*z-1)) ^^ chi (2*z-1+i) else x ((i-1)/2)

def prepend (z : ℤ) (b : Directive) (s : Bool) : Directive
  | 0 => s ^^ chi (2*z-1)
  | k+1 => b k

theorem Fits.interleave (h : Fits z b x) (s : Bool) :
    Fits (2*z-1) (prepend z b s) (interleave z x s) := by
  intro i k r he hr
  cases k with
  | zero =>
    simp only [pow_zero, one_mul] at he
    have hi : i%2 = 0 := by omega
    simp only [Paperfolding.interleave, hi, ite_true, he, prepend]
  | succ k =>
    rw [pow_succ', mul_assoc] at he
    have hi : i%2 ≠ 0 := by omega
    simp only [Paperfolding.interleave, hi, ite_false, prepend]
    apply h _ k r _ hr
    omega

theorem removed_interleave (z : ℤ) (x : ℤ → Bool) (s : Bool) :
    removed (interleave z x s) 0 = x := by
  funext i
  unfold removed interleave
  have hi : (2*i+(0+1))%2 ≠ 0 := by omega
  simp only [hi, ite_false, show (2*i+(0+1)-1)/2 = i by omega]

theorem factor_surround (s : Bool) (w : Signs) (hw : Factor w) :
    Factor (surround s w) := by
  obtain ⟨z,b,x,h,hx⟩ := hw
  have h' := h.interleave s
  have hs := h'.surround_segment 0 (by omega) w.length
  have hz : interleave z x s 0 = s := by simp [interleave]
  rw [removed_interleave, hx, hz] at hs
  refine ⟨_, _, _, h', ?_⟩
  rw [hs, segment_length]

theorem factor_empty : Factor [] := by
  have he := extend (z := 0) (b := fun _ => false) (x := fun _ => false)
    (n := 0) (by intro i h₀ hn; omega)
  simpa [segment] using he

theorem factor_closed : ClosedFolding Factor :=
  ⟨factorial, factor_empty, factor_surround⟩

/-- The analytic matrix estimates and the cut count imply the graph
detector for the actual paperfolding language. -/
theorem detects {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : ℕ → Bool → Matrix d d ℝ} {loss : ℕ → Signs → ℝ} {C : ℝ}
    (h : MatrixEstimates A loss C) (hc : FewCuts loss) :
    Detects (A 0) Factor :=
  h.detects factor_closed hc factor_extends

end StrictStability.Paperfolding
