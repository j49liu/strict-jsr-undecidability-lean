module

public import StrictStability.SimMarks

/-! Realizing the tests by an infinite forward path with its output words
placed at consecutive cuts in genuine paperfolding tracks. -/

@[expose] public section
noncomputable section
namespace StrictStability.Simulation
open Phase Paperfolding Queue

variable {D S Γ : Type} {T : Table D S Γ} {d : Initial D} {θ : D → Bool} {N : ℕ}
  {F : Target D → Phase.Track} {x : ℤ → Bool} {b : Directive}

def cumulative (x : ℤ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => x ((n+1:ℕ):ℤ) ^^ cumulative x n

def control (hx : Fits 0 b x) : Integrated :=
  (from_signs hx (fun n => value (cumulative x n)) (fun _ => value_sign _)
    (by
      intro n hn
      cases n with
      | zero => omega
      | succ n => rw [cumulative, value_xor]; rfl)).integrated

def vertex (x : ℤ → Bool) (N n : ℕ) : Vertex :=
  ⟨cumulative x n,decide ((n:ℤ)%2 ≠ 0),window x n,memory x N n⟩

theorem vertex_update (hx : Fits 0 b x) (N n : ℕ) :
    Update (vertex x N n) (vertex x N (n+1)) (marked N n) := by
  constructor
  · simp [vertex,cumulative,window]
  · rw [Bool.eq_iff_iff]
    simp [vertex]
    omega
  · intro i hi
    simp only [vertex,window,Nat.cast_add,Nat.cast_one]
    congr 1
    omega
  · have sample := (mem_spec hx N n).1
    simpa [vertex,window] using sample
  · exact (mem_spec hx N n).2

def position (hx : Fits 0 b x) (n : ℕ) (t : Target D) :=
  16 * speed t * (n:ℤ) + sum (control hx) 1 n t

theorem position_next (hx : Fits 0 b x) (N n : ℕ) (t : Target D) :
    position hx (n+1) t = position hx n t + (length (vertex x N n) t : ℤ) := by
  have p : value (vertex x N n).p = 1*alt n := by
    by_cases he : (n:ℤ)%2 = 0 <;> simp [vertex,value,alt,he]
  have r : value (vertex x N n).r = (control hx).g 0 n := rfl
  unfold position
  rw [(length_spec _ _).2.2,r,p,sum_step _ (.inl rfl),Nat.cast_succ]
  ring

def DataAt (F : Target D → Phase.Track) (hx : Fits 0 b x) (n : ℕ)
    (t : Target D) (i : Fin 513) := (F t).word (position hx n t + i.val)

def edgeAt (hx : Fits 0 b x) (hf : Valid F)
    (run : Positive T d θ N x F (control hx) 1) (i : ℕ) : Edge T d θ where
  src := vertex x N (i+1)
  dst := vertex x N (i+1+1)
  mark := marked N (i+1)
  data := DataAt F hx (i+1)
  step := vertex_update hx N (i+1)
  pass := by
    have eq : (fun t => DataAt F hx (i+1) t 0) = observed F (control hx) 1 (i+1) := by
      funext t
      simp [DataAt,position,observed,Phase.Track.atTime,(hf t).1]
    rw [eq]
    exact run (i+1) (Nat.succ_pos _)

/-- Natural index zero in the ray represents physical time one. -/
def Ray (T : Table D S Γ) (d : Initial D) (θ : D → Bool) (N : ℕ) :=
  ∃ e : ℕ → Edge T d θ, (∀ i, (e i).dst = (e (i+1)).src) ∧
    (∀ i, (e i).mark = marked N (i+1)) ∧
    ∀ q : Channel D, ∃ (y : ℤ → Bool) (c : Directive) (p : ℕ → ℤ),
      Fits 0 c y ∧ (∀ i, p (i+1) = p i + (emit q (e i)).length) ∧
      ∀ i, emit q (e i) = segment y (p i) (emit q (e i)).length

theorem ray (hn : 1 ≤ N) (sol : Solution T d θ N) : Ray T d θ N := by
  let b : Directive := fun _ => false
  let x := sequence b
  have hx : Fits 0 b x := sequence_fits _
  obtain ⟨F,hf,run⟩ := produce hn hx (control hx) (.inl rfl : Sign 1) sol
  let e := edgeAt hx hf run
  refine ⟨e,fun _ => rfl,fun _ => rfl,?_⟩
  rintro (_|t)
  · refine ⟨x,b,fun i => ((i+1:ℕ):ℤ),hx,?_,?_⟩
    · intro i
      change ((i+1+1:ℕ):ℤ) = ((i+1:ℕ):ℤ) + ((1:ℕ):ℤ)
      omega
    · intro i
      change [window x (i+1) 0] = segment x ((i+1:ℕ):ℤ) 1
      simp [window,segment]
  · refine ⟨(F t).word,(F t).instruction,fun i => position hx (i+1) t,
      (hf _).2.fits (F t).fits,?_,?_⟩
    · intro i
      rw [emit_length]
      exact position_next hx N (i+1) t
    · intro i
      rw [emit_length]
      rfl

end StrictStability.Simulation
