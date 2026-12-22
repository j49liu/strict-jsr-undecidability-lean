module

public import StrictStability.SimRealize

/-! The finite graph. Vertices retain the two control signs, a bounded
source window and the next four marked signs. Edges carry the outputs. -/

@[expose] public section
namespace StrictStability.Simulation
open Phase Paperfolding Queue

structure Vertex where
  r : Bool
  p : Bool
  view : View
  mem : Fin 4 → Bool

instance : Finite Vertex :=
  Finite.of_injective (fun v => (v.r,v.p,v.view,v.mem)) (by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
    simp)

def Shifts {n : ℕ} (w z : Fin n → Bool) : Prop :=
  ∀ i : ℕ, ∀ h : i+1 < n, w ⟨i+1,h⟩ = z ⟨i,by omega⟩

def Change (w : Fin 4 → Bool) := w 2 ≠ w 0 ∨ w 3 ≠ w 1

structure Update (s t : Vertex) (m : Bool) : Prop where
  control : t.r = (t.view 0 ^^ s.r)
  toggle : t.p = !s.p
  look : Shifts s.view t.view
  sample : m = true → s.mem 0 = s.view 0 ∧ Change s.mem ∧ Shifts s.mem t.mem
  keep : m ≠ true → t.mem = s.mem

variable {D S Γ : Type} {T : Table D S Γ} {d : Initial D} {θ : D → Bool}

def inc (r p : ℤ) : Target D → ℤ
  | .inl (false,_,_) => r
  | .inl (true,_,_) => p*r
  | .inr false => (r+p*r)/2
  | .inr true => (r-p*r)/2

def length (s : Vertex) (t : Target D) : ℕ :=
  (16*speed t + inc (value s.r) (value s.p) t).toNat

theorem length_spec (s : Vertex) (t : Target D) :
    0 < length s t ∧ length s t ≤ 513 ∧
    (length s t : ℤ) = 16*speed t + inc (value s.r) (value s.p) t := by
  have range : 1 ≤ speed t ∧ speed t ≤ 32 := by
    rcases t with ⟨_,c,_⟩ | _ <;> simp only [speed] <;> omega
  have small : -1 ≤ inc (value s.r) (value s.p) t ∧ inc (value s.r) (value s.p) t ≤ 1 := by
    rcases t with ⟨_|_,_,_⟩ | (_|_) <;> cases s.r <;> cases s.p <;> norm_num [inc,value]
  unfold length
  omega

structure Edge (T : Table D S Γ) (d : Initial D) (θ : D → Bool) where
  src : Vertex
  dst : Vertex
  mark : Bool
  data : Target D → Fin 513 → Bool
  step : Update src dst mark
  pass : Tests T d θ mark src.view (fun t => data t 0)

instance [Fintype D] : Finite (Edge T d θ) :=
  Finite.of_injective (fun e => (e.src,e.dst,e.mark,e.data)) (by
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
    simp)

abbrev Channel (D : Type) := Option (Target D)

def emit (q : Channel D) (e : Edge T d θ) : List Bool :=
  match q with
  | none => [e.src.view 0]
  | some t => List.ofFn fun i : Fin (length e.src t) =>
      e.data t ⟨i.val,lt_of_lt_of_le i.isLt (length_spec _ _).2.1⟩

theorem emit_length (t : Target D) (e : Edge T d θ) :
    (emit (some t) e).length = length e.src t := List.length_ofFn

theorem emit_nonempty (q : Channel D) (e : Edge T d θ) : emit q e ≠ [] := by
  cases q with
  | none => simp [emit]
  | some t => exact List.length_pos_iff.mp (by rw [emit_length]; exact (length_spec _ _).1)

theorem emit_head {t : Target D} {e : Edge T d θ} {y : ℤ → Bool} {i : ℤ}
    (h : segment y i (emit (some t) e).length = emit (some t) e) :
    y i = e.data t 0 := by
  rw [emit_length] at h
  simpa using congrFun (List.ofFn_injective h) ⟨0,(length_spec _ _).1⟩

variable {ι : Type} (E : ι ≃ Edge T d θ)

def ends (a : ι) := ((E a).src,(E a).dst)
def flag (a : ι) := (E a).mark
def output (q : Channel D) (a : ι) := emit q (E a)

noncomputable def tracks [Fintype D] : List (ι → List Bool) :=
  (Finset.univ : Finset (Channel D)).toList.map (output E)

theorem mem_tracks [Fintype D] (q : Channel D) : output E q ∈ tracks E :=
  List.mem_map.mpr ⟨q,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩

theorem tracks_nonempty [Fintype D] : tracks E ≠ [] := by
  intro h
  have := mem_tracks E none
  rw [h] at this
  contradiction

theorem outputs_nonempty [Fintype D] : ∀ l ∈ tracks E, ∀ i, l i ≠ [] := by
  intro l hl i
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
  exact emit_nonempty _ _

theorem shift_view (s : ℕ → Vertex) (h : ∀ n, Shifts (s n).view (s (n+1)).view)
    (n : ℕ) (i : Fin 8192) : (s n).view i = (s (n+i.val)).view 0 := by
  rcases i with ⟨i,hi⟩
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [h n i hi, ih (n+1) (by omega)]
    simp only [show n+1+i = n+(i+1) by omega]

theorem sum_step (G : Integrated) {h : ℤ} (sg : Sign h) (n : ℕ) (t : Target D) :
    sum G h (n+1) t = sum G h n t + inc (G.g 0 n) (h*alt n) t := by
  rcases t with ⟨_|_,_,_⟩ | (_|_)
  · exact G.R_next n
  · exact G.T_next h n
  · exact (G.UV_next h sg n).1
  · exact (G.UV_next h sg n).2

theorem sum_zero (G : Integrated) (h : ℤ) (t : Target D) : sum G h 0 t = 0 := by
  rcases t with ⟨_|_,_,_⟩ | (_|_) <;>
    simp [sum,Integrated.U,Integrated.V,Integrated.R,Integrated.T,Integrated.S,
      Integrated.D,Integrated.E,Integrated.O]

end StrictStability.Simulation
