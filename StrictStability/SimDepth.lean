module

public import StrictStability.SimRules

/-! Positive-time arithmetic and the passage from observed signs to labels. -/

@[expose] public section
namespace StrictStability.Simulation
open Phase Paperfolding Queue

theorem classify (n : ℕ) (hn : 0 < n) :
    ∃ k u : ℕ, u%2 = 1 ∧ (n = 4^k*u ∨ n = sampleTime k u) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases odd : n%2 = 1
    · exact ⟨0,n,odd,Or.inl (by simp)⟩
    by_cases twice : n%4 = 2
    · exact ⟨0,n/2,by omega,Or.inr (by simp [sampleTime]; omega)⟩
    obtain ⟨k,u,hu,h⟩ := ih (n/4) (by omega) (by omega)
    refine ⟨k+1,u,hu,?_⟩
    unfold sampleTime at *
    rw [pow_succ',mul_assoc,mul_assoc]
    omega

theorem even_depth (k u : ℕ) (hu : u%2 = 1) : Depth ((4^k*u:ℕ):ℤ) (2*k) := by
  refine ⟨u,?_,by omega⟩
  push_cast
  rw [pow_mul]
  rfl

theorem depth_of_ne {z : ℤ} (hn : z ≠ 0) : ∃ k, Depth z k := by
  have bad : ¬ (2:ℤ)^z.natAbs ∣ z := by
    intro hd
    apply hn
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self
  obtain ⟨k,_,hk⟩ := lower_depth bad
  exact ⟨k,hk⟩

theorem base_even (G : Integrated) {h : ℤ} (sg : Sign h) (k u : ℕ) (hu : u%2 = 1)
    (t : Bool) : Depth (base G h (4^k*u) t) k := by
  obtain ⟨a,b,ha,hb,ord⟩ := G.scale_RT h sg k
  obtain ⟨s,d,_⟩ := G.odd_character (2*k) u hu
  have mk {a w : ℤ} (ha : Sign a) (hw : w%2 ≠ 0) : Depth (2^k*a*w) k :=
    ⟨a*w,mul_assoc _ _ _,odd_mul (by unfold Sign at ha; omega) hw⟩
  rcases ord with e | e <;> have eq := e u <;> dsimp only at eq
  · cases t
    · simp only [base, Bool.false_eq_true, ↓reduceIte, eq.1]; exact mk ha s
    · simp only [base, ↓reduceIte, eq.2]; exact mk hb d
  · cases t
    · simp only [base, Bool.false_eq_true, ↓reduceIte, eq.1]; exact mk ha d
    · simp only [base, ↓reduceIte, eq.2]; exact mk hb s

theorem other_depth (G : Integrated) {h : ℤ} (sg : Sign h) (k u : ℕ) (hu : u%2 = 1)
    (t : Bool) (hd : (2:ℤ)^(2*(k+1)+3) ∣ base G h (sampleTime k u) t) :
    Depth (base G h (sampleTime k u) (!t)) (k+1) := by
  have hp := G.parities (2*k) (2*u)
  have dh := (pow_dvd_pow (2:ℤ) (by omega : k+2 ≤ 2*(k+1)+3)).trans hd
  obtain ⟨a,b,ha,hb,ord⟩ := G.scale_RT h sg k
  have transfer {a b x y : ℤ} (ha : Sign a) (hb : Sign b)
      (hy : (x+y)%4 = 2) (hx : (2:ℤ)^(k+2) ∣ 2^k*a*x) :
      Depth (2^k*b*y) (k+1) := by
    rw [pow_add, mul_assoc, Int.mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))] at hx
    have hy' : y%4 = 2 := by
      rcases ha with rfl | rfl <;> norm_num at hx <;> omega
    refine ⟨b*(y/2),?_,odd_mul (by unfold Sign at hb; omega) (by omega)⟩
    rw [pow_succ, mul_assoc (2^k) 2, mul_left_comm 2 b,
      show 2*(y/2) = y by omega, mul_assoc]
  have sums : (G.S (2*k) (2*u)+G.D (2*k) (2*u))%4 = 2 := by
    unfold Integrated.S Integrated.D
    omega
  have other : (G.D (2*k) (2*u)+G.S (2*k) (2*u))%4 = 2 := by rw [add_comm]; exact sums
  rcases ord with e | e <;> have eq := e (2*u) <;> dsimp only at eq <;> cases t <;>
    simp only [base,sampleTime,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,eq.1,eq.2] at dh ⊢
  · exact transfer ha hb sums dh
  · exact transfer hb ha other dh
  · exact transfer ha hb other dh
  · exact transfer hb ha sums dh

variable {D : Type} {F : Target D → Phase.Track}

def rowAt (F : Target D → Phase.Track) (t : Bool) (c : Fin 32) (k : ℕ) : Row D :=
  fun i => (F (.inl (t,c,i))).instruction k

def Carries (F : Target D → Phase.Track) (a : ℕ → D) :=
  ∀ k t, Uniform (fun c => rowAt F t c k) (a k)

theorem even_read (hf : Valid F) (G : Integrated) {h : ℤ} (sg : Sign h)
    (k u : ℕ) (hu : u%2 = 1) (t : Bool) (a : D) :
    Uniform (array (observed F G h (4^k*u)) t) a ↔
      Uniform (fun c => rowAt F t c k) a := by
  obtain ⟨r,hr,ho⟩ := base_even G sg k u hu t
  have eq (c : Fin 32) :
      array (observed F G h (4^k*u)) t c = fun i => rowAt F t c k i ^^ chi r := by
    funext i
    unfold array observed
    rw [base_eq,hr, ← mul_one ((2:ℤ)^k)]
    rw [Phase.Track.read_centered _ k (hf _).2 1 (.inl rfl) u r (by omega)]
    simp [fold,ho,rowAt]
  unfold Uniform
  simp only [eq,reads_twist]
  have iff (c : Fin 32) :
      (fun i => rowAt F t c k i ^^ chi r) = (fun i => rowAt F t 0 k i ^^ chi r) ↔
        rowAt F t c k = rowAt F t 0 k := by
    rw [funext_iff,funext_iff]
    exact forall_congr' fun i => by cases chi r <;> simp
  simp only [iff]

theorem reads_at (hf : Valid F) {a : ℕ → D} (ha : Carries F a) (G : Integrated) (h : ℤ)
    (n : ℕ) (t : Bool) (c : Fin 32) (k : ℕ) (hd : Depth (argument (base G h n t) n c) k) :
    Reads (array (observed F G h n) t c) (a k) := by
  obtain ⟨u,eq,ho⟩ := hd
  have read : array (observed F G h n) t c = fun i => rowAt F t c k i ^^ chi u := by
    funext i
    rw [observed_eq hf]
    exact (hf _).2.fits (F _).fits _ k _ (by rw [zero_add]; exact eq) ho
  have hc : rowAt F t c k = rowAt F t 0 k := (ha k t).1 c
  rw [read,reads_twist,hc]
  exact (ha k t).2

end StrictStability.Simulation
