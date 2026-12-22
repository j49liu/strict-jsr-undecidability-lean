module

public import StrictStability.FoldingSquareBase

/-! Polynomial symmetric-square factors over any characteristic-zero
field. All variable powers have nonnegative integer exponents, including
the entries originating from a² divided by the parameter. -/

@[expose] public section
noncomputable section
namespace StrictStability.Folding.Square
open Matrix

variable {R S : Type} [CommRing R] [CommRing S]

def start (R : Type) [CommRing R] : Triple R := !![1,1,0; 4,-4,0; 0,0,1]
def finish (h e : R) : Triple R := !![h,e,0; h,-e,0; 0,0,1]

/-- Parameters r,t here denote the squares of the two half-sums. -/
def body (s x r t a v g : R) : Triple R :=
  !![r+t+a, 2*r*t, -2*s*v*t;
     2, r+t-a, -2*s*v;
     2*s*x, 2*s*r*x, g-a]

def middle (m : ℕ) (s k c ω x : R) : Triple R :=
  let z := x^(2*m)*ω
  let g := (1-k)*z
  body s x ((1+2*g)*c) ((1-2*g)*c) (k*z) (k*(x^(2*m-1)*ω)) g

def form (m : ℕ) (s k c h e ω x : R) : Triple R :=
  finish h e * middle m s k c ω x * start R

theorem form_map (m : ℕ) (s k c h e ω x : R) (f : R →+* S) :
    (form m s k c h e ω x).map f =
      form m (f s) (f k) (f c) (f h) (f e) (f ω) (f x) := by
  unfold form
  rw [Matrix.map_mul,Matrix.map_mul]
  have first : (finish h e).map f = finish (f h) (f e) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [finish]
  have last : (start R).map f = start S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [start,map_ofNat]
  rw [first,last]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [middle,body,map_ofNat]

variable {K L : Type} [Field K] [Field L]

def matrix (half : Bool) (m : ℕ) (ω x : K) (b : Bool) : Triple K :=
  form m (if b then -1 else 1) (if half then 1/2 else 1) (1/4) (1/2) (1/8) ω x

theorem matrix_map (half : Bool) (m : ℕ) (ω x : K) (b : Bool) (f : K →+* L) :
    (matrix half m ω x b).map f = matrix half m (f ω) (f x) b := by
  unfold matrix
  rw [form_map]
  simp [apply_ite f,map_ofNat]

theorem matrix_poly (half : Bool) (m : ℕ) (ω : K) (b : Bool) (i j : Fin 3) :
    ∃ p : Polynomial K, ∀ x : K, matrix half m ω x b i j = p.eval x := by
  open Polynomial in
    let P : Triple (Polynomial K) := form m (C (if b then -1 else 1))
      (C (if half then 1/2 else 1)) (C (1/4)) (C (1/2)) (C (1/8)) (C ω) X
    refine ⟨P i j, fun x => ?_⟩
    change matrix half m ω x b i j = (P.map (evalRingHom x)) i j
    dsimp only [P]
    rw [form_map]
    simp only [coe_evalRingHom,eval_C,eval_X]
    rfl

theorem matrix_zero [CharZero K] (half : Bool) (m : ℕ) (ω : K) (b : Bool) (hm : 0 < m) :
    matrix half m ω 0 b = Matrix.single 0 0 (1:K) := by
  have h0 : (0:K)^(2*m) = 0 := zero_pow (by omega)
  have h1 : (0:K)^(2*m-1) = 0 := zero_pow (by omega)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrix,form,finish,start,middle,body,h0,h1,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.single_apply]

end StrictStability.Folding.Square
