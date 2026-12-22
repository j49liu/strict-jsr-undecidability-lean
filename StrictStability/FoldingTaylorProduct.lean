module

public import StrictStability.FoldingRecurrence
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Taylor coefficients of the holomorphic recursion. For a product, once
all lower coefficients have been checked, the only new terms arise at
the two endpoints of the Cauchy sum. -/

@[expose] public section
noncomputable section
open Filter Finset
open scoped Topology
namespace StrictStability.Folding.Recurrence.Taylor

variable {f g : ℂ → ℂ}

def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

theorem congr (h : f =ᶠ[𝓝 0] g) (n : ℕ) : coeff f n = coeff g n := by
  unfold coeff
  rw [h.iteratedDeriv_eq]

@[simp] theorem coeff_zero (f : ℂ → ℂ) : coeff f 0 = f 0 := by simp [coeff]

theorem coeff_const (b : ℂ) (n : ℕ) :
    coeff (fun _ => b) n = if n = 0 then b else 0 := by
  by_cases h : n = 0 <;> simp [coeff,iteratedDeriv_const,h]

theorem coeff_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z => f z + g z) n = coeff f n + coeff g n := by
  unfold coeff
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]

theorem coeff_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z => f z - g z) n = coeff f n - coeff g n := by
  unfold coeff
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,sub_div]

theorem coeff_scale (b : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    coeff (fun z => b*f z) n = b*coeff f n := by
  unfold coeff
  rw [iteratedDeriv_const_mul_field,mul_div_assoc]

theorem coeff_pow (j n : ℕ) :
    coeff (fun z => z^j) n = if n = j then 1 else 0 := by
  unfold coeff
  rw [iteratedDeriv_fun_pow_zero]
  by_cases h : n = j
  · subst n
    simp [Nat.factorial_ne_zero]
  simp [h]

theorem coeff_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z => f z * g z) n =
      ∑ i ∈ range (n+1), coeff f i * coeff g (n-i) := by
  unfold coeff
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ n := by simpa using hi
  rw [Nat.cast_choose ℂ h]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

/-- Triangular comparison at positive order. -/
theorem product_step (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {F G : ℕ → ℚ} {n : ℕ} (hn : 0 < n)
    (hF : ∀ j, j < n → coeff f j = (F j : ℂ))
    (hG : ∀ j, j < n → coeff g j = (G j : ℂ)) :
    coeff (fun z => f z * g z) n =
      (prodCoeff F G n : ℂ) + (F 0 : ℂ) * (coeff g n - G n) +
        (coeff f n - F n) * (G 0 : ℂ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [coeff_mul hf hg,prodCoeff,Finset.sum_range_succ,Finset.sum_range_succ',
    Finset.sum_range_succ,Finset.sum_range_succ']
  push_cast
  have he : ∑ i ∈ range n, coeff f (i+1)*coeff g (n-i) =
      ∑ i ∈ range n, (F (i+1) : ℂ) * G (n-i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i < n := Finset.mem_range.mp hi
    rw [hF _ (by omega),hG _ (by omega)]
  rw [he]
  simp only [tsub_self,hF 0 hn,hG 0 hn]
  ring

theorem coeff_shift (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (fun z => z * f z) n = if n = 0 then 0 else coeff f (n-1) := by
  have hid : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  rw [coeff_mul hid hf]
  by_cases h : n = 0
  · subst n
    simp
  rw [Finset.sum_eq_single_of_mem 1 (by simp; omega)]
  · simp [coeff,h]
  intro i _ hi
  simp [coeff,iteratedDeriv_fun_id_zero,hi]

theorem coeff_deriv (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (fun z => z * deriv f z) n = (n : ℂ)*coeff f n := by
  rw [coeff_shift hf.deriv]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false,Nat.add_sub_cancel,coeff,iteratedDeriv_succ',
      Nat.factorial_succ,Nat.cast_mul]
    have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp

/-- Compare the logarithm by the identity f(z) z (log f(z))' = z f'(z). -/
theorem coeff_log (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 1)
    (F : Jet) {m : ℕ} (hm : m ≤ 8)
    (h : ∀ n, n ≤ m → coeff f n = (series 1 F n : ℂ)) (n : ℕ) (hn : n ≤ m) :
    coeff (fun z => Complex.log (f z)) n = (logSeries F n : ℂ) := by
  let l (z : ℂ) := Complex.log (f z)
  have hs : f 0 ∈ Complex.slitPlane := h0.symm ▸ Complex.one_mem_slitPlane
  have hl : AnalyticAt ℂ l 0 := hf.clog hs
  have he : (fun z => f z * (z * deriv l z)) =ᶠ[𝓝 0] fun z => z * deriv f z := by
    filter_upwards [hf.eventually_analyticAt,
      hf.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem hs)] with z ha hz
    have hd : deriv l z = deriv f z / f z := (HasDerivAt.clog ha.differentiableAt.hasDerivAt hz).deriv
    rw [hd]
    have hne := Complex.slitPlane_ne_zero hz
    field_simp
  change coeff l n = _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n
      simp [l,h0,logSeries]
    have hid : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
    have hs' := product_step (F := series 1 F) (G := fun j => j * logSeries F j)
      hf (hid.fun_mul hl.deriv) (Nat.pos_of_ne_zero hn0)
      (fun j hj => h j (hj.le.trans hn)) (fun j hj => by
        rw [coeff_deriv hl,ih j hj (hj.le.trans hn)]
        push_cast
        rfl)
    rw [congr he,coeff_deriv hl,coeff_deriv hf,h n hn,log_coeff _ n (hn.trans hm)] at hs'
    push_cast at hs'
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn0
    apply mul_left_cancel₀ hn'
    simp only [series, Rat.cast_one, one_mul, sub_self,zero_mul, add_zero] at hs'
    linear_combination -hs'

end StrictStability.Folding.Recurrence.Taylor
