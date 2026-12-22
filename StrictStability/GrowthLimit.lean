module

public import StrictStability.Growth

/-! The infimum definition of the joint spectral radius agrees with the
limit of the roots of the peak norms, including when the radius is zero. -/

@[expose] public section
namespace StrictStability
open Filter Topology
open scoped Matrix.Norms.Operator

theorem peak_root_limit {ι d : Type} [Fintype ι] [Nonempty ι] [Fintype d] [DecidableEq d]
    (A : ι → Matrix d d ℝ) :
    Tendsto (fun n : ℕ => peak A n ^ (n:ℝ)⁻¹) atTop (𝓝 (jsr A)) := by
  apply tendsto_order.2
  constructor
  · intro a h
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    apply h.trans_le
    exact ciInf_le ⟨0, by rintro _ ⟨i,rfl⟩; exact Real.rpow_nonneg (peak_nonneg A _) _⟩ m
  · intro b h
    obtain ⟨r,hr,lt⟩ := exists_between h
    have rp := (jsr_nonneg A).trans_lt hr
    have bp := rp.trans lt
    obtain ⟨C,_,estimate⟩ := peak_exponential A hr
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg rp.le bp.le) ((div_lt_one bp).mpr lt)).const_mul C
    rw [mul_zero] at lim
    filter_upwards [eventually_gt_atTop (0:ℕ),
      lim.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
    apply (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (peak_nonneg A _) _) bp.le hn.ne').mp
    rw [Real.rpow_inv_natCast_pow (peak_nonneg A _) hn.ne']
    refine (estimate n).trans_lt ?_
    rw [div_pow,←mul_div_assoc,div_lt_one (pow_pos bp n)] at hn'
    exact hn'

end StrictStability
