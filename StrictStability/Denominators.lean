module

public import StrictStability.Graph
public import StrictStability.Recognition

/-!
# Common denominators for a rational nonnegative family

The product of the entry denominators is positive, even for an empty
table. Multiplying each numerator by the corresponding quotient gives
the natural entries required by the common-denominator encoding.
-/

@[expose] public section

namespace StrictStability.RationalFamily

private theorem scale_entry (q : ℚ) (hq : 0 ≤ q) (D : ℕ) (hD : 0 < D) (hd : q.den ∣ D) :
    ((q.num.toNat * (D / q.den) : ℕ) : ℝ) / (D : ℝ) = (q : ℝ) := by
  have he : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  have hm : (q.den : ℝ) * ((D / q.den : ℕ) : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  have hp : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Nat.cast_mul, he, Rat.cast_def, div_eq_div_iff (by positivity) hp.ne',
    mul_assoc, mul_comm _ (q.den : ℝ), hm]

/-- A finite family with nonnegative rational entries is exactly the
decoding of one natural table and one denominator minus one. -/
theorem exists_data {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ a, RationalNN (A a)) : ∃ X : Data m d, decode X = A := by
  choose q hq he using fun a i j => h a i j
  let den := fun t : Fin m × Fin d × Fin d => (q t.1 t.2.1 t.2.2).den
  let D := ∏ t, den t
  have hD : 0 < D := Finset.prod_pos (fun t _ => (q t.1 t.2.1 t.2.2).den_pos)
  have hd (a i j) : (q a i j).den ∣ D :=
    Finset.dvd_prod_of_mem den (Finset.mem_univ (a, i, j))
  let T : Table m d := fun a i j => (q a i j).num.toNat * (D / (q a i j).den)
  refine ⟨(T, D-1), ?_⟩
  funext a
  ext i j
  change (T a i j : ℝ) / ((D-1+1 : ℕ) : ℝ) = A a i j
  rw [Nat.sub_add_cancel hD, he]
  exact scale_entry _ (hq a i j) _ hD (hd a i j)

end StrictStability.RationalFamily
