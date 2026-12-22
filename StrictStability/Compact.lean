module

public import StrictStability.FactorTest

/-! Compactness of the paperfolding language. Every bi-infinite sequence all
of whose finite factors pass the test has one common two-adic phase and directive. -/

@[expose] public section
namespace StrictStability.Paperfolding
open Phase

abbrev Description := ((n : ℕ) → Fin (2^n)) × Directive

def Compatible (p : Description) : Prop :=
  ∀ i j : ℕ, i ≤ j → (2:ℤ)^i ∣ ((p.1 j).val:ℤ) - (p.1 i).val

def Conforms (x : ℤ → Bool) (i : ℤ) (p : Description) : Prop :=
  ∀ (k : ℕ) (r : ℤ), (2:ℤ)^(k+2) ∣ ((p.1 (k+2)).val:ℤ) + i - 2^k*r →
    r%2 ≠ 0 → x i = (p.2 k ^^ chi r)

theorem compatible_residue (z : ℤ) (b : Directive) : Compatible (residue z,b) := by
  intro i j hij
  have h := dvd_sub (residue_dvd z i) ((pow_dvd_pow (2:ℤ) hij).trans (residue_dvd z j))
  rw [show z - (residue z i).val - (z - (residue z j).val) =
    ((residue z j).val:ℤ) - (residue z i).val by ring] at h
  exact h

theorem Fits.conforms {z : ℤ} {x : ℤ → Bool} {b : Directive} (h : Fits z b x)
    (i : ℤ) : Conforms x i (residue z,b) := by
  intro k r hd hr
  change (2:ℤ)^(k+2) ∣ ((residue z (k+2)).val:ℤ) + i - 2^k*r at hd
  apply ofInt_iff.mpr h i k r _ hr
  change (2:ℤ)^(k+2) ∣ z + i - 2^k*r
  convert dvd_add (residue_dvd z (k+2)) hd using 1
  ring

theorem Fits2.shift {z : Phase2} {x : ℤ → Bool} {b : Directive} (h : Fits2 z b x)
    (a : ℤ) : Fits2 ⟨fun k => z.rep k + a, by
      intro i j hij; simpa using z.compat i j hij⟩ b (fun i => x (a+i)) := by
  intro i k r hd hr
  apply h _ _ _ _ hr
  rw [← add_assoc]
  exact hd

theorem centered (x : ℤ → Bool) (n : ℕ) (hf : Factor (segment x (-n) (n+n+1))) :
    ∃ z b, Compatible (residue z,b) ∧
      ∀ i : ℤ, i.natAbs ≤ n → Conforms x i (residue z,b) := by
  obtain ⟨z,b,y,hy,e⟩ := hf
  rw [segment_length] at e
  refine ⟨z+n,b,compatible_residue _ _,fun i hi => ?_⟩
  have hlt : (n+i).toNat < n+n+1 := by omega
  have h0 : 0 ≤ (n:ℤ)+i := by omega
  have hval := congrFun (List.ofFn_injective e) ⟨(n+i).toNat,hlt⟩
  simp only [Int.toNat_of_nonneg h0, zero_add, neg_add_cancel_left] at hval
  intro k r hd hr
  rw [← hval]
  exact (hy.shift n).conforms i k r hd hr

theorem fits2_iff (x : ℤ → Bool) :
    (∃ z b, Fits2 z b x) ↔ ∀ i n, Factor (segment x i n) := by
  constructor
  · rintro ⟨z,b,h⟩ i n
    simpa [segment] using (h.shift i).factor n
  intro h
  let S := fun n : ℕ => {p : Description | Compatible p ∧
    ∀ i : ℤ, i.natAbs ≤ n → Conforms x i p}
  have hne (n : ℕ) : (S n).Nonempty := by
    obtain ⟨z,b,hz⟩ := centered x n (h _ _)
    exact ⟨(residue z,b), hz⟩
  have hd (n : ℕ) : S (n+1) ⊆ S n :=
    fun _ hp => ⟨hp.1, fun i hi => hp.2 i (Nat.le_succ_of_le hi)⟩
  have hcomp : IsClosed {p : Description | Compatible p} := by
    simp only [Compatible, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    let f : Description → Fin (2^j) × Fin (2^i) := fun p => (p.1 j, p.1 i)
    have hc : Continuous f :=
      ((continuous_apply j).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_fst)
    exact (isClosed_discrete {v : Fin (2^j) × Fin (2^i) |
      (2:ℤ)^i ∣ (v.1.val:ℤ) - v.2.val}).preimage hc
  have hconf (i : ℤ) : IsClosed {p : Description | Conforms x i p} := by
    simp only [Conforms, Set.ofPred_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun r => ?_
    let f : Description → Fin (2^(k+2)) × Bool := fun p => (p.1 (k+2), p.2 k)
    have hc : Continuous f :=
      ((continuous_apply (k+2)).comp continuous_fst).prodMk ((continuous_apply k).comp continuous_snd)
    exact (isClosed_discrete {v : Fin (2^(k+2)) × Bool |
      (2:ℤ)^(k+2) ∣ (v.1.val:ℤ) + i - 2^k*r → r%2 ≠ 0 →
        x i = (v.2 ^^ chi r)}).preimage hc
  have hclosed (n : ℕ) : IsClosed (S n) := by
    apply hcomp.inter (s₂ := {p : Description | ∀ i : ℤ, i.natAbs ≤ n → Conforms x i p})
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => hconf i
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hne (hclosed 0).isCompact hclosed
  exact ⟨⟨fun n => (p.1 n).val, (Set.mem_iInter.mp hp 0).1⟩, p.2,
    fun i => (Set.mem_iInter.mp hp i.natAbs).2 i le_rfl⟩

end StrictStability.Paperfolding
