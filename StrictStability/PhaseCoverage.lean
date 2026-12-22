module

public import StrictStability.PhaseLimit

/-!
# General dyadic coverage and recentering

The normalized sums give a surjection between sets of equal finite
cardinality. Translating a normalized representative by an even block
of the prescribed starting sign gives an actual positive-time hit.
-/

@[expose] public section
namespace StrictStability.Phase

open Paperfolding Filter

theorem lattice.divides {a : ℕ} {x y : ℤ} (h : lattice (2*a) x y) :
    (2:ℤ)^a ∣ x ∧ (2:ℤ)^a ∣ y := by
  induction a generalizing x y with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, lattice] at h
    obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := ih h.2.2
    rw [pow_succ']
    exact ⟨⟨m,by rw [mul_assoc, ← hm]; omega⟩,
      ⟨n,by rw [mul_assoc, ← hn]; omega⟩⟩

namespace Integrated

variable (G : Integrated)

theorem normalized_residues (k a : ℕ) (e o : ℤ) :
    ∃ n : ℕ, n < 4^a ∧ G.X k n % 2^a = e%2^a ∧ G.Y k n % 2^a = o%2^a := by
  obtain ⟨n,hn,h⟩ := G.covers (2*a) k e o
  rw [pow_mul] at hn
  obtain ⟨hx,hy⟩ := h.divides
  exact ⟨n,hn,Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hx),
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hy)⟩

def normalizedPair (k a : ℕ) (n : Fin (4^a)) : Fin (2^a) × Fin (2^a) :=
  (residue (G.X k n) a, residue (G.Y k n) a)

/-- The normalized pairs give every residue exactly once. -/
theorem normalized_bijective (k a : ℕ) : Function.Bijective (G.normalizedPair k a) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  constructor
  · rintro ⟨e,o⟩
    obtain ⟨n,hn,hx,hy⟩ := G.normalized_residues k a e.val o.val
    refine ⟨⟨n,hn⟩,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change (G.X k n % 2^a).toNat = e.val
      rw [hx, Int.emod_eq_of_lt (Int.natCast_nonneg e.val) (by exact_mod_cast e.isLt),
        Int.toNat_natCast]
    · change (G.Y k n % 2^a).toNat = o.val
      rw [hy, Int.emod_eq_of_lt (Int.natCast_nonneg o.val) (by exact_mod_cast o.isLt),
        Int.toNat_natCast]
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    rfl

theorem normalized_unique (k a : ℕ) (e o : ℤ) :
    ∃! n : ℕ, n < 4^a ∧ G.X k n % 2^a = e%2^a ∧ G.Y k n % 2^a = o%2^a := by
  obtain ⟨n,hn,hx,hy⟩ := G.normalized_residues k a e o
  refine ⟨n,⟨hn,hx,hy⟩,?_⟩
  rintro m ⟨hm,hx',hy'⟩
  have he : G.normalizedPair k a ⟨m,hm⟩ = G.normalizedPair k a ⟨n,hn⟩ := by
    simp only [normalizedPair, residue, hx, hx', hy, hy']
  exact congrArg Fin.val ((G.normalized_bijective k a).1 he)

theorem block_sums_general (j k q n : ℕ) (hn : n < 2^j) :
    G.E k (2^(j+1)*q+n) = G.E k (2^(j+1)*q) + G.g k (2^(j+1)*q)*G.g k 0*G.E k n ∧
    G.O k (2^(j+1)*q+n) = G.O k (2^(j+1)*q) + G.g k (2^(j+1)*q)*G.g k 0*G.O k n := by
  induction n with
  | zero => simp [E,O]
  | succ n ih =>
    have hp := ih (by omega)
    have ht : (2^(j+1)*q+n)%2 = n%2 := by rw [Nat.pow_succ', Nat.mul_assoc]; omega
    rw [← Nat.add_assoc, E, O, hp.1, hp.2, G.block_sign j k q n (by omega), ht, E, O]
    split <;> constructor <;> ring

/-- The unnormalized pairs in fact visit each pair arbitrarily late. -/
theorem actual_residues_after (k a : ℕ) (e o : ℤ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ G.E k n % 2^a = e%2^a ∧ G.O k n % 2^a = o%2^a := by
  obtain ⟨n,hn,hx,hy⟩ := G.normalized_residues k a e o
  let j := 2*a+N
  have hl : n < 2^j := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_right (2*a) N))
    rw [pow_mul]
    exact hn
  obtain ⟨q,hq,hit⟩ := G.starting_sign (k+(j+1)) ((G.sign k n).mul (G.sign k 0))
  let M := 2^(j+1)*q
  have hm : N < M := by
    have h₁ : j+1 < 2^(j+1) := Nat.lt_two_pow_self
    have h₂ := Nat.le_mul_of_pos_right (2^(j+1)) hq
    unfold M j at *
    omega
  have hp : G.g k M * G.g k 0 = G.g k n := by
    unfold M
    rw [G.sign_at_multiple, hit, mul_assoc, (G.sign k 0).sq, mul_one]
  have hz : lattice (2*a) (G.E k M) (G.O k M) := by
    rw [show M = 2^(2*a)*(2^(N+1)*q) by
      unfold M j
      rw [Nat.add_assoc, pow_add, Nat.mul_assoc]]
    exact G.multiple (2*a) k (2^(N+1)*q)
  obtain ⟨he,ho⟩ := hz.divides
  refine ⟨M+n, by omega, ?_, ?_⟩
  · rw [(G.block_sums_general j k q n hl).1, hp]
    apply Eq.trans _ hx
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp
      (by unfold X; rw [add_sub_cancel_right]; exact he))
  · rw [(G.block_sums_general j k q n hl).2, hp]
    apply Eq.trans _ hy
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp
      (by unfold Y; rw [add_sub_cancel_right]; exact ho))

theorem actual_residues (k a : ℕ) (e o : ℤ) :
    ∃ n : ℕ, 0 < n ∧ G.E k n % 2^a = e%2^a ∧ G.O k n % 2^a = o%2^a :=
  G.actual_residues_after k a e o 0

end Integrated

variable {X A B C D : Track} {iR iT iU iV r p : ℤ → ℤ}

/-- The recentering result applies to arbitrary integer sequences,
without any monotonicity, distinctness or sign condition. -/
theorem History.recenter_sequence (H : History X A B C D iR iT iU iV r p)
    (t : ℕ → ℤ) (h : ∀ k : ℕ, ∀ᶠ n in atTop, (2:ℤ)^k ∣ X.phase.rep k + t n)
    (k : ℕ) : ∀ᶠ n in atTop, Aligned A B C D iR iT iU iV k (t n) :=
  eventually_map.mp (H.recenter (map t atTop) (fun j => eventually_map.mpr (h j)) k)

/-- At a centered source the constant sequence of times zero gives
the assertions for all four initial target phases. -/
theorem History.centered_at_zero (H : History X A B C D iR iT iU iV r p)
    (h : Centered X.phase) (hR : iR 0 = 0) (hT : iT 0 = 0) (hU : iU 0 = 0)
    (hV : iV 0 = 0) :
    Centered A.phase ∧ Centered B.phase ∧ Centered C.phase ∧ Centered D.phase := by
  have he (k : ℕ) : Aligned A B C D iR iT iU iV k 0 :=
    eventually_pure.mp (H.recenter (pure 0)
      (fun j => eventually_pure.mpr (by simpa [Vanishes] using h j)) k)
  simp only [Aligned,hR,hT,hU,hV,add_zero] at he
  exact ⟨fun k => (he k).1, fun k => (he k).2.1, fun k => (he k).2.2.1,
    fun k => (he k).2.2.2⟩

end StrictStability.Phase
