module

public import StrictStability.Dyadic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Tactic.LinearCombination

/-!
# A primitive recursive test for paperfolding factors

On n sites we can reduce the phase modulo 2^(n+4) and test the first
n+2 depths. At each depth the two odd residues impose opposite signs.
The two choices of the directive at that depth are tested separately.
The finite-window representative lemma puts any deeper site exactly
at the exceptional argument zero.
-/

@[expose] public section
namespace StrictStability.Paperfolding

open Phase

namespace Bounded

def site (w : List Bool) (z k i : ℕ) (b : Bool) : Prop :=
  ((z+i) % 2^(k+2) ≠ 2^k ∨ w.getD i false = b) ∧
  ((z+i) % 2^(k+2) ≠ 2^k*3 ∨ w.getD i false = !b)

def row (w : List Bool) (z k : ℕ) (b : Bool) : Prop :=
  ∀ i < w.length, site w z k i b

def test (w : List Bool) : Prop :=
  ∃ z < 2^(w.length+4), ∀ k < w.length+2, row w z k false ∨ row w z k true

theorem residue (z k i t : ℕ) (ht : t < 4) :
    (z+i) % 2^(k+2) = 2^k*t ↔
    (2:ℤ)^(k+2) ∣ (z:ℤ)+i - 2^k*t := by
  have hl : (2:ℤ)^k*t < 2^(k+2) := by
    rw [pow_add]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast ht) (Int.pow_pos (by decide))
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.emod_eq_of_lt (Int.mul_nonneg (Int.pow_pos (by decide : (0:ℤ)<2)).le
      (Int.natCast_nonneg t)) hl]
  exact_mod_cast Iff.rfl

theorem site_of_match (w : List Bool) (z k i : ℕ) (b : Bool)
    (h : ∀ r : ℤ, (2:ℤ)^(k+2) ∣ (z:ℤ)+i-2^k*r → r%2 ≠ 0 →
      w.getD i false = (b ^^ chi r)) : site w z k i b := by
  constructor
  · apply or_iff_not_imp_left.mpr
    intro he
    have he' : (z+i) % 2^(k+2) = 2^k*1 := by simpa using not_not.mp he
    have ht := h 1 ((residue z k i 1 (by decide)).mp he') (by decide)
    simpa [chi] using ht
  · apply or_iff_not_imp_left.mpr
    intro he
    have ht := h 3 ((residue z k i 3 (by decide)).mp (not_not.mp he)) (by decide)
    simpa [chi] using ht

theorem match_of_site {w : List Bool} {z k i : ℕ} {b : Bool} (h : site w z k i b)
    {r : ℤ} (hd : (2:ℤ)^(k+2) ∣ (z:ℤ)+i-2^k*r) (hr : r%2 ≠ 0) :
    w.getD i false = (b ^^ chi r) := by
  have he (t : ℕ) (ht : t < 4) (htr : r%4 = t) : (z+i) % 2^(k+2) = 2^k*t := by
    apply (residue z k i t ht).mpr
    obtain ⟨m,hm⟩ := hd
    refine ⟨m+r/4, ?_⟩
    have hr' : r = t+4*(r/4) := by omega
    rw [mul_add, ← hm, pow_add, show (2:ℤ)^2 = 4 by decide]
    linear_combination (2:ℤ)^k * hr'
  rcases (by omega : r%4 = 1 ∨ r%4 = 3) with ht | ht
  · have hx := he 1 (by decide) ht
    rw [mul_one] at hx
    simpa [chi,ht] using h.1.resolve_left (not_not.mpr hx)
  · have hx := he 3 (by decide) ht
    simpa [chi,ht] using h.2.resolve_left (not_not.mpr hx)

theorem forward (w : List Bool) (h : Factor w) : test w := by
  obtain ⟨a,b,x,hx,hw⟩ := h
  let M := (2:ℤ)^(w.length+4)
  let z := (a%M).toNat
  have hm : 0 < M := Int.pow_pos (by decide)
  have hz : (z:ℤ) = a%M := Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')
  have hlt : (z:ℤ) < M := hz.trans_lt (Int.emod_lt_of_pos _ hm)
  have hd : M ∣ a-z := by
    rw [hz, Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_emod]
  refine ⟨z, by unfold M at hlt; exact_mod_cast hlt, ?_⟩
  intro k hk
  have he : (2:ℤ)^(k+2) ∣ a-z := (pow_dvd_pow (2:ℤ) (by omega : k+2 ≤ w.length+4)).trans hd
  have hr : row w z k (b k) := by
    intro i hi
    apply site_of_match
    intro r hp ho
    have hv : w.getD i false = x i := by
      have ht := congrArg (fun l => List.getD l i false) hw
      simpa [List.getD_eq_getElem?_getD, segment, hi] using ht.symm
    rw [hv]
    apply (ofInt_iff.mpr hx) i k r _ ho
    change (2:ℤ)^(k+2) ∣ a+i-2^k*r
    rw [show a+i-2^k*r = (a-z)+(z+i-2^k*r) by ring]
    exact Int.dvd_add he hp
  cases hb : b k with
  | false => exact Or.inl (hb ▸ hr)
  | true => exact Or.inr (hb ▸ hr)

theorem backward (w : List Bool) (h : test w) : Factor w := by
  obtain ⟨z,_,hz⟩ := h
  have hd : ∀ k, ∃ b, k < w.length+2 → row w z k b := by
    intro k
    by_cases hk : k < w.length+2
    · rcases hz k hk with he | he
      · exact ⟨false,fun _ => he⟩
      · exact ⟨true,fun _ => he⟩
    · exact ⟨false,fun h' => (hk h').elim⟩
  choose b hb using hd
  let x := fun i : ℤ => w.getD i.toNat false
  have he : segment x 0 w.length = w := by
    unfold segment x
    apply List.ext_getElem
    · simp
    intro i hi hi'
    simp [List.getD_eq_getElem?_getD]
  obtain ⟨a,ha⟩ := (ofInt z).represent w.length
  rw [← he]
  apply extend (z := a) (b := b)
  intro i hi hi' k r hg hr
  rcases ha i hi hi' k ⟨r,hg⟩ with hzero | ⟨hk,ht⟩
  · exact (mul_ne_zero (pow_ne_zero k (by decide : (2:ℤ) ≠ 0)) (by omega : r ≠ 0)
      (hg.symm.trans hzero)).elim
  · apply match_of_site (hb k hk i.toNat (by omega)) _ hr
    rw [Int.toNat_of_nonneg hi, ← hg, show (z:ℤ)+i-(a+i) = z-a by ring]
    exact ht

open Primrec

private theorem natpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem site_primrec (b : Bool) : PrimrecRel fun (i : ℕ) (p : ℕ × ℕ × List Bool) =>
    site p.2.2 p.2.1 p.1 i b := by
  have hi : Primrec fun x : ℕ × ℕ × ℕ × List Bool => x.1 := fst
  have hk := fst.comp (snd (α := ℕ) (β := ℕ × ℕ × List Bool))
  have hz := fst.comp (snd.comp (snd (α := ℕ) (β := ℕ × ℕ × List Bool)))
  have hw := snd.comp (snd.comp (snd (α := ℕ) (β := ℕ × ℕ × List Bool)))
  have ht := nat_mod.comp (nat_add.comp hz hi)
    (natpow.comp (const 2) (nat_add.comp hk (const 2)))
  have hn := natpow.comp (const 2) hk
  have hv := (list_getD false).comp hw hi
  exact ((Primrec.eq.comp ht hn).not.or (Primrec.eq.comp hv (const b))).and
    ((Primrec.eq.comp ht (nat_mul.comp hn (const 3))).not.or
      (Primrec.eq.comp hv (const (!b))))

theorem row_primrec (b : Bool) : PrimrecRel fun (k : ℕ) (p : ℕ × List Bool) =>
    row p.2 p.1 k b := by
  have hw : Primrec fun p : ℕ × ℕ × List Bool => p.2.2 := snd.comp snd
  exact ((site_primrec b).forall_mem_list.comp
    (list_range.comp (list_length.comp hw)) Primrec.id).of_eq
    (fun p => by simp only [List.mem_range, row, id])

theorem phase_primrec : PrimrecRel fun (z : ℕ) (w : List Bool) =>
    ∀ k < w.length+2, row w z k false ∨ row w z k true := by
  have hr : PrimrecRel fun (k : ℕ) (p : ℕ × List Bool) =>
      row p.2 p.1 k false ∨ row p.2 p.1 k true :=
    PrimrecPred.or (row_primrec false) (row_primrec true)
  exact (hr.forall_mem_list.comp
    (list_range.comp (nat_add.comp (list_length.comp snd) (const 2))) Primrec.id).of_eq
    (fun p => by simp only [List.mem_range, id])

theorem test_primrec : PrimrecPred test :=
  (phase_primrec.exists_mem_list.comp
    (list_range.comp (natpow.comp (const 2) (nat_add.comp list_length (const 4))))
    Primrec.id).of_eq (fun w => by simp only [test, List.mem_range, id])

end Bounded

theorem factor_primrec : PrimrecPred Factor :=
  Bounded.test_primrec.of_eq (fun w => ⟨Bounded.backward w, Bounded.forward w⟩)

end StrictStability.Paperfolding
