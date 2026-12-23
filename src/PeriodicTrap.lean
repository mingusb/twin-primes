import ProgressionMass
import SieveKit

/-! No labels or primality heuristics are used to construct these
counterexamples. One reduced residue class supplies real primes. -/
namespace PeriodicTrap
open Finset ArithmeticFunction SieveKit PrimeBlocks
noncomputable section

def testPeriod (s : Screen) (m b : ℕ) : Prop :=
  ∀ u v : ℕ, b ≤ u → b ≤ v → u ≡ v [MOD m] → s.keep u = s.keep v

/-- A periodic prime-safe screen must preserve 1 modulo the period. -/
theorem accepts {s : Screen} {m b n : ℕ} (hm : 0 < m) (hs : testPeriod s m b)
    (hn : b ≤ n) (eq : n ≡ 1 [MOD m]) : s.keep n = true := by
  obtain ⟨p,large,pr,he⟩ := Nat.forall_exists_prime_gt_and_modEq (b+3) hm.ne'
    (Nat.coprime_one_left m)
  rw [hs n p hn (by omega) (eq.trans he.symm)]
  exact s.safe _ (by omega) pr

def factor (m k : ℕ) := (2*m+1)^(k+2)
def modulus (m k : ℕ) := m*factor m k
def start (m k : ℕ) := factor m k-2

theorem factor_large {m : ℕ} (hm : 0 < m) (k : ℕ) : 3 ≤ factor m k :=
  le_trans (by omega : 3 ≤ 2*m+1) (Nat.le_self_pow (by omega : k+2 ≠ 0) _)

theorem factor_mod (m k : ℕ) : factor m k ≡ 1 [MOD m] := by
  have a : 2*m+1 ≡ 1 [MOD m] := by simp [Nat.ModEq]
  simpa [factor] using a.pow (k+2)

theorem allowed {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (start m k).Coprime (modulus m k) := by
  have hf := factor_large hm k
  have h : m ∣ factor m k-1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ factor m k)).mp (factor_mod m k).symm
  apply Nat.Coprime.mul_right
  · have g : (factor m k-1-1).Coprime (factor m k-1) :=
      (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
    exact g.of_dvd_right h
  · unfold start
    rw [Nat.coprime_self_sub_left (by omega),Nat.coprime_two_left]
    exact (show Odd (2*m+1) from ⟨m,rfl⟩).pow

theorem implications {m p k : ℕ} (hm : 0 < m)
    (eq : p ≡ start m k [MOD modulus m k]) :
    p+2 ≡ 1 [MOD m] ∧ k+2 ≤ cardFactors (p+2) ∧ ¬ (p+2).Prime := by
  have f := factor_large hm k
  have v := eq.add_right 2
  rw [start,Nat.sub_add_cancel (by omega)] at v
  have d := (v.dvd_iff (dvd_mul_left (factor m k) m)).mpr (dvd_refl _)
  have many : k+2 ≤ cardFactors (p+2) := by
    obtain ⟨t,ht⟩ := d
    have tp : t ≠ 0 := by intro z; rw [z,mul_zero] at ht; omega
    rw [ht,cardFactors_mul (by omega : factor m k ≠ 0) tp,factor,cardFactors_pow]
    have v := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < 2*m+1)
    exact (Nat.le_mul_of_pos_right _ v).trans (Nat.le_add_right ..)
  exact ⟨(v.of_dvd (dvd_mul_right m _)).trans (factor_mod m k),many,fun pr => by
    rw [cardFactors_eq_one_iff_prime.mpr pr] at many; omega⟩

def misses (s : Screen) (k j : ℕ) :=
  (Ioc (2^j) (2^(j+1))).filter fun p : ℕ => p.Prime ∧ s.keep (p+2) = true ∧
    k+2 ≤ cardFactors (p+2) ∧ ¬(p+2).Prime

theorem plentiful {m : ℕ} (hm : 0 < m) (k b : ℕ) :
    ∃ j > b, ∀ s : Screen, testPeriod s m (2^j) →
      2^j < 2*(modulus m k).totient*(j+1)*(misses s k j).card := by
  let : NeZero (modulus m k) := ⟨Nat.ne_of_gt
    (Nat.mul_pos hm (by have := factor_large hm k; omega : 0 < factor m k))⟩
  have unit : IsUnit (start m k : ZMod (modulus m k)) :=
    (ZMod.isUnit_iff_coprime ..).mpr (allowed hm k)
  obtain ⟨j,hj,pl⟩ := frequent unit b
  refine ⟨j,hj,fun s hs => pl.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro p hp
  obtain ⟨w,pr,c⟩ := mem_filter.mp hp
  obtain ⟨a,t,f⟩ := implications hm ((ZMod.natCast_eq_natCast_iff ..).mp c)
  have := (mem_Ioc.mp w).1
  exact mem_filter.mpr ⟨w,pr,accepts hm hs (by omega) a,t,f⟩

#print axioms plentiful
end
end PeriodicTrap
