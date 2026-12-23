module
public import PointsToTwins
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section


/-! The strict cutoff and base-two congruence are two actual facts in
facts.toml. Any prime prediction satisfying these two guards is covered. -/
namespace ShiftTest.Facts
open Finset ArithmeticFunction
noncomputable section

def baseTwo (n : ℕ) : Prop := 2^(n-1) ≡ 1 [MOD n]

theorem retains_prime {n : ℕ} (h : 2 < n) (p : n.Prime) : baseTwo n := by
  have c : n.Coprime 2 := p.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) h)
  simpa only [Nat.totient_prime p,baseTwo] using Nat.ModEq.pow_totient c.symm

def factorsAt (d : ℕ) := (2^d-1).primeFactors

theorem factor_at_gcd {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (e : baseTwo (q*r)) : q ∈ factorsAt (Nat.gcd (q-1) (r-1)) := by
  let : Fact q.Prime := ⟨hq⟩
  have v : 1 < q*r := lt_of_lt_of_le hq.one_lt (Nat.le_mul_of_pos_right q hr.pos)
  have z : (2:ZMod q)^(q*r-1) = 1 := by
    have u := (ZMod.natCast_eq_natCast_iff _ _ q).mpr
      (Nat.ModEq.of_dvd (Nat.dvd_mul_right q r) e)
    push_cast at u
    exact u
  have ne : (2:ZMod q) ≠ 0 := by
    intro u
    rw [u,zero_pow (by omega : q*r-1 ≠ 0)] at z
    exact zero_ne_one z
  have l := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ne)
  have m := orderOf_dvd_of_pow_eq_one z
  have eq : q*r-1 = (r-1) + (q-1)*r := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left r hq.pos
    have := hr.pos
    omega
  rw [eq] at m
  have k := (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd l r)).mpr m
  let d := Nat.gcd (q-1) (r-1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by have := hq.one_lt; omega)
  have power : (2:ZMod q)^d = 1 := by
    obtain ⟨b,hb⟩ := (show orderOf (2:ZMod q) ∣ d from Nat.dvd_gcd l k)
    rw [hb,pow_mul,pow_orderOf_eq_one,one_pow]
  have congr : (1:ℕ) ≡ 2^d [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    push_cast
    exact power.symm
  have big : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have nonzero : 2^d - 1 ≠ 0 := by omega
  exact Nat.mem_primeFactors.mpr ⟨hq,(Nat.modEq_iff_dvd' big.le).mp congr, nonzero⟩

theorem factor_budget (d : ℕ) : (factorsAt d).card ≤ d := by
  by_cases h : d = 0
  · simp [factorsAt,h]
  have big : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) h
  let n := 2^d-1
  have nz : n ≠ 0 := by unfold n; omega
  have u := List.pow_length_le_prod n.primeFactorsList 2 (by
    intro a ha
    exact ((Nat.mem_primeFactorsList nz).mp ha).1.two_le)
  rw [Nat.prod_primeFactorsList nz] at u
  have v : 2^n.primeFactorsList.length ≤ 2^d := u.trans (Nat.sub_le _ _)
  have w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v
  change n.primeFactors.card ≤ d
  rw [← Nat.toFinset_factors]
  exact n.primeFactorsList.toFinset_card_le.trans w

#print axioms retains_prime
#print axioms factor_at_gcd
#print axioms factor_budget
end
end ShiftTest.Facts
