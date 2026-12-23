module
public import FactQuotients

@[expose] public section


/-! For any finite prime-base list the tests never reject a prime. Once
the list covers all primes through b and r ≤ b², no product q*r of two
distinct primes q < r can satisfy all of them. -/
namespace ShiftTest.Facts
open Finset

def Covers (bases : List ℕ) (b : ℕ) : Prop :=
  ∀ a : ℕ, a.Prime → a ≤ b → a ∈ bases

def passesBase (a n : ℕ) : Prop := n ∣ a ∨ a^(n-1) ≡ 1 [MOD n]

def passesList (bases : List ℕ) (n : ℕ) : Prop :=
  ∀ a ∈ bases, passesBase a n

theorem prime_passes {n : ℕ} (hn : n.Prime) (bases : List ℕ) : passesList bases n := by
  intro a _
  by_cases e : n ∣ a
  · exact Or.inl e
  right
  have h := Nat.ModEq.pow_totient (hn.coprime_iff_not_dvd.mpr e).symm
  rwa [Nat.totient_prime hn] at h

theorem extend_bases {q r b : ℕ} {bases : List ℕ}
    (hq : q.Prime) (hr : r.Prime) (full : Covers bases b)
    (pass : passesList bases (q*r)) (a : ℕ) (ha : 1 ≤ a) (le : a ≤ b) :
    a^(q*r-1) ≡ 1 [MOD q*r] := by
  induction a using Nat.recOnMul with
  | zero => omega
  | one => rw [one_pow]
  | prime p hp =>
    rcases pass p (full p hp le) with h|h
    · rcases hp.eq_one_or_self_of_dvd _ h with eq|eq
      · have := Nat.le_mul_of_pos_right q hr.pos
        have := hq.one_lt
        omega
      · exact False.elim (Nat.not_prime_mul hq.ne_one hr.ne_one (eq.symm ▸ hp))
    exact h
  | mul u v ihu ihv =>
    have hu : 0 < u := Nat.pos_of_ne_zero (by intro e; simp [e] at ha)
    have hv : 0 < v := Nat.pos_of_ne_zero (by intro e; simp [e] at ha)
    have x := ihu hu ((Nat.le_mul_of_pos_right u hv).trans le)
    have y := ihv hv ((Nat.le_mul_of_pos_left v hu).trans le)
    rw [mul_pow]
    simpa only [one_mul] using x.mul y

theorem lower_mod_factor {q r a : ℕ} (hq : 1 < q) (hr : r.Prime)
    (h : a^(q*r-1) ≡ 1 [MOD q*r]) : (a:ZMod r)^(q-1) = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have w := (ZMod.natCast_eq_natCast_iff _ _ r).mpr
    (Nat.ModEq.of_dvd (Nat.dvd_mul_left r q) h)
  push_cast at w
  have t := Nat.le_mul_of_pos_right q hr.pos
  have nz : (a:ZMod r) ≠ 0 := by
    intro zero
    rw [zero,zero_pow (by omega : q*r-1 ≠ 0)] at w
    exact zero_ne_one w
  have eq : q*r-1 = (q-1) + (r-1)*q := by
    rw [Nat.sub_mul,one_mul,mul_comm r q]
    omega
  rw [eq,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow,mul_one] at w
  exact w

theorem lower_mod {q r a : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h : a^(q*r-1) ≡ 1 [MOD q*r]) : (a:ZMod r)^(q-1) = 1 :=
  lower_mod_factor hq.one_lt hr h

theorem catches_pair {q r b : ℕ} {bases : List ℕ}
    (hq : q.Prime) (hr : r.Prime) (lt : q < r) (cap : r ≤ b^2)
    (full : Covers bases b) : ¬ passesList bases (q*r) := by
  intro passes
  have q1 := hq.one_lt
  have b2 : 2 ≤ b := by
    by_contra! k
    have h := Nat.pow_le_pow_left (show b ≤ 1 by omega) 2
    rw [one_pow] at h
    omega
  have small : ∀ a : ℕ, 1 ≤ a → a ≤ b → (a:ZMod r)^(q-1) = 1 :=
    fun a ha le => lower_mod hq hr (extend_bases hq hr full passes a ha le)
  have even : Even (q-1) := by
    rcases hq.eq_two_or_odd with z|z
    · have w := small 2 (by decide) b2
      rw [z,show 2-1=1 by rfl,pow_one] at w
      rw [← Nat.cast_one (R:=ZMod r)] at w
      have e := (ZMod.natCast_eq_natCast_iff _ _ r).mp w
      rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 2 < r),
        Nat.mod_eq_of_lt (by omega : 1 < r)] at e
      omega
    exact Nat.even_iff.mpr (by omega)
  have v := Nat.le_of_dvd (by omega : 0 < q-1) (lower_exponent hr cap even small)
  omega

#print axioms prime_passes
#print axioms extend_bases
#print axioms catches_pair
end ShiftTest.Facts
