module
public import EulerMass

@[expose] public section


/-! Group the primes according to the least exponent at which they
return 1. Each prime of order d is 1 modulo d and divides a^d - 1.
This is the first part of Pomerance (1981), proof of Theorem 1,
with variable base as in Li–Pomerance (2026), Theorem 3. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

def period (a n : ℕ) := orderOf (a : ZMod n)
def factors (a d : ℕ) := (a^d-1).primeFactors

theorem factors_bound {n j : ℕ} (nz : n ≠ 0) (sz : n ≤ 2^j) :
    n.primeFactors.card ≤ j := by
  have u := List.pow_length_le_prod n.primeFactorsList 2 (by
    intro b hb
    exact ((Nat.mem_primeFactorsList nz).mp hb).1.two_le)
  rw [Nat.prod_primeFactorsList nz] at u
  have w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (u.trans sz)
  rw [← Nat.toFinset_factors]
  exact n.primeFactorsList.toFinset_card_le.trans w

theorem base_budget {A j : ℕ} (size : A ≤ 2^j) (d : ℕ) :
    (factors A d).card ≤ j*d := by
  unfold factors
  by_cases h : A^d-1 = 0
  · simp [h]
  apply factors_bound h
  rw [pow_mul]
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left size d)


theorem ord_factor {A : ℕ} (ha : 1 < A) {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (eq : period A p = d) :
    p ∈ factors A d ∧ d ∣ p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (A : ZMod p)^d = 1 := eq ▸ pow_orderOf_eq_one (A : ZMod p)
  have m : (1:ℕ) ≡ A^d [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact h.symm
  have gt : 1 < A^d := one_lt_pow₀ ha hd.ne'
  have nz : (A : ZMod p) ≠ 0 := fun e => by
    rw [e,zero_pow hd.ne'] at h
    exact zero_ne_one h
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp,(Nat.modEq_iff_dvd' gt.le).mp m,by omega⟩,
    eq ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)⟩

theorem sparse {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {d : ℕ} (hd : 0 < d)
    (S : Finset ℕ) (pos : ∀ k ∈ S, 0 < k) (size : S.card ≤ d) :
    ∑ k ∈ S, (k:ℝ)^(r-1) ≤ (1/r+1)*(d:ℝ)^r := by
  rw [← sum_filter_add_sum_filter_not S (fun k => k ≤ d),add_mul,one_mul]
  apply add_le_add
  · apply (sum_le_sum_of_subset_of_nonneg
      (show S.filter (· ≤ d) ⊆ Icc 1 d from fun k hk =>
        mem_Icc.mpr ⟨pos _ (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩)
      (fun _ _ _ => by positivity)).trans
    rw [one_div,← div_eq_inv_mul]
    exact (le_div_iff₀' hr).mpr (powers hr hr' d)
  · apply (sum_le_card_nsmul _ _ ((d:ℝ)^(r-1)) (fun i h =>
      rpow_le_rpow_of_nonpos (by exact_mod_cast hd) (by exact_mod_cast
        (le_of_not_ge (mem_filter.mp h).2)) (by linarith))).trans
    rw [nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right
      (show ((S.filter fun k => ¬ k ≤ d).card:ℝ) ≤ d by
        exact_mod_cast (card_filter_le S _).trans size) (by positivity)).trans
    rw [rpow_sub_one (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem one_order {A j : ℕ} (ha : 1 < A) (sz : A ≤ 2^j) (pj : 0 < j)
    {r : ℝ} (hr : 0 < r) (hi : r ≤ 1) {d : ℕ} (hd : 0 < d)
    (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ period A p = d) :
    ∑ p ∈ S, (p:ℝ)^(r-1) ≤ (1/r+1)*(j:ℝ)^r*(d:ℝ)^(2*r-1) := by
  let k := fun p : ℕ => (p-1)/d
  have spec (p) (a : p ∈ S) : p ∈ factors A d ∧ k p * d = p-1 := by
    obtain ⟨pr,eq⟩ := h p a
    obtain ⟨f,c⟩ := ord_factor ha pr hd eq
    exact ⟨f,Nat.div_mul_cancel c⟩
  have pos (p) (a : p ∈ S) : 0 < k p := by
    have nonzero := (h p a).1.one_lt
    have eq := (spec p a).2
    exact Nat.pos_of_mul_pos_right (by omega : 0 < k p*d)
  have inj : Set.InjOn k (S : Set ℕ) := by
    intro a ha b hb eq
    have e := (spec a ha).2
    rw [eq,(spec b hb).2] at e
    have := (h a ha).1.one_lt
    have := (h b hb).1.one_lt
    omega
  have budget := sparse hr hi (Nat.mul_pos pj hd) (S.image k) (by
    intro i a
    obtain ⟨p,b,rfl⟩ := mem_image.mp a
    exact pos p b) (card_image_le.trans
      ((card_le_card (show S ⊆ factors A d from fun p hp => (spec p hp).1)).trans
        (base_budget sz d)))
  rw [sum_image inj] at budget
  calc
    _ ≤ ∑ p ∈ S, (k p:ℝ)^(r-1) * (d:ℝ)^(r-1) := by
      refine sum_le_sum fun p hp => ?_
      rw [← mul_rpow (by positivity) (by positivity)]
      have := pos p hp
      have kp : k p*d ≤ p := (spec p hp).2.le.trans (Nat.sub_le _ _)
      exact rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast kp) (by linarith)
    _ ≤ _ := by
      rw [←sum_mul]
      apply (mul_le_mul_of_nonneg_right budget (by positivity : 0 ≤ (d:ℝ)^(r-1))).trans
      rw [Nat.cast_mul,mul_rpow (by positivity) (by positivity),←mul_assoc,
        mul_assoc ((1/r+1)*(j:ℝ)^r),←rpow_add (by positivity),show r+(r-1) = 2*r-1 by ring]

theorem ord_dvd {A d n : ℕ} (h : d ∣ n) : period A d ∣ period A n := by
  have m : A^period A n ≡ 1 [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact pow_orderOf_eq_one (A : ZMod n)
  have a := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (m.of_dvd h)
  push_cast at a
  exact orderOf_dvd_of_pow_eq_one a

/-- The cost of any set of moduli of one prescribed positive order. -/
theorem order_mass {A j : ℕ} (ha : 1 < A) (sz : A ≤ 2^j) (pj : 0 < j)
    {r : ℝ} (hr : 0 < r) (hi : 2*r ≤ 1/2)
    {m : ℕ} (hm : 0 < m) {t : Finset ℕ}
    (ht : ∀ n ∈ t, n ≠ 0 ∧ period A n = m) :
    ∑ n ∈ t, (n:ℝ)^(r-1) ≤
      exp (4*((1/r+1)*(j:ℝ)^r*exp (4*∑ p ∈ m.primeFactors, (p:ℝ)^(2*r-1)))) := by
  let s := t.biUnion Nat.primeFactors
  have hp (p) (h : p ∈ s) : Nat.Prime p ∧ period A p ∈ m.divisors := by
    obtain ⟨n,hn,a⟩ := mem_biUnion.mp h
    obtain ⟨f,g,_⟩ := Nat.mem_primeFactors.mp a
    exact ⟨f,Nat.mem_divisors.mpr ⟨(ht n hn).2 ▸ ord_dvd g,hm.ne'⟩⟩
  refine (euler (by linarith : r ≤ 1/2) (fun p h => (hp p h).1)
    (fun n h => ⟨(ht n h).1,fun _ h' => mem_biUnion.mpr ⟨n,h,h'⟩⟩)).trans ?_
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← sum_fiberwise_of_maps_to (fun p h => (hp p h).2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (divisor_mass hi) (by positivity : 0 ≤ (1/r+1)*(j:ℝ)^r))
  rw [mul_sum]
  refine sum_le_sum fun d hd => one_order ha sz pj hr (by linarith)
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm) _ ?_
  exact fun p h => ⟨(hp p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

#print axioms order_mass

end
end SingleBase.Pom
