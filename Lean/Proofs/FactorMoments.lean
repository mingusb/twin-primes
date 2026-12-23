module
public import SingleFermat

@[expose] public section


/-! A divisor moment estimate with a freely chosen integer parameter.
Use subsets of the distinct prime factors for the local bound, then
group the global sum by complementary divisor. -/
namespace SingleBase
open Finset
noncomputable section

def weight (u n : ℕ) := u^n.primeFactors.card

theorem step_weight (u : ℕ) {n : ℕ} (pos : 0 < n) :
    weight (u+1) n ≤ ∑ d ∈ n.divisors, weight u d := by
  have back (a : Finset ℕ) (ha : a ∈ n.primeFactors.powerset) :
      (∏ p ∈ a, p).primeFactors = a :=
    Nat.primeFactors_prod fun _ i => (Nat.mem_primeFactors.mp (mem_powerset.mp ha i)).1
  change (u+1)^n.primeFactors.card ≤ _
  rw [← prod_const, prod_add_one (f:=fun _ => u)]
  apply sum_le_sum_of_injOn (fun s : Finset ℕ => ∏ p ∈ s, p)
  · intro s hs t ht eq
    exact (back s hs).symm.trans ((congrArg Nat.primeFactors eq).trans (back t ht))
  · intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs)).trans
      (Nat.prod_primeFactors_dvd n),pos.ne'⟩
  · intro s hs
    rw [prod_const,weight,back s hs]
  · exact fun _ _ _ => Nat.zero_le _

theorem rearrange {N j : ℕ} (size : N ≤ 2^j) (w : ℕ → ℕ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, w d) ≤
      ∑ q ∈ Icc 1 (2^j), ∑ d ∈ Icc 1 (N/q), w d := by
  rw [sum_sigma' _ _ (fun _ d => w d),sum_sigma' _ _ (fun _ d => w d)]
  let move : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1 / x.2, x.2⟩
  have data (x : Σ _ : ℕ, ℕ)
      (h : x ∈ (Icc 1 N).sigma (fun n => n.divisors)) :
      1 ≤ x.1 ∧ x.1 ≤ N ∧ x.2 ∣ x.1 := by
    obtain ⟨a,b⟩ := mem_sigma.mp h
    exact ⟨(mem_Icc.mp a).1,(mem_Icc.mp a).2,(Nat.mem_divisors.mp b).1⟩
  apply sum_le_sum_of_injOn move
  · intro x hx y hy e
    have z := congrArg (fun z : Σ _ : ℕ, ℕ => (z.1*z.2,z.2)) e
    simp only [move,Nat.div_mul_cancel (data x hx).2.2,Nat.div_mul_cancel (data y hy).2.2,
      Prod.mk.injEq] at z
    exact Sigma.ext z.1 (heq_of_eq z.2)
  · intro z hz
    obtain ⟨x,h,rfl⟩ := mem_image.mp hz
    obtain ⟨l,r,d⟩ := data x h
    have m := Nat.div_mul_cancel d
    have pos := Nat.pos_of_mul_pos_right (show 0 < x.1 / x.2 * x.2 by omega)
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨pos,(Nat.div_le_self ..).trans (r.trans size)⟩,
      mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos d l,(Nat.le_div_iff_mul_le pos).mpr ?_⟩⟩
    change x.2 * (x.1/x.2) ≤ N
    rw [mul_comm,m]
    exact r
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => Nat.zero_le _

theorem moment (u : ℕ) {N j : ℕ} (size : N ≤ 2^j) :
    (∑ n ∈ Icc 1 N, weight (u+1) n) ≤ (j+1)^u * N := by
  induction u generalizing N with
  | zero => simp [weight]
  | succ u ih =>
    apply (sum_le_sum (fun n hn => step_weight (u+1) (mem_Icc.mp hn).1)).trans
    apply (rearrange size (weight (u+1))).trans
    apply (sum_le_sum (fun q _ => ih ((Nat.div_le_self N q).trans size))).trans
    rw [← mul_sum,pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (block N j)

def manyFactors (N m : ℕ) := (Icc 1 N).filter fun n => m ≤ n.primeFactors.card

theorem tail_cost (u m : ℕ) {N j : ℕ} (size : N ≤ 2^j) :
    (u+1)^m * (manyFactors N m).card ≤ (j+1)^u * N := by
  calc
    _ = ∑ _n ∈ manyFactors N m, (u+1)^m := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ n ∈ manyFactors N m, weight (u+1) n :=
      sum_le_sum (fun _ h => Nat.pow_le_pow_right (by omega) (mem_filter.mp h).2)
    _ ≤ _ := (sum_le_sum_of_subset (filter_subset ..)).trans (moment u size)

#print axioms moment
#print axioms tail_cost
end
end SingleBase
