module
public import WheelMoments

@[expose] public section


/-! Keep the smaller quotient N/q at each step in the divisor moment.
A first-difference inequality supplies the factorial denominator. -/
namespace SingleBase.WheelMoments
open Finset
noncomputable section

theorem increment (x h u : ℕ) :
    x^(u+1) + (u+1)*h*x^u ≤ (x+h)^(u+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have r := Nat.mul_le_mul_left x ih
    have s := Nat.mul_le_mul_left h (Nat.pow_le_pow_left (Nat.le_add_right x h) (u+1))
    rw [pow_succ (x+h) (u+1),pow_succ x (u+1)]
    rw [pow_succ x u] at r s ⊢
    linarith only [r,s]

def factor (u : ℕ) := 3 * 4^u * u.factorial

theorem step {u j N : ℕ}
    (prev : ∀ {i M : ℕ}, M ≤ 2^i → factor u * mass u M ≤ (i+16*u)^u * M)
    (size : N ≤ 2^j) {k : ℕ} (small : k ≤ j) :
    4 * factor u * (∑ q ∈ lanes (2^k), mass u (N/q)) ≤ (j-k-1+16*u)^u * N := by
  have iq (q : ℕ) (a : q ∈ lanes (2^k)) : N/q ≤ 2^(j-k-1) := by
    have b := (mem_Ico.mp (mem_filter.mp a).1).1
    have c : 2^(k+1) ≤ q := by rw [pow_succ];omega
    have d : 2^j ≤ 2^(j-k-1)*q := by
      apply le_trans _ (Nat.mul_le_mul_left (2^(j-k-1)) c)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [mul_comm] at d
    exact Nat.div_le_of_le_mul (size.trans d)
  have r : factor u * (∑ q ∈ lanes (2^k), mass u (N/q)) ≤
      (j-k-1+16*u)^u * (∑ q ∈ lanes (2^k), N/q) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro q a
    exact prev (iq q a)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left 4 r).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (quarter N (Nat.two_pow_pos k))

theorem charge {u j N : ℕ}
    (prev : ∀ {i M : ℕ}, M ≤ 2^i → factor u * mass u M ≤ (i+16*u)^u * M)
    (size : N ≤ 2^j) {k : ℕ} (small : k ≤ j) :
    factor (u+1) * (∑ q ∈ rows k, mass u (N/q)) + (j-k+16*u)^(u+1)*N ≤
      (j+16*(u+1))^(u+1)*N := by
  have f : factor (u+1) = (u+1)*(4*factor u) := by
    rw [factor,factor,Nat.factorial_succ,pow_succ]
    ring
  induction k with
  | zero =>
    have r : factor u * (∑ q ∈ rows 0, mass u (N/q)) ≤ 4*((j+16*u)^u*N) := by
      rw [mul_sum]
      refine (sum_le_card_nsmul _ _ ((j+16*u)^u*N) ?_).trans ?_
      · intro q _
        exact (prev ((Nat.div_le_self N q).trans size)).trans
          (Nat.mul_le_mul_left _ (Nat.div_le_self ..))
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by decide)
    have t := Nat.mul_le_mul_right N (increment (j+16*u) 16 u)
    rw [show j+16*u+16=j+16*(u+1) by ring] at t
    rw [f,Nat.sub_zero]
    linarith only [t,Nat.mul_le_mul_left (u+1) r]
  | succ k ih =>
    have eq : (∑ q ∈ rows k, mass u (N/q)) +
        (∑ q ∈ lanes (2^k), mass u (N/q)) = ∑ q ∈ rows (k+1), mass u (N/q) := by
      unfold rows lanes
      rw [sum_filter,sum_filter,sum_filter,pow_succ,show 6*(2^k*2)=12*2^k by ring]
      exact sum_Ico_consecutive _ (by have := Nat.two_pow_pos k;omega) (by omega)
    have z := ih (by omega)
    have r := step prev size (show k ≤ j by omega)
    have a := Nat.mul_le_mul_right N (increment (j-k.succ+16*u) 1 u)
    rw [show j-k.succ+16*u+1=j-k+16*u by omega] at a
    rw [show j-k-1=j-k.succ by omega] at r
    rw [← eq,mul_add,f]
    rw [f] at z
    linarith only [z,a,Nat.mul_le_mul_left (u+1) r]

theorem rough_card (N : ℕ) : 3*(rough N).card ≤ N + 2 := by
  have h : (rough N).card ≤ (range ((N+2)/3)).card := by
    apply card_le_card_of_injOn fun q => q/3
    · intro q hq
      have a := mem_Icc.mp (mem_filter.mp hq).1
      have b := (mem_filter.mp hq).2.2
      change q/3 ∈ range ((N+2)/3)
      exact mem_range.mpr (by omega)
    intro q hq r hr eq
    have a : clear q := (mem_filter.mp hq).2
    have b : clear r := (mem_filter.mp hr).2
    change q/3 = r/3 at eq
    unfold clear at a b
    omega
  rw [card_range] at h
  omega

theorem harmonic (N j : ℕ) : 4*(∑ q ∈ rows j, N/q) ≤ (j+8)*N := by
  induction j with
  | zero =>
    have h := sum_le_card_nsmul (rows 0) (fun q => N/q) N (fun q _ => Nat.div_le_self ..)
    rw [smul_eq_mul,show (rows 0).card = 2 by decide] at h
    omega
  | succ j ih =>
    have eq : (∑ q ∈ rows j, N/q) + (∑ q ∈ lanes (2^j), N/q) = ∑ q ∈ rows (j+1), N/q := by
      unfold rows lanes
      rw [sum_filter,sum_filter,sum_filter,pow_succ,show 6*(2^j*2)=12*2^j by ring]
      exact sum_Ico_consecutive _ (by have := Nat.two_pow_pos j;omega) (by omega)
    rw [← eq,mul_add,show j+1+8=j+8+1 by omega,Nat.succ_mul (j+8) N]
    exact Nat.add_le_add ih (quarter N (Nat.two_pow_pos j))

theorem start {N j : ℕ} (size : N ≤ 2^j) : factor 1 * mass 1 N ≤ (j+16)*N := by
  have e (q : ℕ) : 3*mass 0 (N/q) ≤ N/q + (if q ≤ N then 2 else 0) := by
    by_cases t : q ≤ N
    · simpa [mass,weight,t] using (rough_card (N/q))
    · simp [mass,weight,t,Nat.div_eq_of_lt (lt_of_not_ge t),rough]
  have c : ((rows j).filter fun q => q ≤ N).card ≤ N := by
    apply le_trans _ (show (Icc 1 N).card ≤ N by simp)
    apply card_le_card
    intro q hq
    have m := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(mem_Ico.mp (mem_filter.mp m.1).1).1,m.2⟩
  have a := sum_le_sum (s:=rows j) (fun q _ => e q)
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at a
  rw [show factor 1 = 12 by decide]
  linarith only [split size 0,a,c,harmonic N j]

theorem moment (u : ℕ) (pos : 0 < u) {N j : ℕ} (size : N ≤ 2^j) :
    factor u * mass u N ≤ (j+16*u)^u*N := by
  induction u, pos using Nat.le_induction generalizing j N with
  | base => simpa using start size
  | succ u _ ih =>
    exact (Nat.mul_le_mul_left _ (split size u)).trans
      ((Nat.le_add_right ..).trans (charge ih size (le_refl j)))

def many (N m : ℕ) := (rough N).filter (fun n => m ≤ n.primeFactors.card)

theorem tail_cost (u m : ℕ) (pos : 0 < u) {N j : ℕ} (size : N ≤ 2^j) :
    (factor u*(u+1)^m) * (many N m).card ≤ (j+16*u)^u * N := by
  rw [mul_assoc]
  apply le_trans _ (moment u pos size)
  apply Nat.mul_le_mul_left
  calc
    _ = ∑ _n ∈ many N m, (u+1)^m := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ n ∈ many N m, weight (u+1) n :=
      sum_le_sum (fun _ h => Nat.pow_le_pow_right (by omega) (mem_filter.mp h).2)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)

#print axioms moment
#print axioms tail_cost
end
end SingleBase.WheelMoments
