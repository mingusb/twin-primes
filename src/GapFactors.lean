import GapDecay

/-! Bound the growth of squarefree divisor choices uniformly over
all 157 arguments. The numerical constant is immaterial. -/
namespace PrimeWindows.Gap
open Finset Classical SingleBase Real
noncomputable section

theorem factor_split {n N : ℕ} (pos : 0 < n) (le : n ≤ N)
    {a : ℝ} (pa : 0 ≤ a) :
    (n.primeFactors.card:ℝ)*a ≤ (exp a+1)*a + log N := by
  let k := ⌈exp a⌉₊
  let f := fun p : ℕ => p < k
  have sm : n.primeFactors.filter f ⊆ range k :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  have left : ((n.primeFactors.filter f).card:ℝ) ≤ exp a+1 := by
    have b := card_le_card sm
    rw [card_range] at b
    exact (Nat.cast_le.mpr b).trans (Nat.ceil_lt_add_one (exp_pos _).le).le
  let s := n.primeFactors.filter fun p => ¬f p
  have dvd : (∏ p ∈ s, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have upper : k^s.card ≤ N := (pow_card_le_prod s id k (fun _ h =>
    le_of_not_gt (mem_filter.mp h).2)).trans ((Nat.le_of_dvd pos dvd).trans le)
  have right : (s.card:ℝ)*a ≤ log N := by
    apply (le_log_iff_exp_le (by exact_mod_cast pos.trans_le le)).mpr
    rw [exp_nat_mul]
    apply (pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _).trans
    exact_mod_cast upper
  rw [← card_filter_add_card_filter_not (s:=n.primeFactors) f,Nat.cast_add,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right left pa) right

theorem factor_density {n N : ℕ} (pos : 0 < n) (le : n ≤ N) (hi : Pom.Large N) :
    (n.primeFactors.card:ℝ) ≤ 6 * (log N / log (log N)) := by
  have h := Pom.high_second hi
  have h1 := (Pom.triple hi).2.1
  let a := log (log N)/2
  have pa : 0 ≤ a := by unfold a; linarith only [h]
  have e : exp a * exp a = log N := by
    rw [← exp_add,show a+a = log (log N) by unfold a;ring,exp_log (by linarith)]
  have b : (exp a+1)*a ≤ 2*log N := calc
    _ ≤ (2*exp a)*exp a := by
      have : 1 ≤ exp a := one_le_exp_iff.mpr pa
      exact mul_le_mul (by linarith) (by linarith [add_one_le_exp a]) pa (by positivity)
    _ = _ := by rw [mul_assoc,e]
  rw [← mul_div_assoc,le_div_iff₀ (by linarith only [h])]
  have c := factor_split pos le pa
  unfold a at b c
  linarith only [b,c]

#print axioms factor_density
end
end PrimeWindows.Gap
