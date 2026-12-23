import PrimeBlocks

/-! If all sufficiently late dyadic windows had too few primes
in one invertible class, the pole at one would be too small. -/
namespace PrimeBlocks
open Finset ArithmeticFunction vonMangoldt LSeries
noncomputable section
variable {q : ℕ} (a : ZMod q)

def early (b : ℕ) :=
  (∑ n ∈ Ioc 0 (2^(b+1)), primeWeight a 1 n) + ∑' n, other a n

theorem bound_total {c x : ℝ} {b : ℕ} (hx : 1 < x) (hc : 0 ≤ c)
    (low : ∀ j > b, (j+1:ℝ)*(block a j).card ≤ c*2^j) :
    (x-1)*(∑' n, residueClass a n / (n:ℝ)^x) ≤ (x-1)*early a b + c := by
  have summ : Summable (fun n => residueClass a n / (n:ℝ)^x) :=
    summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx
  have pos : 0 < x-1 := sub_pos.mpr hx
  rw [mul_comm,← le_div_iff₀ pos]
  apply summ.tsum_le_of_sum_le
  intro s
  rw [le_div_iff₀ pos,mul_comm]
  have hother : (∑ n ∈ s, other a n) ≤ ∑' n, other a n := by
    apply Summable.sum_le_tsum s _ (summable_residueClass_non_primes_div a)
    intro n _
    exact div_nonneg (by split <;> simp [residueClass_nonneg]) (by positivity)
  let t := s.sup id
  have incl : s ⊆ Icc 0 (2^(b+t+1)) := by
    intro n hn
    have hn' : n ≤ t := le_sup (f:=id) hn
    exact mem_Icc.mpr ⟨Nat.zero_le _,hn'.trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))⟩
  have hprime := sum_le_sum_of_subset_of_nonneg incl (fun n _ _ => nonneg a x n)
  rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
    show primeWeight a x 0 = 0 by simp [primeWeight], zero_add] at hprime
  have hs := sum_le_sum (s:=s) fun n _ => split a hx n
  rw [sum_add_distrib] at hs
  have rate := accumulate a hx hc low t
  have rem : 0 ≤ c*((2:ℝ)^(x-1))⁻¹^(b+t) := by positivity
  unfold early
  apply (mul_le_mul_of_nonneg_left (hs.trans (add_le_add hprime hother)) pos.le).trans
  linarith only [rate,rem]

variable [NeZero q] {a : ZMod q}

theorem often (ha : IsUnit a) {c : ℝ} (hc : 0 ≤ c)
    (small : c < (q.totient:ℝ)⁻¹) (b : ℕ) :
    ∃ j > b, c*2^j < (j+1:ℝ)*(block a j).card := by
  by_contra! low
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  let H := early a b + C
  let d := (q.totient:ℝ)⁻¹ - c
  have dp : 0 < d := sub_pos.mpr small
  let u := min 1 (d/(|H|+1))
  have pos : 0 < u := lt_min zero_lt_one (by positivity)
  have lt : u*H < d :=
    (mul_lt_mul_of_pos_left (show H < |H|+1 from
      (le_abs_self _).trans_lt (by linarith)) pos).trans_le
      ((le_div_iff₀ (by positivity : 0 < |H|+1)).mp (min_le_right ..))
  have hx : 1+u ∈ Set.Ioc (1:ℝ) 2 := by
    have : u ≤ 1 := min_le_left ..
    constructor <;> linarith
  have lower := mul_le_mul_of_nonneg_left (hC hx) pos.le
  have upper := bound_total a hx.1 hc low
  rw [show 1+u-1 = u by ring,mul_sub,mul_div_cancel₀ _ pos.ne'] at lower
  rw [show 1+u-1 = u by ring] at upper
  unfold H d at lt
  linarith only [lower,upper,lt]

/-- Infinitely many blocks have substantially more than just one prime.
The coefficient 1/2 is a convenient rational choice in the preceding theorem. -/
theorem frequent (ha : IsUnit a) (b : ℕ) :
    ∃ j > b, 2^j < 2*q.totient*(j+1)*(block a j).card := by
  have p : 0 < (q.totient : ℝ) := by exact_mod_cast q.totient.pos_of_neZero
  obtain ⟨j,hj,v⟩ := often ha (c:=(q.totient:ℝ)⁻¹/2) (by positivity)
    (div_lt_self (by positivity) one_lt_two) b
  refine ⟨j,hj,?_⟩
  have eq : ((q.totient:ℝ)⁻¹/2)*2^j = 2^j/(2*q.totient) := by field_simp
  rw [eq,div_lt_iff₀ (by positivity)] at v
  have r : (2:ℝ)^j < 2*q.totient*(j+1)*(block a j).card := by linarith only [v]
  exact_mod_cast r

#print axioms frequent
end
end PrimeBlocks
