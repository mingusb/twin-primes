import TwinPay
import Strip.PacketSieve

/-! A coarse majorant is enough to compare a penalty with all the
positive points combined. The least common multiple calculation uses
the same square and divisor costs as Strip.PacketSieve. -/
namespace GapTwo.Bill
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Filter Real Classical
open MathlibNt.SieveTheory.LiuWeight
noncomputable section

def bill (X : ℕ) (δ : ℝ) :=
  ∑ i ∈ divisors X δ, pairCoeff X δ i * remainder X (joint i)

theorem prime_square (X : ℕ) (δ : ℝ) :
    (∑ p ∈ primes X, sqWeight X δ (p+2)) = factor X δ * (primes X).card + bill X δ := by
  have t : factor X δ = ∑ i ∈ divisors X δ, pairCoeff X δ i / (joint i).totient := by
    rw [divisors,sum_product]
    rfl
  simp_rw [expand_square]
  rw [sum_comm,t,sum_mul,bill,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←Finset.mul_sum,remainder,mean,classSize]
  ring

theorem weighted {X : ℕ} (x : 1 ≤ X) (h : (limitQ X 0.2:ℝ) ≤ (X:ℝ)^(1/3:ℝ)) :
    bill X 0.2 ≤ cost X := by
  let δ := (0.2:ℝ)
  have hd : δ < 1/2 := by norm_num [δ]
  let P := moduli X δ
  let E (d : ℕ) := if d ≤ limitQ X δ then |remainder X d| else 0
  have sqp : Squarefree P := liuPaperQModulus_squarefree _ _
  have sub : divisors X δ ⊆ P.divisors ×ˢ P.divisors :=
    product_subset_product (filter_subset _ _) (filter_subset _ _)
  have lt : (P.divisors.filter fun d => d ≤ limitQ X δ) ⊆ simple X := by
    intro d e
    obtain ⟨u,v⟩ := mem_filter.mp e
    have p := Nat.dvd_of_mem_divisors u
    have t : (d:ℝ) ≤ (X:ℝ)^(1/3:ℝ) := (Nat.cast_le.mpr v).trans h
    have k : d ≤ X := Nat.cast_le.mp (t.trans (Real.rpow_le_self_of_one_le
      (Nat.one_le_cast.mpr x) (by norm_num)))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors u,k⟩,
      Nat.coprime_two_left.mp (two_coprime p),t⟩,sqp.squarefree_of_dvd p⟩
  unfold bill
  calc
    _ ≤ ∑ i ∈ divisors X δ, E (joint i) := by
      apply sum_le_sum
      intro i hi
      have c : |pairCoeff X δ i| ≤ 1 := by
        rw [pairCoeff,abs_mul]
        exact (mul_le_mul (coeff_abs X i.1 hd) (coeff_abs X i.2 hd)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      unfold E
      rw [if_pos (together hi).2.2]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) c
    _ ≤ ∑ i ∈ P.divisors ×ˢ P.divisors, E (joint i) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro i _ _
      unfold E
      split <;> simp
    _ = ∑ d ∈ P.divisors, (3:ℝ)^d.primeFactors.card * E d := by
      rw [sum_product,AnalyticNumberTheory.Sieve.lcmPairWeightedSum P sqp E]
      rfl
    _ = ∑ d ∈ P.divisors with d ≤ limitQ X δ,
          (3:ℝ)^d.primeFactors.card * |remainder X d| := by simp [sum_filter,E,mul_ite]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg lt (fun _ _ _ => by positivity)

theorem upper : ∀ᶠ X : ℕ in atTop, ((Soft.twins X).card:ℝ) ≤ 16 * forecast X := by
  filter_upwards [level,paid,sharp (τ:=6) (δ:=0.2) (by norm_num) (by norm_num)
    (by norm_num),band_limit.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
    halfslot,eventually_gt_atTop 1] with X l p h j k x
  have xp : 1 ≤ (X:ℝ) := by exact_mod_cast x.le
  have g : 0 < (X:ℝ) := by linarith
  have y := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have c := positive_c₂
  have b : radius X 0.2 ≤ X := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (size_le (by omega) (by norm_num : (0:ℝ)<0.2) (by norm_num)).trans
      (k.trans (Real.rpow_le_self_of_one_le xp (by norm_num [Strip.a])))
  have t : ((Soft.twins X).card:ℝ) ≤ ∑ i ∈ primes X, sqWeight X 0.2 (i+2) := by
    rw [Soft.twins,←sum_boole]
    apply sum_le_sum
    intro i m
    split
    next w =>
      have z := (mem_Ioc.mp (mem_filter.mp m).1).1
      rw [unit_at_prime (by norm_num) w (by omega)]
    exact sq_nonneg _
  have w := (weighted (by omega) l).trans p
  have u : ((primes X).card:ℝ) ≤ 2 * X / log X := by
    rw [le_div_iff₀ y]
    exact ((div_lt_iff₀ g).mp j).le
  have a : factor X 0.2 * (primes X).card ≤ 14 * forecast X := by
    refine (mul_le_mul h u (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    unfold forecast
    ring
  rw [prime_square] at t
  linarith only [t,w,a]

#print axioms upper
end
end GapTwo.Bill
