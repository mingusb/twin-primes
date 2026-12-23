module
public import Strip.Residue

@[expose] public section


/-! A direct square majorant for every actual prime p. Repeated
representations only increase the majorant. -/
namespace Strip
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open Real Filter Finset Wu2004MeanValue
open Classical
open scoped Topology
noncomputable section

abbrev Pair := Σ _ : ℕ, ℕ
def pairs (X : ℕ) (b : ℝ) : Finset Pair := (factors X b).sigma (slice X)
def candidate (i : Pair) := i.1*i.2-2
def sqWeight (X : ℕ) (δ : ℝ) (n : ℕ) :=
  (∑ d ∈ carrier X δ, if d ∣ n then coeff X δ d else 0)^2
def majorant (X : ℕ) (b δ : ℝ) :=
  ∑ i ∈ pairs X b, sqWeight X δ (candidate i)

variable {X p : ℕ} {b δ : ℝ}

theorem unit_at_prime (d : δ < 1/2) (h : p.Prime) (big : radius X δ < p) :
    sqWeight X δ p = 1 := by
  unfold sqWeight
  rw [sum_eq_single_of_mem 1 (contains_one X d)]
  · simp [coeff_one X d]
  intro n hn n1
  have lt := (mem_carrier.mp hn).2.trans_lt big
  simp [Nat.dvd_prime h,n1,lt.ne]

theorem majorize (d : δ < 1/2) (h : radius X δ ≤ X)
    (i : ∀ p ∈ rows X, ∃ m ∈ factors X b, ∃ r ∈ slice X m, m*r = p+2) :
    ((rows X).card:ℝ) ≤ majorant X b δ := by
  let s := (pairs X b).filter fun t => candidate t ∈ rows X
  have sub : rows X ⊆ s.image candidate := by
    intro p hp
    obtain ⟨m,hm,r,hr,e⟩ := i p hp
    have he : candidate ⟨m,r⟩ = p := by simp [candidate,e]
    apply mem_image.mpr
    exact ⟨⟨m,r⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨hm,hr⟩,he.symm ▸ hp⟩,he⟩
  have one (t : Pair) (ht : t ∈ s) : sqWeight X δ (candidate t) = 1 := by
    have mt := (mem_filter.mp ht).2
    have pr := (mem_filter.mp (mem_filter.mp mt).1).1
    obtain ⟨f,g⟩ := mem_filter.mp pr
    exact unit_at_prime d g (h.trans_lt (mem_Ioc.mp f).1)
  calc
    _ ≤ (s.card:ℝ) := Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)
    _ = ∑ t ∈ s, sqWeight X δ (candidate t) := by
      rw [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

def divisors (X : ℕ) (δ : ℝ) := carrier X δ ×ˢ carrier X δ
def joint (p : ℕ × ℕ) := p.1.lcm p.2
def pairCoeff (X : ℕ) (δ : ℝ) (p : ℕ × ℕ) := coeff X δ p.1 * coeff X δ p.2

theorem expand_square (X n : ℕ) (δ : ℝ) :
    sqWeight X δ n = ∑ p ∈ divisors X δ,
      pairCoeff X δ p * (if joint p ∣ n then (1:ℝ) else 0) := by
  rw [sqWeight,sq,sum_mul_sum,divisors,sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i ∣ n <;> by_cases k : j ∣ n <;>
    simp [pairCoeff,joint,Nat.lcm_dvd_iff,h,k]

theorem exchange (X : ℕ) (b δ : ℝ) :
    majorant X b δ = ∑ p ∈ divisors X δ, pairCoeff X δ p * count X b (joint p) := by
  unfold majorant
  simp_rw [expand_square]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [←mul_sum,pairs,sum_sigma]
  rfl

def weightedError (X : ℕ) (b δ : ℝ) :=
  ∑ p ∈ divisors X δ, pairCoeff X δ p * residual X b (joint p)

theorem together {i : ℕ × ℕ} (hi : i ∈ divisors X δ) :
    joint i ∣ moduli X δ ∧ 0 < joint i ∧ joint i ≤ limitQ X δ := by
  obtain ⟨p,q⟩ := mem_product.mp hi
  obtain ⟨u,v⟩ := mem_carrier.mp p
  obtain ⟨s,t⟩ := mem_carrier.mp q
  have pi := Nat.pos_of_mem_divisors (mem_filter.mp p).1
  have qi := Nat.pos_of_mem_divisors (mem_filter.mp q).1
  rw [limitQ,sq]
  exact ⟨Nat.lcm_dvd u s,Nat.lcm_pos pi qi,(Nat.lcm_le_mul pi qi).trans
    (Nat.mul_le_mul v t)⟩

theorem main_error (small : ∀ m ∈ factors X b, radius X δ < m)
    (hl : ∀ m ∈ factors X b, bot X m ≤ top X m) :
    majorant X b δ = factor X δ * products X b + weightedError X b δ := by
  have r : factor X δ = ∑ i ∈ divisors X δ, pairCoeff X δ i / (joint i).totient := by
    rw [divisors,sum_product]
    rfl
  rw [exchange,r,sum_mul,weightedError,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [expansion (together hi).1 small hl]
  ring

#print axioms majorize
#print axioms main_error
theorem weighted_le (hd : δ < 1/2) (X : ℕ) (b : ℝ) :
    weightedError X b δ ≤ normError X b δ := by
  let P := moduli X δ
  let E (d : ℕ) := if d ≤ limitQ X δ then |residual X b d| else 0
  have sqp : Squarefree P := liuPaperQModulus_squarefree _ _
  have sub : divisors X δ ⊆ P.divisors ×ˢ P.divisors :=
    product_subset_product (filter_subset _ _) (filter_subset _ _)
  have lt : (P.divisors.filter fun d => d ≤ limitQ X δ) ⊆ Icc 1 (limitQ X δ) := by
    intro d e
    obtain ⟨h,k⟩ := mem_filter.mp e
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,k⟩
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
    _ = ∑ d ∈ P.divisors with d ≤ limitQ X δ, wuModulusWeight d * |residual X b d| := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d h
      have sqd : Squarefree d := sqp.squarefree_of_dvd (Nat.dvd_of_mem_divisors h)
      have μ : (↑(ArithmeticFunction.moebius d : ℤ):ℝ)^2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree sqd
      simp [E,wuModulusWeight,μ,mul_ite]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg lt
      (fun d _ _ => mul_nonneg (wuModulusWeight_nonneg d) (abs_nonneg _))

theorem sieve {η : ℝ} (e : 0 < η) (hb : 1/2 < b) (hi : b < 3/5)
    (p : 0 < δ) (q : δ < 1/2) :
    ∀ᶠ X : ℕ in atTop, ((rows X).card:ℝ) ≤ factor X δ * products X b + η*forecast X := by
  filter_upwards [distribution e hi p q,covered hb,min_size hi 2,halfslot,
    eventually_ge_atTop 2] with X r i low s x
  have u := (size_le (show 0 < X by omega) p q).trans s
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have le : radius X δ ≤ X := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact u.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num [a] : a ≤ 1)).trans_eq
      (Real.rpow_one _))
  refine (majorize q le i).trans ?_
  rw [main_error (fun m hm => Nat.cast_lt.mp (u.trans_lt (factor_iff.mp hm).1))
    (fun m hm => (endpoints x (factor_iff.mp hm).2.2.pos (low m hm)).2.1)]
  exact add_le_add le_rfl ((weighted_le q X b).trans r)

#print axioms sieve

end
end Strip
