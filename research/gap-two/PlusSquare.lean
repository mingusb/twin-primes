import PlusPacket

/-! Positive-shift square weights, adapted from Strip.PacketSieve.
An observation consists of m, r prime and m*r+2 prime. -/
namespace GapTwo.Plus
open Strip
open Strip.Packet (ready fits Family min_size pairs)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open Real Filter Finset Wu2004MeanValue Classical
noncomputable section
variable {X : ℕ} {δ : ℝ} {s : Family} {S : Finset ℕ}

def majorant (X : ℕ) (s : Family) (δ : ℝ) :=
  ∑ i ∈ pairs X s, sqWeight X δ (i.1*i.2+2)

theorem majorize (d : δ < 1/2) (h : radius X δ ≤ X)
    (P : ∀ n ∈ S, X < n ∧ (n+2).Prime)
    (i : ∀ n ∈ S, ∃ m ∈ s X, ∃ r ∈ slice X m, m*r = n) :
    ((S).card:ℝ) ≤ majorant X s δ := by
  let J (t : Strip.Pair) := t.1*t.2
  let subrows := (pairs X s).filter fun t => J t ∈ S
  have sub : S ⊆ subrows.image J := by
    intro n hn
    obtain ⟨m,hm,r,hr,e⟩ := i n hn
    apply mem_image.mpr
    exact ⟨⟨m,r⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨hm,hr⟩,by change m*r ∈ S; rwa [e]⟩,e⟩
  have one (t : Strip.Pair) (ht : t ∈ subrows) : sqWeight X δ (t.1*t.2+2) = 1 := by
    obtain ⟨l,p⟩ := P (J t) (mem_filter.mp ht).2
    exact unit_at_prime d p (h.trans_lt (l.trans (by omega : J t < J t + 2)))
  calc
    _ ≤ (subrows.card:ℝ) := Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)
    _ = ∑ t ∈ subrows, sqWeight X δ (t.1*t.2+2) := by
      rw [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem exchange (X : ℕ) (s : Family) (δ : ℝ) :
    majorant X s δ = ∑ p ∈ divisors X δ, pairCoeff X δ p * count X s (joint p) := by
  unfold majorant
  simp_rw [expand_square]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [←mul_sum,Packet.pairs,sum_sigma]
  rfl

def weightedError (X : ℕ) (s : Family) (δ : ℝ) :=
  ∑ p ∈ divisors X δ, pairCoeff X δ p * residual X s (joint p)

theorem main_error (good : ∀ m ∈ s X, fits X m)
    (small : ∀ m ∈ s X, ∀ t, t ∣ moduli X δ → m.Coprime t)
    (hl : ∀ m ∈ s X, bot X m ≤ top X m) :
    majorant X s δ = factor X δ * Packet.products X s + weightedError X s δ := by
  have r : factor X δ = ∑ i ∈ divisors X δ, pairCoeff X δ i / (joint i).totient := by
    rw [divisors,sum_product]
    rfl
  rw [exchange,r,sum_mul,weightedError,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [expansion (together hi).1 good small hl]
  ring

#print axioms majorize
#print axioms main_error
theorem weighted_le (hd : δ < 1/2) (X : ℕ) (s : Family) :
    weightedError X s δ ≤ normError X s δ := by
  let P := moduli X δ
  let E (d : ℕ) := if d ≤ limitQ X δ then |residual X s d| else 0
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
    _ = ∑ d ∈ P.divisors with d ≤ limitQ X δ, wuModulusWeight d * |residual X s d| := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d h
      have sqd : Squarefree d := sqp.squarefree_of_dvd (Nat.dvd_of_mem_divisors h)
      have μ : (↑(ArithmeticFunction.moebius d : ℤ):ℝ)^2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree sqd
      simp [E,wuModulusWeight,μ,mul_ite]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg lt
      (fun d _ _ => mul_nonneg (wuModulusWeight_nonneg d) (abs_nonneg _))


theorem sieve {η : ℝ} {A : Family} (e : 0 < η) (ok : ready s)
    (cap : ∀ᶠ X : ℕ in atTop, ∀ n ∈ A X, X < n ∧ (n+2).Prime ∧
      ∃ m ∈ s X, ∃ r ∈ slice X m, m*r = n)
    (rf : Packet.clean s δ) (p : 0 < δ) (q : δ < 1/2) :
    ∀ᶠ X : ℕ in atTop, ((A X).card:ℝ) ≤
      factor X δ * Packet.products X s + η*forecast X := by
  filter_upwards [distribution e ok p q,ok,cap,rf,min_size ok 2,halfslot,
    eventually_ge_atTop 2] with X r w i m0 low sl x
  have u := (size_le (show 0 < X by omega) p q).trans sl
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have le : radius X δ ≤ X := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact u.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num [a] : a ≤ 1)).trans_eq
      (Real.rpow_one _))
  refine (majorize q le (fun n h => ⟨(i n h).1,(i n h).2.1⟩) (fun n h => (i n h).2.2)).trans ?_
  rw [main_error w m0 (fun m hm => (endpoints x (w m hm).1 (low m hm)).2.1)]
  exact add_le_add le_rfl ((weighted_le q X s).trans r)

#print axioms sieve
end
end GapTwo.Plus
