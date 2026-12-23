import ScreenRepeatLimit

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {X p r h : ℕ}
def late (X r : ℕ) := (sift X).filter fun p => 3*r ≤ cardFactors (p+2)

theorem late_cases (X r : ℕ) : late X r ⊆ rich X r ∪ dup X := by
  intro p m
  obtain ⟨h,b⟩ := mem_filter.mp m
  rw [mem_union]
  by_cases a : Squarefree (p+2)
  · rw [cardFactors_apply,←List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp a),Nat.toFinset_factors] at b
    exact Or.inl (mem_filter.mpr ⟨h,b⟩)
  · exact Or.inr (mem_filter.mpr ⟨h,a⟩)

def budgetTail (X r : ℕ) :=
  budgetMass X / 2^r + (Strip.Triple.Y X:ℝ)/⌊root X⌋₊

theorem high_count : ∀ᶠ X : ℕ in atTop, ∀ r : ℕ, ((late X r).card:ℝ) ≤ budgetTail X r := by
  filter_upwards [many_factors,eventually_ge_atTop 2] with X t x r
  have a := (card_le_card (late_cases X r)).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr a).trans ?_
  rw [Nat.cast_add,budgetTail]
  exact add_le_add ((le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact t r)) (dup_bound x)

theorem match_high (l : 3*r ≤ h+1) : aliases X (span X) h ⊆ late X r := by
  intro p i
  obtain ⟨t,u⟩ := mem_filter.mp i
  obtain ⟨m,b⟩ := mem_filter.mp t
  have k := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
  have f := mt cardFactors_eq_one_iff_prime.mp u
  have z := Nat.le_of_dvd (by omega) b
  exact mem_filter.mpr ⟨m,by omega⟩

theorem exact_limit : ∀ᶠ X : ℕ in atTop, ∀ h r : ℕ, 3*r ≤ h+1 →
    ((aliases X (span X) h).card:ℝ) ≤ budgetTail X r := by
  filter_upwards [high_count] with X g h r l
  exact (Nat.cast_le.mpr (card_le_card (match_high l))).trans (g r)

theorem relative : ∀ᶠ X : ℕ in atTop, ∀ h r : ℕ, 3*r ≤ h+1 →
    ((aliases X (span X) h).card:ℝ) ≤
      ((span X:ℝ)^2 / 2^r + 1/log X)*forecast X := by
  filter_upwards [many_factors,dup_decay 1 zero_lt_one,eventually_gt_atTop 1] with X t b x h r l
  have a := (card_le_card ((match_high (X:=X) l).trans (late_cases X r))).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr a).trans ?_
  rw [Nat.cast_add,add_mul,div_mul_eq_mul_div,one_div,inv_mul_eq_div]
  rw [pow_one,one_mul,mul_comm] at b
  exact add_le_add ((le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact t r))
    ((le_div_iff₀ (log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X))).mpr b)

#print axioms late_cases
#print axioms high_count
#print axioms match_high
#print axioms exact_limit
#print axioms relative
end
end GapTwo.Screen
