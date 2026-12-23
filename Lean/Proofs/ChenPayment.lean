module
public import ChenTriplet
public import ChenMarks

@[expose] public section


namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {x p r s q : ℕ}
def fee (x p : ℕ) := hit r12 x p + hit r13 x p + 2 * hit r14 x p
theorem fee_ge (x p : ℕ) : 0 ≤ fee x p := by
  unfold fee
  linarith only [hit_ge r12 x p,hit_ge r13 x p,hit_ge r14 x p]
theorem fee_le (x : ℕ) : ∑ p ∈ supp x, fee x p ≤ charges x := by
  simp only [fee,sum_add_distrib,← mul_sum,charges]
  exact add_le_add (add_le_add (total_hits r12 x) (total_hits r13 x))
    (mul_le_mul_of_nonneg_left (total_hits r14 x) (by norm_num))

theorem at_least_one {f : Finset ℕ} (m : r ∈ f) : (1:ℝ) ≤ f.card := by
  exact_mod_cast card_pos.mpr ⟨r,m⟩
theorem at_least_two {f : Finset ℕ} (m : r ∈ f) (n : s ∈ f) (a : r < s) :
    (2:ℝ) ≤ f.card := by
  have b := one_lt_card.mpr ⟨_,m,_,n,a.ne⟩
  exact_mod_cast (show 2 ≤ f.card from b)

theorem mid_fee (h : Sorted x p r s q) (a : 5/36 ≤ size x r) (b : size x r < 2/7)
    (small : k x p = 0) : weight x p ≤ (j x p:ℝ) + fee x p := by
  have m : r ∈ middle x p := mem_filter.mpr ⟨h.factors.1,a,b⟩
  have L : (1:ℝ) ≤ l x p := at_least_one m
  have t := no_small small
  have z : 0 ≤ (j x p:ℝ) := by positivity
  have e := fee_ge x p
  by_cases s0 : size x s < 2/7
  · have u : s ∈ middle x p := mem_filter.mpr
      ⟨h.factors.2.1,a.trans h.ordering.2.2.1.le,s0⟩
    have d : (2:ℝ) ≤ l x p := at_least_two m u h.lower
    linarith
  have h13 := h.apply (w:=r13) a b (le_of_not_gt s0)
  unfold fee
  rw [h13]
  by_cases s1 : size x s < 1/3
  · have u : s ∈ top x p := mem_filter.mpr ⟨h.factors.2.1,le_of_not_gt s0,s1⟩
    have d : (1:ℝ) ≤ j x p := at_least_one u
    linarith only [hit_ge r12 x p,hit_ge r14 x p,t,L,d]
  · rw [h.apply (w:=r12) h.ordering.1 h.ordering.2.1 (le_of_not_gt s1)]
    linarith only [hit_ge r14 x p,t,L,z]

theorem end_fee (h : Sorted x p r s q) (a : 2/7 ≤ size x r)
    (small : k x p = 0) : weight x p ≤ (j x p:ℝ) + fee x p := by
  obtain ⟨b,c,d,_⟩ := h.ordering
  have m : r ∈ top x p := mem_filter.mpr ⟨h.factors.1,a,c⟩
  have t := no_small small
  have z : 0 ≤ (l x p:ℝ) := by positivity
  unfold fee
  rw [h.apply (w:=r14) a c d.le]
  by_cases s0 : size x s < 1/3
  · have u : s ∈ top x p := mem_filter.mpr ⟨h.factors.2.1,a.trans d.le,s0⟩
    have J : (2:ℝ) ≤ j x p := at_least_two m u h.lower
    linarith only [J,t,z,hit_ge r12 x p,hit_ge r13 x p]
  · have J : (1:ℝ) ≤ j x p := at_least_one m
    rw [h.apply (w:=r12) b c (le_of_not_gt s0)]
    linarith only [J,t,z,hit_ge r13 x p]

theorem triple_fee (h : Sorted x p r s q) (g : k x p ≤ 1) :
    weight x p ≤ (j x p:ℝ) + fee x p := by
  obtain ⟨a,b,c,_⟩ := h.ordering
  rcases Nat.eq_zero_or_pos (k x p) with k0|k1
  · have d : 5/36 ≤ size x r := by
      by_contra! e
      have t : r ∈ smalls x p := mem_filter.mpr ⟨h.factors.1,e⟩
      have L : 0 < k x p := card_pos.mpr ⟨_,t⟩
      omega
    rcases lt_or_ge (size x r) (2/7) with A|A
    · exact mid_fee h d A k0
    · exact end_fee h A k0
  have t := one_small (show k x p = 1 by omega)
  have e := fee_ge x p
  have L : 0 ≤ (l x p:ℝ) := by positivity
  have J : 0 ≤ (j x p:ℝ) := by positivity
  have u : 5/36 ≤ size x s := by
    by_contra! f
    have i : r ∈ smalls x p := mem_filter.mpr ⟨h.factors.1,c.trans f⟩
    have j : s ∈ smalls x p := mem_filter.mpr ⟨h.factors.2.1,f⟩
    have K : 1 < k x p := one_lt_card.mpr ⟨_,i,_,j,h.lower.ne⟩
    omega
  by_cases w : size x s < 2/7
  · have v : s ∈ middle x p := mem_filter.mpr ⟨h.factors.2.1,u,w⟩
    have m : (1:ℝ) ≤ l x p := at_least_one v
    linarith
  by_cases y : size x s < 1/3
  · have v : s ∈ top x p := mem_filter.mpr ⟨h.factors.2.1,le_of_not_gt w,y⟩
    have m : (1:ℝ) ≤ j x p := at_least_one v
    linarith
  unfold fee
  rw [h.apply (w:=r12) a b (le_of_not_gt y)]
  linarith only [hit_ge r13 x p,hit_ge r14 x p,t,L,J]

def pay (x p : ℕ) := if p ∈ chenSet x then (4:ℝ) else 0
theorem pointwise (h : p ∈ supp x) :
    weight x p ≤ pay x p + fee x p + (j x p:ℝ) + residual x p := by
  have a : 0 ≤ pay x p := by unfold pay; split <;> norm_num
  have b := fee_ge x p
  have c : 0 ≤ residual x p := le_max_left _ _
  have d : 0 ≤ (j x p:ℝ) := by positivity
  by_cases s : 2 ≤ k x p
  · have u := ((least s _).mp (le_refl _)).2
    linarith
  have u : k x p ≤ 1 := by omega
  rcases lt_trichotomy (fac p).card 3 with e|e|e
  · rw [pay,ite_eq_left (low_product h (by omega))]
    have f : 0 ≤ (l x p:ℝ) := by positivity
    rcases Nat.eq_zero_or_pos (k x p) with v|v
    · linarith [no_small v]
    · linarith [one_small (show k x p = 1 by omega)]
  · obtain ⟨i,m,n,y⟩ := three h e
    linarith [triple_fee y u]
  · linarith [four h e u]
#print axioms pointwise

end
end Calculator.ChenCharge
