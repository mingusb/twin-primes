import SwitchClipping

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open TwinCharge FactorRange SieveDigits Overlap
attribute [local irreducible] trial area TwinCharge.normal PairBand.saving DoubleSieve.credit


theorem clean_cover (v : Change) (x : ℕ) :
    5*primeCount x ≤ 5*(⌈v.next.e⌉₊:ℝ) + signed v.orig x - v.singles x +
       ∑ p ∈ starts x, newFee v p := by
  let t := (twins x).filter fun p => v.next.e ≤ ((p+2:ℕ):ℝ)
  have sub : t ⊆ starts x := by
    intro p hp
    obtain ⟨w,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp w).1,(mem_filter.mp w).2.1⟩
  have late : twins x ⊆ range ⌈v.next.e⌉₊ ∪ t := by
    intro p hp
    by_cases h : v.next.e ≤ ((p+2:ℕ):ℝ)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    · apply mem_union_left
      apply mem_range.mpr
      have y := lt_of_not_ge h
      have z : p+2 < ⌈v.next.e⌉₊ := Nat.cast_lt.mp (y.trans_le (Nat.le_ceil _))
      omega
  have lim : primeCount x ≤ (⌈v.next.e⌉₊:ℝ) + t.card := by
    have h := (card_le_card late).trans (card_union_le _ _)
    rw [card_range] at h
    unfold primeCount
    exact_mod_cast h

  let C := fun p => (weight v.orig (p+2):ℝ) - TwinCharge.delta v.orig v.next (p+2) + newFee v p
  have val : 5 * (t.card:ℝ) ≤ signed v.orig x - v.singles x + ∑ p ∈ starts x, newFee v p := by
    unfold signed Change.singles
    rw [← sum_sub_distrib,← sum_add_distrib]
    change _ ≤ ∑ p ∈ starts x, C p
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub ?_ (f:=C))
    · apply sum_le_sum
      intro p hp
      obtain ⟨g,h⟩ := mem_filter.mp hp
      have f := (mem_filter.mp g).2.2
      have e := full_value v.orig f (v.last ▸ h)
      have m : TwinCharge.delta v.orig v.next (p+2) = 0 := by
        unfold TwinCharge.delta
        split
        · rw [TwinBins.count,f.primeFactors]
          simp
          exact fun _ => by simpa using (v.next.de.trans h)
        · rfl
      norm_num [C,newFee,e,m]
    · intro p _ _
      dsimp only [C,newFee]
      linarith only [le_max_right (0:ℝ) ((TwinCharge.delta v.orig v.next (p+2):ℝ) -
        weight v.orig (p+2))]
  linarith only [lim,val]

def priceNew (g : ℝ) := 2*(TwinCharge.normal-area-PairBand.saving) + g*TwinCharge.mass

theorem clipped_of_parts {g : ℝ} (p : PairBand.PairSieve) (w : switchedPrice g) :
    TwinCharge.up new20 (priceNew g) := by
  intro e h
  have v : 0<e/2 := by positivity
  filter_upwards [pair_iff.mpr p _ v,w _ v] with x a b
  apply (original_majorant x).trans
  unfold priceNew
  linarith only [a,b]

theorem clipped_price {g : ℝ} (f : Alternative.first) (s : Alternative.extra)
    (w : TwinCharge.up new20 (priceNew g)) :
    CountLimit (Overlap.cap g (PairBand.saving+DoubleSieve.credit)) := by
  intro ε h
  have a := initial_cost (d:=0.725) (show 0 < ε/3 by positivity) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.725 = 0.275 by norm_num] at a
  filter_upwards [a,f _ h,s _ h,w _ h,eventually_ge_atTop 1] with x m t u j k
  have c := clean_cover (trial x) x
  rw [last x k] at c
  unfold priceNew new20 TwinCharge.mass at j
  rw [← Alternative.split]
  unfold Overlap.cap
  unfold TwinCharge.base at t
  linarith only [m,t,u,c,j,mul_nonneg h.le (forecast_ge x)]

#print axioms clean_cover
#print axioms clipped_of_parts
#print axioms clipped_price

end
end Calculator.Switching
