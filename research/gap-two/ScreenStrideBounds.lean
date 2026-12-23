import ScreenPriceExact

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m X : ℕ} (s : Stride m)
namespace Stride

def earned (X : ℕ) :=
  ∑ p ∈ sift X, s.readings.atIndex (cardFactors (p+2)-1)

theorem rate_nonneg : 0 ≤ s.fine := by unfold fine; positivity

theorem multiple : s.q ∣ s.len := ⟨s.gap,by rw [mul_comm,s.split]⟩

theorem earned_id (X : ℕ) :
    s.earned X = (1+s.fine)*(tied X (span X) s.len).card -
      s.fine*(tied X (span X) s.q).card := by
  rw [tied,tied,←sum_boole,←sum_boole,Finset.mul_sum,Finset.mul_sum,←sum_sub_distrib,earned]
  refine sum_congr rfl fun p _ => ?_
  rw [s.points_at]
  by_cases l : s.len ∣ cardFactors (p+2)-1
  · rw [if_pos l,if_pos l,if_pos (s.multiple.trans l)]
    ring
  rw [if_neg l,if_neg l]
  split <;> ring

theorem bias (t : corn X ⊆ Barrier.head X) :
    s.earned X - (Soft.twins X).card =
      (1+s.fine)*shadow X s.len - s.fine*shadow X s.q := by
  rw [s.earned_id,primary _ _ _ (retain t),primary _ _ _ (retain t),shadow,shadow]
  push_cast
  ring

theorem cost (t : corn X ⊆ Barrier.head X) :
    -(s.fine*shadow X s.q) ≤ s.earned X - (Soft.twins X).card ∧
    s.earned X - (Soft.twins X).card ≤ shadow X s.len := by
  have u : shadow X s.len ≤ shadow X s.q := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p j
    obtain ⟨a,b⟩ := mem_filter.mp j
    obtain ⟨c,d⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨c,s.multiple.trans d⟩,b⟩
  have i : 0 ≤ shadow X s.len := Nat.cast_nonneg _
  rw [s.bias t]
  constructor
  · linarith only [mul_nonneg s.rate_nonneg i,i]
  · linarith only [mul_le_mul_of_nonneg_left u s.rate_nonneg]

def overCost (X : ℕ) := upperCost X ((s.len+1)/3)
def under (X : ℕ) := s.fine * upperCost X ((s.q+1)/3)

theorem all_bounds : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, ∀ s : Stride m,
    s.earned X / forecast X - s.overCost X ≤ (Soft.twins X).card / forecast X ∧
    (Soft.twins X).card / forecast X ≤ s.earned X / forecast X + s.under X := by
  filter_upwards [relative,subset_root,eventually_gt_atTop 1] with X z t x m a
  have f := Moving.positive x
  have v : shadow X a.len ≤ a.overCost X * forecast X :=
    z a.len _ (by omega)
  have w : shadow X a.q ≤ upperCost X ((a.q+1)/3)*forecast X :=
    z a.q _ (by omega)
  have g := a.cost t
  constructor
  · rw [le_div_iff₀ f,sub_mul,div_mul_cancel₀ _ f.ne']
    linarith only [g.2,v]
  rw [div_le_iff₀ f,add_mul,div_mul_cancel₀ _ f.ne',under]
  linarith only [g.1,mul_le_mul_of_nonneg_left w a.rate_nonneg]
end Stride

#print axioms Stride.earned_id
#print axioms Stride.bias
#print axioms Stride.cost
#print axioms Stride.all_bounds
end
end GapTwo.Screen
