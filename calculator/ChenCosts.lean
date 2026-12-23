import ChenGrid
import ChenBridge
import QuarterCosts

/-! Compare the number of close products to a Chen count in one interval.
The three distribution inputs remain explicit. No sieve bound is an axiom. -/
namespace Calculator.ChenBridge
open ShiftTest PrimeWindows.Benchmark Finset ArithmeticFunction Filter
open Aggregate.Price Classical
noncomputable section

def strict : Nested.Cut := ⟨3,11,by decide,by decide,by decide⟩

/-- The new filter uses the upper endpoint, so it goes IN the Chen
population, the reverse of the inclusion in ChenBridge.direct. -/
theorem insideChen (X : ℕ) : Nested.pool strict X ≤ G X := by
  apply card_le_card
  intro p hp
  obtain ⟨m,nt⟩ := mem_filter.mp hp
  obtain ⟨pr,keep⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨pr,?_⟩
  rcases Nested.choices m with prime|pair|bad
  · exact Or.inl (cardFactors_eq_one_iff_prime.mp prime)
  · obtain ⟨q,r,pq,pr',le,least,product⟩ := extract_pair (by omega : 2 ≤ p+2) pair
    have bound : p ≤ 2*X := (inside.mp (mem_filter.mp pr).1).2
    have small : p^3 < q^11 := by
      rw [least]
      exact (Nat.pow_le_pow_left (by omega : p ≤ 2*X+2) 3).trans_lt keep
    exact Or.inr ⟨q,r,pq,pr',product,small,small.trans_le (Nat.pow_le_pow_left le _)⟩
  · exact False.elim (nt bad)

/-- Uniform lower sums for the two corrections (4.14) and (5.4) in
Ratliff, doi:10.5281/zenodo.24441524. The analytic passage from these
sums to the positive shift is the first hypothesis in Inputs. -/
def gridGain : ℝ :=
  ((ChenGrid.initialSum 896 + ChenGrid.quotientSum 896 : ℕ) : ℝ) / ChenGrid.scale

theorem grid_value : gridGain = 95991267495841142 / 1152921504606846976 := by
  unfold gridGain
  rw [ChenGrid.total]
  norm_num [ChenGrid.scale]

def survivorPrice : ℝ := (7/2)*Real.log 3 - 4*Real.log 2 -
    2*Real.log (9/7) + gridGain

theorem survivor_lower : 0.65318 < survivorPrice := by
  have a := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1) 10
  rw [show ((1:ℝ)+1/2)/(1-1/2) = 3 by norm_num] at a
  norm_num [Finset.sum_range_succ] at a
  have b : Real.log 2 < 0.6931472 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.6931472) 11)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have c : Real.log (9/7) < 0.251315 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.251315) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [survivorPrice,grid_value]
  linarith only [a,b,c]

def triplePrice : ℚ := bill (tiles (3/11))

theorem triple_upper : (triplePrice:ℝ) < 0.252633 := by
  have h : triplePrice < 252633/1000000 := by decide +kernel
  have r : (triplePrice:ℝ) < ((252633/1000000:ℚ):ℝ) := Rat.cast_lt.mpr h
  norm_num at r ⊢
  exact r

/-- All counts refer to (X,2X]. The price of close products here is
an interval estimate, not the difference of two cumulative upper bounds. -/
structure Inputs : Prop where
  survivors : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (survivorPrice-ε)*forecast X ≤ (Nested.rows strict X).card
  triples : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (Nested.count strict X 3:ℝ) ≤ ((triplePrice:ℝ)+ε)*forecast X
  close : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (nearCount X:ℝ) ≤ (4*Real.log (101/99)+ε)*forecast X

theorem floors (a : Inputs) : ∀ᶠ X : ℕ in atTop,
    0.400547*forecast X ≤ (G X:ℝ) ∧ (nearCount X:ℝ) ≤ 0.08001*forecast X := by
  have s : 4*Real.log (101/99) < 0.08001 := ShiftTest.coefficient
  filter_upwards [a.survivors _ (sub_pos.mpr survivor_lower),
      a.triples _ (sub_pos.mpr triple_upper),a.close _ (sub_pos.mpr s)] with X h d n
  rw [sub_sub_cancel] at h
  rw [add_sub_cancel] at d n
  have w := Nested.supply (c:=strict) h d
  have i : (Nested.pool strict X:ℝ) ≤ G X := Nat.cast_le.mpr (insideChen X)
  exact ⟨by linarith only [w,i],n⟩

theorem close_margin (a : Inputs) : ∀ᶠ X : ℕ in atTop,
    0.000497*forecast X + 5*nearCount X ≤ (G X:ℝ) := by
  filter_upwards [floors a] with X h
  linarith only [h.1,h.2]

theorem close_lt (a : Inputs) : ∀ᶠ X : ℕ in atTop, 5*nearCount X < G X := by
  filter_upwards [close_margin a,eventually_ge_atTop 2] with X h big
  have m := forecast_gt (show 1 < X by omega)
  have l : (5:ℝ)*nearCount X < G X := by linarith only [h,m]
  exact_mod_cast l

/-- The strict margin permits a far share as high as 80.02 percent.
The quantitative conclusion is for the original doubling interval. -/
theorem per_band (a : Inputs) : ∀ᶠ X : ℕ in atTop,
    5000*Nested.far Nested.base X ≤ 4001*Nested.pool Nested.base X →
    0.0000192906*forecast X ≤ (T X:ℝ) := by
  filter_upwards [floors a,eventually_ge_atTop (2^11)] with X h big
  intro f
  have v : (5000:ℝ)*Nested.far Nested.base X ≤ 4001*Nested.pool Nested.base X := by
    exact_mod_cast f
  have l := comparison big (f:=0.8002) (by norm_num) (by linarith only [v])
  linarith only [l,h.1,h.2]

theorem from_share (a : Inputs)
    (far : ∀ k, ∃ X ≥ k, 5000*Nested.far Nested.base X ≤ 4001*Nested.pool Nested.base X) :
    PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (per_band a)
  apply TwinSpecification.unbounded.mpr
  intro n
  obtain ⟨X,big,f⟩ := far (max n (max b 2))
  have h := hb X (by omega) f
  have m := forecast_gt (show 1 < X by omega)
  have live : (0:ℝ) < T X := by linarith only [m,h]
  have p : 0 < T X := by exact_mod_cast live
  obtain ⟨q,hp⟩ := card_pos.mp p
  obtain ⟨hx,tw⟩ := mem_filter.mp hp
  exact ⟨q,lt_of_le_of_lt (by omega : n ≤ X) (inside.mp hx).1,tw⟩

#print axioms grid_value
#print axioms insideChen
#print axioms survivor_lower
#print axioms triple_upper
#print axioms close_margin
#print axioms close_lt
#print axioms per_band
#print axioms from_share
end
end Calculator.ChenBridge
