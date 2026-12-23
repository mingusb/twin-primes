import RelativeLoss
import MarginGrowth

/-! If every sufficiently late dyad fails, a fixed deficit must persist
in the count from 1 all the way up to *every* large endpoint. -/
namespace GapTwo.Moments
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Finset Real Classical
open scoped Topology
noncomputable section

def prefixPairs (n : ℕ) := (Ioc 0 n).filter fun p => p.Prime ∧ (p+2).Prime

theorem prefix_split (n : ℕ) : (prefixPairs (2*n)).card =
    (prefixPairs n).card + (Soft.twins n).card := by
  have h : prefixPairs (2*n) = prefixPairs n ∪ Soft.twins n := by
    ext p
    simp only [prefixPairs,Soft.twins,primes,mem_union,mem_filter,mem_Ioc]
    by_cases h : p ≤ n
    · grind
    grind
  rw [h,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro p a b
  exact (mem_Ioc.mp (mem_filter.mp a).1).2.not_gt
    (mem_Ioc.mp (mem_filter.mp (mem_filter.mp b).1).1).1

theorem prefix_le {n m : ℕ} (a : n ≤ 2*m) :
    (prefixPairs n).card ≤ (prefixPairs m).card + (Soft.twins m).card := by
  rw [←prefix_split]
  exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right a))

theorem compare_half {b B : ℝ} (p : 0 < b) (u : b < B) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2*m ≤ n+1 → n ≤ 2*m →
    (b+B)*forecast m ≤ B*forecast n := by
  have a := (((tendsto_const_nhds (x:=log 2)).div_atTop logX).const_add 1).pow 2
  have d := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_sub 2
  have t := (d.const_mul B).sub (a.const_mul (b+B))
  have y : 0 < B*(2-0)-(b+B)*(1+0)^2 := by linarith
  filter_upwards [t.eventually (lt_mem_nhds y),eventually_gt_atTop 1] with m z v
  intro n h i
  have xx : 1 < (m:ℝ) := by exact_mod_cast v
  have yy : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have xm : 0 < (m:ℝ) := by linarith
  have yn : 0 < (n:ℝ) := by linarith
  have l := Real.log_pos xx
  have j := Real.log_pos yy
  have c := positive_c₂
  have w := p.trans u
  have r : 2*(m:ℝ) ≤ n+1 := by exact_mod_cast h
  have e : log (n:ℝ) ≤ log (m:ℝ)+log 2 := by
    rw [←Real.log_mul xm.ne' (by norm_num : (2:ℝ)≠0)]
    exact Real.log_le_log yn (by exact_mod_cast (show n ≤ m*2 by omega))
  change 0 < B*(2-1/(m:ℝ))-(b+B)*(1+log 2/log m)^2 at z
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j.le e 2)
    (by positivity : 0 ≤ (b+B)*(m:ℝ))
  have f := mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ B*(log m)^2)
  rw [forecast,forecast]
  field_simp at z ⊢
  linarith only [z,g,f]

#print axioms prefix_split
#print axioms compare_half
end
end GapTwo.Moments
