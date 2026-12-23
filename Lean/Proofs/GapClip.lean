module
public import GapBand

@[expose] public section


/-! Subtract the price of a start before charging for interior errors.
Counts for shorter gaps sharpen the number of starts. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer ShiftTest Classical PrimeWindows.Benchmark
noncomputable section

theorem exactly156 (x : ℕ) :
    trueEnds (band x) = near 156 x \ near 155 x := by
  ext n
  constructor
  · intro h
    obtain ⟨a,p,q,l,b⟩ := mem_filter.mp h
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨a,p,n+156,l,le_rfl,q⟩,?_⟩
    intro short
    obtain ⟨_,_,r,u,v,pr⟩ := mem_filter.mp short
    exact b r u (by omega) pr
  intro h
  obtain ⟨yes,no⟩ := mem_sdiff.mp h
  obtain ⟨a,p,q,l,r,pq⟩ := mem_filter.mp yes
  have high : n+155 < q := lt_of_not_ge fun e =>
    no (mem_filter.mpr ⟨a,p,q,l,e,pq⟩)
  refine mem_filter.mpr ⟨a,p,by rwa [← show q=n+156 by omega],by omega,?_⟩
  intro z u v prime
  exact no (mem_filter.mpr ⟨a,p,z,u,by omega,prime⟩)

theorem count156 (x : ℕ) :
    ((near 156 x).card:ℝ) = ((near 155 x).card:ℝ) + (trueEnds (band x)).card := by
  have sub : near 155 x ⊆ near 156 x := by
    intro n hn
    obtain ⟨a,p,q,l,r,pq⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨a,p,q,l,by omega,pq⟩
  rw [exactly156,add_comm]
  exact_mod_cast (card_sdiff_add_card_eq_card sub).symm

theorem atMost {x : ℕ} {s : Finset ℕ} (sub : s ⊆ band x)
    (wide : Bounds ((near 156 x).card:ℝ)) (short : Bounds ((near 155 x).card:ℝ))
    (t : Window x) :
    ((trueEnds s).card:ℝ) ≤ wide.hi - max short.lo t.lo := by
  have card : ((trueEnds s).card:ℝ) ≤ (trueEnds (band x)).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))
  have low : max short.lo t.lo ≤ ((near 155 x).card:ℝ) := by
    apply max_le short.lower
    have nn := Nat.cast_nonneg (α:=ℝ) (misses 155 x).card
    linarith only [t.lower,nn,split_near (by decide : 2 ≤ 155) x]
  linarith only [wide.upper,count156 x,low,card]

theorem split_charge (s : Finset ℕ) (b : ℕ → ℝ) (c : ℝ) :
    charge s b = charge s (fun n => b n-c) + c*((trueEnds s).card:ℝ) := by
  have f : c*((trueEnds s).card:ℝ) = ∑ n ∈ s, c*toll n := by
    simp only [toll,mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul,
      trueEnds,mul_comm]
  rw [f,charge,charge,← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  ring

def clippedBill {x N : ℕ} {s : Finset ℕ} (b : ℕ → ℝ) (test : Screen)
    (big : 3 ≤ x) (extent : ∀ n ∈ s, x < n ∧ n+156 ≤ N)
    (c d : ℝ) (pc : 0 ≤ c) (pd : 0 ≤ d)
    {M E : ℝ} (starts : ((trueEnds s).card:ℝ) ≤ M)
    (errors : ((bandErrors test x N).card:ℝ) ≤ E) :
    Bill (charge s b) := by
  refine ⟨isolatedCost s (fun n => b n-c) test d + d*E + c*M,?_⟩
  rw [split_charge s b c]
  exact add_le_add (localBill (fun n => b n-c) test big extent d pd errors).valid
    (mul_le_mul_of_nonneg_left starts pc)

theorem clip_better (s : Finset ℕ) (b : ℕ → ℝ) (test : Screen) (c M : ℝ) :
    isolatedCost s (fun n => b n-c) test 0 + c*M ≤ excess s b c + c*M := by
  apply add_le_add _ le_rfl
  apply sum_le_sum
  intro n _
  simp only [zero_mul,sub_zero]
  split
  · exact le_rfl
  exact le_max_left _ _

theorem combine_prices {x N : ℕ} {s : Finset ℕ} (b : ℕ → ℝ) (test : Screen)
    (big : 3 ≤ x) (sub : s ⊆ band x) (top : 2*x+156 ≤ N)
    (c d : ℝ) (pc : 0 ≤ c) (pd : 0 ≤ d)
    (wide : Bounds ((near 156 x).card:ℝ)) (short : Bounds ((near 155 x).card:ℝ))
    (t : Window x) {E : ℝ} (errors : ((bandErrors test x N).card:ℝ) ≤ E) :
    charge s b ≤ isolatedCost s (fun n => b n-c) test d +
      d*E + c*(wide.hi - max short.lo t.lo) := by
  have extent (n : ℕ) (hn : n ∈ s) : x < n ∧ n+156 ≤ N := by
    have := inside.mp (sub hn)
    omega
  exact (clippedBill b test big extent c d pc pd (atMost sub wide short t) errors).valid

#print axioms count156
#print axioms clippedBill
#print axioms clip_better
#print axioms combine_prices
end
end PrimeWindows.Gap
