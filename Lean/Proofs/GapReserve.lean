module
public import GapClip
public import BrunScreen

@[expose] public section


/-! Use one set of composite errors for the pair count and the 156-gap
calculation. An interior survivor more than two steps from the left
endpoint cannot be charged to a prime two steps earlier. Removing
recorded left endpoints rules out the other kind of pair charge. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer ShiftTest Classical PrimeWindows.Benchmark
open SingleBase
noncomputable section

def freeInside (x : ℕ) (t : Screen) (n : ℕ) :=
  (seenBetween t n).filter fun p => n+2 < p ∧ p ∉ Pom.paired x t

def freeTotal (x : ℕ) (t : Screen) (s : Finset ℕ) :=
  ∑ n ∈ trueEnds s, (freeInside x t n).card

theorem shared {x N : ℕ} {s : Finset ℕ} {t : Screen} (big : 3 ≤ x)
    (sub : s ⊆ band x) (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t) :
    (pairCount x t - T x) + freeTotal x t s ≤ (bandErrors t x N).card := by
  let A := (Pom.falseStarts x t).image Pom.charge
  let B := (trueEnds s).biUnion (freeInside x t)
  have dis : Set.PairwiseDisjoint (↑(trueEnds s) : Set ℕ) (freeInside x t) := by
    intro i hi j hj ne
    have a := (mem_filter.mp (show i ∈ trueEnds s from hi)).2
    have b := (mem_filter.mp (show j ∈ trueEnds s from hj)).2
    apply disjoint_left.mpr
    intro p u v
    have m := (mem_filter.mp u).1
    have n := (mem_filter.mp v).1
    rcases lt_or_gt_of_ne ne with e|e
    · exact disjoint_left.mp (separate_interiors e a b) m n
    exact disjoint_left.mp (separate_interiors e b a) n m
  have sep : Disjoint A B := by
    apply disjoint_left.mpr
    intro p a b
    obtain ⟨q,hq,e⟩ := mem_image.mp a
    obtain ⟨n,hn,h⟩ := mem_biUnion.mp b
    obtain ⟨seen,low,out⟩ := mem_filter.mp h
    have right := (mem_Ioo.mp (mem_filter.mp seen).1).2
    have ends := (mem_filter.mp hn).2
    unfold Pom.charge at e
    split at e
    · rename_i prime
      exact ends.2.2.2 q (by omega) (by omega) prime
    exact out (e ▸ (mem_sdiff.mp hq).1)
  have cap : A ∪ B ⊆ bandErrors t x N := by
    intro p hp
    rcases mem_union.mp hp with a|b
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp a
      have ok := (mem_filter.mp (Pom.charged big hq)).2
      have low := (Pom.present hq).1
      have hi := (Pom.present hq).2.1
      refine mem_filter.mpr ⟨mem_Ioc.mpr ?_,ok⟩
      unfold Pom.charge
      split <;> omega
    obtain ⟨n,hn,h⟩ := mem_biUnion.mp b
    obtain ⟨u,ends⟩ := mem_filter.mp hn
    obtain ⟨seen,_⟩ := mem_filter.mp h
    obtain ⟨v,keep⟩ := mem_filter.mp seen
    obtain ⟨l,r⟩ := mem_Ioo.mp v
    have := inside.mp (sub u)
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),keep,ends.2.2.2 p l r⟩
  have h := card_le_card cap
  rw [card_union_of_disjoint sep] at h
  unfold A B at h
  rw [card_image_of_injOn (Pom.unique big skip),Pom.falseSize big,card_biUnion dis] at h
  exact h

theorem twin_return {x N : ℕ} {s : Finset ℕ} {t : Screen} (big : 3 ≤ x)
    (sub : s ⊆ band x) (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t)
    {E F : ℕ} (err : (bandErrors t x N).card ≤ E) (gain : F ≤ freeTotal x t s) :
    pairCount x t + F - E ≤ T x := by
  have := shared big sub top skip
  omega

theorem from_twins {x N : ℕ} {s : Finset ℕ} {t : Screen} (big : 3 ≤ x)
    (sub : s ⊆ band x) (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t)
    (w : Window x) (br : Bounds (falseMass x t))
    {E : ℝ} (err : ((bandErrors t x N).card:ℝ) ≤ E) :
    (freeTotal x t s:ℝ) ≤ E -
      max 0 (max ((pairCount x t:ℝ)-w.hi) (((2*x+2:ℕ):ℝ)*br.lo/4)) := by
  have h := (Nat.cast_le (α:=ℝ) |>.mpr (shared big sub top skip)).trans err
  rw [Nat.cast_add] at h
  have cnt : ((pairCount x t:ℝ)-w.hi) ≤ ((pairCount x t - T x : ℕ):ℝ) := by
    rw [Nat.cast_sub (pair_bounds big t).1]
    exact sub_le_sub le_rfl w.upper
  have brcap : ((2*x+2:ℕ):ℝ)*br.lo/4 ≤ ((pairCount x t - T x : ℕ):ℝ) := by
    have a := mul_le_mul_of_nonneg_left br.lower (Nat.cast_nonneg (α:=ℝ) (2*x+2))
    linarith only [a,(falseMass_price big t).2]
  have all := max_le (Nat.cast_nonneg (α:=ℝ) (pairCount x t - T x)) (max_le cnt brcap)
  linarith only [h,all]

/-- The inner price d pays only for impostors still available after the
twin tests. The price u can still use all observations, including any
that could have been charged to a pair. -/
def reserveBill {x N : ℕ} {s : Finset ℕ} {t : Screen} (b : ℕ → ℝ)
    (big : 3 ≤ x) (sub : s ⊆ band x) (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t)
    (w : Window x) (br : Bounds (falseMass x t))
    (wide : Bounds ((near 156 x).card:ℝ)) (short : Bounds ((near 155 x).card:ℝ))
    (c d u : ℝ) (pc : 0 ≤ c) (pd : 0 ≤ d) (pu : 0 ≤ u)
    {E : ℝ} (err : ((bandErrors t x N).card:ℝ) ≤ E) : Bill (charge s b) := by
  let b' := fun n => b n-d*(freeInside x t n).card
  let limit := max 0 (max ((pairCount x t:ℝ)-w.hi) (((2*x+2:ℕ):ℝ)*br.lo/4))
  have eq : charge s b = charge s b' + d*(freeTotal x t s:ℝ) := by
    unfold charge freeTotal trueEnds
    rw [Nat.cast_sum,mul_sum,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    unfold b' toll
    split <;> ring
  refine ⟨isolatedCost s (fun n => b' n-c) t u + u*E +
    c*(wide.hi - max short.lo w.lo) + d*(E-limit),?_⟩
  rw [eq]
  exact add_le_add (combine_prices b' t big sub top c u pc pu wide short w err)
    (mul_le_mul_of_nonneg_left (from_twins big sub top skip w br err) pd)

#print axioms reserveBill
#print axioms shared
#print axioms twin_return
#print axioms from_twins
end
end PrimeWindows.Gap
