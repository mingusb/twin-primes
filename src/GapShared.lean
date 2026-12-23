import GapStair
import GapRelay

/-! Share one set of error and count bounds among all the admissible
tuples at once. The index is a start and a distance. Only a consecutive
prime gap can incur a cost. A candidate can be priced in several ways. -/
namespace PrimeWindows.Gap.Multi
open Finset Classical SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

abbrev Event := ℕ × ℕ
def realGap (z : Event) := Consecutive z.1 (z.1+z.2)
def events (x : ℕ) (ds : Finset ℕ) :=
  ((band x) ×ˢ ds).filter realGap
def hits (t : Screen) (z : Event) :=
  (Ioo z.1 (z.1+z.2)).filter fun i => t.keep i = true

variable {x N : ℕ} {ds : Finset ℕ}

theorem facts {z : Event} (hz : z ∈ events x ds) :
    z.1 ∈ band x ∧ z.2 ∈ ds ∧ Consecutive z.1 (z.1+z.2) := by
  obtain ⟨m,a⟩ := mem_filter.mp hz
  exact ⟨(mem_product.mp m).1,(mem_product.mp m).2,a⟩

theorem unique : Set.InjOn Prod.fst (↑(events x ds) : Set Event) := by
  rintro ⟨i,d⟩ h ⟨j,e⟩ g eq
  change i = j at eq
  subst j
  have a : Consecutive i (i+d) := (facts h).2.2
  have b : Consecutive i (i+e) := (facts g).2.2
  rcases lt_trichotomy (i+d) (i+e) with u|u|u
  · exact (b.2.2.2 _ a.2.2.1 u a.2.1).elim
  · have : d = e := by omega
    subst e
    rfl
  exact (a.2.2.2 _ b.2.2.1 u b.2.1).elim

theorem one_error (t : Screen) (top : ∀ d ∈ ds, 2*x+d ≤ N) :
    ∑ z ∈ events x ds, (hits t z).card ≤ (bandErrors t x N).card := by
  have dis : Set.PairwiseDisjoint (↑(events x ds) : Set Event) (hits t) := by
    intro i hi j hj ne
    have a := (facts hi).2.2
    have b := (facts hj).2.2
    apply disjoint_left.mpr
    intro p pi pj
    have l := mem_Ioo.mp (mem_filter.mp pi).1
    have r := mem_Ioo.mp (mem_filter.mp pj).1
    rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h => ne (unique hi hj h)) with lt|lt
    · exact a.2.2.2 j.1 lt (by omega) b.1
    · exact b.2.2.2 i.1 lt (by omega) a.1
  rw [← card_biUnion dis]
  apply card_le_card
  intro i hi
  obtain ⟨z,hz,p⟩ := mem_biUnion.mp hi
  obtain ⟨m,y⟩ := mem_filter.mp p
  obtain ⟨l,u⟩ := mem_Ioo.mp m
  obtain ⟨start,dist,gap⟩ := facts hz
  have bound := top _ dist
  have b := inside.mp start
  exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), y,gap.2.2.2 i l u⟩

theorem starts_once (lo : ∀ d ∈ ds, 2 < d) {D : ℕ} (hi : ∀ d ∈ ds, d ≤ D) :
    (events x ds).card ≤ (misses D x).card := by
  rw [← card_image_of_injOn unique]
  apply card_le_card
  intro i hi'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi'
  obtain ⟨s,d,g⟩ := facts hz
  have u := lo _ d
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨s,g.1,_,g.2.2.1,Nat.add_le_add_left (hi _ d) _,g.2.1⟩,
    fun c => g.2.2.2 (z.1+2) (by omega) (by omega) (mem_filter.mp c).2.2⟩

/-- An upper bound valid on the union of distances, with its proof. -/
structure Allowance (x : ℕ) (ds : Finset ℕ) where
  price : Event → ℝ
  limit : ℝ
  sound : ∑ z ∈ events x ds, price z ≤ limit

def add (a b : Allowance x ds) : Allowance x ds where
  price z := a.price z + b.price z
  limit := a.limit + b.limit
  sound := by rw [sum_add_distrib]; exact add_le_add a.sound b.sound

def errors (t : Screen) (top : ∀ d ∈ ds, 2*x+d ≤ N)
    {E c : ℝ} (pos : 0 ≤ c) (err : ((bandErrors t x N).card:ℝ) ≤ E) :
    Allowance x ds where
  price z := c*(hits t z).card
  limit := c*E
  sound := by
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ pos
    apply le_trans _ err
    exact_mod_cast one_error t top

def byStarts (lo : ∀ d ∈ ds, 2 < d) {D : ℕ} (hi : ∀ d ∈ ds, d ≤ D)
    (cut : 2 ≤ D) (v : Table x) (a : Bounds ((near D x).card:ℝ))
    {c : ℝ} (pos : 0 ≤ c) : Allowance x ds where
  price _ := c
  limit := c*(a.hi-v.twins.lo)
  sound := by
    rw [sum_const,nsmul_eq_mul,mul_comm _ c]
    apply mul_le_mul_of_nonneg_left _ pos
    have h : ((events x ds).card:ℝ) ≤ (misses D x).card :=
      Nat.cast_le.mpr (starts_once lo hi)
    linarith only [h,split_near cut x,a.upper,v.twins.lower]

def byStartWeight (b : ℕ → ℝ) (pos : ∀ p ∈ band x, 0 ≤ b p) : Allowance x ds where
  price z := b z.1
  limit := ∑ p ∈ band x, b p
  sound := by
    rw [← sum_image unique]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      exact (facts hz).1
    exact fun i h _ => pos i h

theorem cover (w : Event → ℝ) (a : Allowance x ds) (ts : List Screen)
    (big : 3 ≤ x)
    (enough : ∀ p ∈ band x, ∀ d ∈ ds,
      allowed ts p → allowed ts (p+d) → w (p,d) ≤ a.price (p,d)) :
    ∑ z ∈ events x ds, w z ≤ a.limit := by
  apply le_trans _ a.sound
  apply sum_le_sum
  rintro ⟨p,d⟩ hz
  obtain ⟨m,n,g⟩ := facts hz
  have l : 3 < p := big.trans_lt (inside.mp m).1
  exact enough p m d n (survives ts l g.1) (survives ts (by omega) g.2.1)

#print axioms unique
#print axioms one_error
#print axioms starts_once
#print axioms add
#print axioms errors
#print axioms byStarts
#print axioms byStartWeight
#print axioms cover
end
end PrimeWindows.Gap.Multi
