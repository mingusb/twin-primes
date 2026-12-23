module
public import GapStair
public import GapRelay

@[expose] public section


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
#print axioms starts_once
#print axioms byStarts
#print axioms cover
end
end PrimeWindows.Gap.Multi
