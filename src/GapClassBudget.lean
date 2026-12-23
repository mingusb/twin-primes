import GapAllClasses

/-! Compare residue costs with the existing allowance for many tuples.
Different classes cannot be explained by the same start. Bounds on twin
counts, rejected endpoints and composite interiors all enter here. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section
open Multi SieveKit ShiftTransfer ShiftTest Benchmark

theorem account {p m x : ℕ}
    (all : permitted p ⊆ (starts m x).image (fun n => n%p))
    (B : Allowance x {156}) (rs : List Screen) (big : 3 ≤ x)
    (cost : ℕ → ℝ) (nn : ∀ a, 0 ≤ cost a)
    (price : ∀ n ∈ band x, bothEnds rs n → cost (n%p) ≤ B.price (n,156)) :
    ∑ a ∈ permitted p, cost a ≤ B.limit := by
  have selectZ (a : ℕ) : ∃ z : Event,
      a ∈ permitted p → z ∈ events x {156} ∧ z.1%p = a := by
    by_cases ma : a ∈ permitted p
    · obtain ⟨n,hn,e⟩ := mem_image.mp (all ma)
      obtain ⟨u,_,v⟩ := mem_filter.mp hn
      exact ⟨(n,156),fun _ => ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨u,mem_singleton_self _⟩,v⟩,e⟩⟩
    exact ⟨(0,0),fun h => (ma h).elim⟩
  choose z hz using selectZ
  have inj : Set.InjOn z (↑(permitted p) : Set ℕ) := by
    intro a ha b hb h
    exact (hz a ha).2.symm.trans ((congrArg (fun u : Event => u.1%p) h).trans (hz b hb).2)
  have sub : (permitted p).image z ⊆ events x {156} := by
    intro v hv
    obtain ⟨a,h,rfl⟩ := mem_image.mp hv
    exact (hz a h).1
  let w : Event → ℝ := fun u => cost (u.1%p)
  calc
    _ = ∑ u ∈ (permitted p).image z, w u := by
      rw [sum_image inj]
      exact sum_congr rfl fun a ha => congrArg cost (hz a ha).2.symm
    _ ≤ ∑ u ∈ events x {156}, w u :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => nn _
    _ ≤ B.limit := by
      apply Multi.cover w B rs big
      intro n hn d hd l h
      obtain rfl := mem_singleton.mp hd
      exact price n hn ⟨l,h⟩

def Breach (p x : ℕ) : Prop :=
  ∃ (B : Allowance x {156}) (rs : List Screen) (cost : ℕ → ℝ),
    (∀ a, 0 ≤ cost a) ∧
    (∀ n ∈ band x, bothEnds rs n → cost (n%p) ≤ B.price (n,156)) ∧
    B.limit < ∑ a ∈ permitted p, cost a

theorem lower_gap (src : LocalScores) {p : ℕ} (hp : p.Prime) (big : 73 ≤ p)
    (low : ∀ k, ∃ x ≥ k, Breach p x) : RecursWithin 154 := by
  by_contra no
  obtain ⟨k,all⟩ := all_classes src no hp big (by decide : 0 < 1)
  obtain ⟨x,hx,B,rs,cost,nn,price,lt⟩ := low (max k 3)
  exact lt.not_ge (account (all x (by omega)).1 B rs (by omega) cost nn price)

theorem fewer_misses {x m p : ℕ} (v : Table x)
    (all : permitted p ⊆ (starts m x).image (fun n => n%p)) (big : 3 ≤ x) :
    ((permitted p).card:ℝ) ≤ v.nearby.hi - v.twins.lo := by
  let b := byStarts (x:=x) (ds:={156}) (D:=156)
    (by simp) (by simp) (by decide) v v.nearby (c:=1) (by norm_num)
  have h := account all b [] big (fun _ => 1) (fun _ => by norm_num) (fun _ _ _ => le_rfl)
  simpa [b,byStarts] using h

#print axioms account
#print axioms lower_gap
#print axioms fewer_misses

end
end PrimeWindows.Gap.Progression
