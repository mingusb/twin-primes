import FullStep

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form Real
namespace FullRoots
variable {H : Finset ℕ} {x p : ℕ} {w z : ℕ → Site H} {i j : ℕ}

theorem insert_one (h : Late x) (u : p ∈ tested x (1/2240))
    (b : j ∈ base (roots H x).labels (word H x) p) (s : ↥H)
    (cap : axis x (word H x j)+spanAt x p ≤ hiEdge) :
    ∃ i ∈ group x p (roots H x).labels (word H x) j,
      word H x i p = some s ∧
      ∀ v, entry x p (roots H x).labels (word H x) v j (some s) = v i := by
  have hp := (comparison h le_rfl u).1
  obtain ⟨bj,n⟩ := mem_filter.mp b
  let w := word H x j
  have ok : Allowed x (Function.update w p (some s)) := by
    constructor
    · rw [update_axis hp]
      have np : w p = none := n
      simpa [heightAt,np,spanAt,w] using cap
    intro q m ne
    by_cases a : q=p
    · subst q
      exact small_step h u
    rw [Function.update_of_ne a] at ne
    exact (acceptable h bj).2 q m ne
  obtain ⟨i,hi,eq⟩ := realize h ok
  have where_at : word H x i p = some s := (eq p hp).trans (Function.update_self ..)
  have same : i ∈ group x p (roots H x).labels (word H x) j := by
    exact mem_filter.mpr ⟨hi,fun q m a => (eq q m).trans (Function.update_of_ne a _ _)⟩
  refine ⟨i,same,where_at,fun v => ?_⟩
  unfold entry
  apply sum_eq_single_of_mem i (mem_filter.mpr ⟨same,where_at⟩)
  intro k hk ne
  obtain ⟨g,ks⟩ := mem_filter.mp hk
  exact (ne (unique_insert (visible (legal h H)) g same (ks.trans where_at.symm))).elim

theorem coord_step {R : Finset ℕ} {F : ℕ → ℕ → Site H} (a : p ∈ allPrimes x)
    (b : j ∈ base R F p) (m : i ∈ group x p R F j)
    {s : ↥H} (n : F i p = some s) (t : ↥H) :
    sizeAt x (F i) t = sizeAt x (F j) t + if s=t then spanAt x p else 0 := by
  have e : (∑ q ∈ (allPrimes x).erase p, if F i q = some t then spanAt x q else 0) =
      ∑ q ∈ (allPrimes x).erase p, if F j q = some t then spanAt x q else 0 :=
    sum_congr rfl fun _ g => by rw [(mem_filter.mp m).2 _ (mem_erase.mp g).2 (mem_erase.mp g).1]
  unfold sizeAt
  rw [← add_sum_erase _ _ a,← add_sum_erase (allPrimes x)
    (fun q => if F j q = some t then spanAt x q else 0) a, e, n, (mem_filter.mp b).2]
  simp [add_comm]

def point (x : ℕ) (w : ℕ → Site H) := (axis x w,sizeAt x w)

theorem point_step {R : Finset ℕ} {F : ℕ → ℕ → Site H} (h : Late x) (a : p ∈ allPrimes x)
    (b : j ∈ base R F p) (m : i ∈ group x p R F j) {s : ↥H} (n : F i p = some s) :
    dist (point x (F j)) (point x (F i)) ≤ spanAt x p := by
  have g := span_nonneg h a
  have eq : axis x (F i) = axis x (F j) + spanAt x p := by
    rw [axis,axis,spanAt,height_remove a b m (by simp [n]),add_div,add_comm]
  rw [point,point,Prod.dist_eq]
  apply max_le
  · simp [eq,abs_of_nonneg g]
  · apply (dist_pi_le_iff g).mpr
    intro t
    simp only [Real.dist_eq,coord_step (a:=a) b m n t]
    split <;> simp [abs_of_nonneg g,g]

#print axioms insert_one
#print axioms point_step

end FullRoots
end
end PrimeWindows.Gap.Frequency
