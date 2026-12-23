import ChenCapped
import ChenTransfer

/-! Conditional conversion of the refined integral to the original target.
Repeated faces are harmless because all costs are nonnegative. -/
namespace Calculator.ChenBridge.Triangle.Capped
open MeasureTheory Set Aggregate.Price Sieve Filter
noncomputable section

def integral (τ : ℚ) := ∫ v in region, value τ v
def cells (k : ℕ) := (refineTiles k).toFinset
def fee (τ : ℚ) (T : Tri) := (piece T).indicator (value τ)
def envelope (τ : ℚ) (k : ℕ) (v : Plane) := ∑ T ∈ cells k, fee τ T v

theorem sum_bound (ts : List Tri) (f : Tri → ℚ) (z : ∀ t ∈ ts, 0 ≤ f t) :
    ∑ t ∈ ts.toFinset, f t ≤ (ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    have g := ih (fun t h => z t (List.mem_cons_of_mem _ h))
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : a ∈ ts.toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact g.trans (le_add_of_nonneg_left (z a (by simp)))
    rw [Finset.sum_insert h]
    exact add_le_add le_rfl g

variable {τ : ℚ} {k : ℕ}
theorem total_bound (hτ : 0 < τ) (a : (refineTiles k).all admissible = true) :
    integral τ ≤ (total τ k:ℝ) := by
  have support (T : Tri) (h : T ∈ cells k) : Integrable (fee τ T) := by
    obtain ⟨b,c⟩ := certificates a (List.mem_toFinset.mp h)
    exact (integrable_indicator_iff (compact_piece T).measurableSet).mpr
      ((continuous_piece hτ c).integrableOn_compact (compact_piece T))
  have pos (T : Tri) (ht : T ∈ cells k) (v : Plane) : 0 ≤ fee τ T v := by
    unfold fee
    by_cases e : v ∈ piece T
    · rw [indicator_of_mem e]
      obtain ⟨b,c⟩ := certificates a (List.mem_toFinset.mp ht)
      obtain ⟨w,hw,rfl⟩ := e
      obtain ⟨i,j,m,l,g⟩ := capped_geometry hτ c hw
      have s := l.trans_le g
      unfold value
      positivity
    · rw [indicator_of_notMem e]
  have sand (v : Plane) :
      0 ≤ region.indicator (value τ) v ∧ region.indicator (value τ) v ≤ envelope τ k v := by
    by_cases r : v ∈ region
    · obtain ⟨T,t,i⟩ := childCover k r
      have q : T ∈ cells k := List.mem_toFinset.mpr t
      rw [indicator_of_mem r,←show fee τ T v = value τ v from indicator_of_mem i (value τ)]
      exact ⟨pos T q v,Finset.single_le_sum (fun u h => pos u h v) q⟩
    · rw [indicator_of_notMem r]
      exact ⟨le_rfl,Finset.sum_nonneg (fun u h => pos u h v)⟩
  have m : Measurable (value τ) := by unfold value level choice z; fun_prop
  have s : Integrable (region.indicator (value τ)) := by
    apply (integrable_finsetSum (cells k) support).mono'
      (m.indicator closed.measurableSet).aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_of_nonneg (sand v).1]
    exact (sand v).2
  have u (T : Tri) (ht : T ∈ cells k) : (∫ v, fee τ T v) ≤ (cost τ T:ℝ) := by
    obtain ⟨b,c⟩ := certificates a (List.mem_toFinset.mp ht)
    rw [fee,integral_indicator (compact_piece T).measurableSet]
    exact piece_cost hτ c
  calc
    integral τ = ∫ v, region.indicator (value τ) v := (integral_indicator closed.measurableSet).symm
    _ ≤ ∫ v, ∑ T ∈ cells k, fee τ T v :=
      integral_mono s (integrable_finsetSum _ support) fun x => (sand x).2
    _ = ∑ T ∈ cells k, ∫ v, fee τ T v := integral_finsetSum _ support
    _ ≤ ∑ T ∈ cells k, (cost τ T:ℝ) := Finset.sum_le_sum u
    _ ≤ _ := by
      rw [←Rat.cast_sum]
      refine Rat.cast_le.mpr (sum_bound _ _ ?_)
      intro T h
      have e : T ∈ cells k := List.mem_toFinset.mpr h
      exact Rat.cast_nonneg.mp ((integral_nonneg fun v => pos T e v).trans (u T e))

theorem reduced_cost : integral (123/200) < 0.252415575593 := by
  have t := Rat.cast_lt (K:=ℝ) |>.mpr reduced.1
  norm_num at t
  rw [show (252415575593:ℝ) / 1000000000000 = 0.252415575593 by norm_num] at t
  exact (total_bound (by norm_num) mesh80).trans_lt t

theorem original (h : priced tripleSet (integral (123/200))) :
    priced tripleSet triplePrice := by
  have t := Rat.cast_lt (K:=ℝ) |>.mpr reduced.2
  norm_num at t
  rw [show (252415575593:ℝ) / 1000000000000 = 0.252415575593 by norm_num] at t
  exact Transfer.weaken (reduced_cost.le.trans t.le) h

#print axioms total_bound
#print axioms reduced_cost
#print axioms original
end
end Calculator.ChenBridge.Triangle.Capped
