module
public import FullWeights

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form Real
namespace FullRoots
variable {H : Finset ℕ} {x p : ℕ} {w z : ℕ → Site H} {i j : ℕ}

theorem inside (h : Late x) (ok : Allowed x w) : point x w ∈ cube H := by
  have v : axis x w ≤ 1 := ok.1.trans (by norm_num [hiEdge])
  exact ⟨⟨axis_pos h w,fun t => (lengths h w t).1⟩,⟨v,fun t => (lengths h w t).2.trans v⟩⟩

/-- The secondary column, the discard rule and the probes can be
arbitrary for the present bound on the first column. -/
structure Other where
  U : Vec
  masks : Finset ℕ
  probe : ℕ → Vec
  first : ∀ n, probe n 0 = 1

def outer (v : Table) (H : Finset ℕ) (x i : ℕ) :=
  if loEdge ≤ axis x (word H x i) then formula v (point x (word H x i)) else 0

def data (H : Finset ℕ) (v : Table) (o : ℕ → Other) (x : ℕ) : Data H x :=
  ⟨roots H x,(o x).U,outer v H x,(o x).masks,(o x).probe,(o x).first⟩

theorem outer_valid (H : Finset ℕ) (v : Table) (o : ℕ → Other) : RegularV (data H v o) := by
  have g := regular v H
  obtain ⟨A,bd⟩ := (compact_cube H).exists_bound_of_continuousOn
    (LocallyLipschitzOn.continuousOn g)
  obtain ⟨L,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (compact_cube H) g
  let K := max 1 (max A (L:ℝ))
  have pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨K,pos,?_⟩
  filter_upwards [RootBasis.late] with x h
  refine ⟨legal h H,hereditary H h,pos,?_,?_,?_⟩
  · intro i hi
    change |outer v H x i| ≤ K
    unfold outer
    split
    · rw [← Real.norm_eq_abs]
      exact (bd _ (inside h (acceptable h hi))).trans
        ((le_max_left _ _).trans (le_max_right ..))
    · rw [abs_zero]; exact pos.le
  · intro i hi n
    refine ⟨?_,(acceptable h hi).1⟩
    by_contra a
    exact n (ite_eq_right a)
  · intro p hp j b s l r
    change j ∈ base (roots H x).labels (word H x) p at b
    change loEdge ≤ axis x (word H x j) at l
    obtain ⟨i,m,w',j'⟩ := insert_one h hp b s r
    have a := (comparison h le_rfl hp).1
    have e : axis x (word H x i) = axis x (word H x j)+spanAt x p := by
      rw [axis,axis,spanAt,height_remove a b m (by simp [w']),add_div,add_comm]
    have u : loEdge ≤ axis x (word H x i) :=
      l.trans (by rw [e];exact le_add_of_nonneg_right (span_nonneg h a))
    have ds := point_step h a b m w'
    change |outer v H x j - entry x p (roots H x).labels (word H x) (outer v H x) j (some s)| ≤ _
    rw [j',outer,ite_eq_left l,outer,ite_eq_left u,← Real.dist_eq]
    refine (lip.dist_le_mul _ (inside h (acceptable h (mem_filter.mp b).1))
      _ (inside h (acceptable h (mem_filter.mp m).1))).trans ?_
    exact mul_le_mul ((le_max_right _ _).trans (le_max_right ..)) ds dist_nonneg pos.le



end FullRoots
end
end PrimeWindows.Gap.Frequency
