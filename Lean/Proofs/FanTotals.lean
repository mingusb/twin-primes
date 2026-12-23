module
public import FanMean

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


abbrev Xs := Fin 6 → Point
def tot (p : Xs) (f : Point → ℤ) : ℕ := ((List.ofFn p).map fun i => (f i).toNat).sum

theorem tot_cast (p : Xs) (f : Point → ℤ) (a : ∀ i, 0 ≤ f (p i)) :
    (tot p f : ℝ) = ∑ i, (f (p i) : ℝ) := by
  have e : tot p f = ∑ i, (f (p i)).toNat := by simp [tot, Fin.sum_univ_succ]
  rw [e,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Int.cast_natCast, Int.toNat_of_nonneg (a i)]

theorem tot_pos (p : Xs) (f : Point → ℤ) (a : ∀ i, 0 < f (p i)) :
    0 < tot p f := by
  have r : (0:ℝ) < tot p f := by
    rw [tot_cast _ _ (fun i => (a i).le)]
    exact Finset.sum_pos (fun i _ => by exact_mod_cast a i) Finset.univ_nonempty
  exact_mod_cast r

theorem residual {p : Xs} {L : ℕ} (e : ∀ i, good L (p i)) :
    tot p Point.a + tot p Point.b + tot p Point.c + tot p Point.d + tot p Point.e < 6*L := by
  have h : (tot p Point.a:ℝ) + tot p Point.b + tot p Point.c + tot p Point.d + tot p Point.e <
      6*(L:ℝ) := by
    rw [tot_cast _ _ (fun i => (e i).1.le), tot_cast _ _ (fun i => (e i).2.1.le),
      tot_cast _ _ (fun i => (e i).2.2.1.le),tot_cast _ _ (fun i => (e i).2.2.2.1.le),
      tot_cast _ _ (fun i => (e i).2.2.2.2.1.le), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      show 6*(L:ℝ) = ∑ _ : Fin 6, (L:ℝ) by simp]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => by exact_mod_cast (e i).2.2.2.2.2)
  exact_mod_cast h

theorem tot_mean {L : ℕ} {p : Xs} (h : 0 < L) (e : ∀ i, good L (p i)) :
    centre (castSix L p) =
      ![(tot p Point.a:ℝ)/(6*L),(tot p Point.b:ℝ)/(6*L),(tot p Point.c:ℝ)/(6*L),
        (tot p Point.d:ℝ)/(6*L),(tot p Point.e:ℝ)/(6*L)] := by
  rw [tot_cast _ _ (fun i => (e i).1.le), tot_cast _ _ (fun i => (e i).2.1.le),
    tot_cast _ _ (fun i => (e i).2.2.1.le),tot_cast _ _ (fun i => (e i).2.2.2.1.le),
    tot_cast _ _ (fun i => (e i).2.2.2.2.1.le)]
  funext i
  fin_cases i <;> simp [centre,avg,castSix,xy,← Finset.sum_div] <;> field_simp <;> ring
