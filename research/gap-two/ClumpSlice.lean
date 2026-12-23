import ClumpBand

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

def matched (X m : ℕ) := (slice X m).filter fun q => Nat.Prime (m*q-2)

theorem pairwise {X m : ℕ} (p : 0 < m)
    {P : Finset ℕ} {D : ℕ} (h : Tail.Good P) (d : 1 < D)
    (l : ∀ q ∈ P, q < D) (u : ∀ q ∈ P, q ≤ X) :
    ((matched X m).card : ℝ) ≤ ∑ q ∈ slice X m, Switch.poly P D (m*q-2) := by
  have f (q : ℕ) (v : q ∈ slice X m) : X < m*q-2 := by
    have e := ((slice_iff p).mp v).1
    omega
  have w (q : ℕ) (v : q ∈ slice X m) :=
    Thin.majorant h d l (le_refl (0:ℝ)) zero_le_one _ ((Nat.zero_le X).trans_lt (f q v))
  calc
    _ = ∑ _ ∈ matched X m, (1:ℝ) := by simp
    _ ≤ ∑ q ∈ matched X m, Switch.poly P D (m*q-2) := by
      apply sum_le_sum
      intro q i
      obtain ⟨v,b⟩ := mem_filter.mp i
      have e : Tail.hit P (m*q-2) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a t
        obtain ⟨y,z⟩ := mem_filter.mp t
        have g := (Nat.prime_dvd_prime_iff_eq (h _ y).2 b).mp z
        exact (u a y).not_gt (g.symm ▸ f q v)
      simpa only [Switch.poly,Thin.factor,e,card_empty,pow_zero] using w q v
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro q i _
      exact (pow_nonneg (le_refl (0:ℝ)) _).trans (w q i)

open GapTwo.Chen (z ztop)
variable {s : Packet.Family}

theorem exchange {ε : ℕ → ℝ} (e0 : Tendsto (fun X : ℕ => ε X * log X) atTop atTop) (h : prepared s) : ∀ᶠ X : ℕ in atTop,
    (∑ m ∈ s X, ((matched X m).card:ℝ)) ≤ Chen.credit s X + ε X * forecast X := by
  filter_upwards [h,centered e0 h
    (by norm_num : (0:ℝ)<0.000001) (by norm_num),
    available h 2,Chen.pay s,ztop.eventually (eventually_ge_atTop 2),eventually_ge_atTop 2]
    with X u r e b v x
  have m : ∀ m ∈ s X, 0 < m := fun m t => (u m t).1
  have o : ∀ m ∈ s X, bot X m ≤ top X m := fun _ t => (endpoints x (m _ t) (e _ t)).2.1
  have y : 0 ≤ z X := by linarith
  have w : z X ≤ X := Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have g : z X < (Thin.level (z X):ℝ) := by
    refine lt_of_le_of_lt (show z X ≤ (z X)^2 by nlinarith) ?_
    unfold Thin.level
    push_cast
    exact Nat.lt_floor_add_one _
  have d : 1 < Thin.level (z X) := by exact_mod_cast (show (1:ℝ) < Thin.level (z X) by linarith)
  refine le_trans ?_ ((Switch.exchange (D:=Thin.level (z X)) (Thin.good y) m o).trans_le
    (add_le_add le_rfl (b.trans r)))
  rw [Packet.pairs,sum_sigma]
  exact sum_le_sum fun i t => pairwise (m i t) (Thin.good y) d
    (fun _ q => Nat.cast_lt.mp (((Barrier.head_iff y).mp q).2.1.trans_lt g))
    (fun _ q => Nat.cast_le.mp (((Barrier.head_iff y).mp q).2.1.trans w))

#print axioms pairwise
#print axioms exchange
end
end GapTwo.Clump
