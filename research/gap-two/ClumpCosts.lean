import ClumpSlice

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

theorem each_slice {η : ℝ} {s : Packet.Family} (hp : 0 < η) (hb : prepared s) :
    ∀ᶠ X : ℕ in atTop, ∀ m ∈ s X,
      ((slice X m).card:ℝ) ≤ (1+5*η)*((X:ℝ)/log X)*weight X m := by
  obtain ⟨C,h⟩ := eventually_atTop.mp (relative_error hp)
  filter_upwards [hb,available hb C,available hb 2,eventually_ge_atTop 2] with X w n e hx
  intro m hm
  have p := (w m hm).1
  have pm : (0:ℝ) < m := by exact_mod_cast p
  have px : (2:ℝ) ≤ X := by exact_mod_cast hx
  obtain ⟨_,lu,_⟩ := endpoints hx p (e m hm)
  have lb : (X:ℝ)/m ≤ bot X m :=
    div_le_div_of_nonneg_right (by linarith) pm.le
  have ge := (n m hm).trans lb
  have d : top X m - bot X m = (X:ℝ)/m := by unfold top bot;ring
  have s : bot X m + top X m ≤ 5*((X:ℝ)/m) := by
    unfold top bot
    rw [←add_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) pm.le
  have w := difference hp (e m hm) lb lu d s (h _ ge) (h _ (ge.trans lu))
  rw [slice_card lu,mul_assoc,←weight_identity (by omega) p]
  exact w



variable {s : Packet.Family}

def payment (X m : ℕ) := Chen.density X m * (slice X m).card
def excess (s : Packet.Family) (X : ℕ) :=
  (s X).filter fun m => payment X m < (matched X m).card

theorem residual {ε : ℕ → ℝ} (e0 : Tendsto (fun X : ℕ => ε X * log X) atTop atTop) (h : prepared s) :
    ∀ᶠ X : ℕ in atTop, ∀ u : ℕ → ℝ, (∀ m ∈ s X, 0 ≤ u m ∧ u m ≤ 1) →
      (∑ m ∈ s X, u m * (matched X m).card) ≤
        (∑ m ∈ s X, u m * payment X m) + ε X * forecast X := by
  have t : prepared (excess s) := h.mono fun _ a m v => a m (mem_filter.mp v).1
  obtain ⟨z₀,w⟩ := Switch.estimate
  filter_upwards [exchange e0 t,Chen.ztop.eventually (eventually_ge_atTop z₀),
    Chen.ztop.eventually (eventually_ge_atTop 2)] with X e z y u c
  have b : Chen.credit (excess s) X ≤ ∑ m ∈ excess s X, payment X m :=
    sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
      (w _ z y (Switch.panel (Chen.panel X) m) (filter_subset _ _)) (Nat.cast_nonneg _)
  rw [←sub_le_iff_le_add',←sum_sub_distrib]
  refine le_trans (b:=(∑ m ∈ excess s X, ((matched X m).card:ℝ)) -
    (∑ m ∈ excess s X, payment X m)) ?_ (by linarith only [b,e])
  rw [←sum_sub_distrib,excess,sum_filter]
  refine sum_le_sum fun m a => ?_
  rw [←mul_sub]
  split
  next g => exact mul_le_of_le_one_left (sub_nonneg.mpr g.le) (c m a).2
  next g => exact mul_nonpos_of_nonneg_of_nonpos (c m a).1 (sub_nonpos.mpr (le_of_not_gt g))

#print axioms each_slice
#print axioms residual
end
end GapTwo.Clump
