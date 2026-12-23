import ClumpRecurrence

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

open MathlibNt.SieveTheory.MertensTheorem

def radix : ℕ := 1000000000
def tick (x : ℕ) := (2*x+1)*radix/(2*x*(x+1)) + 1

theorem log_step {x : ℝ} (h : 0 < x) : log ((x+1)/x) ≤ (2*x+1)/(2*x*(x+1)) := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity) 3)
  norm_num [sum_range_succ,Nat.factorial]
  field_simp
  linarith

theorem upper_tick {x : ℕ} (h : 0 < x) :
    log (((x:ℝ)+1)/x) < (tick x:ℝ)/radix := by
  have y := Nat.mod_lt ((2*x+1)*radix) (by positivity : 0 < 2*x*(x+1))
  have e := Nat.mod_add_div ((2*x+1)*radix) (2*x*(x+1))
  have k : (2*x+1)*radix < tick x * (2*x*(x+1)) := by
    rw [tick,add_mul (_/_) 1,one_mul,mul_comm (_ / _)]
    omega
  refine (log_step (Nat.cast_pos.mpr h)).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by norm_num [radix])]
  exact_mod_cast k

theorem unit_limit {v : ℕ} (p : 0 < v) (i : ℕ) :
    ∀ᶠ X : ℕ in atTop, unit X v i ≤ (tick (v+i):ℝ)/radix := by
  have g : 0 < endpt v 1 i := by unfold endpt;positivity
  have l : endpt v 1 i < endpt v 1 (i+1) := by
    unfold endpt
    push_cast
    exact add_lt_add_right (div_lt_div_of_pos_right (by linarith) (by positivity)) _
  have w := (tendsto_weightedPrimeReciprocalLogSum_const (c:=1) g l).comp y_top
  have e : endpt v 1 (i+1) / endpt v 1 i = (((↑(v+i:ℕ):ℝ)+1) / ((v+i:ℕ):ℝ)) := by
    unfold endpt
    push_cast
    field_simp
    ring
  rw [one_mul,e] at w
  filter_upwards [w.eventually (gt_mem_nhds (upper_tick (Nat.add_pos_left p i)))] with X b
  exact b.le

theorem all_bins {v : ℕ} (p : 0 < v) (N : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ i < N, unit X v i ≤ (tick (v+i):ℝ)/radix := by
  simpa only [mem_range] using (Filter.eventually_all_finset (range N)).mpr
    (fun i _ => unit_limit p i)

#print axioms log_step
#print axioms upper_tick
#print axioms unit_limit
#print axioms all_bins
end
end GapTwo.Clump
