import PairedCost

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge
open GapTwo.Lift hiding charge
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def subtotal (m : ℕ) (a : ℝ) (n : ℕ) := ∑ i ∈ range n, Chen.term m a (m+i)

theorem to_series (m : ℕ) (a : ℝ) :
    HasSum (fun i => Chen.term m a (m+i)) (generator m a) := by
  have h := (hasSum_nat_add_iff' m).mpr (generation m a)
  have z : (∑ i ∈ range m, Chen.term m a i) = 0 := by
    apply sum_eq_zero
    intro i e
    rw [Chen.term,zero_after (by omega) (mem_range.mp e),zero_mul,zero_div,zero_div]
  rw [z,sub_zero] at h
  apply h.congr_fun
  intro i
  rw [add_comm]

theorem subtotal_formula (m : ℕ) (a : ℝ) (n : ℕ) :
    subtotal m a (n+1) = account m a n + Chen.term m a m := by
  rw [subtotal,sum_range_succ',Nat.add_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [fee,Chen.penalty,Chen.term,show m+1+i=m+(i+1) by omega,
    show m+1+(i+1)=m+(i+1)+1 by omega]

theorem subtotal_lt (m n : ℕ) {a : ℝ} (p : 0 < a) :
    subtotal m a (n+1) < generator m a := by
  rw [subtotal_formula,add_comm,←lt_sub_iff_add_lt']
  exact below_full p m n

theorem sum_lower {s : ℕ → ℕ → ℕ} (g : Profile.supply s) (d n : ℕ) {t c : ℝ}
    (a : 0 < t) (l : c < 0.34325) :
    ∀ᶠ X : ℕ in atTop,
      c * subtotal (2*d+1) t n * resolution X ≤
      (bin X (s X) 0:ℝ) - joined (sample X (s X)) (2*d+1) (t/Drift.scale X) := by
  let m := 2*d+1
  have q := (eventually_all_finset (range n)).mpr (fun i _ => g (m+i)
    (by unfold m;omega) c l)
  filter_upwards [q,Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h u
  refine le_trans ?_ (paired_price d n X (s X) (by positivity))
  rw [subtotal,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro i w
  let k := m+i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i w)
    (charge_bounds (by positivity : 0 ≤ t/Drift.scale X) m (Nat.succ_pos k)).1)
  have z : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
  have y := Nat.factorial_pos k
  change c * Chen.term m t k * resolution X ≤
    charge m (t/Drift.scale X) (k+1) * (c*Drift.scale X^k*forecast X/k.factorial)
  apply le_of_eq
  rw [Chen.term,resolution,charge,div_pow,pow_succ (Drift.scale X)]
  field_simp

#print axioms to_series
#print axioms subtotal_formula
#print axioms subtotal_lt
#print axioms sum_lower
end
end GapTwo.Paired
