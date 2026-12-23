import ScreenStride

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m : ℕ} (s : Stride m)
namespace Stride

theorem cut_sum (d : ℕ) :
    (∑ i ∈ s.cutOut, wave s.len i d) = if s.q ∣ d then (s.q:ℝ) else 0 := by
  rw [s.cut_eq,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left s.gap_pos e),
    ← root_identity s.pos d]
  refine sum_congr rfl fun i _ => ?_
  have p := s.gap_pos
  have v := s.pos
  rw [wave,wave,←s.split,Nat.cast_mul,Nat.cast_mul]
  congr 1
  field_simp

theorem grid_shape (d : ℕ) :
    (∑ i ∈ s.reps, wave s.len i d)/(m:ℝ) =
      if s.len ∣ d then 1 else if s.q ∣ d then -s.fine else 0 := by
  have t := root_identity s.len_pos d
  rw [←sum_filter_add_sum_filter_not (range s.len) (fun a => s.gap ∣ a),←cutOut,
    ←chosen,s.cut_sum,s.twice _ (fun i l => reflected s.len_pos l.le d)] at t
  have v := s.good
  rw [div_eq_iff (by positivity : (m:ℝ) ≠ 0)]
  by_cases b : s.len ∣ d
  · have w : s.q ∣ d := dvd_trans ⟨s.gap,by rw [mul_comm,s.split]⟩ b
    rw [if_pos b,if_pos w,len] at t
    rw [if_pos b,len]
    push_cast at t
    linarith only [t]
  rw [if_neg b] at t ⊢
  split <;> rename_i o
  · rw [if_pos o] at t
    rw [fine]
    field_simp
    linarith only [t]
  rw [if_neg o] at t
  linarith only [t]

def index (i : ℕ) := if h : i < m then ((s.reps.orderIsoOfFin s.size) ⟨i,h⟩).val else 0

theorem all_index (f : ℕ → ℝ) :
    (∑ i ∈ range m, f (s.index i)) = ∑ i ∈ s.reps, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (s.index i)) m,←sum_coe_sort s.reps]
  have u := (s.reps.orderIsoOfFin s.size).toEquiv.sum_comp (fun i => f i.val)
  refine (sum_congr rfl ?_).trans u
  intro i _
  rw [index,dif_pos i.isLt]
  rfl

def readings : Mix m where
  weight := fun _ => (m:ℝ)⁻¹
  angle := fun i => theta s.len (s.index i)
  ok := fun _ _ => by positivity
  unit := by have := s.good;rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem points_at (d : ℕ) :
    s.readings.atIndex d = if s.len ∣ d then 1 else if s.q ∣ d then -s.fine else 0 := by
  rw [←s.grid_shape d,←s.all_index (fun i => wave s.len i d),Mix.atIndex,
    ←inv_mul_eq_div,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [readings,tone,theta,wave]
  congr 2
  ring

end Stride

#print axioms Stride.cut_sum
#print axioms Stride.grid_shape
#print axioms Stride.all_index
#print axioms Stride.points_at
end
end GapTwo.Screen
