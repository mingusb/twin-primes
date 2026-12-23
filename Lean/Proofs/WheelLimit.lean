module
public import WheelWeights

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

def part (s : Finset ℕ) (x : ℝ) (n : ℕ) := w s n * exp (-(n:ℝ)*x)
def H (s : Finset ℕ) (x : ℝ) := ∑' n, part s x n

theorem base_summable {x : ℝ} (hx : 0 < x) : Summable fun n : ℕ => exp (-(n:ℝ)*x) := by
  simp_rw [neg_mul,← mul_neg,exp_nat_mul]
  exact summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))

theorem part_le {s : Finset ℕ} (hs : ok s) (x : ℝ) (n : ℕ) :
    0 ≤ part s x n ∧ part s x n ≤ exp (-(n:ℝ)*x) := by
  have h := public_bound hs n
  exact ⟨mul_nonneg h.1 (exp_pos _).le,mul_le_of_le_one_left (exp_pos _).le h.2⟩

theorem paid_part {s : Finset ℕ} (hs : ok s) {x : ℝ} (hx : 0 < x) :
    Summable (part s x) :=
  (base_summable hx).of_nonneg_of_le (fun n => (part_le hs _ n).1)
    (fun n => (part_le hs _ n).2)

theorem close_H {x : ℝ} (hx : 0 < x) (m : ℕ) :
    H (take m) x ≤ ∑ n ∈ range m, part (take m) x n +
      ((∑' n : ℕ, exp (-(n:ℝ)*x)) - ∑ n ∈ range m, exp (-(n:ℝ)*x)) := by
  have h1 := paid_part (okt m) hx
  have h2 := base_summable hx
  have h3 := (h2.sub h1).sum_le_tsum (range m) (fun i _ =>
    sub_nonneg.mpr (part_le (okt m) x i).2)
  simp only [sum_sub_distrib,h2.tsum_sub h1] at h3
  unfold H
  linarith

theorem at_z (v : ℝ) : Tendsto (fun m => H (take m) (1/z v)) atTop (𝓝 (G v uniform)) := by
  have hx : 0 < 1/z v := by exact one_div_pos.mpr (zp v)
  have same : (fun m => ∑ n ∈ range m, part (take m) (1/z v) n) =
      fun m => ∑ n ∈ range m, term v uniform n := by
    ext m
    refine sum_congr rfl fun n hn => ?_
    rw [part,← mul_div_assoc,mul_one,end_value (mem_range.mp hn)]
  have lo : Tendsto (fun m => ∑ n ∈ range m, part (take m) (1/z v) n)
      atTop (𝓝 (G v uniform)) := by
    rw [same]
    exact (converges v uniform size).tendsto_sum_tsum_nat
  have hi := lo.add (tendsto_const_nhds.sub (base_summable hx).tendsto_sum_tsum_nat
    (a := ∑' n : ℕ, exp (-(n:ℝ)*(1/z v))))
  rw [sub_self,add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi ?_ (close_H hx)
  exact fun m => (paid_part (okt m) hx).sum_le_tsum _ fun i _ => (part_le (okt m) _ i).1

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
