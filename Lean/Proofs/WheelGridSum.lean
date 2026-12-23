module
public import WheelGridExp

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

namespace Grid

def hit (i : ℕ) : ℝ := if i.gcd 210 = 1 then 1/(i:ℝ) else 0
def shifted (i : ℕ) (x : ℝ) (n : ℕ) := hit (i+n)*exp (-(n:ℝ)*x)
def total (i : ℕ) (x : ℝ) := ∑' n, shifted i x n

theorem total_zero (x : ℝ) : total 0 x = hsum 210 x := by
  unfold total hsum
  refine tsum_congr fun i => ?_
  unfold shifted harmonic hit Nat.Coprime
  rw [Nat.zero_add]
  split <;> ring

theorem hit_bounds (i : ℕ) : 0 ≤ hit i ∧ hit i ≤ 1 := by
  unfold hit
  split
  · rename_i h
    have a : i.Coprime 210 := h
    have l : 1 ≤ (i:ℝ) := by exact_mod_cast nz a
    exact ⟨by positivity,div_le_self zero_le_one l⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem round_hit (i : ℕ) : val (tile i) ≤ hit i ∧ hit i ≤ val (tile i + 1) := by
  unfold hit tile
  split
  · rename_i h
    obtain ⟨l,u⟩ := fst_bound B i (nz h)
    unfold val
    rw [div_le_iff₀ b0,le_div_iff₀ b0,div_mul_eq_mul_div,one_mul]
    exact ⟨l,u⟩
  exact ⟨by simp [val],vp _⟩

theorem payments (x : ℝ) (i n : ℕ) :
    0 ≤ shifted i x n ∧ shifted i x n ≤ exp (-(n:ℝ)*x) := by
  have z := hit_bounds (i+n)
  exact ⟨mul_nonneg z.1 (exp_pos _).le,mul_le_of_le_one_left (exp_pos _).le z.2⟩

theorem absolutely {x : ℝ} (hx : 0 < x) (i : ℕ) : Summable (shifted i x) :=
  (base_summable hx).of_nonneg_of_le (fun n => (payments x i n).1) (fun n => (payments x i n).2)

theorem total_step {x : ℝ} (hx : 0 < x) (i : ℕ) :
    total i x = hit i + exp (-x)*total (i+1) x := by
  have a := (absolutely hx i).sum_add_tsum_nat_add 1
  unfold total
  rw [←a,sum_range_one,show shifted i x 0 = hit i by simp [shifted],←tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  unfold shifted
  rw [← add_assoc,Nat.add_right_comm]
  push_cast
  rw [show -((n:ℝ)+1)*x = -x + -(n:ℝ)*x from by ring,exp_add]
  ring

theorem terminal {x : ℝ} (hx : 0.029 ≤ x) (i : ℕ) :
    0 ≤ total i x ∧ total i x ≤ 100 := by
  have hx' : 0 < x := by linarith
  have k := hasSum_geometric_of_lt_one (exp_pos (-x)).le (exp_lt_one_iff.mpr (by linarith))
  refine ⟨tsum_nonneg (fun n => (payments x i n).1),?_⟩
  refine (hasSum_le (fun n => (payments x i n).2.trans_eq ?_) (absolutely hx' i).hasSum k).trans ?_
  · rw [neg_mul,←mul_neg,exp_nat_mul]
  have e := Real.add_one_le_exp x
  have j : exp (-x) ≤ 0.99 := by
    rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
    linarith
  rw [←one_div,div_le_iff₀ (by linarith : 0 < 1-exp (-x))]
  linarith

theorem enclose {x : ℝ} (hx : 0.029 ≤ x) {p q : ℕ} (l : val p ≤ exp (-x)) (u : exp (-x) ≤ val q)
    (k i : ℕ) : val (below p i k) ≤ total i x ∧ total i x ≤ val (above q i k) := by
  induction k generalizing i with
  | zero =>
    rw [below,above,show val 0 = 0 by simp [val],show val (100*B)=100 by
      rw [val,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ b0.ne']]
    exact terminal hx i
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (i+1)
    have t := round_hit i
    rw [below,above,vadd,total_step (by linarith : 0 < x)]
    constructor
    · exact add_le_add t.1 ((mul_scale _ _).1.trans (mul_le_mul l a (vp _) (exp_pos _).le))
    have m := (mul_le_mul u b (terminal hx (i+1)).1 (vp _)).trans (mul_scale q _).2
    have v := add_le_add t.2 m
    rw [← vadd] at v
    simpa only [show ∀ i j : ℕ, i+1+(j+1)=i+j+2 from fun i j => by omega] using v

theorem both_costs {x : ℝ} (hx : 0.029 ≤ x) {i : ℕ}
    (u : point i ≤ 4-log x) (v : 4-log x ≤ point (i+1)) :
    val (lhs i) ≤ hsum 210 x ∧ hsum 210 x ≤ val (rhs i) := by
  obtain ⟨a,b⟩ := coords (by linarith : 0 < x) u v
  rw [← total_zero]
  exact enclose hx ((exp_bounds _).1.trans (exp_le_exp.mpr (neg_le_neg b)))
    ((exp_le_exp.mpr (neg_le_neg a)).trans (exp_bounds _).2) _ _


end Grid

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
