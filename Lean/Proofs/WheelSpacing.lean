module
public import WheelCap

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

def idx : ℕ → ℕ
  | 0 => 0
  | n+1 => idx n + if n.gcd 210 = 1 then 1 else 0

theorem block : idx 210 = 48 := by decide +kernel

theorem periodic (n : ℕ) : idx (n+210) = idx n + 48 := by
  induction n with
  | zero => exact block
  | succ n ih =>
    rw [Nat.add_right_comm n 1,idx.eq_2 (n+210),idx.eq_2 n,ih]
    simp only [Nat.gcd_add_self_left]
    omega

theorem few (n : ℕ) (k : 4 ≤ n) : 4*idx n ≤ n := by
  by_cases small : n < 214
  · have short : ∀ i < 214, 4 ≤ i → 4*idx i ≤ i := by decide +kernel
    exact short n small k
  have p := few (n-210) (by omega)
  have d := periodic (n-210)
  rw [Nat.sub_add_cancel (by omega : 210 ≤ n)] at d
  omega
termination_by n

def rough (n : ℕ) := (range n).filter (fun i => i.Coprime 210)
def spot (n : ℕ) (t : ℝ) := (4*(idx n:ℝ)-1)*t

theorem event {n : ℕ} (h : n.Coprime 210) :
    rough (n+1) = insert n (rough n) ∧ idx (n+1) = idx n + 1 := by
  unfold rough
  rw [idx,range_add_one,filter_insert,ite_eq_left h,
    ite_eq_left (show n.gcd 210 = 1 from h)]
  exact ⟨rfl,rfl⟩

theorem skip {n : ℕ} (h : ¬n.Coprime 210) :
    rough (n+1) = rough n ∧ idx (n+1) = idx n := by
  unfold rough
  rw [idx,range_add_one,filter_insert,ite_eq_right h,
    ite_eq_right (show ¬n.gcd 210 = 1 from h)]
  exact ⟨rfl,Nat.add_zero _⟩

theorem shift_up {n : ℕ} (h : 4 ≤ n) : 1 ≤ idx n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [idx];omega

theorem place {n : ℕ} (h : 4 ≤ n) (a : n.Coprime 210) {t : ℝ} (ht : 0 < t) :
    0 ≤ spot n t ∧ spot (n+1) t = spot n t+4*t ∧ spot (n+1) t ≤ n*t := by
  have up : 1 ≤ (idx n:ℝ) := by exact_mod_cast shift_up h
  have w : 4*(idx (n+1):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast few (n+1) (by omega)
  unfold spot
  refine ⟨mul_nonneg (by linarith) ht.le,?_,mul_le_mul_of_nonneg_right (by linarith) ht.le⟩
  rw [(event a).2,Nat.cast_add,Nat.cast_one]
  ring

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
