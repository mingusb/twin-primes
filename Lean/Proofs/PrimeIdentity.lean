module
public import PrimeEuler

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600


def localTwin (p : ℕ) : ℝ :=
  if 2 < p ∧ Nat.Prime p then 1 - 1/((p:ℝ)-1)^2 else 1
def twinProduct (n : ℕ) : ℝ := 2 * ∏ p ∈ Finset.range n, localTwin p

theorem reciprocal {p : ℕ} (v : 8 ≤ p) : atom p * localTwin p = 1 := by
  have h : 8 ≤ (p:ℝ) := by exact_mod_cast v
  by_cases e : Nat.Prime p
  · have i : 0 < (p:ℝ)-1 := by linarith
    have k : 0 < (p:ℝ)-2 := by linarith
    have g : 0 < (p:ℝ) := by linarith
    rw [atom,localTwin,ite_eq_left ⟨by omega,e⟩,ite_eq_left ⟨by omega,e⟩]
    field_simp
    ring
  simp [atom,localTwin,e]

theorem small_wheel (n : ℕ) (v : 8 ≤ n) :
    (8:ℝ)/35*prefixP n*twinProduct n = delta := by
  induction n, v using Nat.le_induction with
  | base =>
    have u : prefixP 8=1 := by
      apply prod_eq_one
      intro i hi
      apply ite_eq_right
      exact fun h => (mem_range.mp hi).not_ge h.1
    rw [u]
    norm_num [twinProduct,delta,Finset.prod_range_succ,localTwin,
      (by decide : Nat.Prime 3),(by decide : ¬Nat.Prime 4),(by decide : Nat.Prime 5),
      (by decide : ¬Nat.Prime 6),(by decide : Nat.Prime 7)]
  | succ n h t =>
    rw [head_next,show twinProduct (n+1)=twinProduct n*localTwin n by
      rw [twinProduct,twinProduct,prod_range_succ,mul_assoc]]
    calc
      _ = 8/35 * prefixP n * twinProduct n * (atom n * localTwin n) := by ring
      _ = _ := by rw [t,reciprocal h,mul_one]

theorem normal_pos : 0 < normal := by
  have s : 0 < (⨆ n, prefixP n) := (head_pos 0).trans_le (le_ciSup finite _)
  unfold normal
  positivity

theorem product_limit : Tendsto twinProduct atTop (𝓝 (delta / normal)) := by
  refine (tendsto_const_nhds.div normal_limit normal_pos.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 8] with n h
  exact (div_eq_iff (mul_pos (by norm_num : (0:ℝ) < 8/35) (head_pos n)).ne').mpr
    ((small_wheel n h).symm.trans (mul_comm ..))



end
end PrimeWindows.Brun.Pole.Gu
