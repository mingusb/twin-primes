import ClumpDensity

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

/-- The logarithmic weight of the prime left over after choosing m.
It cancels the variable prime density 1/log(X/m) on each row. -/
def share (X m : ℕ) := 1 - log m / log X

variable {X m : ℕ} {s : Packet.Family}

theorem fraction (x : 1 < X) (p : 0 < m) (h : 2 ≤ (X:ℝ)/m) :
    0 < share X m ∧ share X m ≤ 1 := by
  have a := Real.log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have b : 0 < (m:ℝ) := Nat.cast_pos.mpr p
  have c := (div_lt_iff₀ a).mpr
    (show log m < 1 * log X from by rw [one_mul];exact log_lt_log b (by linarith only [b,(le_div_iff₀ b).mp h]))
  have n := Real.log_nonneg (Nat.one_le_cast.mpr p : (1:ℝ) ≤ m)
  exact ⟨sub_pos.mpr c,sub_le_self _ (div_nonneg n a.le)⟩

theorem billed (u : 0 < share X m) :
    share X m * weight X m = 1 / (m:ℝ) := by
  change share X m * (1 / share X m / (m:ℝ)) = _
  rw [←mul_div_assoc,mul_one_div,div_self u.ne']

def ledger (s : Packet.Family) (X : ℕ) :=
  ∑ m ∈ s X, share X m * (matched X m).card

theorem ledger_flex {ε : ℕ → ℝ} (e0 : Tendsto (fun X : ℕ => ε X * log X) atTop atTop) (h : prepared s)
    (g : ∀ X, ∀ m ∈ s X, high X m ∧ cardFactors m ≤ 4) :
    ∀ᶠ X : ℕ in atTop, ledger s X ≤
      4.0001 * forecast X * (∑ m ∈ s X, 1/(m:ℝ)) + ε X * forecast X := by
  filter_upwards [h,available h 2,density_max,residual e0 h,eventually_gt_atTop 1,
    each_slice (by norm_num : (0:ℝ)<0.000001) h] with X a b c d x e
  have f (m : ℕ) (v : m ∈ s X) := fraction x (a m v).1 (b m v)
  refine (d _ (fun m v => ⟨(f m v).1.le,(f m v).2⟩)).trans (add_le_add ?_ le_rfl)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro m v
  have u := (f m v).1
  have l := c m (a m v).1 (g X m v).1 (g X m v).2
  have tx := Real.log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have t := positive_c₂
  refine (mul_le_mul_of_nonneg_left (mul_le_mul l (e m v)
    (Nat.cast_nonneg _) (by positivity)) u.le).trans ?_
  calc
    _ = 4.00004 * (1+5*0.000001) * forecast X * (share X m * weight X m) := by
      rw [forecast]
      ring
    _ ≤ _ := by
      rw [billed u]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (Moving.positive x).le) (by positivity)

theorem ledger_le {ε : ℝ} (e0 : 0 < ε) (h : prepared s)
    (g : ∀ X, ∀ m ∈ s X, high X m ∧ cardFactors m ≤ 4) :
    ∀ᶠ X : ℕ in atTop, ledger s X ≤
      4.0001 * forecast X * (∑ m ∈ s X, 1/(m:ℝ)) + ε * forecast X :=
  ledger_flex (ε:=fun _ => ε)
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop e0) h g

#print axioms ledger_flex
#print axioms fraction
#print axioms billed
#print axioms ledger_le
end
end GapTwo.Clump
