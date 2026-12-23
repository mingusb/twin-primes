import ClumpCosts

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

def high (X m : ℕ) := ∀ q ∈ m.primeFactors, edge X 8 < (q:ℝ)

open GapTwo.Chen (z ztop)
variable {X m : ℕ}

theorem density_cost (i : high X m) (p : 0 < m) (c : cardFactors m ≤ 4)
    (y : 10000002 ≤ edge X 8) :
    Thin.density (Switch.panel (Chen.panel X) m) 0 ≤ 1.000001 * Barrier.W (z X) := by
  let P := Switch.panel (Chen.panel X) m
  let S := (Chen.panel X).filter fun b => ¬m.Coprime b
  have a : 0 ≤ z X := by unfold z; positivity
  have sub : S ⊆ m.primeFactors := by
    intro b t
    obtain ⟨u,h⟩ := mem_filter.mp t
    have pb := ((Barrier.head_iff a).mp u).2.2
    exact Nat.mem_primeFactors.mpr ⟨pb,Classical.byContradiction fun n =>
      h (pb.coprime_iff_not_dvd.mpr n).symm,p.ne'⟩
  have d := (card_le_card sub).trans ((Moving.forgotten m).trans c)
  have r : (0.9999999:ℝ)^4 ≤ Barrier.V S := by
    apply le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) d)
    rw [←prod_const]
    refine prod_le_prod (fun _ _ => by norm_num) fun q u => ?_
    have b := y.trans_lt (i q (sub u))
    rw [Barrier.g,le_sub_comm,←one_div,div_le_iff₀ (by linarith : (0:ℝ)<q-1)]
    linarith
  have e : 1 ≤ 1.000001 * Barrier.V S := by linarith only [r]
  have n : 0 ≤ Barrier.V P := Barrier.V_pos (fun b j => (Thin.good a b (mem_filter.mp j).1).1)
  have t : Barrier.W (z X) = Barrier.V P * Barrier.V S :=
    (prod_filter_mul_prod_filter_not (Chen.panel X) m.Coprime (fun b => 1-Barrier.g b)).symm
  change Thin.density P 0 ≤ _
  rw [show Thin.density P 0 = Barrier.V P by simp [Thin.density,Thin.unit,Barrier.V],t]
  linarith only [mul_le_mul_of_nonneg_left e n]

theorem density_max :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → high X m → cardFactors m ≤ 4 →
    Chen.density X m ≤ 4.00004 * (2*c₂) / log X := by
  have cp := Thin.kpos
  have c := Thin.Cpos
  have v := (Barrier.W_limit.comp ztop).eventually
    (gt_mem_nhds (show Barrier.K < 1.000001*Barrier.K by linarith))
  filter_upwards [v,eventually_gt_atTop 1,(Chen.growth (by norm_num : (0:ℝ)<1/(8:ℕ))).eventually
    (eventually_ge_atTop 10000002)] with X b x a m p i d
  have u : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  change Barrier.W (z X) * log ((X:ℝ)^(0.249999:ℝ)) < 1.000001*Barrier.K at b
  rw [Real.log_rpow u] at b
  refine (mul_le_mul_of_nonneg_left (density_cost i p d a) c.le).trans ?_
  rw [le_div_iff₀ h]
  linarith only [mul_lt_mul_of_pos_left b c,Chen.price_tight,positive_c₂]

#print axioms density_cost
#print axioms density_max
end
end GapTwo.Clump
