module
public import SwitchWeight

@[expose] public section


namespace GapTwo.Switch
open Strip Strip.Survivor Finset Filter Real Classical Wu2004MeanValue
open MathlibNt.SieveTheory.LinearSieve
noncomputable section

def z (X : ℕ) := (X:ℝ)^(0.2:ℝ)
def base (X : ℕ) := Barrier.head (z X)

theorem level : ∀ᶠ X : ℕ in atTop, ∀ d < Thin.level (z X), d ≤ limitQ X 0.05 := by
  filter_upwards [power_gap (C:=2) (by norm_num : (0.2:ℝ)<0.225),eventually_ge_atTop 1]
    with X g x
  have xp := (Nat.one_le_cast (α:=ℝ)).mpr x
  have a : 1 ≤ z X := Real.one_le_rpow xp (by norm_num)
  have h : z X ≤ (radius X 0.05:ℝ) := by
    have y : z X + 1 ≤ (aux X:ℝ)^(1/4-0.05/2:ℝ) := by
      rw [show (1/4-0.05/2:ℝ)=0.225 by norm_num]
      exact (show z X + 1 ≤ 2*z X by linarith).trans (g.trans (Real.rpow_le_rpow
        (by positivity) (Nat.cast_le.mpr (Strip.next X).le) (by norm_num)))
    change z X ≤ (⌊(aux X:ℝ)^(1/4-0.05/2:ℝ)⌋₊:ℝ)
    exact le_of_lt (by linarith only [y,Nat.lt_floor_add_one ((aux X:ℝ)^(1/4-0.05/2:ℝ))])
  intro d t
  have v := (Nat.cast_le.mpr (Nat.le_of_lt_succ t)).trans (Nat.floor_le (sq_nonneg (z X)))
  exact_mod_cast v.trans (pow_le_pow_left₀ (by linarith : 0 ≤ z X) h 2)

theorem pay (s : Packet.Family) : ∀ᶠ X : ℕ in atTop,
    risk s X (Thin.level (z X)) (base X) ≤ Packet.normError X s 0.05 := by
  filter_upwards [level] with X g
  let P := base X
  let D := Thin.level (z X)
  let A := P.powerset.filter fun v => modulus v < D
  have h : Tail.Good P := Thin.good (by unfold z;positivity)
  have i : A.image modulus ⊆ Icc 1 (limitQ X 0.05) := by
    intro d m
    obtain ⟨v,j,rfl⟩ := mem_image.mp m
    obtain ⟨y,k⟩ := mem_filter.mp j
    exact mem_Icc.mpr ⟨Tail.positive (h.sub (mem_powerset.mp y)),g _ k⟩
  have j : Set.InjOn modulus ↑A := fun _ m _ t =>
    Tail.distinct h (mem_filter.mp m).1 (mem_filter.mp t).1
  have l : (∑ d ∈ A.image modulus, wuModulusWeight d * |Packet.residual X s d|)
      ≤ Packet.normError X s 0.05 :=
    sum_le_sum_of_subset_of_nonneg i
      (fun _ _ _ => mul_nonneg (wuModulusWeight_nonneg _) (abs_nonneg _))
  rw [sum_image j] at l
  refine le_trans ?_ l
  rw [show A = _ from rfl,sum_filter,risk]
  apply sum_le_sum
  intro v m
  split
  next _ =>
    have c : |Thin.coeff D 0 v| ≤ 1 := by
      unfold Thin.coeff upperRosserSetWeight
      split_ifs <;> norm_num
    have t := h.sub (mem_powerset.mp m)
    have sqd : Squarefree (modulus v) := (arithmetic (s:=v) (fun _ e => (t _ e).2)).1
    have μ : (↑(ArithmeticFunction.moebius (modulus v) : ℤ):ℝ)^2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree sqd
    refine (le_abs_self _).trans ?_
    rw [abs_mul,wuModulusWeight,μ,one_mul]
    exact mul_le_mul_of_nonneg_right (c.trans (one_le_pow₀ (by norm_num))) (abs_nonneg _)
  next v0 =>
    have q : ¬(∏ i ∈ v, i) < Thin.level (z X) := v0
    simp [Thin.coeff,upperRosserSetWeight,q]

#print axioms pay
end
end GapTwo.Switch
