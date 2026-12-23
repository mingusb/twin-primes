module
public import ChenPairs

@[expose] public section


namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
noncomputable section

/-- The switched sum here needs a level closer to square root than in
SwitchRisk. The centered distribution estimate permits any fixed loss. -/
def z (X : ℕ) := (X:ℝ)^(0.249999:ℝ)
def panel (X : ℕ) := Barrier.head (z X)

theorem risk_level : ∀ᶠ X : ℕ in atTop, ∀ d < Thin.level (z X), d ≤ limitQ X 0.000001 := by
  filter_upwards [power_gap (C:=2) (by norm_num : (0.249999:ℝ)<0.2499995),eventually_ge_atTop 1]
    with X g x
  have xp := (Nat.one_le_cast (α:=ℝ)).mpr x
  have a : 1 ≤ z X := Real.one_le_rpow xp (by norm_num)
  have h : z X ≤ (radius X 0.000001:ℝ) := by
    have y : z X + 1 ≤ (aux X:ℝ)^(1/4-0.000001/2:ℝ) := by
      rw [show (1/4-0.000001/2:ℝ)=0.2499995 by norm_num]
      exact (show z X + 1 ≤ 2*z X by linarith).trans (g.trans (Real.rpow_le_rpow
        (by positivity) (Nat.cast_le.mpr (Strip.next X).le) (by norm_num)))
    change z X ≤ (⌊(aux X:ℝ)^(1/4-0.000001/2:ℝ)⌋₊:ℝ)
    exact le_of_lt (by linarith only [y,Nat.lt_floor_add_one ((aux X:ℝ)^(1/4-0.000001/2:ℝ))])
  intro d t
  have v := (Nat.cast_le.mpr (Nat.le_of_lt_succ t)).trans (Nat.floor_le (sq_nonneg (z X)))
  exact_mod_cast v.trans (pow_le_pow_left₀ (by linarith : 0 ≤ z X) h 2)

theorem pay (s : Packet.Family) : ∀ᶠ X : ℕ in atTop,
    Switch.risk s X (Thin.level (z X)) (panel X) ≤ Packet.normError X s 0.000001 := by
  filter_upwards [risk_level] with X g
  let P := panel X
  let D := Thin.level (z X)
  let A := P.powerset.filter fun v => modulus v < D
  have h : Tail.Good P := Thin.good (by unfold z;positivity)
  have i : A.image modulus ⊆ Icc 1 (limitQ X 0.000001) := by
    intro d m
    obtain ⟨v,j,rfl⟩ := mem_image.mp m
    obtain ⟨y,k⟩ := mem_filter.mp j
    exact mem_Icc.mpr ⟨Tail.positive (h.sub (mem_powerset.mp y)),g _ k⟩
  have j : Set.InjOn modulus ↑A := fun _ m _ t =>
    Tail.distinct h (mem_filter.mp m).1 (mem_filter.mp t).1
  have l : (∑ d ∈ A.image modulus, wuModulusWeight d * |Packet.residual X s d|)
      ≤ Packet.normError X s 0.000001 :=
    sum_le_sum_of_subset_of_nonneg i
      (fun _ _ _ => mul_nonneg (wuModulusWeight_nonneg _) (abs_nonneg _))
  rw [sum_image j] at l
  refine le_trans ?_ l
  rw [show A = _ from rfl,sum_filter,Switch.risk]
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


theorem ztop : Tendsto z atTop atTop := tendsto_power (by norm_num : (0:ℝ)<0.249999)

def credit (s : Packet.Family) (X : ℕ) :=
  Switch.credit s X (Thin.level (z X)) (panel X)

theorem exchange {s A : Packet.Family} (h : Switch.prepared s) (j : Packet.covered A s) :
    ∀ᶠ X : ℕ in atTop, ((A X).card:ℝ) ≤ credit s X + 0.000001 * forecast X := by
  filter_upwards [h,j,Switch.centered (by norm_num : (0:ℝ) < 0.000001) h
    (by norm_num : (0:ℝ)<0.000001) (by norm_num),
    Switch.available h 2,pay s,ztop.eventually (eventually_ge_atTop 2),eventually_ge_atTop 2]
    with X u i r e b v x
  have m : ∀ m ∈ s X, 0 < m := fun m t => (u m t).1
  have o : ∀ m ∈ s X, bot X m ≤ top X m := fun _ t => (endpoints x (m _ t) (e _ t)).2.1
  have y : 0 ≤ z X := by linarith
  have w : z X ≤ X := Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have g : z X < (Thin.level (z X):ℝ) := by
    refine lt_of_le_of_lt (show z X ≤ (z X)^2 by nlinarith) ?_
    unfold Thin.level
    push_cast
    exact Nat.lt_floor_add_one _
  have d : 1 < Thin.level (z X) := by exact_mod_cast (show (1:ℝ) < Thin.level (z X) by linarith)
  have t := Switch.majorize (Thin.good y) d
    (fun _ q => Nat.cast_lt.mp (((Barrier.head_iff y).mp q).2.1.trans_lt g))
    (fun _ q => Nat.cast_le.mp (((Barrier.head_iff y).mp q).2.1.trans w)) i.1 m i.2
  rw [Switch.exchange (Thin.good y) m o] at t
  exact t.trans (add_le_add le_rfl (b.trans r))



end
end GapTwo.Chen
