import BrunTrade

namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open Table19
attribute [local irreducible] Sample.Four Compensated.pairs partialSum common

def Both := 1.84180169704896 < brun ∧ brun < 2.07601164223

theorem combine {d e i j : ℝ} (p : upperMoments) (z : Prefix17) (tail : smoothHi)
    (x : Budget (10^17) dFull0 d i) (y : Budget (10^18) dFull1 e j)
    (pay : price d e i j ≤ 6723.398) : Both := by
  have start : highStart := z.2.trans (by norm_num)
  have lo := (trade p x y).1 (le_trans (by norm_num) z.1) pay
  have u : 10*d+e ≤ 526895 := by
    unfold price at pay
    linarith only [pay,x.2.1,y.2.1]
  exact ⟨lo,(upper_target x.hi y.hi start tail).2 u⟩

theorem balanced {d e : ℝ} (p : upperMoments) (z : Prefix17) (tail : smoothHi)
    (x : EndOK (10^17) dFull0 d) (y : EndOK (10^18) dFull1 e)
    (pos : 0≤d) (pe : 0≤e) (pay : 10*d+e ≤ 4564) : Both := by
  obtain ⟨f,i,s,l⟩ := x
  obtain ⟨g,j,k,r⟩ := y
  apply combine (i:=0) (j:=0) p z tail ⟨pos,le_rfl,f,i,s,by simpa using l⟩
    ⟨pe,le_rfl,g,j,k,by simpa using r⟩
  unfold price;linarith only [pay]

theorem joint {d e : ℝ} (p : upperMoments) (z : Prefix17) (tail : smoothHi)
    (x : Margin (10^17) dFull0 d) (y : Margin (10^18) dFull1 e)
    (pos : 0≤d) (pe : 0≤e) (pay : 10*d+e ≤ 2850) : Both :=
  combine p z tail (Budget.of_margin okFull0 pos x) (Budget.of_margin okFull1 pe y)
    (by unfold price;linarith only [pay])

theorem compensated {d e i j : ℝ} (p : upperMoments) (h : Sample.Four) (tail : smoothHi)
    (x : Budget (10^17) dFull0 d i) (y : Budget (10^18) dFull1 e j)
    (pay : price d e i j ≤ 209483.398) : Both := by
  have lo := (trade p x y).2 h pay
  have u : 10*d+e ≤ 526895 := by
    unfold price at pay
    linarith only [pay,x.2.1,y.2.1]
  have z : highStart :=
    lt_of_lt_of_le (Sample.precise h).2 (by norm_num : (1.8347006694416:ℝ) ≤ 1.834700669442) |>.le
  exact ⟨lo,(upper_target x.hi y.hi z tail).2 u⟩

theorem tariffs {d e : ℝ} :
    (10*d+e ≤ 88801 → price d e d e ≤ 209483.398) ∧
    (10*d+e ≤ 142215 → price d e 0 0 ≤ 209483.398) := by
  unfold price
  constructor <;> intro h <;> linarith only [h]
#print axioms combine
#print axioms joint
#print axioms balanced
#print axioms compensated
#print axioms tariffs

end
end PrimeWindows.Brun.Running
