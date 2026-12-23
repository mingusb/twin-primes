module
public import ScreenVolume

@[expose] public section


namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Survivor.Barrier (g V W)
variable {P : Finset ℕ} {D X a : ℕ}

theorem supply (h : Tail.Good P) (a : ℕ) : (V P)^a * grow P a ≤ 1 := by
  rw [V,←Finset.prod_pow,grow,←prod_mul_distrib]
  refine Finset.prod_le_one₀ ?_ ?_
  · intro q m
    obtain ⟨p,u,_⟩ := Barrier.g_pos (h q m).1
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr u) _) (by positivity)
  intro q m
  obtain ⟨p,u,_⟩ := Barrier.g_pos (h q m).1
  refine (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ g q) a)
    (pow_nonneg (sub_nonneg.mpr u) _)).trans ?_
  rw [←mul_pow]
  exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr u) (by positivity))
    (by nlinarith [sq_nonneg (g q)])

theorem dropped (h : Tail.Good P) (t : ℕ) : 0 ≤ drop P t :=
  sum_nonneg fun _ m => gnn h (mem_powerset.mp (mem_filter.mp m).1)

/-- One weighted product pays for the boundary as well as the tail. -/
theorem trade (l : D ≤ X) (s : P ⊆ Barrier.head X) (b : 1 ≤ a) (t : ℕ) :
    ((a:ℝ)^(t+1) * (W X)^a) * (volume (modulus P) D * drop P t) ≤ 1 := by
  have c := Thin.good (by positivity : 0 ≤ (X:ℝ))
  have h := c.sub s
  have j := v01 (c.sub (sdiff_subset (s:=Barrier.head X) (t:=P)))
  have i := nonneg (modulus P) D
  have d : V (Barrier.head X \ P)^a * volume (modulus P) D ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one j.1 j.2 (by omega : a ≠ 0)) i).trans (spare h l s)
  have f : (V P)^a * ((a:ℝ)^(t+1) * drop P t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (tail_bound h b t) (pow_nonneg (v01 h).1 a)).trans (supply h a)
  have z : W X = V (Barrier.head X \ P) * V P := (prod_sdiff s).symm
  rw [z,mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_one₀ d (mul_nonneg (pow_nonneg (v01 h).1 a)
    (mul_nonneg (by positivity) (dropped h t))) f)



end
end GapTwo.Screen
