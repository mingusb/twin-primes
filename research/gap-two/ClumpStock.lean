import ClumpShare

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

open Strip.Triple (atLog mass_pair lt_log)
variable {X m q j : ℕ}

def stock (X j : ℕ) (a : ℝ) :=
  (Icc 1 (Y X)).filter fun m => Squarefree m ∧ high X m ∧ cardFactors m = j ∧ atLog X m ≤ a

theorem log_low (p : 0 < m) (a : high X m) : (cardFactors m:ℝ)/8 ≤ atLog X m := by
  have t : ∀ q ∈ m.primeFactorsList, edge X 8 < (q:ℝ) := fun q v =>
    a q (by rw [←Nat.toFinset_factors]; exact List.mem_toFinset.mpr v)
  have b := (high_prod (Chen.ep X (1/(8:ℕ))) _ t).1
  rw [Nat.prod_primeFactorsList p.ne',Chen.edge,←Real.rpow_mul_natCast (Chen.yp0 X).le] at b
  have k := log_le_log (Real.rpow_pos_of_pos (Chen.yp0 X) _) b
  rw [Real.log_rpow (Chen.yp0 X)] at k
  rw [atLog,le_div_iff₀ (yl X),cardFactors_apply]
  push_cast at k
  linarith only [k]

theorem sq_card (s : Squarefree m) : m.primeFactors.card = cardFactors m := by
  rw [cardFactors_apply,←List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList s.ne_zero).mp s),Nat.toFinset_factors]

theorem factor (s : Squarefree m) (a : high X m)
    (t : q ∈ m.primeFactors) :
    Nat.Prime q ∧ 0 < m/q ∧ Squarefree (m/q) ∧ high X (m/q) ∧
      q*(m/q) = m ∧ cardFactors (m/q) + 1 = cardFactors m ∧
      atLog X q + atLog X (m/q) = atLog X m ∧ 1/8 < atLog X q := by
  obtain ⟨r,d,p⟩ := Nat.mem_primeFactors.mp t
  have D := Nat.div_dvd_of_dvd d
  have b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero p) d) r.pos
  have e := Nat.mul_div_cancel' d
  refine ⟨r,b,Squarefree.squarefree_of_dvd D s,fun u i => a u (Nat.primeFactors_mono D p i),
    e,?_,?_,?_⟩
  · have w := cardFactors_mul r.ne_zero b.ne'
    rw [e,cardFactors_apply_prime r,add_comm] at w
    exact w.symm
  · rw [←mass_pair r.pos b,e]
  · rw [lt_log r.pos]
    simpa only [edge,Chen.edge,Nat.cast_ofNat] using a q t

def rows (j X : ℕ) := stock X j (7/8)

theorem ready (j : ℕ) (hj : 1 ≤ j) : prepared (rows j) := by
  filter_upwards [power_gap (C:=(4:ℝ)^(1/9:ℝ)) (by norm_num : (1:ℝ)/9<1/8),
    eventually_gt_atTop 1] with X g x
  intro m b
  obtain ⟨v,_,a,c,h⟩ := mem_filter.mp b
  have p : 0 < m := (mem_Icc.mp v).1
  have l := log_low p a
  have y : (X:ℝ) ≤ Y X := by exact_mod_cast (show X ≤ Y X by unfold Y;omega)
  have t : (Y X:ℝ) ≤ scale X := by exact_mod_cast (show Y X ≤ scale X by unfold Y scale;omega)
  have u : (1:ℝ)/8 ≤ atLog X m :=
    (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (c ▸ hj)) (by norm_num)).trans l
  refine ⟨p,?_,?_⟩
  · rw [scale_cast,Real.mul_rpow (by norm_num) (by positivity)]
    refine (g.trans (Real.rpow_le_rpow (by positivity) y (by norm_num))).trans ?_
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (Chen.yp0 X) _) (Nat.cast_pos.mpr p)).mp
    rw [Real.log_rpow (Chen.yp0 X)]
    exact (le_div_iff₀ (yl X)).mp u
  exact (((Triple.log_le p).mp h).trans (Real.rpow_le_rpow (Chen.yp0 X).le t
    (by norm_num))).trans (Real.rpow_le_rpow_of_exponent_le ((yp X).le.trans t) (by norm_num))

#print axioms log_low
#print axioms sq_card
#print axioms factor
#print axioms ready
end
end GapTwo.Clump
