module
public import MarkedVolume

@[expose] public section


namespace GapTwo.Ford
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Finset Real Classical
noncomputable section

theorem tally (j X : ℕ) :
    (∑ S ∈ subsets j X, ∑ d ∈ Moving.divisors (modulus S) X, |remainder X d|) ≤
    (log X / log 2)^j * smallError X 0.499999 := by
  simp only [Moving.divisors, sum_filter]
  rw [sum_comm,smallError,Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨l,h⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have t : (subsets j X).filter (fun S => modulus S ∣ d) ⊆ d.primeFactors.powersetCard j := by
    intro S m
    obtain ⟨a,b⟩ := mem_filter.mp m
    obtain ⟨u,v⟩ := mem_powersetCard.mp a
    exact mem_powersetCard.mpr ⟨(Tail.sub_iff (good j X) u (by omega : 0 < d)).mpr b |>.trans
      (fun q i => Nat.mem_primeFactors.mpr ⟨(good j X q (mem_filter.mp i).1).2,
        (mem_filter.mp i).2,by omega⟩),v⟩
  have g := card_le_card t
  rw [card_powersetCard] at g
  have b : (((subsets j X).filter fun S => modulus S ∣ d).card:ℝ) ≤ (log X / log 2)^j :=
    (Nat.cast_le.mpr (g.trans (Nat.choose_le_pow _ _))).trans (by
      rw [Nat.cast_pow];exact pow_le_pow_left₀ (by positivity) (Moving.bits l h) j)
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right b (abs_nonneg _)

def z (X : ℕ) := Tilt.height 4.001 X
def D (X : ℕ) := Thin.level (z X)
theorem grow : Tendsto z atTop atTop := tendsto_power (by norm_num : (0:ℝ) < 1/4.001)
theorem control {X : ℕ} (x : 1 ≤ X) (s : Finset ℕ) (m : modulus s < D X) :
    (modulus s:ℝ) ≤ (X:ℝ)^(0.4999:ℝ) := by
  have v := (Nat.cast_le.mpr (Nat.le_of_lt_succ m)).trans (Nat.floor_le (sq_nonneg (z X)))
  refine v.trans ?_
  rw [z,Tilt.height,Thin.cutoff,←Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr x) (by norm_num)

theorem charge (j : ℕ) : ∀ᶠ X : ℕ in atTop,
    (j.factorial:ℝ) * (∑ S ∈ subsets j X, err X (D X) (big X) S) ≤ 0.001 * forecast X := by
  have l := Real.log_pos (by norm_num : (1:ℝ)<2)
  have f : 0 < (j.factorial:ℝ) := by positivity
  filter_upwards [distribution (θ:=0.499999) (by norm_num) (by norm_num) j
    (show 0 < 0.001 * (log 2)^j / (j.factorial:ℝ) by positivity),
    eventually_gt_atTop 1] with X g x
  have a : small j X ⊆ big X := nest x.le (by norm_num) (by
    unfold divisor;linarith [Nat.cast_nonneg (α:=ℝ) j])
  have t := sum_le_sum (s:=subsets j X) (fun S m => bound_err x.le
    (Thin.panel_good _ X) ((mem_powersetCard.mp m).1.trans a) (short x.le m) (control x.le))
  refine (mul_le_mul_of_nonneg_left (t.trans (tally j X)) f.le).trans ?_
  rw [div_pow]
  field_simp at g ⊢
  linarith only [g]

#print axioms charge
end
end GapTwo.Ford
