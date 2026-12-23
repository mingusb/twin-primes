import DriftMoments

namespace GapTwo.Drift
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Filter Real Classical Tail
noncomputable section

def Y (X : ℕ) := height X (1/16)
def panel (X : ℕ) := Barrier.head (Y X)
def mu (X : ℕ) := center (panel X)

theorem panel_ok (X : ℕ) : Good (panel X) := by
  intro q m
  have d := (Barrier.head_iff (by positivity : 0 ≤ (Y X:ℝ))).mp m
  exact ⟨d.1,d.2.2⟩

theorem cutoff : ∀ᶠ X : ℕ in atTop, (Y X:ℝ) ≤ (X:ℝ)^(1/8:ℝ) := by
  filter_upwards [(height_ratio (by norm_num : (0:ℝ)<1/16)).eventually
    (gt_mem_nhds (show (1:ℝ)/16 < 1/8 by norm_num)),eventually_gt_atTop 1] with X g h
  have x : 1 < (X:ℝ) := by exact_mod_cast h
  have p : 0 < (X:ℝ) := by linarith
  have y : 0 < (Y X:ℝ) := by unfold Y height;positivity
  rw [←Real.log_le_log_iff y (by positivity), Real.log_rpow p]
  exact ((div_lt_iff₀ (Real.log_pos x)).mp g).le

theorem exposed {X j : ℕ} (x : 1 < X) (k : j ≤ 2) (z : (Y X:ℝ) ≤ (X:ℝ)^(1/8:ℝ)) :
    ((panel X).powersetCard j).image modulus ⊆ low X (1/4) := by
  intro d m
  obtain ⟨s,t,rfl⟩ := mem_image.mp m
  obtain ⟨v,a⟩ := mem_powersetCard.mp t
  have h := (panel_ok X).sub v
  have y : 1 ≤ (Y X:ℝ) := by exact_mod_cast (show 1 ≤ Y X by unfold Y height;omega)
  have q : (modulus s:ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by
    calc
      (modulus s:ℝ) ≤ ∏ _ ∈ s, (Y X:ℝ) := by
        rw [modulus,Nat.cast_prod]
        exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun _ m =>
          ((Barrier.head_iff (by positivity : 0 ≤ (Y X:ℝ))).mp (v m)).2.1)
      _ = (Y X:ℝ)^j := by rw [prod_const,a]
      _ ≤ (Y X:ℝ)^2 := pow_le_pow_right₀ y k
      _ ≤ ((X:ℝ)^(1/8:ℝ))^2 := pow_le_pow_left₀ (by positivity) z 2
      _ = (X:ℝ)^(1/4:ℝ) := by rw [←Real.rpow_mul_natCast (by positivity)];norm_num
  have sX : modulus s ≤ X := by
    have l : 1 ≤ (X:ℝ) := by exact_mod_cast x.le
    exact Nat.cast_le.mp (q.trans (Real.rpow_le_self_of_one_le l (by norm_num)))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨positive h,sX⟩,odd_number h,q⟩

theorem cheap (j : ℕ) (k : j ≤ 2) :
    ∀ᶠ X : ℕ in atTop, |rem X j (panel X)| ≤ ((primes X).card:ℝ) := by
  filter_upwards [cutoff,eventually_gt_atTop 1,distribution (θ:=1/4)
    (by norm_num) (by norm_num) 0 (by norm_num : (0:ℝ) < 1),negligible zero_lt_one]
    with X z x g v
  rw [pow_zero,one_mul,one_mul] at g
  rw [one_mul] at v
  have i : Set.InjOn modulus ↑((panel X).powersetCard j) := by
    intro s p t q
    exact distinct (panel_ok X) (mem_powerset.mpr (mem_powersetCard.mp p).1)
      (mem_powerset.mpr (mem_powersetCard.mp q).1)
  have b : (∑ d ∈ ((panel X).powersetCard j).image modulus, |remainder X d|) ≤
      smallError X (1/4) := sum_le_sum_of_subset_of_nonneg (exposed x k z)
        (fun _ _ _ => abs_nonneg _)
  rw [sum_image i] at b
  exact (abs_sum_le_sum_abs _ _).trans (b.trans (g.trans v.le))

#print axioms cheap
end
end GapTwo.Drift
