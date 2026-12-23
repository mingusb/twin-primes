import LadderFinal

namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

variable {ε : ℝ}

theorem last_band (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k r D : ℕ, station X ≤ k → reserve X k r D →
      ∀ A ⊆ outer (modulus (panel X k)) D, bill (panel X k) A X ≤ ε * forecast X := by
  have z : 0 < limitCost 3 (ε/4) := by
    have := positive_c₂
    have := Thin.kpos
    unfold limitCost
    positivity
  filter_upwards [cut 0,payment 0 _ z,tests (by norm_num : (0:ℝ) ≤ 49/100)
    (by norm_num) 0 e,eventually_ge_atTop 4] with X c p w x k r D v a A b
  obtain ⟨u,h,y⟩ := norm (panel X k) D X
  have j := terminal_cap (by omega : 1 < X) v a (c _ (span_ok X)).2
  have m := w (panel X k) D (Screen.level (width X)) ⌊edge X k⌋₊
    (within x ((station_lower X).trans v))
    (fun q i => Nat.le_floor ((Barrier.head_iff (zero_le_one.trans (root_ge X k))).mp i).2.1)
    ((Nat.one_le_floor_iff _).mpr (root_ge X k)) j (p (width X) (span_ok X)) u h
  rw [pow_zero,one_mul,←y] at m
  refine le_trans ?_ ((le_abs_self _).trans m)
  exact sum_le_sum_of_subset_of_nonneg b (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem sky : Tendsto (fun X : ℕ => edge X (2*station X)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [edge_growth.eventually (eventually_ge_atTop (b^256))] with X x
  rw [←power X (width X) (by decide : 0 < 256),show 256*width X = 2*station X by
    unfold station;omega] at x
  exact le_of_pow_le_pow_left₀ (by decide : (256:ℕ) ≠ 0) (zero_le_one.trans (root_ge X _)) x

theorem uniform {p : ℝ → Prop} (h : ∀ᶠ y in atTop, p y) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ 2*station X → p (edge X k) := by
  obtain ⟨b,g⟩ := eventually_atTop.1 h
  filter_upwards [sky.eventually (eventually_ge_atTop b)] with X x k u v
  exact g _ (x.trans (anti X u v))

theorem constant_ratio :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ station X →
      1 ≤ ratio * V (panel X k \ panel X (2*k)) := by
  have w := Thin.kpos
  have l := uniform (Barrier.W_limit.eventually
    (lt_mem_nhds (by linarith only [w] : 0.9999 * K < K)))
  have v := uniform (Barrier.W_limit.eventually
    (gt_mem_nhds (by linarith only [w] : K < 1.0001 * K)))
  filter_upwards [l,v] with X x y k p u
  have a : 0.9999 * K < V (panel X k) * log (edge X k) := x k p (by omega)
  have b : V (panel X (2*k)) * log (edge X (2*k)) < 1.0001*K := y _ (by omega) (by omega)
  have m := log_nonneg (root_ge X (2*k))
  have s := inside X p (show k ≤ 2*k by omega)
  have t : log (edge X k) = 2 * log (edge X (2*k)) := by
    simpa only [power X k (by decide : 0 < 2),Nat.cast_ofNat] using
      log_pow (edge X (2*k)) 2
  rw [←(parts s).2,t] at a
  have j := (v01 (Chen.good X (1/(↑(2*k):ℝ)))).1
  have g : 0 < V (panel X (2*k)) * log (edge X (2*k)) := by
    have n := (v01 ((Chen.good X (1/(k:ℝ))).sub (sdiff_subset
      (s:=panel X k) (t:=panel X (2*k))))).2
    have q : 0 ≤ V (panel X (2*k)) := j
    linarith only [w,a,mul_le_mul_of_nonneg_right n (mul_nonneg q m)]
  apply le_of_mul_le_mul_right _ g
  unfold ratio
  linarith only [a,b,w]

#print axioms last_band
#print axioms sky
#print axioms uniform
#print axioms constant_ratio
end
end GapTwo.Ladder
