import PairedSeries

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge
open GapTwo.Lift hiding charge
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem limit_bound {s : ℕ → ℕ → ℕ} (g : Profile.supply s) (d : ℕ) {t b : ℝ}
    (a : 0 < t) (u : b < 0.34325 * generator (2*d+1) t) :
    ∀ᶠ X : ℕ in atTop, b * resolution X <
      (bin X (s X) 0:ℝ) - joined (sample X (s X)) (2*d+1) (t/Drift.scale X) := by
  let m := 2*d+1
  have q := ((tendsto_const_nhds (x:=(0.34325:ℝ))).sub
    tendsto_one_div_add_atTop_nhds_zero_nat).mul (to_series m t).tendsto_sum_nat
  rw [sub_zero] at q
  obtain ⟨n,h⟩ := (q.eventually (lt_mem_nhds u)).exists
  let c := 0.34325 - 1/((n:ℝ)+1)
  have l : c < 0.34325 := sub_lt_self _ (by positivity)
  filter_upwards [sum_lower g d n a l,long.eventually (eventually_gt_atTop 0)] with X w z
  exact (mul_lt_mul_of_pos_right h z).trans_le w

theorem adjusted (d : ℕ) {t b : ℝ} (a : 0 < t) (u : b < 0.34325 * generator (2*d+1) t) :
    ∀ᶠ X : ℕ in atTop,
      joined (fun r => Soft.mass r X) (2*d+1) (t/Drift.scale X) + b * resolution X <
      (Soft.twins X).card := by
  filter_upwards [limit_bound real_supply d a u] with X w
  rw [lt_sub_iff_add_lt'] at w
  exact w.trans_eq (by exact_mod_cast bin_zero X)

theorem fixed_rule (d : ℕ) {t b : ℝ} (a : 0 < t) (u : b < 0.34325 * generator (2*d+1) t)
    (v : arbitrarily fun X =>
      -joined (fun r => Soft.mass r X) (2*d+1) (t/Drift.scale X) ≤ b * resolution X) :
    Shared.Goal := by
  obtain ⟨m,f⟩ := eventually_atTop.mp (adjusted d a u)
  intro N
  obtain ⟨X,x,q⟩ := v (m+N)
  have h := f X (by omega)
  have w : 0 < (Soft.twins X).card := (Nat.cast_pos (α:=ℝ)).mp (by linarith only [h,q])
  obtain ⟨p,s⟩ := card_pos.mp w
  obtain ⟨i,j⟩ := mem_filter.mp s
  obtain ⟨k,l⟩ := mem_filter.mp i
  exact ⟨p,(show N ≤ X by omega).trans_lt (mem_Ioc.mp k).1,l,j⟩

theorem finite_rule (d n : ℕ) {a b : ℝ} (p : 0 < a)
    (w : b ≤ 0.34325 * (account (2*d+1) a n + Chen.term (2*d+1) a (2*d+1)))
    (v : arbitrarily fun X =>
      -joined (fun r => Soft.mass r X) (2*d+1) (a/Drift.scale X) ≤ b * resolution X) :
    Shared.Goal := by
  rw [←subtotal_formula] at w
  exact fixed_rule d p (w.trans_lt (mul_lt_mul_of_pos_left (subtotal_lt _ _ p) (by norm_num))) v

#print axioms limit_bound
#print axioms adjusted
#print axioms fixed_rule
#print axioms finite_rule
end
end GapTwo.Paired
