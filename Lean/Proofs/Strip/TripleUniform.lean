module
public import Strip.TripleIntegral

@[expose] public section


/-! Uniformity in the smaller prime. First fix a neighbourhood and
use ordinary Mertens on a fixed interval. Then use compactness. -/
namespace Strip.Triple
open Real Finset Filter Classical
open ArithmeticFunction hiding log
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

variable {X m q r : ℕ} {δ t η : ℝ}

theorem scale_compare (dp : 0 < δ) : ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, 0 < m → atLog X m ≤ 1 → log m / log X ≤ atLog X m + δ := by
  filter_upwards [power_gap (C:=4) (show (1:ℝ) < 1+δ by linarith),
    eventually_gt_atTop 1] with X h x
  intro m pm h1
  have xp : 1 < (X:ℝ) := by exact_mod_cast x
  have y : (Y X:ℝ) ≤ 4*X := by exact_mod_cast (show Y X ≤ 4*X by unfold Y;omega)
  rw [Real.rpow_one] at h
  have py := yp X
  have s := Real.log_le_log (by linarith : 0 < (Y X:ℝ)) (y.trans h)
  rw [Real.log_rpow (by linarith)] at s
  have logx := Real.log_pos xp
  have nn : 0 ≤ atLog X m := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))) (yl X).le
  have eq : atLog X m * log (Y X) = log m := div_mul_cancel₀ _ (yl X).ne'
  rw [div_le_iff₀ logx,←eq]
  refine (mul_le_mul_of_nonneg_left s nn).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) logx.le

theorem loc_cast (ht : t ∈ Set.Icc L H) (dp : 0 < δ) (d : δ < 1/24) :
    0 < t-δ ∧ t-δ < maxU t+δ ∧ maxU t+δ < 1-t-2*δ := by
  obtain ⟨l,h⟩ := ht
  unfold H at h
  unfold L at l
  unfold maxU
  constructor
  · linarith
  constructor <;> linarith

theorem ordering (hq : q ∈ band X L H) (hr : r ∈ inner X q) :
    atLog X (q*r) = atLog X q + atLog X r ∧ atLog X (q*r) ≤ 2/3 := by
  obtain ⟨pq,_,hi⟩ := band_mem.mp hq
  obtain ⟨pr,_,k⟩ := inner_mem.mp hr
  rw [mass_pair pq.pos pr.pos]
  unfold maxU at k
  unfold H at hi
  exact ⟨rfl,by linarith⟩

theorem local_bound (ht : t ∈ Set.Icc L H) (dp : 0 < δ) (d : δ < 1/24)
    (sc : ∀ m : ℕ, 0 < m → atLog X m ≤ 1 → log m / log X ≤ atLog X m + δ)
    (hq : q ∈ band X L H) (h : atLog X q ∈ Set.Ioo (t-δ) (t+δ)) :
    ∑ r ∈ inner X q, weight X (q*r) ≤ partialSum X (1-t-2*δ) (t-δ) (maxU t+δ) / q := by
  have pq := (band_mem.mp hq).1.pos
  obtain ⟨_,_,bound⟩ := loc_cast ht dp d
  have sub : inner X q ⊆ band X (t-δ) (maxU t+δ) := by
    intro r hr
    obtain ⟨pr,qr,lim⟩ := inner_mem.mp hr
    refine band_mem.mpr ⟨pr,h.1.trans_le (increasing pq qr),?_⟩
    unfold maxU at *
    linarith [h.1]
  let g (r : ℕ) := reciprocal (1-t-2*δ) (atLog X r)/r
  have ok (r : ℕ) (mem : r ∈ band X (t-δ) (maxU t+δ)) :
      0 < 1-t-2*δ-atLog X r := sub_pos.mpr ((band_mem.mp mem).2.2.trans_lt bound)
  have pos (r : ℕ) (mem : r ∈ band X (t-δ) (maxU t+δ)) : 0 ≤ g r := by
    unfold g reciprocal
    have := ok r mem
    positivity
  refine le_trans (b := (∑ r ∈ inner X q, g r)/q) ?_ (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg sub (fun r mem _ => pos r mem)) (by positivity))
  rw [sum_div]
  apply sum_le_sum
  intro r hr
  have pr := (inner_mem.mp hr).1.pos
  obtain ⟨eq,lim⟩ := ordering hq hr
  have k := sc (q*r) (Nat.mul_pos pq pr) (by linarith)
  unfold weight kernel g reciprocal
  have w : 1-t-2*δ-atLog X r ≤ 1-log ↑(q*r)/log X := by linarith [h.2]
  refine (div_le_div_of_nonneg_right (one_div_le_one_div_of_le (ok r (sub hr)) w)
    (Nat.cast_nonneg (α:=ℝ) (q*r))).trans_eq ?_
  rw [Nat.cast_mul]
  ring

def controls (X : ℕ) (η : ℝ) (A : Set ℝ) : Prop :=
  ∀ q ∈ band X L H, atLog X q ∈ A →
    ∑ r ∈ inner X q, weight X (q*r) ≤ (charge (atLog X q)+η)/q

theorem uniform (hp : 0 < η) : ∀ᶠ X : ℕ in atTop, controls X η (Set.Icc L H) := by
  apply isCompact_Icc.induction_on (p := fun A => ∀ᶠ X : ℕ in atTop, controls X η A)
  · exact Eventually.of_forall fun _ _ _ h => False.elim h
  · intro A B sub h
    exact h.mono fun _ u q hq m => u q hq (sub m)
  · intro A B h k
    filter_upwards [h,k] with X a b
    intro q hq m
    exact m.elim (a q hq) (b q hq)
  · intro t ht
    obtain ⟨δ,dp,d,k,j⟩ := choose ht hp
    obtain ⟨l,u,r⟩ := loc_cast ht dp d
    refine ⟨Set.Ioo (t-δ) (t+δ),mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith)),?_⟩
    have g := (fixed l u r).eventually (gt_mem_nhds k)
    filter_upwards [g,scale_compare dp] with X w sc
    intro q hq mem
    refine (local_bound ht dp d sc hq mem).trans (div_le_div_of_nonneg_right
      (w.le.trans ?_) (by positivity))
    linarith [j _ mem]

#print axioms uniform

end
end Strip.Triple
