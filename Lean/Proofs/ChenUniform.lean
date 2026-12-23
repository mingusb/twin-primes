module
public import ChenArea

@[expose] public section


namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
noncomputable section

/-- The compactness argument of Strip.TripleUniform with a fixed
lower endpoint for r and a moving upper endpoint. -/
def nextBand (X q : ℕ) := band X H (maxU (atLog X q))

variable {X q r : ℕ} {δ t : ℝ}

theorem loc_cast (ht : t ∈ Set.Icc 0.1 H) (dp : 0 < δ) (d : δ < 1/24) :
    0 < H ∧ H < maxU t+δ ∧ maxU t+δ < 1-t-2*δ := by
  obtain ⟨l,h⟩ := ht
  unfold H at h ⊢
  unfold maxU
  constructor
  · linarith
  constructor <;> linarith

theorem pair_range (hq : q ∈ medium X) (hr : r ∈ nextBand X q) :
    atLog X (q*r) = atLog X q + atLog X r ∧ atLog X (q*r) ≤ 2/3 := by
  obtain ⟨pq,_,hi⟩ := band_mem.mp hq
  obtain ⟨pr,_,k⟩ := band_mem.mp hr
  rw [mass_pair pq.pos pr.pos]
  unfold maxU at k
  unfold H at hi
  exact ⟨rfl,by linarith⟩

theorem row_cost (ht : t ∈ Set.Icc 0.1 H) (dp : 0 < δ) (d : δ < 1/24)
    (sc : ∀ m : ℕ, 0 < m → atLog X m ≤ 1 → log m / log X ≤ atLog X m + δ)
    (hq : q ∈ medium X) (h : atLog X q ∈ Set.Ioo (t-δ) (t+δ)) :
    ∑ r ∈ nextBand X q, weight X (q*r) ≤ partialSum X (1-t-2*δ) H (maxU t+δ) / q := by
  have pq := (band_mem.mp hq).1.pos
  obtain ⟨_,_,bound⟩ := loc_cast ht dp d
  have sub : nextBand X q ⊆ band X H (maxU t+δ) := by
    intro r hr
    obtain ⟨pr,qr,lim⟩ := band_mem.mp hr
    refine band_mem.mpr ⟨pr,qr,?_⟩
    unfold maxU at *
    linarith [h.1]
  let g (r : ℕ) := reciprocal (1-t-2*δ) (atLog X r)/r
  have ok (r : ℕ) (mem : r ∈ band X H (maxU t+δ)) :
      0 < 1-t-2*δ-atLog X r := sub_pos.mpr ((band_mem.mp mem).2.2.trans_lt bound)
  have pos (r : ℕ) (mem : r ∈ band X H (maxU t+δ)) : 0 ≤ g r := by
    unfold g reciprocal
    have := ok r mem
    positivity
  refine le_trans (b := (∑ r ∈ nextBand X q, g r)/q) ?_ (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg sub (fun r mem _ => pos r mem)) (by positivity))
  rw [sum_div]
  apply sum_le_sum
  intro r hr
  have pr := (band_mem.mp hr).1.pos
  obtain ⟨eq,lim⟩ := pair_range hq hr
  have k := sc (q*r) (Nat.mul_pos pq pr) (by linarith)
  unfold weight kernel g reciprocal
  have w : 1-t-2*δ-atLog X r ≤ 1-log ↑(q*r)/log X := by linarith [h.2]
  refine (div_le_div_of_nonneg_right (one_div_le_one_div_of_le (ok r (sub hr)) w)
    (Nat.cast_nonneg (α:=ℝ) (q*r))).trans_eq ?_
  rw [Nat.cast_mul]
  ring

def overhead (X : ℕ) (A : Set ℝ) : Prop :=
  ∀ q ∈ medium X, atLog X q ∈ A →
    ∑ r ∈ nextBand X q, weight X (q*r) ≤ (tangent (atLog X q))/q

theorem all_rows : ∀ᶠ X : ℕ in atTop, overhead X (Set.Icc 0.1 H) := by
  apply isCompact_Icc.induction_on (p := fun A => ∀ᶠ X : ℕ in atTop, overhead X A)
  · exact Eventually.of_forall fun _ _ _ h => False.elim h
  · intro A B sub h
    exact h.mono fun _ u q hq m => u q hq (sub m)
  · intro A B h k
    filter_upwards [h,k] with X a b
    intro q hq m
    exact m.elim (a q hq) (b q hq)
  · intro t ht
    obtain ⟨δ,dp,d,z,k,j⟩ := surround ht
    obtain ⟨l,u,r⟩ := loc_cast ht dp d
    refine ⟨Set.Ioo (t-δ) (t+δ),mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith)),?_⟩
    have g := (fixed l u r).eventually (gt_mem_nhds k)
    filter_upwards [g,scale_compare dp] with X w sc
    intro q hq mem
    refine (row_cost ht dp d sc hq mem).trans (div_le_div_of_nonneg_right
      (w.le.trans ?_) (by positivity))
    exact (j _ mem).le

#print axioms pair_range

end
end GapTwo.Chen
