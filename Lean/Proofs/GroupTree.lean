module
public import GroupAmount

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

namespace Tree
variable {g : Tag} {t : Tree}

theorem side_ok (ht : check g t = true) {p : Row} (hs : side p t = true)
    {y : V 3} (hy : y ∈ t.cells) : 0 < eval p y := by
  induction t with
  | leaf t => exact side_cell (fits ht) hs hy
  | split q l r il ir =>
    simp only [check,Bool.and_eq_true] at ht
    simp only [side,Bool.and_eq_true] at hs
    rcases hy with h|h
    · exact il ht.1.1.1 hs.1 h
    · exact ir ht.1.1.2 hs.2 h

theorem safe (ht : check g t = true) : MeasurableSet t.cells ∧ t.cells ⊆ g.chamber ∧
    ↑t.amount / (10:ℝ)^14 ≤ ∫ x in t.cells, price x := by
  induction t with
  | leaf t =>
    have h := fits (g:=g) (t:=t) ht
    exact ⟨Calculator.Cone.measurable h.regular,h.inside,h.lower⟩
  | split p l r il ir =>
    simp only [check,Bool.and_eq_true] at ht
    obtain ⟨ml,sl,al⟩ := il ht.1.1.1
    obtain ⟨mr,sr,ar⟩ := ir ht.1.1.2
    have dis : Disjoint l.cells r.cells := by
      apply Set.disjoint_left.mpr
      intro y hl hr
      have a := side_ok ht.1.1.1 ht.1.2 hl
      have b := side_ok ht.1.1.2 ht.2 hr
      rw [eval_neg] at b
      linarith only [a,b]
    refine ⟨ml.union mr,union_subset sl sr,?_⟩
    rw [cells,setIntegral_union dis mr (integrable.mono_set (sl.trans (in_room g)))
      (integrable.mono_set (sr.trans (in_room g))),amount,Nat.cast_add,add_div]
    exact add_le_add al ar

theorem earned (ht : check g t = true) :
    ↑t.amount / (10:ℝ)^14 ≤ ∫ x in g.chamber, price x := by
  obtain ⟨_,hs,ha⟩ := safe ht
  refine ha.trans (setIntegral_mono_set (integrable.mono_set (in_room g)) ?_
     (Filter.Eventually.of_forall fun _ hx => hs hx))
  exact (ae_restrict_of_ae_restrict_of_subset (in_room g)
    (ae_restrict_mem compact_room.measurableSet)).mono fun _ hx => price_pos hx

end Tree

def charge (g : Tag) := (g.mult:ℝ)*(∫ x in g.chamber, price x)
theorem certify {a ct : ℕ} {t : Tree} {g : Tag}
    (h : t.check g = true ∧ t.count = ct ∧ t.amount * g.mult = a) :
    (a:ℝ)/10^14 ≤ charge g := by
  rw [← h.2.2,Nat.cast_mul,mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Tree.earned h.1) (Nat.cast_nonneg _)

#print axioms certify
end
end Calculator.GroupPrice
