import SieveFusion

/-! Exact running totals. Each admissible (q,r) contributes an event at q*r.
There may be several events at one integer. This counts events, not a
set of their distinct positions. -/
namespace SieveFusion.Prefix
open Finset SieveKit SieveExchange

def factorsTo (U y : ℕ) := (Icc 1 U.sqrt).filter fun q => q.Prime ∧ y < q

def rows (a : Plan) (q U : ℕ) :=
  (Icc q (U/q)).filter fun r => a.left.all (fun t => t.keep (q*r-2)) ∧
    (r ≤ 3 ∨ a.right.all (fun t => t.keep r))

def total (a : Plan) (U y : ℕ) := ∑ q ∈ factorsTo U y, (rows a q U).card

theorem widen (a : Plan) (y : ℕ) {U V : ℕ} (uv : U ≤ V) :
    total a U y = ∑ q ∈ factorsTo V y, (rows a q U).card := by
  unfold total
  apply sum_subset
  · intro q h
    obtain ⟨i,p⟩ := mem_filter.mp h
    have w := mem_Icc.mp i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨w.1,w.2.trans (Nat.sqrt_le_sqrt uv)⟩,p⟩
  intro q h ne
  obtain ⟨i,pr,yq⟩ := mem_filter.mp h
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨qr,v⟩ := mem_Icc.mp (mem_filter.mp hr).1
  have lim := (Nat.le_div_iff_mul_le pr.pos).mp v
  have qq := (Nat.mul_le_mul_right q qr).trans lim
  exact ne (mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,Nat.le_sqrt.mpr qq⟩,pr,yq⟩)

theorem slice (a : Plan) {q : ℕ} (hq : 0 < q) (X : ℕ) :
    a.joint.amount X q + (rows a q (X+2)).card = (rows a q (2*X+2)).card := by
  have sub : rows a q (X+2) ⊆ rows a q (2*X+2) := by
    intro r h
    obtain ⟨i,g⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Icc.mp i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,u.trans (Nat.div_le_div_right (by omega))⟩,g⟩
  rw [← card_sdiff_add_card_eq_card sub]
  congr 1
  unfold Plan.joint counted
  dsimp only
  congr 1
  ext r
  simp only [rows,mem_sdiff,mem_filter,mem_Icc,Nat.le_div_iff_mul_le hq,mul_comm r q]
  grind

theorem difference (a : Plan) (X y : ℕ) :
    cost a.joint X y = total a (2*X+2) y - total a (X+2) y := by
  have h : cost a.joint X y + total a (X+2) y = total a (2*X+2) y := by
    rw [widen a y (show X+2 ≤ 2*X+2 by omega)]
    unfold cost total
    change (∑ q ∈ factorsTo (2*X+2) y, _) + _ = _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun q hq => slice a (mem_filter.mp hq).2.1.pos X
  omega

def poolTo (U y : ℕ) := ((Icc 1 U).filter fun p =>
  p.Prime ∧ (p+2).primeFactorsList.length ≤ 2 ∧ y < (p+2).minFac).card

theorem size_difference (X y : ℕ) : size X y = poolTo (2*X) y - poolTo X y := by
  let keep := fun p : ℕ => p.Prime ∧ (p+2).primeFactorsList.length ≤ 2 ∧ y < (p+2).minFac
  have sub : (Icc 1 X).filter keep ⊆ (Icc 1 (2*X)).filter keep := by
    intro p h
    obtain ⟨i,g⟩ := mem_filter.mp h
    have := mem_Icc.mp i
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),g⟩
  unfold size poolTo TwinPipeline.pool
  rw [← card_sdiff_of_subset sub]
  congr 1
  ext p
  simp only [keep,mem_filter,mem_Ioc,mem_sdiff,mem_Icc]
  grind

#print axioms difference
#print axioms size_difference
end SieveFusion.Prefix
