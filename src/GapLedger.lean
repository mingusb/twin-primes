import GapJointCost
import GapExactScope

/-! Counts from any two compatible sources can be combined. Keep
the best certified count when two estimates compete for the same
label. Distinct labels each cost a separate start. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace Ledger
open Multi SieveKit ShiftTransfer ShiftTest Benchmark

theorem from_marks {M : Finset ℕ} {m x p D : ℕ} (pos : 0 < m) (high : 156 ≤ D)
    (all : M ⊆ (starts m x).image (fun n => n%p)) :
    (M).disjSum ((seen m x D).erase 156) ⊆
      (inWindow m x D).image (label p) := by
  intro u hu
  rcases mem_disjSum.mp hu with ⟨a,ma,rfl⟩|⟨d,md,rfl⟩
  · obtain ⟨n,hn,eq⟩ := mem_image.mp (all ma)
    obtain ⟨l,w,g⟩ := mem_filter.mp hn
    exact mem_image.mpr ⟨(n,156),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨l,mem_Icc.mpr ⟨le_rfl,high⟩⟩,g⟩,w⟩,by simp [label,eq]⟩
  obtain ⟨ne,h⟩ := mem_erase.mp md
  obtain ⟨r,n,w,g⟩ := mem_filter.mp h
  have lo := w.1
  have hi := (Nat.le_mul_of_pos_left _ pos).trans_lt w.2
  have nb : n ∈ band x := mem_Ioc.mpr ⟨lo,by omega⟩
  exact mem_image.mpr ⟨(n,d),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨nb,r⟩,g⟩,w⟩,by simp [label,ne]⟩

def Sizes (m D c : ℕ) : Prop := ∃ k, ∀ x ≥ k, c ≤ (seen m x D).card
def Classes (m p c : ℕ) : Prop :=
  ∃ k, ∀ x ≥ k, c ≤ ((starts m x).image (fun n => n%p)).card
def Labels (m p D c : ℕ) : Prop :=
  ∃ k, ∀ x ≥ k, c ≤ ((inWindow m x D).image (label p)).card

theorem combine {m p D r s : ℕ} (pos : 0 < m) (le : 156 ≤ D)
    (cls : Classes m p r) (width : Sizes m D s) : Labels m p D (r+s-1) := by
  obtain ⟨a,ha⟩ := cls
  obtain ⟨b,hb⟩ := width
  refine ⟨max a b,fun x hx => ?_⟩
  have sub := from_marks (p := p) (x := x) pos le (Subset.refl _)
  have count := card_le_card sub
  rw [card_disjSum] at count
  have loss := card_le_card (show seen m x D ⊆ insert 156 ((seen m x D).erase 156) by
    intro z h
    by_cases hz : z = 156
    · exact mem_insert.mpr (.inl hz)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hz,h⟩)))
  have drop := loss.trans (card_insert_le ..)
  have many := hb x (by omega)
  have h := ha x (by omega)
  omega


theorem mark_mono {m p D r s : ℕ} (f : Labels m p D r) (g : Labels m p D s) :
    Labels m p D (max r s) := by
  obtain ⟨a,ha⟩ := f
  obtain ⟨b,hb⟩ := g
  exact ⟨max a b,fun x hx => max_le (ha x (by omega)) (hb x (by omega))⟩

theorem starts {m p D c : ℕ} (h : Labels m p D c) :
    ∃ k, ∀ x ≥ k, c ≤ (inWindow m x D).card := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun x hx => (hk x hx).trans card_image_le⟩

theorem reserved {x p D m N : ℕ} (A : Finset Label) {c : ℝ} (pos : 0 ≤ c)
    (enough : N ≤ ((inWindow m x D).image (label p)).card) :
    ((N-A.card:ℕ):ℝ)*c ≤ ∑ z ∈ events x (Icc 156 D), reserve p A c z := by
  let L := (inWindow m x D).image (label p)
  let S := (events x (Icc 156 D)).filter fun z => label p z ∉ A
  have sub : L \ A ⊆ S.image (label p) := by
    intro u mu
    obtain ⟨h,miss⟩ := mem_sdiff.mp mu
    obtain ⟨z,mz,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨(mem_filter.mp mz).1,miss⟩,rfl⟩
  have size : N - A.card ≤ S.card := by
    have l := (card_le_card sub).trans card_image_le
    have k : L.card ≤ (L \ A).card + A.card := by
      have t : L ⊆ (L \ A) ∪ A := by
        intro u h
        by_cases b : u ∈ A
        · exact mem_union.mpr (.inr b)
        exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨h,b⟩))
      exact (card_le_card t).trans (card_union_le ..)
    change N ≤ L.card at enough
    omega
  have same : (∑ z ∈ events x (Icc 156 D), reserve p A c z) = ∑ _z ∈ S, c := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases h : label p z ∈ A <;> simp [reserve,h]
  rw [same,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) pos

theorem joint_cost {s : Finset ℕ} {x p D m N : ℕ} (high : 156 ≤ D)
    (sub : s ⊆ band x) (f : ℕ → ℝ) (A : Finset Label) {c : ℝ} (pos : 0 ≤ c)
    (enough : N ≤ ((inWindow m x D).image (label p)).card)
    (B : Allowance x (Icc 156 D)) (ts : List Screen) (large : 3 ≤ x)
    (price : ∀ n ∈ band x, ∀ d ∈ Icc 156 D, allowed ts n → allowed ts (n+d) →
      payout s f (n,d) + reserve p A c (n,d) ≤ B.price (n,d)) :
    charge s f + ((N-A.card:ℕ):ℝ)*c ≤ B.limit := by
  have h := Multi.cover (fun z => payout s f z + reserve p A c z) B ts large price
  rw [sum_add_distrib,payout_sum high sub] at h
  exact le_trans (add_le_add le_rfl (reserved A pos enough)) h


theorem by_one_class {s : Finset ℕ} {x p D m a N : ℕ} {f : ℕ → ℝ}
    (le : 156 ≤ D) (sub : s ⊆ band x) (modulo : ∀ n ∈ s, n%p = a)
    {M : ℝ} (nn : 0 ≤ M) (cap : ∀ n ∈ s, f n ≤ M)
    (enough : N ≤ ((inWindow m x D).image (label p)).card)
    (large : 3 ≤ x) (v : Table x) (top : Bounds ((near D x).card:ℝ)) :
    charge s f ≤ M * (top.hi - v.twins.lo - ((N-1:ℕ):ℝ)) := by
  let B := byStarts (x:=x) (ds:=Icc 156 D) (D:=D)
    (fun _ h => (show 2 < 156 by decide).trans_le (mem_Icc.mp h).1)
    (fun _ h => (mem_Icc.mp h).2) (by omega) v top nn
  let A : Finset Label := {.inl a}
  have price (n : ℕ) (_ : n ∈ band x) (d : ℕ) (_ : d ∈ Icc 156 D)
      (_ : allowed [] n) (_ : allowed [] (n+d)) :
      payout s f (n,d) + reserve p A M (n,d) ≤ B.price (n,d) := by
    change payout s f (n,d) + reserve p A M (n,d) ≤ M
    unfold payout reserve
    split
    · rename_i yes
      change d = 156 ∧ n ∈ s at yes
      simpa [A,label,yes.1,modulo n yes.2] using cap n yes.2
    rw [zero_add]
    split
    · exact nn
    exact le_rfl
  have cost := joint_cost le sub f A nn enough B [] large price
  have one : A.card = 1 := card_singleton _
  rw [one] at cost
  change charge s f + _ ≤ M * (top.hi - v.twins.lo) at cost
  rw [mul_sub]
  linarith only [cost]


#print axioms combine
#print axioms joint_cost
#print axioms by_one_class
end Ledger

end
end PrimeWindows.Gap.Progression
