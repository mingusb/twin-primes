module
public import GapJoint

@[expose] public section


/-! Reserve the cost of all obligatory labels outside an exempt set.
Only actual consecutive pairs have to be paid for. The charge on the
selected class can be signed. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

open Multi SieveKit ShiftTransfer ShiftTest Benchmark

def payout (s : Finset ℕ) (f : ℕ → ℝ) (z : Event) : ℝ :=
  if z.2 = 156 ∧ z.1 ∈ s then f z.1 else 0

theorem payout_sum {s : Finset ℕ} {x D : ℕ} (high : 156 ≤ D)
    (sub : s ⊆ band x) (f : ℕ → ℝ) :
    ∑ z ∈ events x (Icc 156 D), payout s f z = charge s f := by
  rw [events,sum_filter,sum_product]
  calc
    _ = ∑ n ∈ band x, if n ∈ s then f n * toll n else 0 := by
      apply sum_congr rfl
      intro n _
      rw [sum_eq_single_of_mem 156 (mem_Icc.mpr ⟨le_rfl,high⟩)]
      · by_cases a : n ∈ s <;> by_cases b : Consecutive n (n+156) <;>
          simp [payout,realGap,toll,a,b]
      intro d _ ne
      simp [payout,ne]
    _ = charge s f := by
      rw [←sum_filter]
      have same : (band x).filter (· ∈ s) = s := by
        ext n
        exact mem_filter.trans (and_iff_right_of_imp (fun hn => sub hn))
      rw [same]
      rfl

def reserve (p : ℕ) (A : Finset Label) (c : ℝ) (z : Event) : ℝ :=
  if label p z ∈ A then 0 else c

theorem reserved {x p D m : ℕ} (A : Finset Label) {c : ℝ} (pos : 0 ≤ c)
    (enough : demand p D ≤ ((inWindow m x D).image (label p)).card) :
    ((demand p D-A.card:ℕ):ℝ)*c ≤ ∑ z ∈ events x (Icc 156 D), reserve p A c z := by
  let L := (inWindow m x D).image (label p)
  let S := (events x (Icc 156 D)).filter fun z => label p z ∉ A
  have sub : L \ A ⊆ S.image (label p) := by
    intro u mu
    obtain ⟨h,miss⟩ := mem_sdiff.mp mu
    obtain ⟨z,mz,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨(mem_filter.mp mz).1,miss⟩,rfl⟩
  have size : demand p D - A.card ≤ S.card := by
    have l := (card_le_card sub).trans card_image_le
    have k : L.card ≤ (L \ A).card + A.card := by
      have t : L ⊆ (L \ A) ∪ A := by
        intro u h
        by_cases b : u ∈ A
        · exact mem_union.mpr (.inr b)
        exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨h,b⟩))
      exact (card_le_card t).trans (card_union_le ..)
    change demand p D ≤ L.card at enough
    omega
  have same : (∑ z ∈ events x (Icc 156 D), reserve p A c z) = ∑ _z ∈ S, c := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases h : label p z ∈ A <;> simp [reserve,h]
  rw [same,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) pos

theorem joint_cost {s : Finset ℕ} {x p D m : ℕ} (high : 156 ≤ D)
    (sub : s ⊆ band x) (f : ℕ → ℝ) (A : Finset Label) {c : ℝ} (pos : 0 ≤ c)
    (enough : demand p D ≤ ((inWindow m x D).image (label p)).card)
    (B : Allowance x (Icc 156 D)) (ts : List Screen) (large : 3 ≤ x)
    (price : ∀ n ∈ band x, ∀ d ∈ Icc 156 D, allowed ts n → allowed ts (n+d) →
      payout s f (n,d) + reserve p A c (n,d) ≤ B.price (n,d)) :
    charge s f + ((demand p D-A.card:ℕ):ℝ)*c ≤ B.limit := by
  have h := Multi.cover (fun z => payout s f z + reserve p A c z) B ts large price
  rw [sum_add_distrib,payout_sum high sub] at h
  exact le_trans (add_le_add le_rfl (reserved A pos enough)) h

#print axioms joint_cost
#print axioms payout_sum
#print axioms reserved


end
end PrimeWindows.Gap.Progression
