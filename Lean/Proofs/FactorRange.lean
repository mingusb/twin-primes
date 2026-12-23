module
public import SquareRootMenu

@[expose] public section


/-! Li and Liu, arXiv:2606.05224v2, (1.10) and Theorem 1.2.
We parameterize the small-factor condition by u/v. Only the definition
of the population is used here. Their distribution theorem is not assumed. -/
namespace FactorRange
open ShiftTest.Facts ShiftTransfer.Menu Finset Classical
noncomputable section

def row (u v p : ℕ) : Prop :=
  p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r*q = p+2 ∧ r^v ≤ q^u

def pool (u v X : ℕ) := (Icc 1 X).filter (row u v)
def survivors (u v X : ℕ) (bs : List ℕ) :=
  (pool u v X).filter (fun p => passesList bs (p+2))
def twins (X : ℕ) := (Icc 1 X).filter fun p => p.Prime ∧ (p+2).Prime

theorem genuine (u v X : ℕ) (bs : List ℕ) : twins X ⊆ survivors u v X bs := by
  intro p hp
  obtain ⟨w,a,b⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨w,a,1,p+2,Or.inl rfl,b,one_mul _,?_⟩,
    prime_passes b bs⟩
  rw [one_pow]
  exact Nat.one_le_pow _ _ b.pos

theorem smaller {u v r q n : ℕ} (eq : r*q = n) (sep : r^v ≤ q^u) :
    r^(u+v) ≤ n^u := by
  rw [pow_add,← eq,mul_pow]
  exact Nat.mul_le_mul_left _ sep

def root (u v X : ℕ) :=
  Nat.findGreatest (fun r => r^(u+v) ≤ (X+2)^u) ((X+2)^u)

theorem root_le {u v X : ℕ} (pos : 0 < u+v) :
    (root u v X)^(u+v) ≤ (X+2)^u := by
  have yes : (0:ℕ)^(u+v) ≤ (X+2)^u := by rw [zero_pow pos.ne']; omega
  exact Nat.findGreatest_spec (P:=fun r => r^(u+v) ≤ (X+2)^u) (Nat.zero_le _) yes

theorem root_ge {u v X r : ℕ} (pos : 0 < u+v) (proof : r^(u+v) ≤ (X+2)^u) :
    r ≤ root u v X :=
  Nat.le_findGreatest ((Nat.le_self_pow pos.ne' r).trans proof) proof

theorem cover {u v X : ℕ} (lt : u < v) (L B : ℕ) (bs : List ℕ) :
    survivors u v X bs ⊆ twins X ∪
      (Icc 1 ((2^L)^2) ∪ outer (X+2) (root u v X) L B bs).image (fun n => n-2) := by
  intro p hp
  obtain ⟨i,pa⟩ := mem_filter.mp hp
  obtain ⟨w,a,r,q,hr,hq,e,s⟩ := mem_filter.mp i
  rcases hr with rfl|hr
  · rw [one_mul] at e
    exact mem_union_left _ (mem_filter.mpr ⟨w,a,e ▸ hq⟩)
  have lim : p+2 ≤ X+2 := Nat.add_le_add_right (mem_Icc.mp w).2 _
  have lo : r^v < q^v := s.trans_lt (Nat.pow_lt_pow_right hq.one_lt lt)
  have l := (Nat.pow_lt_pow_iff_left (by omega : v ≠ 0)).mp lo
  have small := root_ge (by omega : 0 < u+v)
    ((smaller e s).trans (Nat.pow_le_pow_left lim u))
  refine mem_union_right _ (mem_image.mpr ⟨p+2,?_,Nat.add_sub_cancel ..⟩)
  rcases lt_or_ge q (2^L) with t|t
  · exact mem_union_left _ (mem_Icc.mpr ⟨by omega,e.symm.le.trans
      (by rw [sq]; exact Nat.mul_le_mul (l.trans t).le t.le)⟩)
  exact mem_union_right _ (capture lim hr hq e t small pa B)

theorem excess {u v X : ℕ} (lt : u < v) (L B : ℕ) (bs : List ℕ) :
    (survivors u v X bs).card - (twins X).card ≤
      (2^L)^2 + (outer (X+2) (root u v X) L B bs).card := by
  apply Nat.sub_le_iff_le_add'.mpr
  apply ((card_le_card (cover (X:=X) lt L B bs)).trans (card_union_le _ _)).trans
  refine Nat.add_le_add_left (card_image_le.trans ((card_union_le _ _).trans ?_)) _
  rw [Nat.card_Icc,Nat.add_sub_cancel]

#print axioms root_le
#print axioms excess
end
end FactorRange
