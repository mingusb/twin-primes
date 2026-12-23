import FixedThreshold
import ProductPower

/-! Interface for interchangeable error bounds. All comparisons concern
the same set of passing rows. We can also move a bound to a stronger
list by deducting the number of rows it actually removed. -/
namespace ShiftTest.Facts.Products
open Finset Classical
noncomputable section

structure Cap (X : ℕ) (bs : List ℕ) where
  value : ℕ
  valid : (mistakes X bs).card ≤ value

variable {X : ℕ} {bs cs : List ℕ}

def Cap.direct (X : ℕ) (bs : List ℕ) : Cap X bs :=
  ⟨(passes X bs).card, by have := balance X bs; omega⟩

def Cap.merge (a b : Cap X bs) : Cap X bs :=
  ⟨min a.value b.value, le_min a.valid b.valid⟩

def Cap.batch (items : List (Cap X bs)) := items.foldl Cap.merge (Cap.direct X bs)

def Cap.floor (a : Cap X bs) : SieveKit.Floor X :=
  ⟨(passes X bs).card - a.value, by have := balance X bs; have := a.valid; omega⟩

theorem Cap.appending (items extra : List (Cap X bs)) :
    (Cap.batch items).floor.value ≤ (Cap.batch (items++extra)).floor.value := by
  have h (a : Cap X bs) : (extra.foldl Cap.merge a).value ≤ a.value := by
    induction extra generalizing a with
    | nil => exact le_rfl
    | cons b tail ih => exact (ih (a.merge b)).trans (min_le_left _ _)
  unfold batch
  rw [List.foldl_append]
  exact Nat.sub_le_sub_left (h _) _

theorem more_bases (sub : bs.toFinset ⊆ cs.toFinset) :
    passes X cs ⊆ passes X bs := by
  intro p hp
  obtain ⟨i,ns,b⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨i,ns,fun a ha =>
    b a (List.mem_toFinset.mp (sub (List.mem_toFinset.mpr ha)))⟩

def removed (X : ℕ) (bs cs : List ℕ) :=
  (passes X bs).card - (passes X cs).card

theorem accounting (h : bs.toFinset ⊆ cs.toFinset) :
    removed X bs cs + (mistakes X cs).card = (mistakes X bs).card := by
  have := balance X bs
  have := balance X cs
  have := card_le_card (more_bases (X:=X) h)
  unfold removed
  omega

def Cap.carry (a : Cap X bs) (h : bs.toFinset ⊆ cs.toFinset) : Cap X cs :=
  ⟨a.value - removed X bs cs, by have := a.valid; have := accounting (X:=X) h; omega⟩

theorem Cap.preserve (a : Cap X bs) (h : bs.toFinset ⊆ cs.toFinset) :
    (a.carry h).floor.value = a.floor.value := by
  have := a.valid
  have := accounting (X:=X) h
  have := balance X bs
  have := balance X cs
  simp only [floor,carry,removed] at *
  omega

theorem Cap.upgrade (a : Cap X bs) (b : Cap X cs) (h : bs.toFinset ⊆ cs.toFinset) :
    ((a.carry h).merge b).floor.value = max a.floor.value b.floor.value := by
  rw [← a.preserve h]
  simp only [floor,merge]
  omega

def Certificate.cap (c : Certificate X bs) (hx : 3 ≤ X) : Cap X bs :=
  ⟨c.cost,c.limit hx⟩

open Fixed in
theorem contained {k : ℕ} (A : Basis k) (full : ∀ i, A.b i ∈ bs) :
    mistakes X bs ⊆ (possible A (2*X+2)).image (fun n => n-2) := by
  intro p hp
  obtain ⟨v,non⟩ := mem_filter.mp hp
  obtain ⟨w,ns,pass⟩ := mem_filter.mp v
  obtain ⟨u,few⟩ := mem_filter.mp w
  have cap := (inside.mp (mem_filter.mp u).1).2
  obtain ⟨q,r,hq,hr,h,eq⟩ := (product_iff p).mpr ⟨few,non⟩
  have lt : q < r := h.lt_of_ne fun e => ns (by rw [← eq,e,Nat.sqrt_eq,sq])
  refine mem_image.mpr ⟨p+2,mem_filter.mpr ⟨mem_Icc.mpr (by omega),
    q,r,hq.one_lt,lt,hr,eq,period_dvd A (fun i => ?_)⟩,Nat.add_sub_cancel ..⟩
  apply lower_mod hq hr
  rw [eq]
  rcases pass (A.b i) (full i) with d|d
  · rcases (A.prime i).eq_one_or_self_of_dvd _ d with one|prime
    · omega
    exact False.elim (non (prime.symm ▸ A.prime i))
  exact d

def fixedCap {k : ℕ} (A : Fixed.Basis k) (hk : 0 < k) (full : ∀ i, A.b i ∈ bs)
    {j : ℕ} (hj : 0 < j) (cover : 2*X+2 ≤ (2^j)^(2*k+2)) : Cap X bs where
  value := Fixed.totalCost A * (2^j)^(k+2) / j
  valid := by
    rw [Nat.le_div_iff_mul_le hj,mul_comm]
    have h := (card_le_card (contained (X:=X) A full)).trans card_image_le
    exact (Nat.mul_le_mul_left _ h).trans (Fixed.power_bound A hk hj cover)

theorem from_caps
    (h : ∀ B : ℕ, ∃ X > B, ∃ bs : List ℕ, ∃ a : Cap X bs,
      a.value < (passes X bs).card) : PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro B
  obtain ⟨X,g,bs,a,low⟩ := h B
  exact ⟨X,g,TwinClosure.from_method a.floor (Nat.sub_pos_of_lt low)⟩

#print axioms Cap.upgrade
#print axioms fixedCap
#print axioms from_caps
end
end ShiftTest.Facts.Products
