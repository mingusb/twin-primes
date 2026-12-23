module
public import FixedThreshold
public import ProductPower

@[expose] public section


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



end
end ShiftTest.Facts.Products
