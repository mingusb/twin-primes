module
public import ForecastScale

@[expose] public section


/-! A finite adapter for the switched sum T₃ of Li and Liu. Every
excluded start has a smaller prime factor r. Remove a short initial
segment and the final two positions before charging r to a sieve row.
This keeps the upper endpoint r² ≤ x exactly as printed. -/
namespace PrimeWindows.Benchmark
open Finset FactorRange Classical
noncomputable section

def starts (x r : ℕ) := (Icc 1 x).filter fun p =>
  p.Prime ∧ r ∣ p+2 ∧ ∀ q : ℕ, q.Prime → q ∣ p+2 → r ≤ q

def divisorsIn (u v x m : ℕ) := (Icc 1 x).filter fun r =>
  r.Prime ∧ m^u ≤ r^(u+v) ∧ r^2 ≤ x

def switched (u v x m : ℕ) :=
  ∑ r ∈ divisorsIn u v x m, (starts x r).card

private theorem choose_order {n : ℕ} (composite : ¬n.Prime)
    (h : ∃ r q, (r = 1 ∨ Nat.Prime r) ∧ Nat.Prime q ∧ r*q = n) :
    ∃ r q, Nat.Prime r ∧ Nat.Prime q ∧ r ≤ q ∧ r*q = n := by
  obtain ⟨r,q,h,hq,e⟩ := h
  rcases h with one|hr
  · rw [one,one_mul] at e
    exact (composite (e ▸ hq)).elim
  rcases le_total r q with lt|lt
  · exact ⟨r,q,hr,hq,lt,e⟩
  exact ⟨q,r,hq,hr,lt,(mul_comm _ _).trans e⟩

theorem found_row {p x u v m : ℕ} (start : p ∈ chenSet x) (lost : p ∉ pool u v x)
    (large : m ≤ p+2) (trim : p+2 ≤ x) :
    ∃ r ∈ divisorsIn u v x m, p ∈ starts x r := by
  obtain ⟨w,hp,h⟩ := mem_filter.mp start
  have no : ¬(p+2).Prime := by
    intro q
    apply lost
    exact mem_filter.mpr ⟨w,hp,1,p+2,Or.inl rfl,q,one_mul _,by
      rw [one_pow]; exact Nat.one_le_pow _ _ q.pos⟩
  obtain ⟨r,q,hr,hq,order,e⟩ := choose_order no h
  have fail : q^u < r^v :=
    lt_of_not_ge (fun g => lost (mem_filter.mpr ⟨w,hp,r,q,Or.inr hr,hq,e,g⟩))
  have lo : m^u ≤ r^(u+v) := by
    apply (Nat.pow_le_pow_left large u).trans
    rw [← e,mul_pow,pow_add]
    exact Nat.mul_le_mul_left _ fail.le
  have hi : r^2 ≤ x := by
    rw [sq]
    exact (Nat.mul_le_mul_left _ order).trans (e.le.trans trim)
  have mx := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) r).trans hi
  refine ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.pos,mx⟩,hr,lo,hi⟩,?_⟩
  refine mem_filter.mpr ⟨w,hp,⟨q,e.symm⟩,?_⟩
  intro s hs dv
  rw [← e] at dv
  rcases hs.dvd_mul.mp dv with a|b
  · exact ((Nat.prime_dvd_prime_iff_eq hs hr).mp a).symm.le
  exact order.trans ((Nat.prime_dvd_prime_iff_eq hs hq).mp b).symm.le

theorem band_charge (u v x m : ℕ) :
    (chenSet x \ pool u v x).card ≤ m+2+switched u v x m := by
  have cover : chenSet x \ pool u v x ⊆
      range m ∪ Ioc (x-2) x ∪ (divisorsIn u v x m).biUnion (starts x) := by
    intro p h
    obtain ⟨w,miss⟩ := mem_sdiff.mp h
    have a := mem_Icc.mp (mem_filter.mp w).1
    by_cases small : p < m
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr small))
    by_cases high : x-2 < p
    · exact mem_union_left _ (mem_union_right _ (mem_Ioc.mpr ⟨high,a.2⟩))
    exact mem_union_right _ (mem_biUnion.mpr (found_row w miss (by omega) (by omega)))
  apply ((card_le_card cover).trans (card_union_le _ _)).trans
  refine Nat.add_le_add ((card_union_le _ _).trans ?_) card_biUnion_le
  rw [card_range,Nat.card_Ioc]
  omega

theorem after_sieve (u v x m : ℕ) :
    chenCount x ≤ ((pool u v x).card:ℝ) + ((m:ℝ)+2+switched u v x m) := by
  have h := band_charge u v x m
  have j : (chenSet x).card ≤ (pool u v x).card + (m+2+switched u v x m) := by
    have cnt := le_card_sdiff (pool u v x) (chenSet x)
    exact Nat.sub_le_iff_le_add'.mp (cnt.trans h)
  unfold chenCount
  exact_mod_cast j

#print axioms found_row
#print axioms band_charge
#print axioms after_sieve
end
end PrimeWindows.Benchmark
