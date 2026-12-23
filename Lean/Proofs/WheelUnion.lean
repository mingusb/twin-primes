module
public import WheelBudget

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

theorem extend {s t : Finset ℕ} (hs : ok s) {p : ℕ} (hp : good p) (out : p ∉ s)
    (ht : cleanSet (insert p s) t) :
    cleanSet s t ∧ cleanSet s (t ∪ t.image (fun n => p*n)) ∧
    Disjoint t (t.image (fun n => p*n)) := by
  have small : cleanSet s t :=
    fun n hn => ⟨(ht n hn).1,fun q hq => (ht n hn).2 q (mem_insert_of_mem hq)⟩
  refine ⟨small,?_,Finset.disjoint_left.mpr ?_⟩
  · intro n hn
    rcases mem_union.mp hn with h|h
    · exact small n h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    refine ⟨(clean hp).mul_left (small i hi).1,?_⟩
    intro q hq
    have cop := (Nat.coprime_primes (hs q hq).2 hp.2).mpr
      (show q ≠ p by rintro rfl; exact out hq)
    exact fun d => (small i hi).2 q hq (cop.dvd_mul_left.mp d)
  intro i hi hj
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  exact (ht _ hi).2 p (mem_insert_self ..) (dvd_mul_right ..)

theorem push {s : Finset ℕ} (hs : ok s) {p : ℕ} (hp : good p) (out : p ∉ s)
    {a : ℝ} (h : envelope s a) :
    envelope (insert p s) (a*surcharge p) := by
  intro x hx t ht
  have p0 : 0 < (p:ℝ) := by exact_mod_cast hp.2.pos
  have c0 := cp hp
  obtain ⟨small,large,sep⟩ := extend hs hp out ht
  have comb := h x hx _ large
  have inj : Function.Injective fun n : ℕ => p*n :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hp.2.pos e
  rw [Finset.sum_union sep,sum_image inj.injOn] at comb
  refine (Finset.sum_le_sum (fun n hn =>
    split_charge hs hp out hx n (nz (small n hn).1))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add comb (add_le_add
    (mul_le_mul_of_nonneg_left (h (p*x) (by positivity) _ small) (by positivity))
    (mul_le_mul_of_nonneg_left (h ((p:ℝ)^2*x) (by positivity) _ small) (by positivity)))).trans ?_
  rw [Real.sqrt_mul p0.le,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq p0.le]
  unfold surcharge
  exact le_of_eq (by field_simp)

theorem all_primes {a : ℝ} (base : envelope ∅ a) (s : Finset ℕ) (hs : ok s) :
    envelope s (a*∏ p ∈ s, surcharge p) := by
  induction s using Finset.induction with
  | empty => simpa using base
  | @insert p s out ih =>
    have h' : ok s := fun q hq => hs q (mem_insert_of_mem hq)
    rw [prod_insert out,mul_comm (surcharge p),← mul_assoc]
    exact push h' (hs p (mem_insert_self ..)) out (ih h')

theorem single {a : ℝ} (base : envelope ∅ a) (s : Finset ℕ) (hs : ok s)
    {x : ℝ} (hx : 0 < x) :
    |res s x| ≤ (a*∏ p ∈ s, surcharge p)*√x := by
  have clean1 : cleanSet s {1} := by
    intro n hn
    rw [mem_singleton.mp hn]
    exact ⟨by decide,fun p h => (hs p h).2.not_dvd_one⟩
  simpa only [sum_singleton,ticket,Nat.cast_one,one_pow,one_mul,div_one]
    using all_primes base s hs x hx {1} clean1



end Wheel

end
end PrimeWindows.Brun.Pole.Gu
