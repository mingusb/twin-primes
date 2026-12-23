import SiftBound

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

def leastFactor (p : ℕ) := ((p+2).minFac:ℝ)
def penalty (X p : ℕ) : ℝ :=
  if leastFactor p ≤ edge X 0.1 then 0 else if leastFactor p ≤ edge X H then 1/2 else 1

theorem keeps {X p : ℕ} (x : 2 ≤ X) (m : p ∈ primes X) :
    rough X p ↔ edge X 0.1 < leastFactor p := by
  have q := Nat.minFac_prime (n:=p+2) (by omega)
  have e := Nat.minFac_dvd (p+2)
  have a := (mem_Ioc.mp (mem_filter.mp m).1).1
  have n : (p+2).minFac ≠ 2 := by
    intro h
    rw [h] at e
    exact Nat.not_even_iff_odd.mpr (((mem_filter.mp m).2.odd_of_ne_two (by omega)).add_even
      (by decide)) (even_iff_two_dvd.mpr e)
  constructor
  · intro t
    apply lt_of_not_ge
    intro h
    have b : (p+2).minFac ∈ base X := (Barrier.head_iff (ep X 0.1).le).mpr
      ⟨by have := q.two_le;omega,h,q⟩
    exact q.ne_one ((Nat.Coprime.of_dvd_left (dvd_prod_of_mem (fun r => r) b) t).eq_one_of_dvd e)
  intro v
  rw [rough,modulus,Nat.coprime_prod_left_iff]
  intro r i
  obtain ⟨_,u,t⟩ := (Barrier.head_iff (ep X 0.1).le).mp i
  exact t.coprime_iff_not_dvd.mpr fun l => v.not_ge
    ((Nat.cast_le.mpr (Nat.minFac_le_of_dvd t.two_le l)).trans u)

theorem pays_half {X p : ℕ} (x : 2≤X) (m : p ∈ primes X) (u : rough X p) :
    hit X p ↔ leastFactor p ≤ edge X H := by
  constructor
  · rintro ⟨r,i,t⟩
    obtain ⟨a,_,h⟩ := band_mem.mp i
    exact (Nat.cast_le.mpr (Nat.minFac_le_of_dvd a.two_le t)).trans ((Triple.log_le a.pos).mp h)
  intro e
  have q := Nat.minFac_prime (n:=p+2) (by omega)
  exact ⟨_,band_mem.mpr ⟨q,(lt_log q.pos).mpr ((keeps x m).mp u),
    (Triple.log_le q.pos).mpr e⟩,Nat.minFac_dvd _⟩

theorem formula {X : ℕ} (x : 2≤X) :
    tax X = ∑ p ∈ semis X, penalty X p := by
  rw [←live_cost,live,sum_filter]
  apply sum_congr rfl
  intro p h
  have a : p ∈ primes X := (mem_filter.mp h).1
  rw [penalty]
  by_cases r : rough X p
  · rw [if_pos r,if_neg ((keeps x a).mp r).not_ge,weight]
    simp only [pays_half x a r]
  rw [if_neg r,if_pos (not_lt.mp ((keeps x a).not.mp r))]

theorem weighted :
    ∀ᶠ X : ℕ in atTop, 0.343248*forecast X - (∑ p ∈ semis X, penalty X p) ≤ (Soft.twins X).card := by
  filter_upwards [real_bound,eventually_ge_atTop 2] with X h x
  rwa [←formula x]

#print axioms keeps
#print axioms pays_half
#print axioms formula
#print axioms weighted
end
end GapTwo.Sift
