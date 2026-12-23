import GapFour
import GapLocalScore

/-! An alternative to a gap of at most 154: the starts of exact
consecutive gaps of 156 must occupy every eligible residue mod p in
every sufficiently late relative interval. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

theorem endpoints {H : Finset ℕ} (fit : Fit H) {b n : ℕ}
    (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p)
    (late : b < n) (two : 1 < (hits H n).card) : Consecutive n (n+156) := by
  have forward : ∀ i ∈ hits H n, ∀ j ∈ hits H n, i < j → Consecutive n (n+156) := by
    intro i hi j hj lt
    obtain ⟨_,u⟩ := mem_filter.mp hi
    obtain ⟨mj,v⟩ := mem_filter.mp hj
    have high := (fit.2.2 j mj).1
    have len := apart (n+i) (n+j) (by omega) (by omega) u v
    have eq : i = 0 := by omega
    have et : j = 156 := by omega
    subst i j
    change n.Prime at u
    refine ⟨u,v,by omega,fun r a z pr => ?_⟩
    have jump := apart n r late a u pr
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp two
  rcases lt_or_gt_of_ne ne with h|h
  · exact forward i hi j hj h
  exact forward j hj i hi h

def Frequent (m p a : ℕ) : Prop :=
  ∃ k, ∀ x ≥ k, ∃ n, interval m x n ∧ n ≡ a [MOD p] ∧ Consecutive n (n+156)

theorem every_class (src : LocalScores) (no : ¬ RecursWithin 154)
    {p a m : ℕ} (hp : p.Prime) (big : 73 ≤ p)
    (lo : ¬p ∣ a) (hi : ¬p ∣ a+156) (hm : 0 < m) : Frequent m p a := by
  obtain ⟨b,hb⟩ := separation no
  obtain ⟨H,f,g⟩ := cover hp big lo hi
  obtain ⟨k,hk⟩ := select src f.1 f.2.1 hp g hm
  refine ⟨max b k, fun x hx => ?_⟩
  obtain ⟨_,_,z,res⟩ := hk x (by omega)
  obtain ⟨n,hn,h⟩ := z.multiple
  have small := (z.keep n hn).1
  exact ⟨n,small,res n hn,endpoints f hb ((le_max_left b k).trans hx |>.trans_lt small.1) h⟩

theorem missing_class (src : LocalScores)
    {p a m : ℕ} (hp : p.Prime) (big : 73 ≤ p)
    (lo : ¬p ∣ a) (hi : ¬p ∣ a+156) (hm : 0 < m)
    (rare : ∀ k, ∃ x ≥ k, ∀ n, interval m x n → n ≡ a [MOD p] →
      ¬ Consecutive n (n+156)) : RecursWithin 154 := by
  by_contra no
  obtain ⟨k,h⟩ := every_class src no hp big lo hi hm
  obtain ⟨x,hx,none⟩ := rare k
  obtain ⟨n,hn,a',g⟩ := h x hx
  exact none n hn a' g

#print axioms endpoints
#print axioms every_class
#print axioms missing_class

end
end PrimeWindows.Gap.Progression
