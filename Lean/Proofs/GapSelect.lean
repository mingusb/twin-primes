module
public import GapOmit

@[expose] public section


/-! Sound inference rules. Each conclusion works for every input
of at least the given size, regardless of its diameter. -/
namespace PrimeWindows.Gap.Extract
open Finset

def Wins (k : ℕ) (P : Finset ℕ) (m : ℕ) :=
  ∀ S : Finset ℕ, m ≤ S.card →
    ∃ H ⊆ S, H.card = k ∧ ∀ p ∈ P, misses H p

theorem misses.sub {S H : Finset ℕ} {p : ℕ} (hp : misses S p) (h : H ⊆ S) : misses H p := by
  obtain ⟨r,l,e⟩ := hp
  exact ⟨r,l,fun x hx => e x (h hx)⟩

theorem done (k : ℕ) : Wins k ∅ k := by
  intro S h
  obtain ⟨H,a,b⟩ := exists_subset_card_eq h
  exact ⟨H,a,b,by simp⟩

theorem step {k m p n : ℕ} {P : Finset ℕ} (hp : 0 < p)
    (size : n + m / p ≤ m) (next : Wins k (P.erase p) n) : Wins k P m := by
  intro S hm
  obtain ⟨T,sub,ht⟩ := exists_subset_card_eq hm
  obtain ⟨r,hr,c⟩ := one T hp
  have b := card_sdiff_add_card_eq_card (show slice T p r ⊆ T from filter_subset ..)
  rw [ht] at c b
  obtain ⟨H,l,d,u⟩ := next (T \ slice T p r) (by omega)
  refine ⟨H,l.trans (sdiff_subset.trans sub),d,fun q hq => ?_⟩
  by_cases e : q = p
  · subst q
    refine ⟨r,hr,fun x hx eq => ?_⟩
    exact (mem_sdiff.mp (l hx)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (l hx)).1,eq⟩)
  exact u q (mem_erase.mpr ⟨e,hq⟩)

def Choice (k : ℕ) (P : Finset ℕ) (m p q : ℕ) :=
  Wins k ((P.erase p).erase q) (m+1-(m/p+m/q))

theorem joint {k m : ℕ} {P U : Finset ℕ}
    (pos : ∀ p ∈ U, 0 < p) (two : 2 ≤ U.card) (big : m < ∑ p ∈ U, mass m p)
    (next : ∀ p ∈ U, ∀ q ∈ U, p < q → Choice k P m p q) :
    Wins k P m := by
  intro S hm
  obtain ⟨T,sub,ht⟩ := exists_subset_card_eq hm
  obtain ⟨p,hp,q,hq,ne,V,s,a,b,t⟩ := clash T U pos two (by rwa [ht])
  rw [ht] at t
  have nx : Choice k P m p q := by
    rcases ne.lt_or_gt with e|e
    · exact next p hp q hq e
    unfold Choice
    rw [erase_right_comm,add_comm (m/p)]
    exact next q hq p hp e
  obtain ⟨H,l,d,u⟩ := nx V (by omega)
  refine ⟨H,l.trans (s.trans sub),d,fun r hr => ?_⟩
  by_cases ep : r = p
  · exact ep.symm ▸ a.sub l
  by_cases eq : r = q
  · exact eq.symm ▸ b.sub l
  exact u r (mem_erase.mpr ⟨eq,mem_erase.mpr ⟨ep,hr⟩⟩)

theorem finish {k n : ℕ} {P : Finset ℕ} (w : Wins k P n)
    (all : ∀ p ∈ range (k+1), Nat.Prime p → p ∈ P) (S : Finset ℕ) (hs : n ≤ S.card) :
    ∃ H ⊆ S, H.card = k ∧ Admissible H := by
  obtain ⟨H,h,c,v⟩ := w S hs
  refine ⟨H,h,c,fun p hp => ?_⟩
  by_cases l : p ≤ k
  · exact v p (all p (mem_range.mpr (by omega)) hp)
  exact misses_large (by omega)

end PrimeWindows.Gap.Extract
