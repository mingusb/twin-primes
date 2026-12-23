import GapPresieve
import GapSix

/-! Remove any restriction on the diameter of a pattern. Every prime
between two hits occurs at a marked offset, so the first prime after
the left hit is another mark. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

theorem two_hits {H : Finset ℕ} {n : ℕ} (many : 1 < (hits H n).card) :
    ∃ i ∈ H, ∃ j ∈ H, i < j ∧ (n+i).Prime ∧ (n+j).Prime := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
  obtain ⟨mi,pi⟩ := mem_filter.mp hi
  obtain ⟨mj,pj⟩ := mem_filter.mp hj
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨i,mi,j,mj,l,pi,pj⟩
  exact ⟨j,mj,i,mi,l,pj,pi⟩

theorem select_filled (src : LocalScores) {H : Finset ℕ} {D m : ℕ}
    (card : H.card = 34) (adm : Admissible H) (fits : ∀ h ∈ H, h ≤ D) (hm : 0 < m) :
    ∃ x₀, ∀ x ≥ x₀, ∃ n, interval m x n ∧ Filled H D n ∧
      tagPrime D D < n ∧ 1 < (hits H n).card := by
  have all (t : ℕ) : ∃ c, tagPrime D D ≤ t →
      eligible H t c ∧ ∀ n, n ≡ c [MOD wheel t] → Filled H D n := by
    by_cases h : tagPrime D D ≤ t
    · obtain ⟨c,hc⟩ := simultaneous_tags adm fits t h
      exact ⟨c, fun _ => hc⟩
    exact ⟨0, fun e => (h e).elim⟩
  choose f hf using all
  obtain ⟨k,b⟩ := src H card adm m hm (tagPrime D D) f (fun t h => (hf t h).1)
  refine ⟨max k (tagPrime D D),fun x hx => ?_⟩
  obtain ⟨t,l,⟨z⟩⟩ := b x (by omega)
  obtain ⟨n,hn,many⟩ := z.multiple
  obtain ⟨win,res⟩ := z.keep n hn
  exact ⟨n,win,(hf t l).2 n res,lt_of_le_of_lt (by omega) win.1,many⟩

theorem LocalScores.dhl (src : LocalScores) : DHL 34 := by
  intro H card adm b
  have fits (h) (m : h ∈ H) : h ≤ H.sup id := le_sup (f := id) m
  obtain ⟨k,hk⟩ := select_filled src card adm fits (by decide : 0 < 1)
  obtain ⟨n,win,_,_,many⟩ := hk (max k b) (le_max_left ..)
  exact ⟨n,(le_max_right ..).trans_lt win.1,two_hits many⟩

theorem tagged_pair (src : LocalScores) {H : Finset ℕ} {D m : ℕ}
    (card : H.card = 34) (adm : Admissible H) (fits : ∀ h ∈ H, h ≤ D) (hm : 0 < m) :
    ∃ x₀, ∀ x ≥ x₀, ∃ n, interval m x n ∧
      ∃ i ∈ H, ∃ j ∈ H, i < j ∧ Consecutive (n+i) (n+j) := by
  obtain ⟨k,hk⟩ := select_filled src card adm fits hm
  refine ⟨k,fun x hx => ?_⟩
  obtain ⟨n,win,f,big,many⟩ := hk x hx
  obtain ⟨i,mi,j,mj,lt,p,q⟩ := two_hits many
  obtain ⟨r,rj,g⟩ := shorten p q (by omega)
  have a := g.2.2.1
  have h := fits j mj
  have pos : n+(r-n) = r := by omega
  have inside := f.inside big (by omega : r-n ≤ D) (pos.symm ▸ g.2.1 : Nat.Prime (n+(r-n)))
  exact ⟨n,win,i,mi,r-n,inside,by omega,by rwa [pos]⟩

theorem recurring_difference (src : LocalScores) (no : ¬RecursWithin 154)
    {H : Finset ℕ} {D : ℕ} (card : H.card = 34) (adm : Admissible H)
    (fits : ∀ h ∈ H, h ≤ D) :
    ∃ i ∈ H, ∃ j ∈ H, 156 ≤ j-i ∧ j-i ∈ spectrum D := by
  obtain ⟨a,ha⟩ := recurrence_cutoff (Icc 156 D)
  obtain ⟨b,hb⟩ := separation no
  obtain ⟨k,hk⟩ := tagged_pair src card adm fits (by decide : 0 < 1)
  obtain ⟨n,win,i,mi,j,mj,lt,g⟩ := hk (k+a+b) (by omega)
  have w := win.1
  have low := hb _ _ (by omega) g.2.2.1 g.1 g.2.1
  have high := fits j mj
  have inside : n+j-(n+i) ∈ Icc 156 D := mem_Icc.mpr ⟨low,by omega⟩
  have m : n+j-(n+i) ∈ spectrum D := mem_filter.mpr ⟨inside,ha _ _ (by omega) g inside⟩
  exact ⟨i,mi,j,mj,by omega,by rwa [show j-i = n+j-(n+i) by omega]⟩

#print axioms LocalScores.dhl
#print axioms tagged_pair
#print axioms recurring_difference


end
end PrimeWindows.Gap.Progression
