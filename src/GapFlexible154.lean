import GapAssembly

/-! Link a variable surplus to the arithmetic counting argument. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section


namespace Ledger
open Multi SieveKit ShiftTransfer ShiftTest Benchmark

theorem general154 {P W r : ℝ} (small : r ≤ 1) (posr : 0 ≤ r) (margin : (1+r)*W < P)
    (supply : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (s : Finset ℕ) (w t : ℕ → ℝ),
      (∀ n ∈ s, k < n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧ (∀ n ∈ s, t n ≤ w n) ∧
      (∑ n ∈ s, w n) ≤ W+ε ∧ P-ε ≤ score s t ∧
      charge s (fun n => 2*t n-w n)-credit s w ≤ r * ∑ n ∈ s, w n) :
    RecursWithin 154 := by
  intro k
  let ε := (P-(1+r)*W)/4
  have ep : 0 < ε := div_pos (sub_pos.mpr margin) (by norm_num)
  obtain ⟨s,w,t,hs,hw,ht,q,h,g⟩ := supply k ε ep
  have a := mul_le_mul_of_nonneg_left q posr
  have b := mul_le_mul_of_nonneg_right small ep.le
  have div : 4*ε = P-(1+r)*W := by unfold ε; ring
  apply floor_close t hs
  apply lt_of_le_of_lt (least_net hw ht)
  unfold netMass
  linarith only [q,h,g,a,b,ep,div]

theorem ratio154 {p D N : ℕ} (le : 156 ≤ D)
    (many : ¬RecursWithin 154 → Labels 1 p D N)
    {P W r : ℝ} (small : r ≤ 1) (posr : 0 ≤ r) (margin : (1+r)*W < P)
    (supply : ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ x ≥ k, ∃ (s : Finset ℕ) (w t : ℕ → ℝ)
        (B : Allowance x (Icc 156 D)) (ts : List Screen) (A : Finset Label) (c : ℝ),
        s ⊆ band x ∧ (∀ n ∈ s, 0 ≤ w n) ∧ (∀ n ∈ s, t n ≤ w n) ∧
        (∑ n ∈ s, w n) ≤ W+ε ∧ P-ε ≤ score s t ∧ 0 ≤ c ∧
        (∀ n ∈ band x, ∀ d ∈ Icc 156 D, allowed ts n → allowed ts (n+d) →
          payout s (fun j => 2*t j-w j) (n,d) + reserve p A c (n,d) ≤ B.price (n,d)) ∧
        B.limit - ((N-A.card:ℕ):ℝ)*c - credit s w ≤
          r * ∑ n ∈ s, w n) : RecursWithin 154 := by
  by_contra no
  obtain ⟨b,hb⟩ := many no
  apply no
  apply general154 small posr margin
  intro k e he
  obtain ⟨x,hx,s,w,t,B,ts,A,c,sub,hw,ht,u,v,pos,h,g⟩ := supply (k+b+3) e he
  have cost := Ledger.joint_cost le sub (fun j => 2*t j-w j) A pos
    (hb x (by omega)) B ts (by omega) h
  refine ⟨s,w,t,?_,hw,ht,u,v,?_⟩
  · intro n hn
    have lo := (inside.mp (sub hn)).1
    omega
  linarith only [g,cost]


#print axioms general154
#print axioms ratio154

end Ledger

end
end PrimeWindows.Gap.Progression
