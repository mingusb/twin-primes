import GapJointCost
import GapProjectedScore

/-! Put the new count into the signed-score test. Only the top-level
analytic supply and the residual inequality are still hypotheses. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

open Multi SieveKit ShiftTransfer ShiftTest Benchmark

theorem joint154 (src : LocalScores) {p D : ℕ}
    (hp : p.Prime) (big : 73 ≤ p) (le : 208 ≤ D)
    {P W : ℝ} (data : Projection.LossData P W)
    (supply : ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ x ≥ k, ∃ (s : Finset ℕ) (w t : ℕ → ℝ)
        (B : Allowance x (Icc 156 D)) (ts : List Screen) (A : Finset Label) (c : ℝ),
        s ⊆ band x ∧ (∀ n ∈ s, 0 ≤ w n) ∧ (∀ n ∈ s, t n ≤ w n) ∧
        (∑ n ∈ s, w n) ≤ W+ε ∧ P-ε ≤ score s t ∧ 0 ≤ c ∧
        (∀ n ∈ band x, ∀ d ∈ Icc 156 D, allowed ts n → allowed ts (n+d) →
          payout s (fun j => 2*t j-w j) (n,d) + reserve p A c (n,d) ≤ B.price (n,d)) ∧
        B.limit - ((demand p D-A.card:ℕ):ℝ)*c - credit s w ≤
          0.0000124261 * ∑ n ∈ s, w n) : RecursWithin 154 := by
  by_contra no
  obtain ⟨b,hb⟩ := jointly src no (by decide : 0 < 1) hp big le
  apply no
  apply Projection.projected154 data
  intro k e he
  obtain ⟨x,hx,s,w,t,B,ts,A,c,sub,hw,ht,u,v,pos,h,g⟩ := supply (k+b+3) e he
  have cost := joint_cost (by omega : 156 ≤ D) sub (fun j => 2*t j-w j) A pos
    (hb x (by omega)) B ts (by omega) h
  refine ⟨s,w,t,?_,hw,ht,u,v,?_⟩
  · intro n hn
    have lo := (inside.mp (sub hn)).1
    omega
  linarith only [g,cost]

theorem by_one_class {s : Finset ℕ} {x p D m a : ℕ} {f : ℕ → ℝ}
    (le : 156 ≤ D) (sub : s ⊆ band x) (modulo : ∀ n ∈ s, n%p = a)
    {M : ℝ} (nn : 0 ≤ M) (cap : ∀ n ∈ s, f n ≤ M)
    (enough : demand p D ≤ ((inWindow m x D).image (label p)).card)
    (large : 3 ≤ x) (v : Table x) (top : Bounds ((near D x).card:ℝ)) :
    charge s f ≤ M * (top.hi - v.twins.lo - ((demand p D-1:ℕ):ℝ)) := by
  let B := byStarts (x:=x) (ds:=Icc 156 D) (D:=D)
    (fun _ h => (show 2 < 156 by decide).trans_le (mem_Icc.mp h).1)
    (fun _ h => (mem_Icc.mp h).2) (by omega) v top nn
  let A : Finset Label := {.inl a}
  have price (n : ℕ) (_ : n ∈ band x) (d : ℕ) (_ : d ∈ Icc 156 D)
      (_ : allowed [] n) (_ : allowed [] (n+d)) :
      payout s f (n,d) + reserve p A M (n,d) ≤ B.price (n,d) := by
    change payout s f (n,d) + reserve p A M (n,d) ≤ M
    unfold payout reserve
    split
    · rename_i yes
      change d = 156 ∧ n ∈ s at yes
      simpa [A,label,yes.1,modulo n yes.2] using cap n yes.2
    rw [zero_add]
    split
    · exact nn
    exact le_rfl
  have cost := joint_cost le sub f A nn enough B [] large price
  have one : A.card = 1 := card_singleton _
  rw [one] at cost
  change charge s f + _ ≤ M * (top.hi - v.twins.lo) at cost
  rw [mul_sub]
  linarith only [cost]

theorem reserved_million : demand 73 1000000 - 1 = 6483 := by decide +kernel

#print axioms joint154
#print axioms by_one_class
#print axioms reserved_million


end
end PrimeWindows.Gap.Progression
