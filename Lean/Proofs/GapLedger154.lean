module
public import GapLedger
public import GapEndpoint154

@[expose] public section


/-! A single inferred count suffices for either route to 154.
No primality condition on the modulus is needed here. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section


namespace Ledger
open Multi SieveKit ShiftTransfer ShiftTest Benchmark

theorem joint154 {p D N : ℕ} (le : 156 ≤ D)
    (many : ¬RecursWithin 154 → Labels 1 p D N)
    {P W : ℝ} (data : Projection.LossData P W)
    (supply : ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ x ≥ k, ∃ (s : Finset ℕ) (w t : ℕ → ℝ)
        (B : Allowance x (Icc 156 D)) (ts : List Screen) (A : Finset Label) (c : ℝ),
        s ⊆ band x ∧ (∀ n ∈ s, 0 ≤ w n) ∧ (∀ n ∈ s, t n ≤ w n) ∧
        (∑ n ∈ s, w n) ≤ W+ε ∧ P-ε ≤ score s t ∧ 0 ≤ c ∧
        (∀ n ∈ band x, ∀ d ∈ Icc 156 D, allowed ts n → allowed ts (n+d) →
          payout s (fun j => 2*t j-w j) (n,d) + reserve p A c (n,d) ≤ B.price (n,d)) ∧
        B.limit - ((N-A.card:ℕ):ℝ)*c - credit s w ≤
          0.0000124261 * ∑ n ∈ s, w n) : RecursWithin 154 := by
  by_contra no
  obtain ⟨b,hb⟩ := many no
  apply no
  apply Projection.projected154 data
  intro k e he
  obtain ⟨x,hx,s,w,t,B,ts,A,c,sub,hw,ht,u,v,pos,h,g⟩ := supply (k+b+3) e he
  have cost := Ledger.joint_cost le sub (fun j => 2*t j-w j) A pos
    (hb x (by omega)) B ts (by omega) h
  refine ⟨s,w,t,?_,hw,ht,u,v,?_⟩
  · intro n hn
    have lo := (inside.mp (sub hn)).1
    omega
  linarith only [g,cost]

#print axioms joint154

open Bare Bare.Price

structure Allow {H : Finset ℕ} (x p D N : ℕ) (z : Trial H) (u : ℝ) where
  sub : z.s ⊆ band x
  bill : Allowance x (Icc 156 D)
  ts : List Screen
  exempt : Finset Label
  c : ℝ
  pos : 0 ≤ c
  price : ∀ n ∈ band x, ∀ d ∈ Icc 156 D, allowed ts n → allowed ts (n+d) →
    payout z.s (fun j => z.ρ j * z.y j ^ 2) (n,d) + reserve p exempt c (n,d) ≤ bill.price (n,d)
  limit : bill.limit - ((N-exempt.card:ℕ):ℝ)*c ≤ u

theorem Allow.sound {H : Finset ℕ} {x p D m N : ℕ} {z : Trial H} {u : ℝ}
    (r : Allow x p D N z u) (high : 156 ≤ D) (large : 3 ≤ x)
    (enough : N ≤ ((inWindow m x D).image (label p)).card) : paid z ≤ u := by
  have h := Ledger.joint_cost high r.sub (fun j => z.ρ j * z.y j ^ 2) r.exempt
    r.pos enough r.bill r.ts large r.price
  rw [paid_charge]
  linarith only [h,r.limit]

theorem shared154 {H : Finset ℕ} (fit : Fit H)
    {p D N : ℕ} (le : 156 ≤ D) {c : ℝ}
    (many : ¬RecursWithin 154 → Labels 1 p D N)
    (supply : ∀ k, ∃ x ≥ k, ∃ s : Trial H, Forces s c ∧ Nonempty (Allow x p D N s c)) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨a,ha⟩ := many no
  apply no
  apply criterion fit (c := c)
  intro b
  obtain ⟨x,hx,s,t,⟨r⟩⟩ := supply (a+b+3)
  refine ⟨s,?_,t,r.sound le (by omega) (ha x (by omega))⟩
  intro n hn
  have h := (inside.mp (r.sub hn)).1
  omega

#print axioms Allow.sound
#print axioms shared154
end Ledger

end
end PrimeWindows.Gap.Progression
