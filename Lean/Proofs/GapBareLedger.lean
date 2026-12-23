module
public import GapEnergy154

@[expose] public section


/-! Apply any shared allowance to the unmasked square. Every selected
exemption is counted once, even when several tables explain a pair. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section
open Multi SieveKit ShiftTransfer ShiftTest Benchmark

theorem paid_charge {H : Finset ℕ} (z : Trial H) :
    paid z = charge z.s (fun n => z.ρ n * z.y n ^ 2) := by
  unfold paid energy charge toll
  simp only [sum_filter,mul_ite,mul_one,mul_zero]

structure Permit {H : Finset ℕ} (x p D : ℕ) (z : Trial H) (u : ℝ) where
  sub : z.s ⊆ band x
  bill : Allowance x (Icc 156 D)
  ts : List Screen
  exempt : Finset Label
  c : ℝ
  pos : 0 ≤ c
  price : ∀ n ∈ band x, ∀ d ∈ Icc 156 D, allowed ts n → allowed ts (n+d) →
    payout z.s (fun j => z.ρ j * z.y j ^ 2) (n,d) + reserve p exempt c (n,d) ≤ bill.price (n,d)
  limit : bill.limit - ((demand p D-exempt.card:ℕ):ℝ)*c ≤ u

theorem Permit.sound {H : Finset ℕ} {x p D m : ℕ} {z : Trial H} {u : ℝ}
    (r : Permit x p D z u) (high : 156 ≤ D) (large : 3 ≤ x)
    (enough : demand p D ≤ ((inWindow m x D).image (label p)).card) : paid z ≤ u := by
  have h := joint_cost high r.sub (fun j => z.ρ j * z.y j ^ 2) r.exempt
    r.pos enough r.bill r.ts large r.price
  rw [paid_charge]
  linarith only [h,r.limit]

theorem joint_bare154 (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    {p D : ℕ} (hp : p.Prime) (big : 73 ≤ p) (le : 208 ≤ D)
    {P W : ℝ} (m : Projection.LossData P W)
    (supply : ∀ k, ∃ x ≥ k, ∃ z : Trial H, z.Moments P W m.full.h.v ∧
      Nonempty (Permit x p D z newMass)) : RecursWithin 154 := by
  by_contra no
  obtain ⟨a,ha⟩ := jointly src no (by decide : 0 < 1) hp big le
  apply no
  apply improved154 fit m
  intro b
  obtain ⟨x,hx,z,t,⟨r⟩⟩ := supply (a+b+3)
  refine ⟨z,?_,t,r.sound (by omega) (by omega) (ha x (by omega))⟩
  intro n hn
  have h := (inside.mp (r.sub hn)).1
  omega

#print axioms Permit.sound
#print axioms joint_bare154
end
end PrimeWindows.Gap.Bare
