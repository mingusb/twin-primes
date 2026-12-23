module
public import LiftExact
public import RatioPower

@[expose] public section


namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section


def succeeds (X : ℕ) := 0 < value (depth X) (ratioRate X) X

theorem window_exact : ∀ᶠ X : ℕ in atTop,
    succeeds X ↔ ∃ p : ℕ, X < p ∧ p ≤ 2*X ∧ p.Prime ∧ (p+2).Prime := by
  filter_upwards [rate_small] with X g
  rw [succeeds,decision g.1.le g.2,card_pos]
  simp only [Finset.Nonempty,Soft.twins,primes,mem_filter,mem_Ioc,and_assoc]

theorem goal : arbitrarily succeeds ↔ Shared.Goal := by
  obtain ⟨k,h⟩ := eventually_atTop.mp window_exact
  constructor
  · intro g N
    obtain ⟨X,u,p⟩ := g (N+k)
    obtain ⟨q,v,_,a,b⟩ := (h X (by omega)).mp p
    exact ⟨q,by omega,a,b⟩
  intro g N
  obtain ⟨p,u,v,w⟩ := g (N+k+1)
  exact ⟨p-1,by omega,(h _ (by omega : k ≤ p-1)).mpr ⟨p,by omega,by omega,v,w⟩⟩


#print axioms goal
end
end GapTwo.Lift
