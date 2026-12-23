import VariableScreen

/-! One interface for old methods, finite estimates and analytic estimates. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open SieveKit SieveFusion ShiftTransfer ShiftTest

/-- No number is trusted merely because it came from a parameter search. -/
structure Offer where
  bits : ℕ
  gain : ℕ
  factors : ℕ
  moment : ℕ
  extra : ℕ → List Screen

def Offer.ok (p : Offer) (X : ℕ) : Prop :=
  Tuned.Ticket (2*X+2) p.bits p.gain p.factors p.moment

instance (p : Offer) (X : ℕ) : Decidable (p.ok X) :=
  decidable_of_iff (2^(p.gain+3*p.gain*p.factors) ≤ 2*X+2 ∧
    2*X+2 ≤ 2^p.bits ∧
    2^p.gain*(p.bits+1)^p.moment ≤ (p.bits+1)*(p.moment+1)^(p.factors+1))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.room,h.size,h.price⟩⟩

def Offer.methods (p : Offer) : List Method :=
  [restricted p.ok (fun X hx t => Tuned.floor hx t (p.extra X)),
   restricted p.ok (fun X hx t => finite_floor hx t (p.extra X))]

def register (p : Offer) (A : ℕ → ℕ) : Plan :=
  {windows := p.methods ++ [analytic A p.extra]}

def install (old : Plan) (p : Offer) (A : ℕ → ℕ) :=
  old.add (register p A)

/-- Every previous guarantee survives, including at cutoffs where the
new theorems abstain. -/
theorem retains (old : Plan) (p : Offer) (A : ℕ → ℕ)
    {X : ℕ} (hx : 3 ≤ X) {y : ℕ} (hy : y ≤ X+2) :
    (old.report hx y hy).value ≤ ((install old p A).report hx y hy).value :=
  (le_max_left ..).trans (upgrade old (register p A) hx y hy)

theorem included (old : Plan) (p : Offer) (A : ℕ → ℕ)
    {X : ℕ} (hx : 3 ≤ X) {y : ℕ} (hy : y ≤ X+2) (m : Method)
    (h : m ∈ (register p A).windows) (f : SieveKit.Floor X) (used : m X hx = some f) :
    f.value ≤ ((install old p A).report hx y hy).value := by
  let c := install old p A
  have e := (upper hx c.windows (SieveExchange.applyCost c.best hx y hy)
    (v:=(c.report hx y hy).value)).mp le_rfl
  exact e.2 m (List.mem_append_right _ h) f used

theorem takes_finite (old : Plan) (p : Offer) (A : ℕ → ℕ)
    {X : ℕ} (hx : 3 ≤ X) {y : ℕ} (hy : y ≤ X+2) (t : p.ok X) :
    max (Tuned.floor hx t (p.extra X)).value (finite_floor hx t (p.extra X)).value ≤
      ((install old p A).report hx y hy).value := by
  apply max_le
  · exact included old p A hx hy
      (restricted p.ok (fun u hu q => Tuned.floor hu q (p.extra u)))
      (by simp [register,Offer.methods]) _ (by simp [restricted,t])
  · exact included old p A hx hy
      (restricted p.ok (fun u hu q => finite_floor hu q (p.extra u)))
      (by simp [register,Offer.methods]) _ (by simp [restricted,t])

theorem takes_analytic (old : Plan) (p : Offer) (A : ℕ → ℕ)
    {X : ℕ} (hx : 3 ≤ X) {y : ℕ} (hy : y ≤ X+2) (big : Large ↑(2*X+2:ℕ))
    (lo : 2 ≤ A X) (hi : (A X:ℝ) ≤ bitRange ↑(2*X+2:ℕ)) :
    pairCount X (withWheel (A X) (p.extra X)) - (⌈budget X / 50⌉₊ - 1) ≤
      ((install old p A).report hx y hy).value := by
  have k := (any_base hx big lo hi (withWheel_apply _ (p.extra X)).1).2
    (withWheel_apply _ _).2
  exact included old p A hx hy (analytic A p.extra)
    (by simp [register]) (rounded _ 50 (by norm_num) k) (by
      unfold analytic restricted
      rw [dite_eq_left ⟨big,lo,hi⟩])

#print axioms retains
#print axioms takes_finite
#print axioms takes_analytic

end
end SingleBase.Pom
