module
public import SwitchedTransfer
public import PartnerPower

@[expose] public section


/-! A test of the restricted population feeds directly into the same
twin count used for the other methods. Each rejection has a single cost. -/
namespace PrimeWindows.Benchmark
open Finset FactorRange Filter Real Classical
noncomputable section

def eliminated (x : ℕ) (bs : List ℕ) :=
  ((pool 3 4 x) \ survivors 3 4 x bs).card

theorem accounting (x : ℕ) (bs : List ℕ) :
    restricted x = (eliminated x bs:ℝ) + (mistakes34 x bs).card + primeCount x := by
  have eq := card_sdiff_add_card_eq_card (show survivors 3 4 x bs ⊆ pool 3 4 x from
    filter_subset _ _)
  have e : restricted x = (eliminated x bs:ℝ) + (survivors 3 4 x bs).card := by
    unfold restricted eliminated
    exact_mod_cast eq.symm
  rw [e,partner_balance,add_assoc]

theorem two_bound {x j : ℕ} (hj : 0 < j) (cap : x+2 ≤ (2^j)^21)
    {bs : List ℕ} (two : 2 ∈ bs) (three : 3 ∈ bs) :
    ((mistakes34 x bs).card:ℝ) ≤ 26*(2^j:ℝ)^13 / (4*j) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast twoBases two three cap

theorem combine {x j : ℕ} (hj : 0 < j) (cap : x+2 ≤ (2^j)^21)
    {bs : List ℕ} (two : 2 ∈ bs) (three : 3 ∈ bs)
    {m c : ℝ} (fail : (eliminated x bs:ℝ) ≤ m) (population : c ≤ restricted x) :
    c-m-26*(2^j:ℝ)^13/(4*j) ≤ primeCount x := by
  have h := two_bound hj cap two three
  rw [accounting x bs] at population
  linarith only [h,fail,population]

/-- One route to the target. The unproved input is an upper count of
rejected partners, not an estimate for twin primes. -/
def RejectBudget (a c ε : ℝ) : Prop :=
  ∀ k : ℕ, ∃ x y j : ℕ, k < y ∧ y < x ∧ 0 < j ∧ x+2 ≤ (2^j)^21 ∧
    (eliminated x [2,3]:ℝ) + 26*(2^j:ℝ)^13/(4*j) + (a+ε)*forecast y < c*forecast x

theorem solve {a c ε : ℝ} (top : CountLimit a) (supply : SmallPool c)
    (pos : 0 < ε) (needed : RejectBudget a c ε) : PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨m,up⟩ := eventually_atTop.mp (top ε pos)
  obtain ⟨n,low⟩ := eventually_atTop.mp supply
  rw [TwinSpecification.unbounded]
  intro k
  obtain ⟨x,y,j,hy,hx,jp,cap,hit⟩ := needed (k+m+n)
  have bound := combine jp cap (bs:=[2,3]) (by simp) (by simp) le_rfl (low x (by omega))
  obtain ⟨p,inside,beyond⟩ := extract bound (up y (by omega)) (by linarith only [hit])
  exact ⟨p,by omega,(mem_filter.mp inside).2⟩

theorem integrated (p : Pascadi) (l : ChenLi) (b : LiLiuBand)
    {ε : ℝ} (pos : 0 < ε) (needed : RejectBudget 3.203 0.20052 ε) :
    PaperLib.Nat.TwinPrimeConjecture :=
  solve p (feed l b) pos needed

#print axioms accounting
#print axioms combine
#print axioms integrated
end
end PrimeWindows.Benchmark
