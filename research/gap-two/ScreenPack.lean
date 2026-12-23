import ScreenResult

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- Only products containing at most t of the primes are used in the approximation.
The boundary uses exactly one more prime. -/
def combos (P : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :=
  (P.powerset.filter fun S => f S.card).image modulus
def short (P : Finset ℕ) (t : ℕ) := combos P (· ≤ t)
def fringe (P : Finset ℕ) (t : ℕ) := combos P (· = t+1)
def parity (k : ℕ) : ℝ := (-1)^k.primeFactors.card
def unitWeight (_ : ℕ) : ℝ := 1

variable {P : Finset ℕ} {z n t : ℕ}

theorem pack_bound (h : Tail.Good P) (l : ∀ q ∈ P, q ≤ z) (a : 1 ≤ z)
    {f : ℕ → Prop} [DecidablePred f] (b : ∀ m, f m → m ≤ t+1) :
    combos P f ⊆ (modulus P).divisors ∧ ∀ k ∈ combos P f, k ≤ z^(t+1) := by
  constructor
  · intro k i
    obtain ⟨S,m,rfl⟩ := mem_image.mp i
    have s := mem_powerset.mp (mem_filter.mp m).1
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset S P id s,(Tail.positive h).ne'⟩
  intro k i
  obtain ⟨S,m,rfl⟩ := mem_image.mp i
  have s := mem_powerset.mp (mem_filter.mp m).1
  exact (prod_le_pow_card S id z (fun x j => l x (s j))).trans
    (Nat.pow_le_pow_right a (b _ (mem_filter.mp m).2))

theorem expand_mask (h : Tail.Good P) (v : 0 < n) (f : ℕ → Prop) [DecidablePred f]
    (w : ℕ → ℝ) :
    mask (combos P f) w n =
      ∑ S ∈ (Tail.hit P n).powerset with f S.card, w (modulus S) := by
  have b : (P.powerset.filter (fun S => f S.card)).filter (fun S => modulus S ∣ n) =
      (Tail.hit P n).powerset.filter fun S => f S.card := by
    ext S
    rw [mem_filter,mem_filter,mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun i => ⟨(Tail.sub_iff h i.1.1 v).mpr i.2,i.1.2⟩,fun i =>
      let k := i.1.trans (filter_subset _ _)
      ⟨⟨k,i.2⟩,(Tail.sub_iff h k v).mp i.1⟩⟩
  rw [mask,combos,sum_image (fun _ i _ j e => Tail.distinct h
    (mem_filter.mp i).1 (mem_filter.mp j).1 e),←sum_filter,b]

theorem fringe_value (h : Tail.Good P) (v : 0 < n) (t : ℕ) :
    mask (fringe P t) unitWeight n = ((Tail.hit P n).card.choose (t+1) : ℝ) := by
  rw [fringe,expand_mask h v,←powersetCard_eq_filter]
  simp [unitWeight,card_powersetCard]

theorem short_value (h : Tail.Good P) (v : 0 < n) (t : ℕ) :
    mask (short P t) parity n =
      ∑ S ∈ (Tail.hit P n).powerset with S.card ≤ t, (-1:ℝ)^S.card := by
  rw [short,expand_mask h v]
  refine sum_congr rfl fun S m => ?_
  rw [parity,Tail.factors (h.sub ((mem_powerset.mp (mem_filter.mp m).1).trans (filter_subset _ _)))]

#print axioms pack_bound
#print axioms expand_mask
#print axioms fringe_value
#print axioms short_value
end
end GapTwo.Screen
