import BranchTransfer
import GroupTransfer

namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

open Switching PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark
open Calculator.TwinCharge
open PrimeWindows.TwinBins Calculator.ChenCharge SharpRows SieveDigits Overlap 
open LiveValues PrimeWindows.Regions PrimeWindows.Regions.UnionPrice
attribute [local irreducible] trial area TwinCharge.normal PairBand.saving DoubleSieve.credit

theorem prepaid (h : AP) {a : Choice} {c : ℝ} (p : Price (clipped a) c) :
    TwinCharge.up (due a) c := by
  have z : (clipped a).cost = due a := funext (clipped_eq a)
  rw [← z]
  exact from_tree h p

theorem items (h : AP) {a : Demand} {c : ℝ} (p : Price (charge a) c) :
    TwinCharge.up (fun x => actual x a) c := by
  have z : (charge a).cost = fun x => actual x a := funext (charge_eq a)
  rw [← z]
  exact from_tree h p

def costs := Price (charge (.row r12 (Or.inl rfl)))
    (K*Triple.mass r12-deduction 420 1680 1680) ∧
  Price (charge (.row r13 (Or.inr (Or.inl rfl))))
    (K*Triple.mass r13-deduction 700 1440 1440) ∧
  Price (charge (.row r14 (Or.inr (Or.inr rfl))))
    (K*Triple.mass r14-deduction 1440 1680 0)

theorem triples (h : AP) (s : costs) : Cost K denseJ := by
  have r : Triple.Price r12 K (deduction 420 1680 1680) := items h s.1
  have v : Triple.Price r13 K (deduction 700 1440 1440) := items h s.2.1
  have w : Triple.Price r14 K (deduction 1440 1680 0) := items h s.2.2
  exact cheaper (Triple.combine r v w) grid_certificate

theorem pairs (h : AP)
    (s : Price (charge .moved) (li*TwinCharge.mass-GroupPrice.total)) :
    GroupPrice.repairBill := items h s

theorem joint (h : AP)
    (u : Price (clipped .upper) (priceNew li-GroupPrice.total))
    (v : Price (clipped .lower) bill21)
    (s : ChenCharge.low marked 10.59552783) :
    (prior → removed → CountLimit 3.185724292952299) ∧
    (Alternative.first → Alternative.extra → CountLimit 3.185136280952299) ∧
    LargePool 1.288402127014254 := by
  have k : GroupPrice.bill := prepaid h u
  exact ⟨fun a b => GroupPrice.simple a b k,fun a b => GroupPrice.upper a b k,
    pool_from_two s (b:=bill21) (prepaid h v) (by linarith only [price21_cut])⟩

#print axioms triples
#print axioms pairs
#print axioms joint
end
end Calculator.Branch
