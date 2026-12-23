import ScreenSharp

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

def points (i d : ℕ) : ℤ :=
  if 2^(i+1) ∣ d then 1 else if 2^i ∣ d then -1 else 0

theorem row (n : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    signAt n c i = ∑ d ∈ range n, points i d * c d := by
  rw [signAt,track,track,bucket,bucket,Nat.cast_sum,Nat.cast_sum,
    Finset.mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases a : 2^(i+1) ∣ d
  · have t := (pow_dvd_pow (2:ℕ) (Nat.le_succ i)).trans a
    rw [points,if_pos a,if_pos t,if_pos a]
    ring
  rw [points,if_neg a,if_neg a]
  split <;> simp

theorem on_neighbors {X k : ℕ} (x : 2 ≤ X) (q : 2 ≤ k) (i : ℕ) :
    signAt (k-1) (counts X k) i =
      ∑ p ∈ rough X k, points i (cardFactors (p+2)-1) := by
  have b : ∀ p ∈ rough X k, cardFactors (p+2)-1 ∈ range (k-1) := by
    intro p h
    have j := degree_bound x (by omega) h
    exact mem_range.mpr (by omega)
  have h := sum_fiberwise_of_maps_to' (g:=fun p => cardFactors (p+2)-1) b (points i)
  rw [row]
  simp only [sum_const,nsmul_eq_mul] at h
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans h

def exampleRows (skip i : ℕ) : Span :=
  if i=skip then ⟨-14,14⟩ else
    if i=0 then ⟨-2,-2⟩ else if i=1 then ⟨0,0⟩ else ⟨-1,-1⟩

theorem example_forces : (∀ x : ℕ,
    (∃ c, obeys 5 ⟨14,14⟩ (exampleRows 3) c ∧ c 0 = x) ↔ x=1) ∧
    ∀ i < 3, ∃ c, obeys 5 ⟨14,14⟩ (exampleRows i) c ∧ c 0 = 0 := by
  have z : Nat.clog 2 5 = 3 := by decide
  constructor
  · intro x
    rw [←exact_range (by decide : 0 < 5),z]
    have h : run ⟨14,14⟩ (exampleRows 3) 3 = ⟨1,1⟩ := by rfl
    rw [h]
    unfold Span.has
    simp only
    omega
  intro i h
  rw [←exact_range (by decide : 0 < 5),z]
  interval_cases i <;> unfold Span.has <;> decide

#print axioms row
#print axioms on_neighbors
#print axioms example_forces
end
end GapTwo.Screen
