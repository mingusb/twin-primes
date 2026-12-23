import LadderPacking

namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

open Strip.Survivor.Barrier (g)
variable {P S A : Finset ℕ} {D z : ℕ}

def base (P A : Finset ℕ) (X : ℕ) := ∑ d ∈ A, |mu d| * main P X d
def bill (P A : Finset ℕ) (X : ℕ) := ∑ d ∈ A, loss P X d
def slide (P S A : Finset ℕ) (r : ℕ) := combine A (short (P \ S) r)

theorem base_nn (h : Tail.Good P) (A : Finset ℕ) (X : ℕ) : 0 ≤ base P A X :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (main_nn h _ _)

theorem base_factor (s : S ⊆ P) (A : Finset ℕ) (X : ℕ) :
    base P A X = base S A X * V (P \ S) := by
  rw [base,base,sum_mul]
  exact sum_congr rfl fun d _ => by rw [factor s,mul_assoc]

theorem base_slide (h : Tail.Good P) (s : S ⊆ P) (a : A ⊆ outer (modulus P) D)
    (r X : ℕ) (b : short (P \ S) r ⊆ (modulus (P \ S)).divisors)
    (i : Set.InjOn pack ↑(A ×ˢ short (P \ S) r)) :
    base S (slide P S A r) X = base S A X * center (short (P \ S) r) unitWeight := by
  rw [base,slide,combine,sum_image i,sum_product,base,sum_mul]
  refine sum_congr rfl fun d m => ?_
  have c := (mem_filter.mp (a m)).2
  rw [←(parts s).1,Nat.coprime_mul_iff_right] at c
  rw [mul_assoc,←add_model c.1 b,Finset.mul_sum]
  refine sum_congr rfl fun f y => ?_
  rw [pack,mu_shift (h.sub sdiff_subset) c.1 (b y),unitWeight,one_mul]

/-- Each error in the next stage is charged at most once. -/
theorem band (h : Tail.Good P) (s : S ⊆ P) (a : A ⊆ outer (modulus P) D)
    (l : ∀ q ∈ P, q ≤ z) (v : 1 ≤ z) {r : ℕ} (p : 0 < r) (X : ℕ) :
    slide P S A r ⊆ outer (modulus S) (D*z^r) ∧
    base S (slide P S A r) X = base S A X * center (short (P \ S) r) unitWeight ∧
    bill P A X ≤ bill S (slide P S A r) X + base S A X * Drift.sym r (P \ S) g := by
  cases r with
  | zero => omega
  | succ t =>
    have w := h.sub (sdiff_subset (s:=P) (t:=S))
    have u : ∀ q ∈ P \ S, q ≤ z := fun q i => l q (mem_sdiff.mp i).1
    have b := pack_bound w u v (t:=t) (f:=(· ≤ t+1)) (fun _ j => j)
    obtain ⟨m,i⟩ := pack_once h s a b.1 b.2
    refine ⟨m,base_slide h s a _ X b.1 i,?_⟩
    rw [bill,bill,slide,combine,short,sum_image i,sum_product,base,sum_mul,←sum_add_distrib]
    exact sum_le_sum fun d e => single h s (mem_filter.mp (a e)).2 t X b.1

#print axioms base_nn
#print axioms base_factor
#print axioms base_slide
#print axioms band
end
end GapTwo.Ladder
