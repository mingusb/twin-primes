module
public import FactorialSum

@[expose] public section

/-! A marked set S specifies exactly which primes up to z
divide p+2. Sieve on the complementary set, keeping S fixed. -/
namespace GapTwo.Ford
open Strip Strip.Survivor Filter Finset Real Classical
open MathlibNt.SieveTheory.LinearSieve
noncomputable section

def cell (P S : Finset ℕ) (X : ℕ) := (primes X).filter fun p => Tail.hit P (p+2) = S
def localWeight (q : ℕ) := 1/((q:ℝ)-2)
def cost (S : Finset ℕ) := ∏ q ∈ S, localWeight q
def err (X D : ℕ) (P S : Finset ℕ) :=
  ∑ s ∈ (P \ S).powerset, Thin.coeff D 0 s * remainder X (modulus (S ∪ s))

variable {P S s : Finset ℕ} {X D n : ℕ}

theorem sep (i : s ⊆ P \ S) : Disjoint S s :=
  disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (i b)).2 a)

theorem split (h : Tail.Good P) (l : S ⊆ P) (i : s ⊆ P \ S) (v : 0 < n)
    (d : modulus S ∣ n) : modulus (S ∪ s) ∣ n ↔ modulus s ∣ n := by
  have t := i.trans sdiff_subset
  rw [←Tail.sub_iff h (union_subset l t) v,←Tail.sub_iff h t v,union_subset_iff]
  exact and_iff_right ((Tail.sub_iff h l v).mpr d)

theorem point (h : Tail.Good P) (l : S ⊆ P) (d : 1 < D) (u : ∀ q ∈ P, q < D)
    (v : 0 < n) :
    (if Tail.hit P n = S then (1:ℝ) else 0) ≤
      ∑ s ∈ (P \ S).powerset, Thin.coeff D 0 s *
        (if modulus (S ∪ s) ∣ n then (1:ℝ) else 0) := by
  by_cases e : modulus S ∣ n
  · have g := Thin.majorant (h.sub (show P \ S ⊆ P from sdiff_subset)) d
      (fun q m => u q (mem_sdiff.mp m).1) le_rfl zero_le_one n v
    refine le_trans ?_ (g.trans_eq ?_)
    · split
      next a =>
        have b : Tail.hit (P \ S) n = ∅ := by
          apply eq_empty_of_forall_notMem
          intro q m
          obtain ⟨b,c⟩ := mem_filter.mp m
          exact (mem_sdiff.mp b).2 (a ▸ (mem_filter.mpr ⟨(mem_sdiff.mp b).1,c⟩ : q ∈ Tail.hit P n))
        simp [Thin.factor,b]
      next _ => exact pow_nonneg (by norm_num : (0:ℝ) ≤ 0) _
    · apply sum_congr rfl
      intro s i
      simp only [split h l (mem_powerset.mp i) v e]
  have c : Tail.hit P n ≠ S := fun w => e ((Tail.sub_iff h l v).mp (subset_of_eq w.symm))
  rw [if_neg c]
  apply le_of_eq
  symm
  apply sum_eq_zero
  intro s _
  have g : ¬ modulus (S ∪ s) ∣ n := fun f =>
    e ((prod_dvd_prod_of_subset S (S ∪ s) id subset_union_left).trans f)
  rw [if_neg g,mul_zero]

theorem center (h : Tail.Good P) (l : S ⊆ P) (i : s ⊆ P \ S) :
    (↑(modulus (S ∪ s)).totient:ℝ)⁻¹ =
      (∏ q ∈ S, Barrier.g q) * ∏ q ∈ s, Thin.unit 0 q := by
  have b := h.sub (union_subset l (i.trans sdiff_subset))
  have g := (arithmetic (s:=S ∪ s) (fun _ m => (b _ m).2)).2
  rw [g,Nat.cast_prod,←prod_inv_distrib]
  have w : (∏ q ∈ S ∪ s, ((↑(q-1):ℝ))⁻¹) = ∏ q ∈ S ∪ s, Barrier.g q := by
    apply prod_congr rfl
    intro q m
    rw [Barrier.g,Nat.cast_sub (b q m).2.one_le,Nat.cast_one]
  rw [w,prod_union (sep i)]
  simp [Thin.unit]

theorem algebra (h : Tail.Good P) (l : S ⊆ P) :
    Thin.density (P \ S) 0 * (∏ q ∈ S,Barrier.g q) = Barrier.V P * cost S := by
  have e : Barrier.V P = Thin.density (P \ S) 0 * ∏ q ∈ S, (1-Barrier.g q) := by
    simpa [Barrier.V,Thin.density,Thin.unit] using
      (prod_sdiff l (f:=fun q => 1-Barrier.g q)).symm
  rw [e,mul_assoc,cost,←prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro q m
  have v : (3:ℝ) ≤ q := by exact_mod_cast (h q (l m)).1
  have p : 0 < (q:ℝ)-2 := by linarith
  have w : 0 < (q:ℝ)-1 := by linarith
  unfold Barrier.g localWeight
  field_simp
  ring

#print axioms point
#print axioms algebra
end
end GapTwo.Ford
