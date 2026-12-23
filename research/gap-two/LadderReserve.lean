import LadderRate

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

open Strip.Triple (Y yp yl)
variable {X k k' r D : ℕ}

theorem root_ge (X k : ℕ) : 1 ≤ edge X k :=
  one_le_rpow (yp X).le (by positivity)

theorem anti (X : ℕ) (p : 0 < k) (h : k ≤ k') : edge X k' ≤ edge X k :=
  rpow_le_rpow_of_exponent_le (yp X).le
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr p) (Nat.cast_le.mpr h))

theorem inside (X : ℕ) (p : 0 < k) (h : k ≤ k') : panel X k' ⊆ panel X k := by
  intro q i
  obtain ⟨a,b,c⟩ := (Barrier.head_iff (Chen.ep X (1/(k':ℝ))).le).mp i
  exact (Barrier.head_iff (Chen.ep X _).le).mpr ⟨a,b.trans (anti X p h),c⟩

theorem power (X k : ℕ) {a : ℕ} (p : 0 < a) : edge X (a*k)^a = edge X k := by
  rw [edge,edge,Chen.edge,Chen.edge,←rpow_mul_natCast (Chen.yp0 X).le]
  congr 1
  rw [Nat.cast_mul]
  by_cases b : k = 0
  · simp [b]
  have g : 0 < (a:ℝ) := Nat.cast_pos.mpr p
  have u : (k:ℝ) ≠ 0 := by exact_mod_cast b
  field_simp

theorem within (x : 4 ≤ X) (p : 2 ≤ k) : panel X k ⊆ Barrier.head X := by
  have a : edge X 2 ≤ (X:ℝ) := by
    refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.cast_nonneg _) ?_
    rw [show edge X 2 ^ 2 = (Y X:ℝ) by simpa [edge,Chen.edge] using power X 1 (by decide : 0 < 2),Y]
    push_cast
    nlinarith only [show (4:ℝ) ≤ X by exact_mod_cast x]
  intro q i
  obtain ⟨u,v,l⟩ := (Barrier.head_iff (Chen.ep X _).le).mp (inside X (by decide : 0 < 2) p i)
  exact (Barrier.head_iff (Nat.cast_nonneg X)).mpr ⟨u,v.trans a,l⟩

def reserve (X k r D : ℕ) :=
  (D:ℝ) * edge X k ^ (2*(r+1)) ≤ (X:ℝ)^(0.485:ℝ)

theorem forwards (a : reserve X k r D) :
    reserve X (2*k) (r+1) (D*⌊edge X k⌋₊^r) := by
  rw [reserve,Nat.cast_mul,Nat.cast_pow,pow_mul,power _ _ (by decide : 0 < 2)]
  have b := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ⌊edge X k⌋₊)
    (Nat.floor_le (zero_le_one.trans (root_ge X k))) r
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg D))
    (pow_nonneg (zero_le_one.trans (root_ge X k)) _)) ?_
  rw [mul_assoc,←pow_add,show r+(r+1+1) = 2*(r+1) by omega]
  exact a

#print axioms anti
#print axioms inside
#print axioms power
#print axioms within
#print axioms forwards
end
end GapTwo.Ladder
