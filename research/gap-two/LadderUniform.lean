import LadderTerminal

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

variable {ε : ℝ}

/-- Uniform for all selections of the moduli, even selections made
after observing the errors. The final absolute error is paid once. -/
theorem all_rows (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k r D : ℕ, 0 < k → 2 ≤ r → reserve X k r D →
      ∀ A ⊆ outer (modulus (panel X k)) D,
        bill (panel X k) A X ≤ ε * forecast X + base (panel X k) A X * price r := by
  filter_upwards [last_band e,constant_ratio] with X z v
  suffices ∀ n k r D : ℕ, station X ≤ k+n → 0 < k → 2 ≤ r → reserve X k r D →
      ∀ A ⊆ outer (modulus (panel X k)) D,
        bill (panel X k) A X ≤ ε * forecast X + base (panel X k) A X * price r by
    exact fun k r D => this (station X) k r D (by omega)
  intro n
  induction n with
  | zero =>
    intro k r D i p t w A a
    exact le_add_of_le_of_nonneg (z k r D (by omega) w A a)
      (mul_nonneg (base_nn (Chen.good X _) A X) (price_pos t).le)
  | succ n ih =>
    intro k r D i p t w A a
    by_cases b : station X ≤ k
    · exact le_add_of_le_of_nonneg (z k r D b w A a)
        (mul_nonneg (base_nn (Chen.good X _) A X) (price_pos t).le)
    have g : Tail.Good (panel X k) := Chen.good X _
    have h := inside X p (show k ≤ 2*k by omega)
    obtain ⟨m,j,y⟩ := descend g h a (fun q i => Nat.le_floor
      ((Barrier.head_iff (zero_le_one.trans (root_ge X k))).mp i).2.1)
      ((Nat.one_le_floor_iff _).mpr (root_ge X k)) (by omega : 0 < r)
      X ratio_pos (v k p (by omega)) log_ratio
    have u := ih (2*k) (r+1) _ (by omega) (by omega) (by omega) (forwards w) _ m
    exact stitch (base_nn g _ X) (price_pos (by omega : 2 ≤ r+1)).le y j u (price_step t)

theorem counted (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k r : ℕ, 0 < k → 2 ≤ r → 25*(r+1) ≤ 6*k →
      |((rough X k).card:ℝ) - fee X k| ≤ ε * forecast X + fee X k * price r := by
  filter_upwards [all_rows e,initial] with X x w k r p t i
  have a := x k r 1 p t (w k r p i) _ (Subset.refl _)
  change cost (panel X k) 1 X ≤ _ at a
  rw [first,base,(one_term (modulus (panel X k)) 0).1,sum_singleton,
    main,mu] at a
  simp only [moebius_apply_one,Int.cast_one,abs_one,Nat.totient_one,Nat.cast_one,
    inv_one,mul_one,one_mul] at a
  exact a

#print axioms all_rows
#print axioms counted
end
end GapTwo.Ladder
