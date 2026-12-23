import ScreenSecond

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Survivor.Barrier (V W)
variable {P : Finset ℕ} {D X t z : ℕ} {B θ ε : ℝ} {u : ℕ → ℝ}

def quoteAt (P : Finset ℕ) (D X : ℕ) (u : ℕ → ℝ) :=
  (primes X).card * center (outer (modulus P) D) u * V P

theorem charge_test (b : bounded u) (P : Finset ℕ) (D X t : ℕ) {w : ℝ} (p : |w| ≤ drop P t) :
    |(primes X).card * center (outer (modulus P) D) u * w| ≤ allowance P D X t := by
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm (↑(primes X).card:ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (norm_center b _ _) (Nat.cast_nonneg _))
    p (abs_nonneg _) (mul_nonneg (nonneg _ _) (Nat.cast_nonneg _))

theorem test_bill (g : Tail.Good P) (b : bounded u) (l : ∀ q ∈ P, q ≤ z) (a : 1 ≤ z)
    (h : D*z^(t+1) ≤ panModulusCutoff (Strip.scale X) B) (v : D*z^(t+1) ≤ X) :
    |hits (modulus P) D X u - quoteAt P D X u| ≤ 2 * (allowance P D X t + tolls X B) := by
  have i := pack_bound g l a (t:=t) (f:= (· ≤ t)) (fun _ m => Nat.le_succ_of_le m)
  have j := pack_bound g l a (t:=t) (f:= (· = t+1)) (fun _ m => m.le)
  have r := coupled_bound (Tail.odd_number g) i.1 i.2 h v (fun d _ => b.small d)
    (w:=parity) (fun k _ => by simp [parity,abs_pow])
  have q := coupled_bound (Tail.odd_number g) j.1 j.2 h v (fun d _ => (norm_ok b).small d)
    (w:=unitWeight) (fun k _ => by simp [unitWeight])
  have w := charge_test b P D X t (model_error g t)
  have e := charge_test (norm_ok b) P D X t (w:=center (fringe P t) unitWeight) (by
    rw [abs_of_nonneg (sum_nonneg fun k _ => mul_nonneg zero_le_one (by positivity))]
    exact fringe_cost g t)
  rw [←short] at r
  rw [←fringe] at q
  rw [mul_sub] at w
  obtain ⟨c₁,c₂⟩ := abs_le.mp (first_trunc g u D t X)
  rw [quoteAt,abs_le]
  constructor <;> linarith only [c₁,c₂,abs_le.mp r,abs_le.mp q,abs_le.mp w,abs_le.mp e]

theorem tests (y : 0 ≤ θ) (r : θ < 1/2) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (P : Finset ℕ) (D t z : ℕ),
      P ⊆ Barrier.head X → (∀ q ∈ P, q ≤ z) → 1 ≤ z →
      ((D*z^(t+1):ℕ):ℝ) ≤ (X:ℝ)^θ →
      limitCost 3 (ε/4) * (log X)^(3+j+1) ≤ (3:ℝ)^(t+1) →
      ∀ u, bounded u →
      (log X)^j * |hits (modulus P) D X u - quoteAt P D X u| ≤ ε * forecast X := by
  have v : 0 < ε/4 := by positivity
  obtain ⟨B,_,q⟩ := toll_control j
  filter_upwards [large_enough j (by decide : 1 ≤ 3) v,panel_range y r B,q _ v]
    with X m k f P D t z s p l d w u b
  obtain ⟨i,h⟩ := k _ d
  have g := m P D t s ((Nat.le_mul_of_pos_right D (Nat.pow_pos l)).trans i) w
  have ll := (Thin.good (by positivity : 0 ≤ (X:ℝ))).sub s
  have a := mul_le_mul_of_nonneg_left (test_bill ll b p l h i) (pow_nonneg (log_natCast_nonneg X) j)
  linarith only [g,f,a]

#print axioms charge_test
#print axioms test_bill
#print axioms tests
end
end GapTwo.Screen
