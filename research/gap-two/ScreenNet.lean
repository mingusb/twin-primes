import ScreenTrade

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Survivor.Barrier (g V W)
variable {P : Finset ℕ} {D X t z : ℕ} {B : ℝ}

/-- The product, not the list of its divisors, is used in the benchmark. -/
def income (P : Finset ℕ) (D X : ℕ) := expected (modulus P) D X * V P
def net (P : Finset ℕ) (D X : ℕ) := income P D X - debit (modulus P) D X
def allowance (P : Finset ℕ) (D X t : ℕ) :=
  volume (modulus P) D * (primes X).card * drop P t

theorem retain (s : P ⊆ Barrier.head X) :
    ((admitted (modulus P) X).filter fun p => (p+2).Prime) = Soft.twins X := by
  ext p
  rw [admitted,Soft.twins,mem_filter,mem_filter,mem_filter]
  refine ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,?_⟩,a.2⟩⟩
  have t := (mem_Ioc.mp (mem_filter.mp a.1).1).1
  have h := (Thin.good (by positivity : 0 ≤ (X:ℝ))).sub s
  apply a.2.coprime_iff_not_dvd.mpr
  intro m
  have j := Nat.mem_primeFactors.mpr ⟨a.2,m,(Tail.positive h).ne'⟩
  rw [Tail.factors h] at j
  have b := Nat.cast_le.mp ((Barrier.head_iff (by positivity)).mp (s j)).2.1
  omega

theorem account (x : 2 ≤ X) (s : P ⊆ Barrier.head X) (D : ℕ) :
    actual (modulus P) D X (modulus P).divisors mu - debit (modulus P) D X =
      (Soft.twins X).card + extra (modulus P) X := by
  have h := (Thin.good (by positivity : 0 ≤ (X:ℝ))).sub s
  rw [small_eq x (Tail.positive h),debit,←sum_sub_distrib,sum_congr rfl (fun p _ => divide D p),
    ←sum_filter_add_sum_filter_not (admitted (modulus P) X) (fun p => (p+2).Prime),retain s,
    sum_congr (g := fun _ => (1:ℝ)) (s₂ := Soft.twins X) rfl
      (fun _ m => prime_payout (mem_filter.mp m).2),sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem ledger (x : 2 ≤ X) (s : P ⊆ Barrier.head X) (l : ∀ q ∈ P, q ≤ z) (a : 1 ≤ z)
    (h : D*z^(t+1) ≤ panModulusCutoff (Strip.scale X) B) (v : D*z^(t+1) ≤ X) :
    |net P D X - (Soft.twins X).card| ≤ 2 * (allowance P D X t + tolls X B) + reserve X := by
  have g := (Thin.good (by positivity : 0 ≤ (X:ℝ))).sub s
  have w := (Nat.le_mul_of_pos_right D (Nat.pow_pos a)).trans v
  have b := pack_bound g l a (t:=t) (f:= (· ≤ t)) (fun _ m => Nat.le_succ_of_le m)
  have e := count_once (Tail.odd_number g) b.1 b.2 h v (w:=parity)
    (fun k _ => by simp [parity,abs_pow])
  have u := actual_error g l a h v
  have nn := mul_nonneg (nonneg (modulus P) D) (Nat.cast_nonneg (α:=ℝ) (primes X).card)
  have ub := u.trans (add_le_add_left (mul_le_mul_of_nonneg_left (fringe_cost g t) nn) _)
  have r := mul_le_mul (volume_bound (modulus P) w) (model_error g t) (abs_nonneg _) nn
  rw [←abs_mul,mul_sub] at r
  obtain ⟨r₁,r₂⟩ := abs_le.mp r
  rw [←short] at e
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  obtain ⟨u₁,u₂⟩ := abs_le.mp ub
  obtain ⟨j,k⟩ := extras (modulus P) X
  rw [net,income,allowance,abs_le]
  constructor <;> linarith only [account x s D,j,k,r₁,r₂,e₁,e₂,u₁,u₂]

#print axioms retain
#print axioms account
#print axioms ledger
end
end GapTwo.Screen
