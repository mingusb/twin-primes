import ScreenRemainder

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {Q D X R p d k : ℕ} {K : Finset ℕ} {B : ℝ}

def volume (Q D : ℕ) := ∑ d ∈ outer Q D, wt d

theorem ticket (u : 0 < d) (l : d ≤ p+2) :
    0 ≤ shareOf d p ∧ shareOf d p ≤ 1 :=
  ⟨sub_nonneg.mpr ((div_le_one (log_near _)).mpr
    (log_le_log (Nat.cast_pos.mpr u) (Nat.cast_le.mpr l))),
   sub_le_self _ (div_nonneg (log_natCast_nonneg d) (log_near _).le)⟩

theorem volume_bound (Q : ℕ) (l : D ≤ X) :
    |expected Q D X| ≤ volume Q D * (primes X).card := by
  rw [volume,Finset.sum_mul,expected]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d m => ?_)
  obtain ⟨b,j,_⟩ := odds_iff.mp (mem_filter.mp m).1
  have z (p : ℕ) (i : p ∈ primes X) := ticket (p:=p) b
    ((j.trans l).trans (by have := (mem_Ioc.mp (mem_filter.mp i).1).1; omega))
  rw [←mul_assoc,inverse,abs_mul,abs_mul,abs_of_nonneg (pos d),
    abs_of_nonneg (sum_nonneg (fun p i => (z p i).1))]
  refine mul_le_mul (mul_le_of_le_one_left (pos d) (mu_bound d)) ?_
    (sum_nonneg (fun p i => (z p i).1)) (pos d)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s:=primes X) (fun p i => (z p i).2)

theorem pay (o : Odd (d*k)) (h : d.Coprime k) (a : d*k ≤ X) :
    |mu d| * classSize X (d*k) ≤ wt d * (primes X).card * (k.totient:ℝ)⁻¹ + toll X (d*k) := by
  have z := by_parts o.pos a o (w:=fun _ => 1) monotone_const zero_le_one
  simp only [errorAt,deviation,one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,
    Nat.totient_mul h,Nat.cast_mul,mul_inv] at z
  have e : |mu d| * (d.totient:ℝ)⁻¹ ≤ wt d := by
    have r := congrArg abs (inverse d)
    rw [abs_mul,abs_mul,abs_of_nonneg (pos d),abs_of_nonneg (by positivity : (0:ℝ) ≤ (d.totient:ℝ)⁻¹)] at r
    exact r.le.trans (mul_le_of_le_one_left (pos d) (mu_bound d))
  have g := ((le_abs_self _).trans z)
  have u : 0 ≤ toll X (d*k) := mul_nonneg (by norm_num) (standardPrimeAPPrefixMaxError_nonneg _ _)
  have f := mul_le_mul_of_nonneg_left g (abs_nonneg (mu d))
  unfold classSize
  linarith only [f,mul_le_of_le_one_left u (mu_bound d),mul_le_mul_of_nonneg_right e
    (show 0 ≤ ((primes X).card:ℝ)*(k.totient:ℝ)⁻¹ by positivity)]

theorem all_pay (o : Odd Q) (s : K ⊆ Q.divisors) (r : ∀ k ∈ K, k ≤ R)
    (h : D*R ≤ panModulusCutoff (Strip.scale X) B) (v : D*R ≤ X) :
    (∑ d ∈ outer Q D, ∑ k ∈ K, |mu d| * classSize X (d*k)) ≤
       volume Q D * (primes X).card * center K unitWeight + tolls X B := by
  refine le_trans ?_ (add_le_add_right (budget o s r h) _)
  unfold volume center unitWeight
  rw [Finset.sum_mul,Finset.sum_mul]
  simp only [one_mul,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro d m
  apply sum_le_sum
  intro k i
  obtain ⟨_,l,t⟩ := odds_iff.mp (mem_filter.mp m).1
  have a := (Nat.mem_divisors.mp (s i)).1
  exact pay (t.mul (o.of_dvd_nat a)) (Nat.Coprime.of_dvd_right a (mem_filter.mp m).2)
    ((Nat.mul_le_mul l (r _ i)).trans v)

#print axioms volume_bound
#print axioms pay
#print axioms all_pay
end
end GapTwo.Screen
