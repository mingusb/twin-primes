import MirrorCharges

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

def shortBill (D X : ℕ) := ∑ p ∈ primes X, smallPart D p
def longBill (D X : ℕ) := ∑ p ∈ primes X, charge D p
def reserve (X : ℕ) := ∑ p ∈ primes X with ¬(p+2).Prime, yieldAt p
def funds (D X : ℕ) := ∑ d ∈ odds D, (moebius d:ℝ) *
  ((d.totient:ℝ)⁻¹ * ∑ p ∈ primes X, shareOf d p)
def surplus (D X : ℕ) := funds D X - longBill D X

theorem precise (D X : ℕ) :
    shortBill D X - longBill D X = (Soft.twins X).card + reserve X := by
  rw [shortBill,longBill,←sum_sub_distrib,sum_congr rfl (fun p _ => divide D p),
    ←sum_filter_add_sum_filter_not (primes X) (fun p => (p+2).Prime),
    sum_congr (g := fun _ => (1 : ℝ)) (s₂ := (primes X).filter fun p => (p+2).Prime) rfl
      (fun p i => prime_payout (mem_filter.mp i).2),sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem residue (X : ℕ) : 0 ≤ reserve X :=
  sum_nonneg fun p _ => div_nonneg vonMangoldt_nonneg (log_near p).le

theorem overpayment (j : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (log X)^j * reserve X ≤ ε * forecast X := by
  filter_upwards [small_powers j e,log_top.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with X a b x
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (log_natCast_nonneg X) _)) a
  refine sum_le_sum fun p i => ?_
  have w := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp i).1).1).1
  have r := b.trans (log_le_log (by positivity : 0 < (X:ℝ))
    (Nat.cast_le.mpr (by omega : X ≤ p+2)))
  exact div_le_self vonMangoldt_nonneg r

theorem expanded {p : ℕ} (o : Odd (p+2)) (D : ℕ) :
    smallPart D p = ∑ d ∈ odds D,
      (moebius d:ℝ) * (shareOf d p * if d ∣ p+2 then 1 else 0) := by
  have j : ((p+2).divisors.filter fun d => d ≤ D) =
      ((odds D).filter fun d => d ∣ p+2) := by
    ext d
    rw [mem_filter,mem_filter,odds_iff,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨(o.of_dvd_nat h.1.1).pos,h.2,o.of_dvd_nat h.1.1⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,o.pos.ne'⟩,h.1.2.1⟩⟩
  rw [smallPart,j,sum_filter]
  simp only [entry,mul_ite,mul_one,mul_zero]

theorem difference {X : ℕ} (x : 2 ≤ X) (D : ℕ) :
    shortBill D X - funds D X =
      ∑ d ∈ odds D, (moebius d:ℝ) * errorAt (shareOf d) X d := by
  have o (p : ℕ) (m : p ∈ primes X) : Odd (p+2) := by
    obtain ⟨i,b⟩ := mem_filter.mp m
    have j := (mem_Ioc.mp i).1
    exact (b.odd_of_ne_two (by omega)).add_even (by decide)
  rw [shortBill,sum_congr rfl (fun p m => expanded (o p m) D),sum_comm,funds,
    ←sum_sub_distrib]
  refine sum_congr rfl fun d m => ?_
  simp only [errorAt,deviation,mul_sub,sum_sub_distrib,←Finset.sum_mul]
  rw [←Finset.mul_sum]
  ring

#print axioms precise
#print axioms difference
#print axioms overpayment
end
end GapTwo.Mirror
