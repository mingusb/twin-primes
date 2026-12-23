import ScreenRule

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {Q X D R : ℕ} {K : Finset ℕ} {u w : ℕ → ℝ} {B : ℝ}

/-- A second, arbitrary bounded test on small divisors, while the
prime exclusions stay in force. -/
def copies (Q D X : ℕ) (u : ℕ → ℝ) (K : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ primes X, mask (outer Q D) u (p+2) * mask K w (p+2)

theorem coupled (s : K ⊆ Q.divisors) (w u : ℕ → ℝ) (D p : ℕ) :
    mask (outer Q D) u (p+2) * mask K w (p+2) =
     ∑ d ∈ outer Q D, ∑ k ∈ K, (u d * w k) * (if d*k ∣ p+2 then 1 else 0) := by
  rw [mask,mask,sum_mul]
  refine sum_congr rfl fun d i => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k j => ?_
  have c := Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp (s j)).1 (mem_filter.mp i).2
  have e : d*k ∣ p+2 ↔ d ∣ p+2 ∧ k ∣ p+2 :=
    ⟨fun v => ⟨(dvd_mul_right _ _).trans v,(dvd_mul_left _ _).trans v⟩,
      fun h => c.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases a : d ∣ p+2 <;> by_cases b : k ∣ p+2 <;> simp [e,a,b]

theorem couple_error (s : K ⊆ Q.divisors) (w u : ℕ → ℝ) (D X : ℕ) :
    copies Q D X u K w - (primes X).card * center (outer Q D) u * center K w =
      ∑ d ∈ outer Q D, ∑ k ∈ K, (u d*w k) * errorAt (fun _ => 1) X (d*k) := by
  rw [copies,sum_congr rfl (fun p _ => coupled s w u D p),sum_comm,center,center,
    Finset.mul_sum (s:=outer Q D),sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun d m => ?_
  rw [sum_comm,Finset.mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun k i => ?_
  have c := Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp (s i)).1 (mem_filter.mp m).2
  simp only [errorAt,deviation,one_mul,Nat.totient_mul c,Nat.cast_mul,mul_inv,mul_sub,
    sum_sub_distrib,sum_const,nsmul_eq_mul,←Finset.mul_sum]
  ring

theorem coupled_bound (o : Odd Q) (s : K ⊆ Q.divisors) (r : ∀ k ∈ K, k ≤ R)
    (h : D*R ≤ panModulusCutoff (Strip.scale X) B) (v : D*R ≤ X)
    (b : ∀ d ∈ outer Q D, |u d| ≤ 1) (c : ∀ k ∈ K, |w k| ≤ 1) :
    |copies Q D X u K w - (primes X).card * center (outer Q D) u * center K w| ≤ tolls X B := by
  rw [couple_error s]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (budget o s r h))
  refine sum_le_sum fun d m => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k i => ?_)
  obtain ⟨a,l,t⟩ := odds_iff.mp (mem_filter.mp m).1
  have z := o.of_dvd_nat (Nat.mem_divisors.mp (s i)).1
  have e := by_parts (Nat.mul_pos a z.pos) ((Nat.mul_le_mul l (r _ i)).trans v)
    (t.mul z) (w:=fun _ => 1) monotone_const zero_le_one
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (b d m)
    (abs_nonneg _) (c k i))).trans (by simpa only [one_mul] using e)

#print axioms coupled
#print axioms couple_error
#print axioms coupled_bound
end
end GapTwo.Screen
