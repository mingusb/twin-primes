module
public import MirrorPair

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def wt (k : ℕ) : ℝ := k.factorization.prod fun p r => (Barrier.g p)^r
def odds (D : ℕ) := (Icc 1 D).filter Odd
def total (D : ℕ) := ∑ k ∈ odds D, wt k

theorem one : wt 1 = 1 := by simp [wt]

theorem pos (k : ℕ) : 0 ≤ wt k := by
  rw [wt,Finsupp.prod,Nat.support_factorization]
  refine prod_nonneg fun p m => pow_nonneg ?_ _
  have j : (1:ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.mem_primeFactors.mp m).1.pos
  exact inv_nonneg.mpr (sub_nonneg.mpr j)

theorem mul {m n : ℕ} (u : 0 < m) (v : 0 < n) : wt (m*n) = wt m * wt n := by
  rw [wt,Nat.factorization_mul u.ne' v.ne']
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem prime {q : ℕ} (p : q.Prime) : wt q = Barrier.g q := by
  rw [wt,p.factorization,Finsupp.prod_single_index (h := fun p r => (Barrier.g p)^r) (pow_zero _),pow_one]

theorem on_squarefree {d : ℕ} (s : Squarefree d) : wt d = (d.totient:ℝ)⁻¹ := by
  rw [wt,Nat.totient_eq_prod_factorization s.ne_zero,Finsupp.prod,Finsupp.prod,
    Nat.support_factorization,Nat.cast_prod,← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro q m
  obtain ⟨p,v,_⟩ := Nat.mem_primeFactors.mp m
  rw [Nat.factorization_eq_one_of_squarefree s p v,pow_one,Nat.sub_self,
    pow_zero,one_mul,Nat.cast_sub p.pos,Nat.cast_one,Barrier.g]

theorem inverse (d : ℕ) :
    (moebius d:ℝ) * (d.totient:ℝ)⁻¹ = (moebius d:ℝ) * wt d := by
  by_cases s : Squarefree d
  · rw [on_squarefree s]
  · rw [moebius_eq_zero_of_not_squarefree s,Int.cast_zero,zero_mul,zero_mul]

theorem odds_iff {k D : ℕ} : k ∈ odds D ↔ 0 < k ∧ k ≤ D ∧ Odd k := by
  simp only [odds,mem_filter,mem_Icc,and_assoc]
  rfl

theorem total_ge {D : ℕ} (h : 1 ≤ D) : 1 ≤ total D :=
  one ▸ single_le_sum (f := wt) (fun _ _ => pos _) (odds_iff.mpr ⟨by decide,h,odd_one⟩)


#print axioms total_ge
end
end GapTwo.Mirror
