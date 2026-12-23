module
public import BranchLoad

@[expose] public section


namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

open Switching PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark
open Calculator.TwinCharge

theorem pos_term {ι : Type} {s : Finset ι} {f : ι → ℝ} (h : 0 < ∑ i ∈ s, f i) :
    ∃ i ∈ s, 0 < f i := by
  by_contra! v
  exact (not_le.mpr h) (sum_nonpos v)

theorem triple_gt {r s q : ℕ} (a : Nat.Prime r) (b : Nat.Prime s) (c : Nat.Prime q) :
    1 < r*s*q := by
  have y : 1 < r*s := a.one_lt.trans_le (Nat.le_mul_of_pos_right _ b.pos)
  exact y.trans_le (Nat.le_mul_of_pos_right _ c.pos)

theorem least {r s q : ℕ} (a : Nat.Prime r) (b : Nat.Prime s) (c : Nat.Prime q)
    (h : r < s) (j : s < q) : (r*s*q).minFac = r := by
  have high : (r*s*q).minFac ≤ r := Nat.minFac_le_of_dvd a.two_le (by rw [mul_assoc]; exact dvd_mul_right _ _)
  have k : 1 < r*s*q := triple_gt a b c
  have l := Nat.minFac_prime k.ne'
  have i := l.dvd_mul.mp (Nat.minFac_dvd (r*s*q))
  rcases i with m|m
  · rcases l.dvd_mul.mp m with d|d
    · exact (Nat.prime_dvd_prime_iff_eq l a).mp d
    · have := (Nat.prime_dvd_prime_iff_eq l b).mp d
      omega
  · have := (Nat.prime_dvd_prime_iff_eq l c).mp m
    omega

theorem raw {x n : ℕ} (a : Demand) (h : 1 < x) (b : 0 < billAt a x n) : Raw x n := by
  classical
  cases a with
  | moved =>
    simp only [billAt,countTest] at b
    obtain ⟨i,_,u⟩ := pos_term b
    split at u
    · rename_i d
      subst i
      simp only [mul_one, Nat.cast_pos] at u
      exact (locate_source (a:=.moved) h (n:=n) ⟨u,rfl⟩).2.2.1
    · simp at u
  | row w k =>
    simp only [billAt,countTest] at b
    obtain ⟨⟨r,s,q⟩,m,u⟩ := pos_term b
    have p := (mem_filter.mp m).2
    change r.Prime ∧ s.Prime ∧ q.Prime ∧ r < s ∧ s < q ∧ _ at p
    have v : r*s*q-2 = n := by
      split at u
      · assumption
      · simp at u
    have pr : 1 < r*s*q := triple_gt p.1 p.2.1 p.2.2.1
    have e : n+2 = r*s*q := by omega
    have z := locate_source h (a:=.row w k) (n:=n) (r:=r) ⟨s,q,p,e⟩
    unfold Raw
    rw [e,least p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1]
    exact z.2.2.1

def charge (a : Demand) : Task where
  load := billAt a
  nonneg x n := by
    cases a <;> simp only [billAt,countTest] <;>
      refine sum_nonneg fun _ _ => ?_ <;> split <;> positivity
  rough := fun _ _ => raw a

theorem charge_eq (a : Demand) (x : ℕ) : (charge a).cost x = actual x a :=
  (decomposition a _ _ _ (Finset.Subset.refl _)).trans (evaluated ..).symm



end
end Calculator.Branch
