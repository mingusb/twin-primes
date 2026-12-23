import MirrorMain

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def mix (f : ℕ → ℕ → ℕ → ℝ) (D X : ℕ) :=
  ∑ k ∈ odds D, wt k * ∑ p ∈ primes X, f D k (p+2)
def left (D X : ℕ) := mix short D X
def right (D X : ℕ) := mix long D X
def capital (X : ℕ) := ∑ p ∈ primes X, vonMangoldt (p+2)

theorem mixed (D X : ℕ) : left D X - right D X = total D * capital X := by
  rw [left,right,mix,mix,←sum_sub_distrib,total,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [←mul_sub,←sum_sub_distrib,capital]
  exact congrArg (wt k * ·) (sum_congr rfl (fun p _ => at_cut D k (by omega : 1 < p+2)))

theorem short_eq {n k : ℕ} (h : Odd n) (u : 0 < k) (D : ℕ) :
    short D k n = ∑ d ∈ odds D, coeff D k d * (if d ∣ n then 1 else 0) := by
  have eq : n.divisors.filter (fun d => k*d ≤ D) =
      (odds D).filter (fun d => k*d ≤ D ∧ d ∣ n) := by
    ext d
    rw [mem_filter,mem_filter,Nat.mem_divisors,odds_iff]
    constructor
    · rintro ⟨⟨v,_⟩,b⟩
      have w := h.of_dvd_nat v
      exact ⟨⟨w.pos,(Nat.le_mul_of_pos_left d u).trans b,w⟩,b,v⟩
    · exact fun a => ⟨⟨a.2.2,h.pos.ne'⟩,a.2.1⟩
  rw [short,←sum_filter,eq,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases i : k*d ≤ D <;> by_cases j : d ∣ n <;> simp [coeff,i,j]

theorem short_total {X : ℕ} (x : 2 ≤ X) {k : ℕ} (u : 0 < k) (D : ℕ) :
    ∑ p ∈ primes X, short D k (p+2) = ∑ d ∈ odds D, coeff D k d * classSize X d := by
  have e (p : ℕ) (h : p ∈ primes X) : Odd (p+2) := by
    obtain ⟨m,b⟩ := mem_filter.mp h
    have t := (mem_Ioc.mp m).1
    exact (b.odd_of_ne_two (by omega)).add_even (by decide)
  rw [sum_congr rfl (fun p m => short_eq (e p m) u D),sum_comm]
  simp only [classSize,Finset.mul_sum]

#print axioms mixed
#print axioms short_total
end
end GapTwo.Mirror
