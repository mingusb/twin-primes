import TailReward

/-! The first two moments of the number of distinct small prime
divisors can be controlled at growing cutoffs. Each unordered pair
of divisors is charged to a different modulus. -/
namespace GapTwo.Drift
open Strip Strip.Survivor Finset Filter Real Classical Tail
noncomputable section

def sym (j : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ S ∈ P.powersetCard j, ∏ q ∈ S, f q
def center (P : Finset ℕ) := ∑ q ∈ P, Barrier.g q
def hits (P : Finset ℕ) (n : ℕ) := ((hit P n).card:ℝ)
def rem (X j : ℕ) (P : Finset ℕ) :=
  ∑ S ∈ P.powersetCard j, remainder X (modulus S)
def deviation (X : ℕ) (P : Finset ℕ) :=
  ∑ p ∈ primes X, (hits P (p+2) - center P)^2

variable {P S : Finset ℕ} {X j q : ℕ}

theorem sym_step (m : q ∉ P) (j : ℕ) (f : ℕ → ℝ) :
    sym (j+1) (insert q P) f = sym (j+1) P f + f q * sym j P f := by
  have n (s : Finset ℕ) (u : s ∈ P.powersetCard j) : q ∉ s :=
    fun k => m ((mem_powersetCard.mp u).1 k)
  have d : Disjoint (P.powersetCard (j+1)) ((P.powersetCard j).image (insert q)) := by
    rw [disjoint_left]
    intro s a b
    obtain ⟨t,_,rfl⟩ := mem_image.mp b
    exact m ((mem_powersetCard.mp a).1 (mem_insert_self _ _))
  have i : Set.InjOn (fun r : Finset ℕ => insert q r) ↑(P.powersetCard j) := by
    intro s a t b h
    simpa only [erase_insert (n s a),erase_insert (n t b)] using
      congrArg (fun r : Finset ℕ => r.erase q) h
  unfold sym
  rw [powersetCard_succ_insert m,sum_union d,sum_image i,Finset.mul_sum]
  congr 1
  exact sum_congr rfl (fun s a => prod_insert (n s a))

theorem sym_one (P : Finset ℕ) (f : ℕ → ℝ) : sym 1 P f = ∑ q ∈ P, f q := by
  induction P using Finset.induction_on with
  | empty => simp [sym,powersetCard_eq_filter,Finset.filter_singleton]
  | @insert q P m ih =>
    rw [sym_step m 0,ih,sum_insert m]
    simp [sym,add_comm]

theorem sym_two (P : Finset ℕ) (f : ℕ → ℝ) :
    2*sym 2 P f = (∑ q ∈ P, f q)^2 - ∑ q ∈ P, (f q)^2 := by
  induction P using Finset.induction_on with
  | empty => simp [sym,powersetCard_eq_filter,Finset.filter_singleton]
  | @insert q P m ih =>
    rw [sym_step m 1,sym_one,sum_insert m,sum_insert m,mul_add,ih]
    ring

theorem indicator (h : Good P) {n : ℕ} (v : 0 < n) (j : ℕ) :
    sym j P (fun q => if q ∣ n then 1 else 0) =
      ∑ S ∈ P.powersetCard j, if modulus S ∣ n then (1:ℝ) else 0 := by
  apply sum_congr rfl
  intro S s
  simp only [←sub_iff h (mem_powersetCard.mp s).1 v]
  split
  next t => exact prod_eq_one (fun q m => if_pos (mem_filter.mp (t m)).2)
  next t =>
    obtain ⟨q,m,a⟩ := not_subset.mp t
    have b : ¬(q ∣ n) := fun w => a (mem_filter.mpr ⟨(mem_powersetCard.mp s).1 m,w⟩)
    exact prod_eq_zero m (if_neg b)

theorem raw (P : Finset ℕ) (n : ℕ) :
    (∑ q ∈ P, if q ∣ n then (1:ℝ) else 0) = hits P n := by
  rw [sum_boole]; rfl

#print axioms sym_two
#print axioms indicator
end
end GapTwo.Drift
