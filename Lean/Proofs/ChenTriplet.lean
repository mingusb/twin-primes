module
public import ChenFactors

@[expose] public section


namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-! Link every triple used to pay for a product to an actual hit of
the corresponding row. The map forgets the factors, so no incorrect
assumption of disjointness between the three rows is needed. -/
def triples (w : Row) (x : ℕ) :=
  let A := Icc 2 (x+2)
  (A ×ˢ A ×ˢ A).filter (PrimeWindows.Triple.select w x)
def supported (w : Row) (x : ℕ) := (triples w x).image fun z => z.1*z.2.1*z.2.2-2
def hit (w : Row) (x p : ℕ) : ℝ := if p ∈ supported w x then 1 else 0

theorem hit_ge (w : Row) (x p : ℕ) : 0 ≤ hit w x p := by
  unfold hit; split <;> norm_num

theorem total_hits (w : Row) (x : ℕ) :
    ∑ p ∈ supp x, hit w x p ≤ hits w x := by
  simp only [hit,sum_boole]
  have L : (supp x).filter (· ∈ supported w x) ⊆ supported w x :=
    fun _ t => (mem_filter.mp t).2
  have a : (supported w x).card ≤ (triples w x).card := card_image_le
  exact Nat.cast_le.mpr ((card_le_card L).trans a)

variable {x p r s q : ℕ}

theorem low_product (h : p ∈ supp x) (c : (fac p).card ≤ 2) :
    p ∈ chenSet x := by
  have e : ∏ i ∈ fac p, i = p+2 := Nat.prod_primeFactors_of_squarefree (spec h).2.2.1
  obtain ⟨u,v⟩ := mem_filter.mp (spec h).1
  refine mem_filter.mpr ⟨u,v,?_⟩
  rcases (show (fac p).card = 0 ∨ (fac p).card = 1 ∨ (fac p).card = 2 by omega) with f|f|f
  · rw [card_eq_zero.mp f,prod_empty] at e
    omega
  · obtain ⟨a,A⟩ := card_eq_one.mp f
    have va : a ∈ fac p := by simp [A]
    rw [A,prod_singleton] at e
    exact ⟨1,a,Or.inl rfl,Nat.prime_of_mem_primeFactors va,by rw [one_mul,e]⟩
  · obtain ⟨a,b,u,A⟩ := card_eq_two.mp f
    have va : a ∈ fac p := by simp [A]
    have vb : b ∈ fac p := by simp [A]
    simp [A,u] at e
    exact ⟨a,b,Or.inr (Nat.prime_of_mem_primeFactors va),Nat.prime_of_mem_primeFactors vb,e⟩

structure Sorted (x p r s q : ℕ) : Prop where
  ok : p ∈ supp x
  lower : r < s
  upper : s < q
  roots : fac p = {r,s,q}

theorem three (h : p ∈ supp x) (c : (fac p).card = 3) :
    ∃ a b d, Sorted x p a b d := by
  let f := (fac p).orderEmbOfFin c
  have i := f.strictMono (show (0:Fin 3)<1 by decide)
  have j := f.strictMono (show (1:Fin 3)<2 by decide)
  refine ⟨f 0,f 1,f 2,h,i,j,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨(fac p).orderEmbOfFin_mem c 0,(fac p).orderEmbOfFin_mem c 1,
      (fac p).orderEmbOfFin_mem c 2⟩
  · simp [c,i.ne,j.ne,(i.trans j).ne]

theorem Sorted.factors (v : Sorted x p r s q) :
    r ∈ fac p ∧ s ∈ fac p ∧ q ∈ fac p := by simp [v.roots]
theorem Sorted.product (v : Sorted x p r s q) : r*s*q = p+2 := by
  have e : ∏ i ∈ fac p, i = p+2 := Nat.prod_primeFactors_of_squarefree (spec v.ok).2.2.1
  simpa [v.roots,v.lower.ne,v.upper.ne,(v.lower.trans v.upper).ne,mul_assoc] using e

theorem Sorted.ordering (v : Sorted x p r s q) :
    1/12 ≤ size x r ∧ size x r < 1/3 ∧ size x r < size x s ∧ size x s < size x q := by
  have i := order v.ok v.factors.1 v.lower
  have j := order v.ok v.factors.2.1 v.upper
  have b := budget v.ok
  simp [v.roots,v.lower.ne,v.upper.ne,(v.lower.trans v.upper).ne] at b
  exact ⟨inside v.ok v.factors.1, by linarith,i,j⟩
theorem Sorted.apply (v : Sorted x p r s q) {w : Row}
    (a : w.lo ≤ size x r) (b : size x r < w.hi) (c : w.minU (size x r) ≤ size x s) :
    hit w x p = 1 := by
  obtain ⟨i,j,e⟩ := v.factors
  have m := spec v.ok
  have P := (mem_filter.mp m.1).2
  have t : ∀ d ∈ fac p, d ∈ Icc 2 (x+2) := by
    intro d u
    have w := Nat.le_of_dvd (by omega : 0 < p+2) (Nat.dvd_of_mem_primeFactors u)
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors u).two_le,by have := m.2.1; omega⟩
  apply ite_eq_left
  refine mem_image.mpr ⟨(r,s,q),mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_product.mpr ⟨t _ i, mem_product.mpr ⟨t _ j,t _ e⟩⟩
  · exact ⟨Nat.prime_of_mem_primeFactors i,Nat.prime_of_mem_primeFactors j,
      Nat.prime_of_mem_primeFactors e,v.lower,v.upper,by have := m.2.1; rw [v.product]; omega,
      by rw [v.product,Nat.add_sub_cancel]; exact P,a,b,c⟩
  · exact show r*s*q-2 = p by rw [v.product,Nat.add_sub_cancel]
#print axioms total_hits
#print axioms Sorted.apply

end
end Calculator.ChenCharge
