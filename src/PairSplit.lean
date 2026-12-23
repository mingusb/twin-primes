import PairLedger

/-! Replacing the third intermediate cutoff affects just two terms.
The identity here is pointwise and holds even for repeated prime factors.
The additional repair cost is accounted for separately at the new cutoff. -/
namespace PrimeWindows.PairBand
open PrimeWindows.TwinBins Finset Classical
noncomputable section

theorem count_add {l h m : ℝ} (u : l ≤ m) (v : m ≤ h) (n : ℕ) :
    TwinBins.count l h n = TwinBins.count l m n + TwinBins.count m h n := by
  let a := n.primeFactors.filter (fun q : ℕ => l ≤ (q:ℝ) ∧ (q:ℝ) < m)
  let b := n.primeFactors.filter (fun q : ℕ => m ≤ (q:ℝ) ∧ (q:ℝ) < h)
  have d : Disjoint a b := by
    apply disjoint_left.mpr
    intro q x y
    exact ((mem_filter.mp x).2.2).not_ge (mem_filter.mp y).2.1
  have eq : n.primeFactors.filter (fun q : ℕ => l ≤ (q:ℝ) ∧ (q:ℝ) < h) = a ∪ b := by
    ext q
    simp only [a,b,mem_filter,mem_union]
    constructor
    · rintro ⟨i,g,j⟩
      rcases lt_or_ge (q:ℝ) m with e|e
      · exact Or.inl ⟨i,g,e⟩
      · exact Or.inr ⟨i,e,j⟩
    · rintro (⟨i,g,j⟩|⟨i,g,j⟩)
      · exact ⟨i,g,j.trans_le v⟩
      · exact ⟨i,u.trans g,j⟩
  unfold TwinBins.count
  rw [eq]
  exact card_union_of_disjoint d

theorem raw_split (a b c i d : ℕ) :
    raw a b (c+i) d = raw a b c (i+d) - (i:ℤ) + (a:ℤ)*i := by
  unfold raw
  push_cast
  ring

def before (r : Cuts) {t : ℝ} (lo : r.c ≤ t) (hi : t ≤ r.d) : Cuts :=
  ⟨r.a,r.b,r.c,t,r.e,r.ab,r.bc,lo,hi.trans r.de⟩

def singleAt (r : Cuts) (t : ℝ) (n : ℕ) : ℝ :=
  if ∀ q ∈ n.primeFactors, r.a ≤ q then (TwinBins.count t r.d n:ℝ) else 0

def pairAt (r : Cuts) (t : ℝ) (n : ℕ) : ℝ :=
  if ∀ q ∈ n.primeFactors, r.a ≤ q then
    (TwinBins.count r.a r.b n:ℝ) * TwinBins.count t r.d n else 0

theorem pointwise (r : Cuts) {t : ℝ} (lo : r.c ≤ t) (hi : t ≤ r.d) (n : ℕ) :
    (weight r n:ℝ) = weight (before r lo hi) n - singleAt r t n + pairAt r t n := by
  unfold weight singleAt pairAt
  by_cases h : ∀ q ∈ n.primeFactors, r.a ≤ q
  · have e : ∀ q ∈ n.primeFactors, (before r lo hi).a ≤ q := h
    rw [ite_eq_left e]
    simp only [ite_eq_left h,before]
    rw [count_add lo hi n,count_add hi r.de n,raw_split]
    push_cast
    ring
  · have e : ¬∀ q ∈ n.primeFactors, (before r lo hi).a ≤ q := h
    rw [ite_eq_right e]
    simp only [ite_eq_right h,Int.cast_zero,sub_zero,add_zero]

def singles (r : Cuts) (x : ℕ) :=
  ∑ p ∈ starts x, singleAt r ((x:ℝ)^(0.24589:ℝ)) (p+2)

theorem split_cost (r : Cuts) (x : ℕ) (lo : r.c ≤ (x:ℝ)^(0.24589:ℝ))
    (hi : (x:ℝ)^(0.24589:ℝ) ≤ r.d) :
    signed r x = signed (before r lo hi) x - singles r x + pairs r x := by
  unfold signed singles pairs
  rw [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun p _ => pointwise r lo hi (p+2))

theorem cut_range {r : Cuts} {x : ℕ} (pos : 1 ≤ x) (h : original x r) :
    r.c ≤ (x:ℝ)^(0.24589:ℝ) ∧ (x:ℝ)^(0.24589:ℝ) ≤ r.d := by
  have e : 1 ≤ (x:ℝ) := by exact_mod_cast pos
  rw [h.2.2.1,h.2.2.2.1]
  exact ⟨Real.rpow_le_rpow_of_exponent_le e (by norm_num),
    Real.rpow_le_rpow_of_exponent_le e (by norm_num)⟩

#print axioms pointwise
#print axioms split_cost
end
end PrimeWindows.PairBand
