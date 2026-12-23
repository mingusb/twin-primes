module
public import StripTransfer

@[expose] public section


/-! Finite part of the twin count sieve. Sort factors into the bands
[a,b), [b,c), [c,d), [d,e), with arbitrary real cutoffs in the
logarithmic scale. Prime starts with a small partner are charged separately.
Compare Wu's inequality and Lichtman (2025), equations (6-3)–(6-5). -/
namespace PrimeWindows.TwinBins
open Finset Classical PrimeWindows.Benchmark FactorRange
noncomputable section

structure Cuts where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  ab : a ≤ b
  bc : b ≤ c
  cd : c ≤ d
  de : d ≤ e

def count (l h : ℝ) (m : ℕ) :=
  (m.primeFactors.filter fun q : ℕ => l ≤ (q:ℝ) ∧ (q:ℝ) < h).card

/-- For a rough integer, the eight summands of the sieve give
this signed integer. Above the fourth band there is no cost. -/
def raw (a b c d : ℕ) : ℤ :=
  4 + (if a=0 then 1 else 0) -
  ((a+b+c+d:ℕ):ℤ) - ((a+b:ℕ):ℤ) - ((a+b+c:ℕ):ℤ) +
  (Nat.choose (a+b) 2:ℤ) + (a:ℤ)*c +
  (if a=0 then 0 else ((a-1:ℕ):ℤ)+(b:ℤ))

def weight (r : Cuts) (m : ℕ) : ℤ :=
  if ∀ q ∈ m.primeFactors, r.a ≤ q then
    raw (count r.a r.b m) (count r.b r.c m) (count r.c r.d m) (count r.d r.e m)
  else 0

def repair (z : ℤ) : ℕ := (-z).toNat

theorem minimum {z : ℤ} {m : ℕ} : repair z ≤ m ↔ 0 ≤ z + (m:ℤ) := by
  unfold repair
  omega

theorem raw_safe {a b c d : ℕ} (h : a+b+c+d ≤ 2) : 0 ≤ raw a b c d := by
  have small : ∀ i j k l : Fin 3, i.val+j.val+k.val+l.val ≤ 2 →
      0 ≤ raw i.val j.val k.val l.val := by decide
  exact small ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ h

theorem need_three {a b c d : ℕ} (h : 0 < repair (raw a b c d)) :
    3 ≤ a+b+c+d := by
  by_contra! g
  have z := raw_safe (show a+b+c+d ≤ 2 by omega)
  unfold repair at h
  omega

theorem full_value (r : Cuts) {m : ℕ} (p : m.Prime) (high : r.e ≤ m) :
    weight r m = 5 := by
  have d := r.de.trans high
  have c := r.cd.trans d
  have b := r.bc.trans c
  have a := r.ab.trans b
  have zero {u v : ℝ} (h : v ≤ m) : count u v m = 0 := by
    simp [count,p.primeFactors]
    exact fun _ => h
  rw [weight,ite_eq_left (by simpa [p.primeFactors] using a),
    zero b,zero c,zero d,zero high]
  decide

def starts (x : ℕ) := (Icc 1 x).filter Nat.Prime
def signed (r : Cuts) (x : ℕ) := ∑ p ∈ starts x, (weight r (p+2):ℝ)
def payment (r : Cuts) (x : ℕ) :=
  ∑ p ∈ starts x, (repair (weight r (p+2)):ℝ)

theorem cover (r : Cuts) (x : ℕ) :
    5*primeCount x ≤ 5*(⌈r.e⌉₊:ℝ) + signed r x + payment r x := by
  let t := (twins x).filter fun p => r.e ≤ ((p+2:ℕ):ℝ)
  have sub : t ⊆ starts x := by
    intro p hp
    obtain ⟨w,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp w).1,(mem_filter.mp w).2.1⟩
  have late : twins x ⊆ range ⌈r.e⌉₊ ∪ t := by
    intro p hp
    by_cases h : r.e ≤ ((p+2:ℕ):ℝ)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    · apply mem_union_left
      apply mem_range.mpr
      have y := lt_of_not_ge h
      have z : p+2 < ⌈r.e⌉₊ := Nat.cast_lt.mp (y.trans_le (Nat.le_ceil _))
      omega
  have lim : primeCount x ≤ (⌈r.e⌉₊:ℝ) + t.card := by
    have h := (card_le_card late).trans (card_union_le _ _)
    rw [card_range] at h
    unfold primeCount
    exact_mod_cast h
  let C := fun p => (weight r (p+2):ℝ) + repair (weight r (p+2))
  have val : 5 * (t.card:ℝ) ≤ signed r x + payment r x := by
    unfold signed payment
    rw [← sum_add_distrib]
    change _ ≤ ∑ p ∈ starts x, C p
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub ?_ (f:=C))
    · apply sum_le_sum
      intro p hp
      obtain ⟨g,h⟩ := mem_filter.mp hp
      have e := full_value r (mem_filter.mp g).2.2 h
      norm_num [C,e,repair]
    · intro p _ _
      have z := minimum (z:=weight r (p+2)) |>.mp (le_refl _)
      unfold C
      exact_mod_cast z
  linarith only [lim,val]

#print axioms minimum
#print axioms need_three
#print axioms cover
end
end PrimeWindows.TwinBins
