import CitedCounts

/-! Subtract only the composites in the population that supplied each
lower bound. Both such remainders concern precisely the same twin count. -/
namespace PrimeWindows.Benchmark
open Finset FactorRange Filter Classical
noncomputable section

/-- Counts a genuine product of two primes among the candidate partners. -/
def products (s : Finset ℕ) (x : ℕ) : ℝ := ((s \ twins x).card : ℝ)

def allProducts (x : ℕ) := products (chenSet x) x
def splitProducts (x : ℕ) := products (pool 3 4 x) x

theorem mass {s : Finset ℕ} {x : ℕ} (h : twins x ⊆ s) :
    (s.card:ℝ) = products s x + primeCount x := by
  unfold products primeCount
  exact_mod_cast (card_sdiff_add_card_eq_card h).symm

theorem all_mass (x : ℕ) : chenCount x = allProducts x + primeCount x :=
  mass ((nesting x).1.trans (nesting x).2)

theorem split_mass (x : ℕ) : restricted x = splitProducts x + primeCount x :=
  mass (nesting x).1

theorem transfer {x : ℕ} {a b l r : ℝ}
    (aLow : a ≤ chenCount x) (bLow : b ≤ restricted x)
    (cost : allProducts x ≤ l) (split : splitProducts x ≤ r) :
    max 0 (max (a-l) (b-r)) ≤ primeCount x := by
  rw [all_mass] at aLow
  rw [split_mass] at bLow
  have hn : 0 ≤ primeCount x := Nat.cast_nonneg _
  exact max_le hn (max_le (by linarith) (by linarith))

/-- Arbitrary compatible improvements, including zero. Outputs use the same
coefficients as the cited inputs even if all new candidates are weaker. -/
theorem retain {x : ℕ} {u a b u' a' b' : ℝ}
    (top : primeCount x ≤ u) (left : a ≤ chenCount x) (right : b < restricted x)
    (cap : primeCount x ≤ u') (low : a' ≤ chenCount x) (small : b' ≤ restricted x) :
    primeCount x ≤ min u u' ∧ max a (max a' (max b b')) ≤ chenCount x ∧
      b < restricted x ∧ max b b' ≤ restricted x := by
  have sub : restricted x ≤ chenCount x :=
    Nat.cast_le.mpr (card_le_card (nesting x).2)
  have both := max_le right.le small
  exact ⟨le_min top cap,max_le left (max_le low (both.trans sub)),right,both⟩

def guaranteed (x : ℕ) (l r : ℝ) : ℝ :=
  max 0 (max (1.2759 * forecast x - l) (0.036 * forecast x - r))

theorem eventual (c : ChenLi) (s : LiLiu) :
    ∀ᶠ x : ℕ in atTop, ∀ l r : ℝ, allProducts x ≤ l → splitProducts x ≤ r →
      guaranteed x l r ≤ primeCount x := by
  filter_upwards [c,s] with x a b l r f g
  exact transfer a b.le f g

/-- Bounds for a cumulative count up to y and up to x give a witness
in the difference once they cross. This uses a strict crossing. -/
theorem extract {x y : ℕ} {u v : ℝ} (low : v ≤ primeCount x)
    (high : primeCount y ≤ u) (cross : u < v) :
    ∃ p ∈ twins x, y < p := by
  by_contra! h
  have sub : twins x ⊆ twins y := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a).1,h p hp⟩,b⟩
  have le : primeCount x ≤ primeCount y :=
    Nat.cast_le.mpr (card_le_card sub)
  exact cross.not_ge ((low.trans le).trans high)

/-- A sufficient new input concerns products, not the primality of twins.
Each estimate can win on different intervals. -/
def Crossing (ε : ℝ) : Prop :=
  ∀ k : ℕ, ∃ x y : ℕ, k < y ∧ y < x ∧ ∃ l r : ℝ,
    allProducts x ≤ l ∧ splitProducts x ≤ r ∧
      (3.203+ε)*forecast y < guaranteed x l r

theorem combined (p : Pascadi) (c : ChenLi) (s : LiLiu)
    {ε : ℝ} (pos : 0 < ε) (new_input : Crossing ε) :
    PaperLib.Nat.TwinPrimeConjecture := by
  rw [TwinSpecification.unbounded]
  intro B
  obtain ⟨k,hi⟩ := eventually_atTop.mp (p ε pos)
  obtain ⟨j,lo⟩ := eventually_atTop.mp (eventual c s)
  obtain ⟨x,y,a,b,l,r,f,g,w⟩ := new_input (B+k+j)
  obtain ⟨t,m,u⟩ := extract (lo x (by omega) l r f g) (hi y (by omega)) w
  exact ⟨t,by omega,(mem_filter.mp m).2⟩

#print axioms retain
#print axioms eventual
#print axioms combined
end
end PrimeWindows.Benchmark
