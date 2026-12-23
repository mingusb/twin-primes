module
public import CountExchange

@[expose] public section


/-! Each literature input can be replaced independently. Coefficients are
applied to the same forecast and only at their own justified endpoints. -/
namespace PrimeWindows.Benchmark
open ShiftTest Finset Filter
noncomputable section

def CountLimit (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, primeCount x ≤ (a+ε)*forecast x

def LargePool (b : ℝ) := ∀ᶠ x : ℕ in atTop, b*forecast x ≤ chenCount x
def SmallPool (c : ℝ) := ∀ᶠ x : ℕ in atTop, c*forecast x ≤ restricted x

theorem published (a : Pascadi) (b : ChenLi) (c : LiLiu) :
    CountLimit 3.203 ∧ LargePool 1.2759 ∧ SmallPool 0.036 :=
  ⟨a,b,c.mono fun _ h => h.le⟩

/-- Two observations with a common subpopulation. Improving any of the
five inputs can constrain all the others through the same twin count. -/
structure Populations (x : ℕ) where
  twins : Bounds (primeCount x)
  total : Bounds (chenCount x)
  small : Bounds (restricted x)
  composites : Bounds (allProducts x)
  few : Bounds (splitProducts x)

def Populations.update {x : ℕ} (p : Populations x) : Populations x :=
  let first := p.composites.balance p.twins p.total (all_mass x)
  let second := p.few.balance p.twins p.small (split_mass x)
  let tw := first.2.1.merge second.2.1
  let left := first.1.balance tw first.2.2 (all_mass x)
  let right := second.1.balance tw second.2.2 (split_mass x)
  ⟨tw,left.2.2,right.2.2,left.1,right.1⟩

theorem Populations.tighter {x : ℕ} (p : Populations x) :
    p.update.twins.Refines p.twins ∧ p.update.total.Refines p.total ∧
    p.update.small.Refines p.small ∧ p.update.composites.Refines p.composites ∧
    p.update.few.Refines p.few := by
  simp only [update,Bounds.Refines,Bounds.balance,Bounds.merge]
  repeat' first | apply And.intro | exact le_rfl | apply le_max_of_le_left | apply min_le_of_left_le

/-- Transfer a bound on one part of the composite population to the other.
The count difference contains no twin term. -/
theorem missing_part (x : ℕ) :
    allProducts x = splitProducts x + (chenCount x - restricted x) := by
  rw [all_mass,split_mass]
  ring

def fewFromAll {x : ℕ} (c : Bounds (allProducts x))
    (drop : Bounds (chenCount x - restricted x)) : Bounds (splitProducts x) :=
  c.difference drop ((missing_part x).trans (add_comm _ _))

def productsFromFew {x : ℕ} (r : Bounds (splitProducts x))
    (drop : Bounds (chenCount x - restricted x)) : Bounds (allProducts x) :=
  r.sum drop (missing_part x)

def credit (a b c ε : ℝ) (x : ℕ) (l r : ℝ) :=
  max 0 (max (b*forecast (2*x)-l) (c*forecast (2*x)-r) - (a+ε)*forecast x)

theorem receive {a b c ε : ℝ} (p : CountLimit a) (left : LargePool b)
    (right : SmallPool c) (pos : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ l r : ℝ, allProducts (2*x) ≤ l → splitProducts (2*x) ≤ r →
      credit a b c ε x l r ≤ (T x : ℝ) := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp left
  obtain ⟨j,hj⟩ := eventually_atTop.mp right
  filter_upwards [p ε pos,eventually_ge_atTop (i+j)] with x upper big l r hl hr
  have bound := transfer (hi (2*x) (by omega)) (hj (2*x) (by omega)) hl hr
  have mid := (le_max_right _ _).trans bound
  rw [window] at mid
  exact max_le (Nat.cast_nonneg _) (by linarith only [upper,mid])

/-- A better upper coefficient reduces the twin count needed at the later
cutoff. A better lower estimate for either pool increases the credit. -/
theorem credit_improves {x : ℕ} {a b c ε l r a' b' c' l' r' : ℝ}
    (f : 0 ≤ forecast x) (g : 0 ≤ forecast (2*x))
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c ≤ c') (hl : l' ≤ l) (hr : r' ≤ r) :
    credit a b c ε x l r ≤ credit a' b' c' ε x l' r' :=
  max_le_max le_rfl (sub_le_sub
    (max_le_max (sub_le_sub (mul_le_mul_of_nonneg_right hb g) hl)
      (sub_le_sub (mul_le_mul_of_nonneg_right hc g) hr))
    (mul_le_mul_of_nonneg_right (add_le_add_left ha ε) f))

theorem from_credit {a b c ε : ℝ} (p : CountLimit a) (left : LargePool b)
    (right : SmallPool c) (pos : 0 < ε)
    (improvement : ∀ k : ℕ, ∃ x > k, ∃ l r : ℝ,
      allProducts (2*x) ≤ l ∧ splitProducts (2*x) ≤ r ∧ 0 < credit a b c ε x l r) :
    PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨i,h⟩ := eventually_atTop.mp (receive p left right pos)
  apply closeWindows
  intro k
  obtain ⟨x,hx,l,r,hl,hr,rise⟩ := improvement (k+i)
  exact ⟨x,by omega,⟨_,_,h x (by omega) l r hl hr,le_rfl⟩,rise⟩

#print axioms Populations.tighter
#print axioms credit_improves
#print axioms from_credit
end
end PrimeWindows.Benchmark
