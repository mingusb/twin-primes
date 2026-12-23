module
public import CountExchange
public import GapRecord

@[expose] public section


/-! Count starting primes once, even if more than one prime is nearby.
The gap theorem supplies a nearby prime in unbounded windows. Subtracting
a proved upper bound for starts without a twin is necessary. -/
namespace PrimeWindows.Benchmark
open PrimeWindows.Gap Finset ShiftTest Classical
noncomputable section

def near (d x : ℕ) :=
  (band x).filter (fun p => p.Prime ∧ ∃ q : ℕ, p < q ∧ q ≤ p+d ∧ q.Prime)

def misses (d x : ℕ) := (near d x) \ ((band x).filter Twins)

theorem split_near {d : ℕ} (hd : 2 ≤ d) (x : ℕ) :
    ((near d x).card:ℝ) = ((misses d x).card:ℝ) + T x := by
  have sub : (band x).filter Twins ⊆ near d x := by
    intro p hp
    obtain ⟨l,a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨l,a,p+2,by omega,by omega,b⟩
  unfold T misses
  exact_mod_cast (card_sdiff_add_card_eq_card sub).symm

def fromNearby {d x : ℕ} (hd : 2 ≤ d)
    (all : Bounds ((near d x).card:ℝ)) (other : Bounds ((misses d x).card:ℝ)) :
    Window x := (all.difference other (split_near hd x)).nonnegative (by positivity)

def boundMisses {d x : ℕ} (hd : 2 ≤ d) (all : Bounds ((near d x).card:ℝ))
    (tw : Window x) : Bounds ((misses d x).card:ℝ) :=
  (all.difference tw ((split_near hd x).trans (add_comm _ _))).nonnegative (by positivity)

/-- Song and Yue supply this input only at d = 176. -/
theorem gaps_supply {d : ℕ} (g : RecursWithin d) (k : ℕ) :
    ∃ x > k, 1 ≤ ((near d x).card:ℝ) := by
  obtain ⟨p,hp,q,⟨a,b,lt,_⟩,dist⟩ := g (k+2)
  have m : p ∈ near d (p-1) :=
    mem_filter.mpr ⟨inside.mpr (by omega),a,q,lt,by omega,b⟩
  exact ⟨p-1,by omega,by exact_mod_cast (Nat.succ_le_of_lt (card_pos.mpr ⟨p,m⟩))⟩

theorem measured_gap (g : DHL 38) (k : ℕ) :
    ∃ x > k, 1 - ((misses 176 x).card:ℝ) ≤ (T x:ℝ) := by
  obtain ⟨x,h,w⟩ := gaps_supply (gap176 g) k
  rw [split_near (by decide : 2 ≤ 176)] at w
  exact ⟨x,h,by linarith⟩

/-- The reverse direction also gives a precise obstruction. If the
conjecture fails then the larger-gap result still has witnesses. Every
sufficiently late witness must be accounted for by the other starts. -/
theorem other_starts (g : DHL 38) (no : ¬PaperLib.Nat.TwinPrimeConjecture) (k : ℕ) :
    ∃ x > k, 1 ≤ (misses 176 x).card := by
  rw [TwinSpecification.unbounded] at no
  push Not at no
  obtain ⟨b,none⟩ := no
  obtain ⟨x,kx,h⟩ := measured_gap g (k+b)
  have z : T x = 0 := by
    by_contra! nz
    obtain ⟨p,xp,_,a,c⟩ := (count_pos x).mp (Nat.pos_of_ne_zero nz)
    exact none p (by omega) a c
  rw [z,Nat.cast_zero] at h
  exact ⟨x, by omega,by exact_mod_cast (sub_nonpos.mp h)⟩

#print axioms split_near
#print axioms measured_gap
#print axioms other_starts
end
end PrimeWindows.Benchmark
