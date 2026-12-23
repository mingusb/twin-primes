import Shared64

/-! A new safe test can certify composites even on rows outside the
accepted pairs. Charge all deleted integers once, subtract exactly the
pairs lost, and retain the weights of those individual pairs. -/
namespace PrimeWindows.Gap
open PrimeWindows.Benchmark PrimeWindows.Brun Finset SieveKit SieveFusion ShiftTransfer ShiftTest SingleBase
noncomputable section

def Tightens (t u : Screen) : Prop := ∀ n, 3 < n → u.keep n = true → t.keep n = true

def deleted (x N : ℕ) (t u : Screen) :=
  (Ioc x N).filter fun n => t.keep n = true ∧ u.keep n ≠ true

def lostPairs (x : ℕ) (t u : Screen) := Pom.paired x t \ Pom.paired x u

def lostWeight (x : ℕ) (t u : Screen) := ∑ p ∈ lostPairs x t u, Brun.weight (p+1)

def displaced (u : Screen) (p : ℕ) := if u.keep p then p+2 else p

theorem all_tighten (rs : List Screen) {t : Screen} (h : t ∈ rs) :
    Tightens t (requireAll rs) := fun _ _ ok => List.all_eq_true.mp ok _ h

theorem delete_balance {x : ℕ} {t u : Screen} (big : 3 ≤ x) (step : Tightens t u) (N : ℕ) :
    (deleted x N t u).card + (bandErrors u x N).card = (bandErrors t x N).card := by
  have sub : bandErrors u x N ⊆ bandErrors t x N := by
    intro n h
    obtain ⟨v,k,q⟩ := mem_filter.mp h
    have h := (mem_Ioc.mp v).1
    exact mem_filter.mpr ⟨v,step n (by omega) k,q⟩
  have eq : deleted x N t u = bandErrors t x N \ bandErrors u x N := by
    ext n
    constructor
    · intro h
      obtain ⟨v,k,q⟩ := mem_filter.mp h
      have l := (mem_Ioc.mp v).1
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨v,k,fun p => q (u.safe n (by omega) p)⟩,
        fun y => q (mem_filter.mp y).2.1⟩
    intro h
    obtain ⟨z,w⟩ := mem_sdiff.mp h
    obtain ⟨v,k,q⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨v,k,fun y => w (mem_filter.mpr ⟨v,y,q⟩)⟩
  rw [eq]
  exact card_sdiff_add_card_eq_card sub

theorem pair_sub {x : ℕ} {t u : Screen} (big : 3 ≤ x) (step : Tightens t u) :
    Pom.paired x u ⊆ Pom.paired x t := by
  intro n h
  obtain ⟨v,k⟩ := mem_filter.mp h
  have l := (mem_Ioc.mp v).1
  exact mem_filter.mpr ⟨v,fun i hi => step (n+i) (by omega) (k i hi)⟩

theorem lost_balance {x : ℕ} {t u : Screen} (big : 3 ≤ x) (step : Tightens t u) :
    (lostPairs x t u).card + (pairCount x u - T x) = pairCount x t - T x := by
  have e : (lostPairs x t u).card + pairCount x u = pairCount x t :=
    card_sdiff_add_card_eq_card (pair_sub big step)
  have := (pair_bounds big u).1
  omega

theorem lost_mass {x : ℕ} {t u : Screen} (big : 3 ≤ x) (step : Tightens t u) :
    lostWeight x t u + falseMass x u = falseMass x t := by
  rw [falseMass,falseMass,← add_sub_assoc]
  exact congrArg (fun r => r - _) (sum_sdiff (pair_sub big step) (f:=fun p => Brun.weight (p+1)))

theorem deleted_witness {x N : ℕ} {t u : Screen} (top : 2*x+2 ≤ N) {p : ℕ}
    (h : p ∈ lostPairs x t u) :
    displaced u p ∈ deleted x N t u := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨v,k⟩ := mem_filter.mp a
  obtain ⟨l,r⟩ := mem_Ioc.mp v
  unfold displaced
  split
  · rename_i e
    refine mem_filter.mpr ⟨mem_Ioc.mpr (by omega),k 2 (by simp),fun y => b ?_⟩
    refine mem_filter.mpr ⟨v,fun i hi => ?_⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact e
    exact y
  · rename_i e
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),k 0 (by simp),e⟩

theorem no_overlap {x : ℕ} {t u : Screen} (big : 3 ≤ x) (skip : Pom.skipsThree t) :
    Set.InjOn (displaced u) (↑(lostPairs x t u) : Set ℕ) := by
  have residue (p : ℕ) (hp : p ∈ lostPairs x t u) : p%3 = 2 := by
    obtain ⟨v,k⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    have l := (mem_Ioc.mp v).1
    have a := skip p (by omega) (k 0 (by simp))
    have b := skip (p+2) (by omega) (k 2 (by simp))
    omega
  intro p hp q hq e
  have a := residue p hp
  have b := residue q hq
  unfold displaced at e
  split at e <;> split at e <;> omega

theorem saved {x N : ℕ} {t u : Screen} (big : 3 ≤ x) (top : 2*x+2 ≤ N)
    (skip : Pom.skipsThree t) :
    (lostPairs x t u).card ≤ (deleted x N t u).card :=
  card_le_card_of_injOn (displaced u) (fun _ => deleted_witness top) (no_overlap big skip)

/-- The weaker screen may still have overlapping pairs. In that case
the lost-pair term on the right can exceed the deleted count. -/
theorem screen_refund {x N : ℕ} {t u : Screen} {s : Finset ℕ}
    (big : 3 ≤ x) (sub : s ⊆ band x) (top : 2*x+156 ≤ N)
    (step : Tightens t u) (skip : Pom.skipsThree u) :
    (pairCount x t - T x) + freeTotal x u s + (deleted x N t u).card ≤
      (bandErrors t x N).card + (lostPairs x t u).card := by
  have := shared big sub top skip
  have := lost_balance big step
  have := delete_balance big step N
  omega

theorem refund_net {x N : ℕ} {t u : Screen} {s : Finset ℕ}
    (big : 3 ≤ x) (sub : s ⊆ band x) (top : 2*x+156 ≤ N)
    (step : Tightens t u) (skip : Pom.skipsThree t) :
    (pairCount x t - T x) + freeTotal x u s +
      ((deleted x N t u).card - (lostPairs x t u).card) ≤ (bandErrors t x N).card := by
  have h := screen_refund big sub top step (fun n l k => skip n l (step n l k))
  have a := saved (u:=u) big (show 2*x+2 ≤ N by omega) skip
  omega

theorem brun_refund {x N : ℕ} {t u : Screen} {s : Finset ℕ}
    (big : 3 ≤ x) (sub : s ⊆ band x) (top : 2*x+156 ≤ N)
    (step : Tightens t u) (skip : Pom.skipsThree u) :
    ((2*x+2:ℕ):ℝ) * (falseMass x t - lostWeight x t u) +
      4*((freeTotal x u s:ℝ) + (deleted x N t u).card) ≤ 4*(bandErrors t x N).card := by
  have v := shared big sub top skip
  have b : (pairCount x u - T x) + freeTotal x u s + (deleted x N t u).card ≤
      (bandErrors t x N).card := by have := delete_balance big step N; omega
  have r := Nat.cast_le (α:=ℝ) |>.mpr b
  rw [Nat.cast_add,Nat.cast_add] at r
  rw [← lost_mass big step,add_sub_cancel_left]
  linarith only [r,(falseMass_price big u).2]

set_option exponentiation.threshold 8192

theorem refund64 {x : ℕ} {t u : Screen} {s : Finset ℕ}
    (low : 2^4095 ≤ 2*x+2) (high : 2*x+156 ≤ 2^4097)
    (big : 3 ≤ x) (sub : s ⊆ band x)
    (test : usesTwo t) (step : Tightens t u) (skip : Pom.skipsThree u) :
    5*2^64 * ((pairCount x u - T x) + freeTotal x u s + (deleted x (2*x+156) t u).card) ≤
      4*(2*x+2) := by
  have a := shared big sub (le_refl (2*x+156)) skip
  have b := delete_balance big step (2*x+156)
  have inc : bandErrors t x (2*x+156) ⊆ errs t (2*x+2+154) := by
    intro n h
    obtain ⟨i,v⟩ := mem_filter.mp h
    have := mem_Ioc.mp i
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),v⟩
  apply le_trans _ (PrimeTickets.margin64 test low (by omega))
  exact Nat.mul_le_mul_left _ (le_trans (by omega) (card_le_card inc))

#print axioms delete_balance
#print axioms lost_mass
#print axioms saved
#print axioms refund_net
#print axioms brun_refund
#print axioms refund64
end
end PrimeWindows.Gap
