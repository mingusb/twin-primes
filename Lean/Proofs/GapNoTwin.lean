module
public import Shared4096
public import FiveCredit
public import TailCancel

@[expose] public section


/-! In the contradiction for 154 there are no twins beyond the
chosen threshold. Every observed twin start must then use one of the
errors. No forecast for the true twin count is needed for this step. -/
namespace PrimeWindows.Gap
open PrimeWindows.Benchmark SieveKit ShiftTransfer ShiftTest SingleBase Finset Classical
noncomputable section

theorem no_pairs {x k : ℕ} (large : k ≤ x) (bad : ¬Close k) : T x = 0 := by
  by_contra h
  have pos : 0 < (T x:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact bad (twin_direct (Bounds.exactValue (T x:ℝ)) pos large)

theorem paid_if_no_close {x k N : ℕ} {s : Finset ℕ} {t : Screen}
    (large : k ≤ x) (bad : ¬Close k) (big : 3 ≤ x) (sub : s ⊆ band x)
    (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t) :
    pairCount x t + freeTotal x t s ≤ (bandErrors t x N).card := by
  simpa only [no_pairs large bad,Nat.sub_zero] using shared big sub top skip

structure Rates where
  count : ℝ
  free : ℝ
  all : ℝ
  pc : 0 ≤ count
  pd : 0 ≤ free
  pu : 0 ≤ all

def costIfEmpty (x : ℕ) (s : Finset ℕ) (t : Screen) (b : ℕ → ℝ)
    (wide : Bounds ((near 156 x).card:ℝ)) (short : Bounds ((near 155 x).card:ℝ))
    (p : Rates) (E : ℝ) :=
  isolatedCost s (fun n => b n-p.free*(freeInside x t n).card-p.count) t p.all +
    p.all*E + p.count*(wide.hi-max short.lo 0) + p.free*(E-pairCount x t)

theorem no_close_charge {x k N : ℕ} {s : Finset ℕ} {t : Screen} (b : ℕ → ℝ)
    (large : k ≤ x) (bad : ¬Close k) (big : 3 ≤ x) (sub : s ⊆ band x)
    (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t)
    (wide : Bounds ((near 156 x).card:ℝ)) (short : Bounds ((near 155 x).card:ℝ))
    (p : Rates) {E : ℝ} (err : ((bandErrors t x N).card:ℝ) ≤ E) :
    charge s b ≤ costIfEmpty x s t b wide short p E := by
  let w : Window x := ⟨0,0,by simp [no_pairs large bad],by simp [no_pairs large bad]⟩
  let br : Bounds (falseMass x t) := Bounds.exactValue _
  have q := (reserveBill b big sub top skip w br wide short
    p.count p.free p.all p.pc p.pd p.pu err).valid
  have h : (pairCount x t:ℝ) ≤ max 0 (max ((pairCount x t:ℝ)-w.hi)
      (((2*x+2:ℕ):ℝ)*br.lo/4)) := by
    exact le_max_of_le_right (le_max_of_le_left (by simp [w]))
  exact q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl h) p.pd))

/-- This closure uses the same normalized threshold as Song and Yue.
No conclusion about 154 is drawn until the two inequalities actually meet. -/
theorem use_joint {x k N : ℕ} {s : Finset ℕ} {t : Screen} {w : ℕ → ℝ}
    (large : k ≤ x) (big : 3 ≤ x) (sub : s ⊆ band x)
    (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t)
    (wide : Bounds ((near 156 x).card:ℝ)) (short : Bounds ((near 155 x).card:ℝ))
    (p : Rates) {E : ℝ} (err : ((bandErrors t x N).card:ℝ) ≤ E)
    (obs : Supports k s w) (rs : List Screen)
    (gain : costIfEmpty x s t w wide short p E - emptyFloor s w rs ≤
       0.000006605 * ∑ n ∈ s, w n) : Close k := by
  by_contra bad
  have late (n : ℕ) (hn : n ∈ s) : 3 < n := big.trans_lt (inside.mp (sub hn)).1
  have bound := no_close_charge w large bad big sub top skip wide short p err
  have floor := screen_lower rs late obs.2.1
  exact bad (use_net obs ((sub_le_sub bound floor).trans gain))

#print axioms paid_if_no_close
#print axioms no_close_charge
#print axioms use_joint
end
end PrimeWindows.Gap
