module
public import DirectTolerant
public import BrunInputs
public import BrunBuckets

@[expose] public section


namespace PrimeWindows.Brun.Endpoint
open Finset PrimeWindows.checks Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

open Table19
def highStart : Prop := partialSum (10^17) ≤ 1.834700669442
def extraCap (n : ℝ) : ℝ :=
  0.006858296086946209851500326200 + (20000000000001/10^30)*n

theorem cap_algebra {a b c z x y : ℝ}
    (h : 10^30*(b-a)+(0:ℝ) ≤ 3747791477692434876522459814 + 20000000000001*x)
    (g : 10^30*(c-b)+242767641135786986578131721 ≤
         3353272250389561961555998107 + 20000000000001*y)
    (p : a ≤ z) :
    c ≤ z + extraCap (x+y) := by unfold extraCap; linarith only [h,g,p]

theorem cancel {a b c d : ℝ} (h : b ≤ c + d) :
    a ≤ a-b+c+d := by linarith only [h]

theorem upper_receipt {s t : Book} (hs : FirstVerified s) (ht : SecondVerified t)
    (X : direct s = (3747791477692434876522459814,0))
    (Yp : direct t = (3353272250389561961555998107,242767641135786986578131721)) :
    brun ≤ common + partialSum (10^17) + extraCap (missedIn (expand s) + missedIn (expand t) : ℕ) := by
  have h := direct_estimate hs le_rfl (by decide)
  have m := direct_estimate ht (by decide) le_rfl
  rw [X] at h
  rw [Yp] at m
  simp only [unit,K,Nat.cast_pow,Nat.cast_zero,Nat.cast_ofNat] at h m
  have e := cap_algebra h m (sub_le_self _ (prefix_nonneg _))
  rw [Nat.cast_add]
  change finiteRemainder ≤ _ at e
  rw [common,smooth_sum.tsum_eq,smoothPart]
  exact cancel e





#print axioms upper_receipt

end
end PrimeWindows.Brun.Endpoint
