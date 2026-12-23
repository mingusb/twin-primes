import DirectTolerant
import BrunInputs
import BrunBuckets

namespace PrimeWindows.Brun.Endpoint
open Finset PrimeWindows.checks Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

open Table19
def omissions := missedIn (expand dFull0) + missedIn (expand dFull1)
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

theorem can_miss :
    extraCap 148552689 + 1.834700669442 + 0.2344526767 < 2.0760116452 ∧
    2.0760116452 < extraCap 148552690 + 1.834700669442 + 0.2344526767 := by
  norm_num [extraCap]

private theorem meter {r : ℝ} (t : 1.8347006694411 < r ∧ r < 1.8347006694417) :
    (1834700669441/10^12 ≤ r ∧ r ≤ 1834700669442/10^12) ∧
      1.834700669440993276601859687833 < r ∧ r < 1.834700669509110864418642803851 := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [t.1,t.2]

theorem prefix_bounds (h : Compensated.Reported) : Prefix17 :=
  (meter (Compensated.reading h)).1

private theorem summary {a b r : ℝ}
    (p : 1.8347006694411 < a ∧ a < 1.8347006694417)
    (z : a+0.007101027607966723398140312167 ≤ b ∧
      b ≤ a+r+0.006858298990889135581357196149) :
    1.84180169704906 < b ∧ (r ≤ 0.2344526767 → b < 2.0760116452) := by
  exact ⟨by linarith only [p.1,z.1],fun e => by linarith only [p.2,z.2,e]⟩

theorem prefix_target (h : Compensated.Reported) (m : Positions)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) :
    1.84180169704906 < brun ∧ (common ≤ 0.2344526767 → brun < 2.0760116452) :=
  @summary (partialSum (10^17)) brun common (Compensated.reading h) (shifted m x y)
#print axioms prefix_target
#print axioms upper_receipt

end
end PrimeWindows.Brun.Endpoint
