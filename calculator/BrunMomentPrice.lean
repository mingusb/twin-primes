import BrunJoint
import DirectCredit

namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

open Table19
attribute [local irreducible] Sample.Four Compensated.pairs partialSum common bothPrimes

/-- Effect of both signed moment changes on one endpoint, in 10⁻¹⁸ units. -/
def tax (u v : ℕ) (a b c : ℝ) : ℝ :=
  10^18 * ((b-a-first.mass)/(u:ℝ)^2+(c-b-second.mass)/(v:ℝ)^2)

def lowCost : ℝ := tax first.u second.u
  (bothPrimes (10^17)) (bothPrimes (10^18)) (bothPrimes (10^19))
def highCost : ℝ := - tax first.v second.v
  (bothPrimes (10^17)) (bothPrimes (10^18)) (bothPrimes (10^19))

theorem combined_low {s t : Book} {d e i j : ℝ}
    (v : FirstVerified s) (w : SecondVerified t)
    (f : Room s) (g : Room t)
    (r : Budget (10^17) s d i) (q : Budget (10^18) t e j) :
    0.007101027607966723398140312167 ≤ partialSum (10^19)-partialSum (10^17)
      + (price d e i j + lowCost) / 10^18 := by
  have a := invoice_low (a:=10^17) (t:=first.u) v (by decide) constants.1 f r
  have b := invoice_low (a:=10^18) (t:=second.u) w (by decide) constants.2 g q
  unfold price lowCost tax
  rw [show 10*(10:ℕ)^17=10^18 by decide] at a
  rw [show 10*(10:ℕ)^18=10^19 by decide] at b
  simp only [first,second,weightFee,K,Nat.cast_pow,Nat.cast_ofNat] at a b ⊢
  generalize bothPrimes (10^17) = X at a ⊢
  generalize bothPrimes (10^18) = Y at a b ⊢
  generalize bothPrimes (10^19) = Z at b ⊢
  generalize partialSum (10^17) = i at a ⊢
  generalize partialSum (10^18) = j at a b
  generalize partialSum (10^19) = k at b ⊢
  linarith only [a,b]



theorem combined_high {xs ys : Book} (a : FirstVerified xs) (b : SecondVerified ys)
    (x : Census (expand xs)) (y : Census (expand ys)) :
    partialSum (10^19)-partialSum (10^17) ≤
    0.007101059141884083884851725930 + highCost / 10^18 := by
  have cx := certified_coverage a x
  have cy := certified_coverage b y
  have w := (interval_bound cx lanes first_ok.2.1).2
  have q := (interval_bound cy lanes second_ok.2.1).2
  rw [(paid_book a).2] at w
  rw [(paid_book b).2] at q
  have m := congrArg (Nat.cast (R:=ℝ)) (add_mass cx)
  have n := congrArg (Nat.cast (R:=ℝ)) (add_mass cy)
  rw [Nat.cast_add] at m n
  unfold highCost tax
  generalize moment (expand xs) = S at m w
  generalize moment (expand ys) = T at n q
  generalize bothPrimes (10^17) = X at m ⊢
  generalize bothPrimes (10^18) = Y at m n ⊢
  generalize bothPrimes (10^19) = Z at n ⊢
  generalize partialSum (10^17) = i at w ⊢
  generalize partialSum (10^18) = j at w q
  generalize partialSum (10^19) = k at q ⊢
  simp only [first,second,K,Nat.cast_pow,Nat.cast_ofNat] at w q ⊢
  linarith only [w,q,m,n]

#print axioms combined_low
#print axioms combined_high

end
end PrimeWindows.Brun.Running
