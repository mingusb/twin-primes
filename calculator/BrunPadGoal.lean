import BrunPadTotal
import BrunRead

namespace PrimeWindows.Brun.Repair
open Finset PrimeWindows.checks Real Sample
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

open Table19 Compensated
def over (s t : Book) := 10*extra (expand s) + extra (expand t)
def upperMoments : Prop :=
  bothPrimes (10^18) ≤ bothPrimes (10^17) + first.mass ∧
  bothPrimes (10^19) ≤ bothPrimes (10^18) + second.mass

theorem loose {s t : Book} (v : FirstVerified s) (w : SecondVerified t)
    (f : Room s) (g : Room t) (p : upperMoments) :
    0.007101027607966723398140312167 ≤ partialSum (10^19)-partialSum (10^17)
      + 2.069/(10:ℝ)^18*over s t := by
  have a := subtotal (a:=10^17) v (by decide) (by decide) le_rfl (by decide) f
  have b := subtotal (a:=10^18) w (by decide) (by decide) le_rfl (by decide) g
  have x : (bothPrimes (10^18):ℝ) ≤ (bothPrimes (10^17):ℝ) + first.mass :=
    by exact_mod_cast p.1
  have y : (bothPrimes (10^19):ℝ) ≤ (bothPrimes (10^18):ℝ) + second.mass :=
    by exact_mod_cast p.2
  rw [over,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  simp only [first,second,fee,K,Nat.cast_pow,Nat.cast_ofNat] at a b x y
  generalize bothPrimes (10^17) = X at x a
  generalize bothPrimes (10^18) = Y at x y a b
  generalize bothPrimes (10^19) = Z at y b
  generalize partialSum (10^17) = i at a ⊢
  generalize partialSum (10^18) = j at a b
  generalize partialSum (10^19) = k at b ⊢
  linarith only [a,b,x,y]

theorem cost (p : upperMoments) :
    0.007101027607966723398140312167 ≤ partialSum (10^19)-partialSum (10^17)
      + 2.069/(10:ℝ)^18*over dFull0 dFull1 :=
  @loose dFull0 dFull1 okFull0 okFull1 room_first room_second p

private theorem algebra {x y r : ℝ} {e z : ℕ} (k :
    0.007101027607966723398140312167 ≤ y-x + 2.069/(10:ℝ)^18*e)
    (h : r ≤ x) (m : e ≤ z)
    (w : 1.84180169704896 < 0.007101027607966723398140312167 + r-2.069/10^18*z) :
    1.84180169704896 < y := by linarith only [k,h,show (e:ℝ) ≤ z by exact_mod_cast m,w]

theorem ordinary (p : upperMoments) (h : 1.834700669441 ≤ partialSum (10^17))
    (q : over dFull0 dFull1 ≤ 3249) : 1.84180169704896 < brun := by
  apply lt_of_lt_of_le _ (includes (10^19))
  have k := cost p
  generalize over dFull0 dFull1 = i at k q
  generalize partialSum (10^17) = a at h k
  generalize partialSum (10^19) = b at k ⊢
  exact algebra k h q (by norm_num)

theorem stronger (p : upperMoments) (u : 1.83470066944120276 ≤ partialSum (10^17))
    (q : over dFull0 dFull1 ≤ 101248) : 1.84180169704896 < brun := by
  apply lt_of_lt_of_le _ (includes (10^19))
  have k := cost p
  generalize over dFull0 dFull1 = i at k q
  generalize partialSum (10^17) = a at u k
  generalize partialSum (10^19) = b at k ⊢
  exact algebra k u q (by norm_num)

attribute [local irreducible] Sample.Four Compensated.pairs partialSum
theorem four (p : upperMoments) (h : PrimeWindows.Brun.Sample.Four)
    (q : over dFull0 dFull1 ≤ 101248) : 1.84180169704896 < brun :=
  stronger p (Sample.precise h).1.le q

#print axioms ordinary
#print axioms four

end
end PrimeWindows.Brun.Repair
