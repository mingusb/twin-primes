module
public import BrunFlowLow

@[expose] public section


namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open Table19

def price (d e i j : ℝ) := 1.473*(10*d+e)+0.886*(10*i+j)

theorem weighted {s t : Book} {d e i j : ℝ}
    (v : FirstVerified s) (w : SecondVerified t)
    (f : Room s) (g : Room t) (p : upperMoments)
    (r : Budget (10^17) s d i) (q : Budget (10^18) t e j) :
    0.007101027607966723398140312167 ≤ partialSum (10^19)-partialSum (10^17)
      + price d e i j / 10^18 := by
  have a := invoice_low (a:=10^17) (t:=first.u) v (by decide) constants.1 f r
  have b := invoice_low (a:=10^18) (t:=second.u) w (by decide) constants.2 g q
  unfold price
  have x : (bothPrimes (10^18):ℝ) ≤ (bothPrimes (10^17):ℝ) + first.mass :=
    by exact_mod_cast p.1
  have y : (bothPrimes (10^19):ℝ) ≤ (bothPrimes (10^18):ℝ) + second.mass :=
    by exact_mod_cast p.2
  rw [show 10*(10:ℕ)^17=10^18 by decide] at a
  rw [show 10*(10:ℕ)^18=10^19 by decide] at b
  simp only [first,second,weightFee,K,Nat.cast_pow,Nat.cast_ofNat] at a b x y
  generalize bothPrimes (10^17) = X at x a
  generalize bothPrimes (10^18) = Y at x y a b
  generalize bothPrimes (10^19) = Z at y b
  generalize partialSum (10^17) = i at a ⊢
  generalize partialSum (10^18) = j at a b
  generalize partialSum (10^19) = k at b ⊢
  linarith only [a,b,x,y]


/-- The baseline comparison, without either the prefix or the analytic tail. -/
theorem signed {d e i j : ℝ} (p : upperMoments)
    (x : Budget (10^17) dFull0 d i) (y : Budget (10^18) dFull1 e j) :
    0.007101027607966723398140312167 ≤ partialSum (10^19)-partialSum (10^17)
      + price d e i j / 10^18 :=
  weighted okFull0 okFull1 room_first room_second p x y

private theorem cap {d e i j a b : ℝ}
    (t : 0.007101027607966723398140312167 ≤ b-a + price d e i j / 10^18) :
    (1.834700669441 ≤ a → price d e i j ≤ 6723.398 → 1.84180169704896 < b) ∧
    (1.83470066944120276 ≤ a → price d e i j ≤ 209483.398 → 1.84180169704896 < b) := by
  constructor <;> intro k l <;> linarith only [k,l,t]

attribute [local irreducible] partialSum Compensated.pairs Sample.Four

theorem trade {d e i j : ℝ} (p : upperMoments)
    (x : Budget (10^17) dFull0 d i) (y : Budget (10^18) dFull1 e j) :
    (1.834700669441 ≤ partialSum (10^17) → price d e i j ≤ 6723.398 →
       1.84180169704896 < brun) ∧
    (Sample.Four → price d e i j ≤ 209483.398 → 1.84180169704896 < brun) := by
  have z := cap (signed p x y)
  exact ⟨fun h k => (z.1 h k).trans_le (includes _),
         fun h k => (z.2 (Sample.precise h).1.le k).trans_le (includes _)⟩



end
end PrimeWindows.Brun.Running
