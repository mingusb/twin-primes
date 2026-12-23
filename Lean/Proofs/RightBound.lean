module
public import RightCarry

@[expose] public section


namespace PrimeWindows.Brun.Running.Extra
open Finset PrimeWindows.checks Real Endpoint Table19
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {d e : ℝ}

def totalCost (d e : ℝ) := 2*(10*d+e)/10^18
def coarse : ℝ := 0.007101023021782953990807654414

private theorem arithmetic {a b c d e : ℝ}
    (h : (3747754111101069318182838153:ℝ) ≤ 10^30*(b-a+d*(2/10^17)))
    (k : (3353268910681884672624816261:ℝ) ≤ 10^30*(c-b+e*(2/10^18))) :
    a+coarse-totalCost d e ≤ c := by unfold coarse totalCost; linarith only [h,k]

theorem paired {s t : Book} (hs : FirstVerified s) (ht : SecondVerified t)
    (xs : rightPrice s = 3747754111101069318182838153)
    (xt : rightPrice t = 3353268910681884672624816261)
    (u : Over (10^17) s d) (v : Over (10^18) t e) :
    partialSum (10^17)+coarse-totalCost d e ≤ partialSum (10^19) := by
  have h := lower_balance hs u
  have k := lower_balance ht v
  rw [xs] at h
  rw [xt] at k
  simp only [K,price,Nat.cast_pow,Nat.cast_ofNat] at h k
  exact arithmetic h k

def stop : ℕ := 10^19+60*10^12
def nPairs := (centers (10^19) stop).card
def earned (n : ℕ) : ℝ := (n:ℝ)*(2/10000060000000000000)
theorem extra {n : ℕ} (w : n ≤ nPairs) :
    partialSum (10^19)+earned n ≤ brun := by
  have p : price stop = 2/10000060000000000000 := by norm_num [price,stop]
  have q := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w)
    (show 0 ≤ price stop by rw [p]; positivity)
  have t := q.trans (lower (a:=10^19) (b:=stop) (by decide))
  rw [p] at t
  exact (le_sub_iff_add_le'.mp t).trans (includes _)

def offer (n : ℕ) (D : ℝ) : ℝ :=
  1.834700669441 + coarse - 2*D/10^18 + earned n

theorem numeric (n : ℕ) :
    (1.84180169704896 < offer n 0 ↔ 22931022816 ≤ n) ∧
    (1.84180170 < offer n 0 ↔ 37686311347 ≤ n) := by
  unfold offer coarse earned
  constructor
  · constructor
    · intro h
      by_contra! t
      have l : (n:ℝ) ≤ 22931022815 := by exact_mod_cast (by omega : n ≤ 22931022815)
      linarith only [h,l]
    · intro h
      have : (22931022816:ℝ) ≤ n := by exact_mod_cast h
      linarith only [this]
  · constructor
    · intro h
      by_contra! t
      have l : (n:ℝ) ≤ 37686311346 := by exact_mod_cast (by omega : n ≤ 37686311346)
      linarith only [h,l]
    · intro h
      have : (37686311347:ℝ) ≤ n := by exact_mod_cast h
      linarith only [this]

#print axioms numeric
#print axioms extra
#print axioms paired

end
end PrimeWindows.Brun.Running.Extra
