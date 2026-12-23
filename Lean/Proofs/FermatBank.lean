module
public import ModularContrast
public import OddPopulation
public import Retention

@[expose] public section


/-! A new screen has to prove it keeps primes. The compulsory test lets
each list use a common error estimate, regardless of its length, order
or choice at each scale. The floor plugs directly into SieveKit. -/
namespace SingleBase.Bank
open SieveKit ShiftTransfer SieveFusion ShiftTest Filter
open scoped Topology

def guard (more : List Screen) := requireAll (fermat 2 :: more)

theorem enforced (more : List Screen) : usesTwo (guard more) := by
  intro n hn h
  exact just_two n hn ((List.all_eq_true.mp h) _ List.mem_cons_self)

def tally (X : ℕ) (more : List Screen) := pairCount X (guard more)

def floor {X a : ℕ} (hx : 3 ≤ X) (room : 2^(a+3*a*a) ≤ 2*X+2)
    (more : List Screen) : SieveKit.Floor X where
  value := tally X more - ((4*(Nat.log 2 (2*X+2)+1)+8)*(2*X+2))/2^a
  valid := by
    apply Nat.sub_le_iff_le_add.mpr
    rw [add_comm]
    apply Nat.sub_le_iff_le_add.mp
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (pair (enforced more) hx room (Nat.lt_pow_succ_log_self (by decide) _).le).2

def plugin (a : ℕ) (extra : ℕ → List Screen) : Method :=
  restricted (fun X => 2^(a+3*a*a) ≤ 2*X+2) (fun X h e => floor h e (extra X))

theorem same_limit (extra : ℕ → List Screen) (m : ℕ) (L : ℝ) :
    Tendsto (normalized m (fun X => tally X (extra X))) atTop (𝓝 L) ↔
    Tendsto (normalized m T) atTop (𝓝 L) :=
  equivalent (fun X => guard (extra X)) (Eventually.of_forall fun _ => enforced _) _ _

def supplied (c m : ℕ) : Prop :=
  ∀ b : ℕ, ∃ X > b, ∃ extra : List Screen, X ≤ (Nat.log 2 X)^m * tally X extra * c

theorem close {c m : ℕ} (input : supplied c m) : PaperLib.Nat.TwinPrimeConjecture := by
  apply finish c m
  intro b
  obtain ⟨X,h,extra,e⟩ := input b
  exact ⟨X,h,guard extra,enforced extra,e⟩

#print axioms same_limit
#print axioms close
end SingleBase.Bank
