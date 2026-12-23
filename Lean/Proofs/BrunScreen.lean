module
public import BrunCenters
public import VariableScreen
public import CountExchange
public import Wheel4096

@[expose] public section


/-! Price only those recorded pairs that are absent from the genuine
Brun sum. This keeps the position information in the recorded sum.
The two-sided inequality also bounds the number of false pairs from
an independent enclosure of the reciprocal sum. -/
namespace PrimeWindows.Benchmark
open Brun Finset SieveKit ShiftTest ShiftTransfer SingleBase.Pom Classical
noncomputable section

def recordedMass (X : ℕ) (s : Screen) :=
  ∑ p ∈ paired X s, weight (p+1)

def falseMass (X : ℕ) (s : Screen) :=
  recordedMass X s - (partialSum (2*X+2) - partialSum (X+2))

theorem genuineMass (X : ℕ) :
    (∑ p ∈ (band X).filter Twins, weight (p+1)) =
      partialSum (2*X+2) - partialSum (X+2) := by
  rw [← add_block (a:=X+2) (b:=2*X+2) (by omega),add_sub_cancel_left]
  refine sum_bij (fun p _ => p+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨w,a,b⟩ := mem_filter.mp hp
    have l := inside.mp w
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_⟩
    simp only [TwinsAt,Nat.add_sub_cancel]
    exact ⟨a,b⟩
  · intro p _ q _ h
    exact Nat.add_right_cancel h
  intro i hi
  obtain ⟨w,a,b⟩ := mem_filter.mp hi
  have l := mem_Ico.mp w
  refine ⟨i-1,mem_filter.mpr ⟨inside.mpr (by omega),a,?_⟩,by omega⟩
  rw [show i-1+2=i+1 by omega]
  exact b

theorem falseMass_sum {X : ℕ} (hx : 3 ≤ X) (s : Screen) :
    falseMass X s = ∑ p ∈ falseStarts X s, weight (p+1) := by
  have sub : (band X).filter Twins ⊆ paired X s := by
    intro p hp
    obtain ⟨m,a,b⟩ := mem_filter.mp hp
    have z := (inside.mp m).1
    refine mem_filter.mpr ⟨m,fun i hi => ?_⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact s.safe _ (by omega) a
    · exact s.safe _ (by omega) b
  rw [falseMass,recordedMass,← genuineMass,falseStarts,sub_eq_iff_eq_add]
  exact (sum_sdiff sub).symm

theorem falseMass_price {X : ℕ} (hx : 3 ≤ X) (s : Screen) :
    2*((pairCount X s - T X : ℕ):ℝ) ≤ ((2*X+2:ℕ):ℝ) * falseMass X s ∧
      ((2*X+2:ℕ):ℝ) * falseMass X s ≤ 4*((pairCount X s - T X : ℕ):ℝ) := by
  have per (p : ℕ) (hp : p ∈ falseStarts X s) :
      2 ≤ ((2*X+2:ℕ):ℝ)*weight (p+1) ∧ ((2*X+2:ℕ):ℝ)*weight (p+1) ≤ 4 := by
    obtain ⟨l,r,_⟩ := present hp
    have a : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have b : (p:ℝ)+2 ≤ ((2*X+2:ℕ):ℝ) := by exact_mod_cast (show p+2 ≤ 2*X+2 by omega)
    have c : ((2*X+2:ℕ):ℝ) ≤ 2*(p:ℝ) := by exact_mod_cast (show 2*X+2 ≤ 2*p by omega)
    simp only [weight,Nat.cast_add p 1,Nat.cast_one,add_sub_cancel_right,
      show (p:ℝ)+1+1=(p:ℝ)+2 by ring,mul_add,← mul_div_assoc,mul_one]
    have d : 0 < (p:ℝ)+2 := by linarith
    have low := (le_div_iff₀ d).mpr (show 1*((p:ℝ)+2) ≤ ((2*X+2:ℕ):ℝ) by linarith)
    have high := (div_le_iff₀ a).mpr c
    have mono := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (2*X+2)) a
      (show (p:ℝ) ≤ (p:ℝ)+2 by linarith)
    constructor <;> linarith only [low,high,mono]
  rw [falseMass_sum hx,mul_sum,← falseSize hx]
  constructor
  · simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (fun p hp => (per p hp).1)
  · simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (fun p hp => (per p hp).2)

theorem variable_mass {X A : ℕ} {s : Screen}
    (hx : 3 ≤ X) (big : Large ↑(2*X+2:ℕ)) (lo : 2 ≤ A)
    (hi : (A:ℝ) ≤ bitRange ↑(2*X+2:ℕ)) (h : sees s A) (skip : skipsThree s) :
    50*(((2*X+2:ℕ):ℝ)*falseMass X s) < 4*budget X := by
  linarith only [(falseMass_price hx s).2,(any_base hx big lo hi h).2 skip]

/-- A block of recorded reciprocals with certified false-pair count.
The quantity is definitionally equal to massGain X in BrunExchange. -/
def screenedBlock {X : ℕ} (hx : 3 ≤ X) (s : Screen)
    (e : Bounds ((pairCount X s - T X : ℕ):ℝ)) :
    Bounds (partialSum (2*X+2)-partialSum (X+2)) := by
  have pos : 0 < ((2*X+2:ℕ):ℝ) := by positivity
  obtain ⟨l,r⟩ := falseMass_price hx s
  have a : falseMass X s ≤ 4*e.hi / ((2*X+2:ℕ):ℝ) :=
    (le_div_iff₀' pos).mpr (by linarith only [e.upper,r])
  have b : 2*e.lo / ((2*X+2:ℕ):ℝ) ≤ falseMass X s :=
    (div_le_iff₀' pos).mpr (by linarith only [e.lower,l])
  unfold falseMass at a b
  exact ⟨recordedMass X s - 4*e.hi / ((2*X+2:ℕ):ℝ),
    recordedMass X s - 2*e.lo / ((2*X+2:ℕ):ℝ),by linarith only [a],by linarith only [b]⟩

def errorsFromBlock {X : ℕ} (hx : 3 ≤ X) (s : Screen)
    (b : Bounds (partialSum (2*X+2)-partialSum (X+2))) :
    Bounds ((pairCount X s - T X : ℕ):ℝ) := by
  obtain ⟨l,r⟩ := falseMass_price hx s
  unfold falseMass at l r
  have pos : 0 ≤ ((2*X+2:ℕ):ℝ) := by positivity
  exact ⟨((2*X+2:ℕ):ℝ)*(recordedMass X s-b.hi)/4,
    ((2*X+2:ℕ):ℝ)*(recordedMass X s-b.lo)/2,
    by linarith only [r,mul_le_mul_of_nonneg_left b.upper pos],
    by linarith only [l,mul_le_mul_of_nonneg_left b.lower pos]⟩

theorem screened4096 {X : ℕ} {s : Screen} (size : 2*X+2 = 2^4096) (hx : 3 ≤ X)
    (test : SingleBase.usesTwo s) (skip : skipsThree s) :
    0 ≤ falseMass X s ∧ falseMass X s ≤ 24/2^42 := by
  obtain ⟨l,r⟩ := falseMass_price hx s
  have pos : 0 < ((2*X+2:ℕ):ℝ) := by positivity
  have k : (2:ℝ)^42*((pairCount X s - T X : ℕ):ℝ) ≤ 6*((2*X+2:ℕ):ℝ) := by
    exact_mod_cast SingleBase.PrimeTickets.wheel_pairs4096 size hx test skip
  constructor
  · apply nonneg_of_mul_nonneg_right _ pos
    exact le_trans (by positivity) l
  apply le_of_mul_le_mul_left _ pos
  linarith only [k,r]

#print axioms falseMass_price
#print axioms screened4096
#print axioms errorsFromBlock
#print axioms variable_mass
end
end PrimeWindows.Benchmark
