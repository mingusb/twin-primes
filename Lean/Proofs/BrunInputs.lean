module
public import BrunDifference

@[expose] public section


/-! Separate the two data intervals, the common starting sum and
the common smooth series. Use the two sums of positions only as
differences. No second enumeration of the twin pairs is required
to evaluate or to compare the arithmetic on the given records. -/
namespace PrimeWindows.Brun
open Table19 checks
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000


def Positions : Prop :=
  bothPrimes (10^17) + first.mass = bothPrimes (10^18) ∧
  bothPrimes (10^18) + second.mass = bothPrimes (10^19)


/-- Counts and differences alone. The starting sum cancels. -/
theorem block_estimate {xs ys : Book} (vx : FirstVerified xs) (vy : SecondVerified ys)
    (m : Positions) (x : Census (expand xs)) (y : Census (expand ys)) :
    0.007101027607966723398140312167 ≤ partialSum (10^19)-partialSum (10^17) ∧
    partialSum (10^19)-partialSum (10^17) ≤ 0.007101059141884083884851725930 := by
  have a := certified_coverage vx x
  have b := certified_coverage vy y
  have u : moment (expand xs) = first.mass :=
    Nat.add_left_cancel ((add_mass a).trans m.1.symm)
  have v : moment (expand ys) = second.mass :=
    Nat.add_left_cancel ((add_mass b).trans m.2.symm)
  have g := receipt (d:=first) a u (paid_book vx) first_ok
  have h := receipt (d:=second) b v (paid_book vy) second_ok
  norm_num [K,first,second] at g h
  constructor <;> linarith only [g.1,g.2,h.1,h.2]

private theorem plus_credit {a b c d g : ℝ}
    (upper : b-a ≤ 0.007101059141884083884851725930)
    (credit : 242760150994948303494529781 ≤ 1000000000000000000000000000000*(c-d))
    (pos : 0 ≤ d) :
    g ≤ a+(g-(b-c))+0.006858298990889135581357196149 := by
  linarith only [upper,credit,pos]

/-- The second bound is for the part left after removing the smooth
series. The values of both the prefix and the series are unrestricted. -/
theorem shifted (m : Positions)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) :
    partialSum (10^17)+0.007101027607966723398140312167 ≤ brun ∧
    brun ≤ partialSum (10^17)+common+0.006858298990889135581357196149 := by
  have d := block_estimate okFull0 okFull1 m x y
  constructor
  · exact (le_sub_iff_add_le'.mp d.1).trans (includes (10^19))
  · have c := fine_paid okFull1 y (show 10^19 ≤ Y from le_rfl)
    rw [fineFull1] at c
    have g := prefix_nonneg (10^18)
    unfold common
    rw [smooth_sum.tsum_eq]
    unfold smoothPart finiteRemainder Y
    norm_num [K] at c
    exact plus_credit d.2 c g




def smoothHi := common ≤ 0.2344526767






theorem estimated_gains (t r : ℝ) :
    (t+0.007101027607966723398140312167)-(t+0.0071010272869044313303331)
      = 0.000000000321062292067807212167 ∧
    gu r - fine r = 0.000029881239926453955572803851 :=
  ⟨by ring,difference r⟩

#print axioms shifted
#print axioms estimated_gains
end
end PrimeWindows.Brun
