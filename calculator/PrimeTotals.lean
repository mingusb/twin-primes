import PrimeScale
import RightObserved

namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600


open Running Endpoint Table19 PrimeWindows.checks
attribute [local irreducible] common brun partialSum
variable {d e b : ℝ}

theorem sharp_tail (hb : minB ≤ b) (discount : delta/b ≤ 1.320323669553)
    (hg : Lower b) (hx : Transform b) :
    common ≤ 0.234437090640462104 := by
  have s := convergent b
  apply (twinColumns s).pass (cover hb (cover_twins hb hg s))
  intro k
  have t := (s k).of_nonneg_of_le (base_nonneg b k) (under b k)
  exact (t.tsum_le_tsum (under b k) (s k)).trans (tightened hb discount (hx k))

theorem liability (x : Under (10^17) dFull0 d) (y : Under (10^18) dFull1 e)
    (p : highStart) (q : common ≤ 0.234437090640462104) :
    brun ≤ 2.075996056169408313851500326200 + 2*(10*d+e)/999999999999999990 := by
  have g := from_counts x y
  change partialSum (10^17) ≤ 1.834700669442 at p
  unfold billHigh at g
  linarith only [p,q,y.1,g]

theorem floor_only (x : Under (10^17) dFull0 d) (y : Under (10^18) dFull1 e)
    (p : highStart) (q : common ≤ 0.234437090640462104) :
    (10*d+e ≤ 7794515295843 → brun < 2.0760116452) := by
  intro a
  linarith only [a,liability x y p q]

theorem both_inputs (p : Prefix17) (x : Census (PrimeWindows.Brun.expand dFull0))
    (y : Census (PrimeWindows.Brun.expand dFull1)) (s : Extra.recorded Extra.survey)
    (q : common ≤ 0.234437090640462104) :
    (1.84180170074071235 < brun ∧ brun < 2.07599605616941) ∧
      (Positions → 1.84180170532689612 < brun ∧ brun < 2.07599605158322) := by
  have h := Extra.accurate (a:=10^17) x
  have l := Extra.accurate (a:=10^18) y
  have lo : 1.834700669441 ≤ partialSum (10^17) := p.1.trans' (by norm_num)
  have hi : highStart := p.2.trans (by norm_num)
  have r := (Extra.extended s lo h.1 l.1).trans (includes _)
  have u := liability h.2 l.2 hi q
  refine ⟨⟨by linarith only [r],by linarith only [u]⟩,?_⟩
  intro g
  have a := (Extra.moments s lo g x y).trans (includes _)
  exact ⟨by linarith only [a],by linarith only [q,tighter p g x y]⟩

#print axioms sharp_tail
#print axioms liability
#print axioms both_inputs

end
end PrimeWindows.Brun.Pole.Gu
