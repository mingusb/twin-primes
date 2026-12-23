module
public import BrunRetain
public import BrunTail

@[expose] public section


/-! Brun’s constant from a prefix, two exact first moments and the block counts. The choice of either tilt is free. -/
namespace PrimeWindows.Brun
open Finset

structure Receipt where
  u : ℕ
  v : ℕ
  mass : ℕ
  lowCharge : ℕ
  highCharge : ℕ
  lo : ℕ
  hi : ℕ

def Sufficient (d : Receipt) : Prop :=
  0 < d.u ∧ 0 < d.v ∧
  K*d.mass + d.u^2*d.lo ≤ d.lowCharge ∧
  d.highCharge ≤ K*d.mass + d.v^2*d.hi

def Paid (d : Receipt) (qs : List Row) : Prop :=
  score lanes d.u qs = d.lowCharge ∧ upper lanes d.v qs = d.highCharge

def first : Receipt :=
  ⟨540004191519586658,540003749998553249,
   779010647593488390019678136214888,
   1871873941850202048267027422477556230380979655363864064391817882,
   1871880591182598728566193058751992110995750568630579453503148976,
   3747758328821101802764212941,3747787259958368222363946463⟩

def second : Receipt :=
  ⟨5404775917458601877,5404776249999855450,
   69828573374827967288819717333222604,
   167782943363504493214182381361252871762890207101193159264789402945,
   167783031448627537014053630952849021904277735969605132978081235784,
   3353269279145621595376099226,3353271881925715662487779467⟩

theorem first_ok : Sufficient first := by unfold Sufficient; decide +kernel
theorem second_ok : Sufficient second := by unfold Sufficient; decide +kernel

theorem receipt {a b : ℕ} {qs : List Row} {d : Receipt}
    (h : Covers a b qs) (hm : moment qs = d.mass)
    (paid : Paid d qs) (ok : Sufficient d) :
    (d.lo:ℝ) ≤ K*(partialSum b - partialSum a) ∧
    (K:ℝ)*(partialSum b - partialSum a) ≤ d.hi := by
  exact ⟨lower_check h ok.1 hm.le (ok.2.2.1.trans paid.1.ge),
    upper_check h ok.2.1 hm.ge (paid.2.le.trans ok.2.2.2)⟩

def Prefix17 : Prop :=
  (1834700669441:ℝ)/10^12 ≤ partialSum (10^17) ∧
  partialSum (10^17) ≤ (1834700669442:ℝ)/10^12


set_option maxRecDepth 5000
set_option maxHeartbeats 800000







end PrimeWindows.Brun
