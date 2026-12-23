import BrunRetain
import BrunTail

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

def interval19 : Prop :=
  1841801697048966723398140312167 ≤ (K:ℝ)*partialSum (10^19) ∧
  (K:ℝ)*partialSum (10^19) ≤ 1841801728583884083884851725930

set_option maxRecDepth 5000
set_option maxHeartbeats 800000
private theorem add_segments (a b c : ℝ)
    (p : 1834700669441/10^12 ≤ a ∧ a ≤ 1834700669442/10^12)
    (m : 3747758328821101802764212941 ≤ 10^30*(b-a) ∧ 10^30*(b-a) ≤ 3747787259958368222363946463)
    (n : 3353269279145621595376099226 ≤ 10^30*(c-b) ∧ 10^30*(c-b) ≤ 3353271881925715662487779467) :
    1841801697048966723398140312167 ≤ 10^30*c ∧ 10^30*c ≤ 1841801728583884083884851725930 := by
  norm_num at *
  constructor <;> linarith only [p.1,p.2,m.1,m.2,n.1,n.2]

theorem assemble {xs ys : List Row} (p : Prefix17)
    (hx : Covers (10^17) (10^18) xs) (hy : Covers (10^18) (10^19) ys)
    (mx : moment xs = first.mass) (my : moment ys = second.mass)
    (px : Paid first xs) (py : Paid second ys) : interval19 := by
  have m := receipt hx mx px first_ok
  have n := receipt hy my py second_ok
  unfold Prefix17 at p
  unfold interval19
  simp only [first, second, K, Nat.cast_pow, Nat.cast_ofNat] at m n ⊢
  exact add_segments _ _ _ p m n

private theorem round_out (x : ℝ)
    (h : 1841801697048966723398140312167 ≤ 10^30*x ∧ 10^30*x ≤ 1841801728583884083884851725930) :
    184180169704896/10^14 < x ∧ x < 184180172858389/10^14 := by
  norm_num at *
  constructor <;> linarith only [h.1,h.2]

theorem rounded (h : interval19) :
    (184180169704896:ℝ)/10^14 < partialSum (10^19) ∧
    partialSum (10^19) < (184180172858389:ℝ)/10^14 := by
  unfold interval19 at h
  simp only [K,Nat.cast_pow,Nat.cast_ofNat] at h
  exact round_out _ h

theorem margin (h : interval19) :
    (321062292067807212167:ℝ)/10^30 ≤ brun - 18418016967279044313303331/10^25 := by
  have w := includes (10^19)
  unfold interval19 at h
  simp only [K,Nat.cast_pow,Nat.cast_ofNat] at h
  linarith only [h.1,w]

theorem exceeds (h : interval19) : (184180169704896:ℝ)/10^14 < brun := by
  have w := margin h
  norm_num at w ⊢
  linarith only [w]

#print axioms assemble
#print axioms exceeds
#print axioms margin

end PrimeWindows.Brun
