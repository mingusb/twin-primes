import ClumpAutomatic

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

open GapTwo.Linear (component)

theorem upper_angles :
    cos turn ≤ 0.62349 ∧ cos (2*turn) ≤ -0.22252 ∧ cos (3*turn) ≤ -0.900968 := by
  have l := angles.1
  have e := root_eq
  have r : cos turn ≤ 0.62348981 := by
    by_contra! w
    have a := increasing_cubic (by norm_num [Set.mem_Ici]) (by linarith [l] : 1/2 ≤ cos turn) w
    rw [e] at a
    norm_num [cubic] at a
  have u : 0 ≤ cos turn := by linarith
  have k := pow_le_pow_left₀ u r 2
  have t := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.6234898) l 2
  unfold cubic at e
  rw [cos_two_mul,cos_three_mul]
  exact ⟨by linarith,by linarith only [k],by linarith only [l,t,e]⟩

def pulse (w : ℝ) (d : ℕ) := wave 7 2 d + w * wave 7 3 d

def Valid (w a b : ℝ) : Prop := 0 ≤ w ∧ 0 < a ∧ 0 < b ∧
  -0.22252 - 0.900968*w ≤ -a ∧ -0.900968 + 0.62349*w ≤ -a ∧ 0.62349 - 0.22252*w ≤ b

variable {w a b : ℝ}

theorem double (g : Valid w a b) :
    pulse w 1 ≤ -a ∧ pulse w 2 ≤ -a ∧ pulse w 3 ≤ b := by
  obtain ⟨p,q,r⟩ := upper_angles
  obtain ⟨i,_,_,u,v,t⟩ := g
  have e : wave 7 2 1 = cos (2*turn) := by rw [wave,turn];push_cast;ring_nf
  have f : wave 7 2 2 = cos (3*turn) := by
    rw [←cos_two_pi_sub (3*turn),wave,turn];push_cast;ring_nf
  have h : wave 7 2 3 = cos turn := by
    rw [←cos_two_pi_sub turn,wave,turn];push_cast;ring_nf
  have j : wave 7 3 1 = cos (3*turn) := by rw [wave,turn];push_cast;ring_nf
  have k : wave 7 3 2 = cos turn := by
    rw [←cos_two_pi_sub turn,wave,turn];push_cast;ring_nf
  have l : wave 7 3 3 = cos (2*turn) := by
    rw [←cos_add_two_pi (2*turn),wave,turn];push_cast;ring_nf
  unfold pulse
  rw [e,f,h,j,k,l]
  exact ⟨by linarith only [u,q,mul_le_mul_of_nonneg_left r i],
    by linarith only [v,r,mul_le_mul_of_nonneg_left p i],
    by linarith only [t,p,mul_le_mul_of_nonneg_left q i]⟩

theorem pulse_flip {d : ℕ} (w : ℝ) (t : d ≤ 7) : pulse w (7-d) = pulse w d := by
  have e (a : ℕ) : wave 7 a (7-d) = wave 7 a d := by
    have f (x : ℕ) : wave 7 a x = wave 7 x a := by
      rw [wave,wave]
      congr 1
      ring
    rw [f,reflected (by decide) t,f d]
  rw [pulse,pulse,e,e]

theorem pulse_bound {n : ℕ} (g : Valid w a b) (p : 1 < n) (t : cardFactors n < 8) :
    pulse w (cardFactors n-1) ≤
      (if n.Prime then 1+w+a else 0) - a +
      (if cardFactors n = 4 ∨ cardFactors n = 5 then a+b else 0) := by
  obtain ⟨u,v,y⟩ := double g
  have e : pulse w 0 = 1+w := by norm_num [pulse,wave]
  have f : pulse w 4 = pulse w 3 := pulse_flip (d:=3) _ (by decide)
  have k : pulse w 5 = pulse w 2 := pulse_flip (d:=2) _ (by decide)
  have l : pulse w 6 = pulse w 1 := pulse_flip (d:=1) _ (by decide)
  have r : 1 ≤ cardFactors n := by
    rw [cardFactors_apply]
    exact List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil n).mpr p)
  simp only [←ArithmeticFunction.cardFactors_eq_one_iff_prime]
  generalize cardFactors n = d at *
  interval_cases d <;> norm_num [e,f,k,l] <;> linarith only [u,v,y]

#print axioms upper_angles
#print axioms double
#print axioms pulse_flip
#print axioms pulse_bound
end
end GapTwo.Clump
