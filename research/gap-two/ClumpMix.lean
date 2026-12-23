import ClumpSeventh

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

def combo (d : ℕ) := 0.6431 * wave 7 1 d + 0.3569 * wave 7 3 d

theorem reflect {d : ℕ} (t : d ≤ 7) : combo (7-d) = combo d := by
  have e (a : ℕ) : wave 7 a (7-d) = wave 7 a d := by
    have f (x : ℕ) : wave 7 a x = wave 7 x a := by
      rw [wave,wave]
      congr 1
      ring
    rw [f,reflected (by decide) t,f d]
  rw [combo,combo,e,e]

theorem points : 0.07941 ≤ combo 1 ∧ 0.07941 ≤ combo 2 ∧ -0.658831 ≤ combo 3 := by
  obtain ⟨a,b,c⟩ := angles
  have e : wave 7 1 1 = cos turn := by rw [wave,turn];push_cast;ring_nf
  have f : wave 7 1 2 = cos (2*turn) := by rw [wave,turn];push_cast;ring_nf
  have g : wave 7 1 3 = cos (3*turn) := by rw [wave,turn];push_cast;ring_nf
  have j : wave 7 3 1 = cos (3*turn) := by rw [wave,turn];push_cast;ring_nf
  have k : wave 7 3 2 = cos turn := by
    rw [←cos_two_pi_sub turn,wave,turn];push_cast;ring_nf
  have l : wave 7 3 3 = cos (2*turn) := by
    rw [←cos_add_two_pi (2*turn),wave,turn];push_cast;ring_nf
  unfold combo
  rw [e,f,g,j,k,l]
  exact ⟨by linarith only [a,c],by linarith only [a,b],by linarith only [b,c]⟩

theorem pointwise {r : ℕ} (t : r < 8) :
    0.07941 - (if r = 4 ∨ r = 5 then 0.738241 else 0) ≤ combo (r-1) := by
  obtain ⟨a,b,c⟩ := points
  have e : combo 0 = 1 := by norm_num [combo,wave]
  have f : combo 4 = combo 3 := reflect (d:=3) (by decide)
  have g : combo 5 = combo 2 := reflect (d:=2) (by decide)
  have h : combo 6 = combo 1 := reflect (d:=1) (by decide)
  interval_cases r <;> norm_num [e,f,g,h] <;> linarith only [a,b,c]

theorem weighted {X : ℕ} (x : 2 ≤ X) :
    0.07941 * (rough X 8).card - 0.738241 * (middle X).card ≤
      0.6431 * phase X 8 7 1 + 0.3569 * phase X 8 7 3 := by
  have e : 0.738241 * ((middle X).card:ℝ) =
      ∑ _ ∈ middle X, (0.738241:ℝ) := by simp only [sum_const,nsmul_eq_mul,mul_comm]
  have f : 0.07941 * ((rough X 8).card:ℝ) =
      ∑ _ ∈ rough X 8, (0.07941:ℝ) := by simp only [sum_const,nsmul_eq_mul,mul_comm]
  rw [f,e,middle,sum_filter,←sum_sub_distrib,phase,phase,Finset.mul_sum,
    Finset.mul_sum,←sum_add_distrib]
  exact sum_le_sum fun _ h => pointwise (degree_bound x (by decide) h)

#print axioms reflect
#print axioms points
#print axioms pointwise
#print axioms weighted
end
end GapTwo.Clump
