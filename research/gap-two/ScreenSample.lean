import ScreenAmbiguity

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- The first coordinate is d=0. The total is the reading at zero angle. -/
def cosRead (n : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑ d ∈ range n, c d * cos (d*t)
def angle (m a : ℕ) := 2*π*((a:ℝ)+1)/(2*m+1)
def combine (m : ℕ) (size : ℝ) (v : ℝ → ℝ) :=
  (size + 2*∑ a ∈ range m, v (angle m a))/(2*m+1)
def friction (m : ℕ) := 2*(m:ℝ)/(2*m+1)

theorem real_part (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (reading n c (Complex.exp ((t:ℂ) * Complex.I))).re = cosRead n c t := by
  rw [reading,Complex.re_sum,cosRead]
  refine sum_congr rfl fun d _ => ?_
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,←Complex.exp_nat_mul,
    ←mul_assoc,←Complex.ofReal_natCast,←Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem half_root (m d : ℕ) (u : d < 2*m+1) :
    1 + 2 * ∑ a ∈ range m, cos (d * angle m a) =
      if d = 0 then (2*(m:ℝ)+1) else 0 := by
  have e := half_sum (fun a => wave (2*m+1) a d) m
    (fun a _ b => reflected (by omega) (by omega) _)
  have g (a : ℕ) : cos (d*angle m a) = wave (2*m+1) (a+1) d := by
    unfold wave angle
    push_cast
    congr 1
    ring
  have f : 2*m+1 ∣ d ↔ d=0 := ⟨fun v => Nat.eq_zero_of_dvd_of_lt v u,fun v => by simp [v]⟩
  rw [sum_erase_eq_sub (mem_range.mpr (by omega)),root_identity (by omega)] at e
  simp only [g,←e,f]
  have i : wave (2*m+1) 0 d = 1 := by simp [wave]
  rw [i]
  push_cast
  ring

theorem extract (m : ℕ) (c : ℕ → ℝ) :
    combine m (cosRead (2*m+1) c 0) (cosRead (2*m+1) c) = c 0 := by
  have p : 0 < 2*(m:ℝ)+1 := by positivity
  rw [combine,div_eq_iff p.ne',cosRead]
  simp only [mul_zero,cos_zero]
  unfold cosRead
  rw [sum_comm,Finset.mul_sum,←sum_add_distrib]
  calc
    _ = ∑ d ∈ range (2*m+1), c d * (if d=0 then 2*(m:ℝ)+1 else 0) := by
      refine sum_congr rfl fun d i => ?_
      rw [←half_root m d (mem_range.mp i),←Finset.mul_sum]
      ring
    _ = _ := by simp [mul_ite]

#print axioms real_part
#print axioms half_root
#print axioms extract
end
end GapTwo.Screen
