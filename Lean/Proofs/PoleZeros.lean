module
public import PolePrice

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

open Filter Finset

/-- One summand after expanding by characters and zeros. The imaginary part
of the denominator is a zero ordinate. The weights in the two energies
cancel exactly before we use Cauchy--Schwarz. -/
structure Entry where
  mass : ℝ
  weight : ℝ
  denom : ℂ
  signal : ℂ
  phase : ℂ
  nonneg : 0 ≤ mass
  positive : 0 < weight
  unit : ‖phase‖ ≤ 1

namespace Entry
def z (e : Entry) := (e.mass : ℂ)*e.phase*e.signal/e.denom
def left (e : Entry) := e.mass * e.weight / ‖e.denom‖^2
def right (e : Entry) := e.mass * ‖e.signal‖^2 / e.weight

theorem lp (e : Entry) : 0 ≤ e.left := by
  have := e.nonneg
  have := e.positive
  unfold left
  positivity

theorem rp (e : Entry) : 0 ≤ e.right := by
  have := e.nonneg
  have := e.positive
  unfold right
  positivity

theorem local_bound (e : Entry) : ‖e.z‖ ≤ √e.left * √e.right := by
  have hu := e.nonneg
  have hw := e.positive
  rw [← Real.sqrt_mul e.lp, Real.le_sqrt (norm_nonneg _) (mul_nonneg e.lp e.rp)]
  rw [z,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
  have v : ‖e.phase‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) e.unit 2
  rw [div_pow,mul_pow,mul_pow]
  calc
    _ ≤ e.mass^2 * 1 * ‖e.signal‖^2 / ‖e.denom‖^2 := by gcongr
    _ = _ := by
      unfold left right
      rw [div_mul_div_comm]
      rw [← mul_div_mul_right (e.mass^2 * 1 * ‖e.signal‖^2) (‖e.denom‖^2) hw.ne']
      ring

theorem subtotal {ι : Type*} (t : ι → Entry) (s : Finset ι) :
    ‖∑ i ∈ s, (t i).z‖^2 ≤ (∑ i ∈ s, (t i).left) * (∑ i ∈ s, (t i).right) := by
  have le := (norm_sum_le s (fun i => (t i).z)).trans
    (sum_le_sum (s:=s) (fun i _ => (t i).local_bound))
  apply (pow_le_pow_left₀ (norm_nonneg _) le 2).trans
  have q := sum_mul_sq_le_sq_mul_sq s (fun i => √(t i).left) (fun i => √(t i).right)
  simp only [Real.sq_sqrt (lp _),Real.sq_sqrt (rp _)] at q
  exact q

theorem total {ι : Type*} (t : ι → Entry) {a b : ℝ} {u : ℂ}
    (l : HasSum (fun i => (t i).left) a) (r : HasSum (fun i => (t i).right) b)
    (h : HasSum (fun i => (t i).z) u) : ‖u‖^2 ≤ a*b := by
  unfold HasSum at l r h
  exact le_of_tendsto_of_tendsto' (h.norm.pow 2) (l.mul r) (subtotal t)

end Entry

def delta : ℝ := 5/16
def F0 : ℝ := 16*(C/delta)^2
def capA : ℝ := 0.000130415742680231
def capB : ℝ := 0.000000373547221312689
def budget : ℝ := 8*delta*F0

theorem zero_bound {ι : Type*} (t : ι → Entry) {a b : ℝ} {u : ℂ}
    (l : HasSum (fun i => (t i).left) a) (r : HasSum (fun i => (t i).right) b)
    (h : HasSum (fun i => (t i).z) u) (ha : a ≤ capA) (hb : b ≤ capB) :
    budget * ‖u‖ < 0.00498377867971 := by
  have hc := (Entry.total t l r h).trans
    (mul_le_mul ha hb (r.nonneg (fun i => (t i).rp)) (by norm_num [capA]))
  have hn := mul_le_mul_of_nonneg_left hc (sq_nonneg budget)
  by_contra! w
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.00498377867971) w 2
  rw [mul_pow] at hh
  have := hh.trans hn
  norm_num [capA,capB,budget,delta,F0,C] at this

#print axioms zero_bound

end
end PrimeWindows.Brun.Pole
