module
public import PoleExplicit
public import MassLog

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

open Calculator.PatternMass

def V : ℝ := 43.399
def eta : ℝ := 4*(log 2+log 3/2+log 5/4+log 7/6+log (6/25))

private theorem bracket {x a b : ℚ} {n : ℕ} (hx : 1 ≤ x)
    (l : a ≤ low n x) (u : hi n x ≤ b) :
    (a:ℝ) ≤ log (x:ℝ) ∧ log (x:ℝ) ≤ (b:ℝ) := by
  have z := ledger n hx
  exact ⟨(Rat.cast_le.mpr l).trans z.2.1,z.2.2.trans (Rat.cast_le.mpr u)⟩

theorem eta_bounds : 2.16805922 ≤ eta ∧ s ≤ U-V+4*log 2-eta := by
  have a := bracket (x:=2) (a:=0.693147180559) (b:=0.693147180561) (n:=14)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have b := bracket (x:=3/2) (a:=0.405465108108) (b:=0.405465108109) (n:=10)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have c := bracket (x:=5/4) (a:=0.223143551314) (b:=0.223143551315) (n:=8)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have d := bracket (x:=8/7) (a:=0.133531392624) (b:=0.133531392625) (n:=7)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have f := bracket (x:=25/24) (a:=0.040821994520) (b:=0.040821994521) (n:=5)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at a b c d f
  have h3 : log 3 = log (3/2)+log 2 := by rw [log_div (by norm_num) (by norm_num)]; ring
  have h5 : log 5 = log (5/4)+2*log 2 := by
    rw [log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
  have h7 : log 7 = 3*log 2-log (8/7) := by
    rw [log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num
  have h6 : log (6/25) = -(log (25/24)+2*log 2) := by
    rw [show (6/25:ℝ) = (25/24*2^2)⁻¹ by norm_num,log_inv,
      log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  unfold eta U V s
  constructor <;> linarith only [a,b,c,d,f,h3,h5,h7,h6]

theorem half {t b z : ℝ} (hb : 0 < b)
    (h : z/b ≤ (V+t+eta-4*log 2+r*exp (-t/8))/4) :
    z ≤ halfCap b t := by
  apply le_trans ((div_le_iff₀ hb).mp h)
  unfold halfCap
  linarith only [mul_le_mul_of_nonneg_left eta_bounds.2 hb.le]

#print axioms eta_bounds

end
end PrimeWindows.Brun.Pole
