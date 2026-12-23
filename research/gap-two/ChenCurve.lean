import ChenLogCertificate

namespace GapTwo.Chen.Poly
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

set_option maxHeartbeats 900000

def P (x : ℝ) : ℝ :=
    -12500*x^8/1419857 + 450000*x^7/9938999 - 470000*x^6/4259571 + 256600*x^5/1419857 - 701525*x^4/2839714 + x^3/3 - x^2/2 + x + 1/10000000

def PD (x : ℝ) : ℝ :=
    -100000*x^7/1419857 + 450000*x^6/1419857 - 940000*x^5/1419857 + 1283000*x^4/1419857 - 1403050*x^3/1419857 + x^2 - x + 1

theorem diff_P (x : ℝ) : HasDerivAt P (PD x) x := by
  have h := (((((((((((hasDerivAt_id' x).pow 8).const_mul (-12500/1419857:ℝ)).add
    (((hasDerivAt_id' x).pow 7).const_mul (450000/9938999:ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul (-470000/4259571:ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (256600/1419857:ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul (-701525/2839714:ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (1/3:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (-1/2:ℝ))).add
    (((hasDerivAt_id' x).pow 1).const_mul (1:ℝ))).add
    (hasDerivAt_const x (1/10000000:ℝ)))
  convert h using 1 <;> try rfl
  · funext t
    simp only [Pi.add_apply,Pi.pow_apply]
    unfold P
    ring
  · unfold PD
    ring

def R (x : ℝ) : ℝ :=
    82012500*x^7/9938999 + 4556250*x^6/9938999 + 63301500*x^5/9938999 + 64923525*x^4/9938999 + 189293625*x^3/19877998 + 587877957*x^2/39755996 + 305193708*x/9938999

def RD (x : ℝ) : ℝ :=
    82012500*x^6/1419857 + 27337500*x^5/9938999 + 316507500*x^4/9938999 + 259694100*x^3/9938999 + 567880875*x^2/19877998 + 587877957*x/19877998 + 305193708/9938999

theorem diff_R (x : ℝ) : HasDerivAt R (RD x) x := by
  have h := (((((((((hasDerivAt_id' x).pow 7).const_mul (82012500/9938999:ℝ)).add
    (((hasDerivAt_id' x).pow 6).const_mul (4556250/9938999:ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (63301500/9938999:ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul (64923525/9938999:ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (189293625/19877998:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (587877957/39755996:ℝ))).add
    (((hasDerivAt_id' x).pow 1).const_mul (305193708/9938999:ℝ)))
  convert h using 1 <;> try rfl
  · funext t
    simp only [Pi.add_apply,Pi.pow_apply]
    unfold R
    ring
  · unfold RD
    ring

def A : ℝ := 68891959938999/99389990000000
def B : ℝ := -3132104590061001/99389990000000

theorem log_majorant {x : ℝ} (a : 0 ≤ x) (b : x ≤ 0.7) :
    log (1+x) < P x := by
  have p := compareLog _ _ diff_P a (by
    intro t m
    have v := m.1
    have w : 0 ≤ (7-10*t)/17 := by linarith [m.2]
    apply sub_nonneg.mp
    rw [show (1+t)*PD t-1 = t^3*((7-10*t)/17)^5 by unfold PD;ring]
    positivity)
  have z : 0 < P 0 := by norm_num [P]
  linarith

theorem partials (x : ℝ) :
    P (1-3*x) = A*(1-x) + B*x + x*(1-x)*RD x := by
  unfold P A B RD
  ring

#print axioms diff_P
#print axioms diff_R
#print axioms log_majorant
#print axioms partials
end
end GapTwo.Chen.Poly
