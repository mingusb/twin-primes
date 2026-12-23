import ChenDelayIntegral

namespace GapTwo.Chen.Poly
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

set_option maxHeartbeats 900000

def I (x : ℝ) : ℝ :=
    49323*x^10/104648000 - 556553*x^9/164820600 + 29779*x^8/2636800 - 25208511*x^7/1025550400 + 55634293*x^6/1318564800 - 7282337*x^5/109880400 + 5*x^4/48 - x^3/6 + x^2/4

def ID (x : ℝ) : ℝ :=
    49323*x^9/10464800 - 556553*x^8/18313400 + 29779*x^7/329600 - 25208511*x^6/146507200 + 55634293*x^5/219760800 - 7282337*x^4/21976080 + 5*x^3/12 - x^2/2 + x/2

theorem diff_I (x : ℝ) : HasDerivAt I (ID x) x := by
  have h := (((((((((((hasDerivAt_id' x).pow 10).const_mul (49323/104648000:ℝ)).add
    (((hasDerivAt_id' x).pow 9).const_mul (-556553/164820600:ℝ))).add
    (((hasDerivAt_id' x).pow 8).const_mul (29779/2636800:ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul (-25208511/1025550400:ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul (55634293/1318564800:ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (-7282337/109880400:ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul (5/48:ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (-1/6:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (1/4:ℝ)))
  convert h using 1 <;> try rfl
  · funext t
    simp only [Pi.add_apply,Pi.pow_apply]
    unfold I
    ring
  · unfold ID
    ring

def IDD (x : ℝ) : ℝ :=
    443907*x^8/10464800 - 556553*x^7/2289175 + 208453*x^6/329600 - 75625533*x^5/73253600 + 55634293*x^4/43952160 - 7282337*x^3/5494020 + 5*x^2/4 - x + 1/2

theorem diff_ID (x : ℝ) : HasDerivAt ID (IDD x) x := by
  have h := (((((((((((hasDerivAt_id' x).pow 9).const_mul (49323/10464800:ℝ)).add
    (((hasDerivAt_id' x).pow 8).const_mul (-556553/18313400:ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul (29779/329600:ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul (-25208511/146507200:ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (55634293/219760800:ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul (-7282337/21976080:ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (5/12:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (-1/2:ℝ))).add
    (((hasDerivAt_id' x).pow 1).const_mul (1/2:ℝ)))
  convert h using 1 <;> try rfl
  · funext t
    simp only [Pi.add_apply,Pi.pow_apply]
    unfold ID
    ring
  · unfold IDD
    ring

def J (x : ℝ) : ℝ :=
    24209253472613*x^10/91679283118080000 - 13126284919063*x^9/20627838701568000 + 27099717003907*x^8/24447808831488000 - 1011289206629*x^7/916792831180800 + 35486983261999*x^6/13751892467712000 - x^5/480 + x^4/128 + x^3/144

def JD (x : ℝ) : ℝ :=
    24209253472613*x^9/9167928311808000 - 13126284919063*x^8/2291982077952000 + 27099717003907*x^7/3055976103936000 - 1011289206629*x^6/130970404454400 + 35486983261999*x^5/2291982077952000 - x^4/96 + x^3/32 + x^2/48

theorem diff_J (x : ℝ) : HasDerivAt J (JD x) x := by
  have h := ((((((((((hasDerivAt_id' x).pow 10).const_mul (24209253472613/91679283118080000:ℝ)).add
    (((hasDerivAt_id' x).pow 9).const_mul (-13126284919063/20627838701568000:ℝ))).add
    (((hasDerivAt_id' x).pow 8).const_mul (27099717003907/24447808831488000:ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul (-1011289206629/916792831180800:ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul (35486983261999/13751892467712000:ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (-1/480:ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul (1/128:ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (1/144:ℝ)))
  convert h using 1 <;> try rfl
  · funext t
    simp only [Pi.add_apply,Pi.pow_apply]
    unfold J
    ring
  · unfold JD
    ring

#print axioms diff_I
#print axioms diff_ID
#print axioms diff_J
end
end GapTwo.Chen.Poly
