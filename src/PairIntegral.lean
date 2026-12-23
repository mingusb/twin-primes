import PairBand

/-! The exact new integral in Ibarra (9.4) on the rectangle that
Section 10.1 leaves out. The constant lower bound suffices. -/
namespace PrimeWindows.PairBand
open MeasureTheory Set
noncomputable section

def region := Icc (0.24589:ℝ) 0.264 ×ˢ Icc (0.12313:ℝ) 0.163
def integrand (x : ℝ × ℝ) := 0.0175 / (x.1*x.2*(R x.1-x.2))
def saving := ∫ x in region, integrand x ∂(volume.prod volume)

theorem integral_bound : 0.00146264611 < saving := by
  have k : IsCompact region := isCompact_Icc.prod isCompact_Icc
  have c : ContinuousOn integrand region := by
    unfold integrand
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · have cn : Continuous (fun x : ℝ × ℝ => x.1*x.2*(R x.1-x.2)) := by
        unfold R
        fun_prop
      exact cn.continuousOn
    · exact fun x h => (denominator h.1 h.2).1.ne'
  have m : IntegrableOn integrand region (volume.prod volume) := c.integrableOn_compact k
  have e := setIntegral_ge_of_const_le_real (f:=integrand) (c:=unitSaving)
    k.measurableSet k.measure_lt_top.ne (fun _ h => minorant h.1 h.2) m
  apply lt_of_lt_of_le _ e
  rw [Measure.real,region,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num [unitSaving]

#print axioms integral_bound
end
end PrimeWindows.PairBand
