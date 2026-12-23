module
public import GapReweight

@[expose] public section


/-! Preserve the full 25 percent safety factors. Combine the finite
rows of Song--Yue 3.1079 and the intermediate bounds of 3.1082 and
3.1085 before rounding once. All inputs are in millionths. -/
namespace PrimeWindows.Gap.Projection
open Finset
noncomputable section

def finitePrice : ℝ := 953429.466+1530.669+
  1.25*(17.740+0.859+0.2725+12.865+0.123+0.2071)

def transversePrice : ℝ := 1.53 + 1.25*(0.001+0.0968+0.508+4*0.000001*1.382)
def longitudinalPrice : ℝ := 1.25*(1.4250+0.0305+0.00002477)

theorem ordinary_price {j f t l : ℝ} (s : 10^6*j ≤ f+t+l)
    (hf : f ≤ finitePrice) (ht : t ≤ transversePrice) (hl : l ≤ longitudinalPrice) :
    j ≤ 0.955004324912873 := by
  unfold finitePrice at hf
  unfold transversePrice at ht
  unfold longitudinalPrice at hl
  linarith only [s,hf,ht,hl]

theorem no_discount :
    finitePrice ≤ 954960.14 + 1.25*(30.61+0.99+0.48) ∧
    transversePrice ≤ 1.53 + 1.25*(0.001+0.110+0.510) ∧
    longitudinalPrice ≤ 1.25*(1.43+0.031+0.000025) := by
  norm_num [finitePrice,transversePrice,longitudinalPrice]

#print axioms ordinary_price
#print axioms no_discount

end
end PrimeWindows.Gap.Projection
