module
public import GapDeletion
public import GapTotals

@[expose] public section


/-! A conditional score from the three separate quadratic estimates.
Each input is on limiting moments. The bound on consecutive endpoint
weight is a separate, still open, number-theoretic requirement. -/
namespace PrimeWindows.Gap.Projection
open Finset
noncomputable section

structure LossData (p d : ℝ) where
  full : Perturbation p d
  nonneg : 0 ≤ full.h.v ∧ 0 ≤ full.h.u ∧ 0 ≤ full.h.f
  first : ℝ
  second : ℝ
  third : ℝ
  projection : first ≤ 1.041293*((theta-1)*full.h.v+(1/theta-1)*full.h.u+full.h.f)
  inner : second ≤ 0.923859930*full.h.u
  outer : third ≤ 2.012223464*((1-slope)*full.h.v+(slope^2-slope)*full.h.u+slope*full.h.f)
  prime : 0.95551662473790042 - 2*(full.h.eV+full.h.eU) -
    (first+second+third) -
    (0.000000417*0.266 + 45*0.0000000646 + 0.00012564/44) ≤ p
  base : ℝ
  finite : ℝ
  transverse : ℝ
  longitudinal : ℝ
  total : 10^6*base ≤ finite+transverse+longitudinal
  control : finite ≤ finitePrice ∧ transverse ≤ transversePrice ∧ longitudinal ≤ longitudinalPrice
  price : d ≤ base + whole full.vv full.vu full.uu +
    47.71119679817067*full.h.v + 63.47128479430591*full.h.u + 47.78367129657263*full.h.f

private theorem cap {a b : ℝ} (n : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! k
  nlinarith only [mul_pos (sub_pos.mpr k) (add_pos_of_pos_of_nonneg (n.trans_lt k) n),h]

theorem quadratic {p d : ℝ} (m : LossData p d) :
    m.first + m.second + m.third ≤ 0.000008627213629 := by
  have nl := m.nonneg
  have e := envelope nl.1 nl.2.1 nl.2.2
  have b : m.first + m.second + m.third ≤ loss m.full.h.v m.full.h.u m.full.h.f :=
    add_le_add (add_le_add m.projection m.inner) m.outer
  linarith only [b.trans e,m.full.h.vc,m.full.h.uc,m.full.h.fc]

theorem endpoints {p d : ℝ} (m : LossData p d) :
    0.95537236774172 ≤ p ∧ d ≤ 0.955360496295106 := by
  have a : m.full.h.eV ≤ 0.000055472386 := cap (by norm_num)
    (by linarith only [m.full.h.ev,m.full.h.vc])
  have b : m.full.h.eU ≤ 0.000009405817 := cap (by norm_num)
    (by linarith only [m.full.h.eu,m.full.h.uc])
  have c := ordinary_price m.total m.control.1 m.control.2.1 m.control.2.2
  constructor
  · linarith only [m.prime,a,b,quadratic m]
  · linarith only [c,m.price,m.full.h.vc,m.full.h.uc,m.full.h.fc,
      full_price m.full.vc m.full.mc m.full.uc]

theorem projected {p d : ℝ} (m : LossData p d) : 1.0000124261*d < p := by
  linarith only [(endpoints m).1,(endpoints m).2]

theorem projected154 {p d : ℝ} (m : LossData p d)
    (supply : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (s : Finset ℕ) (w t : ℕ → ℝ),
      (∀ n ∈ s, k < n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧ (∀ n ∈ s, t n ≤ w n) ∧
      (∑ n ∈ s, w n) ≤ d+ε ∧ p-ε ≤ score s t ∧
      charge s (fun n => 2*t n-w n)-credit s w ≤ 0.0000124261 * ∑ n ∈ s, w n) :
    RecursWithin 154 := by
  have a := projected m
  intro k
  obtain ⟨s,w,t,hs,hw,ht,q,r,g⟩ :=
    supply k ((p-1.0000124261*d)/3) (by linarith only [a])
  apply floor_close t hs
  apply lt_of_le_of_lt (least_net hw ht)
  unfold netMass
  linarith only [q,r,a,g]

#print axioms quadratic
#print axioms endpoints
#print axioms projected
#print axioms projected154

end
end PrimeWindows.Gap.Projection
