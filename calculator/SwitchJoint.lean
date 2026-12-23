import SwitchSigned

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open TwinCharge ChenCharge SharpRows SieveDigits Overlap LiveValues PrimeWindows.Regions
attribute [local irreducible] trial area TwinCharge.normal PairBand.saving DoubleSieve.credit
open SharedWindow
namespace Revised
def rate : ℝ := 0.353237808272697

theorem detail (d : AP) (c : Boxes20) (e : Boxes21)
    (v : Alternative.first) (s : Alternative.extra) (r : PairBand.PairSieve)
    (i : ChenCharge.Rows) (t : Ordinary) (q : After ChenCharge.extra (scaled li))
    (a : StripPrice 3 4 K) (b : StripPrice 3372 5000 K) :
    CountLimit base20 ∧ LargePool 1.288402127014254 ∧
    SmallPool rate ∧ Supply 3372 5000 0.00785298522992 := by
  have k := live_pool i t q (price21 d e)
  exact ⟨combined v s r (price20 d c),k,stronger_strips k a b⟩

theorem using_fees (d : AP) (c : FeePlan.Route .upper (priceNew K))
    (e : FeePlan.Route .lower bill21) (p : TwinCharge.up signed20 net20)
    (t : ChenCharge.low marked 10.59552783)
    (a : StripPrice 3 4 K) (b : StripPrice 3372 5000 K) :
    CountLimit base20 ∧ LargePool 1.288402127014254 ∧
    SmallPool rate ∧ Supply 3372 5000 0.00785298522992 := by
  have k := FeePlan.lower d e t
  refine ⟨?_,k,stronger_strips k a b⟩
  intro δ m
  filter_upwards [FeePlan.upper d c p _ m] with x w
  exact w.trans (mul_le_mul_of_nonneg_right (add_le_add discount.le le_rfl) (forecast_ge x))

theorem rates (v : WindowInputs) : CountLimit upperRate ∧ SmallPool rate := by
  refine ⟨revised_goal v.original v.moved v.pay v.pairs, ?_⟩
  exact certified_floor (live_pool v.rows v.ordinary v.products v.triples)
    v.strip (by unfold rate; norm_num [debitHi])

theorem room : LateWindow.room 9 upperRate rate = -0.006658365038622 ∧
    LateWindow.room 10 upperRate rate = 0.346579443234075 := by
  norm_num [LateWindow.room,upperRate,rate]

theorem joint (u v r : ℝ) :
    r < LateWindow.room 9 (upperRate-u) (rate+v) ↔
    0.006658365038622+r < u+9*v := by
  unfold LateWindow.room upperRate rate
  constructor <;> intro h <;> linarith

theorem ticks (i : ℕ) :
    0 < LateWindow.room 9 (upperRate-i*0.0005) rate ↔ 14 ≤ i := by
  unfold LateWindow.room upperRate rate
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 13 := by exact_mod_cast (show i ≤ 13 by omega)
    linarith
  · intro h
    have e : (14:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem finite_ticks (i : ℕ) :
    0 < headroom 9 (upperRate-i*0.0005) rate ↔ 26 ≤ i := by
  unfold headroom upperRate rate
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 25 := by exact_mod_cast (show i ≤ 25 by omega)
    linarith
  · intro h
    have e : (26:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem ten (v : WindowInputs) {r g : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g)
    (slack : r + g < 0.346579443234075) (few : Rejections 10 r) :
    ∀ B : ℕ, ∃ y > B, g*forecast y < primeCount (10*y) - primeCount y := by
  exact LateWindow.abundance (by decide) (rates v).1 (rates v).2
    (by norm_num [upperRate]) hr hg (by rw [show (↑(10:ℕ):ℝ) = 10 by norm_num,room.2]; exact slack) few

namespace Switched
theorem margin : LateWindow.room 9 base20 rate = -0.006073297329501282 ∧
    LateWindow.room 10 base20 rate = 0.347164510943195718 := by
  norm_num [LateWindow.room,base20,rate]

theorem reduced_joint (u v r : ℝ) :
    r < LateWindow.room 9 (base20-u) (rate+v) ↔
    0.006073297329501282+r < u+9*v := by
  unfold LateWindow.room base20 rate
  constructor <;> intro h <;> linarith

theorem reduced_ticks (i : ℕ) :
    0 < LateWindow.room 9 (base20-i*0.0005) rate ↔ 13 ≤ i := by
  unfold LateWindow.room base20 rate
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 12 := by exact_mod_cast (show i ≤ 12 by omega)
    linarith
  · intro h
    have e : (13:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem reduced_finite_ticks (i : ℕ) :
    0 < headroom 9 (base20-i*0.0005) rate ↔ 25 ≤ i := by
  unfold headroom base20 rate
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 24 := by exact_mod_cast (show i ≤ 24 by omega)
    linarith
  · intro h
    have e : (25:ℝ) ≤ i := by exact_mod_cast h
    linarith



end Switched
#print axioms detail
#print axioms using_fees
#print axioms joint
#print axioms Switched.reduced_joint
#print axioms ten
end Revised

end
end Calculator.Switching
