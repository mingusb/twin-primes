import ScreenDegree

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- Every reading is a real cosine sum. For even h the middle reading
is the parity count, with the sign chosen to favour odd multiplicity. -/
def wave (h a d : ℕ) := Real.cos (2 * Real.pi * a * d / h)
def phase (X k h a : ℕ) := ∑ p ∈ rough X k, wave h a (cardFactors (p+2)-1)
def subtotal (X k h : ℕ) := ∑ a ∈ (range h).erase 0, phase X k h a
def tied (X k h : ℕ) := (rough X k).filter fun p => h ∣ cardFactors (p+2)-1
def aliases (X k h : ℕ) := (tied X k h).filter fun p => ¬(p+2).Prime
def totalWave (X k h : ℕ) := fee X k + subtotal X k h

variable {h k X : ℕ}

theorem root_identity (u : 0 < h) (d : ℕ) :
    (∑ a ∈ range h, wave h a d) = if h ∣ d then (h:ℝ) else 0 := by
  let z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / h)
  have p : IsPrimitiveRoot z h := Complex.isPrimitiveRoot_exp _ u.ne'
  have b (a : ℕ) : wave h a d = ((z^d)^a).re := by
    rw [wave,←Complex.exp_ofReal_mul_I_re]
    unfold z
    rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  simp_rw [b]
  rw [←Complex.re_sum]
  split
  next i =>
    rw [(p.pow_eq_one_iff_dvd d).mpr i]
    simp
  next i =>
    have w : z^d ≠ 1 := mt (p.pow_eq_one_iff_dvd d).mp i
    have e := geom_sum_mul (z^d) h
    rw [←pow_mul,mul_comm d h,pow_mul,p.pow_eq_one,one_pow,sub_self] at e
    rw [(mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr w),Complex.zero_re]

theorem projection (u : 0 < h) (X k : ℕ) :
    ((rough X k).card:ℝ) + subtotal X k h = (h:ℝ) * (tied X k h).card := by
  have w : ∑ a ∈ range h, phase X k h a = (h:ℝ) * (tied X k h).card := by
    rw [tied,←sum_boole,Finset.mul_sum]
    unfold phase
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [root_identity u]
    split <;> simp
  rw [subtotal,sum_erase_eq_sub (mem_range.mpr u),w]
  simp [phase,wave]

theorem primary (k h X : ℕ)
    (t : ((rough X k).filter fun p => (p+2).Prime) = Soft.twins X) :
    (tied X k h).card = (Soft.twins X).card + (aliases X k h).card := by
  have g : ((tied X k h).filter fun p => (p+2).Prime) = Soft.twins X := by
    rw [←t]
    ext p
    simp only [mem_filter,tied]
    refine ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,?_⟩,a.2⟩⟩
    rw [cardFactors_eq_one_iff_prime.mpr a.2,Nat.sub_self]
    exact dvd_zero _
  rw [aliases,←card_filter_add_card_filter_not (s:=tied X k h) (fun p => (p+2).Prime),g]

#print axioms root_identity
#print axioms projection
#print axioms primary
end
end GapTwo.Screen
