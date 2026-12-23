import ScreenReach

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m r : ℕ}

theorem negative_tone {x : ℝ} (n : ℕ) (h : tone x n = -1) (d : ℕ) :
    tone x (d+n) = -tone x d := by
  rw [tone] at h
  have y := sin_sq_add_cos_sq (n*x)
  rw [h] at y
  have s : sin (n*x) = 0 := by nlinarith only [y]
  simp only [tone,Nat.cast_add,add_mul,cos_add,h,s,mul_zero,sub_zero,mul_neg_one]

theorem Mix.flip (a : Mix m) (h : a.atIndex r = -1) (d : ℕ) :
    a.atIndex (d+r) = -a.atIndex d := by
  have z : (∑ i ∈ range m, a.weight i * (tone (a.angle i) r + 1)) = 0 := by
    simp only [mul_add,mul_one,sum_add_distrib,a.unit]
    change a.atIndex r + 1 = 0
    rw [h,neg_add_cancel]
  have e := (sum_eq_zero_iff_of_nonneg (fun i k => mul_nonneg (a.ok i k)
    (show 0 ≤ tone (a.angle i) r+1 by
      unfold tone
      linarith only [neg_one_le_cos (r*a.angle i)]))).mp z
  rw [atIndex,atIndex,←sum_neg_distrib]
  refine sum_congr rfl fun i k => ?_
  rcases mul_eq_zero.mp (e i k) with g|g
  · simp [g]
  have v : tone (a.angle i) r = -1 := by linarith only [g]
  rw [negative_tone r v,mul_neg]

theorem Mix.must_penalize (a : Mix m) (h : a.blank (4*m-1)) :
    a.atIndex (2*m) = -1 := by
  have p := a.count_pos
  have t : ∃ d, 0 < d ∧ d ≤ 2*m ∧ a.atIndex d = -1 := by
    by_contra! q
    have u := a.limit_pair (N:=2*m) (c:=0) (b:=0) le_rfl (fun d v l => by
      rw [(a.binary h d v (by omega)).resolve_right (q d v l)]
      simp)
    push_cast at u
    linarith only [u]
  obtain ⟨d,k,l,i⟩ := t
  have f : a.atIndex (d+d) = 1 := by rw [a.flip i,i,neg_neg]
  have j : 4*m-1 < d+d := Nat.lt_of_not_le (fun g => by linarith only [h _ (by omega) g,f])
  rwa [show 2*m=d by omega]

theorem Mix.quiet (a : Mix m) (h : a.blank (4*m-1)) (d : ℕ) (p : 0 < d) (l : d < 2*m) :
    a.atIndex d = 0 := by
  have v := h (d+2*m) (by omega) (by omega)
  rw [a.flip (a.must_penalize h)] at v
  exact le_antisymm (h d p (by omega)) (neg_nonpos.mp v)

theorem Mix.unique (a v : Mix m) (h : a.blank (4*m-1)) (w : v.blank (4*m-1)) (d : ℕ) :
    a.atIndex d = v.atIndex d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have p := a.count_pos
    by_cases z : 2*m ≤ d
    · have t := ih (d-2*m) (by omega)
      have g := congrArg Neg.neg t
      rw [←a.flip (a.must_penalize h),←v.flip (v.must_penalize w),Nat.sub_add_cancel z] at g
      exact g
    by_cases g : d = 0
    · rw [g,a.first,v.first]
    rw [a.quiet h d (by omega) (by omega),v.quiet w d (by omega) (by omega)]

#print axioms negative_tone
#print axioms Mix.flip
#print axioms Mix.must_penalize
#print axioms Mix.quiet
#print axioms Mix.unique
end
end GapTwo.Screen
