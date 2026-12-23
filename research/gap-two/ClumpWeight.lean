import ClumpStock

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

open Strip.Triple (atLog)

variable {X n j p : ℕ}

theorem sum_log (s : Squarefree n) :
    (∑ q ∈ n.primeFactors, log (q:ℝ)) = log n := by
  rw [←Real.log_prod (f:=fun q : ℕ => (q:ℝ)) (fun q h =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp h).1.ne_zero),
    ←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree s]

theorem weight_sum (s : Squarefree n) (X : ℕ) :
    ∑ q ∈ n.primeFactors, share X (n/q) =
      (cardFactors n:ℝ) - ((cardFactors n:ℝ)-1) * (log n / log X) := by
  have eq (q : ℕ) (m : q ∈ n.primeFactors) :
      share X (n/q) = 1 - log n / log X + log q / log X := by
    obtain ⟨a,d,r⟩ := Nat.mem_primeFactors.mp m
    have t := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero r) d) a.pos
    have e : log n = log q + log (↑(n/q:ℕ):ℝ) := by
      rw [←log_mul (Nat.cast_ne_zero.mpr a.ne_zero) (Nat.cast_ne_zero.mpr t.ne'),
        ←Nat.cast_mul,Nat.mul_div_cancel' d]
    rw [share,e,add_div]
    ring
  rw [sum_congr rfl eq,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div,sum_log s,sq_card s]
  ring

def good (j X : ℕ) := (rough X 8).filter fun p => Squarefree (p+2) ∧ cardFactors (p+2) = j+1

theorem floor_weight (a : j ≤ 4) : ∀ᶠ X : ℕ in atTop, ∀ p ∈ good j X,
    (0.99996:ℝ) ≤ ∑ q ∈ (p+2).primeFactors, share X ((p+2)/q) := by
  filter_upwards [Chen.y_ratio.eventually (gt_mem_nhds (show (1:ℝ)<1.00001 by norm_num)),
    eventually_gt_atTop 1] with X h x p m
  obtain ⟨b,s,c⟩ := mem_filter.mp m
  have e := (neighbor x b).1
  have d := div_le_div_of_nonneg_right
    (log_le_log (by positivity : (0:ℝ)<(↑(p+2:ℕ):ℝ)) (Nat.cast_le.mpr e))
    (Real.log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)).le
  rw [weight_sum s,c]
  push_cast at d ⊢
  have f : (j:ℝ) ≤ 4 := by exact_mod_cast a
  linarith only [f,mul_le_mul_of_nonneg_left (d.trans h.le) (Nat.cast_nonneg (α:=ℝ) j)]

theorem contained (x : 2 ≤ X) (v : p ∈ good j X) (q : ℕ) (t : q ∈ (p+2).primeFactors) :
    (p+2)/q ∈ rows j X ∧ q ∈ matched X ((p+2)/q) := by
  obtain ⟨b,s,c⟩ := mem_filter.mp v
  have g : high X (p+2) := fun a i => above x b a
    (by rw [←Nat.toFinset_factors,List.mem_toFinset] at i;exact i)
  obtain ⟨r,d,u,w,eq,k,l,o⟩ := factor s g t
  have y := (neighbor x b).1
  have l1 : atLog X (p+2) ≤ 1 := by rw [Triple.log_le (by omega),Real.rpow_one];exact_mod_cast y
  have sub := Nat.div_le_self (p+2) q
  have h := mem_filter.mp (mem_filter.mp b).1
  have a := mem_Ioc.mp h.1
  rw [mul_comm] at eq
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨d,sub.trans y⟩,u,w,by omega,by linarith only [l1,l,o]⟩,
    mem_filter.mpr ⟨(slice_iff d).mpr ?_,?_⟩⟩
  · rw [eq]
    exact ⟨by omega,by omega,r⟩
  · rw [eq,Nat.add_sub_cancel]
    exact h.2

#print axioms sum_log
#print axioms weight_sum
#print axioms floor_weight
#print axioms contained
end
end GapTwo.Clump
