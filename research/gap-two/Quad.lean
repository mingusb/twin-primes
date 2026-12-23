import Filtered
import PlusSquare

/-! Change the first cutoff to leave more prime neighbors, then
charge every possible four-factor start separately. Ordered prime
factors may coincide. -/
namespace GapTwo.Quad
open Strip Strip.Triple Strip.Survivor.Ordinary GapTwo.Left GapTwo.Shared
open Real Finset Filter Classical
open ArithmeticFunction hiding log
noncomputable section

def cut (X : ℕ) := auxSize X 0.801
def passed (X : ℕ) := (window X).filter (pass (cut X))
def bad (X : ℕ) := (plus X (cut X)).filter (fun n => cardFactors n = 4 ∧ X+2 < n)
def box (X : ℕ) :=
  band X 0.218 0.25 ×ˢ (band X 0.218 0.261 ×ˢ band X 0.218 0.282)
def joint (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
def group (X : ℕ) := ((box X).image joint).filter fun m => atLog X m ≤ 3/4

theorem supply : ∀ᶠ X : ℕ in atTop,
    1.005 * forecast X < ((plus X (cut X)).card:ℝ) := by
  apply prime_lower (r:=0.801) (a:=0.624) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 18/143)
    (by norm_num) 1
  norm_num [coefficient,Finset.sum_range_succ] at h ⊢
  linarith only [h]

theorem penalty : ∀ᶠ X : ℕ in atTop,
    ((minus X (cut X)).card:ℝ) < 0.352 * forecast X := by
  apply upper_minus (r:=0.801) (δ:=0.064) (τ:=1.2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [enclosed.2]

theorem extract4 {n : ℕ} (hn : 2 ≤ n) (count : cardFactors n = 4) :
    ∃ q r s t : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧
      q ≤ r ∧ r ≤ s ∧ s ≤ t ∧ q = n.minFac ∧ q*r*s*t = n := by
  let q := n.minFac
  let k := n/q
  have pq : q.Prime := Nat.minFac_prime (by omega)
  have eq : q*k = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have kz : k ≠ 0 := by intro e; rw [e,mul_zero] at eq; omega
  rw [←eq, cardFactors_mul pq.ne_zero kz, cardFactors_apply_prime pq] at count
  have lt : k ≠ 1 := by intro e; simp [e] at count
  have kp := Nat.pos_of_ne_zero kz
  obtain ⟨r,s,t,pr,ps,pt,f,g,_,e⟩ := Triple.extract (n:=k) (by omega) (by omega)
  have rd : r ∣ n := (show r ∣ k from ⟨s*t,by rw [←mul_assoc,e]⟩).trans
    ⟨q,eq.symm.trans (mul_comm _ _)⟩
  refine ⟨q,r,s,t,pq,pr,ps,pt,Nat.minFac_le_of_dvd pr.two_le rd,f,g,rfl,?_⟩
  rw [mul_assoc q r s,mul_assoc q (r*s) t,e,eq]

theorem bound4 {n X : ℕ} (x : 1 ≤ X) (a : n ∈ passed X) : cardFactors n ≤ 4 := by
  obtain ⟨w,p⟩ := mem_filter.mp a
  obtain ⟨l,h⟩ := mem_Ioc.mp w
  have b := threshold (r:=0.801) (by norm_num) x p
  have j : (1:ℝ) ≤ 2*X := by exact_mod_cast (show 1 ≤ 2*X by omega)
  have t := (Real.rpow_le_rpow_of_exponent_le j
    (by norm_num : (1:ℝ)/5 ≤ 0.801*(3/11))).trans_lt b
  have u := pow_lt_pow_left₀ t (by positivity) (by norm_num : (5:ℕ)≠0)
  rw [←Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/5*((5:ℕ):ℝ)=1 by norm_num,Real.rpow_one] at u
  have v : 2*X < n.minFac^5 := by exact_mod_cast u
  exact Nat.le_of_lt_succ (Joint.countLimit (by omega : 2 ≤ n) (h.trans_lt v))

#print axioms supply
#print axioms penalty
#print axioms extract4
end
end GapTwo.Quad
