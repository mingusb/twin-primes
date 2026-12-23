module
public import StartRate

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000


open Real
variable {H : Finset ℕ} {x n p : ℕ} {β : ℝ}
def calls (H : Finset ℕ) (x n : ℕ) :=
  (allPrimes x).filter fun p => ∃ h ∈ H, p ∣ n+h

theorem call_count (size : H.card = 34)
    (hx : 1 < x) (hn : 0 < n) (small : ∀ h ∈ H, n+h ≤ 2*x)
    (pos : 0 < β) (z : Clear H (depth β x) n) : (calls H x n).card ≤ ⌈68/β⌉₊ := by
  let P := calls H x n
  have pr (p) (hp : p ∈ P) := (ends_rough (mem_filter.mp hp).1).2.2
  have pc : ∏ p ∈ P, p ∣ ∏ h ∈ H, (n+h) := by
    apply prod_primes_dvd _ (fun p h => (pr p h).prime)
    intro p hp
    obtain ⟨h,i,k⟩ := (mem_filter.mp hp).2
    exact k.trans (dvd_prod_of_mem (fun a => n+a) i)
  have a : ∏ p ∈ P, p ≤ (2*x)^34 := by
    have m := Nat.le_of_dvd (show 0 < ∏ h ∈ H, (n+h) from prod_pos fun h _ => by omega) pc
    have g := Finset.prod_le_prod small
    rw [prod_const,size] at g
    exact m.trans g
  have xu : (1:ℝ)<x := by exact_mod_cast hx
  have xp : (0:ℝ)<x := by positivity
  have r : (0:ℝ) < ∏ p ∈ P, (p:ℝ) := prod_pos (fun p i => Nat.cast_pos.mpr (pr p i).pos)
  have s := Real.log_le_log r (show (∏ p ∈ P,(p:ℝ)) ≤ (2*(x:ℝ))^34 by rw [← Nat.cast_prod];exact_mod_cast a)
  rw [Real.log_prod (fun _ i => (Nat.cast_pos.mpr (pr _ i).pos).ne'),Real.log_pow,
    Real.log_mul (by norm_num) xp.ne'] at s
  have l (p : ℕ) (i : p ∈ P) : β*log x ≤ log p := by
    obtain ⟨h,m,t⟩ := (mem_filter.mp i).2
    have b : depth β x < p := lt_of_not_ge (fun k => z h m p (pr p i) k t)
    rw [← Real.log_rpow xp]
    exact Real.log_le_log (by positivity) (Nat.floor_lt (by positivity) |>.mp b).le
  have u := sum_le_sum l
  rw [sum_const,nsmul_eq_mul] at u
  have y := Real.log_le_log (show (0:ℝ)<2 by norm_num) (show (2:ℝ)≤x by exact_mod_cast hx)
  have v : (P.card:ℝ) ≤ 68/β := by
    rw [le_div_iff₀ pos]
    apply le_of_mul_le_mul_right _ (Real.log_pos xu)
    push_cast at s
    linarith only [s,u,y]
  exact Nat.cast_le.mp (v.trans (Nat.le_ceil _))

def localSize (n p : ℕ) (a : Site H) := |val p (plain a) n|

theorem at_most_one (small : ∀ h ∈ H, h ≤ Localize.cutoff x) (i : p ∈ allPrimes x) :
    ∑ h : ↥H, (if p ∣ n+h.val then (1:ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  suffices (univ.filter fun h : ↥H => p ∣ n+h.val).card ≤ 1 by exact_mod_cast this
  rw [card_le_one]
  intro a u b v
  have w := (ends_rough i).1
  have y := (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp u).2).trans
    (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp v).2).symm
  exact Subtype.ext ((Nat.ModEq.add_left_cancel' n y).eq_of_lt_of_lt
    ((small _ a.property).trans_lt w) ((small _ b.property).trans_lt w))

theorem cost_at (n : ℕ) (small : ∀ h ∈ H, h ≤ Localize.cutoff x)
    (i : p ∈ allPrimes x) :
    ∑ a : Site H, localSize n p a ≤ (if p ∈ calls H x n then 2 else 1) * eu p ^ H.card := by
  have hp := (ends_rough i).2.2
  have r : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have y : (0:ℝ)<p-1 := by linarith
  have v (h : ↥H) :
      localSize n p (some h) ≤ 1/((p:ℝ)-1)+(if p ∣ n+h.val then 1 else 0) := by
    simp only [localSize,RootBasis.val,plain,Option.map_some,Erase.factor]
    by_cases d : p ∣ n+h.val
    · rw [ite_eq_left d,ite_eq_left d,show (1-(p:ℝ))/(p-1) = -1 by field_simp;ring]
      rw [abs_neg,abs_one]
      linarith only [show (0:ℝ) ≤ 1/(p-1:ℝ) by positivity]
    · rw [ite_eq_right d,ite_eq_right d,sub_zero,add_zero,abs_of_pos (by positivity)]
  have l := sum_le_sum (s:=univ) fun a _ => v a
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at l
  have b := bound_clean H hp
  rw [cleanSum H hp] at b
  rw [Fintype.sum_option,show localSize (H:=H) n p none = 1 by simp [localSize,plain,RootBasis.val]]
  split
  · linarith only [b.1,b.2,l,at_most_one (n:=n) small i]
  · rename_i e
    have zero : (∑ h : ↥H, (if p ∣ n+h.val then (1:ℝ) else 0)) = 0 :=
      sum_eq_zero fun h _ => ite_eq_right (fun t => e (mem_filter.mpr ⟨i,h,h.property,t⟩))
    linarith only [l,zero,b.2]
#print axioms call_count
#print axioms cost_at

end
end PrimeWindows.Gap.Frequency
