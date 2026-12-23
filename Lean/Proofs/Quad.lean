module
public import Filtered
public import PlusSquare

@[expose] public section


/-! Change the first cutoff to leave more prime neighbors, then
charge every possible four-factor start separately. Ordered prime
factors may coincide. -/
namespace GapTwo.Quad
open Strip Strip.Triple Strip.Survivor.Ordinary GapTwo.Left GapTwo.Shared
open Real Finset Filter Classical
open ArithmeticFunction hiding log
noncomputable section

def cut (X : ℕ) := auxSize X 0.801
def box (X : ℕ) :=
  band X 0.218 0.25 ×ˢ (band X 0.218 0.261 ×ˢ band X 0.218 0.282)
def joint (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
def group (X : ℕ) := ((box X).image joint).filter fun m => atLog X m ≤ 3/4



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


#print axioms extract4
end
end GapTwo.Quad
