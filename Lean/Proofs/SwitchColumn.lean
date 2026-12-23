module
public import SwitchSites

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

def compress (p : ℕ × ℕ) := p.1*p.2
def Ordered (p : ℕ × ℕ) := p.1.Prime ∧ p.2.Prime ∧ p.1 < p.2

theorem unique {b c : ℕ × ℕ} (p : Ordered b) (q : Ordered c)
    (e : compress b = compress c) : b = c := by
  unfold compress at e
  have f : b.1 ∣ c.1*c.2 := by rw [← e];exact dvd_mul_right _ _
  have g : c.1 ∣ b.1*b.2 := by rw [e];exact dvd_mul_right _ _
  have min {a b c : ℕ} (x : a.Prime) (y : b.Prime) (z : c.Prime) (w : b < c)
      (k : a ∣ b*c) : b ≤ a := by
    rcases x.dvd_mul.mp k with h|h
    · exact (Nat.prime_dvd_prime_iff_eq x y).mp h |>.ge
    · exact w.le.trans ((Nat.prime_dvd_prime_iff_eq x z).mp h).ge
  have l := le_antisymm (min q.1 p.1 p.2.1 p.2.2 g) (min p.1 q.1 q.2.1 q.2.2 f)
  rw [l] at e
  exact Prod.ext l (Nat.eq_of_mul_eq_mul_left q.1.pos e)

theorem sum_pairs (B : Finset (ℕ × ℕ)) (h : ∀ b ∈ B, Ordered b)
    (f : ℕ → ℝ) :
    ∑ b ∈ B, f (compress b) = ∑ m ∈ B.image compress, f m := by
  apply Eq.symm
  exact sum_image (fun b hb c hc => unique (h b hb) (h c hc))

/-- No divisor-function loss when regrouping the ordered primes.
The upper and coprime main terms both use this same identity. -/
theorem ranked (A : Finset ℕ) (B : Finset (ℕ × ℕ)) (h : ∀ b ∈ B, Ordered b)
    (f : ℕ → ℝ) :
    (∑ r ∈ A, ∑ b ∈ B, f (r*b.1*b.2)) =
    ∑ r ∈ A, ∑ m ∈ B.image compress, f (r*m) := by
  apply sum_congr rfl
  intro r _
  simpa only [compress,mul_assoc] using sum_pairs B h (fun n => f (r*n))

theorem unit_column (B : Finset (ℕ × ℕ)) (h : ∀ b ∈ B, Ordered b) (m : ℕ) :
    (B.filter fun b => compress b = m).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨x,r⟩ := mem_filter.mp hi
  obtain ⟨y,s⟩ := mem_filter.mp hj
  exact unique (h i x) (h j y) (r.trans s.symm)

theorem point20 (pos : 1 < x)
    (paid : 0 < TwinBins.repair (weight (TwinCharge.trial x).next (n+2))) :
    (n+2).minFac.Prime ∧ (n+2).minFac ∣ (n+2) ∧
    1/12 ≤ size x (n+2).minFac ∧ size x (n+2).minFac < 1/3 := by
  have w := supported pos paid
  exact ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by linarith [w.1],by linarith [w.2]⟩

#print axioms ranked
#print axioms unit_column
#print axioms point20

end
end Calculator.Switching
