module
public import WheelLimit

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

theorem erasure {s : Finset ℕ} (hs : ok s) {p : ℕ} (hp : good p) (out : p ∉ s)
    (n : ℕ) : w s (p*n) = (1/(p:ℝ))*w s n := by
  unfold w
  by_cases co : n.Coprime 210
  · rw [ite_eq_left ((clean hp).mul_left co),ite_eq_left co]
    have a : (∏ i ∈ s, boost i (p*n)) = ∏ i ∈ s, boost i n := by
      refine prod_congr rfl fun i hi => ?_
      have c := (Nat.coprime_primes (hs i hi).2 hp.2).mpr
        (show i ≠ p by rintro rfl; exact out hi)
      have c2 := c.pow_left 2
      rw [sq] at c2
      simp only [boost,c.dvd_mul_left,c2.dvd_mul_left]
    rw [a,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv,one_mul]
    ring
  rw [ite_eq_right (fun h => co (Nat.coprime_mul_iff_left.mp h).2),ite_eq_right co,mul_zero]

def drop (s : Finset ℕ) (p : ℕ) (x : ℝ) (n : ℕ) :=
  if p ∣ n then part s x n else 0

theorem shifted {s : Finset ℕ} (hs : ok s) {p : ℕ} (hp : good p) (out : p ∉ s)
    (k : ℕ) (hk : k = p ∨ k = p*p) {x : ℝ} (hx : 0 < x) :
    HasSum (drop s k x) (1/(k:ℝ)*H s (k*x)) := by
  have hk' : 0 < k := by rcases hk with rfl|rfl <;> have := hp.2.pos <;> positivity
  have inj : Function.Injective fun n : ℕ => k*n := fun _ _ h => Nat.eq_of_mul_eq_mul_left hk' h
  rw [← inj.hasSum_iff (show ∀ n ∉ Set.range (fun i : ℕ => k*i), drop s k x n = 0 from by
    intro n hn
    have h : ¬ k ∣ n := fun ⟨i,hi⟩ => hn ⟨i,hi.symm⟩
    simp [drop,h])]
  have a : 0 < (k:ℝ)*x := by positivity
  unfold H
  convert (paid_part hs a).hasSum.mul_left (1/(k:ℝ)) using 1
  funext n
  have div : w s (k*n) = 1/(k:ℝ)*w s n := by
    rcases hk with rfl|rfl
    · exact erasure hs hp out n
    rw [mul_assoc,erasure hs hp out,erasure hs hp out,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv,one_mul]
    ring
  simp only [Function.comp_apply,drop,dvd_mul_right,ite_true,part,div,Nat.cast_mul]
  rw [show -((k:ℝ)*n)*x = -(n:ℝ)*((k:ℝ)*x) from by ring]
  ring

def c (p : ℕ) : ℝ := 1/((p:ℝ)*(p-2))

theorem advance {s : Finset ℕ} (hs : ok s) {p : ℕ} (hp : good p) (out : p ∉ s)
    {x : ℝ} (hx : 0 < x) :
    H (insert p s) x = H s x + c p * (2 * H s (p*x) - H s ((p:ℝ)^2*x)) := by
  have j := ((paid_part hs hx).hasSum.add
    ((shifted hs hp out p (.inl rfl) hx).mul_left (2/((p:ℝ)-2)))).sub
      ((shifted hs hp out (p*p) (.inr rfl) hx).mul_left ((p:ℝ)/((p:ℝ)-2)))
  have a7 : 7 < (p:ℝ) := by exact_mod_cast hp.1
  have a2 : 0 < (p:ℝ)-2 := by linarith
  have a0 : 0 < (p:ℝ) := by positivity
  have b : part (insert p s) x = (fun n => part s x n +
      2/((p:ℝ)-2)*drop s p x n - (p:ℝ)/((p:ℝ)-2)*drop s (p*p) x n) := by
    funext n
    have eq : part (insert p s) x n = boost p n * part s x n := by
      unfold part w
      rw [prod_insert out]
      split <;> ring
    rw [eq,boost,drop,drop]
    by_cases hd : p*p ∣ n
    · have hd' : p ∣ n := dvd_trans (dvd_mul_right p p) hd
      rw [ite_eq_left hd',ite_eq_left hd,ite_eq_left hd',ite_eq_left hd]
      field_simp
      ring
    rw [ite_eq_right hd,ite_eq_right hd]
    split
    · field_simp
      ring
    ring
  unfold H
  rw [b,j.tsum_eq,Nat.cast_mul]
  unfold H c
  simp only [sq]
  field_simp
  ring

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
