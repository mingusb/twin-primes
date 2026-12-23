module
public import RightKernel
public import BrunHighTarget

@[expose] public section


namespace PrimeWindows.Brun.Running.Extra
open Finset PrimeWindows.checks Real Endpoint Table19
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def price (b : ℕ) := (2:ℝ)/b

theorem unit_bound {a b c : ℕ} (h : c ∈ centers a b) : price b ≤ weight c := by
  obtain ⟨m,t⟩ := mem_filter.mp h
  have y := (mem_Ico.mp m).2
  have g : (3:ℝ) ≤ c := by exact_mod_cast positive t
  have q : (c:ℝ)+1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt y
  have j : (0:ℝ) < (c:ℝ)-1 := by linarith
  have p : (0:ℝ) < (c:ℝ)+1 := by positivity
  unfold price weight
  rw [show (2:ℝ)=1+1 by norm_num,add_div]
  exact add_le_add (one_div_le_one_div_of_le j (by linarith)) (one_div_le_one_div_of_le p q)

theorem lower {a b : ℕ} (h : a ≤ b) :
    ((centers a b).card:ℝ) * price b ≤ partialSum b - partialSum a := by
  have s : ∑ _c ∈ centers a b, price b ≤ ∑ c ∈ centers a b, weight c :=
    sum_le_sum (fun _ hc => unit_bound hc)
  rw [sum_const,nsmul_eq_mul] at s
  linarith only [s,add_block h]

theorem flat {b n : ℕ} (p : 0 < b) :
    (↑(2*10^30*n/b:ℕ):ℝ) ≤ K * ((n:ℝ)*price b) := by
  have h := Nat.div_mul_le_self (2*10^30*n) b
  unfold K price
  calc
    _ ≤ (↑(2*10^30*n:ℕ):ℝ)/b := (le_div_iff₀ (by exact_mod_cast p : (0:ℝ)<b)).mpr
        (by exact_mod_cast h)
    _ = _ := by push_cast; ring

def Safe (f : ℕ → ℝ) (d : ℝ) (qs : List Row) := ∀ q ∈ qs, Step f q ∧
  0 ≤ d+f q.start ∧ 0 ≤ d+f q.stop
def balance (d : ℝ) (f : ℕ → ℝ) (a : ℕ) :=
  (K:ℝ)*(partialSum a - (d+f a)*price a)

theorem passage {a b n : ℕ} {f : ℕ → ℝ} {d : ℝ} (u : 0<a) (h : a ≤ b)
    (w : Step f ⟨a,b,n⟩) (p : 0 ≤ d+f a) :
    (↑(2*10^30*n/b:ℕ):ℝ) ≤ balance d f b - balance d f a := by
  have j : price b ≤ price a :=
    div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr u) (Nat.cast_le.mpr h)
  have k := mul_le_mul_of_nonneg_left j p
  simp only [Step] at w
  unfold balance
  rw [←mul_sub]
  exact (flat (u.trans_le h)).trans (mul_le_mul_of_nonneg_left
    (by linarith only [k,lower h,congrArg (fun z : ℝ => z*price b) w])
    (Nat.cast_nonneg _))

#print axioms passage

end
end PrimeWindows.Brun.Running.Extra
