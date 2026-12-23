module
public import WheelOutput

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

def harmonic (M : ℕ) (x : ℝ) (n : ℕ) :=
  if n.Coprime M then exp (-(n:ℝ)*x)/(n:ℝ) else 0
def hsum (M : ℕ) (x : ℝ) := ∑' n, harmonic M x n

theorem sameSeries (x : ℝ) (n : ℕ) : part ∅ x n = harmonic 210 x n := by
  simp only [part,w,harmonic]
  split <;> ring

theorem range_bound (M : ℕ) (x : ℝ) (n : ℕ) :
    0 ≤ harmonic M x n ∧ harmonic M x n ≤ exp (-(n:ℝ)*x) := by
  by_cases h : n = 0
  · subst n
    simp [harmonic]
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  unfold harmonic
  split
  · exact ⟨by positivity,div_le_self (exp_pos _).le l⟩
  exact ⟨le_rfl,(exp_pos _).le⟩

theorem hsums (M : ℕ) {x : ℝ} (hx : 0 < x) : HasSum (harmonic M x) (hsum M x) :=
  ((base_summable hx).of_nonneg_of_le (fun i => (range_bound M x i).1)
    (fun i => (range_bound M x i).2)).hasSum

theorem unitSum {x : ℝ} (hx : 0 < x) : hsum 1 x = -log (1-exp (-x)) := by
  apply HasSum.tsum_eq
  rw [←hasSum_nat_add_iff' 1]
  have f : harmonic 1 x = fun n : ℕ => exp (-(n:ℝ)*x)/(n:ℝ) := by
    funext n
    exact ite_eq_left (Nat.coprime_one_right n)
  rw [f,Finset.sum_range_one,Nat.cast_zero,div_zero,sub_zero]
  have a : |exp (-x)| < 1 := by rw [abs_of_pos (exp_pos _),Real.exp_lt_one_iff];linarith
  convert Real.hasSum_pow_div_log_of_abs_lt_one a using 1
  funext n
  dsimp only
  rw [neg_mul,←mul_neg,Real.exp_nat_mul,Nat.cast_add,Nat.cast_one]

theorem remove_factor {p M : ℕ} (pr : p.Prime) (cop : p.Coprime M) {x : ℝ} (hx : 0 < x) :
    hsum (M*p) x = hsum M x - 1/(p:ℝ)*hsum M (p*x) := by
  let f (n : ℕ) := if p ∣ n then harmonic M x n else 0
  have ppos := pr.pos
  have inj : Function.Injective fun n : ℕ => p*n :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left ppos e
  have a : HasSum f (1/(p:ℝ)*hsum M (p*x)) := by
    rw [← inj.hasSum_iff (show ∀ n ∉ Set.range (fun i : ℕ => p*i), f n = 0 from by
      intro n hn
      have h : ¬ p ∣ n := fun ⟨i,hi⟩ => hn ⟨i,hi.symm⟩
      simp [f,h])]
    have h := (hsums M (show 0 < (p:ℝ)*x by positivity)).mul_left (1/(p:ℝ))
    convert h using 1
    funext n
    simp only [Function.comp_apply,f,dvd_mul_right,ite_true,harmonic]
    by_cases hn : n.Coprime M
    · rw [ite_eq_left hn,ite_eq_left (cop.mul_left hn),Nat.cast_mul,
        show -((p:ℝ)*n)*x = -(n:ℝ)*((p:ℝ)*x) from by ring]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    rw [ite_eq_right hn,ite_eq_right (fun u => hn (Nat.coprime_mul_iff_left.mp u).2),mul_zero]
  have fsum := (hsums M hx).sub a
  have e : harmonic (M*p) x = fun n => harmonic M x n - f n := by
    funext n
    have eq : n.Coprime (M*p) ↔ n.Coprime M ∧ ¬p ∣ n :=
      Nat.coprime_mul_iff_right.trans (and_congr_right fun _ =>
        Nat.coprime_comm.trans pr.coprime_iff_not_dvd)
    by_cases u : p ∣ n <;> simp [f,harmonic,eq,u]
  rw [hsum,e,fsum.tsum_eq]


end Wheel

end
end PrimeWindows.Brun.Pole.Gu
