module
public import ConductorMass

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

/-- A scalar estimate on a series without character coefficients. -/
def Lower (b : ℝ) :=
  ∀ v : ℝ, V ≤ v → (v+eta)/4-edge*exp (-(v-V)/8) ≤ G v uniform/b

theorem paid {b : ℝ} {p q : ℕ} (hb : minB ≤ b) (hg : Lower b)
    (a : Nat.Prime p) (c : Nat.Prime q) (h : p ≤ q+2) :
    Supports b (fun N n => sqr b n q N) p := by
  unfold Supports
  split
  · rename_i he
    have v := Real.exp_log (show 0 < (p:ℝ) by exact_mod_cast a.pos)
    have vv := Real.add_one_le_exp (log p)
    have hp : 10 < (p:ℝ) := by unfold V at he; linarith
    have np : 10 < p := by exact_mod_cast hp
    have vt : V+(log p - V) = log p := by ring
    have g := hg _ he
    have ht := sub_nonneg.mpr he
    have ht' : exp (-(log p-V)/8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have low : 0 ≤ G (log p) uniform - leak*b*exp (-(log p-V)/8) := by
      have l := (polynomial ht (exp_pos _).le ht'
        (H:=4*(G (log p) uniform/b-leak*exp (-(log p-V)/8))) (by rw [vt]; linarith only [g])).1
      have e : 0 < b := lt_of_lt_of_le (by norm_num [minB,delta,C]) hb
      have w : leak*exp (-(log p-V)/8) ≤ G (log p) uniform/b := by linarith only [l]
      linarith only [(le_div_iff₀ e).mp w]
    refine ⟨G (log p) uniform, G (log p) (ratio p q)^2, by rw [vt]; exact g,
      pow_le_pow_left₀ low (transfer a c h he v hb) 2, ?_⟩
    have m : 0 < log p := lt_of_lt_of_le (by norm_num [V]) he
    have w := wheel_twin a c (by omega) (by omega)
    have e := (square_limit p q).const_mul (paidAt p * scale b (log p-V))
    simp only [sqr,scalar,w,ite_eq_left he,ArithmeticFunction.vonMangoldt_apply_prime a,
      div_self m.ne',mul_one,one_mul,← mul_assoc]
    exact e
  · rename_i he
    intro k
    simp [sqr,scalar,he]

#print axioms paid
end
end PrimeWindows.Brun.Pole.Gu
