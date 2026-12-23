module
public import ConvolutionFrame

@[expose] public section


namespace Calculator.Convolution
open Finset Real Calculator.Switching
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200

namespace Window
variable {w : Window} {q d a : ℕ} {E : ℝ}

def uniform (w : Window) (d q : ℕ) (E : ℝ) :=
  ∀ b L H : ℕ, b.Coprime q →
    |∑ r ∈ w.Q ∩ Ioc L H, defect d q b r| ≤ (w.V:ℝ)*E

theorem slice_error (u : w.uniform d q E) (ep : 0 ≤ E) (pos : 0 < q)
    (ha : a.Coprime q) (p : ℕ) :
    |∑ r ∈ w.slice p, defect d q a (p*r)| ≤ (w.V:ℝ)*E := by
  by_cases h : p.Coprime q ∧ p.Coprime d
  · obtain ⟨b,hb,e⟩ := ratio pos ha h.1
    simp_rw [pull h.1 h.2 e]
    exact u b _ _ hb
  · rw [sum_eq_zero (fun _ _ => zero ha h),abs_zero]
    positivity

theorem grouped (u : w.uniform d q E) (ep : 0 ≤ E) (pos : 0 < q)
    (ha : a.Coprime q) :
    |∑ m ∈ w.targets, defect d q a m| ≤ 4*w.N*E := by
  rw [partition]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p ∈ w.P, (w.V:ℝ)*E := sum_le_sum fun p _ => slice_error u ep pos ha p
    _ = ↑w.P.card*w.V*E := by rw [sum_const,nsmul_eq_mul,← mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ ep
      exact_mod_cast (Nat.mul_le_mul_right w.V w.count).trans w.height

theorem conductor (w : Window) (h : w.targets.Nonempty) :
    1 < w.V ∧ w.N ≤ w.V^3 := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨⟨p,r⟩,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨ps,rs⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hr,_,z⟩ := w.large _ rs
  have a : p < r := (w.lawful hp).2.2
  have b : w.N < 2*(p*r) := (mem_filter.mp hp).2.2.1
  have v := hr.one_lt.trans_le z
  refine ⟨v,b.le.trans ?_⟩
  rw [show w.V^3 = w.V*(w.V*w.V) by ring]
  exact Nat.mul_le_mul v (Nat.mul_le_mul (a.le.trans z) z)

theorem sw {C : ℝ} {A : ℕ} (c : 0 ≤ C) (u : w.uniform d q (C/(log w.V)^A))
    (pos : 0 < q) (ha : a.Coprime q) :
    |∑ m ∈ w.targets, defect d q a m| ≤ 4*3^A*C*w.N/(log w.N)^A := by
  rcases w.targets.eq_empty_or_nonempty with e|e
  · rw [e,sum_empty,abs_zero]
    have l : 0 ≤ log w.N := Real.log_natCast_nonneg _
    positivity
  obtain ⟨v,t⟩ := w.conductor e
  have l : 0 < log w.V := log_pos (by exact_mod_cast v)
  obtain ⟨m,hm⟩ := e
  obtain ⟨⟨p,r⟩,hp,rfl⟩ := mem_image.mp hm
  have t2 : 1 < w.N := (Nat.one_lt_mul_iff.mpr
    ⟨(w.lawful hp).1.pos,(w.lawful hp).2.1.pos,Or.inl (w.lawful hp).1.one_lt⟩).trans_le
      (mem_filter.mp hp).2.2.2
  have lp : 0 < log w.N := log_pos (by exact_mod_cast t2)
  have hlog : log w.N ≤ 3*log w.V := by
    simpa only [log_pow,Nat.cast_ofNat] using
      log_le_log (by positivity) (show (w.N:ℝ) ≤ (w.V:ℝ)^3 by exact_mod_cast t)
  apply (grouped u (by positivity) pos ha).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := pow_le_pow_left₀ lp.le hlog A
  rw [mul_pow] at h
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (w.N:ℝ)*C)]


end Window
end
end Calculator.Convolution
