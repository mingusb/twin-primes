module
public import PoolCover

@[expose] public section


namespace GapTwo.Pool
open Strip Strip.Survivor Strip.Triple Finset Filter Real Classical
noncomputable section

variable {k X Q u : ℕ}

theorem clean (x : 1 ≤ X) (b : u ∈ Quad.group X) {q : ℕ} (v : q ∈ Switch.base X) :
    u.Coprime q := by
  have a : 0 ≤ Switch.z X := by unfold Switch.z;positivity
  obtain ⟨_,d,p⟩ := (Barrier.head_iff a).mp v
  have w : (q:ℝ) ≤ (Y X:ℝ)^(0.218:ℝ) :=
    (d.trans (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (show X ≤ Y X by unfold Y;omega)) (by norm_num : (0:ℝ) ≤ 0.2))).trans
      (Real.rpow_le_rpow_of_exponent_le (yp X).le (by norm_num))
  have free {r : ℕ} {t : ℝ} (l : r ∈ band X 0.218 t) : r.Coprime q := by
    obtain ⟨pr,i,_⟩ := band_mem.mp l
    have y : q < r := Nat.cast_lt.mp (w.trans_lt ((lt_log pr.pos).mp i))
    exact (Nat.coprime_primes pr p).mpr y.ne'
  obtain ⟨⟨r,s,t⟩,j,rfl⟩ := mem_image.mp (mem_filter.mp b).1
  simp only [Quad.box,mem_product] at j
  exact ((free j.1).mul_left (free j.2.1)).mul_left (free j.2.2)

theorem local_cost (p : 0 < k) {S : Finset ℕ}
    (h : ∀ q ∈ S, k+3 ≤ q) (b : S.card ≤ k) : 1 ≤ Barrier.V S * 3 := by
  have d : 0 < (k:ℝ) := Nat.cast_pos.mpr p
  have t (q : ℕ) (l : q ∈ S) : 1 ≤ (1-Barrier.g q)*(1+1/(k:ℝ)) := by
    have y : (k:ℝ)+3 ≤ q := by exact_mod_cast h q l
    have w : (0:ℝ) < q-1 := by linarith
    rw [Barrier.g]
    field_simp
    linarith
  have u : 1 ≤ Barrier.V S * (1+1/(k:ℝ))^S.card := by
    rw [Barrier.V,←prod_const,←prod_mul_distrib]
    exact one_le_prod₀ t
  have v : (1+1/(k:ℝ))^S.card ≤ 3 := by
    have e : 1 + 1/(k:ℝ) ≤ exp (1/(k:ℝ)) := by linarith only [Real.add_one_le_exp (1/(k:ℝ))]
    refine ((pow_le_pow_right₀ (by simp : (1:ℝ) ≤ 1+1/(k:ℝ)) b).trans
      (pow_le_pow_left₀ (by positivity) e k)).trans ?_
    rw [←Real.exp_natCast_mul,mul_one_div,div_self d.ne']
    exact Real.exp_one_lt_three.le
  exact u.trans (mul_le_mul_of_nonneg_left v (Barrier.V_pos (fun q i => by have := h q i;omega)))

theorem controlled (p : 0 < k) : Switch.controlled (blocks k) := by
  filter_upwards [eventually_ge_atTop 1] with X x
  intro m w
  obtain ⟨⟨Q,u⟩,i,rfl⟩ := mem_image.mp w
  obtain ⟨g,b⟩ := mem_product.mp i
  let P := Switch.panel (Switch.base X) (Q*u)
  let S := (Switch.base X).filter fun q => ¬ (Q*u).Coprime q
  have a : 0 ≤ Switch.z X := by unfold Switch.z;positivity
  have t : S ⊆ Q.primeFactors := by
    intro q l
    obtain ⟨v,h⟩ := mem_filter.mp l
    have r := (Thin.good a q v).2
    have c := clean x b v
    have d : q ∣ Q := by
      by_contra e
      exact h (((r.coprime_iff_not_dvd.mpr e).symm).mul_left c)
    exact Nat.mem_primeFactors.mpr ⟨r,d,(good g).1.ne'⟩
  have n := (card_le_card t).trans ((Moving.forgotten _).trans_eq (good g).2.2)
  have e := local_cost p (fun q v => tall g (Nat.mem_primeFactors.mp (t v)).1
    (Nat.mem_primeFactors.mp (t v)).2.1) n
  have pos : 0 ≤ Barrier.V P := Barrier.V_pos (fun q v => (Thin.good a q (mem_filter.mp v).1).1)
  have y : Barrier.W (Switch.z X) = Barrier.V P * Barrier.V S :=
    (prod_filter_mul_prod_filter_not (Switch.base X) (Q*u).Coprime (fun q => 1-Barrier.g q)).symm
  change Thin.density P 0 ≤ _
  rw [show Thin.density P 0 = Barrier.V P by simp [Thin.density,Thin.unit,Barrier.V],y]
  linarith only [mul_le_mul_of_nonneg_left e pos]

#print axioms controlled
end
end GapTwo.Pool
