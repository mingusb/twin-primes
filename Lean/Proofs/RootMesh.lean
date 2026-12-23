module
public import RootResidue

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


open MeasureTheory
variable {φ : Test} {L : ℝ}

theorem mesh {u v : ℝ} (h : Lip φ L) (hu : 1 ≤ u) (hv : v ≤ 2) (h0 : u ≤ v) :
    |(v-u)*φ.g v - ∫ t in u..v, φ.g t| ≤ L*(v-u)*(v-u) := by
  have z : IntervalIntegrable φ.g volume u v :=
    φ.smooth.continuous.intervalIntegrable _ _
  have i : IntervalIntegrable (fun _ => φ.g v) volume u v := intervalIntegrable_const
  have e : ∀ t ∈ Set.uIoc u v, ‖φ.g v-φ.g t‖ ≤ L*(v-u) := by
    intro t ht
    rw [Set.uIoc_of_le h0] at ht
    rw [Real.norm_eq_abs]
    refine (h.2 v ⟨hu.trans h0,hv⟩ t ⟨hu.trans ht.1.le,ht.2.trans hv⟩).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1.le _) h.1
  have j := intervalIntegral.norm_integral_le_of_norm_le_const e
  rwa [intervalIntegral.integral_sub i z,intervalIntegral.integral_const,
    smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h0)] at j

def point (x n : ℕ) := (n:ℝ)/x

theorem tile {x M : ℕ} (hx : 0 < x) (hm : 0 < M) (a : ℕ) (h : Lip φ L)
    (n : ℕ) (hn : n ∈ Ico x (2*x)) :
    |(if n+1 ≡ a [MOD M] then φ.g (point x (n+1)) else 0) +
      (phase M a (n+1)*φ.g (point x (n+1)) - phase M a n*φ.g (point x n)) -
      (x:ℝ)/M * (∫ t in point x n..point x (n+1), φ.g t)| ≤ 2*L/x := by
  have xp : (0:ℝ) < x := by positivity
  have mp : (1:ℝ) ≤ M := by exact_mod_cast hm
  obtain ⟨hi,hj⟩ := mem_Ico.mp hn
  have hu : 1 ≤ point x n := by rw [point,one_le_div xp]; exact_mod_cast hi
  have hv : point x (n+1) ≤ 2 := by rw [point,div_le_iff₀ xp]; exact_mod_cast hj
  have d : point x (n+1)-point x n = 1/(x:ℝ) := by
    simp only [point,Nat.cast_add,Nat.cast_one]; ring
  have h0 : point x n ≤ point x (n+1) := sub_nonneg.mp (d.symm ▸ (by positivity : 0 ≤ 1/(x:ℝ)))
  let v := point x (n+1)
  let u := point x n
  let z := ∫ t in u..v, φ.g t
  have k : |φ.g v-φ.g u| ≤ L/x := by
    have p := h.2 v ⟨hu.trans h0,hv⟩ u ⟨hu,h0.trans hv⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h0),show v-u = _ from d,mul_one_div] at p
    exact p
  have b : |1/(x:ℝ)*φ.g v-z| ≤ L*(1/(x:ℝ))*(1/x) := by
    simpa only [d,v,u,z] using mesh h hu hv h0
  have r : |phase M a n*(φ.g v-φ.g u)| ≤ L/x := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (phase_small hm a n)).trans k
  have y : |(x:ℝ)/M*(1/(x:ℝ)*φ.g v-z)| ≤ L/x := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ x/M)]
    calc
      _ ≤ (x:ℝ)*(L*(1/(x:ℝ))*(1/x)) :=
        mul_le_mul (div_le_self xp.le mp) b (abs_nonneg _) xp.le
      _ = _ := by field_simp
  have q := next hm a n
  have t : (if n+1 ≡ a [MOD M] then φ.g v else 0) =
      (if n+1 ≡ a [MOD M] then (1:ℝ) else 0)*φ.g v := by split <;> ring
  change |(if n+1 ≡ a [MOD M] then φ.g v else 0)+
    (phase M a (n+1)*φ.g v - phase M a n*φ.g u) - (x:ℝ)/M*z| ≤ _
  rw [t,show (if n+1 ≡ a [MOD M] then (1:ℝ) else 0) = _ from eq_sub_of_add_eq q,
    show (phase M a n + 1/M - phase M a (n+1))*φ.g v +
      (phase M a (n+1)*φ.g v - phase M a n*φ.g u) - (x:ℝ)/M*z =
      phase M a n*(φ.g v-φ.g u)+(x:ℝ)/M*(1/x*φ.g v-z) by
        field_simp; ring]
  exact (abs_add_le _ _).trans ((add_le_add r y).trans_eq (by ring))

#print axioms tile

end
end PrimeWindows.Gap.RootBasis
