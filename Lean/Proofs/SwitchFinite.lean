module
public import SwitchWindow
public import ForecastScale

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}


theorem term {m d : ℕ} (p : 0<d) : |countResidue m d-expected m d| ≤ 1 := by
  have v : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr p
  have f : 0≤expected m d ∧ expected m d ≤ 1 := by
    unfold expected
    split
    · exact ⟨by positivity,inv_le_one_of_one_le₀ v⟩
    · norm_num
  rw [abs_le]
  unfold countResidue
  split <;> constructor <;> linarith only [f.1,f.2]

theorem Block.occupied {k : Block} (e : k.unit) {m : ℕ} (h : m ∈ k.domain) : 0 < m := by
  have v := (e.2 m h).1
  omega

theorem Block.length {k : Block} (e : k.unit) : k.domain.card ≤ k.band := by
  have v : k.domain ⊆ Icc 1 k.band :=
    fun m h => mem_Icc.mpr ⟨Block.occupied e h,(e.2 m h).2.1⟩
  simpa using card_le_card v

theorem triangle {S : Finset ℕ} {f : ℕ → ℝ} {c : ℝ} {b : ℕ} (p : 0≤c) (h : S.card≤b)
    (e : ∀ m ∈ S, |f m| ≤ c) : |∑ m ∈ S, f m| ≤ b*c := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum e).trans
  simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h : (S.card:ℝ) ≤ b) p

theorem tensor {k : Kernel}
    (m : k.M.unit) (a : k.A.unit) (b : k.B.unit) (c : k.C.unit) :
    |delta k| ≤ (k.A.band:ℝ)*k.B.band*k.C.band*(k.R*k.M.band:ℝ) := by
  have v : (root k.R).card ≤ k.R := by
    simpa [root] using card_le_card (filter_subset _ (Icc 1 k.R) : root k.R ⊆ Icc 1 k.R)
  unfold delta sweep
  rw [mul_assoc (k.A.band:ℝ) k.B.band, mul_assoc, mul_assoc (k.B.band:ℝ)]
  refine triangle (by positivity) (Block.length a) (fun i hi => ?_)
  refine triangle (by positivity) (Block.length b) (fun j hj => ?_)
  refine triangle (by positivity) (Block.length c) (fun h hh => ?_)
  refine triangle (by positivity) v (fun p _ => ?_)
  rw [← mul_one (k.M.band:ℝ)]
  refine triangle zero_le_one (Block.length m) (fun n hn => ?_)
  have d := Nat.mul_pos (Nat.mul_pos (Block.occupied a hi) (Block.occupied b hj)) (Block.occupied c hh)
  have prod {r s : ℝ} (h : |r| ≤ 1) (t : |s| ≤ 1) : |r*s| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul, mul_one] using mul_le_mul h t (abs_nonneg _) zero_le_one
  exact prod (prod (prod (prod (a.2 i hi).2.2 (b.2 j hj).2.2) (c.2 h hh).2.2)
      (m.2 n hn).2.2) (term d)

theorem small_boxes {k : Kernel} {ε : ℝ} (e : 0≤ε) (t : Testable k ε) :
    |delta k| ≤ 4*(k.y:ℝ)^2 := by
  obtain ⟨u,a,b,c,f,sa,sb,sc,p,q,r⟩ := t
  have one : (1:ℝ) < k.y := by exact_mod_cast f.1
  have pos : 0 < (k.y:ℝ) := zero_lt_one.trans one
  have pop : (k.A.band:ℝ)*k.B.band*k.C.band ≤ (k.y:ℝ)^((5:ℝ)/8) := by
    apply (mul_le_mul (mul_le_mul sa.2 sb.2 (by positivity) (by positivity))
      sc.2 (by positivity) (by positivity)).trans
    rw [← Real.rpow_add pos,← Real.rpow_add pos]
    apply Real.rpow_le_rpow_of_exponent_le one.le
    linarith only [e,p,q,r]
  have size : (k.A.band:ℝ)*k.B.band*k.C.band ≤ (k.y:ℝ) := by
    exact pop.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one.le (by norm_num : (5:ℝ)/8 ≤ 1))
  have base : (k.R:ℝ)*k.M.band ≤ 4*k.y := by exact_mod_cast f.2.2.2.2.1
  apply (tensor f.2.2.1 sa.1.1 sb.1.1 sc.1.1).trans
  exact (mul_le_mul size base (by positivity) pos.le).trans_eq (by ring)

#print axioms small_boxes

end
end Calculator.Switching
