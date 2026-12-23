import LadderUniform

namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

variable {X m r : ℕ} {b : ℝ}

def response (X m : ℕ) :=
  2 * circle X m / (((2*m+1:ℕ):ℝ) * forecast X)

def population (X k : ℕ) := ((rough X k).card : ℝ) / forecast X

def offset (m r : ℕ) :=
  exp (-eulerMascheroniConstant) * ((2*m+2:ℕ):ℝ) * (1-price r) / ((2*m+1:ℕ):ℝ)

theorem identity (x : 4 ≤ X) (m : ℕ) :
    (Soft.twins X).card / forecast X - response X m =
      population X (2*m+2) / ((2*m+1:ℕ):ℝ) := by
  have e := half_exact (by omega : 2 ≤ X) (m:=m) (retain (within x (by omega)))
  have f := Moving.positive (by omega : 1 < X)
  have y : 0 < ((2*m+1:ℕ):ℝ) := by positivity
  unfold response population
  field_simp
  linarith only [e]

theorem ratio_fee {k : ℕ} (p : 0 < k) :
    Tendsto (fun X => fee X k / forecast X) atTop
      (𝓝 (exp (-eulerMascheroniConstant) * k)) := by
  have q := Chen.mass_ratio (by positivity : (0:ℝ) < 1/k)
  rw [div_div_eq_mul_div,div_one] at q
  simpa only [Chen.mass,fee,edge,mul_comm] using q

theorem lower (p : 2 ≤ r) (h : 25*(r+1) ≤ 6*(2*m+2)) (l : b < offset m r) :
    ∀ᶠ X : ℕ in atTop, b < (Soft.twins X).card / forecast X - response X m := by
  rw [offset,lt_div_iff₀ (by positivity)] at l
  obtain ⟨a,i,j⟩ := exists_between l
  have v := (ratio_fee (by omega : 0 < 2*m+2)).mul_const (1-price r)
  filter_upwards [counted (sub_pos.mpr i),v.eventually (lt_mem_nhds j),eventually_ge_atTop 4]
    with X z y x
  have u := abs_le.mp (z _ _ (by omega : 0 < 2*m+2) p h)
  have f := Moving.positive (by omega : 1 < X)
  rw [identity x,population,lt_div_iff₀ (by positivity),lt_div_iff₀ f]
  rw [div_mul_eq_mul_div,lt_div_iff₀ f] at y
  linarith only [u.1,y]

theorem implication (p : 2 ≤ r) (h : 25*(r+1) ≤ 6*(2*m+2))
    (l : b < offset m r) (g : ∀ N : ℕ, ∃ X ≥ N, -b ≤ response X m) : Shared.Goal := by
  obtain ⟨t,z⟩ := eventually_atTop.mp (lower p h l)
  intro N
  obtain ⟨X,x,w⟩ := g (N+t+2)
  have f := Moving.positive (by omega : 1 < X)
  apply Screen.force (by omega : N ≤ X)
  have v : 0 < (Soft.twins X).card / forecast X := by linarith only [w,z X (by omega)]
  simpa only [zero_mul] using (lt_div_iff₀ f).mp v

#print axioms identity
#print axioms ratio_fee
#print axioms lower
#print axioms implication
end
end GapTwo.Ladder
