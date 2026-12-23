import ScreenWitness

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m : ℕ} {P η δ : ℝ}

def fits (m : ℕ) (P η : ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ i < 2*m+1, 0 ≤ c i) ∧ |P - cosRead (2*m+1) c 0| ≤ η

def agrees (m : ℕ) (δ : ℝ) (c : ℕ → ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ a < m, |v (angle m a) - cosRead (2*m+1) c (angle m a)| ≤ δ

def rawRadius (m : ℕ) (η δ : ℝ) := (η + 2*m*δ)/(2*m+1)
def best (m : ℕ) (P η δ : ℝ) := min ((P+η)/2) (rawRadius m η δ)
def decideAt (m : ℕ) (P η δ : ℝ) (v : ℝ → ℝ) :=
  if (P+η)/2 ≤ rawRadius m η δ then (P+η)/2 else combine m P v

theorem upper {c : ℕ → ℝ} {v : ℝ → ℝ} (h : fits m P η c) (g : agrees m δ c v) :
    |combine m P v - c 0| ≤ rawRadius m η δ := by
  have f : |(∑ a ∈ range m, v (angle m a)) - ∑ a ∈ range m, cosRead (2*m+1) c (angle m a)| ≤
      m*δ := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range m) (fun i a => g i (mem_range.mp a))
  have u := h.2
  rw [←extract m c,combine,combine,rawRadius,←sub_div,abs_div,abs_of_pos (by positivity :
    0 < 2*(m:ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le] at f u ⊢
  constructor <;> linarith only [f,u]

theorem limited {c : ℕ → ℝ} (h : fits m P η c) : 0 ≤ c 0 ∧ c 0 ≤ P+η := by
  have p : 0 ∈ range (2*m+1) := mem_range.mpr (by omega)
  have i := single_le_sum (f:=c) (fun d f => h.1 d (mem_range.mp f)) p
  have k := (abs_le.mp h.2).1
  simp only [cosRead,mul_zero,cos_zero,mul_one] at k
  exact ⟨h.1 0 (by omega),by linarith only [i,k]⟩

theorem guaranteed {c : ℕ → ℝ} {v : ℝ → ℝ} (h : fits m P η c) (g : agrees m δ c v) :
    |decideAt m P η δ v - c 0| ≤ best m P η δ := by
  unfold decideAt best
  split
  next l =>
    rw [min_eq_left l,abs_le]
    have i := limited h
    constructor <;> linarith only [i]
  next l =>
    rw [min_eq_right (le_of_not_ge l)]
    exact upper h g

#print axioms upper
#print axioms limited
#print axioms guaranteed
end
end GapTwo.Screen
