import SwitchScale

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}


variable {a : Demand}

def Ledger.weight (l : Ledger a x) :=
  l.applyTo (fun k => (x:ℝ)+k.y)

def Ledger.admitted (l : Ledger a x) (ε : ℝ) :=
  ∀ i ∈ l.ix, Testable (l.kernel i) ε

theorem by_plan (l : Ledger a x) (p : l.valid z 0) : l.admitted (z/40) := by
  intro i hi
  obtain ⟨_,j,r,v⟩ := p i hi
  exact r.allowed v

theorem no_cutoff (d : AP) (e : 0 < z) (B : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ {a : Demand} (l : Ledger a x), l.admitted z →
     actual x a ≤ l.principal+l.weight/(log x)^B := by
  filter_upwards [all_scales d e B] with x h
  intro a l m
  apply (pointwise l).trans
  unfold Ledger.principal Ledger.weight Ledger.applyTo
  rw [add_assoc,sum_div,←sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  dsimp only
  rw [separate,mul_add,add_le_add_iff_left, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h _ (m i hi))) (l.positive i hi)

theorem normalized {δ : ℝ} (p : 0<δ) (k : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ v : ℝ, v ≤ x * (log x)^k →
      v/(log x)^(k+3) ≤ δ * forecast x := by
  have ll : Tendsto (fun x : ℕ => log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ),ll.eventually (eventually_ge_atTop (1/δ))]
    with x h m
  intro v b
  have u : 0<log x := log_pos (by exact_mod_cast h)
  have q : 1 ≤ δ*log x := (div_le_iff₀' p).mp m
  apply le_trans _ (mul_le_mul_of_nonneg_left (scale x) p.le)
  rw [div_le_iff₀ (by positivity),pow_add]
  apply b.trans
  calc
    _ ≤ ((x:ℝ)*(log x)^k)*(δ*log x) := le_mul_of_one_le_right (by positivity) q
    _ = _ := by field_simp

def Compact (a : Demand) (c : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ j : ℕ,
    ∀ᶠ x : ℕ in atTop, ∃ l : Ledger a x, l.admitted ε ∧
      l.principal ≤ (c+δ)*forecast x ∧ l.weight ≤ x*(log x)^j

theorem compact_price (h : AP) {c : ℝ} (u : Compact a c) :
    TwinCharge.up (fun x => actual x a) c := by
  intro ε p
  have e : 0 < ε/2 := by positivity
  obtain ⟨t,v,j,m⟩ := u (ε/2) e
  filter_upwards [m,no_cutoff h v (j+3),normalized e j] with x g r f
  obtain ⟨l,w,z,b⟩ := g
  apply (r l w).trans
  linarith only [f _ b,z]

#print axioms no_cutoff
#print axioms compact_price

end
end Calculator.Switching
