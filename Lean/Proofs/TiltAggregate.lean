module
public import TiltSixteen

@[expose] public section


namespace PrimeWindows.Gap.Renewal.Omitted
open Knots Real
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 600

def full (M : Line → ℕ → ℝ) (f : Line → ℕ) (i : ℕ) :=
  0.2866*(mass M f i lines / 10^35)^2 + 33*1.04*0.121*(col16 M f i lines)^2

def units (f : Line → ℕ) (j : ℕ) :=
  28660 * column f j ^ 2 * 10^336 + 415272 * sixteen f j ^ 2

theorem scale_both {x y : ℝ} {p q : ℕ} (a : x^2 ≤ ((p^2:ℕ):ℝ)/10^78)
    (b : y^2 ≤ ((q^2:ℕ):ℝ)/10^484) :
    0.2866*(x/10^35)^2 + 33*1.04*0.121*y^2 ≤
        ((28660*p^2*10^336 + 415272*q^2:ℕ):ℝ) / 10^489 := by
  rw [div_pow]
  push_cast at a b ⊢
  linarith only [a,b]

theorem one {M : Line → ℕ → ℝ} (h : ValidInput M)
    (f : Line → ℕ) {i : ℕ} (hi : i < 107) :
    full M f i ≤ (units f (group i):ℝ) / 10^489 :=
  scale_both (column_charge f hi (h i hi)) (charge16 h f hi)

def aggregate (M : Line → ℕ → ℝ) (f : Line → ℕ) :=
  ((List.range 107).map (full M f)).sum

theorem cast (l : List ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ)
    (h : ∀ i ∈ l, f i ≤ (g i:ℝ) / 10^489) :
    (l.map f).sum ≤ ((l.map g).sum:ℝ) / 10^489 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact add_le_add (h _ (List.mem_cons_self ..)) (ih fun j a => h j (List.mem_cons_of_mem _ a))

theorem total {M : Line → ℕ → ℝ} (h : ValidInput M) (f : Line → ℕ) :
    aggregate M f ≤ (((List.range 16).map (part f)).sum:ℝ)/10^489 := by
  have t := cast (List.range 107) (full M f) (fun i => units f (group i))
    fun i hi => one h f (List.mem_range.mp hi)
  rw [grouped (units f)] at t
  exact t

def finalCost (M : Line → ℕ → ℝ) (f : Line → ℕ) :=
  10^6*(34*exp 21.3375839)*aggregate M f

theorem scale_final {x : ℝ} (p : 0 ≤ x) {m : ℕ} (r : x ≤ (m:ℝ)/10^489) :
    10^6*(34*exp 21.3375839)*x ≤
    ((m*65360000000*10^19:ℕ):ℝ)/(104*10^500) := by
  have t := mul_le_mul_of_nonneg_right cap_exp p
  push_cast
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<104*10^500)]
  linarith only [t,r]

theorem final_bound {M : Line → ℕ → ℝ} (h : ValidInput M) (f : Line → ℕ) :
    0 ≤ finalCost M f ∧ finalCost M f ≤ (fee f:ℝ)/(104*10^500) := by
  have p : 0 ≤ aggregate M f := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    unfold full
    positivity
  exact ⟨mul_nonneg (by positivity) p,scale_final p (total h f)⟩

theorem both_caps {M : Line → ℕ → ℝ} (h : ValidInput M) :
    (0 ≤ finalCost M outer ∧ finalCost M outer ≤ 0.06770427053) ∧
    (0 ≤ finalCost M inner ∧ finalCost M inner ≤ 0.04002914143) :=
  ⟨⟨(final_bound h outer).1,(final_bound h outer).2.trans Recompute.cut_in.p.2⟩,
   ⟨(final_bound h inner).1,(final_bound h inner).2.trans Recompute.cut_in.q.2⟩⟩

#print axioms both_caps
end
end PrimeWindows.Gap.Renewal.Omitted
