module
public import BrunOperand

@[expose] public section


namespace PrimeWindows.Brun.Compensated
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

/-- Entries of the next addition may themselves be the result of
a compensated sum. Their exact total is carried as a list, so that
the final hypothesis on coverage can be a permutation of the inputs. -/
def Layer : ℕ → List ℝ → ℝ → Prop
  | 0, xs, v => ∃ a, xs = [a] ∧ Close (1/10^15) a v
  | k+1, xs, v => ∃ (b : List (List ℝ × ℝ)) (c : ℝ),
    (b.map Prod.fst).flatten = xs ∧ b.length ≤ 10^16 ∧
    (∀ z ∈ b, Layer k z.1 z.2) ∧ Run (b.map Prod.snd) v c

def allowance (n : ℕ) : ℝ := (1+13*(n:ℝ))/10^15

theorem gather {e : ℝ} {b : List (List ℝ × ℝ)}
    (h : ∀ z ∈ b, Close e z.1.sum z.2) :
    Close e (b.map Prod.fst).flatten.sum (b.map Prod.snd).sum := by
  induction b with
  | nil => simp [Close]
  | cons a t ih =>
    simp only [List.map_cons,List.flatten_cons,List.sum_append,List.sum_cons]
    exact (h _ (List.mem_cons_self ..)).add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem stable {k : ℕ} {xs : List ℝ} {y : ℝ} (p : Layer k xs y) (n : k ≤ 8) :
    Close (allowance k) xs.sum y := by
  induction k generalizing xs y with
  | zero =>
    obtain ⟨a,rfl,g⟩ := p
    simpa [allowance] using g
  | succ k ih =>
    obtain ⟨b,c,rfl,v,d,r⟩ := p
    have l := fun t m => ih (d t m) (by omega)
    have j := gather l
    have e : allowance k ≤ 1/10^12 := by
      unfold allowance
      linarith only [show (k:ℝ) ≤ 8 by exact_mod_cast (show k ≤ 8 by omega)]
    have w := run_error r (by simpa using v) (by
      intro x hx
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp hx
      exact (l a m).nonnegative (e.trans (by norm_num)))
    have f : allowance (k+1) = allowance k + 13/10^15 := by
      unfold allowance; push_cast; ring
    refine ⟨j.1,?_⟩
    rw [abs_le,f]
    have z := mul_le_mul_of_nonneg_right e j.1
    constructor <;> linarith only [j.1,abs_le.mp j.2,abs_le.mp w,z]

def pairs (b : ℕ) := ((Finset.range b).filter TwinsAt).toList.map weight
theorem pairs_sum (b : ℕ) : (pairs b).sum = partialSum b := by
  unfold pairs partialSum term
  rw [← Finset.sum_filter,Finset.sum_map_toList]

/-- With any partition and any order, demand that the exact pair
contributions occur once per center. The rounded inputs are allowed
a relative error of 10⁻¹⁵. The displayed precision permits truncation. -/
def Reported : Prop := ∃ (xs : List ℝ) (k : ℕ) (y : ℝ),
    xs.Perm (pairs (10^17)) ∧ k ≤ 8 ∧ Layer k xs y ∧
    |y-1.8347006694414| ≤ 1/10^13

theorem range_reading {t y : ℝ} (r : |y-1.8347006694414| ≤ 1/10^13)
    (g : |y-t| ≤ 105/10^15*t) :
    1.8347006694411 < t ∧ t < 1.8347006694417 := by
  constructor <;> linarith only [abs_le.mp r,abs_le.mp g]

theorem reading (h : Reported) :
    1.8347006694411 < partialSum (10^17) ∧ partialSum (10^17) < 1.8347006694417 := by
  obtain ⟨xs,k,y,perm,n,p,r⟩ := h
  have d := stable p n
  rw [perm.sum_eq,pairs_sum] at d
  have z : allowance k ≤ 105/10^15 := by
    unfold allowance
    linarith only [show (k:ℝ) ≤ 8 by exact_mod_cast n]
  have g := d.2.trans (mul_le_mul_of_nonneg_right z d.1)
  exact range_reading r g

#print axioms stable
#print axioms reading

end
end PrimeWindows.Brun.Compensated
