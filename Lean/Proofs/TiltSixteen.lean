module
public import GapLowTransfer
public import GapOmitted
public import TableMoments

@[expose] public section


/-! Account for the 32 common coordinates when the omitted
coordinate is different from the failed one. The 33-coordinate
and 32-coordinate contributions use the same vector M. -/
namespace PrimeWindows.Gap.Renewal.Omitted
open Knots Real
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 600
set_option maxRecDepth 1400

def col16 (M : Line → ℕ → ℝ) (f : Line → ℕ) (i : ℕ) (l : List Line) :=
  (l.map fun a => (f a:ℝ)/10^50 * (M a i)^16).sum

theorem column_real {M : Line → ℕ → ℝ} (ev : ValidInput M)
    (f : Line → ℕ) {i : ℕ} (hi : i < 107) (l : List Line) (hl : l ⊆ lines) :
    col16 M f i l ≤
      (((l.map fun a => f a * (allowance (poly a) (Renewal.band i))^16).sum:ℕ):ℝ)/10^242 := by
  induction l with
  | nil => simp [col16]
  | cons a l ih =>
    have mem : a ∈ lines := hl (List.mem_cons_self ..)
    have sub : l ⊆ lines := fun x hx => hl (List.mem_cons_of_mem _ hx)
    obtain ⟨p,v,H,g,hv,d,b⟩ := ev i hi a mem
    have e := price (valid mem) hv hi d b
    have m := pow_le_pow_left₀ (mul_nonneg p (Nat.cast_nonneg K)) e 16
    rw [mul_pow] at m
    have z := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) (f a))
    unfold K at z
    norm_num at z
    specialize ih sub
    simp only [col16,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      add_div] at ih ⊢
    exact add_le_add (by linarith only [z]) ih

theorem representative (i : ℕ) : group i < limits.length := by
  rw [show limits.length = 16 from rfl]
  unfold group
  omega

theorem self_map {α β : Type*} (l : List α) (p : α → β) (c : α → β → ℕ) :
    l.zipWith c (l.map p) = l.map (fun a => c a (p a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.zipWith_cons_cons, ih, List.map_cons]

theorem at_cut (f : ℕ × ℕ → ℕ) (i : ℕ) :
    (limits.map f)[group i]?.getD 0 = f (Renewal.band i) := by
  unfold Renewal.band
  rw [List.getElem?_map,List.getElem?_eq_getElem (representative i)]
  rfl

theorem map_sixteen (l : List Line) (f : Line → ℕ) (i : ℕ) :
    l.zipWith (fun a row => f a * (row[group i]?.getD 0)^16)
        (l.map fun a => limits.map (allowance (poly a))) =
    l.map (fun a => f a * (allowance (poly a) (Renewal.band i))^16) := by
  rw [self_map]
  apply List.map_congr_left
  intro a _
  exact congrArg (fun x : ℕ => f a * x^16) (at_cut (allowance (poly a)) i)

theorem charge16 {M : Line → ℕ → ℝ} (ev : ValidInput M) (f : Line → ℕ)
    {i : ℕ} (hi : i < 107) :
    col16 M f i lines ^ 2 ≤ ((sixteen f (group i)^2:ℕ):ℝ) / 10^484 := by
  have h := column_real ev f hi lines (List.Subset.refl _)
  have z : 0 ≤ col16 M f i lines := by
    apply List.sum_nonneg
    intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    positivity
  have m := pow_le_pow_left₀ z h 2
  rw [div_pow,←pow_mul] at m
  have k : sixteen f (group i) = (lines.map (fun a => f a * (allowance (poly a) (Renewal.band i))^16)).sum := by
    unfold sixteen
    rw [← actualSteps]
    exact congrArg List.sum (map_sixteen lines f i)
  rw [← k] at m
  rw [Nat.cast_pow]
  simpa only [show 242*2 = (484:ℕ) by decide] using m

#print axioms charge16
end
end PrimeWindows.Gap.Renewal.Omitted
