module
public import GapCoordinateRoot

@[expose] public section


/-! Sum the 13 real coordinate bounds, preserving the 92-fold
multiplicity of the final column. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section

open Knots

def mass (M : Line → ℕ → ℝ) (f : Line → ℕ) (i : ℕ) (l : List Line) :=
  (l.map fun a => (f a:ℝ)/10^15 * √(M a i ^ 33)).sum

def natColumn (f : Line → ℕ) (i : ℕ) (l : List Line) (u : List (List ℕ)) :=
  (l.zipWith (fun a z => f a * z[group i]?.getD 0) u).sum

theorem combine_column {M : Line → ℕ → ℝ} (f : Line → ℕ) {i : ℕ} (hi : i < 107)
    (ev : ∀ a ∈ lines, Evidence (poly a) i (M a i))
    {l : List Line} {u : List (List ℕ)} (ll : l ⊆ lines)
    (len : l.length = u.length) (test : (l.zipWith matchColumn u).all id = true) :
    mass M f i l ≤ (natColumn f i l u:ℝ)/10^39 := by
  induction l generalizing u with
  | nil => simp [mass,natColumn]
  | cons a l ih =>
    cases u with
    | nil => simp at len
    | cons b u =>
      have h : a ∈ lines := ll (List.mem_cons_self ..)
      simp only [List.zipWith_cons_cons,List.all_cons,id_eq,Bool.and_eq_true] at test
      have t := ih (fun _ z => ll (List.mem_cons_of_mem _ z))
        (by simpa only [List.length_cons,Nat.succ.injEq] using len) test.2
      have r := one_bound h test.1 hi (ev _ h)
      have p := mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ f a / (10^15:ℝ) by positivity)
      unfold mass natColumn at *
      simp only [List.map_cons,List.sum_cons,List.zipWith_cons_cons,Nat.cast_add,Nat.cast_mul]
      linarith only [p,t]

theorem column_charge {M : Line → ℕ → ℝ} (f : Line → ℕ) {i : ℕ} (hi : i < 107)
    (ev : ∀ a ∈ lines, Evidence (poly a) i (M a i)) :
    mass M f i lines ^ 2 ≤ ((column f (group i) ^ 2:ℕ):ℝ)/10^78 := by
  have p := combine_column (M := M) f hi ev (List.Subset.refl lines) (u := upper)
    (by rfl) matchColumn_all
  have nn : 0 ≤ mass M f i lines := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    positivity
  have r := pow_le_pow_left₀ nn p 2
  rw [div_pow] at r
  rw [Nat.cast_pow]
  exact r.trans_eq (by rw [show ((10:ℝ)^39)^2 = 10^78 by norm_num]; rfl)

theorem tail_count (g : ℕ → ℕ) (n : ℕ) :
    ((List.range (15+n)).map (fun i => g (group i))).sum =
    ((List.range 15).map g).sum + n*g 15 := by
  induction n with
  | zero =>
    simp only [add_zero,zero_mul]
    congr 1
  | succ j ih =>
    rw [← Nat.add_assoc,List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,group,
      min_eq_right (show 15 ≤ 15+j by omega),Nat.succ_mul,add_assoc]

def weight (g : ℕ → ℕ) (i : ℕ) := (if i = 15 then 92 else 1) * g i

theorem grouped (g : ℕ → ℕ) :
    ((List.range 107).map (fun i => g (group i))).sum =
    ((List.range 16).map (weight g)).sum := by
  have e : (List.range 15).map (weight g) = (List.range 15).map g := by
    apply List.map_congr_left
    intro i hi
    have ne := (List.mem_range.mp hi).ne
    simp [weight,ne]
  rw [tail_count g 92,List.range_succ (n := 15),List.map_append,List.sum_append,e]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rfl

theorem total_tail (f : Line → ℕ) :
    ((List.range 107).map (fun i => column f (group i)^2)).sum =
    ((List.range 16).map (contribution f)).sum :=
  grouped (fun j => column f j ^ 2)

#print axioms combine_column
#print axioms column_charge
#print axioms total_tail

end
end PrimeWindows.Gap.Renewal
