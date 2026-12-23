module
public import ForceFibers

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


def sign (p : ℕ) (d : ↥H) (s : Site H) : ℝ :=
  match s with
  | none => 1
  | some j => if j=d then -1 else 1/((p:ℝ)-1)
def collapseAt (x p : ℕ) (R : Finset ℕ) (F : ℕ → ℕ → Site H)
    (f : Vec) (d : ↥H) : Vec :=
  fun j => ∑ s : Site H, entry x p R F f j s * sign p d s

theorem entry_sum (x p : ℕ) (R : Finset ℕ) (F : ℕ → ℕ → Site H)
    (f : Vec) (d : ↥H) (j : ℕ) :
    collapseAt x p R F f d j = ∑ i ∈ group x p R F j, f i * sign p d (F i p) := by
  simp only [collapseAt,entry,sum_mul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  simp [ite_mul]

theorem sign_at (u : ∀ h ∈ H, h ≤ cutoff x) (hp : p ∈ allPrimes x)
    {n : ℕ} (d : ↥H) (hd : p ∣ n+d.val) (s : Site H) :
    RootBasis.val p (RootBasis.plain s) n = sign p d s := by
  cases s with
  | none => rfl
  | some i =>
    have q := (ends_rough hp).2.2
    have t : (1:ℝ)<p := by exact_mod_cast q.one_lt
    have b : 0<(p:ℝ)-1 := by linarith
    simp only [RootBasis.val,RootBasis.plain,Option.map_some,Erase.factor,sign]
    by_cases e : i=d
    · subst i
      rw [ite_eq_left hd,ite_eq_left rfl];field_simp;ring
    · have g : ¬ p ∣ n+i.val := by
        intro w
        have a := (Nat.modEq_zero_iff_dvd.mpr w).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
        have k := (ends_rough hp).1
        exact e (Subtype.ext ((Nat.ModEq.add_left_cancel' n a).eq_of_lt_of_lt
          ((u _ i.property).trans_lt k) ((u _ d.property).trans_lt k)))
      rw [ite_eq_right e,ite_eq_right g,sub_zero]

theorem group_lump (u : ∀ i ∈ H, i ≤ cutoff x) (hp : p ∈ allPrimes x)
    {n : ℕ} (d : ↥H) (hd : p ∣ n+d.val) {i j : ℕ}
    (m : i ∈ group x p R F j) (t : j ∈ base R F p) :
    lump x F n i = sign p d (F i p) * lump x F n j := by
  have b := (mem_filter.mp m).2
  have v : (∏ q ∈ (allPrimes x).erase p, RootBasis.val q (RootBasis.plain (F i q)) n) =
      ∏ q ∈ (allPrimes x).erase p, RootBasis.val q (RootBasis.plain (F j q)) n := by
    apply prod_congr rfl
    intro q hq
    rw [b q (mem_erase.mp hq).2 (mem_erase.mp hq).1]
  unfold lump channel
  rw [← mul_prod_erase _ _ hp,← mul_prod_erase (allPrimes x)
    (fun q => RootBasis.val q (RootBasis.plain (F j q)) n) hp, v,sign_at u hp d hd,
    (mem_filter.mp t).2]
  simp [RootBasis.plain,RootBasis.val]

theorem fold_wave (u : ∀ i ∈ H, i ≤ cutoff x) (hp : p ∈ allPrimes x)
    (v : Visible (allPrimes x) R F) (a : Down x p R F)
    {n : ℕ} (d : ↥H) (hd : p ∣ n+d.val) (f : Vec) :
    wave x R F f n = wave x (base R F p) F (collapseAt x p R F f d) n := by
  unfold wave
  rw [sum_groups v a (fun i => f i*lump x F n i)]
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  rw [entry_sum,sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  rw [group_lump u hp d hd hi hj,mul_assoc]
#print axioms fold_wave

end
end PrimeWindows.Gap.Frequency
