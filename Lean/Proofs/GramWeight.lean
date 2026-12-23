module
public import GramCheck

@[expose] public section


namespace PrimeWindows.Gap.Form
open Finset Schur Bare.Price
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000


noncomputable section

def core (b : Vec) (x y : ℝ) := sumQ (plain original) (coords b x y) / 10^14
def whole (z : Vec) := (∑ i ∈ range 98, ∑ j ∈ range 98,
  (plain original i j:ℝ) * z i * z j) / 10^14

def vector (b : Vec) (x y u v : ℝ) (i : ℕ) :=
  if i=96 then u else if i=97 then v else coords b x y i

theorem expand (h : ℕ → ℕ → ℝ) :
    (∑ i ∈ range 98, ∑ j ∈ range 98, h i j) =
    (∑ i ∈ range 96, ∑ j ∈ range 96, h i j) +
      (∑ i ∈ range 96, (h i 96 + h 96 i + h i 97 + h 97 i)) +
      h 96 96 + h 96 97 + h 97 96 + h 97 97 := by
  simp_rw [show 98=96+1+1 from rfl,sum_range_succ (n:=96+1),
    sum_range_succ (n:=96),sum_add_distrib]
  ring

theorem arms (z : Vec) :
    (∑ i ∈ range 96,
      ((plain original i 96:ℝ) * z i * z 96 +
      (plain original 96 i:ℝ) * z 96 * z i +
      (plain original i 97:ℝ) * z i * z 97 +
      (plain original 97 i:ℝ) * z 97 * z i)) =
    2 * ((-96490309298025*z 0+25423909239866*z 48)*z 96 +
      (-6543179491096*z 0+12347093720547*z 48)*z 97) := by
  have v : 0 ∈ range 96 := by decide
  have u : 48 ∈ range 96 := by decide
  trans ∑ i ∈ range 96,
    ((if i=0 then 2*(-96490309298025*z 0*z 96-6543179491096*z 0*z 97) else 0) +
    (if i=48 then 2*(25423909239866*z 48*z 96+12347093720547*z 48*z 97) else 0))
  · refine sum_congr rfl (fun i hi => ?_)
    have lt := mem_range.mp hi
    obtain ⟨a,b,c,d⟩ := endpoints i (mem_range.mpr (by omega))
    rw [a,b,c,d]
    simp only [U,V,show i≠96 by omega,show i≠97 by omega,ite_false]
    by_cases g : i = 0
    · subst i; norm_num; ring
    by_cases k : i = 48
    · subst i; norm_num; ring
    simp [g,k]
  · simp only [sum_add_distrib,sum_ite_eq',v,u,ite_true]
    ring

theorem full (z : Vec) : whole z = sumQ (plain original) z / 10^14 +
    border source (z 0) (z 48) (z 96) (z 97) := by
  obtain ⟨a,_,b,_⟩ := endpoints 96 (by decide)
  obtain ⟨c,_,d,_⟩ := endpoints 97 (by decide)
  rw [whole,expand,arms,a,b,c,d]
  change (sumQ (plain original) z + _ + _ + _ + _ + _) / _ = _
  norm_num only [U,V,source,border,reduceCtorEq,ite_true,ite_false,Int.cast_neg,Int.cast_ofNat]
  ring

theorem recover {b : Vec} (h : b 0 = 1) (x y u v : ℝ) :
    whole (vector b x y u v) = core b x y + border source x y u v := by
  have t (i : ℕ) (hi : i ∈ range 96) : vector b x y u v i = coords b x y i := by
    rw [mem_range] at hi
    simp [vector,show i≠96 by omega,show i≠97 by omega]
  have q : sumQ (plain original) (vector b x y u v) = sumQ (plain original) (coords b x y) := by
    refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
    rw [t i hi,t j hj]
  rw [full,q,t 0 (by decide),t 48 (by decide),(rowzero h x y).1,(rowzero h x y).2]
  simp [vector,core]

#print axioms recover
