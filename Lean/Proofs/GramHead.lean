module
public import GramPositive

@[expose] public section


namespace PrimeWindows.Gap.Form
open Finset Schur Bare.Price
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000


noncomputable section
theorem qsub (a b : IntM) (x : Vec) : sumQ (a-b) x = sumQ a x - sumQ b x := by
  simp only [sumQ, Pi.sub_apply,Int.cast_sub, sub_mul,sum_sub_distrib]

theorem qhead (a b c : ℤ) (x : Vec) :
    sumQ (head a b c) x = a*(x 0)^2 + 2*b*x 0*x 48 + c*(x 48)^2 := by
  have h (i j : ℕ) : (head a b c i j : ℝ) =
      (if i = 0 then (if j = 0 then (a:ℝ) else 0) + (if j = 48 then (b:ℝ) else 0) else 0) +
      (if i = 48 then (if j = 0 then (b:ℝ) else 0) + (if j = 48 then (c:ℝ) else 0) else 0) := by
    unfold head
    split_ifs <;> first | omega | simp
  have v : 0 ∈ range 96 := by decide
  have u : 48 ∈ range 96 := by decide
  unfold sumQ
  rw [sum_comm]
  simp only [h,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',v,u,ite_true]
  ring

def coords (b : Vec) (x y : ℝ) (i : ℕ) :=
  if i < 48 then x*b i else y*b (i-48)
theorem rowzero {b : Vec} (a : b 0 = 1) (x y : ℝ) :
    coords b x y 0 = x ∧ coords b x y 48 = y := by simp [coords,a]

def anti (s : Rows) :=
  ∀ i ∈ range 48, ∀ j ∈ range 48, item (s i) j = -item (s j) i

theorem no_skew {s : Rows} (hs : anti s) (x y : ℝ) (b : Vec) :
    sumQ (skew s) (coords b x y) = 0 := by
  have a (f : ℕ → ℕ → ℝ) : (∑ i ∈ range 96, ∑ j ∈ range 96, f i j) =
      ∑ i ∈ range 48, ∑ j ∈ range 48,
        (f i j + f i (48+j) + f (48+i) j + f (48+i) (48+j)) := by
    simp_rw [show 96 = 48+48 from rfl,sum_range_add,sum_add_distrib]
    abel
  rw [sumQ,a]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have e := hs i hi j hj
  have g := mem_range.mp hi
  have k := mem_range.mp hj
  simp [skew,coords,g,k,e]
  ring
