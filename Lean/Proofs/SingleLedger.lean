module
public import SinglePrice
public import UnionBoxes

@[expose] public section


namespace PrimeWindows.Regions.SinglePrice
open PrimeWindows.Regions.UnionPrice

open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1300000

def grant (x y : ℝ) := max (3.2506868 - 10/low x y) 0
def fee (p : Pt) := grant p.1 p.2 / (p.1 * p.2 * (1 - p.1 - p.2))

theorem options (x y K : ℝ) (h : 3.2506868 ≤ K) :
    grant x y ≤ max (K-2/(low x y/5)) 0 := by
  unfold grant
  rw [show 2/(low x y/5) = 10/low x y by ring]
  exact max_le_max (sub_le_sub h le_rfl) le_rfl

theorem basic_cost {a : ℕ} {x y : ℝ} (h : (a:ℝ) ≤ N*low x y) :
    (directCost a : ℝ)/10^9 ≤ grant x y := by
  by_cases p : 10^10*N ≤ 3250686800*a
  · have ap : 0 < a := by norm_num [N] at p; omega
    have np : (0:ℝ) < N := by norm_num [N]
    have lt : (0:ℝ) < a := by exact_mod_cast ap
    have h' : (a:ℝ)/N ≤ low x y := by rw [div_le_iff₀ np, mul_comm]; exact h
    have q := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 10) (div_pos lt np) h'
    have t := scaled (a:=3250686800*a-10^10*N) ap
    apply le_trans (div_le_div_of_nonneg_right t (by positivity : (0:ℝ) ≤ 10^9))
    apply le_trans _ ((sub_le_sub_left q 3.2506868).trans (le_max_left _ _))
    rw [Nat.cast_sub p]
    push_cast
    apply le_of_eq
    field_simp
    ring
  · rw [directCost,Nat.sub_eq_zero_of_le (le_of_not_ge p),Nat.zero_div,Nat.cast_zero,zero_div]
    exact le_max_right _ _

theorem line_cost {i j : ℕ} {x y : ℝ}
    (si : i+1+1050 ≤ N) (sj : j+1+1050 ≤ N) (sk : N-i-j+1050 ≤ N)
    (a : band i (i+1) x) (b : band j (j+1) y)
    (c : band (N-i-j-2) (N-i-j) (1-x-y)) :
    (point i j : ℝ)/10^9 ≤ grant x y := by
  have n : (0:ℝ) ≤ N := by positivity
  have h : (D i j : ℝ) ≤ N*low x y := by
    unfold D low tmax
    simp only [Nat.cast_max,mul_max_of_nonneg _ _ n]
    exact max_le_max (direct_min (by omega) a) (max_le_max (direct_min (by omega) b)
      (direct_min (by omega) c))
  exact basic_cost h

theorem positive_fee {p : Pt} (h : p ∈ big) : 0 ≤ fee p := by
  obtain ⟨a,b,c,_⟩ := pos h
  exact div_nonneg (le_max_right _ _) (by positivity)

theorem entire : IntegrableOn fee big volume := by
  apply ContinuousOn.integrableOn_compact closed
  intro p hp
  obtain ⟨a,b,c,v⟩ := pos hp
  have lc : Continuous (fun q : Pt => low q.1 q.2) := by unfold low tmax d; fun_prop
  apply ContinuousAt.continuousWithinAt
  unfold fee grant
  fun_prop (disch := positivity)

theorem point_lower {i j : ℕ} (u : Bounds i j) {p : Pt}
    (hp : p ∈ box i j) (hb : p ∈ big) :
    (paid i j : ℝ)/10^13*(N:ℝ)^2 ≤ fee p := by
  obtain ⟨a,b,c⟩ := coords u hp
  have ne : N = 5040 := rfl
  obtain ⟨l,h,m,o,t⟩ := u
  have f := line_cost (by omega) (by omega) (by omega) a b c
  have g := scaled (a:=10^4*N*point i j) (b:=(i+1)*(j+1)*(N-i-j))
    (Nat.mul_pos (by positivity) (by omega))
  have pn : (0:ℝ) < N := by norm_num [N]
  have k : 0 < ((N-i-j:ℕ):ℝ) := by exact_mod_cast (show 0 < N-i-j by omega)
  have aa := a.2
  have bb := b.2
  push_cast at aa bb
  obtain ⟨r,s,v,_⟩ := pos hb
  have top : (N:ℝ)^3*(p.1*p.2*(1-p.1-p.2)) ≤ ((i:ℝ)+1)*(j+1)*(↑(N-i-j:ℕ)) := by
    rw [show (N:ℝ)^3*(p.1*p.2*(1-p.1-p.2)) =
      (N*p.1)*(N*p.2)*(N*(1-p.1-p.2)) by ring]
    exact mul_le_mul (mul_le_mul aa bb (by positivity) (by positivity)) c.2
      (by positivity) (by positivity)
  have htop := div_le_div_of_nonneg_left (show (0:ℝ) ≤ ↑(point i j)/10^9 by positivity)
    (show (0:ℝ)<↑N^3*(p.1*p.2*(1-p.1-p.2)) by positivity) top
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right g (by norm_num))
    (sq_nonneg (N:ℝ)))
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  calc
    _ = (N:ℝ)^3 * ((↑(point i j)/10^9)/(((i:ℝ)+1)*(j+1)*(↑(N-i-j:ℕ)))) := by ring
    _ ≤ (N:ℝ)^3 * ((↑(point i j)/10^9)/(↑N^3*(p.1*p.2*(1-p.1-p.2)))) :=
      mul_le_mul_of_nonneg_left htop (by positivity)
    _ = (↑(point i j)/10^9)/(p.1*p.2*(1-p.1-p.2)) := by field_simp
    _ ≤ fee p := div_le_div_of_nonneg_right f (by positivity)
