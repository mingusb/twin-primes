module
public import UnionSites

@[expose] public section


namespace PrimeWindows.Regions.UnionPrice
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1300000


structure Bounds (i j : ℕ) : Prop where
  lo : 420 ≤ i
  hi : i < 1680
  mid : 1440 ≤ j
  ord : i < j
  endp : i+2*j+3 ≤ N

theorem contains {i j a b q : ℕ} (l : a ≤ i) (h : i < b) (x : Bounds i j)
    (v : q ≤ j) : box i j ⊆ strip a b q i := by
  rintro p ⟨s,t⟩
  refine ⟨?_,s⟩
  obtain ⟨lo,hi,mid,r,e⟩ := x
  have a' : (a:ℝ) ≤ i := by exact_mod_cast l
  have b' : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b from h)
  have r' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from r)
  have q' : (q:ℝ) ≤ j := by exact_mod_cast v
  have e' : (i:ℝ)+2*j+3 ≤ N := by exact_mod_cast e
  rw [side_ok] at s t
  norm_num [N] at s t e'
  refine ⟨?_,?_,?_,?_,?_⟩ <;> norm_num [N] <;> linarith

theorem coords {p : Pt} {i j : ℕ} (u : Bounds i j) (hp : p ∈ box i j) :
    band i (i+1) p.1 ∧ band j (j+1) p.2 ∧ band (N-i-j-2) (N-i-j) (1-p.1-p.2) := by
  obtain ⟨_,_,_,_,e⟩ := u
  obtain ⟨s,t⟩ := hp
  rw [side_ok] at s t
  unfold band
  rw [Nat.cast_sub (by omega : 2 ≤ N-i-j),Nat.cast_sub (by omega : j ≤ N-i),
    Nat.cast_sub (by omega : i ≤ N)]
  push_cast
  refine ⟨⟨s.1.le,s.2.le⟩,⟨t.1.le,t.2.le⟩,?_,?_⟩ <;> linarith

theorem pointwise {i j : ℕ} (u : Bounds i j) {p : Pt}
    (hp : p ∈ box i j) (hb : p ∈ big) :
    (paid i j : ℝ)/10^13*(N:ℝ)^2 ≤ body p := by
  obtain ⟨a,b,c⟩ := coords u hp
  have ne : N = 5040 := rfl
  obtain ⟨l,h,m,o,t⟩ := u
  have f := point_cost (by omega) (by omega) (by omega) a b c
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
    _ ≤ body p := div_le_div_of_nonneg_right f (by positivity)
