module
public import LiftRobust

@[expose] public section


namespace GapTwo.Lift
open Strip Filter Finset Real Classical
open GapTwo.Moments
noncomputable section

theorem quarter {X d : ℕ} {r : ℝ} (l : 2 ≤ X) (x : X ≤ capacity (2*d+1))
    (a : 0 ≤ r) (b : r ≤ 1/2) :
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) r X ≤ (2*r)^(2*d+2)/2 := by
  have w := absolute_bias (d:=d) l a b
  have p : (X:ℝ) ≤ (2:ℝ)^(tri (2*d+1) + (2*d+2)) := by
    unfold capacity at x
    rw [tri] at x
    exact_mod_cast x
  rw [pow_add] at p
  refine w.trans ?_
  rw [miss,mul_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right p (pow_nonneg a (2*d+2))]

theorem full_precision {X : ℕ} (x : 16 ≤ X) :
    let m := 2*choose X+1
    ((Soft.twins X).card:ℝ) - estimate m (ratioRate X) X + sensitivity m * (1/20) < 1/2 := by
  dsimp only
  obtain ⟨a,b⟩ := half_rate x
  have c := least X
  have p : 1 ≤ choose X := by
    by_contra! e
    have j := c.1
    rw [show choose X = 0 by omega] at j
    norm_num [capacity,tri] at j
    omega
  by_cases y : 256 ≤ X
  · have t := quarter (by omega : 2 ≤ X) c.1 a.le b
    have e : (2*ratioRate X)^(2*choose X+2) ≤ ((3:ℝ)/5)^4 :=
      (pow_le_pow_left₀ (by positivity) (by linarith only [rate_256 y] : 2*ratioRate X ≤ 3/5) _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    linarith only [t,e,stable (2*choose X+1)]
  have v : choose X = 1 := by
    by_contra e
    have g := c.2 1 (by omega)
    norm_num [capacity,tri] at g
    omega
  rw [v]
  have s := absolute_bias (d:=1) (by omega : 2 ≤ X) a.le b
  have t : (X:ℝ) ≤ 256 := by exact_mod_cast (by omega : X ≤ 256)
  have z := mul_le_mul (pow_le_pow_left₀ a.le b 4) t (Nat.cast_nonneg _) (by positivity)
  norm_num [miss,tri,sensitivity] at s z ⊢
  linarith only [s,z]

theorem recover {X : ℕ} {f : ℝ → ℝ} (x : 16 ≤ X)
    (e : accurate X (2*choose X+1) (ratioRate X) (1/20) f) :
    |extrapolate f (2*choose X+1) (ratioRate X) - ((Soft.twins X).card:ℝ)| < 1/2 := by
  have g := full_precision x
  obtain ⟨a,b⟩ := half_rate x
  have h := (faithful (X:=X) (d:=choose X) a.le (by linarith : ratioRate X ≤ 1)).1
  obtain ⟨v,w⟩ := abs_le.mp (propagated f (fun t => Soft.mass t X) _ _ _ e)
  dsimp only at g
  unfold estimate at g h
  rw [abs_lt]
  constructor <;> linarith only [g,v,w,h]

#print axioms full_precision
#print axioms recover
end
end GapTwo.Lift
