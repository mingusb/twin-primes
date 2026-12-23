import FanGain

namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


/-! The one- and three-prime levels of Pascadi (5.7) and (5.8).
The argument works for every value of the slack parameter δ. -/
def theta (x : ℝ) := min ((1+x)/2) (1-3*x/2)
def guard (δ x y : ℝ) := if y+2*δ ≤ x then x else 0
def w (δ d t s : ℝ) := guard δ (min ((5-3*s)/8) (1-2*t-2*δ)) ((1+d)/2)
def level (δ d t s : ℝ) :=
  if 1/4 < d then theta d else
    max (max (max (theta d) (theta t)) (max (theta (d+t)) (theta (d+t+s))))
      (max (max (w δ d t s) (w δ t d s))
        (max (guard δ (theta (d+s)) (d+2*t+s)) (guard δ (theta (t+s)) (2*d+t+s))))

theorem guard_lt {u δ x y : ℝ} (a : 0 < u) (b : x < u) : guard δ x y < u := by
  unfold guard
  split <;> assumption

theorem low {x : V 5} {z : ℝ} (e : 0 < z)
    (m : (5-3*x 1)/8 < z) (d : theta (x 3) < z) (t : theta (x 2) < z)
    (dt : theta (x 3+x 2) < z) (dts : theta (x 3+x 2+x 1) < z)
    (ds : theta (x 3+x 1) < z) (ts : theta (x 2+x 1) < z)
    (δ : ℝ) : level δ (x 3) (x 2) (x 1) < z := by
  unfold level
  split
  · exact d
  simp only [max_lt_iff,w]
  exact ⟨⟨⟨d,t⟩,dt,dts⟩,⟨guard_lt e (lt_of_le_of_lt (min_le_left ..) m),
    guard_lt e (lt_of_le_of_lt (min_le_left ..) m)⟩,guard_lt e ds,guard_lt e ts⟩

theorem up {x z : ℝ} (h : (1+x)/2 < z) : theta x < z :=
  lt_of_le_of_lt (min_le_left ..) h
theorem down {x z : ℝ} (h : 1-3*x/2 < z) : theta x < z :=
  lt_of_le_of_lt (min_le_right ..) h

theorem level_lt {x : V 5} (h : x ∈ domain) (δ : ℝ) :
    level δ (x 3) (x 2) (x 1) < threshold x := by
  obtain ⟨⟨t,i⟩,p⟩ := Set.mem_iUnion.mp h
  obtain ⟨m,q⟩ := parse p
  obtain ⟨a,b,c,d,e,f,g,h,j,k⟩ := m
  fin_cases i <;> simp [cut] at q
  · apply low (x:=x) <;> first | linarith only [a,b,c,d,e,q] | (apply down; linarith only [a,b,c,d,e,q]) | (apply up; linarith only [a,b,c,d,e,q])
  · apply low (x:=x) <;> first | linarith only [a,b,c,d,e,q] | (apply down; linarith only [a,b,c,d,e,q]) | (apply up; linarith only [a,b,c,d,e,q])
  · simp only [level,one_div,q.1,ite_true]
    exact down q.2
