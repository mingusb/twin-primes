import BrunPadPrice

namespace PrimeWindows.Brun.Repair
open Finset PrimeWindows.checks Real Sample
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def fee (a : ℕ) : ℝ := 2.069/a

theorem budget {x a t : ℝ} (lo : 100000 ≤ a) (l : a ≤ x) (h : x ≤ 10*a)
    (v : 5.4*a ≤ t) :
    t^2 * (1/(x-1)+1/(x+1)) + 2*x ≤ t^2 * (2.069/a) := by
  have ax : 0 < a := by linarith
  have hx : 0 < x-1 := by linarith
  have px : 0 < x := by linarith
  have b : 1/(x-1)+1/(x+1) ≤ 2.0001/x := by
    refine (add_le_add (le_refl _) (one_div_le_one_div_of_le hx
      (show x-1 ≤ x+1 by linarith))).trans ?_
    field_simp
    linarith
  have e : 2*a*x^2 ≤ (5.4*a)^2 * (2.069*x-2.0001*a) := by
    have m := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)
    have z := mul_nonneg ax.le (sub_nonneg.mpr l)
    have d : 2*x^2 ≤ 5.4^2*a*(2.069*x-2.0001*a) := by
      nlinarith only [m,z,sq_nonneg a]
    convert mul_le_mul_of_nonneg_left d ax.le using 1 <;> ring
  have g := e.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) v 2) (by linarith only [ax,l]))
  refine (add_le_add_left (mul_le_mul_of_nonneg_left b (sq_nonneg t)) (2*x)).trans ?_
  field_simp
  linarith only [g]

def surplus (q : Row) := q.count - (centers q.start q.stop).card
def extra (qs : List Row) := (qs.map surplus).sum

theorem paid {a t w n j : ℕ} (lo : 100000 ≤ a)
    (ak : a ≤ j) (jb : j+w ≤ 10*a) (fit : 160*n ≤ w) (ht : 54*a ≤ 10*t) :
    let q : Row := ⟨j,j+w,n⟩
    (q.score lanes t:ℝ) ≤ K*((t:ℝ)^2 * (partialSum q.stop - partialSum q.start)
      + q.moment + (surplus q:ℝ)*((t:ℝ)^2*fee a)) := by
  let q : Row := ⟨j,j+w,n⟩
  obtain ⟨s,sub,eq⟩ := exists_subset_card_eq
    (s:=centers q.start q.stop) (min_le_right n _)
  have few : s.card ≤ q.count := by rw [eq];exact min_le_left .. 
  have p := supplement (q:=q) (show 402 ≤ j by omega) rfl fit
    (show 0<t by omega) sub few
  have e : q.count-s.card = surplus q := by
    rw [eq,surplus]; change n-min n _=n-_; omega
  rw [e] at p
  refine p.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _))
  apply budget
  · exact_mod_cast lo
  · exact_mod_cast (show a ≤ fill j n by unfold fill;omega)
  · exact_mod_cast (show fill j n ≤ 10*a by unfold fill;omega)
  · linarith only [show (54:ℝ)*a ≤ 10*t by exact_mod_cast ht]

#print axioms paid

end
end PrimeWindows.Brun.Repair
