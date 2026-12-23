import GapPartition

/-! Exact comparisons of the two profiles in SY Table A.6. Each
row contains an extra point at the right-hand limit of the last
inner knot. All knot data are in units of 10^(-15). -/
namespace PrimeWindows.Gap.Knots
open Finset Classical
noncomputable section


structure Line where
  v : ℕ
  u : ℕ
  d : ℕ
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  knots : List (ℤ × ℤ)

def start (a : Line) : ℕ :=
  23680632001327476*(a.c0-a.c1+a.c2-a.c3).natAbs

def cuts (a : Line) (z : ℤ × ℤ) : Bool :=
  decide (z.1.natAbs ≤ a.v ∧ z.2.natAbs ≤ a.u ∧ (z.1-z.2).natAbs ≤ a.d)

def joint (a : Line) (z : ℤ × ℤ) : Bool :=
  decide (10^6*(z.1-z.2).natAbs ≤ 862783*a.v+469761*a.u)

def peaks (a : Line) : Bool :=
  a.knots.any (fun z => z.1.natAbs == a.v) && a.knots.any (fun z => z.2.natAbs == a.u)

@[reducible] def heights (a : Line) : Prop :=
  10^6*55*a.u ≤ 714563*(55*a.u+184*a.v) ∧
  6102000*start a*a.v ≤ 714563*(55*a.u+184*a.v)*10^30 ∧
  10^6*55*a.d*10^30 + 2850000*start a*a.u ≤ 733056*(55*a.v+141*a.u)*10^30

def check (a : Line) : Bool :=
  (a.knots.length == 107) && peaks a && a.knots.all (cuts a) &&
    (a.knots.drop 78).all (joint a) && decide (heights a)

theorem checked {a : Line} (h : check a = true) :
    heights a ∧ (∀ z ∈ a.knots, (z.1-z.2).natAbs ≤ a.d) ∧
    ∀ z ∈ a.knots.drop 78, 10^6*(z.1-z.2).natAbs ≤ 862783*a.v+469761*a.u := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, cuts, joint, decide_eq_true_eq] at h
  exact ⟨h.2,fun z hz => (h.1.1.2 z hz).2.2,h.1.2⟩

theorem late {y r s c : ℝ} (lo : y < 0.007) (failure : 0.239258 < c+1.5*y)
    (sub : c ≤ r) (erased : r ≤ s) :
    0.0599995 + 78*0.0021581 < s ∧ 0.228758 < s := by
  constructor <;> linarith only [lo,failure,sub,erased]

theorem lerp {x y t b : ℝ} (l : 0 ≤ t) (r : t ≤ 1) (u : |x| ≤ b) (v : |y| ≤ b) :
    |(1-t)*x+t*y| ≤ b := by
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr r),abs_of_nonneg l]
  linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr r),mul_le_mul_of_nonneg_left v l]

#print axioms checked
#print axioms late
#print axioms lerp

end
end PrimeWindows.Gap.Knots
