import LiftChoice

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

/-- The admissible combination preserves a twin and deducts a
nonnegative amount for every allowed residual node. -/
def feasible (h : ℕ) (u v w : ℝ) :=
  u+v+w=1 ∧ ∀ j ≥ h, 0 ≤ u+v*node j+w*(node j)^2

def bracket (k : ℕ) (x y z : ℝ) :=
  node (k+1)*(y-x) ≤ z-y ∧ z-y ≤ node k*(y-x)

theorem admissible {k : ℕ} (p : 0 < k) (h : ℕ) :
    let a := node k
    let b := node (k+1)
    let D := (1-a)*(1-b)
    feasible h (a*b/D) (-(a+b)/D) (1/D) := by
  have v := mul_pos (sub_pos.mpr (node_lt p)) (sub_pos.mpr (node_lt (show 0 < k+1 by omega)))
  dsimp
  constructor
  · rw [←add_div,←add_div,div_eq_iff v.ne']
    ring
  intro j _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,←add_div]
  exact div_nonneg ((no_between j k).trans_eq (by ring)) v.le

theorem best {k h : ℕ} (s : 0 < h) (l : h ≤ k) {x y z : ℝ} (p : bracket k x y z)
    {u v w : ℝ} (good : feasible h u v w) :
    u*x+v*y+w*z ≤ blend (node k) (node (k+1)) x y z := by
  let a := node k
  let b := node (k+1)
  have ha : 0 < 1-a := sub_pos.mpr (node_lt (s.trans_le l))
  have hb : 0 < 1-b := sub_pos.mpr (node_lt (by omega))
  have ab : 0 < a-b := by
    unfold a b
    rw [node_next];linarith only [node_pos k]
  have ga : 0 ≤ u+v*a+w*a^2 := good.2 k l
  have gb : 0 ≤ u+v*b+w*b^2 := good.2 (k+1) (by omega)
  have e : 0 ≤ z-y-b*(y-x) := sub_nonneg.mpr p.1
  have f : 0 ≤ a*(y-x)-(z-y) := sub_nonneg.mpr p.2
  have r := add_nonneg (mul_nonneg (mul_nonneg ga e) hb.le)
    (mul_nonneg (mul_nonneg gb f) ha.le)
  change _ ≤ blend a b x y z
  rw [blend,le_div_iff₀ (mul_pos ha hb)]
  apply le_of_mul_le_mul_left _ ab
  have g : v = 1-u-w := by linarith only [good.1]
  rw [g] at r ⊢
  linarith only [r]

theorem maximize {h k : ℕ} (s : 0 < h) (l : h ≤ k)
    {x y z : ℝ} (p : bracket k x y z) {i : ℕ} (v : 0 < i) :
    blend (node i) (node (i+1)) x y z ≤ blend (node k) (node (k+1)) x y z := by
  refine le_trans (le_of_eq ?_) (best s l p (admissible v h))
  unfold blend
  ring

theorem locate {h : ℕ} {x y z : ℝ} (w : 0 < z-y) (l : z-y ≤ node h * (y-x)) :
    ∃ k : ℕ, h ≤ k ∧ bracket k x y z := by
  have u : 0 < y-x := pos_of_mul_pos_right (w.trans_le l) (node_pos _).le
  have t : Tendsto (fun k : ℕ => node k * (y-x)) atTop (nhds 0) := by
    have c := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const (y-x)
    simpa only [zero_mul,div_pow,one_pow,node] using c
  obtain ⟨j,m⟩ := (t.eventually (gt_mem_nhds w)).exists
  have e : ∃ i, node i * (y-x) < z-y := ⟨j,m⟩
  let i := Nat.find e
  have p : node i * (y-x) < z-y := Nat.find_spec e
  have a : h < i := by
    by_contra! b
    exact p.not_ge (l.trans (mul_le_mul_of_nonneg_right (node_mono b) u.le))
  refine ⟨i-1,by omega,?_⟩
  rw [bracket,show i-1+1=i by omega]
  exact ⟨p.le,le_of_not_gt (Nat.find_min e (by unfold i at *;omega : i-1 < i))⟩

#print axioms admissible
#print axioms best
#print axioms maximize
#print axioms locate
end
end GapTwo.Lift
