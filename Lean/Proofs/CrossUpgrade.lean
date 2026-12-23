module
public import CrossOrder

@[expose] public section


namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

theorem higher {s : ℕ → ℕ → ℕ} (g : supply s) {d e : ℕ} (h : d<e) {a b y z w : ℝ}
    (p : 0<a) (q : 0<b) (v : y+z < 0.34325 * generator (2*e+1) a) :
    ∀ᶠ X : ℕ in atTop,
    -extrapolate (sample X (s X)) (2*e+1) (a/Drift.scale X) ≤ z*resolution X →
    -extrapolate (sample X (s X)) (2*d+1) (b/Drift.scale X) ≤ w*resolution X →
    y * resolution X < bin X (s X) 0 := by
  let K := ratio (2*d+1) (2*e+1) a b
  have k : 0 < K := ratio_pos (by omega) p q
  obtain ⟨c,l,t⟩ := exists_between v
  have F := ((((tendsto_const_nhds (x:=a)).div_atTop Drift.scale_limit).const_mul 2).const_add 1).mul_const (y+z)
  have G := ((tendsto_const_nhds (x:=K)).div_atTop Drift.scale_limit).mul_const (y+w)
  rw [mul_zero,add_zero,one_mul] at F
  rw [zero_mul] at G
  have T := F.add G
  rw [add_zero] at T
  filter_upwards [limit_bound g e p t, T.eventually (gt_mem_nhds l),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),long.eventually (eventually_gt_atTop 0)]
    with X B E J R
  intro D W
  by_contra! U
  have v1 : omitted X (s X) (2*e+1) (a/Drift.scale X) ≤ (y+z)*resolution X := by
    rw [omitted]
    linarith only [D,U]
  have v2 : omitted X (s X) (2*d+1) (b/Drift.scale X) ≤ (y+w)*resolution X := by
    rw [omitted]
    linarith only [W,U]
  have j1 := mul_le_mul_of_nonneg_left v1 (by positivity : 0 ≤ 1 + 2*(a/Drift.scale X))
  have j2 := mul_le_mul_of_nonneg_left v2 (div_pos k J).le
  have u := between (s X) h J p q
  rw [Paired.adjust _ (by omega)] at B
  have j3 := mul_lt_mul_of_pos_right E R
  unfold omitted at j1 j2 u
  unfold K at j2 j3
  linarith only [j1,j2,u,B,j3]

theorem upgrade {R : Set Row} {i j : Row} {y : ℝ}
    (f : i ∈ R) (g : j ∈ R) (p : 0 < i.scale) (q : 0 < j.scale)
    (h : j.index < i.index)
    (w : y+i.deficit < 0.34325*generator i.m i.scale) : requires R y := by
  intro s S
  filter_upwards [higher S.1 (w:=j.deficit) h p q w] with X e
  exact fun v => e (v i f).1 (v j g).1



end
end GapTwo.Cross
