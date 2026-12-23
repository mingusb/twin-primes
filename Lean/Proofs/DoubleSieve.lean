module
public import StepChecks

@[expose] public section


/-! Additional s-values in Ibarra's twofold inequality, starting at 19/8.
Numbers are outward integer roundings. Each is checked directly. -/
namespace Calculator.DoubleSieve
open SieveWindow
set_option maxRecDepth 4500

def extra : List (ℚ × ℚ) := [
  (3630,1115680), (3634,1127060), (3638,1138397), (3641,1149690),
  (3645,1160937), (3649,1172135), (3652,1183284), (3656,1194381),
  (3660,1205424), (3663,1216413), (3667,1227345), (3670,1238217),
  (3674,1249030), (3677,1259779), (3681,1270466), (3684,1281085),
  (3688,1291638), (3691,1302119), (3695,1312531), (3698,1322869),
  (3702,1333133), (3705,1343319), (3709,1353427), (3712,1363455),
  (3715,1373400), (3719,1383262), (3722,1393038), (3726,1402726),
  (3729,1412325), (3732,1421832), (3736,1431247), (3739,1440567),
  (3742,1449790), (3746,1458913), (3749,1467938), (3752,1476860),
  (3755,1485677), (3759,1494388), (3762,1502992), (3765,1511486),
  (3768,1519868), (3771,1528136), (3775,1536290), (3778,1544327),
  (3781,1552244), (3784,1560039), (3787,1567712), (3791,1575259),
  (3794,1582681), (3797,1589973), (3800,1597135), (3803,1604164),
  (3806,1611058), (3809,1617816), (3812,1624435), (3815,1630913),
  (3818,1637249), (3821,1643440), (3824,1649485), (3827,1655381),
  (3831,1661127), (3834,1666720), (3837,1672158), (3840,1677440),
  (3842,1682563), (3845,1687525), (3848,1692325), (3851,1696959),
  (3854,1701427), (3857,1705725), (3860,1709852), (3863,1713805),
  (3866,1717583)]

def ok (i r b : ℚ) : Prop := 760 ≤ i ∧ i ≤ 959 ∧ 0 ≤ b ∧
    legal (i/320) (r/1000) ∧ b/10^8 ≤ step 4 (i/320) (r/1000)
instance (i r b : ℚ) : Decidable (ok i r b) := by unfold ok; infer_instance

def complete : ℚ → List (ℚ × ℚ) → Bool
  | i, [] => decide (i = 759)
  | i, (r,b)::rs => decide (ok i r b) && complete (i-1) rs

theorem prepend {i : ℚ} {xs ys : List (ℚ × ℚ)}
    (first : covered i xs = true) (second : complete 832 ys = true) :
    complete i (xs ++ ys) = true := by
  induction xs generalizing i with
  | nil => simp only [covered,decide_eq_true_eq] at first; subst i; exact second
  | cons w xs ih =>
    obtain ⟨r,b⟩ := w
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at first
    simp only [List.cons_append,complete,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨le_trans (by decide : (760:ℚ) ≤ 833) first.1.1,first.1.2⟩,ih first.2⟩

set_option maxHeartbeats 32000000 in
theorem more : complete 832 extra = true := by decide +kernel

theorem all : complete 959 (table ++ extra) = true := prepend check more

#print axioms all
end Calculator.DoubleSieve
