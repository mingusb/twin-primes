module
public import SingleLedger

@[expose] public section


namespace PrimeWindows.Regions.SinglePrice
open PrimeWindows.Regions.UnionPrice

open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1300000

theorem one {i j : ℕ} (u : Bounds i j) (h : box i j ⊆ big) :
    (paid i j : ℝ)/10^13 ≤ ∫ p in box i j, fee p := by
  have m : volume (box i j) < ⊤ := (measure_mono h).trans_lt closed.measure_lt_top
  calc
    _ = ∫ _ in box i j, (paid i j:ℝ)/10^13*(N:ℝ)^2 := by
      rw [setIntegral_const,box_volume,smul_eq_mul]
      norm_num [N]
      ring
    _ ≤ _ := setIntegral_mono_on (integrableOn_const m.ne) (entire.mono_set h)
      (measurableSet_Ioo.prod measurableSet_Ioo) fun _ hp => point_lower u hp (h hp)

theorem row_bound {a b q i : ℕ} (ha : 420 ≤ a) (hb : b ≤ 1680) (hq : 1440 ≤ max a q)
    (l : a ≤ i) (k : i < b) :
    MeasurableSet (strip a b q i) ∧ (row q i : ℝ)/10^13 ≤ ∫ p in strip a b q i, fee p := by
  have ms : MeasurableSet (strip a b q i) :=
    (measurable a b q).inter (measurable_fst measurableSet_Ioo)
  have incl : strip a b q i ⊆ big := fun _ hp => embed ha hb hp.1
  have claim (j : ℕ) (h : j ∈ cols q i) : Bounds i j ∧ box i j ⊆ strip a b q i := by
    obtain ⟨n,hn,r⟩ := List.mem_range'.mp h
    have nd : N = 5040 := rfl
    have u : Bounds i j := by constructor <;> omega
    exact ⟨u,contains l k u (by omega)⟩
  refine ⟨ms,Calculator.disjoint_pack (μ:=volume) (box i) (paid i) _ fee (cols q i)
    (strip a b q i) ms (entire.mono_set incl) (fun _ h => positive_fee (incl h))
    ?_ (fun j hj => (claim j hj).2) ?_⟩
  · exact (List.nodup_range' (s:=max (i+1) q) (n:=(N-i-3)/2+1-max (i+1) q)).pairwise_of_forall_ne
      (fun _ _ _ _ h => disjoint_left.mpr fun _ u v => h (same u.2 v.2))
  intro j hj
  exact ⟨measurableSet_Ioo.prod measurableSet_Ioo,
    one (claim j hj).1 ((claim j hj).2.trans incl)⟩

theorem region_bound {a b q : ℕ} (ha : 420 ≤ a) (hb : b ≤ 1680) (hq : 1440 ≤ max a q) :
    (total a b q:ℝ)/10^13 ≤ ∫ p in region a b q, fee p := by
  have incl : region a b q ⊆ big := embed ha hb
  apply Calculator.disjoint_pack (strip a b q) (row q) _ fee (List.range' a (b-a)) _
    (measurable a b q) (entire.mono_set incl) (fun _ h => positive_fee (incl h))
  · exact (List.nodup_range' (s:=a) (n:=b-a)).pairwise_of_forall_ne
      (fun _ _ _ _ h => disjoint_left.mpr fun _ u v => h (same u.2 v.2))
  · exact fun _ _ _ hp => hp.1
  intro i hi
  obtain ⟨n,hn,hn'⟩ := List.mem_range'.mp hi
  exact row_bound ha hb hq (by omega) (by omega)
