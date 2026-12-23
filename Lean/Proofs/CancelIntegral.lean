module
public import CancelBox
public import CancelTests

@[expose] public section


namespace Calculator.Added
open PrimeWindows.Regions Calculator.Cone Calculator.Fan
open Set
noncomputable section
set_option maxHeartbeats 2000000

open Cancel MeasureTheory

abbrev Entry := ℕ × ℕ
def labels : List Entry := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(5,2)]
def site (i : Entry) := lot i.1 i.2
def domain := ⋃ i ∈ labels, site i
def saving := ∫ x in domain, price x

theorem unique_site {x : V 5} (i j : Entry) (h : i ∈ labels) (g : j ∈ labels)
    (p : x ∈ site i) (q : x ∈ site j) : i = j := by
  rcases i with ⟨t,i⟩
  rcases j with ⟨u,j⟩
  change x ∈ lot t i at p
  change x ∈ lot u j at q
  obtain ⟨a,b⟩ := parse p
  obtain ⟨c,d⟩ := parse q
  simp [labels] at h g
  have w := a.sign
  have e := a.edge
  have z := c.sign
  have f := c.edge
  apply Prod.ext
  · have p3 : t = 3 ↔ u = 3 := by
      split at w <;> split at z <;> first | tauto | exfalso; linarith
    have p5 : t = 5 ↔ u = 5 := by
      split at e <;> split at f <;> first | tauto | exfalso; linarith
    change t = u
    omega
  · change i = j
    have hi : i < 3 := by omega
    have hj : j < 3 := by omega
    interval_cases i <;> interval_cases j <;> simp [cut] at b d ⊢ <;> linarith

def credited : Entry → ℕ
  | (3,0) => region30
  | (3,1) => region31
  | (3,2) => region32
  | (4,0) => region40
  | (4,1) => region41
  | (4,2) => region42
  | (5,2) => region52
  | _ => 0

theorem cert (i : Entry) (h : i ∈ labels) :
    MeasurableSet (site i) ∧ (credited i : ℝ)/(scale:ℝ) ≤ ∫ x in site i, price x := by
  refine ⟨(open_lot _ _).measurableSet,?_⟩
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact paid good30
  · exact paid good31
  · exact paid good32
  · exact paid good40
  · exact paid good41
  · exact paid good42
  · exact paid good52

theorem cover : domain ⊆ Offset.vault := iUnion_subset fun _ =>
  iUnion_subset fun _ => place _ _

theorem audited : (Cancel.total:ℝ)/(scale:ℝ) ≤ saving := by
  have ms : IsOpen domain := isOpen_iUnion fun _ => isOpen_iUnion fun _ => open_lot _ _
  have sep : labels.Pairwise (fun i j => Disjoint (site i) (site j)) := by
    have n : labels.Nodup := by decide
    exact List.pairwise_iff_getElem.mpr fun i j hi hj h => disjoint_left.mpr fun _ a b =>
      (List.pairwise_iff_getElem.mp n i j hi hj h)
        (unique_site _ _ (List.getElem_mem hi) (List.getElem_mem hj) a b)
  have eq : (labels.map credited).sum = Cancel.total := by
    change region30+(region31+(region32+(region40+(region41+(region42+(region52+(0))))))) = _
    simp only [Cancel.total,add_zero,add_assoc]
  rw [← eq]
  exact Calculator.disjoint_pack site credited scale price labels domain
    ms.measurableSet (Offset.payable.mono_set cover) (fun x h => Offset.profitable x (cover h)) sep
    (fun i hi => subset_iUnion₂ (s:=fun i (_ : i ∈ labels) => site i) i hi) cert

theorem gain : 0.00076663600782 ≤ saving := by
  have p := audited
  norm_num [Cancel.counted,scale] at p
  linarith only [p]


