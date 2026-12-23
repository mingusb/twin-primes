module
public import FanVerified
public import FanPack

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


open Set MeasureTheory Switch
set_option maxRecDepth 16000
abbrev Key := Bool × Fin 3
def site (i : Key) := lot i.1 i.2.val
def domain := ⋃ i, site i
def saving := ∫ x in domain, price x

theorem unique_site {x : V 5} (i j : Key) (p : x ∈ site i) (q : x ∈ site j) : i = j := by
  rcases i with ⟨t,i⟩
  rcases j with ⟨u,j⟩
  obtain ⟨a,b⟩ := parse p
  obtain ⟨c,d⟩ := parse q
  have h := a.d
  have w := a.j
  have z := c.j
  apply Prod.ext
  · cases t <;> cases u <;> simp at w z ⊢ <;> linarith
  · fin_cases i <;> fin_cases j <;> simp [cut] at b d ⊢ <;> linarith

def credited : Key → ℕ
  | (true,0) => piece30
  | (true,1) => piece31
  | (true,2) => piece32
  | (false,0) => piece40
  | (false,1) => piece41
  | (false,2) => piece42

def labels : List Key := [(true,0),(true,1),(true,2),(false,0),(false,1),(false,2)]

theorem cert (i : Key) : (credited i : ℝ)/(scale:ℝ) ≤ ∫ x in site i, price x := by
  rcases i with ⟨t,i⟩
  cases t <;> fin_cases i
  · exact value_lot good40
  · exact value_lot good41
  · exact value_lot good42
  · exact value_lot good30
  · exact value_lot good31
  · exact value_lot good32

theorem cover : domain ⊆ room := iUnion_subset fun _ => place _ _

theorem audited : (Switch.total:ℝ)/(scale:ℝ) ≤ saving := by
  have ms (i : Key) : MeasurableSet (site i) := (open_lot _ _).measurableSet
  have sep : labels.Pairwise (fun i j => Disjoint (site i) (site j)) := by
    have n : labels.Nodup := by decide
    exact List.Pairwise.imp (fun {i j} h => disjoint_left.mpr
      fun _ p q => h (unique_site i j p q)) n
  have eq : (labels.map credited).sum = Switch.total := by
    change piece30+(piece31+(piece32+(piece40+(piece41+(piece42+0))))) = _
    simp only [Switch.total, add_zero,add_assoc]
  rw [← eq]
  exact Calculator.disjoint_pack site credited scale price labels domain
    (MeasurableSet.iUnion ms) (paid.mono_set cover) (fun x h => earned x (cover h)) sep
    (fun i _ => subset_iUnion site i) (fun i _ => ⟨ms i,cert i⟩)

theorem gain : 0.01670483142510 ≤ saving := by
  have p := audited
  norm_num [Switch.counted,scale] at p
  linarith only [p]

#print axioms gain
