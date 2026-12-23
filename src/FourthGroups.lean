import RosserSplit

/-! The five actual alternatives used by gain.py. The suffix is
arbitrary. Its length need not be bounded. -/
namespace PrimeWindows.Split
open List
noncomputable section

inductive Choice | tw | uvw | uw | tuw | tvw

def group (t u v w : ℝ) : Choice → List ℝ × List ℝ
  | .tw => ([t,w],[u,v])
  | .uvw => ([u,v,w],[t])
  | .uw => ([u,w],[t,v])
  | .tuw => ([t,u,w],[v])
  | .tvw => ([t,v,w],[u])

theorem partition (t u v w : ℝ) (i : Choice) :
    [t,u,v,w].Perm ((group t u v w i).1 ++ (group t u v w i).2) := by
  classical
  apply perm_iff_count.mpr
  intro x
  cases i <;> simp only [group,cons_append,nil_append,count_cons,count_nil] <;> ac_rfl

theorem insert {s : ℝ} {front tail : List ℝ}
    (h : Fits s front) (g : Fits (s-front.sum) tail) : Fits s (front++tail) := by
  induction front generalizing s with
  | nil => simpa only [sum_nil,sub_zero,nil_append] using g
  | cons t l ih =>
    rw [Fits] at h
    rw [cons_append,Fits]
    rw [sum_cons,← sub_sub] at g
    exact ⟨h.1,h.2.1,ih h.2.2 g⟩

def roof (b : ℝ) := min ((1+b)/2) (1-3*b/2)

theorem fourth {n δ θ s t u v w : ℝ} {tail : List ℝ} (i : Choice)
    (hδ : 0 < δ) (small : δ ≤ 1/1000) (lo : 2*δ ≤ n) (hi : n ≤ 1/3+δ)
    (hw : 0 ≤ w) (hv : w ≤ v) (hu : v ≤ u) (ht : u ≤ t) (cap : t ≤ 1/5)
    (base : (1+t)/2 ≤ s) (active : t+u+3*v ≤ s)
    (margin : s ≤ θ-2*δ) (target : θ ≤ roof (group t u v w i).1.sum)
    (eligible : Fits (s-(group t u v w i).1.sum) (group t u v w i).2)
    (residual : Fits (s-(t+u+v+w)) tail) : SplitAt n δ ([t,u,v,w]++tail) := by
  let b := (group t u v w i).1
  let r := (group t u v w i).2
  have eq : [t,u,v,w].Perm (b++r) := partition t u v w i
  have tot : b.sum+r.sum = t+u+v+w := by
    have z := eq.sum_eq
    simp only [sum_cons,sum_nil,sum_append] at z
    linarith only [z]
  have full : Fits s [t,u,v,w] := by
    simp only [Fits]
    refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
      hw,by linarith,by linarith⟩
  have A : Fits s ([t,u,v,w]++tail) :=
    insert full (by simp only [sum_cons,sum_nil]; convert residual using 1; ring)
  have B : Fits (s-b.sum) (r++tail) :=
    insert eligible (by rw [sub_sub,tot]; exact residual)
  obtain ⟨p,q⟩ := le_min_iff.mp (show θ ≤ min ((1+b.sum)/2) (1-3*b.sum/2) from target)
  apply split hδ small lo hi _ _ margin A _ _ _ B
  · linarith only [margin,hδ,base,ht,hu,hv,hw]
  · linarith only [p,q]
  · rw [← append_assoc]
    exact eq.append_right tail
  · linarith only [p]
  · linarith only [q]

#print axioms partition
#print axioms fourth
end
end PrimeWindows.Split
