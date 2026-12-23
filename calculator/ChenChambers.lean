import ChenRounding

/-! Geometry of the two signed corrections used in ChenGrid. A whole
open cube must admit a single choice of sieve level. In particular,
the last two alternatives have strict side conditions. -/
namespace Calculator.ChenBridge.Chambers
open Calculator.ChenGrid
noncomputable section

structure Index (a : Bool) (i j k : ℕ) : Prop where
  low : (if a then 1 else 128) ≤ i
  high : i < if a then 128 else 224
  edge : j < if a then i else (896-i-1)/6
  order : k < j
  pos : 1 ≤ k

structure Box (i j k : ℕ) (t u v : ℝ) : Prop where
  t0 : (i : ℝ) < 896*t
  t1 : 896*t < (i:ℝ)+1
  u0 : (j : ℝ) < 896*u
  u1 : 896*u < (j:ℝ)+1
  v0 : (k : ℝ) < 896*v
  v1 : 896*v < (k:ℝ)+1

def Inside (a : Bool) (t u v : ℝ) : Prop :=
  0 < v ∧ v < u ∧ u < t ∧ if a then t < 1/7 else
    1/7 < t ∧ t < 1/4 ∧ u < (1-t)/6

def residue (a : Bool) (t u v : ℝ) :=
  (if a then 4/7-t else (1-t)/2) - u - v

def ceiling (a : Bool) (i j k : ℕ) :=
  (if a then 32*896/7-8*i else 4*(896-i))-8*(j+k)

variable {a : Bool} {i j k : ℕ} {t u v : ℝ}

theorem inside (h : Index a i j k) (b : Box i j k t u v) :
    Inside a t u v := by
  obtain ⟨il,ih,jh,kh,kp⟩ := h
  obtain ⟨t0,t1,u0,u1,v0,v1⟩ := b
  have kj : k+1 ≤ j := kh
  rify at kj kp
  refine ⟨by linarith,by linarith,?_⟩
  cases a
  · change 128 ≤ i at il
    change i < 224 at ih
    change j < (896-i-1)/6 at jh
    have a1 : i+1 ≤ 224 := ih
    have a2 : 6*(j+1)+i+1 ≤ 896 := by omega
    rify at il a1 a2
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · have a1 : i+1 ≤ 128 := ih
    have a2 : j+1 ≤ i := jh
    rify at a1 a2
    simp only [ite_true]
    exact ⟨by linarith, by linarith⟩

theorem enough (m : Inside a t u v) : v < residue a t u v := by
  obtain ⟨_,vu,ut,e⟩ := m
  cases a <;> simp [residue] at e ⊢ <;> linarith

theorem above (h : Index a i j k) (b : Box i j k t u v) :
    residue a t u v ≤ (ceiling a i j k:ℝ)/7168 := by
  obtain ⟨il,ih,jh,kh,kp⟩ := h
  obtain ⟨t0,t1,u0,u1,v0,v1⟩ := b
  cases a <;> simp [residue,ceiling] at ih jh ⊢
  · rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    linarith
  · rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    linarith

def theta (x : ℝ) := min ((1+x)/2) (1-3*x/2)

inductive Branch
  | first | second | third | fourth | fifth

def level (r : Branch) (t u v : ℝ) : ℝ :=
  match r with
  | .first => theta (t+u)
  | .second => theta (t+u+v)
  | .third => min ((5-3*v)/8) (1-2*u)
  | .fourth => theta (t+v)
  | .fifth => theta (u+v)

def allowed (a : Bool) (r : Branch) (t u v : ℝ) : Prop :=
  match r with
  | .first | .second => True
  | .third => a = false
  | .fourth => a = false ∧ t+2*u+v < theta (t+v)
  | .fifth => a = false ∧ 2*t+u+v < theta (u+v)

def baseline (a : Bool) (t : ℝ) : ℝ := if a then 4/7 else (1+t)/2

def Valid (a : Bool) (i j k : ℕ) (d : ℝ) : Prop :=
  ∃ r, ∀ t u v, Box i j k t u v →
    allowed a r t u v ∧ baseline a t + d ≤ level r t u v

variable {z : ℕ}

/-- Each positive initial increment is paid for by a single prefix. -/
theorem prefix_level (p : 0 < z) (h : z ≤ ChenGrid.gain 896 i j k true) :
    Valid true i j k ((z:ℝ)/7168) := by
  simp only [ChenGrid.gain,ite_true] at h
  have add : z + 4096 ≤
      max (min (4*(896+(i+j))) (8*896-12*(i+j+2)))
        (min (4*(896+(i+j+k))) (8*896-12*(i+j+k+3))) := by omega
  rcases le_max_iff.mp add with a | a
  · obtain ⟨l,r⟩ := le_min_iff.mp a
    have u : z+4096+12*(i+j+2) ≤ 7168 := by omega
    rify at l u
    refine ⟨.first,?_⟩
    rintro t u' v ⟨t0,t1,u0,u1,v0,v1⟩
    exact ⟨trivial,le_min (by simp [baseline]; linarith) (by simp [baseline]; linarith)⟩
  · obtain ⟨l,r⟩ := le_min_iff.mp a
    have u : z+4096+12*(i+j+k+3) ≤ 7168 := by omega
    rify at l u
    refine ⟨.second,?_⟩
    rintro t u' v ⟨t0,t1,u0,u1,v0,v1⟩
    exact ⟨trivial,le_min (by simp [baseline]; linarith) (by simp [baseline]; linarith)⟩

set_option maxHeartbeats 1100000 in
theorem quotient_level (p : 0 < z) (h : z ≤ ChenGrid.gain 896 i j k false) :
    Valid false i j k ((z:ℝ)/7168) := by
  simp only [ChenGrid.gain,Bool.false_eq_true,ite_false,le_max_iff,le_min_iff] at h
  rcases h with (⟨l,r⟩|⟨l,r⟩) | (⟨l,r⟩|g|g)
  · have b : z+16*(i+1)+12*(j+1) ≤ 3584 := by omega
    rify at l b
    refine ⟨.first,?_⟩
    rintro t u v ⟨t0,t1,u0,u1,v0,v1⟩
    exact ⟨trivial, le_min (by simp [baseline]; linarith) (by simp [baseline]; linarith)⟩
  · have b : z+16*(i+1)+12*(j+1+k+1) ≤ 3584 := by omega
    rify at l b
    refine ⟨.second,?_⟩
    rintro t u v ⟨t0,t1,u0,u1,v0,v1⟩
    exact ⟨trivial, le_min (by simp [baseline]; linarith) (by simp [baseline]; linarith)⟩
  · have b : z+4*(i+1)+3*(k+1) ≤ 896 := by omega
    have c : z+4*(i+1)+16*(j+1) ≤ 3584 := by omega
    rify at b c
    refine ⟨.third,?_⟩
    rintro t u v ⟨t0,t1,u0,u1,v0,v1⟩
    exact ⟨rfl, le_min (by simp [baseline]; linarith) (by simp [baseline]; linarith)⟩
  · split at g
    · rename_i gate
      simp only [Bool.and_eq_true,decide_eq_true_eq] at gate
      obtain ⟨ga,gb⟩ := gate
      obtain ⟨l,r⟩ := le_min_iff.mp g
      have b : z+16*(i+1)+12*(k+1) ≤ 3584 := by omega
      rify at ga gb l b
      refine ⟨.fourth,?_⟩
      rintro t u v ⟨t0,t1,u0,u1,v0,v1⟩
      exact ⟨⟨rfl,lt_min (by linarith) (by linarith)⟩,
        le_min (by simp [baseline]; linarith) (by simp [baseline]; linarith)⟩
    · omega
  · split at g
    · rename_i gate
      simp only [Bool.and_eq_true,decide_eq_true_eq] at gate
      obtain ⟨ga,gb⟩ := gate
      obtain ⟨l,r⟩ := le_min_iff.mp g
      have b : z+4*(i+1) ≤ 4*(j+k) := by omega
      have c : z+4*(i+1)+12*(j+1)+12*(k+1) ≤ 3584 := by omega
      rify at ga gb b c
      refine ⟨.fifth,?_⟩
      rintro t u v ⟨t0,t1,u0,u1,v0,v1⟩
      exact ⟨⟨rfl,lt_min (by linarith) (by linarith)⟩,
        le_min (by simp [baseline]; linarith) (by simp [baseline]; linarith)⟩
    · omega

def increment (a : Bool) (i j k : ℕ) := (ChenGrid.gain 896 i j k a:ℝ)/7168

theorem selected (p : 0 < ChenGrid.gain 896 i j k a) : Valid a i j k (increment a i j k) := by
  cases a
  · exact quotient_level p le_rfl
  · exact prefix_level p le_rfl

#print axioms selected
#print axioms inside
#print axioms above

end
end Calculator.ChenBridge.Chambers
