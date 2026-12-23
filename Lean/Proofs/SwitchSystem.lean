module
public import SwitchFlex

@[expose] public section


namespace Calculator.Switching
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 3400

variable {L V W : List ℝ} {a b c s t u z r e h k : ℝ}

/-! All quantities are logarithms to base X. Capacities below leave
room for the small-prime factor and a subsequent dyadic subdivision. -/

def Medium (u z : ℝ) := 0 < z ∧ z ≤ 1/100000 ∧ 2*z ≤ u ∧ u ≤ 1/3+z/2

def CanUse (L : List ℝ) (u ε : ℝ) :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ Packed L a b c ∧
     a ≤ u-ε ∧ 2*u+b+2*c ≤ 1-15*ε ∧ 2*u+5*b+2*c ≤ 2-40*ε

def Fits (L : List ℝ) (u z : ℝ) :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ Packed L a b c ∧
     a ≤ u-z ∧ 2*u+b+2*c ≤ 1-2*z ∧ 2*u+5*b+2*c ≤ 2-2*z

theorem attach (v : Fits L u z) (f : 0 ≤ r) (g : r ≤ z/2) :
    CanUse (r::L) u (z/40) := by
  obtain ⟨a,b,c,p,q,w,slots,i,j,k⟩ := v
  refine ⟨a,b,c+r,p,q,by linarith,Packed.right ?_,by linarith,by linarith,by linarith⟩
  exact slots.cap le_rfl le_rfl (by linarith)

/-- Wei's two monomial inequalities, allowing either boundary. -/
theorem main_case (m : Medium u z) (lo : 2*e-1 ≤ b) (hi : 3*b ≤ 2-2*e)
    (cap : u-z+b+c ≤ e-2*z) (p : 0 ≤ b) (q : 0 ≤ c)
    (v : Packed L (u-z) b c) : Fits L u z := by
  obtain ⟨x,y,d,f⟩ := m
  exact ⟨_,_,_,by linarith,p,q,v,le_rfl,by linarith,by linarith⟩

theorem repair (m : Medium u z) (d : 1/2 ≤ e) (h : e ≤ 5/8)
    (hi : 3*b ≤ 2-2*e) (short : e-2*z-(u-z) ≤ b)
    (full : Squares L (e-2*z)) : Fits L u z := by
  obtain ⟨x,y,g,f⟩ := m
  have p : 0 ≤ u-z := by linarith
  have q : 0 ≤ e-2*z-(u-z) := by linarith
  have v := fillAB (full.weaken (show e-2*z ≤ u-z+(e-2*z-(u-z)) by linarith)) p q
  exact ⟨_,_,_,p,q,le_rfl,v,le_rfl,by linarith,by linarith⟩

theorem fixed_branch (m : Medium u z) (d : 1/2 ≤ e) (h : e ≤ 5/8)
    (lo : 2*e-1 ≤ b) (hi : 3*b ≤ 2-2*e) (full : Squares L (e-2*z))
    (perm : L.Perm (V++W)) (size : V.sum ≤ b) (other : Squares W (e-2*z-b)) :
    Fits L u z := by
  by_cases r : e-2*z-(u-z) ≤ b
  · exact repair m d h hi r full
  let c := e-2*z-(u-z)-b
  have qc : 0 ≤ c := by unfold c; linarith
  have qa : 0 ≤ u-z := by linarith [m.1,m.2.2.1]
  apply main_case (e:=e) (c:=c) (b:=b) m lo hi (by unfold c; linarith) (by linarith) qc
  exact selected perm (other.weaken (by unfold c; linarith)) size qa qc

theorem delayed_branch (m : Medium u z) (d : 1/2 ≤ e) (ht : 0 ≤ t) (h : 8*e+3*t ≤ 5)
    (full : Squares (s::(V++W)) (e-2*z)) (first : s ≤ 2*e-1)
    (prefixFit : Squares V (1-e-2*z)) (tailSmall : ∀ i ∈ W, i ≤ t) :
    Fits (s::(V++W)) u z := by
  let b := 2*e-1
  have hi : 3*(b+t) ≤ 2-2*e := by unfold b; linarith
  by_cases r : e-2*z-(u-z) ≤ b
  · exact repair m d (by linarith) (by linarith : 3*b ≤ 2-2*e) r full
  let c := e-2*z-(u-z)-b
  have qc : 0 ≤ c := by unfold c; linarith
  have qa : 0 ≤ u-z := by linarith [m.1,m.2.2.1]
  obtain ⟨x,i,j,l,v⟩ := delayed (a:=u-z) (b:=b) (c:=c) ht
    (full.weaken (by unfold c;linarith)) first (prefixFit.weaken (by unfold c b;linarith))
    tailSmall qa qc
  exact main_case (e:=e) m (by unfold b; linarith) (by linarith)
    (by unfold c;linarith) (by unfold b;linarith) (by linarith) v

#print axioms fixed_branch
#print axioms delayed_branch
#print axioms attach

end
end Calculator.Switching
