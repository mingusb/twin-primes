module
public import GroupData

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

@[simp] theorem eval_add (p q : Row) (x : V 3) :
    eval (add p q) x = eval p x + eval q x := by
  simp only [eval,add,Int.cast_add]
  ring

@[simp] theorem eval_mul (k : ℤ) (p : Row) (x : V 3) :
    eval (mul k p) x = k*eval p x := by
  simp only [eval,mul,Int.cast_mul]
  ring

@[simp] theorem eval_neg (p : Row) (x : V 3) :
    eval (neg p) x = -eval p x := by simp [neg]

@[simp] theorem eval_one (x : V 3) : eval one x = 1 := by
  norm_num [eval,one,rest]

theorem eval_pt {q : Row} {L : ℤ} (p : Row) (h : dot one q = L)
    (hl : 0 < L) : eval p (pt L q) = (dot p q:ℝ)/L := by
  simp [dot,one] at h
  have a : (q.a : ℝ)+q.b+q.c+q.d = L := by exact_mod_cast h
  have pl : 0 < (L:ℝ) := by exact_mod_cast hl
  simp [eval,rest,pt,dot]
  field_simp
  linarith only [congrArg (fun z : ℝ => (p.d:ℝ)*z) a]

theorem eval_mix (p : Row) (T : Fin 4 → V 3) (x : V 3) :
    eval p (vector T x) = mix (fun i => eval p (T i)) x := by
  simp [eval,rest,vector,mix,bary,put,Fin.sum_univ_succ]
  ring

theorem corners (t : Tet) (i : Fin 4) : t.corners i ∈ t.vertices := by
  fin_cases i <;> simp [Tet.corners,Tet.vertices]

theorem one_of {t : Tet} {f : Row → Bool} (h : t.vertices.any f = true) :
    ∃ i, f (t.corners i) = true := by
  simp [Tet.vertices] at h
  rcases h with h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

structure Fits (g : Tag) (t : Tet) : Prop where
  L : 0 < t.L
  cap : 0 < t.cap
  vol : 0 < t.volume6
  a : 0 < t.weights.a
  b : 0 < t.weights.b
  c : 0 < t.weights.c
  d : 0 < t.weights.d
  hs : ∀ i, dot one (t.corners i) = t.L
  gain : ∀ i, 0 ≤ t.score (t.corners i)
  bound : ∀ i, dot t.weights (t.corners i) ≤ t.cap*t.L
  walls : ∀ p ∈ g.walls, t.side p = true
  value : (t.amount:ℤ)*24*2000*t.cap^4*t.L^4 ≤
    10^14*t.volume6*t.credit*256*prod t.weights*131

theorem fits {g : Tag} {t : Tet} (h : t.check g = true) : Fits g t := by
  simp only [Tet.check,Tet.ratio,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨l,r⟩,v⟩,a⟩,b⟩,c⟩,d⟩,q⟩,f⟩,z⟩
  simp only [Tet.vertexOk,Bool.and_eq_true,decide_eq_true_eq] at q
  exact ⟨l,r,v,a,b,c,d,fun i => (q _ (corners t i)).1.1,fun i => (q _ (corners t i)).1.2,
    fun i => (q _ (corners t i)).2,f,z⟩

variable {g : Tag} {t : Tet}

theorem Fits.toReal (ok : Fits g t) (p : Row) (x : V 3) :
    eval p (vector t.chart x) =
      (∑ i, bary x i*(dot p (t.corners i):ℝ))/(t.L:ℝ) := by
  rw [eval_mix,mix,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Tet.chart,eval_pt p (ok.hs i) ok.L,mul_div_assoc]

theorem side_cell (ok : Fits g t) {p : Row} (h : t.side p = true) {y : V 3}
    (hy : y ∈ cell t.chart) : 0 < eval p y := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨all,some⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨j,hj⟩ := one_of some
  simp only [List.all_eq_true,decide_eq_true_eq] at all hj
  rw [ok.toReal]
  have hl : (0:ℝ) < t.L := by exact_mod_cast ok.L
  apply div_pos _ hl
  refine Finset.sum_pos' (fun i _ => mul_nonneg (weights_pos hx i).le
    (by exact_mod_cast (all _ (corners t i)))) ?_
  exact ⟨j,Finset.mem_univ _,mul_pos (weights_pos hx j) (by exact_mod_cast hj)⟩

end
end Calculator.GroupPrice
