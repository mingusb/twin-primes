import Surface
import Export

/-! What is gained by imposing the unsigned estimates together?
The zero construction is a table of real counts. It makes no prediction
about the actual prime sequence. The reduction of the rejection routes,
in contrast, uses the actual counted set and the comparison function. -/
namespace Calculator.Surface
open PrimeWindows.Benchmark Filter

/-- Supply lower bounds and upper bounds on triples and close products
can all hold with zero prime partners. All survivors in this abstract
table are products of two widely separated primes. -/
theorem unsigned {ha hb da db n L : ℝ} (pa : 0 ≤ da) (pb : 0 ≤ db)
    (pc : 0 ≤ n) (pL : 0 ≤ L) (h : ha ≤ L) (k : hb ≤ L) :
    table ⟨ha,da,1,1,none⟩ ⟨hb,db,1,1,none⟩ n 0 := by
  exact ⟨0,L,L,0,0,le_rfl,pc,le_rfl,le_rfl,
    by simpa [row] using And.intro pa (And.intro h pL),
    by simpa [row] using And.intro pb (And.intro k pL)⟩

theorem no_positive_term {ha hb da db n : ℝ} (ia : 0 ≤ ha) (ib : 0 ≤ hb)
    (pa : 0 ≤ da) (pb : 0 ≤ db) (pc : 0 ≤ n) :
    ∀ v ∈ forms ⟨ha,da,1,1,none⟩ ⟨hb,db,1,1,none⟩ n, v ≤ 0 :=
  (complete (by simp [domain,ia,pa]) (by simp [domain,ib,pb]) pc le_rfl).mp
    (unsigned pa pb pc (ia.trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _))

/-- Same count coefficient L on each population, every retained
partner rejected. It defeats the direct test and all its window
budgets, even when L exceeds all the supplied lower bounds. -/
theorem simultaneous {ha hb da db n a l c L : ℝ} (pa : 0 ≤ da) (pb : 0 ≤ db)
    (pc : 0 ≤ n) (pL : 0 ≤ L) (h : ha ≤ L) (k : hb ≤ L)
    (top : 0 ≤ a) (supply : l ≤ L) (keep : c ≤ L) :
    table ⟨ha,da,1,1,none⟩ ⟨hb,db,1,1,none⟩ n 0 ∧
    0 ≤ a ∧ l ≤ L ∧ c ≤ L ∧ ¬L < c ∧
    ∀ m : ℕ, ¬(m:ℝ)*L < headroom m a c := by
  refine ⟨unsigned pa pb pc pL h k,top,supply,keep,not_lt.mpr keep,fun m => ?_⟩
  have cheap : (1024/1025:ℝ)^2*c ≤ L :=
    (mul_le_mul_of_nonneg_left keep (by norm_num : (0:ℝ) ≤ (1024/1025)^2)).trans
      (mul_le_of_le_one_left pL (by norm_num))
  unfold headroom
  exact not_lt.mpr (by linarith only [top,mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg (α:=ℝ) m)])

/-- On the actual cumulative rejection counts, an upper bound R through
m*y in units H(y) gives any strictly larger bound than R/m in units H(x).
The multiplier can be any positive integer. -/
theorem normalize {m : ℕ} {r s : ℝ} (lo : 1 ≤ m) (h : Rejections m r)
    (gap : r < m*s) : Rejections 1 s := by
  by_contra fail
  unfold Rejections at fail
  push Not at fail
  obtain ⟨B,stop⟩ := fail
  apply gap.not_ge
  apply rejection_rate lo (rejection_positive lo h).le h
  intro η ηp
  filter_upwards [eventually_gt_atTop B] with x hx
  have c := stop x hx
  rw [one_mul] at c
  exact (mul_le_mul_of_nonneg_right (sub_le_self s ηp.le) (forecast_ge x)).trans c.le

theorem enough {m : ℕ} {r c : ℝ} (lo : 1 ≤ m) (h : Rejections m r)
    (gap : r < m*c) : ∃ s < c, Rejections 1 s := by
  have mp : (0:ℝ) < m := by exact_mod_cast lo
  obtain ⟨s,rs,sc⟩ := exists_between ((div_lt_iff₀ mp).mpr
    (by simpa only [mul_comm] using gap : r < c*m))
  exact ⟨s,sc,normalize lo h (by rw [mul_comm]; exact (div_lt_iff₀ mp).mp rs)⟩

/-- No loss factor, fixed epsilon, earlier twin upper bound, or
upper bound on m is needed for this implication. -/
theorem direct_at_any_scale {m : ℕ} {c r : ℝ} (lo : 1 ≤ m) (supply : SmallPool c)
    (h : Rejections m r) (gap : r < m*c) : PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨s,sc,small⟩ := enough lo h gap
  exact direct supply sc small

theorem all_scales {c : ℝ} :
    (∃ (m : ℕ) (r : ℝ), 1 ≤ m ∧ Rejections m r ∧ r < m*c) ↔
    (∃ s < c, Rejections 1 s) := by
  constructor
  · rintro ⟨m,r,p,h,rlt⟩
    exact enough p h rlt
  · rintro ⟨s,sc,h⟩
    exact ⟨1,s,le_rfl,h,by simpa only [Nat.cast_one,one_mul]⟩

theorem window_subsumed {m : ℕ} {r a c : ℝ} (lo : 1 ≤ m) (top : 0 ≤ a)
    (keep : 0 ≤ c) (h : Rejections m r) (win : r < headroom m a c) :
    ∃ s < c, Rejections 1 s := by
  apply enough lo h
  have cost := mul_le_of_le_one_left keep (by norm_num : (1024/1025:ℝ)^2 ≤ 1)
  unfold headroom at win
  linarith only [top,win,mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) m)]

/-- This disjunction asks about recognized certificates. Failure to
produce a certificate has no implication for the conjecture's truth.
The first branch uses the count model and checks the twin ceiling.
The second branch uses the actual rejection predicate. -/
def recognized (a b : Input ℝ) (n cap c : ℝ) :=
  ((∃ t, 0 ≤ t ∧ t ≤ cap ∧ table a b n t) ∧ ¬table a b n 0) ∨
  (∃ (m : ℕ) (r : ℝ), 1 ≤ m ∧ Rejections m r ∧ r < m*c) ∨
  (∃ (m : ℕ) (r : ℝ), 2 ≤ m ∧ m ≤ 16 ∧ Rejections m r ∧ r < headroom m (cap/2) c)

theorem reduce_search {a b : Input ℝ} {n cap c : ℝ}
    (ha : domain a) (hb : domain b) (nn : 0 ≤ n) (hc : 0 ≤ cap) (pc : 0 ≤ c) :
    recognized a b n cap c ↔
      ((∀ v ∈ forms a b n, v ≤ cap) ∧ (∃ v ∈ forms a b n, 0 < v)) ∨
      (∃ s < c, Rejections 1 s) := by
  unfold recognized
  rw [classifies ha hb nn hc,all_scales]
  refine ⟨?_,fun z => z.imp_right Or.inl⟩
  rintro (h|h|⟨m,r,lo,_,rej,w⟩)
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (window_subsumed (by omega) (by positivity) pc rej w)

#print axioms reduce_search
#print axioms no_positive_term
#print axioms simultaneous
#print axioms direct_at_any_scale
#print axioms all_scales
#print axioms window_subsumed
end Calculator.Surface
