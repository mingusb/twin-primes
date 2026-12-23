module
public import Strip.SurvivorWeights
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section


/-! A quantitative limitation on lower Rosser weights whose stopping
levels do not exceed the square root. The first omitted pairs alone
give an upper bound on the signed main term. This is a statement about
the weights, not an upper bound on the population of survivors. -/
namespace Strip.Survivor.Barrier
open Finset Real Filter Classical
noncomputable section

def g (q : ℕ) : ℝ := ((q:ℝ)-1)⁻¹
def V (P : Finset ℕ) := ∏ q ∈ P, (1 - g q)
def avg (P : Finset ℕ) (f : Finset ℕ → ℝ) := ∑ s ∈ P.powerset, f s * ∏ q ∈ s, g q
def coef (X : ℕ) (D : Finset ℕ → ℝ) (s : Finset ℕ) :=
  if valid X D s then sign s else 0
def value (X : ℕ) (D : Finset ℕ → ℝ) (P : Finset ℕ) := avg P (coef X D)
def Pair (P : Finset ℕ) (f : Finset ℕ → ℝ) : Prop :=
  ∀ q ∈ P, ∀ s ⊆ P, (∀ r ∈ s, q < r) → f s + f (insert q s) ≤ 0

variable {P A T U s : Finset ℕ} {f : Finset ℕ → ℝ} {q r X : ℕ} {D : Finset ℕ → ℝ}

theorem g_pos (h : 3 ≤ q) : 0 ≤ g q ∧ g q ≤ 1 ∧ 1/(q:ℝ) ≤ g q := by
  have hq : (3:ℝ) ≤ q := by exact_mod_cast h
  have pos : 0 < (q:ℝ)-1 := by linarith
  rw [g,←one_div]
  exact ⟨by positivity,(div_le_one pos).mpr (by linarith),
    div_le_div₀ zero_le_one le_rfl pos (by linarith)⟩

theorem V_pos (h : ∀ q ∈ P, 3 ≤ q) : 0 ≤ V P :=
  prod_nonneg (fun q m => sub_nonneg.mpr (g_pos (h q m)).2.1)

theorem avg_insert (m : q ∉ P) (f : Finset ℕ → ℝ) :
    avg (insert q P) f = avg P f + g q * avg P (fun s => f (insert q s)) := by
  rw [avg,sum_powerset_insert m,avg,avg,mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have ne : q ∉ t := fun a => m (mem_powerset.mp ht a)
  rw [prod_insert ne]
  ring

theorem avg_add (P : Finset ℕ) (f k : Finset ℕ → ℝ) :
    avg P (fun s => f s + k s) = avg P f + avg P k := by
  simp only [avg,add_mul,sum_add_distrib]

theorem restricted (h : Pair (insert q P) f) : Pair P f := by
  intro p m s hs
  exact h p (mem_insert_of_mem m) s (Subset.trans hs (subset_insert _ _))

theorem prefixed (h : Pair (insert q P) f) (large : ∀ r ∈ P, r < q) :
    Pair P (fun s => f (insert q s)) := by
  intro p m s hs l
  dsimp only
  rw [insert_comm q p]
  apply h p (mem_insert_of_mem m) _ (insert_subset (mem_insert_self _ _)
    (Subset.trans hs (subset_insert _ _)))
  exact (forall_mem_insert _ _ _).mpr ⟨large _ m,l⟩

/-- A direct induction averaging the finite sign inequalities. At the
largest prime q the new sum has constant term f(∅)+f({q}) ≤ 0. -/
theorem expected (p : ∀ q ∈ P, 3 ≤ q) (h : Pair P f) :
    avg P f ≤ f ∅ * V P := by
  induction P using induction_on_max generalizing f with
  | empty => simp [avg,V]
  | insert q P large ih =>
    have ne : q ∉ P := fun a => (large q a).false
    have pp : ∀ r ∈ P, 3 ≤ r := fun r m => p r (mem_insert_of_mem m)
    have hq := g_pos (p q (mem_insert_self _ _))
    have a := restricted h
    have b := prefixed h large
    have first := ih pp a
    have both := ih pp (f:=fun s => f s + f (insert q s)) (by
      intro r mr s ms l
      linarith only [a r mr s ms l,b r mr s ms l])
    rw [avg_add] at both
    have bad := h q (mem_insert_self _ _) ∅ (empty_subset _) (by simp)
    have z := both.trans (mul_nonpos_of_nonpos_of_nonneg bad (V_pos pp))
    have w := mul_nonpos_of_nonneg_of_nonpos hq.1 z
    have d := mul_le_mul_of_nonneg_left first (sub_nonneg.mpr hq.2.1)
    rw [avg_insert ne,V,prod_insert ne]
    unfold V at d
    linarith only [w,d]

theorem pair (X : ℕ) (D : Finset ℕ → ℝ) (P : Finset ℕ) : Pair P (coef X D) := by
  intro r _ s _ l
  have ne : r ∉ s := fun h => (l r h).false
  have down : valid X D (insert r s) → valid X D s := by
    intro h q m
    have a := h q (mem_insert_of_mem m)
    rwa [head_insert (l q m)] at a
  have up : Even s.card → valid X D s → valid X D (insert r s) := by
    intro e h q m
    rcases mem_insert.mp m with rfl | m
    · rw [whole ((forall_mem_insert _ _ _).mpr ⟨le_rfl,fun _ a => (l _ a).le⟩),
        card_insert_of_notMem ne,Nat.even_add_one]
      exact fun a => False.elim (a e)
    · rw [head_insert (l q m)]
      exact h _ m
  by_cases a : valid X D s
  · by_cases b : valid X D (insert r s)
    · simp only [coef,a,b,ite_true,sign,card_insert_of_notMem ne,Nat.even_add_one]
      split <;> simp_all
    · have t : ¬Even s.card := fun h => b (up h a)
      simp [coef,sign,a,b,t]
  · have b : ¬valid X D (insert r s) := fun h => a (down h)
    simp [coef,a,b]

theorem signed_density (X : ℕ) (D : Finset ℕ → ℝ) :
    density X D = value X D (small X) := by
  unfold density sets value avg coef g
  rw [sum_filter]
  simp only [ite_mul,zero_mul]

theorem start (X : ℕ) (D : Finset ℕ → ℝ) (p : ∀ q ∈ P, 3 ≤ q) :
    value X D P ≤ V P := by
  have e := expected p (pair X D P)
  have z : coef X D ∅ = 1 := by simp [coef,valid,sign]
  rw [z,one_mul] at e
  exact e

theorem single (X : ℕ) (D : Finset ℕ → ℝ) (q : ℕ) : coef X D {q} = -1 := by
  have v : valid X D {q} := by
    intro r m
    rw [mem_singleton.mp m,whole (by simp)]
    simp
  simp [coef,sign,v]

/-- Inclusion of a second prime r forces the leading cube test qr³. -/
theorem cube_test (v : valid X D (insert q s)) (large : ∀ a ∈ s, a < q)
    (m : r ∈ s) (h : ∀ t, D t ≤ (X:ℝ)^(1/2:ℝ)) :
    (q:ℝ) * (r:ℝ)^3 ≤ (X:ℝ)^(1/2:ℝ) := by
  let a := s.max' ⟨r,m⟩
  have ma : a ∈ s := max'_mem _ _
  have lt := large a ma
  have eq : headAt (insert q s) a = {q,a} := by
    ext b
    simp only [headAt,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨b'|b',le⟩
      · exact Or.inl b'
      · exact Or.inr (le_antisymm (le_max' _ _ b') le)
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,lt.le⟩
      · exact ⟨Or.inr ma,le_rfl⟩
  have test := v a (mem_insert_of_mem ma)
  rw [eq] at test
  have ev : Even ({q,a} : Finset ℕ).card := by simp [lt.ne']
  have b := (test ev).2.trans (h _)
  have ne : q ∉ ({a} : Finset ℕ) := by simp [lt.ne']
  rw [modulus,prod_insert ne,prod_singleton] at b
  push_cast at b
  have ra : (r:ℝ) ≤ a := by exact_mod_cast (show r ≤ a from le_max' _ _ m)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg r) ra 3)
    (Nat.cast_nonneg q)).trans ?_
  linarith only [b]

theorem step (h : ∀ t, D t ≤ (X:ℝ)^(1/2:ℝ)) (p : ∀ r ∈ P, 3 ≤ r)
    (qp : 3 ≤ q) (large : ∀ r ∈ P, r < q) (sub : T ⊆ P)
    (cut : ∀ r ∈ P, r ∉ T → (X:ℝ)^(1/2:ℝ) < (q:ℝ) * (r:ℝ)^3) :
    value X D (insert q P) ≤ value X D P - 1/(q:ℝ) * V T := by
  let f (t : Finset ℕ) := coef X D (insert q t)
  have ne : q ∉ P := fun a => (large q a).false
  have e : avg T f = avg P f := by
    apply sum_subset (powerset_mono.mpr sub)
    intro s ms bad
    have ps := mem_powerset.mp ms
    have nv : ¬valid X D (insert q s) := by
      intro v
      apply bad
      apply mem_powerset.mpr
      intro r mr
      by_contra n
      exact (cut r (ps mr) n).not_ge (cube_test v (fun a a' => large a (ps a')) mr h)
    simp [f,coef,nv]
  have t : ∀ r ∈ T, 3 ≤ r := fun r m => p _ (sub m)
  have sz : avg T f ≤ -1 * V T := by
    have k := expected t (prefixed (pair X D (insert q T)) (fun r m => large r (sub m)))
    rw [show (insert q (∅:Finset ℕ)) = {q} by rfl,single] at k
    exact k
  unfold value
  rw [avg_insert ne]
  change _ + g q * avg P f ≤ _
  rw [←e]
  have gq := g_pos qp
  linarith only [mul_le_mul_of_nonneg_left sz gq.1,
    mul_le_mul_of_nonneg_right gq.2.2 (V_pos t)]

#print axioms step
end
end Strip.Survivor.Barrier
