module
public import FanOrder

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000


abbrev Slack := ℕ → ℝ
variable {m : List ℕ} {F : ℕ → Slack}

structure Wall (m : List ℕ) (F : ℕ → Slack) (i : ℕ) : Prop where
  pos : ∀ k, 0 ≤ F i k
  zero : ∀ k, (mask m i).testBit k = true ↔ F i k = 0

/-- A positive combination of the slacks at the vertices. No need to
normalize coefficients, since the induction compares them one by one. -/
def inCone (m : List ℕ) (F : ℕ → Slack) : Cell → Slack → Prop
  | [], s => ∀ k, s k = 0
  | i::v, s => Wall m F i ∧ ∃ a : ℝ, 0 < a ∧ ∃ t : Slack,
      inCone m F v t ∧ ∀ k, s k = a*F i k+t k

theorem pos {u : Cell} {s : Slack} (hv : inCone m F u s) (k : ℕ) : 0 ≤ s k := by
  induction u generalizing s with
  | nil => exact (hv k).ge
  | cons i v ih =>
    obtain ⟨w,a,p,t,h,e⟩ := hv
    rw [e]
    exact add_nonneg (mul_nonneg p.le (w.pos k)) (ih h)

theorem active {u : Cell} {s : Slack} (hv : inCone m F u s) (ne : u ≠ []) (k : ℕ) :
    (code m u).testBit k = true ↔ s k = 0 := by
  induction u generalizing s with
  | nil => exact (ne rfl).elim
  | cons i v ih =>
    obtain ⟨w,a,p,t,h,e⟩ := hv
    have base : a*F i k+t k=0 ↔ F i k=0 ∧ t k=0 :=
      ⟨fun z => by
        obtain ⟨r,q⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg p.le (w.pos k)) (pos h k)).mp z
        exact ⟨(mul_eq_zero.mp r).resolve_left p.ne',q⟩, by rintro ⟨r,u⟩; rw [r,u]; ring⟩
    rw [e,base]
    cases v with
    | nil =>
      change (mask m i).testBit k = true ↔ _
      rw [w.zero,and_iff_left (h k)]
    | cons j v =>
      change (mask m i &&& code m (j::v)).testBit k = true ↔ _
      rw [Nat.testBit_and,Bool.and_eq_true,w.zero,ih h (by simp)]

theorem leading {i j : ℕ} {v : Cell} {s t : Slack} {a b : ℝ}
    (h : inside m (i::j::v)) (w : Wall m F i) (r : inCone m F (j::v) s)
    (pt : ∀ k, 0 ≤ t k) (e : ∀ k, a*F i k+s k=b*F i k+t k) :
    b ≤ a := by
  obtain ⟨k,p,q⟩ := (apex h).2
  have l : 0 < F i k := lt_of_le_of_ne (w.pos k) (Ne.symm (fun z => by
    rw [(w.zero k).mpr z] at q; contradiction))
  have z := (active r (by simp) k).mp p
  exact (mul_le_mul_iff_left₀ l).mp (by linarith only [pt k,e k,z])

theorem boundary {u v : Cell} {s : Slack} (hu : inCone m F u s) (hv : inCone m F v s)
    (a : u ≠ []) (b : v ≠ []) : code m u = code m v := by
  apply Nat.eq_of_testBit_eq
  intro k
  exact Bool.eq_iff_iff.mpr ((active hu a k).trans (active hv b k).symm)

theorem separate {u v : Cell} (l : cmp m u v) (n : u.length=v.length)
    (su : inside m u) (sv : inside m v) {s : Slack}
    (hu : inCone m F u s) (hv : inCone m F v s) : False := by
  induction u generalizing v s with
  | nil => simp [cmp,before] at l
  | cons i u ih =>
    cases v with
    | nil => simp at n
    | cons j v =>
      obtain ⟨rfl,t⟩ := sorted.mp l
      have uv : u.length = v.length := by simpa using n
      obtain ⟨w,a,_,U,h,e⟩ := hu
      obtain ⟨_,b,_,V,r,g⟩ := hv
      have eq (k) := (e k).symm.trans (g k)
      cases u with
      | nil =>
        obtain rfl : v = [] := by simpa using uv.symm
        simp [cmp,before] at t
      | cons j u =>
        cases v with
        | nil => simp at uv
        | cons q v =>
          have x := leading su w h (pos r) eq
          have y := leading sv w r (pos h) (fun k => (eq k).symm)
          obtain rfl := le_antisymm x y
          have et : U = V := funext (fun k => add_left_cancel (eq k))
          subst V
          have z := boundary h r (by simp) (by simp)
          exact ih (t.resolve_left (not_lt.mpr z.ge)).2 uv (apex su).1 (apex sv).1 h r

#print axioms separate
