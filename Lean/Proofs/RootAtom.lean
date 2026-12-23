module
public import TrialJoint

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


/-! Local factorization for the bare product in Song and Yue, Lemma 3.1003.
A congruence class taken twice at two different sites cannot occur. -/

def val (p : ℕ) (a : Option ℕ) (n : ℕ) : ℝ :=
  match a with
  | none => 1
  | some h => Erase.factor p (n+h)

def mean (p : ℕ) (a b : Option ℕ) : ℝ :=
  match a,b with
  | none, none => 1
  | some h, some k => if h = k then 1/((p:ℝ)-1) else -1/((p:ℝ)-1)^2
  | _,_ => 0

def mark (p h n : ℕ) : ℝ := if p ∣ n+h then 1 else 0

def Row (p : ℕ) (f : ℕ → ℝ) (m : ℝ) : Prop :=
  ∃ i j : ℕ, ∃ A B C : ℝ,
    (∀ n, f n = A + B*mark p i n + C*mark p j n) ∧
    m = A+B/p+C/p ∧ |A|+|B|+|C| ≤ 8

theorem one {p h : ℕ} (hp : 2 ≤ p) :
    Row p (fun n => factor p (n+h)) 0 := by
  have q : (2:ℝ) ≤ p := by exact_mod_cast hp
  have t : 0 < (p:ℝ)-1 := by linarith
  have a : 0 < (p:ℝ) := by linarith
  refine ⟨h,h,1/((p:ℝ)-1),-(p:ℝ)/((p:ℝ)-1),0,?_,?_,?_⟩
  · intro n
    simp only [factor,mark]
    split <;> ring
  · field_simp; ring
  · rw [abs_of_pos (by positivity),abs_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) t.le),abs_zero]
    field_simp
    linarith

theorem two {p h k : ℕ} (hp : 2 ≤ p) (h1 : h < p) (h2 : k < p) :
    Row p (fun n => factor p (n+h) * factor p (n+k))
      (if h=k then 1/((p:ℝ)-1) else -1/((p:ℝ)-1)^2) := by
  have q : (2:ℝ) ≤ p := by exact_mod_cast hp
  have t : 0 < (p:ℝ)-1 := by linarith
  have a : 0 < (p:ℝ) := by linarith
  by_cases e : h = k
  · subst k
    rw [ite_eq_left rfl]
    refine ⟨h,h,1/((p:ℝ)-1)^2,((p:ℝ)*(p-2))/((p:ℝ)-1)^2,0,?_,?_,?_⟩
    · intro n
      simp only [factor,mark]
      split <;> field_simp <;> ring
    · field_simp; ring
    · have z : (0:ℝ) ≤ p-2 := by linarith
      rw [abs_of_pos (by positivity),abs_of_nonneg (by positivity),abs_zero]
      field_simp
      nlinarith [sq_nonneg ((p:ℝ)-1)]
  · rw [ite_eq_right e]
    refine ⟨h,k,1/((p:ℝ)-1)^2,-(p:ℝ)/((p:ℝ)-1)^2,-(p:ℝ)/((p:ℝ)-1)^2,?_,?_,?_⟩
    · intro n
      have diff (a₁ : p ∣ n+h) (a₂ : p ∣ n+k) : False := by
        have s := (Nat.modEq_zero_iff_dvd.mpr a₁).trans (Nat.modEq_zero_iff_dvd.mpr a₂).symm
        exact e ((Nat.ModEq.add_left_cancel (Nat.ModEq.refl n) s).eq_of_lt_of_lt h1 h2)
      simp only [factor,mark]
      split_ifs with u v v
      · exact (diff u v).elim
      all_goals field_simp; ring
    · field_simp; ring
    · rw [abs_of_pos (by positivity),abs_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))]
      field_simp
      nlinarith [sq_nonneg ((p:ℝ)-2)]

theorem atom {p : ℕ} (a b : Option ℕ) (hp : 2 ≤ p)
    (l : ∀ i, a = some i → i < p) (r : ∀ i, b = some i → i < p) :
    Row p (fun n => val p a n * val p b n) (mean p a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨0,0,1,0,0,by simp [val],by simp [mean],by norm_num⟩
    | some h => simpa [val,mean] using one (h:=h) hp
  | some h =>
    cases b with
    | none => simpa [val,mean] using one (h:=h) hp
    | some k => exact two hp (l _ rfl) (r _ rfl)
#print axioms atom

end
end PrimeWindows.Gap.RootBasis
