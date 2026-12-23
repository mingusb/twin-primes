module
public import GapOneCoordinate
public import GapRenewalBudget

@[expose] public section


/-! Derive a real norm bound for each low threshold from the certificates
for the single-coordinate integrals and the integer columns. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section

open Knots

def Evidence (p : Cubic) (i : ℕ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∃ (v : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (g : ℝ → ℝ), Law v ∧
    Density p v H g (T*cut (i+1)) ∧
    M*T*K ≤ (∫ t in (0:ℝ)..Y, actual p (T*cut (i+1)) t) +
      ∫ t in ((band i).2:ℝ)..Y, g t

theorem root_control {m z : ℕ} {x : ℝ} (nx : 0 ≤ x) (c : x*K ≤ (m:ℝ))
    (ok : checkRoot m z = true) : √(x^33) ≤ (z:ℝ)/10^24 := by
  have t := pow_le_pow_left₀ (mul_nonneg nx (Nat.cast_nonneg K)) c 33
  rw [mul_pow] at t
  unfold checkRoot at ok
  have u : (m:ℝ)^33 ≤ ((z:ℝ)*10^174)^2 := by exact_mod_cast of_decide_eq_true ok
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h := t.trans u
  unfold K at h
  rw [mul_pow] at h
  norm_num at h
  rw [div_pow,le_div_iff₀ (by norm_num)]
  linarith only [h]

theorem extract_at {m z : List ℕ} (hm : m.length = z.length)
    (h : (m.zipWith checkRoot z).all id = true) (i : ℕ) (hi : i < m.length) :
    checkRoot (m[i]?.getD 0) (z[i]?.getD 0) = true := by
  induction m generalizing z i with
  | nil => simp at hi
  | cons a l ih =>
    cases z with
    | nil => simp at hm
    | cons b r =>
      simp only [List.length_cons,Nat.succ.injEq] at hm
      simp only [List.zipWith_cons_cons,List.all_cons,id_eq,Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using ih hm h.2 i (by simpa using hi)

def matchColumn (a : Line) (b : List ℕ) := fitsRoots (limits.map (allowance (poly a))) b

theorem mapped (l : List Line) (b : List (List ℕ)) :
    (l.map (fun a => limits.map (allowance (poly a)))).zipWith fitsRoots b =
      l.zipWith matchColumn b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    cases b with
    | nil => rfl
    | cons u b =>
      simp only [List.map_cons,List.zipWith_cons_cons,ih]
      rfl

theorem assembleMatches (l : List Line) (b st : List (List ℕ))
    (s : l.map (fun a => limits.map (allowance (poly a))) = st)
    (ok : (st.zipWith fitsRoots b).all id = true) :
    (l.zipWith matchColumn b).all id = true := by
  rw [← mapped,s]
  exact ok

theorem matchColumn_all : (lines.zipWith matchColumn upper).all id = true :=
  assembleMatches lines upper steps actualSteps fitsAll

theorem mapped_bound (f : ℕ × ℕ → ℕ) (z : List ℕ) (M : ℝ) (i : ℕ)
    (pos : 0 ≤ M) (good : fitsRoots (limits.map f) z = true)
    (e : M*K ≤ (f (band i):ℝ)) :
    √(M^33) ≤ (z[group i]?.getD 0 : ℕ)/ (10^24:ℝ) := by
  unfold fitsRoots at good
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  have bound : group i < limits.length := by
    rw [show limits.length = 16 from rfl]
    unfold group
    omega
  have z0 := extract_at (m := limits.map f) (z := z)
    (good.1.1.trans good.1.2.symm) good.2 (group i) (by simpa using bound)
  have he : (limits.map f)[group i]?.getD 0 = f (band i) := by
    unfold band
    rw [List.getElem?_map,List.getElem?_eq_getElem bound]
    rfl
  rw [he] at z0
  exact root_control pos e z0

theorem one_bound {a : Line} {z : List ℕ} {M : ℝ} {i : ℕ}
    (h : a ∈ lines) (good : matchColumn a z = true) (hi : i < 107)
    (ev : Evidence (poly a) i M) :
    √(M^33) ≤ (z[group i]?.getD 0 : ℕ)/ (10^24:ℝ) := by
  obtain ⟨pos,v,H,g,hv,d,b⟩ := ev
  exact mapped_bound (allowance (poly a)) z M i pos good (price (valid h) hv hi d b)

#print axioms matchColumn_all
#print axioms one_bound

end
end PrimeWindows.Gap.Renewal
