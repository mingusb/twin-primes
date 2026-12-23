module
public import GapEveryBlock

@[expose] public section


/-! Localize any finite family of difference tests to the very same
relative interval. A larger threshold can be needed for each family. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

def seen (m x D : ℕ) : Finset ℕ :=
  (Icc 156 D).filter fun d => ∃ n, interval m x n ∧ Consecutive n (n+d)

theorem seen_mono (m x : ℕ) : Monotone (seen m x) := by
  intro d e l i h
  obtain ⟨a,w⟩ := mem_filter.mp h
  obtain ⟨b,c⟩ := mem_Icc.mp a
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨b,c.trans l⟩,w⟩

theorem delay {m x n i d : ℕ} (win : interval (2*m) x n)
    (fit : i ≤ d) (late : 2*m*d ≤ x) : interval m x (n+i) := by
  obtain ⟨l,h⟩ := win
  refine ⟨by omega,?_⟩
  rw [show n+i-x = n-x+i by omega,mul_add]
  have a := (Nat.mul_le_mul_left (2*m) fit).trans late
  rw [mul_assoc] at a h
  omega

theorem see_row (src : LocalScores) (no : ¬RecursWithin 154) {m D : ℕ}
    (pos : 0 < m) {r : List ℕ} (valid : Witness D r) :
    ∃ k, ∀ x ≥ k, Explains (seen m x D) r := by
  obtain ⟨H,card,adm,check⟩ := valid
  have fit (h : ℕ) (a : h ∈ H) : h ≤ H.sup id := le_sup (f := id) a
  obtain ⟨b,hb⟩ := separation no
  obtain ⟨k,hk⟩ := tagged_pair src card adm fit (show 0 < 2*m by omega)
  refine ⟨k+b+2*m*H.sup id,fun x hx => ?_⟩
  obtain ⟨n,win,i,mi,j,mj,l,g⟩ := hk x (by omega)
  have w := delay win (fit _ mi) (by omega)
  have late := w.1
  have dist := hb _ _ (by omega) g.2.2.1 g.1 g.2.1
  have low : 156 ≤ j-i := by omega
  obtain ⟨high,mem⟩ := check _ mi _ mj low
  refine ⟨j-i,mem,mem_filter.mpr ⟨mem_Icc.mpr ⟨low,high⟩,n+i,w,?_⟩⟩
  rwa [show n+i+(j-i) = n+j by omega]

theorem see_rows (src : LocalScores) (no : ¬RecursWithin 154) {m D : ℕ}
    (pos : 0 < m) {rows : List (List ℕ)} (cert : ∀ r ∈ rows, Witness D r) :
    ∃ k, ∀ x ≥ k, ∀ r ∈ rows, Explains (seen m x D) r := by
  induction rows with
  | nil => exact ⟨0,by simp⟩
  | cons r rs ih =>
    obtain ⟨a,ha⟩ := see_row src no pos (cert r (by simp))
    obtain ⟨b,hb⟩ := ih (fun t h => cert t (List.mem_cons_of_mem _ h))
    refine ⟨max a b,fun x hx t mt => ?_⟩
    rcases List.mem_cons.mp mt with e|e
    · subst t
      exact ha x (by omega)
    exact hb x (by omega) t e

theorem see_six (src : LocalScores) (no : ¬RecursWithin 154) {m : ℕ}
    (pos : 0 < m) : ∃ k, ∀ x ≥ k, 6 ≤ (seen m x 208).card := by
  obtain ⟨k,hk⟩ := see_rows src no pos sixBy208Valid
  exact ⟨k,fun x h => rulesOut_sound sixBy208Check (hk x h)⟩

#print axioms see_row
#print axioms see_six


end
end PrimeWindows.Gap.Progression
