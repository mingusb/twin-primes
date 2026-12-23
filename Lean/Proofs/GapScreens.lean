module
public import GapSigned
public import ShiftTransfer

@[expose] public section


/-! Any list of prime-preserving tests supplies both a cap on endpoint
weight and a credit for empty translates. The inequalities hold term
by term for the actual weights. No independence model is used. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer Classical
noncomputable section

def allowed (rs : List Screen) (n : ℕ) : Prop := ∀ t ∈ rs, t.keep n = true
def bothEnds (rs : List Screen) (n : ℕ) : Prop := allowed rs n ∧ allowed rs (n+156)
def noneLeft (rs : List Screen) (n : ℕ) : Prop := ∀ i ∈ h34, ¬allowed rs (n+i)

def endpointCap (s : Finset ℕ) (b : ℕ → ℝ) (rs : List Screen) : ℝ :=
  ∑ n ∈ s, if bothEnds rs n then max 0 (b n) else 0
def emptyFloor (s : Finset ℕ) (w : ℕ → ℝ) (rs : List Screen) : ℝ :=
  ∑ n ∈ s, if noneLeft rs n then w n else 0

theorem survives (rs : List Screen) {n : ℕ} (large : 3 < n) (h : n.Prime) :
    allowed rs n := fun t _ => t.safe n large h

theorem screen_upper {s : Finset ℕ} {b : ℕ → ℝ} (rs : List Screen)
    (large : ∀ n ∈ s, 3 < n) : charge s b ≤ endpointCap s b rs := by
  apply sum_le_sum
  intro n hn
  have hl := large n hn
  by_cases a : Consecutive n (n+156)
  · have m : bothEnds rs n := ⟨survives rs hl a.1,survives rs (by omega) a.2.1⟩
    simp [toll,a,m]
  · simp only [toll,ite_eq_right a,mul_zero]
    split <;> simp

theorem screen_lower {s : Finset ℕ} {w : ℕ → ℝ} (rs : List Screen)
    (large : ∀ n ∈ s, 3 < n) (pos : ∀ n ∈ s, 0 ≤ w n) :
    emptyFloor s w rs ≤ credit s w := by
  apply sum_le_sum
  intro n hn
  by_cases a : noneLeft rs n
  · have e : positions n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i h
      obtain ⟨u,p⟩ := mem_filter.mp h
      have hl := large n hn
      exact a i u (survives rs (by omega) p)
    simp [a,blank,e]
  · rw [ite_eq_right a]
    apply mul_nonneg (pos n hn)
    unfold blank
    split <;> norm_num

theorem extend_screens {s : Finset ℕ} {w b : ℕ → ℝ} (rs more : List Screen)
    (pos : ∀ n ∈ s, 0 ≤ w n) :
    endpointCap s b (rs++more) - emptyFloor s w (rs++more) ≤
      endpointCap s b rs - emptyFloor s w rs := by
  have mono : ∀ n, allowed (rs++more) n → allowed rs n :=
    fun _ h t ht => h t (List.mem_append_left more ht)
  apply sub_le_sub
  · apply sum_le_sum
    intro n _
    have h : bothEnds (rs++more) n → bothEnds rs n := fun a => ⟨mono _ a.1,mono _ a.2⟩
    by_cases e : bothEnds (rs++more) n
    · simp [e,h e]
    · rw [ite_eq_right e]; split <;> simp
  · apply sum_le_sum
    intro n hn
    have h : noneLeft rs n → noneLeft (rs++more) n :=
      fun a i hi t => a i hi (mono _ t)
    by_cases e : noneLeft rs n
    · simp [e,h e]
    · rw [ite_eq_right e]; split <;> first | exact pos n hn | exact le_rfl

theorem screened_gain {k : ℕ} {s : Finset ℕ} {w t b : ℕ → ℝ}
    (rs : List Screen) (above : ∀ n ∈ s, k < n) (large : ∀ n ∈ s, 3 < n)
    (pos : ∀ n ∈ s, 0 ≤ w n) (minor : ∀ n ∈ s, t n ≤ w n)
    (price : ∀ n ∈ s, 2*t n-w n ≤ b n)
    (gain : endpointCap s b rs-emptyFloor s w rs < score s t - ∑ n ∈ s, w n) :
    Close k := by
  apply signed_gain above pos minor price
  linarith only [gain,screen_upper (b:=b) rs large,screen_lower rs large pos]

#print axioms screen_upper
#print axioms screen_lower
#print axioms extend_screens
#print axioms screened_gain
end
end PrimeWindows.Gap
