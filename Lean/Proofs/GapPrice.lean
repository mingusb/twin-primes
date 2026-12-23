module
public import Gap156
public import FactExact
public import SieveWeights

@[expose] public section


/-! A quantitative adapter for the 34-shift score in Song and Yue,
Hexagon 2612.03065v1, Lemma 3.1115. The only loss in passing to 154
is the weight of *consecutive* endpoints. The interval, weights and
normalization must agree on both sides of every comparison. -/
namespace PrimeWindows.Gap
open Finset Classical ShiftTest.Facts
noncomputable section

def positions (n : ℕ) := h34.filter fun i => Nat.Prime (n+i)
def byTests (bs : List ℕ) (n : ℕ) := h34.filter fun i => keep bs (n+i)
def score (s : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ s, w n * ((positions n).card:ℝ)
def toll (n : ℕ) : ℝ := if Consecutive n (n+156) then 1 else 0
def charge (s : Finset ℕ) (w : ℕ → ℝ) := ∑ n ∈ s, w n * toll n

theorem lookup {s : Finset ℕ} (w : ℕ → ℝ) {bs : List ℕ} {X : ℕ}
    (cover : largeEnough X bs) (withinRange : ∀ n ∈ s, 1 < n ∧ n+156 ≤ 2*X+2) :
    (∑ n ∈ s, w n * ((byTests bs n).card:ℝ)) = score s w := by
  apply sum_congr rfl
  intro n hn
  obtain ⟨a,b⟩ := withinRange n hn
  have eq : byTests bs n = positions n := by
    ext i
    simp only [byTests,positions,mem_filter]
    apply and_congr_right
    intro hi
    have := data34.2.2.2.1 i hi
    exact exact_test cover (by omega) (by omega)
  rw [eq]

def Close (k : ℕ) := ∃ p > k, ∃ q, Consecutive p q ∧ q-p ≤ 154

theorem apart {k p q : ℕ} (bad : ¬Close k) (above : k < p) (a : p.Prime)
    (b : q.Prime) (lt : p < q) : 154 < q-p := by
  obtain ⟨t,le,c⟩ := shorten a b lt
  by_contra! small
  exact bad ⟨p,above,t,c,by omega⟩

theorem local_cost {n k : ℕ} (large : k < n) (bad : ¬Close k) :
    ((positions n).card:ℝ) ≤ 1+toll n := by
  have pair : ∀ a ∈ positions n, ∀ b ∈ positions n, a < b → a = 0 ∧ b = 156 := by
    intro a ha b hb lt
    obtain ⟨i,p⟩ := mem_filter.mp ha
    obtain ⟨j,q⟩ := mem_filter.mp hb
    have g := apart bad (by omega : k < n+a) p q (by omega)
    exact data34.2.2.2.2 a i b j (by omega)
  by_cases one : (positions n).card ≤ 1
  · have h : ((positions n).card:ℝ) ≤ 1 := by exact_mod_cast one
    unfold toll
    split <;> linarith
  have two : ∃ a ∈ positions n, ∃ b ∈ positions n, a < b := by
    by_contra! miss
    apply one
    apply card_le_one.mpr
    intro a ha b hb
    exact le_antisymm (miss b hb a ha) (miss a ha b hb)
  obtain ⟨a,ha,b,hb,lt⟩ := two
  obtain ⟨rfl,rfl⟩ := pair a ha b hb lt
  have pn : Nat.Prime n := by simpa using (mem_filter.mp ha).2
  have qn : Nat.Prime (n+156) := (mem_filter.mp hb).2
  have yes : Consecutive n (n+156) := by
    refine ⟨pn,qn,by omega,?_⟩
    intro r l u pr
    have := apart bad large pn pr l
    have := apart bad (by omega : k < r) pr qn u
    omega
  have sub : positions n ⊆ ({0,156} : Finset ℕ) := by
    intro i hi
    by_cases z : i = 0
    · simp [z]
    have := (pair 0 ha i hi (Nat.pos_of_ne_zero z)).2
    simp [this]
  have sz := (card_le_card sub).trans (show ({0,156} : Finset ℕ).card ≤ 2 by decide)
  rw [toll,ite_eq_left yes,show (1:ℝ)+1=2 by norm_num]
  exact_mod_cast sz

theorem passes154 {k : ℕ} {s : Finset ℕ} {w : ℕ → ℝ}
    (above : ∀ n ∈ s, k < n) (pos : ∀ n ∈ s, 0 ≤ w n)
    (gain : (∑ n ∈ s, w n) + charge s w < score s w) : Close k := by
  by_contra bad
  apply gain.not_ge
  unfold score charge
  rw [← sum_add_distrib]
  exact sum_le_sum fun n hn => (mul_le_mul_of_nonneg_left
    (local_cost (above n hn) bad) (pos n hn)).trans_eq (by ring)

def Supports (k : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ n ∈ s, k < n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧
  (1.000006605:ℝ) * (∑ n ∈ s, w n) < score s w

theorem gap154 (budget : ∀ k : ℕ, ∃ s w, Supports k s w ∧
    charge s w ≤ 0.000006605 * (∑ n ∈ s, w n)) : RecursWithin 154 := by
  intro k
  obtain ⟨s,w,⟨hs,hw,score1⟩,cap⟩ := budget k
  exact passes154 hs hw (by linarith only [cap,score1])

#print axioms lookup
#print axioms local_cost
#print axioms passes154
#print axioms gap154
end
end PrimeWindows.Gap
