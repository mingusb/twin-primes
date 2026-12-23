import NextPattern

namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Next
variable {A B D S : Finset ℕ} {L N : ℕ}

/-- A catalog can grow only after a proof for the new difference.
The rule does not require proofs for all the other candidate patterns. -/
def Sound (E : ℕ → Prop) (D : Finset ℕ) :=
  ∀ d ∈ D, d ∈ Ioc 0 1000000 ∧ E d

theorem accept {H : Finset ℕ} {E : ℕ → Prop} (s : Sound E D)
    (h : Fresh D 1000000 H) (u : Meets E H) :
    ∃ d, d ∉ D ∧ Sound E (insert d D) ∧ (insert d D).card = D.card + 1 := by
  obtain ⟨i,m,j,l,r,c⟩ := u
  have z : j-i ∉ D := fun b => h.2.2.2 ⟨i,m,j,l,r,b⟩
  refine ⟨j-i,z,?_,card_insert_of_notMem z⟩
  intro t ht
  rcases mem_insert.mp ht with rfl | v
  · have p := (mem_Icc.mp (h.1 l)).2
    exact ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,c⟩
  exact s t v

/-- At each step only the pattern actually returned has to be evaluated.
The pattern can depend on every preceding answer. -/
def question (S : Finset ℕ) (s : S.card < 5596) := Classical.choose (million S s)

theorem fresh_question (s : S.card < 5596) :
    Fresh S 1000000 (question S s) := Classical.choose_spec (million S s)

def OnSelected (E : ℕ → Prop) :=
  ∀ S : Finset ℕ, Sound E S → ∀ s : S.card < 5596, Meets E (question S s)

inductive Trace (E : ℕ → Prop) : ℕ → Finset ℕ → Prop
  | start : Trace E 0 ∅
  | step {n : ℕ} {S : Finset ℕ} (h : Trace E n S) (s : S.card < 5596)
    {i j : ℕ} (a : i ∈ question S s) (b : j ∈ question S s) (l : i < j)
    (p : E (j-i)) : Trace E (n+1) (insert (j-i) S)

theorem verified {E : ℕ → Prop} {n : ℕ} (p : Trace E n D) :
    Sound E D ∧ D.card = n := by
  induction p with
  | start => exact ⟨by simp [Sound],by simp⟩
  | @step n S h k i j a b l f ih =>
    have q := fresh_question k
    have r : j-i ∉ S := fun w => q.2.2.2 ⟨i,a,j,b,l,w⟩
    refine ⟨?_,by rw [card_insert_of_notMem r,ih.2]⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | u
    · have g := (mem_Icc.mp (q.1 b)).2
      exact ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,f⟩
    exact ih.1 t u

theorem progress {E : ℕ → Prop} (a : OnSelected E) (n : ℕ) (m : n ≤ 5596) :
    ∃ S, Trace E n S := by
  induction n with
  | zero => exact ⟨∅,.start⟩
  | succ n h =>
    obtain ⟨S,c⟩ := h (by omega)
    obtain ⟨s,e⟩ := verified c
    have q : S.card < 5596 := by omega
    obtain ⟨i,t,j,u,v,r⟩ := a S s q
    exact ⟨_,.step c q t u v r⟩

theorem at_goal {E : ℕ → Prop} (a : OnSelected E) :
    5596 ≤ Tally E 0 1000000 := by
  obtain ⟨S,t⟩ := progress a 5596 le_rfl
  obtain ⟨v,c⟩ := verified t
  rw [← c]
  unfold Tally
  exact card_le_card fun i m => mem_filter.mpr (by simpa using v i m)

theorem obstruction {E : ℕ → Prop} (a : Tally E 0 1000000 < 5596) :
    ∃ H, Fresh (∅ : Finset ℕ) 1000000 H ∧ ¬Meets E H := by
  by_contra! u
  apply Nat.not_le_of_lt a
  apply at_goal
  intro S _ s
  obtain ⟨sub,n,t,_⟩ := fresh_question s
  exact u _ ⟨sub,n,t,by simp [Meets]⟩

#print axioms at_goal
#print axioms obstruction

end Next

end
end PrimeWindows.Gap.Extract.Modular
