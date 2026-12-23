import TwinBins

/-! Logarithmic version of the splitting used by the fourth-prefix
sieve. Each list records actual individual prime exponents. Permutation
ensures that neither splitting nor the fallback drops a factor.
Compare Pascadi (2025), Lemmas 5.6 and 5.7 and Proposition 4.4. -/
namespace PrimeWindows.Split
open List
noncomputable section

/-- Square support at a remaining level. -/
def Fits (s : ℝ) : List ℝ → Prop
  | [] => 0 ≤ s
  | t :: l => 0 ≤ t ∧ 2*t ≤ s ∧ Fits (s-t) l

theorem relax {s t : ℝ} {l : List ℝ} (h : Fits s l) (e : s ≤ t) :
    Fits t l := by
  induction l generalizing s t with
  | nil => exact le_trans (show 0 ≤ s from h) e
  | cons a l ih =>
    rw [Fits] at h ⊢
    exact ⟨h.1,h.2.1.trans e,ih h.2.2 (by linarith only [e])⟩

theorem greedy {s a b : ℝ} {xs : List ℝ} (h : Fits s xs)
    (u : 0 ≤ a) (v : 0 ≤ b) (cap : s ≤ a+b) :
    ∃ p q : List ℝ, xs.Perm (p++q) ∧ p.sum ≤ a ∧ q.sum ≤ b := by
  induction xs generalizing s a b with
  | nil => exact ⟨[],[],.nil,u,v⟩
  | cons x xs ih =>
    obtain ⟨_,sq,f⟩ := (show 0 ≤ x ∧ 2*x ≤ s ∧ Fits (s-x) xs from h)
    by_cases k : x ≤ a
    · obtain ⟨p,q,hp,hq,hr⟩ :=
        ih f (sub_nonneg.mpr k) v (by linarith only [cap])
      exact ⟨x::p,q, hp.cons x, by rw [sum_cons]; linarith only [hq], hr⟩
    · have e : x ≤ b := by linarith only [k,sq,cap]
      obtain ⟨p,q,hp,hq,hr⟩ :=
        ih f u (sub_nonneg.mpr e) (by linarith only [cap])
      exact ⟨p,x::q,(hp.cons x).trans perm_middle.symm,hq,by rw [sum_cons]; linarith only [hr]⟩

/-- System (9) in log coordinates, including a strictly positive margin. -/
def Good (n δ a b c : ℝ) : Prop :=
  a ≤ n-δ ∧ 2*n+b+2*c ≤ 1-δ ∧ 2*n+5*b+2*c ≤ 2-δ

def SplitAt (n δ : ℝ) (xs : List ℝ) : Prop :=
  ∃ a b c : List ℝ, xs.Perm (a++b++c) ∧ Good n δ a.sum b.sum c.sum

theorem split {n δ θ s : ℝ} {xs chosen rest : List ℝ}
    (hδ : 0 < δ) (small : δ ≤ 1/1000) (lo : 2*δ ≤ n) (hi : n ≤ 1/3+δ)
    (start : 1/2 ≤ θ) (endpt : θ ≤ 5/8) (margin : s ≤ θ-2*δ)
    (all : Fits s xs) (which : xs.Perm (chosen++rest))
    (left : 2*θ-1 ≤ chosen.sum) (right : 3*chosen.sum ≤ 2-2*θ)
    (rem : Fits (s-chosen.sum) rest) : SplitAt n δ xs := by
  have bin : 0 ≤ n-δ := by linarith only [lo,hδ]
  by_cases k : n+chosen.sum ≤ θ-δ
  · obtain ⟨a,c,h,u,v⟩ := greedy rem bin
      (show 0 ≤ θ-δ-n-chosen.sum by linarith only [k]) (by linarith only [margin])
    refine ⟨a,chosen,c,?_,u,?_,?_⟩
    · have q := (which.trans (h.append_left chosen))
      rw [← append_assoc] at q
      exact q.trans (perm_append_comm.append_right c)
    · linarith only [v,left,hδ]
    · linarith only [v,right,hδ]
  · obtain ⟨a,b,h,u,v⟩ := greedy all bin
      (show 0 ≤ θ-δ-n by linarith only [start,hi,small]) (by linarith only [margin])
    refine ⟨a,b,[],by simpa only [append_nil] using h,u,?_,?_⟩
    · rw [sum_nil]
      linarith only [v,hi,endpt,small]
    · rw [sum_nil]
      linarith only [k,right,v,hδ]

/-- The logarithmic size inflation after grouping short variables and
moving to dyadic cells still meets (4.15) with ε = δ/100. -/
theorem robust {n δ a b c A B C : ℝ} (p : Good n δ a b c)
    (h : 0 < δ) (x : A ≤ a+δ/300) (y : B ≤ b+δ/300) (z : C ≤ c+δ/300) :
    A ≤ n-δ/100 ∧ 2*n+B+2*C ≤ 1-15*(δ/100) ∧
      2*n+5*B+2*C ≤ 2-40*(δ/100) := by
  obtain ⟨u,v,w⟩ := p
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms greedy
#print axioms split
#print axioms robust
end
end PrimeWindows.Split
