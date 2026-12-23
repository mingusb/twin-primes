import GapExtract34
import GapSmoothPairs

/-! Difference sets. The external inputs to the applications are the
ordinary 34-shift theorem and, separately, its progression estimate.
Counting via a maximal set follows Ahmad, 2612.03963, Proposition 5. -/
namespace PrimeWindows.Gap.Extract
open Finset
open Classical Progression
noncomputable section

def Meets (E : ℕ → Prop) (S : Finset ℕ) := ∃ i ∈ S, ∃ j ∈ S, i < j ∧ E (j-i)

def Star (E : ℕ → Prop) (r : ℕ) :=
  ∀ S : Finset ℕ, r ≤ S.card → Meets E S

def Tally (E : ℕ → Prop) (b L : ℕ) :=
  ((Ioc b (b+L)).filter E).card

theorem Meets.enlarge {E : ℕ → Prop} {S T : Finset ℕ} (a : Meets E S) (b : S ⊆ T) :
    Meets E T := by
  obtain ⟨i,x,j,y,l,e⟩ := a
  exact ⟨i,b x,j,b y,l,e⟩

theorem transfer {E : ℕ → Prop} (a : ∀ H : Finset ℕ, H.card = 34 → Admissible H → Meets E H) :
    Star E 181 := by
  intro S h
  obtain ⟨H,sub,c,b⟩ := Sites34.select S h
  exact (a H c b).enlarge sub

theorem difference_of_twice {H : Finset ℕ} (h : TwoIn H) : Meets Smooth.Pair H := by
  obtain ⟨m,u⟩ := Smooth.cutoff (range (H.sup id + 1))
  obtain ⟨n,b,i,hi,j,hj,lt,p,q⟩ := h m
  have l : j ≤ H.sup id := le_sup (f := id) hj
  refine ⟨i,hi,j,hj,lt,u (n+i) _ (by omega) (mem_range.mpr (by omega)) p ?_⟩
  rwa [show n+i+(j-i)=n+j by omega]

theorem ordinary (h : DHL 34) : Star Smooth.Pair 181 :=
  transfer fun H c a => difference_of_twice (h H c a)

theorem cover {E : ℕ → Prop} {r : ℕ} (h : Star E (r+1)) :
    ∃ A : Finset ℕ, A.card ≤ r ∧ ∀ x : ℕ, ∃ a ∈ A, a = x ∨ (a < x ∧ E (x-a)) := by
  let Free := fun n => ∃ A : Finset ℕ, A.card = n ∧ ¬Meets E A ∧
    ∀ x ≤ A.sup id, x < A.sup id → ∃ a ∈ A, a = x ∨ (a < x ∧ E (x-a))
  have start : Free 0 := ⟨∅,by simp,by simp [Meets],by simp⟩
  obtain ⟨A,sz,avoid,ok⟩ := Nat.findGreatest_spec (P := Free) (Nat.zero_le r) start
  have top : A.card ≤ r := by
    rw [sz]
    exact Nat.findGreatest_le _
  refine ⟨A,top,?_⟩
  by_contra! fail
  let bad := fun x => ¬∃ a ∈ A, a = x ∨ (a < x ∧ E (x-a))
  have ex : ∃ x, bad x := by simpa [bad] using fail
  let x := Nat.find ex
  have bx : bad x := Nat.find_spec ex
  have lt (a : ℕ) (m : a ∈ A) : a < x := by
    have al : a ≤ A.sup id := le_sup (f := id) m
    by_contra! le
    rcases le.eq_or_lt with q|q
    · exact bx ⟨a,m,Or.inl q.symm⟩
    exact bx (ok x (le.trans al) (q.trans_le al))
  have fresh : x ∉ A := fun j => (lt x j).false
  have avoid' : ¬Meets E (insert x A) := by
    rintro ⟨i,hi,j,hj,b,t⟩
    rcases mem_insert.mp hi with rfl|i'
    · rcases mem_insert.mp hj with e|j'
      · omega
      exact (lt j j').not_ge b.le
    rcases mem_insert.mp hj with rfl|j'
    · exact bx ⟨i,i',Or.inr ⟨b,t⟩⟩
    exact avoid ⟨i,i',j,j',b,t⟩
  have count := card_insert_of_notMem fresh
  have l : A.card+1 ≤ r := by
    by_contra! ng
    exact avoid' (h _ (by omega))
  have more : Free (A.card+1) := by
    refine ⟨insert x A,count,avoid',fun y _ hy => ?_⟩
    have bound : (insert x A).sup id ≤ x := by
      apply Finset.sup_le
      intro a ma
      rcases mem_insert.mp ma with rfl|m
      · exact le_rfl
      exact (lt a m).le
    obtain ⟨a,ha,v⟩ := not_not.mp (Nat.find_min ex (hy.trans_le bound) : ¬bad y)
    exact ⟨a,mem_insert_of_mem ha,v⟩
  have := Nat.le_findGreatest l more
  omega

theorem initial {E : ℕ → Prop} {r : ℕ} (h : Star E (r+1)) (L : ℕ) :
    L+1 ≤ r * (Tally E 0 L + 1) := by
  obtain ⟨A,z,ok⟩ := cover h
  let D := (Ioc 0 (0+L)).filter E
  have sub : range (L+1) ⊆ (A ×ˢ insert 0 D).image (fun u => u.1 + u.2) := by
    intro x hx
    obtain ⟨a,ha,b⟩ := ok x
    rw [mem_range] at hx
    rcases b with c|⟨l,e⟩
    · exact mem_image.mpr ⟨(a,0),mem_product.mpr ⟨ha,mem_insert_self ..⟩,by simpa using c⟩
    exact mem_image.mpr ⟨(a,x-a),mem_product.mpr
      ⟨ha,mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,e⟩)⟩,
      Nat.add_sub_of_le l.le⟩
  have l := (card_le_card sub).trans card_image_le
  rw [card_range,card_product] at l
  exact l.trans (Nat.mul_le_mul z (card_insert_le ..))

theorem uniform {E : ℕ → Prop} {r : ℕ} (h : Star E (r+1)) :
    ∃ D, ∀ b L, L-D ≤ r * Tally E b L := by
  obtain ⟨A,z,ok⟩ := cover h
  let D := A.sup id
  refine ⟨D,fun b L => ?_⟩
  let T := (Ioc b (b+L)).filter E
  have sub : Ioc (b+D) (b+L) ⊆ (A ×ˢ T).image (fun u => u.1 + u.2) := by
    intro x hx
    obtain ⟨a,ha,t⟩ := ok x
    have l : a ≤ D := le_sup (f := id) ha
    obtain ⟨lb,ub⟩ := mem_Ioc.mp hx
    rcases t with e|⟨q,e⟩
    · omega
    exact mem_image.mpr ⟨(a,x-a),mem_product.mpr
      ⟨ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,e⟩⟩,Nat.add_sub_of_le q.le⟩
  have l := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ioc,card_product,Nat.add_sub_add_left] at l
  exact l.trans (Nat.mul_le_mul_right _ z)

theorem lower_count {E : ℕ → Prop} {r : ℕ} (h : Star E (r+1)) (L : ℕ) :
    L/r ≤ Tally E 0 L := by
  have a := initial h L
  by_contra! u
  have d := Nat.mul_le_mul_left r u
  exact (Nat.not_succ_le_self L) (a.trans (d.trans (Nat.mul_div_le L r)))

#print axioms ordinary
#print axioms lower_count
#print axioms uniform

end

end PrimeWindows.Gap.Extract
