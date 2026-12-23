import GapScale

/-! Follow the first two primes in a tagged interval. This uses the
progression average in Song--Yue 3.1092--93, 3.1115 via LocalScores.
Ahmad 2612.03963 Lemma 6 names the resulting set of gaps P₋. -/
namespace PrimeWindows.Gap.Extract
open Finset
open Classical Progression
noncomputable section

def After (d : ℕ) := ∀ M : ℕ, ∃ a p q : ℕ,
  Consecutive a p ∧ Consecutive p q ∧ M < p-a ∧ q-p = d

theorem After.often {d : ℕ} (z : After d) : OftenGap d := by
  intro B
  obtain ⟨_,p,q,_,g,t,e⟩ := z B
  exact ⟨p,by omega,q,g,e⟩

theorem previous {n p : ℕ} (large : 2 < n) (le : n ≤ p)
    (pr : p.Prime) (empty : ∀ i, n ≤ i → i < p → ¬Nat.Prime i) :
    ∃ a < n, Consecutive a p := by
  have k : Nat.Prime (Nat.findGreatest Nat.Prime (n-1)) :=
    Nat.findGreatest_spec (by omega : 2 ≤ n-1) (by decide : Nat.Prime 2)
  have t := Nat.findGreatest_le (P := Nat.Prime) (n-1)
  refine ⟨_,by omega,k,pr,by omega,fun r l b w => ?_⟩
  by_cases z : r < n
  · exact l.not_ge (Nat.le_findGreatest (by omega : r ≤ n-1) w)
  exact empty r (by omega) b w

theorem first_gap {M n D : ℕ} {H : Finset ℕ}
    (lo : ∀ i ∈ H, M ≤ i) (up : ∀ i ∈ H, i ≤ D)
    (filled : Filled H D n) (big : tagPrime D D < n) (two : 2 < n)
    (many : 1 < (hits H n).card) :
    ∃ i ∈ H, ∃ j ∈ H, i < j ∧ ∃ a, Consecutive a (n+i) ∧
      Consecutive (n+i) (n+j) ∧ M < n+i-a := by
  obtain ⟨u,hu,v,hv,b,p,q⟩ := two_hits many
  have ne : (hits H n).Nonempty := ⟨u,mem_filter.mpr ⟨hu,p⟩⟩
  let i := (hits H n).min' ne
  have mi : i ∈ hits H n := min'_mem _ _
  obtain ⟨m,r⟩ := mem_filter.mp mi
  have s : i ≤ u := min'_le _ _ (mem_filter.mpr ⟨hu,p⟩)
  have high := up v hv
  have low := lo i m
  obtain ⟨a,lt,z⟩ := previous two (by omega : n ≤ n+i) r (by
    intro t g h w
    have f : (n+(t-n)).Prime := by rwa [Nat.add_sub_of_le g]
    have it := filled.inside big (by omega : t-n ≤ D) f
    have l : i ≤ t-n := min'_le _ _ (mem_filter.mpr ⟨it,f⟩)
    omega)
  obtain ⟨y,ub,g⟩ := shorten r q (by omega)
  have l := g.2.2.1
  have e : n+(y-n)=y := by omega
  have inside := filled.inside big (by omega : y-n ≤ D) (by rw [e]; exact g.2.1)
  exact ⟨i,m,y-n,inside,by omega,a,z,by rwa [e],by omega⟩

theorem early (src : LocalScores) {H : Finset ℕ} (card : H.card = 34)
    (adm : Admissible H) (M : ℕ) :
    ∃ i ∈ H, ∃ j ∈ H, i < j ∧ ∃ a p q,
      Consecutive a p ∧ Consecutive p q ∧ M < p-a ∧ q-p = j-i := by
  let S := H.image (fun x => 1*x+M)
  have c : S.card = 34 := by
    rw [show S = H.image (fun x => x+M) by simp [S]]
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),card]
  have ad : Admissible S := affine (fun p hp => Or.inr (adm p hp))
  have lo : ∀ i ∈ S, M ≤ i := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    omega
  have up : ∀ i ∈ S, i ≤ S.sup id := fun _ t => le_sup (f := id) t
  obtain ⟨k,hk⟩ := select_filled src c ad up (by decide : 0 < 1)
  obtain ⟨n,win,f,b,l⟩ := hk (k+2) (by omega)
  have w := win.1
  obtain ⟨i,mi,j,mj,u,a,t,v,z⟩ := first_gap lo up f b (by omega) l
  obtain ⟨x,hx,rfl⟩ := mem_image.mp mi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp mj
  exact ⟨x,hx,y,hy,by omega,a,_,_,t,v,z,by omega⟩

theorem deadline (s : Finset ℕ) :
    ∃ M, ∀ a p q, Consecutive a p → Consecutive p q → M < p-a → q-p ∈ s → After (q-p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert d s _ ih =>
    obtain ⟨m,u⟩ := ih
    by_cases e : After d
    · refine ⟨m,fun a p q z g l v => ?_⟩
      rcases mem_insert.mp v with h|h
      · exact h.symm ▸ e
      exact u a p q z g l h
    unfold After at e
    push Not at e
    obtain ⟨b,hb⟩ := e
    refine ⟨m+b,fun a p q z g l v => ?_⟩
    rcases mem_insert.mp v with h|h
    · exact (hb a p q z g (by omega) h).elim
    exact u a p q z g (by omega) h

theorem after_capture (src : LocalScores) : Captures After := by
  intro H card adm
  obtain ⟨M,hM⟩ := deadline (range (H.sup id + 1))
  obtain ⟨i,hi,j,hj,b,a,p,q,t,v,l,e⟩ := early src card adm M
  have up : j ≤ H.sup id := le_sup (f := id) hj
  exact ⟨i,hi,j,hj,b,e ▸ hM a p q t v l (mem_range.mpr (by omega))⟩

theorem after_count (src : LocalScores) :
    (∃ D, ∀ b L, L-D ≤ 180 * Tally After b L) ∧
    (∃ D, ∀ b L, L-D ≤ 90 * Tally (fun d => After (2*d)) b L) ∧
    (∃ D, ∀ b L, L-D ≤ 60 * Tally (fun d => After (6*d)) b L) := by
  have c := after_capture src
  exact ⟨uniform (transfer c), uniform (even c), uniform (six c)⟩

#print axioms after_capture
#print axioms after_count

end

end PrimeWindows.Gap.Extract
