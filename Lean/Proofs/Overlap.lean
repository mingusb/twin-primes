module
public import GapSelect

@[expose] public section


/-! Weighted simultaneous omissions. Each light incidence can have a
different price. A joint deletion may involve more than two moduli. -/
namespace PrimeWindows.Gap.Extract.Overlap
open Finset

def Safe (k : ℕ) (P S : Finset ℕ) :=
  ∃ H ⊆ S, H.card = k ∧ ∀ p ∈ P, misses H p

theorem test {k m : ℕ} {P : Finset ℕ}
    (cert : ∀ S : Finset ℕ, S.card = m → ¬ Safe k P S → False) : Wins k P m := by
  intro S len
  obtain ⟨T,u,l⟩ := exists_subset_card_eq len
  obtain ⟨H,v,y,z⟩ := of_not_not (cert T l)
  exact ⟨H,v.trans u,y,z⟩

def bit (S : Finset ℕ) (p x : ℕ) : ℕ := if x ∈ light S p then 1 else 0

theorem bit_le (S : Finset ℕ) (p x : ℕ) : bit S p x ≤ 1 := by
  unfold bit
  split <;> decide

theorem funds {k m p n : ℕ} {S P : Finset ℕ} (h : S.card = m)
    (bad : ¬ Safe k P S) (hp : 0 < p) (size : n + m/p ≤ m + 1)
    (win : Wins k (P.erase p) n) :
    mass m p ≤ ∑ x ∈ S, bit S p x := by
  have c : (∑ x ∈ S, bit S p x) = (light S p).card := by
    have s : S.filter (· ∈ light S p) = light S p := by
      ext x
      simp [light]
    simp only [bit, ← sum_filter, s, sum_const, smul_eq_mul, mul_one]
  rw [c, ← h]
  apply light_count S hp
  intro r hr
  by_contra! shrunk
  have eq := card_sdiff_add_card_eq_card (show slice S p r ⊆ S from filter_subset ..)
  rw [h] at shrunk
  obtain ⟨H,u,y,z⟩ := win (S \ slice S p r) (by omega)
  apply bad
  refine ⟨H,u.trans sdiff_subset,y,fun q hq => ?_⟩
  by_cases t : q = p
  · subst q
    refine ⟨r,hr,fun x hx q => ?_⟩
    exact (mem_sdiff.mp (u hx)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (u hx)).1,q⟩)
  exact z q (mem_erase.mpr ⟨t,hq⟩)

theorem forbidden {k m n : ℕ} {S P : Finset ℕ} (h : S.card = m)
    (bad : ¬ Safe k P S) {x : ℕ} (hx : x ∈ S) (J : Finset ℕ)
    (pos : ∀ p ∈ J, 0 < p)
    (size : n + 1 + (∑ p ∈ J, (m / p - 1)) ≤ m)
    (win : Wins k (P \ J) n) :
    (∑ p ∈ J, bit S p x) < J.card := by
  by_contra! many
  have all : ∀ p ∈ J, x ∈ light S p := by
    intro p hp
    by_contra none
    have u := sum_le_sum (s:=J.erase p) (f:=fun q => bit S q x) (g:=fun _ => 1)
      (fun q _ => bit_le S q x)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hp] at u
    have z := add_sum_erase J (fun q => bit S q x) hp
    have v : bit S p x = 0 := by simp [bit,none]
    have := card_pos.mpr (show J.Nonempty from ⟨p,hp⟩)
    omega
  let R := J.biUnion fun p => (slice S p (x%p)).erase x
  have cost : R.card ≤ ∑ p ∈ J, (m/p-1) := by
    refine card_biUnion_le.trans (sum_le_sum fun p hp => ?_)
    have u := (mem_filter.mp (all p hp)).2
    rw [card_erase_of_mem (show x ∈ slice S p (x%p) from mem_filter.mpr ⟨hx,rfl⟩)]
    rw [h] at u
    omega
  let V := S \ insert x R
  have hv : n ≤ V.card := by
    have eq := card_sdiff_add_card_eq_card (inter_subset_left (s₁:=S) (s₂:=insert x R))
    have t : S \ (S ∩ insert x R) = V := by ext; simp [V]
    rw [t] at eq
    have a := card_le_card (inter_subset_right (s₁:=S) (s₂:=insert x R))
    have b := card_insert_le x R
    omega
  obtain ⟨H,u,y,z⟩ := win V hv
  apply bad
  refine ⟨H,u.trans sdiff_subset,y,fun p hp => ?_⟩
  by_cases a : p ∈ J
  · refine ⟨x%p,Nat.mod_lt _ (pos p a),fun b hb e => ?_⟩
    obtain ⟨sb,nb⟩ := mem_sdiff.mp (u hb)
    apply nb
    by_cases en : b = x
    · simp [en]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨p,a,mem_erase.mpr ⟨en,mem_filter.mpr ⟨sb,e⟩⟩⟩)
  exact z p (mem_sdiff.mpr ⟨hp,a⟩)

end PrimeWindows.Gap.Extract.Overlap
