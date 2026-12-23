module
public import RealCutoff

@[expose] public section


/-! A single composite cannot occupy both positions if the
optional mod-3 screen is enabled. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open ShiftTest ShiftTransfer SieveKit SieveFusion Classical

def paired (X : ℕ) (s : Screen) :=
  recorded X {0,2} (fun _ => s)

def falseStarts (X : ℕ) (s : Screen) :=
  paired X s \ (band X).filter Twins

theorem falseSize {X : ℕ} (hx : 3 ≤ X) (s : Screen) :
    (falseStarts X s).card = pairCount X s - T X := by
  unfold falseStarts pairCount T paired
  apply card_sdiff_of_subset
  intro n h
  obtain ⟨a,p,q⟩ := mem_filter.mp h
  have k := (inside.mp a).1
  refine mem_filter.mpr ⟨a,fun i h => ?_⟩
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact s.safe _ (by omega) p
  · exact s.safe _ (by omega) q

/-- Every survivor is prime-safe, and no survivor can be a multiple of 3. -/
def skipsThree (s : Screen) : Prop :=
  ∀ n : ℕ, 3 < n → s.keep n = true → ¬ 3 ∣ n

def charge (p : ℕ) := if p.Prime then p+2 else p

theorem present {X : ℕ} {s : Screen} {p : ℕ} (h : p ∈ falseStarts X s) :
    X < p ∧ p ≤ 2*X ∧ s.keep p = true ∧ s.keep (p+2) = true ∧ ¬ Twins p := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨u,v⟩ := mem_filter.mp a
  obtain ⟨c,d⟩ := mem_Ioc.mp u
  exact ⟨c,d,v 0 (by simp),v 2 (by simp),fun k => b (mem_filter.mpr ⟨u,k⟩)⟩

theorem charged {X : ℕ} {s : Screen} (hx : 3 ≤ X) :
    Set.MapsTo charge (falseStarts X s : Set ℕ) (errs s (2*X+2)) := by
  intro p hp
  obtain ⟨l,h,a,b,c⟩ := present hp
  unfold charge
  split
  · rename_i pr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,b,fun bad => c ⟨pr,bad⟩⟩
  · rename_i n
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,a,n⟩

theorem unique {X : ℕ} {s : Screen} (hx : 3 ≤ X) (skip : skipsThree s) :
    Set.InjOn charge (falseStarts X s : Set ℕ) := by
  intro p hp q hq e
  have safe (n : ℕ) (a : n ∈ falseStarts X s) : n%3 = 2 := by
    obtain ⟨l,_,b,c,_⟩ := present a
    have := skip n (by omega) b
    have := skip (n+2) (by omega) c
    omega
  have bp := safe p hp
  have bq := safe q hq
  unfold charge at e
  split at e <;> split at e <;> omega

theorem unique_count {X : ℕ} (hx : 3 ≤ X) (s : Screen) (skip : skipsThree s) :
    pairCount X s - T X ≤ (errs s (2*X+2)).card := by
  rw [← falseSize hx]
  exact card_le_card_of_injOn charge (charged hx) (unique hx skip)

theorem sieve_three : skipsThree (divisor 3) := by
  intro n gt h
  simp [divisor] at h
  omega

theorem fermat_three : skipsThree (fermat 3) := by
  intro n gt h dv
  rcases (same_test n 3).mp h with a|a
  · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) gt) a
  · have v := Nat.ModEq.of_dvd dv a
    have k : 3 ∣ 3^(n-1) := dvd_pow_self _ (by omega)
    exact absurd ((Nat.modEq_zero_iff_dvd.mpr k).symm.trans v)
      (by decide : ¬(0:ℕ) ≡ 1 [MOD 3])

theorem joint {s : Screen} (h : skipsThree s) (ls : List Screen) (mem : s ∈ ls) :
    skipsThree (requireAll ls) := by
  intro p n ok
  exact h p n (List.all_eq_true.mp ok s mem)

end
end SingleBase.Pom
