import GapGuardClear

/-! On a single residue class we can use either the rough-mark
sieve or the previous minimum of the combinatorial and spacing bounds. -/
namespace PrimeWindows.Gap.Flanks
open Guard Finset Classical Bare Progression Bands Benchmark ShiftTransfer ShiftTest SieveKit
noncomputable section

def qstep : ℕ := 14640915779490
def room (x : ℕ) := (x-1)/qstep + 1

theorem qstep_good (p : ℕ) (pr : Nat.Prime p) (hi : 156 < p) : ¬ p ∣ qstep := by
  rw [qstep, ←Right.bigM,JointCRT.modulus]
  have c : p.Coprime (∏ r ∈ Right.mods, r) := Nat.coprime_prod_right_iff.mpr (by
    intro r m
    have l := Right.low r m
    exact (Nat.coprime_primes pr (Right.pr r m)).mpr (by omega))
  exact pr.coprime_iff_not_dvd.mp c

variable {H S : Finset ℕ} {z : Trial H} {Z R M x a : ℕ} {p : Policy} {δ ε : ℝ}

theorem same_class (sub : S ⊆ band x) (modulo : ∀ n ∈ S, n%qstep = a)
    (ne : S.Nonempty) :
    ∃ b f, (∀ i ∈ S, i = b+qstep*f i) ∧ (S.image f) ⊆ range (room x) := by
  let b := S.min' ne
  let f (i : ℕ) := i/qstep - b/qstep
  have low : b ∈ S := min'_mem _ ne
  have split (i : ℕ) (hi : i ∈ S) : i = b+qstep*f i := by
    have h : b ≤ i := min'_le _ _ hi
    have r := Nat.mod_add_div i qstep
    have s := Nat.mod_add_div b qstep
    rw [modulo i hi] at r
    rw [modulo b low] at s
    unfold f
    rw [Nat.mul_sub]
    omega
  refine ⟨b,f,split,?_⟩
  intro y m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  have h := (inside.mp (sub hi)).2
  have t := (inside.mp (sub low)).1
  have k := split i hi
  have bound : f i * qstep ≤ x-1 := by rw [mul_comm]; omega
  exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le
    (by decide : 0 < qstep)).mpr bound))

theorem mark_cap (fit : Fit H) (sub : S ⊆ band x)
    (modulo : ∀ n ∈ S, n%qstep = a) (hz : 1 < Z)
    (cut : Z^280 ≤ M) (ok : ∀ n ∈ S, Clear H Z n) :
    (S.card:ℝ) ≤ cost34 (room x) Z M := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,cost34]; positivity
  obtain ⟨b,f,split,lim⟩ := same_class sub modulo h
  have co (i) (m : i ∈ S.image f) : Clear H Z (b+qstep*i) := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp m
    rw [←split n hn]
    exact ok n hn
  have bound := marked_count fit hz cut qstep_good lim co
  have inj : Set.InjOn f S := by
    intro i hi j hj e
    exact (split i hi).trans ((congrArg (fun n => b+qstep*n) e).trans (split j hj).symm)
  rwa [card_image_of_injOn inj] at bound

theorem joint (r : Measured p δ ε x) (fit : Fit H) (sub : z.s ⊆ band x)
    (modulo : ∀ n ∈ z.s, n%qstep = a) (hz : 1 < Z) (cut : Z^280 ≤ M)
    (large : 3 ≤ x) (v : Table x) (u : Bounds ((primes x).card:ℝ))
    (t : Bounds ((near 1000000 x).card:ℝ)) (wide : 156 ≤ R)
    {B : ℝ} (pos : 0 ≤ B) (cap : ∀ n ∈ starts z Z R, z.ρ n*z.y n^2 ≤ B) :
    charge z Z R ≤ min (paid z)
      (B * min (load t.hi u.hi v.twins.lo x R) (cost34 (room x) Z M)) := by
  have h := combine r sub modulo large v u t wide pos cap
  have s : starts z Z R ⊆ z.s := filter_subset _ _
  have count := mark_cap fit (s.trans sub) (fun n m => modulo n (s m)) hz cut
    (fun _ m => (mem_filter.mp m).2.1)
  have val := price_bad (ρ:=z.ρ) (d:=z.y) cap
  have mark : charge z Z R ≤ B * cost34 (room x) Z M :=
    val.trans (by rw [mul_comm B]; exact mul_le_mul_of_nonneg_right count pos)
  rw [mul_min_of_nonneg _ _ pos,←min_assoc]
  exact le_min h mark

#print axioms mark_cap
#print axioms joint
end
end PrimeWindows.Gap.Flanks
