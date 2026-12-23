module
public import Strip.SurvivorCeiling

@[expose] public section


/-! Quantitative obstruction for the actual Rosser certificates in the
Bombieri–Vinogradov range. This does not bound the number of survivors
from above. It bounds what these pointwise minorants can certify. -/
namespace Strip.Survivor.Barrier
open Finset Real Filter Classical Wu2004MeanValue
noncomputable section

theorem interval_primes :
    ∀ᶠ X : ℕ in atTop, ((primes X).card:ℝ) ≤ 1.000005 * ((X:ℝ) / log X) := by
  obtain ⟨M,b⟩ := eventually_atTop.mp (Strip.relative_error (by norm_num : (0:ℝ)<0.000001))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M),
    eventually_ge_atTop 2] with X x h
  have p : (2:ℝ) ≤ X := by exact_mod_cast h
  have u : (X:ℝ) ≤ (↑(2*X:ℕ):ℝ) := by push_cast; linarith
  have d := Strip.difference (by norm_num : (0:ℝ)<0.000001)
    p le_rfl u (by push_cast;ring) (by push_cast;linarith) (b _ x) (b _ (x.trans u))
  have id : ((primes X).card:ℝ) = realPrimeCount (↑(2*X:ℕ)) - realPrimeCount X := by
    rw [realPrimeCount,realPrimeCount,Nat.floor_natCast,Nat.floor_natCast]
    have e := prefix_diff (fun q => if q.Prime then (1:ℝ) else 0)
      (show X ≤ 2*X by omega)
    rw [sum_boole] at e
    exact e
  rw [id]
  exact d.trans_eq (by ring)

theorem main_cap :
    ∀ᶠ X : ℕ in atTop, ∀ D : Finset ℕ → ℝ, (∀ t, D t ≤ (X:ℝ)^(1/2:ℝ)) →
      density X D * (primes X).card ≤ 0.176529 * forecast X := by
  filter_upwards [asymptotic (sub_pos.mpr ceiling_lt),interval_primes,
    eventually_gt_atTop 1] with X m p x
  intro D h
  have c := positive_c₂
  have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have a := m D h
  rw [add_sub_cancel] at a
  have b := (le_div_iff₀ l).mpr a
  refine (mul_le_mul b p (Nat.cast_nonneg _) (by positivity)).trans ?_
  unfold forecast
  field_simp
  nlinarith

theorem powers {X : ℕ} {θ : ℝ} (x : 3^9 ≤ X) (t : 1/3 ≤ θ)
    {q : ℕ} (m : q ∈ small X) : (q:ℝ) ≤ (X:ℝ)^θ := by
  have z : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le z t)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (33:ℕ) ≠ 0)).mp
  rw [←Real.rpow_mul_natCast (by positivity),
    show 1/3 * ((33:ℕ):ℝ) = ((11:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have a := (mem_filter.mp m).2.2
  have d : q^33 ≤ X^11 := by
    calc
      _ = (q^11)^3 := pow_mul q 11 3
      _ ≤ ((2*X+2)^3)^3 := Nat.pow_le_pow_left a _
      _ = (2*X+2)^9 := (pow_mul _ 3 3).symm
      _ ≤ (3*X)^9 := Nat.pow_le_pow_left (by omega) _
      _ = 3^9 * X^9 := mul_pow _ _ _
      _ ≤ X^2 * X^9 := Nat.mul_le_mul_right _ (x.trans (Nat.le_self_pow (by decide) _))
      _ = X^11 := (pow_add X 2 9).symm
  exact_mod_cast d

theorem support {X : ℕ} {D : Finset ℕ → ℝ} {θ : ℝ}
    (x : 3^9 ≤ X) (p : 1/3 ≤ θ) (le : ∀ t, D t ≤ (X:ℝ)^θ)
    {s : Finset ℕ} (m : s ∈ sets X D) : (modulus s:ℝ) ≤ (X:ℝ)^θ := by
  have z : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simpa [modulus] using Real.one_le_rpow z (by linarith : 0 ≤ θ)
  let r := s.min' ne
  have mem : r ∈ s := min'_mem s ne
  have least : ∀ q ∈ s, r ≤ q := fun q hq => min'_le _ _ hq
  by_cases e : Even s.card
  · have test := (mem_filter.mp m).2 r mem
    rw [whole least] at test
    refine le_trans (Nat.cast_le.mpr ?_) ((test e).2.trans (le _))
    exact Nat.le_mul_of_pos_right _ (pow_pos (prime m mem).pos _)
  rcases (s.erase r).eq_empty_or_nonempty with empty | more
  · have eq : s = {r} := by rw [←insert_erase mem,empty]; rfl
    rw [eq,modulus,prod_singleton]
    exact powers x p (part m mem)
  let q := (s.erase r).min' more
  have mq : q ∈ s.erase r := min'_mem _ _
  have test := (mem_filter.mp (erase_valid m least)).2 q mq
  rw [whole (show ∀ p ∈ s.erase r, q ≤ p from fun p hp => min'_le _ _ hp)] at test
  have ev : Even (s.erase r).card := by
    rwa [← not_not (a:=Even _),← Nat.even_add_one,card_erase_add_one mem]
  refine le_trans (Nat.cast_le.mpr ?_) ((test ev).2.trans (le _))
  have eq : modulus (s.erase r) * r = modulus s := prod_erase_mul _ (fun i => i) mem
  rw [←eq]
  exact Nat.mul_le_mul_left _ ((least q (mem_erase.mp mq).2).trans
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _))

theorem signed_close {θ ε : ℝ} (p : 1/3 ≤ θ) (q : θ < 1/2) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : Finset ℕ → ℝ, (∀ t, D t ≤ (X:ℝ)^θ) →
      |(∑ s ∈ sets X D, sign s * classSize X (modulus s)) -
        density X D * (primes X).card| ≤ ε * forecast X := by
  filter_upwards [distribution (by linarith : 0 ≤ θ) q 0 e,eventually_ge_atTop (3^9)]
    with X b x
  rw [pow_zero,one_mul] at b
  intro D h
  have f : (sets X D).filter (fun s => ¬(X:ℝ)^θ < (modulus s:ℝ)) = sets X D :=
    filter_eq_self.mpr (fun s m => (support x p h m).not_gt)
  have a := small_cost (by omega : 8 ≤ X) θ D
  rw [f] at a
  refine le_trans (le_of_eq ?_) (a.trans b)
  congr 1
  rw [density,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro s m
  rw [remainder,product m]
  ring

/-- Even the actual signed sum, including all distribution errors, is
eventually below 0.17653 times the forecast when the stopping levels stay
inside any fixed power below the square root. -/
theorem obstruction {θ : ℝ} (q : θ < 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ D : Finset ℕ → ℝ, (∀ t, D t ≤ (X:ℝ)^θ) →
      ∑ s ∈ sets X D, sign s * classSize X (modulus s) ≤ 0.17653 * forecast X := by
  let t := max (1/3) θ
  have lt : t < 1/2 := max_lt (by norm_num) q
  filter_upwards [main_cap,signed_close (show 1/3 ≤ t from le_max_left _ _) lt
    (by norm_num : (0:ℝ) < 0.000001),eventually_ge_atTop 1] with X a b x
  intro D h
  have xp : (1:ℝ) ≤ X := by exact_mod_cast x
  have m := a D (fun s => (h s).trans (Real.rpow_le_rpow_of_exponent_le xp q.le))
  have e := (abs_le.mp (b D
    (fun s => (h s).trans (Real.rpow_le_rpow_of_exponent_le xp (le_max_right _ _))))).2
  linarith only [m,e]

#print axioms main_cap
#print axioms signed_close
#print axioms obstruction
end
end Strip.Survivor.Barrier
