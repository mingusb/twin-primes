import Strip.SurvivorMain

/-! A second-position cube condition sharply restricts the large
moduli: d³ ≤ z D² whenever two or three primes occur. Beyond that
range the signed remainder only sees products of at least four primes.
The final cube condition also forces a small last prime factor. -/
namespace Strip.Survivor.Ordinary
open Finset Real Filter Classical
open scoped Topology
noncomputable section

variable {α θ : ℝ} {X q : ℕ} {s : Finset ℕ}

theorem pair (m : s ∈ sets X (power X α)) (c : s.card = 2)
    (hq : q ∈ s) (least : ∀ r ∈ s, q ≤ r) :
    (((modulus s * q:ℕ):ℝ))^3 ≤ endpoint X * ((X:ℝ)^α)^2 := by
  have t := (mem_filter.mp m).2 q hq
  rw [whole least,c] at t
  have b : ((modulus s*q^2:ℕ):ℝ) ≤ (X:ℝ)^α := (t (by decide)).2
  have k := card_erase_add_one hq
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (s.erase q).card = 1 by omega)
  have mp : p ∈ s := (mem_erase.mp (show p ∈ s.erase q by simp [hp])).2
  have u := part m mp
  rw [small_eq,Barrier.head_iff (by unfold endpoint; positivity)] at u
  have h : modulus (s.erase q) * q = modulus s := prod_erase_mul s (fun i => i) hq
  rw [hp,modulus,prod_singleton] at h
  refine (le_of_eq ?_).trans (mul_le_mul u.2.1 (pow_le_pow_left₀ (by positivity) b 2)
    (by positivity) (by unfold endpoint; positivity))
  rw [←h]
  push_cast
  ring

theorem short (m : s ∈ sets X (power X α)) (c : 2 ≤ s.card) (d : s.card ≤ 3) :
    (modulus s:ℝ)^3 ≤ endpoint X * ((X:ℝ)^α)^2 := by
  have ne := card_pos.mp (by omega : 0 < s.card)
  let r := s.min' ne
  have mem : r ∈ s := min'_mem s ne
  have least : ∀ q ∈ s, r ≤ q := fun q hq => min'_le _ _ hq
  by_cases two : s.card = 2
  · apply le_trans _ (pair m two mem least)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (prime m mem).pos)
  have k := card_erase_add_one mem
  have size : (s.erase r).card = 2 := by omega
  have more := card_pos.mp (by omega : 0 < (s.erase r).card)
  let q := (s.erase r).min' more
  have mq : q ∈ s.erase r := min'_mem _ _
  apply le_trans _ (pair (erase_valid m least) size mq
    (fun p hp => min'_le _ _ hp))
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  have eq : modulus (s.erase r) * r = modulus s := prod_erase_mul _ (fun i => i) mem
  rw [←eq]
  exact Nat.mul_le_mul_left _ (least q (mem_erase.mp mq).2)

theorem depth (a : 1/3 ≤ θ) (b : 3/11 + 2*α < 3*θ) :
    ∀ᶠ X : ℕ in atTop, ∀ s ∈ large X θ (power X α), 4 ≤ s.card := by
  filter_upwards [eventually_ge_atTop (3^9),endpoint_ratio.eventually
    (gt_mem_nhds (by linarith : 3/11 < 3*θ - 2*α))] with X x r
  intro s m
  obtain ⟨h,t⟩ := mem_filter.mp m
  have u : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have y : 0 < (X:ℝ) := by linarith
  have g := Real.log_pos (by exact_mod_cast (show 1 < X by omega) : 1 < (X:ℝ))
  have e : endpoint X ≤ (X:ℝ)^(3*θ - 2*α) := by
    apply (Real.log_le_log_iff (by unfold endpoint; positivity) (by positivity)).mp
    rw [Real.log_rpow y]
    exact (div_le_iff₀ g).mp r.le
  by_contra! c
  by_cases d : 2 ≤ s.card
  · have w := (short h d (by omega)).trans
      (mul_le_mul_of_nonneg_right e (sq_nonneg _))
    rw [←Real.rpow_mul_natCast y.le,←Real.rpow_add y] at w
    have k := pow_lt_pow_left₀ t (by positivity) (by decide : (3:ℕ) ≠ 0)
    rw [←Real.rpow_mul_natCast y.le] at k
    exact k.not_ge (w.trans_eq (congrArg (fun a : ℝ => (X:ℝ)^a) (by push_cast; ring)))
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp only [modulus,prod_empty,Nat.cast_one] at t
    exact t.not_ge (Real.one_le_rpow u (by linarith))
  have := card_pos.mpr ne
  obtain ⟨p,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
  rw [modulus,prod_singleton] at t
  exact t.not_ge (Barrier.powers x a (part h (mem_singleton_self _)))

theorem terminal (m : s ∈ sets X (power X α)) (c : 2 ≤ s.card)
    (hq : q ∈ s) (least : ∀ r ∈ s, q ≤ r) :
    ((modulus s * q:ℕ):ℝ) ≤ (X:ℝ)^α ∧
    (Even s.card → ((modulus s * q^2:ℕ):ℝ) ≤ (X:ℝ)^α) := by
  have second : Even s.card → ((modulus s*q^2:ℕ):ℝ) ≤ (X:ℝ)^α := by
    have t := (mem_filter.mp m).2 q hq
    rw [whole least] at t
    exact fun ev => (t ev).2
  refine ⟨?_,second⟩
  by_cases ev : Even s.card
  · exact (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))).trans
      (second ev)
  have k := card_erase_add_one hq
  have more := card_pos.mp (by omega : 0 < (s.erase q).card)
  let r := (s.erase q).min' more
  have mr : r ∈ s.erase q := min'_mem _ _
  have t := (mem_filter.mp (erase_valid m least)).2 r mr
  rw [whole (show ∀ p ∈ s.erase q, r ≤ p from fun p hp => min'_le _ _ hp)] at t
  have e : Even (s.erase q).card := by
    rwa [← not_not (a:=Even _),← Nat.even_add_one,k]
  refine le_trans (Nat.cast_le.mpr ?_) (t e).2
  have eq : modulus (s.erase q) * q = modulus s := prod_erase_mul _ (fun i => i) hq
  rw [←eq,mul_assoc,←sq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (least r (mem_erase.mp mr).2) _)

#print axioms depth
#print axioms terminal
end
end Strip.Survivor.Ordinary
