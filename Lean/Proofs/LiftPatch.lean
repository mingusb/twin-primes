module
public import LiftRound

@[expose] public section


namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

def patch (T : ℕ) (s : Finset ℕ) (V N : ℕ → ℕ) (j : ℕ) :=
  if j=0 then T else if j ∈ s then V j else N j

theorem reading_split {s u : Finset ℕ} (v : insert 0 s ⊆ u) (q : 0 ∉ s)
    (T : ℕ) (V N : ℕ → ℕ) (t : ℝ) :
    reading u N t - reading u (patch T s V N) t =
    ((N 0:ℝ)-T) + reading s N t - reading s V t := by
  have m : ∑ j ∈ u \ insert 0 s, (patch T s V N j:ℝ) * t^j =
      ∑ j ∈ u \ insert 0 s, (N j:ℝ) * t^j := by
    refine sum_congr rfl fun j hj => ?_
    have a := (mem_sdiff.mp hj).2
    rw [mem_insert,not_or] at a
    rw [patch,if_neg a.1,if_neg a.2]
  have l : ∑ j ∈ s, (patch T s V N j:ℝ) * t^j = reading s V t := by
    refine sum_congr rfl fun j hj => ?_
    rw [patch,if_neg (by rintro rfl;contradiction),if_pos hj]
  unfold reading
  rw [←sum_sdiff v,←sum_sdiff v (f:=fun j => (patch T s V N j:ℝ) * t^j),
    sum_insert q,sum_insert q,m,l,show patch T s V N 0 = T from if_pos rfl,pow_zero]
  unfold reading
  ring

theorem reading_one (s : Finset ℕ) (N : ℕ → ℕ) : reading s N 1 = ((∑ j ∈ s, N j:ℕ):ℝ) := by
  simp [reading]

theorem adjusted {s : Finset ℕ} {N : ℕ → ℕ} {w : ℕ → ℝ} {D t : ℝ}
    (l : ∑ j ∈ s, w j * t^j = 1) :
    ∑ j ∈ s, ((N j:ℝ)+D*w j)*t^j = D + reading s N t := by
  simp_rw [add_mul,mul_assoc]
  rw [sum_add_distrib,←Finset.mul_sum,l,mul_one,add_comm]
  rfl

theorem perturb {X K n T : ℕ} {s : Finset ℕ} {J : ℕ} {w : ℕ → ℝ}
    (a : 0 < K) (r : 0 < ratioRate X ∧ ratioRate X ≤ 1)
    (f : Transfer X K n s J w ((countAt X 0:ℝ)-T)) :
    ∃ H : ℕ → ℕ, H 0 = T ∧ (∑ j ∈ bins X, H j) = (primes X).card ∧
    (∀ j, 0 < j → (j < K ∨ countAt X j = 0) → H j = countAt X j) ∧
    ∀ i < n, let E := Soft.mass (ratioRate X/2^i) X - reading (bins X) H (ratioRate X/2^i)
             0 ≤ E ∧ E ≤ (n:ℝ)*ratioRate X^K := by
  let N := countAt X
  let D := (N 0:ℝ) - T
  let g j := (N j:ℝ) + D*w j
  let S := insert J s
  have q : J ∉ s := fun m => (f.top J m).false
  have U : (T:ℝ) + ∑ j ∈ S, g j = ((N 0 + ∑ j ∈ S, N j:ℕ):ℝ) := by
    unfold g
    rw [sum_add_distrib,←Finset.mul_sum,f.population,Nat.cast_add,Nat.cast_sum]
    unfold D
    ring
  obtain ⟨V,P,err⟩ := integer_columns q f.funded U
  have L : 0 ∉ S := fun m => (a.trans_le (f.high 0 m)).false
  have M : insert 0 S ⊆ bins X := insert_subset (mem_insert_self _ _) f.occupied
  refine ⟨patch T S V N,if_pos rfl,?_,?_,?_⟩
  · have b := reading_split M L T V N 1
    rw [reading_one,reading_one,reading_one,reading_one] at b
    rw [Nat.cast_add,Nat.cast_sum] at P
    have v : ((∑ j ∈ bins X, patch T S V N j:ℕ):ℝ) = ((∑ j ∈ bins X, N j:ℕ):ℝ) := by
      push_cast at b ⊢
      linarith only [P,b]
    exact (Nat.cast_injective (R:=ℝ) v).trans (bin_count X)
  · intro j u h
    have out : j ∉ S := by
      intro m
      rcases h with b|b
      · exact b.not_ge (f.high _ m)
      have z := f.occupied m
      rcases mem_insert.mp z with k|k
      · omega
      obtain ⟨p,y,e⟩ := mem_image.mp k
      exact (ne_of_gt (card_pos.mpr ⟨p,mem_filter.mpr ⟨y,e⟩⟩ :
        0 < countAt X j)) b
    rw [patch,if_neg u.ne',if_neg out]
  intro i h
  have B := div_le_self r.1.le (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=i))
  have d := rounding_error (K:=K) (t:=ratioRate X/2^i)
    (fun j m => ⟨f.high j (mem_insert_of_mem m),f.top j m⟩)
    (div_nonneg r.1.le (by positivity)) B r.2 (add_left_cancel (U.trans P.symm)) err
  dsimp only at d ⊢
  rw [←bin_reading,reading_split M L]
  rw [f.size,show (∑ j ∈ insert J s, g j * (ratioRate X/2^i)^j) = D +
    reading S N (ratioRate X/2^i) from adjusted (N:=N) (D:=D) (f.preserves i h)] at d
  exact d


end
end GapTwo.Lift
