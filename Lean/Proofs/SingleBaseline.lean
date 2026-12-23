module
public import SingleMinimum
public import Selection

@[expose] public section


namespace PrimeWindows.Gap.Extract.Single

theorem mask_perm {l t : List ℕ} (h : l.Perm t) : mask l = mask t := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [mask,ih]
  | swap x y l =>
    simp only [mask,add]
    rw [Nat.or_assoc,Nat.or_assoc,Nat.or_comm (1 <<< x) (1 <<< y)]
  | trans _ _ a b => exact a.trans b

theorem positive (l : List ℕ) : 1 ≤ threshold l := by
  induction l with
  | nil => decide
  | cons a l ih => rw [threshold,step]; exact ih.trans (Nat.le_add_right ..)

theorem inverse (n p k : ℕ) (p1 : 1 < p) (k1 : 1 ≤ k) :
    k ≤ n-n/p ↔ k + (k-1)/(p-1) ≤ n := by
  by_cases h : k ≤ n
  · have A := Nat.div_lt_iff_lt_mul (x:=n) (y:=n-k+1) (by omega : 0 < p)
    have B := Nat.div_lt_iff_lt_mul (x:=k-1) (y:=n-k+1) (by omega : 0 < p-1)
    rw [Nat.mul_sub,Nat.mul_one] at B
    have E : n-k+1 ≤ (n-k+1)*p := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have q := Nat.sub_le n (n/p)
    have r := Nat.le_add_right k ((k-1)/(p-1))
    omega

def left : List ℕ → ℕ → ℕ
  | [], n => n
  | i::l,n => left l (n-n/modulus i)

theorem exact_limit (n : ℕ) (l : List ℕ) (h : ∀ i ∈ l, i < 11) :
    34 ≤ left l n ↔ threshold l ≤ n := by
  induction l generalizing n with
  | nil => rfl
  | cons i l ih =>
    have prime : 1 < modulus i := (by decide : ∀ j ∈ List.range 11, 1 < modulus j)
      i (List.mem_range.mpr (h i (List.mem_cons_self ..)))
    rw [left,ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)),threshold,step]
    exact inverse n _ _ prime (positive l)

theorem any_order (l : List ℕ) (eq : l.Perm (List.range 11)) {n : ℕ} (h : 34 ≤ left l n) :
    187 ≤ n := by
  have v : ∀ i ∈ l, i < 11 := fun i a => List.mem_range.mp (eq.mem_iff.mp a)
  exact (minimum.1 l v ((mask_perm eq).trans (by decide))).trans ((exact_limit n l v).mp h)

theorem same_size :
    (∀ l : List ℕ, l.Perm (List.range 11) → left l 186 < 34) ∧
    (∃ l : List ℕ, l.Perm (List.range 11) ∧ 34 ≤ left l 187) ∧
    (∀ S : Finset ℕ, 181 ≤ S.card → ∃ H ⊆ S, H.card = 34 ∧ Admissible H) := by
  refine ⟨fun l h => lt_of_not_ge (fun fail => ?_),
    ⟨[0, 1, 2, 5, 6, 9, 8, 10, 4, 3, 7],by decide +kernel⟩,Sites34.select⟩
  exact (by decide : ¬187 ≤ (186:ℕ)) (any_order l h fail)


end PrimeWindows.Gap.Extract.Single
