import BrunGrid

/-! Adding a certified line can only move the left endpoint of the
allowed mean interval to the right and the right endpoint to the left.
The rounded lower and upper prices improve in opposite directions. -/
namespace PrimeWindows.Brun
open Finset

theorem zero_inset (hs : List Line) : best hs 0 = 0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change max (inset h 0) (best hs 0) = 0
    simp [ih,inset]

theorem room {q : Row} (h : Accurate q) (ks : List ℕ) :
    q.start + 2*radial ks q.count ≤ q.stop := by
  obtain ⟨lo,hi,k⟩ := h
  have e := location (b:=q.stop) ks lo
  unfold Enclosed at e
  rw [←k] at e
  by_cases n : q.count = 0
  · simp only [n,radial,zero_inset,mul_zero,add_zero,hi]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero n)
  linarith only [e.1,e.2]

theorem move {a b i j t : ℕ} (ha : 0 < a) (inc : i ≤ j) (space : a+2*j ≤ b) :
    let r := anchor a b i t
    let s := anchor a b j t
    r = s ∨ (t ≤ r ∧ r ≤ s) ∨ (s ≤ r ∧ r ≤ t) := by
  simp only [anchor]
  split <;> split <;> omega

theorem floor_mono {x y r s : ℕ} (hr : 0 < r) (hs : 0 < s) (k : x*s ≤ y*r) :
    x/r ≤ y/s := by
  rw [Nat.le_div_iff_mul_le hs]
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self x r)).trans k

theorem charge_mono {a b i j t : ℕ} (ha : 0 < a)
    (inc : i ≤ j) (space : a+2*j ≤ b) (n : ℕ) :
    charge t a b n i ≤ charge t a b n j := by
  let r := anchor a b i t
  let s := anchor a b j t
  have c : (r^2+t^2)*s ≤ (s^2+t^2)*r := by
    rcases move (t:=t) ha inc space with e|⟨l,h⟩|⟨l,h⟩
    · change r = s at e
      rw [e]
    · change t ≤ r at l
      change r ≤ s at h
      have w : t*t ≤ r*s := Nat.mul_le_mul l (l.trans h)
      linarith only [Nat.mul_le_mul_right (s-r) w,congrArg (· * (r*s)) (Nat.sub_add_cancel h),
        congrArg (· * (t*t)) (Nat.sub_add_cancel h)]
    · change s ≤ r at l
      change r ≤ t at h
      have w : r*s ≤ t*t := Nat.mul_le_mul h (l.trans h)
      linarith only [Nat.mul_le_mul_right (r-s) w,congrArg (· * (r*s)) (Nat.sub_add_cancel l),
        congrArg (· * (t*t)) (Nat.sub_add_cancel l)]
  apply floor_mono (anchor_pos ha _ _ _) (anchor_pos ha _ _ _)
  rw [mul_assoc (2*K*n),mul_assoc (2*K*n)]
  exact Nat.mul_le_mul_left _ c

theorem overcharge_mono {a b i j t : ℕ} (ha : 1 < a)
    (inc : i ≤ j) (space : a+2*j ≤ b) (n : ℕ) :
    overcharge t a b n j ≤ overcharge t a b n i := by
  unfold overcharge
  dsimp only
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  let r := far a b i t
  let s := far a b j t
  let d := divisor a b
  have h : s ≤ b ∧ r ≤ b := by unfold r s far; split <;> omega
  have g (v : ℕ) (l : v ≤ b) : (a+b-1-v)*t^2 + v*t^2 = (a+b-1)*t^2 :=
    by rw [←add_mul,Nat.sub_add_cancel (by omega)]
  have k : s*d + r*t^2 ≤ r*d + s*t^2 := by
    by_cases e : d ≤ t^2
    · have w : r ≤ s := by unfold r s far; rw [ite_eq_left e,ite_eq_left e]; omega
      linarith only [Nat.mul_le_mul_right (s-r) e,congrArg (· * d) (Nat.sub_add_cancel w),
        congrArg (· * (t^2)) (Nat.sub_add_cancel w)]
    · have w : s ≤ r := by unfold r s far; rw [ite_eq_right e,ite_eq_right e]; omega
      linarith only [Nat.mul_le_mul_right (r-s) (le_of_not_ge e),
        congrArg (· * d) (Nat.sub_add_cancel w),congrArg (· * (t^2)) (Nat.sub_add_cancel w)]
  change (a+b-1-s)*t^2 + s*d ≤ (a+b-1-r)*t^2 + r*d
  linarith only [g s h.1,g r h.2,k]

theorem prices {qs : List Row} {a b : ℕ} (c : Covers a b qs)
    {ks rs : List ℕ} (incl : ∀ k ∈ ks, k ∈ rs) (u v : ℕ) :
    score ks u qs ≤ score rs u qs ∧ upper rs v qs ≤ upper ks v qs := by
  induction qs generalizing a with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons q qs ih =>
    obtain ⟨_,good,rest⟩ := (show q.start=a ∧ Accurate q ∧ Covers q.stop b qs from c)
    have e : radial ks q.count ≤ radial rs q.count := by
      apply improves
      intro z h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem (incl k hk)
    have big := good.1
    have sub : 1 < q.start := by omega
    have h := room good rs
    obtain ⟨l,r⟩ := ih rest
    exact ⟨Nat.add_le_add (charge_mono (by omega) e h _) l,
      Nat.add_le_add (overcharge_mono sub e h _) r⟩

#print axioms prices

end PrimeWindows.Brun
