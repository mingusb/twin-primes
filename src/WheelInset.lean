import WheelRank

/-! Each proved occupancy estimate yields two bounds on the sum
of the centre positions. The optimizer can use the best one separately
in every block. -/
namespace PrimeWindows.Brun
open Finset

def Inside (s : Finset ℕ) (a b : ℕ) := ∀ x ∈ s, a ≤ x ∧ x < b

def Enclosed (s : Finset ℕ) (a b z : ℕ) :=
  s.card*(a+z) ≤ ∑ x ∈ s, x ∧
    (∑ x ∈ s, x) + s.card*z ≤ s.card*b

variable {s : Finset ℕ} {a b : ℕ}

theorem original (i : Inside s a b) : Enclosed s a b 0 := by
  have u := sum_le_sum (s:=s) (f:=fun _ => a) (g:=id) fun x h => (i x h).1
  have v := sum_le_sum (s:=s) (f:=id) (g:=fun _ => b) fun x h => (i x h).2.le
  simpa [Enclosed] using And.intro u v

theorem from_line (i : Inside s a b) {h : Line} (cap : Capacity s h) :
    Enclosed s a b (inset h s.card) := by
  have left (x : ℕ) (hx : x ∈ s) :
      M*rank s x ≤ h.rate*(x+1-a) + M*h.cost := by
    have e : rank s x = (s.filter (fun y => a ≤ y ∧ y < x+1)).card := by
      apply congrArg card
      ext y
      simp only [mem_filter]
      exact ⟨fun k => ⟨k.1,(i y k.1).1,Nat.lt_succ_of_le k.2⟩,
        fun k => ⟨k.1,Nat.lt_succ_iff.mp k.2.2⟩⟩
    rw [e]
    exact cap _ _ ((i _ hx).1.trans (Nat.le_succ x))
  have right (x : ℕ) (hx : x ∈ s) :
      M*back s x ≤ h.rate*(b-x) + M*h.cost := by
    have e : back s x = (s.filter (fun y => x ≤ y ∧ y < b)).card := by
      apply congrArg card
      ext y
      simp only [mem_filter]
      exact ⟨fun k => ⟨k.1,k.2,(i y k.1).2⟩,fun k => ⟨k.1,k.2.1⟩⟩
    rw [e]
    exact cap _ _ (i _ hx).2.le
  have lh := sum_le_sum left
  have rh := sum_le_sum right
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at lh rh
  rw [mul_left_comm M s.card] at lh rh
  have l := shrink (ranks s).1 lh
  have r := shrink (ranks s).2 rh
  have e : (∑ x ∈ s, (x+1-a)) + s.card*a = (∑ x ∈ s, x) + s.card := by
    have k : ∑ x ∈ s, (x+1-a+a) = ∑ x ∈ s, (x+1) :=
      sum_congr rfl fun x hx => Nat.sub_add_cancel ((i _ hx).1.trans (Nat.le_succ x))
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using k
  have y : (∑ x ∈ s, (b-x)) + (∑ x ∈ s, x) = s.card*b := by
    have k : ∑ x ∈ s, (b-x+x) = ∑ _x ∈ s, b :=
      sum_congr rfl fun x hx => Nat.sub_add_cancel (i _ hx).2.le
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] using k
  rcases l with l|l
  · rcases r with r|r
    · unfold Enclosed
      rw [mul_add]
      omega
    · rw [r]
      exact original i
  · rw [l]
    exact original i

def best (hs : List Line) (n : ℕ) :=
  hs.foldr (fun h z => max (inset h n) z) 0

theorem combined (i : Inside s a b) (hs : List Line)
    (cap : ∀ h ∈ hs, Capacity s h) : Enclosed s a b (best hs s.card) := by
  induction hs with
  | nil => exact original i
  | cons h hs ih =>
    rw [List.forall_mem_cons] at cap
    change Enclosed s a b (max (inset h s.card) (best hs s.card))
    rcases le_total (inset h s.card) (best hs s.card) with e|e
    · rw [max_eq_right e]; exact ih cap.2
    · rw [max_eq_left e]; exact from_line i cap.1

theorem improves {hs ks : List Line} (n : ℕ) (sub : ∀ h ∈ hs, h ∈ ks) :
    best hs n ≤ best ks n := by
  have e (l : List Line) (k : ℕ) :
      best l n ≤ k ↔ ∀ h ∈ l, inset h n ≤ k := by
    induction l with
    | nil => simp [best]
    | cons h l ih =>
      rw [List.forall_mem_cons,←ih]
      exact max_le_iff
  apply (e ..).mpr
  intro h r
  exact (e ks _).mp le_rfl h (sub h r)

#print axioms combined
#print axioms improves

end PrimeWindows.Brun
