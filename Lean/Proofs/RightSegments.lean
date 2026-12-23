module
public import RightJoint

@[expose] public section


namespace PrimeWindows.Brun.Running.Extra
open Finset PrimeWindows.checks Real Endpoint Table19
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- The counters use inclusive prime intervals. A centre at the
left endpoint would have its smaller neighbour divisible by three. -/
theorem inclusive {x a b : ℕ} (lo : 4 < a) (u : a%6 = 4) (tx : TwinsAt x) : x ∈ centers a b ↔ a ≤ x-1 ∧ x+1 ≤ b := by
  have skip : x ≠ a := by
    intro h
    have d : 3 ∣ x-1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three tx.1).mp d
    omega
  rw [centers,mem_filter,mem_Ico,and_iff_left tx]
  omega

def floors (w a : ℕ) (ns : List ℕ) :=
  ∀ q ∈ runRows w a ns, q.count ≤ (centers q.start q.stop).card

theorem joined_count {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    (centers a b).card + (centers b c).card = (centers a c).card := by
  have h : Disjoint (centers a b) (centers b c) :=
    Disjoint.mono (filter_subset ..) (filter_subset ..) (Ico_disjoint_Ico_consecutive _ _ _)
  rw [← card_union_of_disjoint h,centers,centers,← filter_union,Ico_union_Ico_eq_Ico ab bc]
  rfl

theorem credits {w a : ℕ} {ns : List ℕ} (hc : floors w a ns) (ap : 0 < a) :
    ns.sum ≤ (centers a (a+w*ns.length)).card ∧
    (lowerRows w a ns : ℝ) ≤ (K:ℝ)*(partialSum (a+w*ns.length)-partialSum a) := by
  induction ns generalizing a with
  | nil => simp [lowerRows]
  | cons n ns ih =>
    have m : n ≤ (centers a (a+w)).card := hc _ (List.mem_cons_self ..)
    have r := ih (a:=a+w) (fun i hi => hc i (List.mem_cons_of_mem _ hi)) (by omega)
    have b : (n:ℝ) * price (a+w) ≤ partialSum (a+w) - partialSum a :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m)
        (by unfold price; positivity)).trans (lower (Nat.le_add_right ..))
    have e := (flat (b:=a+w) (n:=n) (by omega)).trans
      (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg K))
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm,
      List.sum_cons,lowerRows,Nat.cast_add]
    refine ⟨(Nat.add_le_add m r.1).trans_eq
      (joined_count (Nat.le_add_right ..) (Nat.le_add_right ..)),?_⟩
    linarith only [e,r.2]

#print axioms inclusive
#print axioms credits
end
end PrimeWindows.Brun.Running.Extra
