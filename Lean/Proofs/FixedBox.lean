module
public import RemainderPairs

@[expose] public section


/-! Keep all coincident word pairs. The contribution of equal words is
paid once from a prime count, rather than at every possible period. -/
namespace ShiftTest.Facts.Fixed
open Finset RemainderPairs
noncomputable section
variable {k : ℕ} (A : Basis k)

def line (M r : ℕ) :=
  (Icc 1 (M/period A r)).image fun i => (i * period A r + 1) * r
def lines (M : ℕ) (S : Finset ℕ) := S.biUnion (line A M)
def boxCost := A.bits + 2
def box (L M D : ℕ) := lines A M (sieve A L (D^(k+1)))
def dictionary (D : ℕ) := (grid k D).image (word A)

theorem dictionary_card (D : ℕ) : (dictionary A D).card = (D+1)^k :=
  (card_image_of_injective _ (word_unique A)).trans (grid_size k D)

theorem dictionary_size (D : ℕ) :
    ∀ a ∈ dictionary A D, a ≤ 2^(A.bits*D) := by
  intro a ha
  obtain ⟨x,h,rfl⟩ := mem_image.mp ha
  exact word_size A h

theorem residue_card {r : ℕ} (hr : r.Prime) (hp : 0 < period A r) (D : ℕ) :
    (residues (dictionary A D) r).card ≤ period A r := by
  let : Fact r.Prime := ⟨hr⟩
  let : DecidableEq (ZMod r) := Classical.decEq _
  apply le_trans _ ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_nthRoots (period A r) (1 : ZMod r)))
  apply card_le_card_of_injOn (fun n : ℕ => (n : ZMod r))
  · intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    apply (Polynomial.mem_nthRootsFinset hp _).mpr
    simpa using word_root A r x
  · intro a ha b hb e
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    exact (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using e :
      (u : ZMod r) = (v : ZMod r))

theorem price {r : ℕ} (hr : r.Prime) (hp : 0 < period A r) (D M : ℕ) :
    (residues (dictionary A D) r).card * (line A M r).card ≤ M := by
  have q : (line A M r).card ≤ M/period A r := by
    apply card_image_le.trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact (Nat.mul_le_mul (residue_card A hr hp D) q).trans (Nat.mul_div_le _ _)

theorem sieved {L R : ℕ} : ∀ r ∈ sieve A L R, r.Prime ∧ 2^L ≤ r := by
  intro r h
  obtain ⟨a,b,_⟩ := mem_filter.mp h
  exact ⟨(Nat.mem_primesLE.mp a).2,b⟩

theorem box_card (L M D : ℕ) : L * (box A L M D).card ≤ boxCost A * D * M := by
  have room : L * (sieve A L (D^(k+1))).card ≤ 2*D*(dictionary A D).card := by
    apply (sieve_card A _ _).trans
    rw [dictionary_card,pow_succ,mul_comm (D^k),← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ D) _)
  have nw : 0 < (dictionary A D).card := by rw [dictionary_card]; positivity
  apply (allowance nw (dictionary_size A D) (sieved A) (line A M) (fun r h =>
    price A (sieved A r h).1 (mem_filter.mp h).2.2 D M) room).trans_eq
  unfold boxCost
  ring

theorem box_mem {L M D q r : ℕ} (hr : r.Prime) (large : 2^L ≤ r)
    (lim : r ≤ D^(k+1)) (hq : 1 < q) (lo : q ≤ M) (dv : period A r ∣ q-1) :
    q*r ∈ box A L M D := by
  have hp := Nat.pos_of_dvd_of_pos dv (Nat.sub_pos_of_lt hq)
  have hr' : r ∈ sieve A L (D^(k+1)) :=
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨lim,hr⟩,large,hp⟩
  apply mem_biUnion.mpr
  refine ⟨r,hr',mem_image.mpr ⟨(q-1)/period A r,mem_Icc.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) dv) hp
  · exact Nat.div_le_div_right (by omega)
  · rw [Nat.div_mul_cancel dv,Nat.sub_add_cancel (by omega)]

#print axioms box_card
#print axioms box_mem
end
end ShiftTest.Facts.Fixed
