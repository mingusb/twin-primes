module
public import FactorMoments

@[expose] public section

/-! Distinct-factor moments for numbers coprime to six. The complement
of every divisor is coprime to six as well. Pairing q and 18D − q
bounds the cost of all retained q in [6D,12D) by one quarter. -/
namespace SingleBase.WheelMoments
open Finset
noncomputable section

abbrev clear (n : ℕ) := ¬2∣n ∧ ¬3∣n
def rough (N : ℕ) := (Icc 1 N).filter clear
def rows (j : ℕ) := (Ico 1 (6*2^j)).filter clear
def lanes (D : ℕ) := (Ico (6*D) (12*D)).filter clear

theorem divides {d n : ℕ} (hn : clear n) (dv : d ∣ n) : clear d :=
  ⟨fun h => hn.1 (h.trans dv),fun h => hn.2 (h.trans dv)⟩

theorem lanes_card (D : ℕ) : (lanes D).card ≤ 2*D := by
  have h : (lanes D).card ≤ (Ico (2*D) (4*D)).card := by
    apply card_le_card_of_injOn fun q => q/3
    · intro q hq
      have a := mem_Ico.mp (mem_filter.mp hq).1
      change q/3 ∈ Ico (2*D) (4*D)
      exact mem_Ico.mpr (by omega)
    intro q hq r hr eq
    have a : clear q := (mem_filter.mp hq).2
    have b : clear r := (mem_filter.mp hr).2
    change q/3 = r/3 at eq
    unfold clear at a b
    omega
  rw [Nat.card_Ico] at h
  omega

theorem reverse {D q : ℕ} (h : q ∈ lanes D) : 18*D-q ∈ lanes D := by
  obtain ⟨u,a⟩ := mem_filter.mp h
  have b := mem_Ico.mp u
  unfold clear at a
  exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),by unfold clear;omega⟩

theorem cost_pair (N : ℕ) {D q : ℕ} (dp : 0 < D) (h : q ∈ lanes D) :
    4*D*(N/q + N/(18*D-q)) ≤ N := by
  let r := 18*D-q
  have b := mem_Ico.mp (mem_filter.mp h).1
  have qr : q+r = 18*D := by unfold r;omega
  have xy : 18*D*(4*D) ≤ q*r := by
    have u := Nat.mul_le_mul_left q qr.ge
    have c := Nat.mul_le_mul_left (q-6*D) b.2.le
    have w : q-6*D+6*D = q := Nat.sub_add_cancel b.1
    have f := congrArg (fun k : ℕ => k * q) w
    have g := congrArg (fun k : ℕ => k * (12*D)) w
    linarith only [u,c,f,g]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 18*D by positivity)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ xy).trans
  change q*r*(N/q+N/r) ≤ _
  rw [← qr]
  linarith only [Nat.mul_le_mul_left r (Nat.mul_div_le N q),
    Nat.mul_le_mul_left q (Nat.mul_div_le N r)]

theorem quarter (N : ℕ) {D : ℕ} (dp : 0 < D) :
    4*(∑ q ∈ lanes D, N/q) ≤ N := by
  have e : (∑ q ∈ lanes D, N/(18*D-q)) = ∑ q ∈ lanes D, N/q := by
    refine sum_bij (fun q _ => 18*D-q) (fun _ h => reverse h) ?_ ?_ (fun _ _ => rfl)
    · intro q hq r hr eq
      have a := mem_Ico.mp (mem_filter.mp hq).1
      have b := mem_Ico.mp (mem_filter.mp hr).1
      omega
    · intro q hq
      have a := mem_Ico.mp (mem_filter.mp hq).1
      exact ⟨_,reverse hq,by omega⟩
  have h := sum_le_card_nsmul _ _ _ (fun _ h => cost_pair N dp h)
  rw [← mul_sum,sum_add_distrib,e,smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D by positivity)
  apply le_trans _ (h.trans (Nat.mul_le_mul_right _ (lanes_card D)))
  exact le_of_eq (by ring)

def mass (u N : ℕ) := ∑ n ∈ rough N, weight (u+1) n

theorem split {N j : ℕ} (size : N ≤ 2^j) (u : ℕ) :
    mass (u+1) N ≤ ∑ q ∈ rows j, mass u (N/q) := by
  unfold mass
  apply (sum_le_sum (fun n hn => step_weight (u+1) (mem_Icc.mp (mem_filter.mp hn).1).1)).trans
  rw [sum_sigma' _ _ (fun _ d => weight (u+1) d),sum_sigma' _ _ (fun _ d => weight (u+1) d)]
  let move : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1 / x.2, x.2⟩
  have data (x : Σ _ : ℕ, ℕ)
      (h : x ∈ (rough N).sigma (fun n => n.divisors)) :
      1 ≤ x.1 ∧ x.1 ≤ N ∧ x.2 ∣ x.1 ∧ clear x.1 := by
    obtain ⟨a,b⟩ := mem_sigma.mp h
    obtain ⟨v,e⟩ := mem_filter.mp a
    exact ⟨(mem_Icc.mp v).1,(mem_Icc.mp v).2,(Nat.mem_divisors.mp b).1,e⟩
  apply sum_le_sum_of_injOn move
  · intro x hx y hy e
    have z := congrArg (fun z : Σ _ : ℕ, ℕ => (z.1*z.2,z.2)) e
    simp only [move,Nat.div_mul_cancel (data x hx).2.2.1,Nat.div_mul_cancel (data y hy).2.2.1,
      Prod.mk.injEq] at z
    exact Sigma.ext z.1 (heq_of_eq z.2)
  · intro z hz
    obtain ⟨x,h,rfl⟩ := mem_image.mp hz
    obtain ⟨l,r,d,a⟩ := data x h
    have m := Nat.div_mul_cancel d
    have pos := Nat.pos_of_mul_pos_right (show 0 < x.1 / x.2 * x.2 by omega)
    have lo := (Nat.div_le_self x.1 x.2).trans (r.trans size)
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨pos,?_⟩,divides a ⟨x.2,m.symm⟩⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos d l,
        (Nat.le_div_iff_mul_le pos).mpr ?_⟩,divides a d⟩⟩
    · change x.1 / x.2 < 6*2^j
      omega
    change x.2 * (x.1/x.2) ≤ N
    rw [mul_comm,m]
    exact r
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => Nat.zero_le _

#print axioms split
#print axioms quarter
end
end SingleBase.WheelMoments
