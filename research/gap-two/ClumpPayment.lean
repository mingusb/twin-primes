import ClumpWeight

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

variable {X n j p : ℕ}

theorem relocate {S : Finset Strip.Pair} {α : Type} {T : Finset α} {f : Strip.Pair → ℝ}
    {g : α → ℝ} (k : Strip.Pair → α) (a : ∀ b ∈ S, k b ∈ T) (b : Set.InjOn k ↑S)
    (e : ∀ b ∈ S, f b = g (k b)) (u : ∀ j ∈ T, 0 ≤ g j) :
    (∑ i ∈ S, f i) ≤ ∑ j ∈ T, g j := by
  have d : S.image k ⊆ T := image_subset_iff.mpr a
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg d (fun j m _ => u j m))
  rw [sum_image b]
  exact le_of_eq (sum_congr rfl e)

def passage (b : Strip.Pair) : Strip.Pair := ⟨(b.1+2)/b.2,b.2⟩

theorem coverage (x : 2 ≤ X) (u : ∀ m ∈ rows j X, 0 ≤ share X m) :
    (∑ p ∈ good j X, ∑ q ∈ (p+2).primeFactors, share X ((p+2)/q)) ≤ ledger (rows j) X := by
  have eq (m : ℕ) : share X m * ((matched X m).card:ℝ) = ∑ _ ∈ matched X m, share X m := by
    simp only [sum_const,nsmul_eq_mul,mul_comm]
  rw [ledger]
  simp_rw [eq]
  rw [sum_sigma',sum_sigma']
  apply relocate passage
  · intro b h
    obtain ⟨i,t⟩ := mem_sigma.mp h
    exact mem_sigma.mpr (contained x i _ t)
  · rintro ⟨p,q⟩ v ⟨b,c⟩ w e
    have r := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (mem_sigma.mp v).2).2.1
    have t := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (mem_sigma.mp w).2).2.1
    have y := congrArg (fun z : Strip.Pair => z.2*z.1) e
    have z : q = c := congrArg Sigma.snd e
    dsimp only [passage] at r t y
    rw [r,t] at y
    rw [Nat.add_right_cancel y,z]
  · exact fun _ _ => rfl
  · exact fun b i => u b.1 (mem_sigma.mp i).1

def volume (X j : ℕ) (a : ℝ) := ∑ m ∈ stock X j a, 1/(m:ℝ)

theorem certified (l : 1 ≤ j) (h : j ≤ 4) :
    ∀ᶠ X : ℕ in atTop, 0.99996 * ((good j X).card:ℝ) ≤
      4.0001 * forecast X * volume X j (7/8) + 0.000001 * forecast X := by
  have b := ready j l
  have g : ∀ X, ∀ m ∈ rows j X, high X m ∧ cardFactors m ≤ 4 := by
    intro X m i
    obtain ⟨_,_,a,c,_⟩ := mem_filter.mp i
    exact ⟨a,c.trans_le h⟩
  filter_upwards [floor_weight h,ledger_le (by norm_num : (0:ℝ)<0.000001) b g,b,available b 2,
    eventually_ge_atTop 2] with X e f a v x
  refine le_trans ?_ ((coverage x (fun m t =>
    (fraction x (a m t).1 (v m t)).1.le)).trans f)
  simpa only [sum_const,nsmul_eq_mul,mul_comm (↑(good j X).card:ℝ)] using sum_le_sum e

#print axioms relocate
#print axioms coverage
#print axioms certified
end
end GapTwo.Clump
