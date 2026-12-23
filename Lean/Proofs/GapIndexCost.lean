module
public import GapArray

@[expose] public section


/-! A simultaneous two-sided count for an arithmetic progression.
Each step removes exactly one subprogression. Lower bounds on the
survivors use upper bounds on the deletions, and conversely. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section

def survivors (L : List ℕ) (a d n : ℕ) :=
  (range n).filter fun i => ∀ p ∈ L, ¬p ∣ a+d*i

def removed (L : List ℕ) (a d n p : ℕ) :=
  (survivors L a d n).filter fun i => p ∣ a+d*i

theorem root_exists {p d : ℕ} (a : ℕ) (pos : 0 < p) (co : p.Coprime d) :
    ∃ r < p, ∀ i, p ∣ a+d*i ↔ i%p = r := by
  let f := fun i => (a+d*i)%p
  have inj : Set.InjOn f (↑(range p) : Set ℕ) := by
    intro i hi j hj e
    have z : i%p = j%p :=
      Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' a e)
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] at z
  have eq : (range p).image f = range p :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ pos))
      (by rw [card_image_of_injOn inj])
  obtain ⟨r,m,v⟩ := mem_image.mp (show 0 ∈ (range p).image f by rw [eq];exact mem_range.mpr pos)
  have eq0 : p ∣ a+d*r := Nat.dvd_of_mod_eq_zero v
  have rr := mem_range.mp m
  refine ⟨r,rr,fun i => ?_⟩
  rw [← Nat.mod_eq_of_lt rr]
  constructor
  · intro u
    exact Nat.ModEq.cancel_left_of_coprime co
      (Nat.ModEq.add_left_cancel' a (u.modEq_zero_nat.trans eq0.modEq_zero_nat.symm))
  · intro u
    exact Nat.modEq_zero_iff_dvd.mp
      ((((show i ≡ r [MOD p] from u).mul_left d).add_left a).trans eq0.modEq_zero_nat)

theorem cost_band {p d : ℕ} (a : ℕ) (pos : 0 < p) (co : p.Coprime d)
    (L : List ℕ) (n : ℕ) :
    ∃ b, (survivors L b (d*p) (n/p)).card ≤ (removed L a d n p).card ∧
      (removed L a d n p).card ≤ (survivors L b (d*p) ((n-1)/p+1)).card := by
  obtain ⟨r,h,e⟩ := root_exists a pos co
  let f : ℕ → ℕ := fun i => r+p*i
  have step (i : ℕ) : a + d * f i = a+d*r+d*p*i := by unfold f;ring
  have inj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel h)
  refine ⟨a+d*r,?_,?_⟩
  · rw [← card_image_of_injective _ inj]
    apply card_le_card
    intro z m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    obtain ⟨v,q⟩ := mem_filter.mp hi
    have l := Nat.mul_le_mul_left p (show i+1 ≤ n/p from mem_range.mp v)
    rw [Nat.mul_succ] at l
    have t : p*(n/p) ≤ n := Nat.mul_div_le n p
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by unfold f;omega),?_⟩,(e _).mpr ?_⟩
    · rw [step]; exact q
    · simp [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  · apply le_trans _ (card_image_le (f := f) (s := survivors L (a+d*r) (d*p) ((n-1)/p+1)))
    apply card_le_card
    intro i hi
    obtain ⟨s,g⟩ := mem_filter.mp hi
    obtain ⟨v,u⟩ := mem_filter.mp s
    have ij : f (i/p) = i := by unfold f; rw [← (e i).mp g,Nat.mod_add_div]
    have t : i/p ≤ (n-1)/p := Nat.div_le_div_right (by have := mem_range.mp v;omega)
    refine mem_image.mpr ⟨i/p,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,ij⟩
    rw [← step,ij]; exact u

#print axioms cost_band

end
end PrimeWindows.Gap.Progression.Right
