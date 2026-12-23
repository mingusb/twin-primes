module
public import SwitchEstimate

@[expose] public section


namespace GapTwo.Switch
open Strip Strip.Survivor Finset Filter Real Classical
open MathlibNt.SieveTheory.LinearSieve
noncomputable section

variable {X m d D : ℕ} {s : Packet.Family} {P A : Finset ℕ}

def poly (P : Finset ℕ) (D n : ℕ) :=
  ∑ v ∈ P.powerset, Thin.coeff D 0 v * (if modulus v ∣ n then (1:ℝ) else 0)

def risk (s : Packet.Family) (X D : ℕ) (P : Finset ℕ) :=
  ∑ v ∈ P.powerset, Thin.coeff D 0 v * Packet.residual X s (modulus v)

def credit (s : Packet.Family) (X D : ℕ) (P : Finset ℕ) :=
  ∑ m ∈ s X, upperRosserSetDensitySum (Thin.unit 0) D (panel P m) * (slice X m).card

theorem majorize (h : Tail.Good P) (d : 1 < D)
    (l : ∀ q ∈ P, q < D) (u : ∀ q ∈ P, q ≤ X)
    (pr : A ⊆ primes X) (good : ∀ m ∈ s X, 0 < m)
    (hit : ∀ p ∈ A, ∃ m ∈ s X, ∃ r ∈ slice X m, m*r = p+2) :
    (A.card:ℝ) ≤ ∑ i ∈ Packet.pairs X s, poly P D (candidate i) := by
  let rows := (Packet.pairs X s).filter fun t => candidate t ∈ A
  have sub : A ⊆ rows.image candidate := by
    intro p hp
    obtain ⟨m,hm,r,hr,e⟩ := hit p hp
    have he : candidate ⟨m,r⟩ = p := by simp [candidate,e]
    exact mem_image.mpr ⟨⟨m,r⟩,mem_filter.mpr
      ⟨mem_sigma.mpr ⟨hm,hr⟩,he.symm ▸ hp⟩,he⟩
  have f (i : Strip.Pair) (m : i ∈ Packet.pairs X s) : 0 < candidate i := by
    obtain ⟨k,b⟩ := mem_sigma.mp m
    have e := ((slice_iff (good _ k)).mp b).1
    unfold candidate
    omega
  calc
    _ ≤ (rows.card:ℝ) := Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)
    _ = ∑ _ ∈ rows, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ rows, poly P D (candidate i) := by
      apply sum_le_sum
      intro i m
      obtain ⟨k,v⟩ := mem_filter.mp m
      obtain ⟨a,b⟩ := mem_filter.mp (pr v)
      have e : Tail.hit P (candidate i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q t
        obtain ⟨y,z⟩ := mem_filter.mp t
        have g := (Nat.prime_dvd_prime_iff_eq (h _ y).2 b).mp z
        exact (u q y).not_gt (g.symm ▸ (mem_Ioc.mp a).1)
      have w := Thin.majorant h d l (le_refl (0:ℝ)) zero_le_one _ (f i k)
      simpa only [poly,Thin.factor,e,card_empty,pow_zero] using w
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i m _
      exact (pow_nonneg (le_refl (0:ℝ)) _).trans
        (Thin.majorant h d l (le_refl (0:ℝ)) zero_le_one _ (f i m))

theorem exchange (h : Tail.Good P) (good : ∀ m ∈ s X, 0 < m)
    (hl : ∀ m ∈ s X, bot X m ≤ top X m) :
    (∑ i ∈ Packet.pairs X s, poly P D (candidate i)) =
      credit s X D P + risk s X D P := by
  unfold poly credit risk
  simp_rw [restriction h _ D,sum_mul]
  rw [sum_comm,sum_comm (s:=s X),←sum_add_distrib]
  apply sum_congr rfl
  intro v j
  have t := h.sub (mem_powerset.mp j)
  rw [←Finset.mul_sum,Packet.pairs,sum_sigma]
  change Thin.coeff D 0 v * Packet.count X s (modulus v) = _
  rw [expansion (Tail.odd_number t) good hl,mul_add,Finset.mul_sum]
  simp only [mainRow,mul_assoc]

#print axioms majorize
#print axioms exchange
end
end GapTwo.Switch
