module
public import SwitchColumn

@[expose] public section


namespace Calculator.Convolution
open Finset Real Calculator.Switching
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200

variable {d q a p r : ℕ}

def defect (d q a n : ℕ) : ℝ :=
  if n.Coprime d then ((if n ≡ a [MOD q] then 1 else 0) -
    (if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)) else 0

theorem change_res {m n : ℕ} (h : m ≡ n [MOD q]) (v : n.Coprime q) :
    m.Coprime q := by
  change m % q = n % q at h
  unfold Nat.Coprime at v ⊢
  rwa [Nat.gcd_comm m,Nat.gcd_rec q m,h,← Nat.gcd_rec q n,Nat.gcd_comm q]

theorem ratio (pos : 0 < q) (ha : a.Coprime q) (hp : p.Coprime q) :
    ∃ b, b.Coprime q ∧ p*b ≡ a [MOD q] := by
  have : NeZero q := ⟨pos.ne'⟩
  let b := ((↑(ZMod.unitOfCoprime p hp)⁻¹ : ZMod q)*(a:ZMod q)).val
  have h : p*b ≡ a [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    unfold b
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ← ZMod.coe_unitOfCoprime p hp,
      Units.mul_inv,one_mul]
  exact ⟨b,(Nat.coprime_mul_iff_left.mp (change_res h ha)).2,h⟩

theorem zero (ha : a.Coprime q) (z : ¬(p.Coprime q ∧ p.Coprime d)) :
    defect d q a (p*r) = 0 := by
  by_cases h : p.Coprime d
  · have u : ¬(p*r).Coprime q := fun e => z ⟨(Nat.coprime_mul_iff_left.mp e).1,h⟩
    have v : ¬(p*r ≡ a [MOD q]) := fun e => u (change_res e ha)
    simp [defect,u,v]
  · simp [defect,Nat.coprime_mul_iff_left,h]

theorem pull (hp : p.Coprime q) (hd : p.Coprime d) {b : ℕ} (e : p*b ≡ a [MOD q]) :
    defect d q a (p*r) = defect d q b r := by
  have v : p*r ≡ a [MOD q] ↔ r ≡ b [MOD q] :=
    ⟨fun h => Nat.ModEq.cancel_left_of_coprime hp.symm (h.trans e.symm),
      fun h => (h.mul_left p).trans e⟩
  unfold defect
  simp only [v,Nat.coprime_mul_iff_left, and_iff_right hp, and_iff_right hd]

#print axioms pull
#print axioms ratio
end
end Calculator.Convolution
