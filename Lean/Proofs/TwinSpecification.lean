module
public import PaperLib.NumberTheory.Prime.GoldbachTwin

@[expose] public section


/-! Compare Google DeepMind's two published statements.
Only the definition and proved results in PaperLib are imported.
The open theorem in Formal Conjectures is never used as a proof. -/
namespace TwinSpecification


theorem unbounded :
    PaperLib.Nat.TwinPrimeConjecture ↔
      ∀ b : ℕ, ∃ p, b < p ∧ p.Prime ∧ (p+2).Prime := by
  rw [PaperLib.Nat.twinPrimeConjecture_iff, Set.infinite_iff_exists_gt]
  exact ⟨fun h b => let ⟨p,g,t⟩ := h b; ⟨p,t,PaperLib.Nat.isLowerTwinPrime_iff.mp g⟩,
    fun h b => let ⟨p,t,g⟩ := h b; ⟨p,PaperLib.Nat.isLowerTwinPrime_iff.mpr g,t⟩⟩

#print axioms unbounded
end TwinSpecification
