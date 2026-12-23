import PaperLib.NumberTheory.Prime.GoldbachTwin

/-! Compare Google DeepMind's two published statements.
Only the definition and proved results in PaperLib are imported.
The open theorem in Formal Conjectures is never used as a proof. -/
namespace TwinSpecification

theorem formalConjectures :
    PaperLib.Nat.TwinPrimeConjecture ↔
      {p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite := by
  rw [PaperLib.Nat.twinPrimeConjecture_iff]
  simp only [PaperLib.Nat.isLowerTwinPrime_iff, Nat.prime_iff]

theorem unbounded :
    PaperLib.Nat.TwinPrimeConjecture ↔
      ∀ b : ℕ, ∃ p, b < p ∧ p.Prime ∧ (p+2).Prime := by
  rw [PaperLib.Nat.twinPrimeConjecture_iff, Set.infinite_iff_exists_gt]
  exact ⟨fun h b => let ⟨p,g,t⟩ := h b; ⟨p,t,g⟩,
    fun h b => let ⟨p,t,g⟩ := h b; ⟨p,g,t⟩⟩

#print axioms formalConjectures
#print axioms unbounded
end TwinSpecification
