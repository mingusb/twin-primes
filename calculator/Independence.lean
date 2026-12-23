import Surface

/-! Individual examples for each of the 22 inequalities, using exact
rationals. Each table of hypotheses is consistent at T = 1. At T = 0,
deleting the specified test changes the result. -/
namespace Calculator.Surface

private structure Trial where
  a : Input ℚ
  b : Input ℚ
  n : ℚ

private def cases22 : List Trial := [
  ⟨⟨3,1,0,1,some 20⟩,⟨1,1,1,1,some 20⟩,1⟩,
  ⟨⟨1,1,0,1,some 20⟩,⟨3,2,1,1,some 20⟩,1⟩,
  ⟨⟨1,2,0,1,some 20⟩,⟨3,1,1,1,some 20⟩,1⟩,
  ⟨⟨1,1,1,1,some 20⟩,⟨3,2,0,1,some 20⟩,1⟩,
  ⟨⟨1,2,1,1,some 20⟩,⟨3,1,0,1,some 20⟩,1⟩,
  ⟨⟨3,1,1,0,some 20⟩,⟨1,1,1,1,some 20⟩,4⟩,
  ⟨⟨1,1,1,0,some 20⟩,⟨3,2,1,1,some 20⟩,4⟩,
  ⟨⟨1,2,1,0,some 20⟩,⟨4,1,1,1,some 20⟩,4⟩,
  ⟨⟨1,1,0,1,some 20⟩,⟨3,2,1,0,some 20⟩,4⟩,
  ⟨⟨1,2,0,1,some 20⟩,⟨3,1,1,0,some 20⟩,4⟩,
  ⟨⟨3,1,0,1,some 20⟩,⟨1,2,1,0,some 20⟩,4⟩,
  ⟨⟨4,2,0,1,some 20⟩,⟨1,1,1,0,some 20⟩,4⟩,
  ⟨⟨1,2,1,1,some (-4)⟩,⟨1,2,1,1,some 20⟩,4⟩,
  ⟨⟨2,1,1,1,some (-1)⟩,⟨1,1,1,1,some 20⟩,4⟩,
  ⟨⟨1,1,1,1,some (-1)⟩,⟨2,2,1,1,some 20⟩,4⟩,
  ⟨⟨1,2,1,1,some (-2)⟩,⟨2,1,1,1,some 20⟩,4⟩,
  ⟨⟨1,2,0,1,some 20⟩,⟨1,3,1,1,some (-3)⟩,4⟩,
  ⟨⟨1,3,0,1,some 20⟩,⟨1,2,1,1,some (-3)⟩,4⟩,
  ⟨⟨1,1,0,1,some 20⟩,⟨2,2,1,1,some (-1)⟩,4⟩,
  ⟨⟨1,2,0,1,some 20⟩,⟨2,1,1,1,some (-1)⟩,4⟩,
  ⟨⟨2,1,0,1,some 20⟩,⟨1,2,1,1,some 1⟩,4⟩,
  ⟨⟨3,2,0,1,some 20⟩,⟨1,1,1,1,some 1⟩,4⟩]

private def sample (i : Fin 22) : Trial := cases22[i.val]'(by show i.val < 22; exact i.isLt)

private def licensed (x : Trial) (i : Fin 22) : Prop :=
  domain x.a ∧ domain x.b ∧ 0 ≤ x.n ∧
  let xs := forms x.a x.b x.n
  (∀ w ∈ xs, w ≤ 1) ∧ 0 < xs[i.val]'(by rw [length]; exact i.isLt) ∧
    (∀ w ∈ xs.eraseIdx i.val, w ≤ 0)

private instance (i : Fin 22) (x : Trial) : Decidable (licensed x i) := by
  unfold licensed domain
  dsimp only
  infer_instance

set_option maxHeartbeats 1600000 in
private theorem examples : ∀ i : Fin 22, licensed (sample i) i := by decide +kernel

theorem irredundant (i : Fin 22) :
    ∃ (a b : Input ℚ) (n : ℚ), domain a ∧ domain b ∧ 0 ≤ n ∧
      table a b n 1 ∧ ¬table a b n 0 ∧ (∀ w ∈ (forms a b n).eraseIdx i.val, w ≤ 0) := by
  obtain ⟨ha,hb,hn,ok,hpos,hrest⟩ := examples i
  refine ⟨(sample i).a,(sample i).b,(sample i).n,ha,hb,hn,
    (complete ha hb hn zero_le_one).mpr ok, (excludes_zero ha hb hn).mpr ?_,hrest⟩
  exact ⟨_,List.getElem_mem _,hpos⟩

#print axioms irredundant
end Calculator.Surface
