module
public import Strip.LevelSpec
public import Strip.LevelSweep

@[expose] public section


namespace Strip.Frontier
open Filter Survivor.Ordinary

theorem every_level : Claim := by
  obtain ⟨B,b,g⟩ := uniform
  refine ⟨B,b,?_⟩
  intro α c p q k
  filter_upwards [supply_at (B:=B) g p q (c:=c) k,Triple.explicit,Joint.near_bound]
    with X s t n
  exact ⟨s,t,n⟩

#print axioms every_level
end Strip.Frontier
