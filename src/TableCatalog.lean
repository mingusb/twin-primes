import TableCollision

/-! Generated from the named TOML measurements, in their actual order.
The support check permits no unaccounted feature in the first two stages. -/
namespace ShiftTest.Facts.Table
set_option maxRecDepth 8192
set_option synthInstance.maxSize 600
set_option maxHeartbeats 3000000

def original : List Feature :=
  [.strict, .fermat 2, .square, .small, .after 1 (.fermat 2), .after 2 (.fermat 2), .cube,
   .after 1 (.fermat 3), .after 1 (.fermat 4), .after 1 (.fermat 5), .after 1 (.fermat 6),
   .after 1 (.fermat 7), .after 1 (.fermat 8), .after 1 (.fermat 9),
   .after 1 (.fermat 10), .after 1 (.fermat 11), .after 1 (.fermat 12),
   .after 1 (.fermat 13), .after 1 .small, .strong 2, .strong 3, .after 1 (.strong 2),
   .after 1 (.strong 3), .after 1 (.strong 4), .after 1 (.strong 5), .after 2 (.strong 2),
   .after 2 (.strong 3), .after 2 (.strong 4), .after 2 (.strong 5), .divisor 29,
   .divisor 31, .divisor 37, .divisor 41, .divisor 43, .divisor 47, .divisor 53,
   .divisor 59, .divisor 61, .divisor 67, .divisor 71, .divisor 73, .divisor 79,
   .divisor 83, .divisor 89, .divisor 97, .divisor 101, .divisor 103, .divisor 107,
   .divisor 109, .divisor 113, .divisor 127, .divisor 131, .divisor 137, .divisor 139,
   .divisor 149, .divisor 151, .divisor 157, .divisor 163, .divisor 167, .divisor 173,
   .divisor 179, .divisor 181, .divisor 191, .divisor 193, .divisor 197, .divisor 199,
   .divisor 211, .divisor 223, .divisor 227, .divisor 229, .divisor 233, .divisor 239,
   .divisor 241, .divisor 251, .divisor 257, .divisor 263, .divisor 269, .repeatDiv 29,
   .repeatDiv 31, .repeatDiv 37, .repeatDiv 41, .repeatDiv 43, .repeatDiv 47,
   .repeatDiv 53, .repeatDiv 59, .repeatDiv 61, .repeatDiv 67, .repeatDiv 71,
   .repeatDiv 73, .repeatDiv 79, .repeatDiv 83, .repeatDiv 89, .repeatDiv 97,
   .repeatDiv 101, .repeatDiv 103, .repeatDiv 107, .repeatDiv 109, .repeatDiv 113,
   .repeatDiv 127, .repeatDiv 131, .repeatDiv 137, .repeatDiv 139, .repeatDiv 149,
   .repeatDiv 151, .repeatDiv 157, .repeatDiv 163, .repeatDiv 167, .repeatDiv 173,
   .repeatDiv 179, .repeatDiv 181, .repeatDiv 191, .repeatDiv 193, .repeatDiv 197,
   .repeatDiv 199, .repeatDiv 211, .repeatDiv 223, .repeatDiv 227, .repeatDiv 229,
   .repeatDiv 233, .repeatDiv 239, .repeatDiv 241, .repeatDiv 251, .repeatDiv 257,
   .repeatDiv 263, .repeatDiv 269, .four 29, .four 31, .four 37, .four 41, .four 43,
   .four 47, .four 53, .four 59, .four 61, .four 67, .after 1 (.divisor 29),
   .after 1 (.divisor 31), .after 1 (.divisor 37), .after 1 (.divisor 41),
   .after 1 (.divisor 43), .after 1 (.divisor 47), .after 1 (.divisor 53),
   .after 1 (.divisor 59), .after 1 (.divisor 61), .after 1 (.divisor 67),
   .after 1 (.divisor 71), .after 1 (.divisor 73), .after 1 (.divisor 79),
   .after 1 (.divisor 83), .after 1 (.divisor 89), .after 1 (.divisor 97),
   .after 1 (.divisor 101), .after 1 (.divisor 103), .after 1 (.divisor 107),
   .after 1 (.divisor 109), .after 1 (.divisor 113), .after 1 (.divisor 127),
   .after 1 (.divisor 131), .after 1 (.divisor 137), .after 1 (.divisor 139),
   .after 1 (.divisor 149), .after 1 (.divisor 151), .after 1 (.divisor 157),
   .after 1 (.divisor 163), .after 1 (.divisor 167), .after 1 (.divisor 173),
   .after 1 (.divisor 179), .after 1 (.divisor 181), .after 1 (.divisor 191),
   .after 1 (.divisor 193), .after 1 (.divisor 197), .after 1 (.divisor 199),
   .after 1 (.divisor 211), .after 1 (.divisor 223), .after 1 (.divisor 227),
   .after 1 (.divisor 229), .after 1 (.divisor 233), .after 1 (.divisor 239),
   .after 1 (.divisor 241), .after 1 (.divisor 251), .after 1 (.divisor 257),
   .after 1 (.divisor 263), .after 1 (.divisor 269), .triple 29, .triple 31, .triple 37,
   .triple 41, .triple 43, .triple 47, .triple 53, .triple 59, .triple 61, .triple 67,
   .triple 71, .triple 73, .triple 79, .triple 83, .fermat 3, .fermat 4, .fermat 5,
   .fermat 6, .fermat 7, .fermat 8, .fermat 9, .fermat 10, .fermat 11, .fermat 12,
   .fermat 13, .fermat 14, .fermat 15, .fermat 16, .fermat 17, .fermat 18, .fermat 19,
   .euler 2, .euler 3, .euler 4, .euler 5, .euler 6, .euler 7, .euler 8, .euler 9,
   .euler 10, .euler 11, .euler 12, .euler 13, .lucas 1, .lucas 2, .lucas 3, .lucas 4,
   .lucas 5, .lucas 6, .after 2 (.fermat 3), .after 2 (.fermat 4), .after 2 (.fermat 5),
   .after 2 (.fermat 6), .after 2 (.fermat 7), .after 2 (.fermat 8), .after 2 (.fermat 9),
   .after 2 (.fermat 10), .after 2 (.fermat 11), .after 2 (.fermat 12),
   .after 2 (.fermat 13), .after 2 (.fermat 14), .after 2 (.fermat 15),
   .after 2 (.fermat 16), .after 2 (.fermat 17), .after 2 (.fermat 18),
   .after 2 (.fermat 19), .after 2 (.fermat 20), .after 2 (.fermat 21),
   .after 2 (.fermat 22), .after 2 (.fermat 23), .after 2 (.fermat 24),
   .after 2 (.fermat 25), .after 2 (.fermat 26)]

def sensors : List Feature := original ++
  [.fermat 20]

def extra : List ℕ :=
  [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
   43]

def extended := sensors ++ extra.map Feature.fermat

theorem inventory : original.length = 256 ∧ sensors.length = 257 ∧
    extended.length = 280 ∧ sensors.all supported = true := by decide +kernel

theorem extend_many {X p q : ℕ} (c : Collision X p q (sensors.map read))
    (ok : ∀ a ∈ extra, fermat (p+2) a = fermat (q+2) a) :
    Collision X p q (extended.map read) := by
  refine ⟨c.toRows,?_⟩
  have tail : extra.map (fun a => fermat (p+2) a) = extra.map (fun a => fermat (q+2) a) :=
    List.map_congr_left ok
  have u := c.agree
  simp only [extended,profile,List.map_append,List.map_map,Function.comp_def,read] at u ⊢
  rw [u,tail]

#print axioms inventory
end ShiftTest.Facts.Table
