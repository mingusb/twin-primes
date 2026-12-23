module
public import GapSelect

@[expose] public section


/-! Search certificate from sieve154/extract.py. -/
namespace PrimeWindows.Gap.Extract.Sites34
open Finset

theorem node0 : Wins 34 ∅ 34 := by
  exact done 34

theorem node1536 : Wins 34 {29,31} 35 := by
  apply joint (U := {29,31}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({29,31} : Finset ℕ).erase 29).erase 31 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 34 ≤ 35+1-(35/29+35/31)).trans h)

theorem node1664 : Wins 34 {19,29,31} 36 := by
  apply step (p := 19) (n := 35) (by decide) (by decide)
  rw [show ({19,29,31} : Finset ℕ).erase 19 = {29,31} by decide]
  exact node1536

theorem node1696 : Wins 34 {13,19,29,31} 38 := by
  apply step (p := 13) (n := 36) (by decide) (by decide)
  rw [show ({13,19,29,31} : Finset ℕ).erase 13 = {19,29,31} by decide]
  exact node1664

theorem node1280 : Wins 34 {23,31} 35 := by
  apply joint (U := {23,31}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({23,31} : Finset ℕ).erase 23).erase 31 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 34 ≤ 35+1-(35/23+35/31)).trans h)

theorem node1408 : Wins 34 {19,23,31} 36 := by
  apply step (p := 19) (n := 35) (by decide) (by decide)
  rw [show ({19,23,31} : Finset ℕ).erase 19 = {23,31} by decide]
  exact node1280

theorem node1440 : Wins 34 {13,19,23,31} 38 := by
  apply step (p := 13) (n := 36) (by decide) (by decide)
  rw [show ({13,19,23,31} : Finset ℕ).erase 13 = {19,23,31} by decide]
  exact node1408

theorem node128 : Wins 34 {19} 35 := by
  apply step (p := 19) (n := 34) (by decide) (by decide)
  rw [show ({19} : Finset ℕ).erase 19 = ∅ by decide]
  exact node0

theorem node160 : Wins 34 {13,19} 37 := by
  apply step (p := 13) (n := 35) (by decide) (by decide)
  rw [show ({13,19} : Finset ℕ).erase 13 = {19} by decide]
  exact node128

theorem node1248 : Wins 34 {13,17,19,31} 39 := by
  apply joint (U := {17,31}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,19,31} : Finset ℕ).erase 17).erase 31 = {13,19} by decide]
    intro S h
    exact node160 S ((by decide : 37 ≤ 39+1-(39/17+39/31)).trans h)

theorem node2016 : Wins 34 {13,17,19,23,29,31} 40 := by
  apply joint (U := {17,23,29}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,19,23,29,31} : Finset ℕ).erase 17).erase 23 = {13,19,29,31} by decide]
    intro S h
    exact node1696 S ((by decide : 38 ≤ 40+1-(40/17+40/23)).trans h)
  · unfold Choice
    rw [show (({13,17,19,23,29,31} : Finset ℕ).erase 17).erase 29 = {13,19,23,31} by decide]
    intro S h
    exact node1440 S ((by decide : 38 ≤ 40+1-(40/17+40/29)).trans h)
  · unfold Choice
    rw [show (({13,17,19,23,29,31} : Finset ℕ).erase 23).erase 29 = {13,17,19,31} by decide]
    intro S h
    exact node1248 S ((by decide : 39 ≤ 40+1-(40/23+40/29)).trans h)

theorem node2032 : Wins 34 {11,13,17,19,23,29,31} 43 := by
  apply step (p := 11) (n := 40) (by decide) (by decide)
  rw [show ({11,13,17,19,23,29,31} : Finset ℕ).erase 11 = {13,17,19,23,29,31} by decide]
  exact node2016

theorem node2036 : Wins 34 {5,11,13,17,19,23,29,31} 53 := by
  apply step (p := 5) (n := 43) (by decide) (by decide)
  rw [show ({5,11,13,17,19,23,29,31} : Finset ℕ).erase 5 = {11,13,17,19,23,29,31} by decide]
  exact node2032

theorem node2044 : Wins 34 {5,7,11,13,17,19,23,29,31} 61 := by
  apply step (p := 7) (n := 53) (by decide) (by decide)
  rw [show ({5,7,11,13,17,19,23,29,31} : Finset ℕ).erase 7 = {5,11,13,17,19,23,29,31} by decide]
  exact node2036

theorem node2046 : Wins 34 {3,5,7,11,13,17,19,23,29,31} 91 := by
  apply step (p := 3) (n := 61) (by decide) (by decide)
  rw [show ({3,5,7,11,13,17,19,23,29,31} : Finset ℕ).erase 3 = {5,7,11,13,17,19,23,29,31} by decide]
  exact node2044

theorem node2047 : Wins 34 {2,3,5,7,11,13,17,19,23,29,31} 181 := by
  apply step (p := 2) (n := 91) (by decide) (by decide)
  rw [show ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ).erase 2 = {3,5,7,11,13,17,19,23,29,31} by decide]
  exact node2046

theorem select (S : Finset ℕ) (h : 181 ≤ S.card) :
    ∃ H ⊆ S, H.card = 34 ∧ Admissible H :=
  finish node2047 (by decide +kernel) S h

#print axioms select
end PrimeWindows.Gap.Extract.Sites34
