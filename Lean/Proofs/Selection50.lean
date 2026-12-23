module
public import GapSelect

@[expose] public section


/-! Search certificate from sieve154/extract.py. -/
namespace PrimeWindows.Gap.Extract.Sites50
open Finset

theorem node0 : Wins 50 ∅ 50 := by
  exact done 50

theorem node24576 : Wins 50 {43,47} 51 := by
  apply joint (U := {43,47}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({43,47} : Finset ℕ).erase 43).erase 47 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 50 ≤ 51+1-(51/43+51/47)).trans h)

theorem node20480 : Wins 50 {41,47} 51 := by
  apply joint (U := {41,47}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({41,47} : Finset ℕ).erase 41).erase 47 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 50 ≤ 51+1-(51/41+51/47)).trans h)

theorem node18432 : Wins 50 {37,47} 51 := by
  apply joint (U := {37,47}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({37,47} : Finset ℕ).erase 37).erase 47 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 50 ≤ 51+1-(51/37+51/47)).trans h)

theorem node30720 : Wins 50 {37,41,43,47} 52 := by
  apply joint (U := {37,41,43}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({37,41,43,47} : Finset ℕ).erase 37).erase 41 = {43,47} by decide]
    intro S h
    exact node24576 S ((by decide : 51 ≤ 52+1-(52/37+52/41)).trans h)
  · unfold Choice
    rw [show (({37,41,43,47} : Finset ℕ).erase 37).erase 43 = {41,47} by decide]
    intro S h
    exact node20480 S ((by decide : 51 ≤ 52+1-(52/37+52/43)).trans h)
  · unfold Choice
    rw [show (({37,41,43,47} : Finset ℕ).erase 41).erase 43 = {37,47} by decide]
    intro S h
    exact node18432 S ((by decide : 51 ≤ 52+1-(52/41+52/43)).trans h)

theorem node17408 : Wins 50 {31,47} 51 := by
  apply joint (U := {31,47}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({31,47} : Finset ℕ).erase 31).erase 47 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 50 ≤ 51+1-(51/31+51/47)).trans h)

theorem node29696 : Wins 50 {31,41,43,47} 52 := by
  apply joint (U := {31,41,43}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({31,41,43,47} : Finset ℕ).erase 31).erase 41 = {43,47} by decide]
    intro S h
    exact node24576 S ((by decide : 51 ≤ 52+1-(52/31+52/41)).trans h)
  · unfold Choice
    rw [show (({31,41,43,47} : Finset ℕ).erase 31).erase 43 = {41,47} by decide]
    intro S h
    exact node20480 S ((by decide : 51 ≤ 52+1-(52/31+52/43)).trans h)
  · unfold Choice
    rw [show (({31,41,43,47} : Finset ℕ).erase 41).erase 43 = {31,47} by decide]
    intro S h
    exact node17408 S ((by decide : 51 ≤ 52+1-(52/41+52/43)).trans h)

theorem node28928 : Wins 50 {23,41,43,47} 53 := by
  apply joint (U := {23,41}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({23,41,43,47} : Finset ℕ).erase 23).erase 41 = {43,47} by decide]
    intro S h
    exact node24576 S ((by decide : 51 ≤ 53+1-(53/23+53/41)).trans h)

theorem node32000 : Wins 50 {23,31,37,41,43,47} 54 := by
  apply joint (U := {23,31,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({23,31,37,41,43,47} : Finset ℕ).erase 23).erase 31 = {37,41,43,47} by decide]
    intro S h
    exact node30720 S ((by decide : 52 ≤ 54+1-(54/23+54/31)).trans h)
  · unfold Choice
    rw [show (({23,31,37,41,43,47} : Finset ℕ).erase 23).erase 37 = {31,41,43,47} by decide]
    intro S h
    exact node29696 S ((by decide : 52 ≤ 54+1-(54/23+54/37)).trans h)
  · unfold Choice
    rw [show (({23,31,37,41,43,47} : Finset ℕ).erase 31).erase 37 = {23,41,43,47} by decide]
    intro S h
    exact node28928 S ((by decide : 53 ≤ 54+1-(54/31+54/37)).trans h)

theorem node32512 : Wins 50 {23,29,31,37,41,43,47} 55 := by
  apply step (p := 29) (n := 54) (by decide) (by decide)
  rw [show ({23,29,31,37,41,43,47} : Finset ℕ).erase 29 = {23,31,37,41,43,47} by decide]
  exact node32000

theorem node28736 : Wins 50 {17,41,43,47} 54 := by
  apply joint (U := {17,41}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,41,43,47} : Finset ℕ).erase 17).erase 41 = {43,47} by decide]
    intro S h
    exact node24576 S ((by decide : 51 ≤ 54+1-(54/17+54/41)).trans h)

theorem node31808 : Wins 50 {17,31,37,41,43,47} 55 := by
  apply joint (U := {17,31,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,31,37,41,43,47} : Finset ℕ).erase 17).erase 31 = {37,41,43,47} by decide]
    intro S h
    exact node30720 S ((by decide : 52 ≤ 55+1-(55/17+55/31)).trans h)
  · unfold Choice
    rw [show (({17,31,37,41,43,47} : Finset ℕ).erase 17).erase 37 = {31,41,43,47} by decide]
    intro S h
    exact node29696 S ((by decide : 52 ≤ 55+1-(55/17+55/37)).trans h)
  · unfold Choice
    rw [show (({17,31,37,41,43,47} : Finset ℕ).erase 31).erase 37 = {17,41,43,47} by decide]
    intro S h
    exact node28736 S ((by decide : 54 ≤ 55+1-(55/31+55/37)).trans h)

theorem node32320 : Wins 50 {17,29,31,37,41,43,47} 56 := by
  apply step (p := 29) (n := 55) (by decide) (by decide)
  rw [show ({17,29,31,37,41,43,47} : Finset ℕ).erase 29 = {17,31,37,41,43,47} by decide]
  exact node31808

theorem node31040 : Wins 50 {17,23,37,41,43,47} 56 := by
  apply joint (U := {17,23}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,23,37,41,43,47} : Finset ℕ).erase 17).erase 23 = {37,41,43,47} by decide]
    intro S h
    exact node30720 S ((by decide : 52 ≤ 56+1-(56/17+56/23)).trans h)

theorem node31552 : Wins 50 {17,23,29,37,41,43,47} 57 := by
  apply step (p := 29) (n := 56) (by decide) (by decide)
  rw [show ({17,23,29,37,41,43,47} : Finset ℕ).erase 29 = {17,23,37,41,43,47} by decide]
  exact node31040

theorem node30016 : Wins 50 {17,23,31,41,43,47} 56 := by
  apply joint (U := {17,23}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,23,31,41,43,47} : Finset ℕ).erase 17).erase 23 = {31,41,43,47} by decide]
    intro S h
    exact node29696 S ((by decide : 52 ≤ 56+1-(56/17+56/23)).trans h)

theorem node30528 : Wins 50 {17,23,29,31,41,43,47} 57 := by
  apply step (p := 29) (n := 56) (by decide) (by decide)
  rw [show ({17,23,29,31,41,43,47} : Finset ℕ).erase 29 = {17,23,31,41,43,47} by decide]
  exact node30016

theorem node28704 : Wins 50 {13,41,43,47} 55 := by
  apply joint (U := {13,41}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,41,43,47} : Finset ℕ).erase 13).erase 41 = {43,47} by decide]
    intro S h
    exact node24576 S ((by decide : 51 ≤ 55+1-(55/13+55/41)).trans h)

theorem node31776 : Wins 50 {13,31,37,41,43,47} 56 := by
  apply joint (U := {13,31,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,31,37,41,43,47} : Finset ℕ).erase 13).erase 31 = {37,41,43,47} by decide]
    intro S h
    exact node30720 S ((by decide : 52 ≤ 56+1-(56/13+56/31)).trans h)
  · unfold Choice
    rw [show (({13,31,37,41,43,47} : Finset ℕ).erase 13).erase 37 = {31,41,43,47} by decide]
    intro S h
    exact node29696 S ((by decide : 52 ≤ 56+1-(56/13+56/37)).trans h)
  · unfold Choice
    rw [show (({13,31,37,41,43,47} : Finset ℕ).erase 31).erase 37 = {13,41,43,47} by decide]
    intro S h
    exact node28704 S ((by decide : 55 ≤ 56+1-(56/31+56/37)).trans h)

theorem node32288 : Wins 50 {13,29,31,37,41,43,47} 57 := by
  apply step (p := 29) (n := 56) (by decide) (by decide)
  rw [show ({13,29,31,37,41,43,47} : Finset ℕ).erase 29 = {13,31,37,41,43,47} by decide]
  exact node31776

theorem node31232 : Wins 50 {29,37,41,43,47} 53 := by
  apply step (p := 29) (n := 52) (by decide) (by decide)
  rw [show ({29,37,41,43,47} : Finset ℕ).erase 29 = {37,41,43,47} by decide]
  exact node30720

theorem node29440 : Wins 50 {23,29,41,43,47} 54 := by
  apply step (p := 29) (n := 53) (by decide) (by decide)
  rw [show ({23,29,41,43,47} : Finset ℕ).erase 29 = {23,41,43,47} by decide]
  exact node28928

theorem node29216 : Wins 50 {13,29,41,43,47} 56 := by
  apply step (p := 29) (n := 55) (by decide) (by decide)
  rw [show ({13,29,41,43,47} : Finset ℕ).erase 29 = {13,41,43,47} by decide]
  exact node28704

theorem node31520 : Wins 50 {13,23,29,37,41,43,47} 58 := by
  apply joint (U := {13,23,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,23,29,37,41,43,47} : Finset ℕ).erase 13).erase 23 = {29,37,41,43,47} by decide]
    intro S h
    exact node31232 S ((by decide : 53 ≤ 58+1-(58/13+58/23)).trans h)
  · unfold Choice
    rw [show (({13,23,29,37,41,43,47} : Finset ℕ).erase 13).erase 37 = {23,29,41,43,47} by decide]
    intro S h
    exact node29440 S ((by decide : 54 ≤ 58+1-(58/13+58/37)).trans h)
  · unfold Choice
    rw [show (({13,23,29,37,41,43,47} : Finset ℕ).erase 23).erase 37 = {13,29,41,43,47} by decide]
    intro S h
    exact node29216 S ((by decide : 56 ≤ 58+1-(58/23+58/37)).trans h)

theorem node30208 : Wins 50 {29,31,41,43,47} 53 := by
  apply step (p := 29) (n := 52) (by decide) (by decide)
  rw [show ({29,31,41,43,47} : Finset ℕ).erase 29 = {31,41,43,47} by decide]
  exact node29696

theorem node16640 : Wins 50 {23,47} 52 := by
  apply joint (U := {23,47}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({23,47} : Finset ℕ).erase 23).erase 47 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 50 ≤ 52+1-(52/23+52/47)).trans h)

theorem node25856 : Wins 50 {23,31,43,47} 53 := by
  apply joint (U := {23,31,43}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({23,31,43,47} : Finset ℕ).erase 23).erase 31 = {43,47} by decide]
    intro S h
    exact node24576 S ((by decide : 51 ≤ 53+1-(53/23+53/31)).trans h)
  · unfold Choice
    rw [show (({23,31,43,47} : Finset ℕ).erase 23).erase 43 = {31,47} by decide]
    intro S h
    exact node17408 S ((by decide : 51 ≤ 53+1-(53/23+53/43)).trans h)
  · unfold Choice
    rw [show (({23,31,43,47} : Finset ℕ).erase 31).erase 43 = {23,47} by decide]
    intro S h
    exact node16640 S ((by decide : 52 ≤ 53+1-(53/31+53/43)).trans h)

theorem node26368 : Wins 50 {23,29,31,43,47} 54 := by
  apply step (p := 29) (n := 53) (by decide) (by decide)
  rw [show ({23,29,31,43,47} : Finset ℕ).erase 29 = {23,31,43,47} by decide]
  exact node25856

theorem node16416 : Wins 50 {13,47} 54 := by
  apply joint (U := {13,47}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,47} : Finset ℕ).erase 13).erase 47 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 50 ≤ 54+1-(54/13+54/47)).trans h)

theorem node25632 : Wins 50 {13,31,43,47} 55 := by
  apply joint (U := {13,31,43}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,31,43,47} : Finset ℕ).erase 13).erase 31 = {43,47} by decide]
    intro S h
    exact node24576 S ((by decide : 51 ≤ 55+1-(55/13+55/31)).trans h)
  · unfold Choice
    rw [show (({13,31,43,47} : Finset ℕ).erase 13).erase 43 = {31,47} by decide]
    intro S h
    exact node17408 S ((by decide : 51 ≤ 55+1-(55/13+55/43)).trans h)
  · unfold Choice
    rw [show (({13,31,43,47} : Finset ℕ).erase 31).erase 43 = {13,47} by decide]
    intro S h
    exact node16416 S ((by decide : 54 ≤ 55+1-(55/31+55/43)).trans h)

theorem node26144 : Wins 50 {13,29,31,43,47} 56 := by
  apply step (p := 29) (n := 55) (by decide) (by decide)
  rw [show ({13,29,31,43,47} : Finset ℕ).erase 29 = {13,31,43,47} by decide]
  exact node25632

theorem node24864 : Wins 50 {13,23,43,47} 56 := by
  apply joint (U := {13,23}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,23,43,47} : Finset ℕ).erase 13).erase 23 = {43,47} by decide]
    intro S h
    exact node24576 S ((by decide : 51 ≤ 56+1-(56/13+56/23)).trans h)

theorem node25376 : Wins 50 {13,23,29,43,47} 57 := by
  apply step (p := 29) (n := 56) (by decide) (by decide)
  rw [show ({13,23,29,43,47} : Finset ℕ).erase 29 = {13,23,43,47} by decide]
  exact node24864

theorem node30496 : Wins 50 {13,23,29,31,41,43,47} 58 := by
  apply joint (U := {13,23,31,41}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,23,29,31,41,43,47} : Finset ℕ).erase 13).erase 23 = {29,31,41,43,47} by decide]
    intro S h
    exact node30208 S ((by decide : 53 ≤ 58+1-(58/13+58/23)).trans h)
  · unfold Choice
    rw [show (({13,23,29,31,41,43,47} : Finset ℕ).erase 13).erase 31 = {23,29,41,43,47} by decide]
    intro S h
    exact node29440 S ((by decide : 54 ≤ 58+1-(58/13+58/31)).trans h)
  · unfold Choice
    rw [show (({13,23,29,31,41,43,47} : Finset ℕ).erase 13).erase 41 = {23,29,31,43,47} by decide]
    intro S h
    exact node26368 S ((by decide : 54 ≤ 58+1-(58/13+58/41)).trans h)
  · unfold Choice
    rw [show (({13,23,29,31,41,43,47} : Finset ℕ).erase 23).erase 31 = {13,29,41,43,47} by decide]
    intro S h
    exact node29216 S ((by decide : 56 ≤ 58+1-(58/23+58/31)).trans h)
  · unfold Choice
    rw [show (({13,23,29,31,41,43,47} : Finset ℕ).erase 23).erase 41 = {13,29,31,43,47} by decide]
    intro S h
    exact node26144 S ((by decide : 56 ≤ 58+1-(58/23+58/41)).trans h)
  · unfold Choice
    rw [show (({13,23,29,31,41,43,47} : Finset ℕ).erase 31).erase 41 = {13,23,29,43,47} by decide]
    intro S h
    exact node25376 S ((by decide : 57 ≤ 58+1-(58/31+58/41)).trans h)

theorem node29248 : Wins 50 {17,29,41,43,47} 55 := by
  apply step (p := 29) (n := 54) (by decide) (by decide)
  rw [show ({17,29,41,43,47} : Finset ℕ).erase 29 = {17,41,43,47} by decide]
  exact node28736

theorem node31328 : Wins 50 {13,17,29,37,41,43,47} 59 := by
  apply joint (U := {13,17,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,29,37,41,43,47} : Finset ℕ).erase 13).erase 17 = {29,37,41,43,47} by decide]
    intro S h
    exact node31232 S ((by decide : 53 ≤ 59+1-(59/13+59/17)).trans h)
  · unfold Choice
    rw [show (({13,17,29,37,41,43,47} : Finset ℕ).erase 13).erase 37 = {17,29,41,43,47} by decide]
    intro S h
    exact node29248 S ((by decide : 55 ≤ 59+1-(59/13+59/37)).trans h)
  · unfold Choice
    rw [show (({13,17,29,37,41,43,47} : Finset ℕ).erase 17).erase 37 = {13,29,41,43,47} by decide]
    intro S h
    exact node29216 S ((by decide : 56 ≤ 59+1-(59/17+59/37)).trans h)

theorem node16448 : Wins 50 {17,47} 53 := by
  apply joint (U := {17,47}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,47} : Finset ℕ).erase 17).erase 47 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 50 ≤ 53+1-(53/17+53/47)).trans h)

theorem node25664 : Wins 50 {17,31,43,47} 54 := by
  apply joint (U := {17,31,43}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,31,43,47} : Finset ℕ).erase 17).erase 31 = {43,47} by decide]
    intro S h
    exact node24576 S ((by decide : 51 ≤ 54+1-(54/17+54/31)).trans h)
  · unfold Choice
    rw [show (({17,31,43,47} : Finset ℕ).erase 17).erase 43 = {31,47} by decide]
    intro S h
    exact node17408 S ((by decide : 51 ≤ 54+1-(54/17+54/43)).trans h)
  · unfold Choice
    rw [show (({17,31,43,47} : Finset ℕ).erase 31).erase 43 = {17,47} by decide]
    intro S h
    exact node16448 S ((by decide : 53 ≤ 54+1-(54/31+54/43)).trans h)

theorem node26176 : Wins 50 {17,29,31,43,47} 55 := by
  apply step (p := 29) (n := 54) (by decide) (by decide)
  rw [show ({17,29,31,43,47} : Finset ℕ).erase 29 = {17,31,43,47} by decide]
  exact node25664

theorem node25088 : Wins 50 {29,43,47} 52 := by
  apply step (p := 29) (n := 51) (by decide) (by decide)
  rw [show ({29,43,47} : Finset ℕ).erase 29 = {43,47} by decide]
  exact node24576

theorem node16960 : Wins 50 {17,29,47} 54 := by
  apply step (p := 29) (n := 53) (by decide) (by decide)
  rw [show ({17,29,47} : Finset ℕ).erase 29 = {17,47} by decide]
  exact node16448

theorem node16928 : Wins 50 {13,29,47} 55 := by
  apply step (p := 29) (n := 54) (by decide) (by decide)
  rw [show ({13,29,47} : Finset ℕ).erase 29 = {13,47} by decide]
  exact node16416

theorem node25184 : Wins 50 {13,17,29,43,47} 58 := by
  apply joint (U := {13,17,43}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,29,43,47} : Finset ℕ).erase 13).erase 17 = {29,43,47} by decide]
    intro S h
    exact node25088 S ((by decide : 52 ≤ 58+1-(58/13+58/17)).trans h)
  · unfold Choice
    rw [show (({13,17,29,43,47} : Finset ℕ).erase 13).erase 43 = {17,29,47} by decide]
    intro S h
    exact node16960 S ((by decide : 54 ≤ 58+1-(58/13+58/43)).trans h)
  · unfold Choice
    rw [show (({13,17,29,43,47} : Finset ℕ).erase 17).erase 43 = {13,29,47} by decide]
    intro S h
    exact node16928 S ((by decide : 55 ≤ 58+1-(58/17+58/43)).trans h)

theorem node30304 : Wins 50 {13,17,29,31,41,43,47} 59 := by
  apply joint (U := {13,17,31,41}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,29,31,41,43,47} : Finset ℕ).erase 13).erase 17 = {29,31,41,43,47} by decide]
    intro S h
    exact node30208 S ((by decide : 53 ≤ 59+1-(59/13+59/17)).trans h)
  · unfold Choice
    rw [show (({13,17,29,31,41,43,47} : Finset ℕ).erase 13).erase 31 = {17,29,41,43,47} by decide]
    intro S h
    exact node29248 S ((by decide : 55 ≤ 59+1-(59/13+59/31)).trans h)
  · unfold Choice
    rw [show (({13,17,29,31,41,43,47} : Finset ℕ).erase 13).erase 41 = {17,29,31,43,47} by decide]
    intro S h
    exact node26176 S ((by decide : 55 ≤ 59+1-(59/13+59/41)).trans h)
  · unfold Choice
    rw [show (({13,17,29,31,41,43,47} : Finset ℕ).erase 17).erase 31 = {13,29,41,43,47} by decide]
    intro S h
    exact node29216 S ((by decide : 56 ≤ 59+1-(59/17+59/31)).trans h)
  · unfold Choice
    rw [show (({13,17,29,31,41,43,47} : Finset ℕ).erase 17).erase 41 = {13,29,31,43,47} by decide]
    intro S h
    exact node26144 S ((by decide : 56 ≤ 59+1-(59/17+59/41)).trans h)
  · unfold Choice
    rw [show (({13,17,29,31,41,43,47} : Finset ℕ).erase 31).erase 41 = {13,17,29,43,47} by decide]
    intro S h
    exact node25184 S ((by decide : 58 ≤ 59+1-(59/31+59/41)).trans h)

theorem node29536 : Wins 50 {13,17,23,29,41,43,47} 60 := by
  apply joint (U := {13,17,23}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,23,29,41,43,47} : Finset ℕ).erase 13).erase 17 = {23,29,41,43,47} by decide]
    intro S h
    exact node29440 S ((by decide : 54 ≤ 60+1-(60/13+60/17)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,41,43,47} : Finset ℕ).erase 13).erase 23 = {17,29,41,43,47} by decide]
    intro S h
    exact node29248 S ((by decide : 55 ≤ 60+1-(60/13+60/23)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,41,43,47} : Finset ℕ).erase 17).erase 23 = {13,29,41,43,47} by decide]
    intro S h
    exact node29216 S ((by decide : 56 ≤ 60+1-(60/17+60/23)).trans h)

theorem node32608 : Wins 50 {13,17,23,29,31,37,41,43,47} 61 := by
  apply joint (U := {13,17,23,31,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,23,29,31,37,41,43,47} : Finset ℕ).erase 13).erase 17 = {23,29,31,37,41,43,47} by decide]
    intro S h
    exact node32512 S ((by decide : 55 ≤ 61+1-(61/13+61/17)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37,41,43,47} : Finset ℕ).erase 13).erase 23 = {17,29,31,37,41,43,47} by decide]
    intro S h
    exact node32320 S ((by decide : 56 ≤ 61+1-(61/13+61/23)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37,41,43,47} : Finset ℕ).erase 13).erase 31 = {17,23,29,37,41,43,47} by decide]
    intro S h
    exact node31552 S ((by decide : 57 ≤ 61+1-(61/13+61/31)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37,41,43,47} : Finset ℕ).erase 13).erase 37 = {17,23,29,31,41,43,47} by decide]
    intro S h
    exact node30528 S ((by decide : 57 ≤ 61+1-(61/13+61/37)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37,41,43,47} : Finset ℕ).erase 17).erase 23 = {13,29,31,37,41,43,47} by decide]
    intro S h
    exact node32288 S ((by decide : 57 ≤ 61+1-(61/17+61/23)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37,41,43,47} : Finset ℕ).erase 17).erase 31 = {13,23,29,37,41,43,47} by decide]
    intro S h
    exact node31520 S ((by decide : 58 ≤ 61+1-(61/17+61/31)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37,41,43,47} : Finset ℕ).erase 17).erase 37 = {13,23,29,31,41,43,47} by decide]
    intro S h
    exact node30496 S ((by decide : 58 ≤ 61+1-(61/17+61/37)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37,41,43,47} : Finset ℕ).erase 23).erase 31 = {13,17,29,37,41,43,47} by decide]
    intro S h
    exact node31328 S ((by decide : 59 ≤ 61+1-(61/23+61/31)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37,41,43,47} : Finset ℕ).erase 23).erase 37 = {13,17,29,31,41,43,47} by decide]
    intro S h
    exact node30304 S ((by decide : 59 ≤ 61+1-(61/23+61/37)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37,41,43,47} : Finset ℕ).erase 31).erase 37 = {13,17,23,29,41,43,47} by decide]
    intro S h
    exact node29536 S ((by decide : 60 ≤ 61+1-(61/31+61/37)).trans h)

theorem node28672 : Wins 50 {41,43,47} 52 := by
  apply step (p := 41) (n := 51) (by decide) (by decide)
  rw [show ({41,43,47} : Finset ℕ).erase 41 = {43,47} by decide]
  exact node24576

theorem node20992 : Wins 50 {29,41,47} 52 := by
  apply step (p := 29) (n := 51) (by decide) (by decide)
  rw [show ({29,41,47} : Finset ℕ).erase 29 = {41,47} by decide]
  exact node20480

theorem node24704 : Wins 50 {19,43,47} 53 := by
  apply step (p := 19) (n := 51) (by decide) (by decide)
  rw [show ({19,43,47} : Finset ℕ).erase 19 = {43,47} by decide]
  exact node24576

theorem node20608 : Wins 50 {19,41,47} 53 := by
  apply step (p := 19) (n := 51) (by decide) (by decide)
  rw [show ({19,41,47} : Finset ℕ).erase 19 = {41,47} by decide]
  exact node20480

theorem node16384 : Wins 50 {47} 51 := by
  apply step (p := 47) (n := 50) (by decide) (by decide)
  rw [show ({47} : Finset ℕ).erase 47 = ∅ by decide]
  exact node0

theorem node512 : Wins 50 {29} 51 := by
  apply step (p := 29) (n := 50) (by decide) (by decide)
  rw [show ({29} : Finset ℕ).erase 29 = ∅ by decide]
  exact node0

theorem node128 : Wins 50 {19} 52 := by
  apply step (p := 19) (n := 50) (by decide) (by decide)
  rw [show ({19} : Finset ℕ).erase 19 = ∅ by decide]
  exact node0

theorem node17024 : Wins 50 {19,29,47} 53 := by
  apply joint (U := {19,29,47}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({19,29,47} : Finset ℕ).erase 19).erase 29 = {47} by decide]
    intro S h
    exact node16384 S ((by decide : 51 ≤ 53+1-(53/19+53/29)).trans h)
  · unfold Choice
    rw [show (({19,29,47} : Finset ℕ).erase 19).erase 47 = {29} by decide]
    intro S h
    exact node512 S ((by decide : 51 ≤ 53+1-(53/19+53/47)).trans h)
  · unfold Choice
    rw [show (({19,29,47} : Finset ℕ).erase 29).erase 47 = {19} by decide]
    intro S h
    exact node128 S ((by decide : 52 ≤ 53+1-(53/29+53/47)).trans h)

theorem node29312 : Wins 50 {19,29,41,43,47} 54 := by
  apply joint (U := {19,29,41,43}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({19,29,41,43,47} : Finset ℕ).erase 19).erase 29 = {41,43,47} by decide]
    intro S h
    exact node28672 S ((by decide : 52 ≤ 54+1-(54/19+54/29)).trans h)
  · unfold Choice
    rw [show (({19,29,41,43,47} : Finset ℕ).erase 19).erase 41 = {29,43,47} by decide]
    intro S h
    exact node25088 S ((by decide : 52 ≤ 54+1-(54/19+54/41)).trans h)
  · unfold Choice
    rw [show (({19,29,41,43,47} : Finset ℕ).erase 19).erase 43 = {29,41,47} by decide]
    intro S h
    exact node20992 S ((by decide : 52 ≤ 54+1-(54/19+54/43)).trans h)
  · unfold Choice
    rw [show (({19,29,41,43,47} : Finset ℕ).erase 29).erase 41 = {19,43,47} by decide]
    intro S h
    exact node24704 S ((by decide : 53 ≤ 54+1-(54/29+54/41)).trans h)
  · unfold Choice
    rw [show (({19,29,41,43,47} : Finset ℕ).erase 29).erase 43 = {19,41,47} by decide]
    intro S h
    exact node20608 S ((by decide : 53 ≤ 54+1-(54/29+54/43)).trans h)
  · unfold Choice
    rw [show (({19,29,41,43,47} : Finset ℕ).erase 41).erase 43 = {19,29,47} by decide]
    intro S h
    exact node17024 S ((by decide : 53 ≤ 54+1-(54/41+54/43)).trans h)

theorem node24832 : Wins 50 {23,43,47} 53 := by
  apply step (p := 23) (n := 51) (by decide) (by decide)
  rw [show ({23,43,47} : Finset ℕ).erase 23 = {43,47} by decide]
  exact node24576

theorem node17152 : Wins 50 {23,29,47} 53 := by
  apply step (p := 29) (n := 52) (by decide) (by decide)
  rw [show ({23,29,47} : Finset ℕ).erase 29 = {23,47} by decide]
  exact node16640

theorem node16768 : Wins 50 {19,23,47} 54 := by
  apply step (p := 19) (n := 52) (by decide) (by decide)
  rw [show ({19,23,47} : Finset ℕ).erase 19 = {23,47} by decide]
  exact node16640

theorem node25472 : Wins 50 {19,23,29,43,47} 55 := by
  apply joint (U := {19,23,29,43}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({19,23,29,43,47} : Finset ℕ).erase 19).erase 23 = {29,43,47} by decide]
    intro S h
    exact node25088 S ((by decide : 52 ≤ 55+1-(55/19+55/23)).trans h)
  · unfold Choice
    rw [show (({19,23,29,43,47} : Finset ℕ).erase 19).erase 29 = {23,43,47} by decide]
    intro S h
    exact node24832 S ((by decide : 53 ≤ 55+1-(55/19+55/29)).trans h)
  · unfold Choice
    rw [show (({19,23,29,43,47} : Finset ℕ).erase 19).erase 43 = {23,29,47} by decide]
    intro S h
    exact node17152 S ((by decide : 53 ≤ 55+1-(55/19+55/43)).trans h)
  · unfold Choice
    rw [show (({19,23,29,43,47} : Finset ℕ).erase 23).erase 29 = {19,43,47} by decide]
    intro S h
    exact node24704 S ((by decide : 53 ≤ 55+1-(55/23+55/29)).trans h)
  · unfold Choice
    rw [show (({19,23,29,43,47} : Finset ℕ).erase 23).erase 43 = {19,29,47} by decide]
    intro S h
    exact node17024 S ((by decide : 53 ≤ 55+1-(55/23+55/43)).trans h)
  · unfold Choice
    rw [show (({19,23,29,43,47} : Finset ℕ).erase 29).erase 43 = {19,23,47} by decide]
    intro S h
    exact node16768 S ((by decide : 54 ≤ 55+1-(55/29+55/43)).trans h)

theorem node24640 : Wins 50 {17,43,47} 54 := by
  apply step (p := 17) (n := 51) (by decide) (by decide)
  rw [show ({17,43,47} : Finset ℕ).erase 17 = {43,47} by decide]
  exact node24576

theorem node16576 : Wins 50 {17,19,47} 55 := by
  apply step (p := 19) (n := 53) (by decide) (by decide)
  rw [show ({17,19,47} : Finset ℕ).erase 19 = {17,47} by decide]
  exact node16448

theorem node25280 : Wins 50 {17,19,29,43,47} 56 := by
  apply joint (U := {17,19,29,43}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,19,29,43,47} : Finset ℕ).erase 17).erase 19 = {29,43,47} by decide]
    intro S h
    exact node25088 S ((by decide : 52 ≤ 56+1-(56/17+56/19)).trans h)
  · unfold Choice
    rw [show (({17,19,29,43,47} : Finset ℕ).erase 17).erase 29 = {19,43,47} by decide]
    intro S h
    exact node24704 S ((by decide : 53 ≤ 56+1-(56/17+56/29)).trans h)
  · unfold Choice
    rw [show (({17,19,29,43,47} : Finset ℕ).erase 17).erase 43 = {19,29,47} by decide]
    intro S h
    exact node17024 S ((by decide : 53 ≤ 56+1-(56/17+56/43)).trans h)
  · unfold Choice
    rw [show (({17,19,29,43,47} : Finset ℕ).erase 19).erase 29 = {17,43,47} by decide]
    intro S h
    exact node24640 S ((by decide : 54 ≤ 56+1-(56/19+56/29)).trans h)
  · unfold Choice
    rw [show (({17,19,29,43,47} : Finset ℕ).erase 19).erase 43 = {17,29,47} by decide]
    intro S h
    exact node16960 S ((by decide : 54 ≤ 56+1-(56/19+56/43)).trans h)
  · unfold Choice
    rw [show (({17,19,29,43,47} : Finset ℕ).erase 29).erase 43 = {17,19,47} by decide]
    intro S h
    exact node16576 S ((by decide : 55 ≤ 56+1-(56/29+56/43)).trans h)

theorem node29632 : Wins 50 {17,19,23,29,41,43,47} 58 := by
  apply joint (U := {17,23,41}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,19,23,29,41,43,47} : Finset ℕ).erase 17).erase 23 = {19,29,41,43,47} by decide]
    intro S h
    exact node29312 S ((by decide : 54 ≤ 58+1-(58/17+58/23)).trans h)
  · unfold Choice
    rw [show (({17,19,23,29,41,43,47} : Finset ℕ).erase 17).erase 41 = {19,23,29,43,47} by decide]
    intro S h
    exact node25472 S ((by decide : 55 ≤ 58+1-(58/17+58/41)).trans h)
  · unfold Choice
    rw [show (({17,19,23,29,41,43,47} : Finset ℕ).erase 23).erase 41 = {17,19,29,43,47} by decide]
    intro S h
    exact node25280 S ((by decide : 56 ≤ 58+1-(58/23+58/41)).trans h)

theorem node30656 : Wins 50 {17,19,23,29,31,41,43,47} 59 := by
  apply step (p := 31) (n := 58) (by decide) (by decide)
  rw [show ({17,19,23,29,31,41,43,47} : Finset ℕ).erase 31 = {17,19,23,29,41,43,47} by decide]
  exact node29632

theorem node30688 : Wins 50 {13,17,19,23,29,31,41,43,47} 63 := by
  apply step (p := 13) (n := 59) (by decide) (by decide)
  rw [show ({13,17,19,23,29,31,41,43,47} : Finset ℕ).erase 13 = {17,19,23,29,31,41,43,47} by decide]
  exact node30656

theorem node30512 : Wins 50 {11,13,23,29,31,41,43,47} 63 := by
  apply step (p := 11) (n := 58) (by decide) (by decide)
  rw [show ({11,13,23,29,31,41,43,47} : Finset ℕ).erase 11 = {13,23,29,31,41,43,47} by decide]
  exact node30496

theorem node30576 : Wins 50 {11,13,17,23,29,31,41,43,47} 66 := by
  apply step (p := 17) (n := 63) (by decide) (by decide)
  rw [show ({11,13,17,23,29,31,41,43,47} : Finset ℕ).erase 17 = {11,13,23,29,31,41,43,47} by decide]
  exact node30512

theorem node32752 : Wins 50 {11,13,17,19,23,29,31,37,41,43,47} 69 := by
  apply joint (U := {11,19,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ).erase 11).erase 19 = {13,17,23,29,31,37,41,43,47} by decide]
    intro S h
    exact node32608 S ((by decide : 61 ≤ 69+1-(69/11+69/19)).trans h)
  · unfold Choice
    rw [show (({11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ).erase 11).erase 37 = {13,17,19,23,29,31,41,43,47} by decide]
    intro S h
    exact node30688 S ((by decide : 63 ≤ 69+1-(69/11+69/37)).trans h)
  · unfold Choice
    rw [show (({11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ).erase 19).erase 37 = {11,13,17,23,29,31,41,43,47} by decide]
    intro S h
    exact node30576 S ((by decide : 66 ≤ 69+1-(69/19+69/37)).trans h)

theorem node32760 : Wins 50 {7,11,13,17,19,23,29,31,37,41,43,47} 80 := by
  apply step (p := 7) (n := 69) (by decide) (by decide)
  rw [show ({7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ).erase 7 = {11,13,17,19,23,29,31,37,41,43,47} by decide]
  exact node32752

theorem node32764 : Wins 50 {5,7,11,13,17,19,23,29,31,37,41,43,47} 99 := by
  apply step (p := 5) (n := 80) (by decide) (by decide)
  rw [show ({5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ).erase 5 = {7,11,13,17,19,23,29,31,37,41,43,47} by decide]
  exact node32760

theorem node32766 : Wins 50 {3,5,7,11,13,17,19,23,29,31,37,41,43,47} 148 := by
  apply step (p := 3) (n := 99) (by decide) (by decide)
  rw [show ({3,5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ).erase 3 = {5,7,11,13,17,19,23,29,31,37,41,43,47} by decide]
  exact node32764

theorem node32767 : Wins 50 {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47} 295 := by
  apply step (p := 2) (n := 148) (by decide) (by decide)
  rw [show ({2,3,5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ).erase 2 = {3,5,7,11,13,17,19,23,29,31,37,41,43,47} by decide]
  exact node32766

theorem select (S : Finset ℕ) (h : 295 ≤ S.card) :
    ∃ H ⊆ S, H.card = 50 ∧ Admissible H :=
  finish node32767 (by decide +kernel) S h


end PrimeWindows.Gap.Extract.Sites50
