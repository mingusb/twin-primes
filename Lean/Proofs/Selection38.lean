module
public import GapSelect

@[expose] public section


/-! Search certificate from sieve154/extract.py. -/
namespace PrimeWindows.Gap.Extract.Sites38
open Finset

theorem node0 : Wins 38 ∅ 38 := by
  exact done 38

theorem node3072 : Wins 38 {31,37} 39 := by
  apply joint (U := {31,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({31,37} : Finset ℕ).erase 31).erase 37 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 38 ≤ 39+1-(39/31+39/37)).trans h)

theorem node2560 : Wins 38 {29,37} 39 := by
  apply joint (U := {29,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({29,37} : Finset ℕ).erase 29).erase 37 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 38 ≤ 39+1-(39/29+39/37)).trans h)

theorem node2304 : Wins 38 {23,37} 39 := by
  apply joint (U := {23,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({23,37} : Finset ℕ).erase 23).erase 37 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 38 ≤ 39+1-(39/23+39/37)).trans h)

theorem node3840 : Wins 38 {23,29,31,37} 40 := by
  apply joint (U := {23,29,31}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({23,29,31,37} : Finset ℕ).erase 23).erase 29 = {31,37} by decide]
    intro S h
    exact node3072 S ((by decide : 39 ≤ 40+1-(40/23+40/29)).trans h)
  · unfold Choice
    rw [show (({23,29,31,37} : Finset ℕ).erase 23).erase 31 = {29,37} by decide]
    intro S h
    exact node2560 S ((by decide : 39 ≤ 40+1-(40/23+40/31)).trans h)
  · unfold Choice
    rw [show (({23,29,31,37} : Finset ℕ).erase 29).erase 31 = {23,37} by decide]
    intro S h
    exact node2304 S ((by decide : 39 ≤ 40+1-(40/29+40/31)).trans h)

theorem node2112 : Wins 38 {17,37} 40 := by
  apply joint (U := {17,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,37} : Finset ℕ).erase 17).erase 37 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 38 ≤ 40+1-(40/17+40/37)).trans h)

theorem node3648 : Wins 38 {17,29,31,37} 41 := by
  apply joint (U := {17,29,31}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,29,31,37} : Finset ℕ).erase 17).erase 29 = {31,37} by decide]
    intro S h
    exact node3072 S ((by decide : 39 ≤ 41+1-(41/17+41/29)).trans h)
  · unfold Choice
    rw [show (({17,29,31,37} : Finset ℕ).erase 17).erase 31 = {29,37} by decide]
    intro S h
    exact node2560 S ((by decide : 39 ≤ 41+1-(41/17+41/31)).trans h)
  · unfold Choice
    rw [show (({17,29,31,37} : Finset ℕ).erase 29).erase 31 = {17,37} by decide]
    intro S h
    exact node2112 S ((by decide : 40 ≤ 41+1-(41/29+41/31)).trans h)

theorem node3392 : Wins 38 {17,23,31,37} 41 := by
  apply joint (U := {17,23,31}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,23,31,37} : Finset ℕ).erase 17).erase 23 = {31,37} by decide]
    intro S h
    exact node3072 S ((by decide : 39 ≤ 41+1-(41/17+41/23)).trans h)
  · unfold Choice
    rw [show (({17,23,31,37} : Finset ℕ).erase 17).erase 31 = {23,37} by decide]
    intro S h
    exact node2304 S ((by decide : 39 ≤ 41+1-(41/17+41/31)).trans h)
  · unfold Choice
    rw [show (({17,23,31,37} : Finset ℕ).erase 23).erase 31 = {17,37} by decide]
    intro S h
    exact node2112 S ((by decide : 40 ≤ 41+1-(41/23+41/31)).trans h)

theorem node3616 : Wins 38 {13,29,31,37} 42 := by
  apply joint (U := {13,29}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,29,31,37} : Finset ℕ).erase 13).erase 29 = {31,37} by decide]
    intro S h
    exact node3072 S ((by decide : 39 ≤ 42+1-(42/13+42/29)).trans h)

theorem node2080 : Wins 38 {13,37} 41 := by
  apply joint (U := {13,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,37} : Finset ℕ).erase 13).erase 37 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 38 ≤ 41+1-(41/13+41/37)).trans h)

theorem node3360 : Wins 38 {13,23,31,37} 42 := by
  apply joint (U := {13,23,31}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,23,31,37} : Finset ℕ).erase 13).erase 23 = {31,37} by decide]
    intro S h
    exact node3072 S ((by decide : 39 ≤ 42+1-(42/13+42/23)).trans h)
  · unfold Choice
    rw [show (({13,23,31,37} : Finset ℕ).erase 13).erase 31 = {23,37} by decide]
    intro S h
    exact node2304 S ((by decide : 39 ≤ 42+1-(42/13+42/31)).trans h)
  · unfold Choice
    rw [show (({13,23,31,37} : Finset ℕ).erase 23).erase 31 = {13,37} by decide]
    intro S h
    exact node2080 S ((by decide : 41 ≤ 42+1-(42/23+42/31)).trans h)

theorem node3168 : Wins 38 {13,17,31,37} 43 := by
  apply joint (U := {13,17,31}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,31,37} : Finset ℕ).erase 13).erase 17 = {31,37} by decide]
    intro S h
    exact node3072 S ((by decide : 39 ≤ 43+1-(43/13+43/17)).trans h)
  · unfold Choice
    rw [show (({13,17,31,37} : Finset ℕ).erase 13).erase 31 = {17,37} by decide]
    intro S h
    exact node2112 S ((by decide : 40 ≤ 43+1-(43/13+43/31)).trans h)
  · unfold Choice
    rw [show (({13,17,31,37} : Finset ℕ).erase 17).erase 31 = {13,37} by decide]
    intro S h
    exact node2080 S ((by decide : 41 ≤ 43+1-(43/17+43/31)).trans h)

theorem node3936 : Wins 38 {13,17,23,29,31,37} 44 := by
  apply joint (U := {13,17,23,29}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,23,29,31,37} : Finset ℕ).erase 13).erase 17 = {23,29,31,37} by decide]
    intro S h
    exact node3840 S ((by decide : 40 ≤ 44+1-(44/13+44/17)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37} : Finset ℕ).erase 13).erase 23 = {17,29,31,37} by decide]
    intro S h
    exact node3648 S ((by decide : 41 ≤ 44+1-(44/13+44/23)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37} : Finset ℕ).erase 13).erase 29 = {17,23,31,37} by decide]
    intro S h
    exact node3392 S ((by decide : 41 ≤ 44+1-(44/13+44/29)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37} : Finset ℕ).erase 17).erase 23 = {13,29,31,37} by decide]
    intro S h
    exact node3616 S ((by decide : 42 ≤ 44+1-(44/17+44/23)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37} : Finset ℕ).erase 17).erase 29 = {13,23,31,37} by decide]
    intro S h
    exact node3360 S ((by decide : 42 ≤ 44+1-(44/17+44/29)).trans h)
  · unfold Choice
    rw [show (({13,17,23,29,31,37} : Finset ℕ).erase 23).erase 29 = {13,17,31,37} by decide]
    intro S h
    exact node3168 S ((by decide : 43 ≤ 44+1-(44/23+44/29)).trans h)

theorem node2176 : Wins 38 {19,37} 40 := by
  apply joint (U := {19,37}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({19,37} : Finset ℕ).erase 19).erase 37 = ∅ by decide]
    intro S h
    exact node0 S ((by decide : 38 ≤ 40+1-(40/19+40/37)).trans h)

theorem node3456 : Wins 38 {19,23,31,37} 41 := by
  apply joint (U := {19,23,31}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({19,23,31,37} : Finset ℕ).erase 19).erase 23 = {31,37} by decide]
    intro S h
    exact node3072 S ((by decide : 39 ≤ 41+1-(41/19+41/23)).trans h)
  · unfold Choice
    rw [show (({19,23,31,37} : Finset ℕ).erase 19).erase 31 = {23,37} by decide]
    intro S h
    exact node2304 S ((by decide : 39 ≤ 41+1-(41/19+41/31)).trans h)
  · unfold Choice
    rw [show (({19,23,31,37} : Finset ℕ).erase 23).erase 31 = {19,37} by decide]
    intro S h
    exact node2176 S ((by decide : 40 ≤ 41+1-(41/23+41/31)).trans h)

theorem node3552 : Wins 38 {13,17,19,23,31,37} 45 := by
  apply joint (U := {13,17,19}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,19,23,31,37} : Finset ℕ).erase 13).erase 17 = {19,23,31,37} by decide]
    intro S h
    exact node3456 S ((by decide : 41 ≤ 45+1-(45/13+45/17)).trans h)
  · unfold Choice
    rw [show (({13,17,19,23,31,37} : Finset ℕ).erase 13).erase 19 = {17,23,31,37} by decide]
    intro S h
    exact node3392 S ((by decide : 41 ≤ 45+1-(45/13+45/19)).trans h)
  · unfold Choice
    rw [show (({13,17,19,23,31,37} : Finset ℕ).erase 17).erase 19 = {13,23,31,37} by decide]
    intro S h
    exact node3360 S ((by decide : 42 ≤ 45+1-(45/17+45/19)).trans h)

theorem node2944 : Wins 38 {19,23,29,37} 41 := by
  apply joint (U := {19,23,29}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({19,23,29,37} : Finset ℕ).erase 19).erase 23 = {29,37} by decide]
    intro S h
    exact node2560 S ((by decide : 39 ≤ 41+1-(41/19+41/23)).trans h)
  · unfold Choice
    rw [show (({19,23,29,37} : Finset ℕ).erase 19).erase 29 = {23,37} by decide]
    intro S h
    exact node2304 S ((by decide : 39 ≤ 41+1-(41/19+41/29)).trans h)
  · unfold Choice
    rw [show (({19,23,29,37} : Finset ℕ).erase 23).erase 29 = {19,37} by decide]
    intro S h
    exact node2176 S ((by decide : 40 ≤ 41+1-(41/23+41/29)).trans h)

theorem node2880 : Wins 38 {17,23,29,37} 41 := by
  apply joint (U := {17,23,29}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,23,29,37} : Finset ℕ).erase 17).erase 23 = {29,37} by decide]
    intro S h
    exact node2560 S ((by decide : 39 ≤ 41+1-(41/17+41/23)).trans h)
  · unfold Choice
    rw [show (({17,23,29,37} : Finset ℕ).erase 17).erase 29 = {23,37} by decide]
    intro S h
    exact node2304 S ((by decide : 39 ≤ 41+1-(41/17+41/29)).trans h)
  · unfold Choice
    rw [show (({17,23,29,37} : Finset ℕ).erase 23).erase 29 = {17,37} by decide]
    intro S h
    exact node2112 S ((by decide : 40 ≤ 41+1-(41/23+41/29)).trans h)

theorem node2848 : Wins 38 {13,23,29,37} 42 := by
  apply joint (U := {13,23,29}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,23,29,37} : Finset ℕ).erase 13).erase 23 = {29,37} by decide]
    intro S h
    exact node2560 S ((by decide : 39 ≤ 42+1-(42/13+42/23)).trans h)
  · unfold Choice
    rw [show (({13,23,29,37} : Finset ℕ).erase 13).erase 29 = {23,37} by decide]
    intro S h
    exact node2304 S ((by decide : 39 ≤ 42+1-(42/13+42/29)).trans h)
  · unfold Choice
    rw [show (({13,23,29,37} : Finset ℕ).erase 23).erase 29 = {13,37} by decide]
    intro S h
    exact node2080 S ((by decide : 41 ≤ 42+1-(42/23+42/29)).trans h)

theorem node3040 : Wins 38 {13,17,19,23,29,37} 45 := by
  apply joint (U := {13,17,19}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({13,17,19,23,29,37} : Finset ℕ).erase 13).erase 17 = {19,23,29,37} by decide]
    intro S h
    exact node2944 S ((by decide : 41 ≤ 45+1-(45/13+45/17)).trans h)
  · unfold Choice
    rw [show (({13,17,19,23,29,37} : Finset ℕ).erase 13).erase 19 = {17,23,29,37} by decide]
    intro S h
    exact node2880 S ((by decide : 41 ≤ 45+1-(45/13+45/19)).trans h)
  · unfold Choice
    rw [show (({13,17,19,23,29,37} : Finset ℕ).erase 17).erase 19 = {13,23,29,37} by decide]
    intro S h
    exact node2848 S ((by decide : 42 ≤ 45+1-(45/17+45/19)).trans h)

theorem node3400 : Wins 38 {7,17,23,31,37} 47 := by
  apply step (p := 7) (n := 41) (by decide) (by decide)
  rw [show ({7,17,23,31,37} : Finset ℕ).erase 7 = {17,23,31,37} by decide]
  exact node3392

theorem node3432 : Wins 38 {7,13,17,23,31,37} 50 := by
  apply step (p := 13) (n := 47) (by decide) (by decide)
  rw [show ({7,13,17,23,31,37} : Finset ℕ).erase 13 = {7,17,23,31,37} by decide]
  exact node3400

theorem node2888 : Wins 38 {7,17,23,29,37} 47 := by
  apply step (p := 7) (n := 41) (by decide) (by decide)
  rw [show ({7,17,23,29,37} : Finset ℕ).erase 7 = {17,23,29,37} by decide]
  exact node2880

theorem node2920 : Wins 38 {7,13,17,23,29,37} 50 := by
  apply step (p := 13) (n := 47) (by decide) (by decide)
  rw [show ({7,13,17,23,29,37} : Finset ℕ).erase 13 = {7,17,23,29,37} by decide]
  exact node2888

theorem node2496 : Wins 38 {17,19,23,37} 42 := by
  apply joint (U := {17,19}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({17,19,23,37} : Finset ℕ).erase 17).erase 19 = {23,37} by decide]
    intro S h
    exact node2304 S ((by decide : 39 ≤ 42+1-(42/17+42/19)).trans h)

theorem node2504 : Wins 38 {7,17,19,23,37} 48 := by
  apply step (p := 7) (n := 42) (by decide) (by decide)
  rw [show ({7,17,19,23,37} : Finset ℕ).erase 7 = {17,19,23,37} by decide]
  exact node2496

theorem node2536 : Wins 38 {7,13,17,19,23,37} 51 := by
  apply step (p := 13) (n := 48) (by decide) (by decide)
  rw [show ({7,13,17,19,23,37} : Finset ℕ).erase 13 = {7,17,19,23,37} by decide]
  exact node2504

theorem node4072 : Wins 38 {7,13,17,19,23,29,31,37} 52 := by
  apply joint (U := {7,19,29,31}) (by decide) (by decide) (by decide +kernel)
  intro p hp q hq lt
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> try omega
  · unfold Choice
    rw [show (({7,13,17,19,23,29,31,37} : Finset ℕ).erase 7).erase 19 = {13,17,23,29,31,37} by decide]
    intro S h
    exact node3936 S ((by decide : 44 ≤ 52+1-(52/7+52/19)).trans h)
  · unfold Choice
    rw [show (({7,13,17,19,23,29,31,37} : Finset ℕ).erase 7).erase 29 = {13,17,19,23,31,37} by decide]
    intro S h
    exact node3552 S ((by decide : 45 ≤ 52+1-(52/7+52/29)).trans h)
  · unfold Choice
    rw [show (({7,13,17,19,23,29,31,37} : Finset ℕ).erase 7).erase 31 = {13,17,19,23,29,37} by decide]
    intro S h
    exact node3040 S ((by decide : 45 ≤ 52+1-(52/7+52/31)).trans h)
  · unfold Choice
    rw [show (({7,13,17,19,23,29,31,37} : Finset ℕ).erase 19).erase 29 = {7,13,17,23,31,37} by decide]
    intro S h
    exact node3432 S ((by decide : 50 ≤ 52+1-(52/19+52/29)).trans h)
  · unfold Choice
    rw [show (({7,13,17,19,23,29,31,37} : Finset ℕ).erase 19).erase 31 = {7,13,17,23,29,37} by decide]
    intro S h
    exact node2920 S ((by decide : 50 ≤ 52+1-(52/19+52/31)).trans h)
  · unfold Choice
    rw [show (({7,13,17,19,23,29,31,37} : Finset ℕ).erase 29).erase 31 = {7,13,17,19,23,37} by decide]
    intro S h
    exact node2536 S ((by decide : 51 ≤ 52+1-(52/29+52/31)).trans h)

theorem node4076 : Wins 38 {5,7,13,17,19,23,29,31,37} 64 := by
  apply step (p := 5) (n := 52) (by decide) (by decide)
  rw [show ({5,7,13,17,19,23,29,31,37} : Finset ℕ).erase 5 = {7,13,17,19,23,29,31,37} by decide]
  exact node4072

theorem node4092 : Wins 38 {5,7,11,13,17,19,23,29,31,37} 70 := by
  apply step (p := 11) (n := 64) (by decide) (by decide)
  rw [show ({5,7,11,13,17,19,23,29,31,37} : Finset ℕ).erase 11 = {5,7,13,17,19,23,29,31,37} by decide]
  exact node4076

theorem node4094 : Wins 38 {3,5,7,11,13,17,19,23,29,31,37} 104 := by
  apply step (p := 3) (n := 70) (by decide) (by decide)
  rw [show ({3,5,7,11,13,17,19,23,29,31,37} : Finset ℕ).erase 3 = {5,7,11,13,17,19,23,29,31,37} by decide]
  exact node4092

theorem node4095 : Wins 38 {2,3,5,7,11,13,17,19,23,29,31,37} 207 := by
  apply step (p := 2) (n := 104) (by decide) (by decide)
  rw [show ({2,3,5,7,11,13,17,19,23,29,31,37} : Finset ℕ).erase 2 = {3,5,7,11,13,17,19,23,29,31,37} by decide]
  exact node4094

theorem select (S : Finset ℕ) (h : 207 ≤ S.card) :
    ∃ H ⊆ S, H.card = 38 ∧ Admissible H :=
  finish node4095 (by decide +kernel) S h


end PrimeWindows.Gap.Extract.Sites38
