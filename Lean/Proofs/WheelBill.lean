module
public import PrimeNorm

@[expose] public section


namespace PrimeWindows.Brun.Pole.Product
set_option maxRecDepth 14000
set_option maxHeartbeats 28000000

def stepUp (a p : ℕ) : ℕ :=
  if passes p then
    let k := p.sqrt + 1
    a + (a*(p+k*k+2*k)/(k*p*(p-2)) + 1)
  else a

def scan (lo value : ℕ) : ℕ → ℕ
  | 0 => value
  | n+1 => stepUp (scan lo value n) (lo+n)

def bill : ℕ → ℕ
  | 0 => 10^15
  | n+1 => scan (8+5000*n) (bill n) 5000

theorem part1 : bill 1 = 1510797654768643 := by
  rw [bill]
  decide +kernel
theorem part2 : bill 2 = 1513646322417780 := by
  rw [bill,part1]
  decide +kernel
theorem part3 : bill 3 = 1514821924906117 := by
  rw [bill,part2]
  decide +kernel
theorem part4 : bill 4 = 1515502594185079 := by
  rw [bill,part3]
  decide +kernel
theorem part5 : bill 5 = 1515959143377206 := by
  rw [bill,part4]
  decide +kernel
theorem part6 : bill 6 = 1516284360886688 := by
  rw [bill,part5]
  decide +kernel
theorem part7 : bill 7 = 1516538750028927 := by
  rw [bill,part6]
  decide +kernel
theorem part8 : bill 8 = 1516737015051825 := by
  rw [bill,part7]
  decide +kernel
theorem part9 : bill 9 = 1516901877135934 := by
  rw [bill,part8]
  decide +kernel
theorem part10 : bill 10 = 1517036404906156 := by
  rw [bill,part9]
  decide +kernel
theorem part11 : bill 11 = 1517152596363905 := by
  rw [bill,part10]
  decide +kernel
theorem part12 : bill 12 = 1517255732241882 := by
  rw [bill,part11]
  decide +kernel
theorem part13 : bill 13 = 1517341054876909 := by
  rw [bill,part12]
  decide +kernel
theorem part14 : bill 14 = 1517418187675063 := by
  rw [bill,part13]
  decide +kernel
theorem part15 : bill 15 = 1517489452426069 := by
  rw [bill,part14]
  decide +kernel
theorem part16 : bill 16 = 1517552167797937 := by
  rw [bill,part15]
  decide +kernel
theorem part17 : bill 17 = 1517608792557834 := by
  rw [bill,part16]
  decide +kernel
theorem part18 : bill 18 = 1517660338478049 := by
  rw [bill,part17]
  decide +kernel
theorem part19 : bill 19 = 1517708311476443 := by
  rw [bill,part18]
  decide +kernel
theorem part20 : bill 20 = 1517751846755403 := by
  rw [bill,part19]
  decide +kernel
theorem part21 : bill 21 = 1517791844224510 := by
  rw [bill,part20]
  decide +kernel
theorem part22 : bill 22 = 1517828899763015 := by
  rw [bill,part21]
  decide +kernel
theorem part23 : bill 23 = 1517862715319758 := by
  rw [bill,part22]
  decide +kernel
theorem part24 : bill 24 = 1517895157114524 := by
  rw [bill,part23]
  decide +kernel
theorem part25 : bill 25 = 1517925987657942 := by
  rw [bill,part24]
  decide +kernel
theorem part26 : bill 26 = 1517954408985573 := by
  rw [bill,part25]
  decide +kernel
theorem part27 : bill 27 = 1517980741797507 := by
  rw [bill,part26]
  decide +kernel
theorem part28 : bill 28 = 1518006610478967 := by
  rw [bill,part27]
  decide +kernel
theorem part29 : bill 29 = 1518029996516440 := by
  rw [bill,part28]
  decide +kernel
theorem part30 : bill 30 = 1518052884202891 := by
  rw [bill,part29]
  decide +kernel
theorem part31 : bill 31 = 1518074564787750 := by
  rw [bill,part30]
  decide +kernel
theorem part32 : bill 32 = 1518094581769543 := by
  rw [bill,part31]
  decide +kernel


end PrimeWindows.Brun.Pole.Product
