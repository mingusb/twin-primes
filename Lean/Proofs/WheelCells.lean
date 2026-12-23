module
public import WheelGridCode

@[expose] public section

namespace PrimeWindows.Brun.Pole.Gu.Wheel.Grid
set_option maxHeartbeats 48000000
set_option maxRecDepth 16000

theorem extend {i j : ℕ} (a : pass 0 i = true) (b : pass i j = true) : pass 0 (i+j) = true := by
  induction j with
  | zero => exact a
  | succ k ih =>
    rw [pass,Bool.and_eq_true] at b
    rw [←Nat.add_assoc,pass,Nat.zero_add,Bool.and_eq_true]
    exact ⟨ih b.1,b.2⟩

theorem from_grid {k i : ℕ} (p : pass 0 i = true) (h : k < i) : test k = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [pass,Nat.zero_add,Bool.and_eq_true] at p
    by_cases h' : k < i
    · exact ih p.1 h'
    rw [show k = i by omega]
    exact p.2

theorem all25 : pass 0 25 = true :=
  extend (i:=0) (j:=25) (by rfl) (by decide +kernel)
theorem all50 : pass 0 50 = true :=
  extend (i:=25) (j:=25) all25 (by decide +kernel)
theorem all75 : pass 0 75 = true :=
  extend (i:=50) (j:=25) all50 (by decide +kernel)
theorem all100 : pass 0 100 = true :=
  extend (i:=75) (j:=25) all75 (by decide +kernel)
theorem all125 : pass 0 125 = true :=
  extend (i:=100) (j:=25) all100 (by decide +kernel)
theorem all150 : pass 0 150 = true :=
  extend (i:=125) (j:=25) all125 (by decide +kernel)
theorem all175 : pass 0 175 = true :=
  extend (i:=150) (j:=25) all150 (by decide +kernel)
theorem all200 : pass 0 200 = true :=
  extend (i:=175) (j:=25) all175 (by decide +kernel)
theorem all225 : pass 0 225 = true :=
  extend (i:=200) (j:=25) all200 (by decide +kernel)
theorem all250 : pass 0 250 = true :=
  extend (i:=225) (j:=25) all225 (by decide +kernel)
theorem all275 : pass 0 275 = true :=
  extend (i:=250) (j:=25) all250 (by decide +kernel)
theorem all300 : pass 0 300 = true :=
  extend (i:=275) (j:=25) all275 (by decide +kernel)
theorem all325 : pass 0 325 = true :=
  extend (i:=300) (j:=25) all300 (by decide +kernel)
theorem all350 : pass 0 350 = true :=
  extend (i:=325) (j:=25) all325 (by decide +kernel)
theorem all375 : pass 0 375 = true :=
  extend (i:=350) (j:=25) all350 (by decide +kernel)
theorem all400 : pass 0 400 = true :=
  extend (i:=375) (j:=25) all375 (by decide +kernel)
theorem all425 : pass 0 425 = true :=
  extend (i:=400) (j:=25) all400 (by decide +kernel)
theorem all450 : pass 0 450 = true :=
  extend (i:=425) (j:=25) all425 (by decide +kernel)
theorem all475 : pass 0 475 = true :=
  extend (i:=450) (j:=25) all450 (by decide +kernel)
theorem all500 : pass 0 500 = true :=
  extend (i:=475) (j:=25) all475 (by decide +kernel)
theorem all525 : pass 0 525 = true :=
  extend (i:=500) (j:=25) all500 (by decide +kernel)
theorem all550 : pass 0 550 = true :=
  extend (i:=525) (j:=25) all525 (by decide +kernel)
theorem all575 : pass 0 575 = true :=
  extend (i:=550) (j:=25) all550 (by decide +kernel)
theorem all600 : pass 0 600 = true :=
  extend (i:=575) (j:=25) all575 (by decide +kernel)
theorem all625 : pass 0 625 = true :=
  extend (i:=600) (j:=25) all600 (by decide +kernel)
theorem all650 : pass 0 650 = true :=
  extend (i:=625) (j:=25) all625 (by decide +kernel)
theorem all675 : pass 0 675 = true :=
  extend (i:=650) (j:=25) all650 (by decide +kernel)
theorem all700 : pass 0 700 = true :=
  extend (i:=675) (j:=25) all675 (by decide +kernel)
theorem all725 : pass 0 725 = true :=
  extend (i:=700) (j:=25) all700 (by decide +kernel)
theorem all750 : pass 0 750 = true :=
  extend (i:=725) (j:=25) all725 (by decide +kernel)
theorem all775 : pass 0 775 = true :=
  extend (i:=750) (j:=25) all750 (by decide +kernel)
theorem all800 : pass 0 800 = true :=
  extend (i:=775) (j:=25) all775 (by decide +kernel)
theorem all825 : pass 0 825 = true :=
  extend (i:=800) (j:=25) all800 (by decide +kernel)
theorem all850 : pass 0 850 = true :=
  extend (i:=825) (j:=25) all825 (by decide +kernel)
theorem all875 : pass 0 875 = true :=
  extend (i:=850) (j:=25) all850 (by decide +kernel)
theorem all900 : pass 0 900 = true :=
  extend (i:=875) (j:=25) all875 (by decide +kernel)
theorem all925 : pass 0 925 = true :=
  extend (i:=900) (j:=25) all900 (by decide +kernel)
theorem all950 : pass 0 950 = true :=
  extend (i:=925) (j:=25) all925 (by decide +kernel)
theorem all975 : pass 0 975 = true :=
  extend (i:=950) (j:=25) all950 (by decide +kernel)
theorem all1000 : pass 0 1000 = true :=
  extend (i:=975) (j:=25) all975 (by decide +kernel)
theorem all1025 : pass 0 1025 = true :=
  extend (i:=1000) (j:=25) all1000 (by decide +kernel)
theorem all1050 : pass 0 1050 = true :=
  extend (i:=1025) (j:=25) all1025 (by decide +kernel)
theorem all1075 : pass 0 1075 = true :=
  extend (i:=1050) (j:=25) all1050 (by decide +kernel)
theorem all1100 : pass 0 1100 = true :=
  extend (i:=1075) (j:=25) all1075 (by decide +kernel)
theorem all1125 : pass 0 1125 = true :=
  extend (i:=1100) (j:=25) all1100 (by decide +kernel)
theorem all1150 : pass 0 1150 = true :=
  extend (i:=1125) (j:=25) all1125 (by decide +kernel)
theorem all1175 : pass 0 1175 = true :=
  extend (i:=1150) (j:=25) all1150 (by decide +kernel)
theorem all1200 : pass 0 1200 = true :=
  extend (i:=1175) (j:=25) all1175 (by decide +kernel)
theorem all1225 : pass 0 1225 = true :=
  extend (i:=1200) (j:=25) all1200 (by decide +kernel)
theorem all1250 : pass 0 1250 = true :=
  extend (i:=1225) (j:=25) all1225 (by decide +kernel)
theorem all1275 : pass 0 1275 = true :=
  extend (i:=1250) (j:=25) all1250 (by decide +kernel)
theorem all1300 : pass 0 1300 = true :=
  extend (i:=1275) (j:=25) all1275 (by decide +kernel)
theorem all1325 : pass 0 1325 = true :=
  extend (i:=1300) (j:=25) all1300 (by decide +kernel)
theorem all1350 : pass 0 1350 = true :=
  extend (i:=1325) (j:=25) all1325 (by decide +kernel)
theorem all1375 : pass 0 1375 = true :=
  extend (i:=1350) (j:=25) all1350 (by decide +kernel)
theorem all1400 : pass 0 1400 = true :=
  extend (i:=1375) (j:=25) all1375 (by decide +kernel)
theorem all1425 : pass 0 1425 = true :=
  extend (i:=1400) (j:=25) all1400 (by decide +kernel)
theorem all1450 : pass 0 1450 = true :=
  extend (i:=1425) (j:=25) all1425 (by decide +kernel)
theorem all1475 : pass 0 1475 = true :=
  extend (i:=1450) (j:=25) all1450 (by decide +kernel)
theorem all1500 : pass 0 1500 = true :=
  extend (i:=1475) (j:=25) all1475 (by decide +kernel)
theorem all1525 : pass 0 1525 = true :=
  extend (i:=1500) (j:=25) all1500 (by decide +kernel)
theorem all1550 : pass 0 1550 = true :=
  extend (i:=1525) (j:=25) all1525 (by decide +kernel)
theorem all1575 : pass 0 1575 = true :=
  extend (i:=1550) (j:=25) all1550 (by decide +kernel)
theorem all1600 : pass 0 1600 = true :=
  extend (i:=1575) (j:=25) all1575 (by decide +kernel)
theorem all1625 : pass 0 1625 = true :=
  extend (i:=1600) (j:=25) all1600 (by decide +kernel)
theorem all1650 : pass 0 1650 = true :=
  extend (i:=1625) (j:=25) all1625 (by decide +kernel)
theorem all1675 : pass 0 1675 = true :=
  extend (i:=1650) (j:=25) all1650 (by decide +kernel)
theorem all1700 : pass 0 1700 = true :=
  extend (i:=1675) (j:=25) all1675 (by decide +kernel)
theorem all1725 : pass 0 1725 = true :=
  extend (i:=1700) (j:=25) all1700 (by decide +kernel)
theorem all1750 : pass 0 1750 = true :=
  extend (i:=1725) (j:=25) all1725 (by decide +kernel)
theorem all1775 : pass 0 1775 = true :=
  extend (i:=1750) (j:=25) all1750 (by decide +kernel)
theorem all1800 : pass 0 1800 = true :=
  extend (i:=1775) (j:=25) all1775 (by decide +kernel)
theorem all1825 : pass 0 1825 = true :=
  extend (i:=1800) (j:=25) all1800 (by decide +kernel)
theorem all1850 : pass 0 1850 = true :=
  extend (i:=1825) (j:=25) all1825 (by decide +kernel)
theorem all1875 : pass 0 1875 = true :=
  extend (i:=1850) (j:=25) all1850 (by decide +kernel)
theorem all1900 : pass 0 1900 = true :=
  extend (i:=1875) (j:=25) all1875 (by decide +kernel)
theorem all1925 : pass 0 1925 = true :=
  extend (i:=1900) (j:=25) all1900 (by decide +kernel)
theorem all1950 : pass 0 1950 = true :=
  extend (i:=1925) (j:=25) all1925 (by decide +kernel)
theorem all1975 : pass 0 1975 = true :=
  extend (i:=1950) (j:=25) all1950 (by decide +kernel)
theorem all2000 : pass 0 2000 = true :=
  extend (i:=1975) (j:=25) all1975 (by decide +kernel)

theorem every (i : ℕ) (h : i < 2000) : test i = true := from_grid all2000 h


end PrimeWindows.Brun.Pole.Gu.Wheel.Grid
