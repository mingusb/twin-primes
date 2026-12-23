import BrunGrid

/-! Independent streaming replay. Feed the decompressed Chaffin file
to standard input. The input and its provenance remain external. -/
open PrimeWindows.Brun

def readNumber (w : String) : IO Nat := do
  match w.toNat? with
  | none => throw (IO.userError "not an unsigned integer")
  | some n => return n

def requireEq (a b : Nat) (why : String) : IO Unit := do
  unless a == b do throw (IO.userError (why ++ " mismatch"))

def main : IO Unit := do
  let channel ← IO.getStdin
  let mut total := 0
  let mut cursor := 0
  let mut first := (0,0)
  let mut second := (0,0)
  let mut cnt := 0
  let mut seen := 0
  repeat
    let line ← channel.getLine
    if line.isEmpty then break
    let ["twin_A007508:", "block", x, d, n] := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "table format")
    let a ← readNumber x
    let w ← readNumber d
    let k ← readNumber n
    requireEq a cursor "start"
    unless 0 < w && w % 2 == 0 && k ≤ w do throw (IO.userError "invalid block")
    cursor := a+w
    total := total+k
    if a ≥ 10^17 then
      let row : Row := ⟨a,cursor,k⟩
      if a < 10^18 then
        first := PrimeWindows.Brun.add 540004191519586658 540003749998553249 first row
      else
        second := PrimeWindows.Brun.add 5404775917458601877 5404776249999855450 second row
      cnt := cnt+1
    if cursor == 10^17 then
      requireEq total 90948839353159 "count at ten to the 17"
      seen := seen+1
    if cursor == 10^18 then
      requireEq total 808675888577436 "count at ten to the 18"
      requireEq cnt 360003 "first decade rows"
      seen := seen+1
    if cursor == 4*10^18 then
      requireEq total 3023463123235320 "count at four quintillion"
      seen := seen+1
    if cnt > 0 && cnt%500000 == 0 then IO.eprintln s!"{cnt} scored"
  requireEq cursor (10^19) "end"
  requireEq total 7237518093734545 "count at ten to the 19"
  requireEq seen 3 "checkpoints"
  requireEq cnt 3960007 "rows"
  IO.println s!"{cnt} blocks"
  IO.println s!"first {first.1} {first.2}"
  IO.println s!"second {second.1} {second.2}"
  requireEq first.1 1871873941850202048267027422477556230380979655363864064391817882 "first lower"
  requireEq first.2 1871880591182598728566193058751992110995750568630579453503148976 "first upper"
  requireEq second.1 167782943363504493214182381361252871762890207101193159264789402945 "second lower"
  requireEq second.2 167783031448627537014053630952849021904277735969605132978081235784 "second upper"
  IO.println "PASS"
