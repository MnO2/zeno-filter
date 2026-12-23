import Zeno.Exec
open Zeno

/-- Reads `C q w r regime` followed by operations and prints the answers. -/
def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let out ← IO.getStdout
  match (input.splitOn "\n").filter (· ≠ "") with
  | [] => return 2
  | first :: ops =>
    let [_, q, w, r, regime] := first.splitOn " " | return 2
    let some q := q.toNat? | return 2
    let some w := w.toNat? | return 2
    let some r := r.toNat? | return 2
    let mut m := Machine.new q w r (regime == "widening")
    for op in ops do
      let (m', lines) := m.step op
      m := m'
      for l in lines do out.putStrLn l
    return 0
