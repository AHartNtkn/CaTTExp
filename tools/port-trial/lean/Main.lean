import CaTT.Decode
import CaTT.DagSound
open CaTT
/-- Base-32 numbers as in the Rocq strings, read from the end. -/
partial def digs (b : ByteArray) (i : Nat) (st : Bool) (cur sh : Nat) (acc : List Nat) : List Nat :=
  if i == 0 then (if st then cur :: acc else acc) else
  let c := b[i-1]!.toNat
  if c < 80 then digs b (i-1) true (c - 48) 5 (if st then cur :: acc else acc)
  else digs b (i-1) true (cur ||| ((c - 93) <<< sh)) (sh + 5) acc
def ns (s : String) : List Nat := (s.splitOn " ").filterMap (·.trimAscii.toString.toNat?)
def ty (l : List Nat) : RTy := (pTy l).1
def main (a : List String) : IO UInt32 := do
  let h ← IO.FS.Handle.mk a.head! .read
  let line := return (← h.getLine).trimAsciiEnd.toString
  let hd := ns (← line); let A := ns (← line); let qA := ns (← line)
  let rd : IO (List Nat) := do
    let n := (← line).toNat!; let mut cs := []
    for _ in [0:n] do cs := (← line) :: cs
    return cs.foldl (fun acc s => let b := s.toUTF8; digs b b.size false 0 0 acc) []
  let i ← rd; let j ← rd; let f ← rd; let q ← rd
  match hd with
  | [N, QN, g, n, qg] =>
    IO.println (if runL N i j f QN q g n (ty A) qg (ty qA) then "accepted" else "REJECTED"); return 0
  | _ => return 1
