import FCComp.Check
open FourteenCover.CK

def main (args : List String) : IO Unit := do
  match args with
  | file :: a0 :: a1 :: b0 :: b1 :: c0 :: c1 :: _ =>
    let txt ← IO.FS.readFile file
    let vals := (txt.splitOn "\n").filter (· ≠ "") |>.map String.toInt!
    let arr := vals.toArray
    IO.println s!"{arr.size} values"
    let t0 ← IO.monoMsNow
    let (ok, c) := bbG arr 8000 400 Cache.empty a0.toNat! a1.toNat! b0.toNat! b1.toNat! c0.toNat! c1.toNat!
    let t1 ← IO.monoMsNow
    IO.println s!"ok={ok} mcache={c.m.length} kcache={c.k.length} ({t1 - t0} ms)"
  | _ => IO.println "usage: file a0 a1 b0 b1 c0 c1"
