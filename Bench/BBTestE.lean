import FCComp.Check
open FourteenCover.CK FourteenCover.CA

namespace BBE

def tryEng (c : Cache) (U : Int) (a b cc : Nat × Nat) : List (Int × Int) → Bool × Cache
  | [] => (false, c)
  | e :: rest =>
    let r1 := apexO c a b cc e.1 e.2
    let r2 := apexO r1.2 a cc b e.1 e.2
    let r3 := apexO r2.2 b cc a e.1 e.2
    if leT (U - r1.1 - r2.1 - r3.1) then (true, r3.2) else tryEng r3.2 U a b cc rest

def bbG (engs : List (Int × Int)) (av : Array Int) (wstop : Int) (fuel : Nat) (c : Cache) (a0 a1 b0 b1 c0 c1 : Nat) :
    Bool × Cache :=
  match fuel with
  | 0 => (false, c)
  | fuel + 1 =>
    if b1 < a0 || c1 < b0 then (true, c) else
    let b0 := max b0 a0
    let c0 := max c0 b0
    let a1 := min a1 b1
    let b1 := min b1 c1
    if a1 < a0 || b1 < b0 || c1 < c0 then (true, c) else
    if rMu (a1 + 1) + rMu (b1 + 1) < rMu c0 then (true, c) else
    let U := 2 * (rangeMax av a0 a1 + rangeMax av b0 b1 + rangeMax av c0 c1)
    if leT U then (true, c) else
    let wa := wid a0 a1
    let wb := wid b0 b1
    let wc := wid c0 c1
    let small := (a0 == a1 || wa ≤ wstop) && (b0 == b1 || wb ≤ wstop) && (c0 == c1 || wc ≤ wstop)
    match (if small then tryEng c U (a0, a1) (b0, b1) (c0, c1) engs else (false, c)) with
    | (true, c) => (true, c)
    | (false, c) =>
    let sa := if a0 < a1 then wa else -1
    let sb := if b0 < b1 then wb else -1
    let sc := if c0 < c1 then wc else -1
    if sa < 0 && sb < 0 && sc < 0 then (false, c)
    else if sb ≤ sa && sc ≤ sa then
      let m := (a0 + a1) / 2
      match bbG engs av wstop fuel c a0 m b0 b1 c0 c1 with
      | (false, c) => (false, c)
      | (true, c) => bbG engs av wstop fuel c (m + 1) a1 b0 b1 c0 c1
    else if sc ≤ sb then
      let m := (b0 + b1) / 2
      match bbG engs av wstop fuel c a0 a1 b0 m c0 c1 with
      | (false, c) => (false, c)
      | (true, c) => bbG engs av wstop fuel c a0 a1 (m + 1) b1 c0 c1
    else
      let m := (c0 + c1) / 2
      match bbG engs av wstop fuel c a0 a1 b0 b1 c0 m with
      | (false, c) => (false, c)
      | (true, c) => bbG engs av wstop fuel c a0 a1 b0 b1 (m + 1) c1

end BBE

def main (args : List String) : IO Unit := do
  match args with
  | file :: mode :: c0 :: c1 :: _ =>
    let txt ← IO.FS.readFile file
    let vals := (txt.splitOn "\n").filter (· ≠ "") |>.map String.toInt!
    let arr := vals.toArray
    let engs : List (Int × Int) := if mode == "M" then [(0, 1)] else engines
    IO.println s!"{arr.size} values, engines {engs}"
    let t0 ← IO.monoMsNow
    let (ok, c) := BBE.bbG engs arr 8000 400 Cache.empty 0 55999 0 55999 c0.toNat! c1.toNat!
    let t1 ← IO.monoMsNow
    IO.println s!"ok={ok} mcache={c.m.length} kcache={c.k.length} ({t1 - t0} ms)"
  | _ => IO.println "usage: file M|all c0 c1"
