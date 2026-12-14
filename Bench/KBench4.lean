import FCComp.KTab
open FourteenCover.C

def main (args : List String) : IO Unit := do
  let i := (args.getD 0 "8000").toNat!
  let cnt := (args.getD 1 "1000").toNat!
  let _ := cosTab.size + FourteenCover.C64.capLn.size + FourteenCover.C64.sec2A.size + FourteenCover.C64.kapLoA.size + FourteenCover.C64.kapHiA.size
  let t1 ← IO.monoMsNow
  let mut s : Int := 0
  for j in [0:cnt] do
    let x0 : Int64 := Int64.ofNat (i * 8192)
    let y0 : Int64 := Int64.ofNat ((j % 2000) * 8192)
    s := s + (FourteenCover.C64.kcellRaw x0 (x0 + 8192) y0 (y0 + 8192)).toInt
  let t2 ← IO.monoMsNow
  IO.println s!"Int64: {cnt} cells: {(t2 - t1).toFloat * 1000.0 / cnt.toFloat} us/cell, sum {s}"
