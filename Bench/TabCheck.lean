import FCComp.Check
open FourteenCover.CK FourteenCover.C64

/-- Compare freshly computed table entries with the stored chunks (rows sampled with stride). -/
def main (args : List String) : IO Unit := do
  match args with
  | [dir, nch, stride] =>
    let g := mkGeom 13 24
    let nchN := nch.toNat!
    let rowsPer := (g.NI + nchN - 1) / nchN
    let mut bad := 0
    let mut tot := 0
    for c in [0:nchN] do
      if c % 7 == 3 then
        let b ← IO.FS.readBinFile s!"{dir}/tab_{c}.bin"
        let r0 := c * rowsPer
        let r1 := min g.NI (r0 + rowsPer)
        let mut r := r0
        while r < r1 do
          let i : Int64 := Int64.ofNat r - g.D
          let mut jj := 0
          while jj < g.NJ do
            let j : Int64 := Int64.ofNat jj - g.D
            let w : Int64 := 1 <<< g.cs
            let v := if tValid g i j then toStored (kcellRaw (i * w) ((i + 1) * w) (j * w) ((j + 1) * w)) else UNK
            let st := getU32 b ((r - r0) * g.NJ + jj)
            tot := tot + 1
            if v != st then
              bad := bad + 1
              if bad < 10 then IO.println s!"diff at row {r} col {jj}: new {v} old {st}"
            jj := jj + stride.toNat! * 13 + 1
          r := r + stride.toNat!
    IO.println s!"cartesian: {tot} compared, {bad} differences"
    -- polar
    let PT ← IO.FS.readBinFile s!"{dir}/polar.bin"
    let mut pb := 0
    let mut pt := 0
    for k in [0:PNR] do
      if k % 5 == 0 then
        for j in [0:PNS] do
          if j % 3 == 0 then
            let kk : Int64 := Int64.ofNat k
            let jj : Int64 := Int64.ofNat j
            let v := toStored (kpolarRaw (kk * PDR) ((kk + 1) * PDR) (jj * PSEC) ((jj + 1) * PSEC))
            let st := getU32 PT (k * PNS + j)
            pt := pt + 1
            if v != st then
              pb := pb + 1
              if pb < 10 then IO.println s!"polar diff at {k} {j}: new {v} old {st}"
    IO.println s!"polar: {pt} compared, {pb} differences"
  | _ => IO.println "usage: tabcheck dir nch stride"
