import FCComp.KSweep
open FourteenCover.C64

def loadOrBuild (path : String) (build : Unit → ByteArray) : IO ByteArray := do
  if ← System.FilePath.pathExists path then IO.FS.readBinFile path
  else
    let t := build ()
    IO.FS.writeBinFile path t
    return t

def main (args : List String) : IO Unit := do
  match args with
  | cs :: nch :: W :: rest =>
    let g := mkGeom cs.toNat! 24
    IO.println s!"geom N={g.N} NJ={g.NJ} NI={g.NI} JM={g.JM}"
    let t0 ← IO.monoMsNow
    let T ← loadOrBuild s!"/tmp/dbg/ltab_{cs}.bin" (fun _ => buildTable g nch.toNat!)
    IO.println s!"table {T.size / 4} entries ({(← IO.monoMsNow) - t0} ms)"
    let PT ← loadOrBuild "/tmp/dbg/lpolar.bin" (fun _ => buildPolar nch.toNat!)
    IO.println s!"polar {PT.size / 4} entries ({(← IO.monoMsNow) - t0} ms)"
    let RM := ringMax PT
    let Wn := W.toNat!
    let DT := if Wn = 0 then T else dilate g T Wn
    IO.println s!"dilated ({(← IO.monoMsNow) - t0} ms)"
    let rec pairs : List String → List (Int × Int)
      | a :: b :: r => (a.toInt!, b.toInt!) :: pairs r
      | _ => []
    for (a, b) in pairs rest do
      let r1 := (a * 134217728) / 1000000
      let r2 := FourteenCover.C.cdiv (b * 134217728) 1000000
      let t1 ← IO.monoMsNow
      let v := sweepK g DT PT RM (Int64.ofNat Wn) r1 r2
      let f := Float.ofInt v * 3.0 * 3.141592653589793 / 1509949440.0 / 1509949440.0
      IO.println s!"{a} {b} AK={f.toString} ({(← IO.monoMsNow) - t1} ms)"
  | _ => IO.println "usage: cs nch W r1 r2 ..."
