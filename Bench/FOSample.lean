import FCComp.Check
open FourteenCover.CK FourteenCover.C64

def loadTable (g : TGeom) (dir : String) (nch : Nat) : IO ByteArray := do
  let mut t := ByteArray.mkEmpty (4 * g.NJ * g.NI)
  for c in [0:nch] do
    t := t ++ (← IO.FS.readBinFile s!"{dir}/tab_{c}.bin")
  return t

/-- `aK` for a list of base intervals (one table load). -/
def main (args : List String) : IO Unit := do
  match args with
  | cs :: dir :: nch :: ks =>
    let g := mkGeom cs.toNat! 24
    let T ← loadTable g dir nch.toNat!
    let PT ← IO.FS.readBinFile s!"{dir}/polar.bin"
    let RM := ringMax PT
    let cell : Float := Float.ofNat (2 ^ (cs.toNat!)) / 134217728.0
    let wMid : Nat := (Float.floor (0.00025 / cell)).toUInt64.toNat - 1
    let wBig : Nat := (Float.floor (0.0005 / cell)).toUInt64.toNat - 1
    let t0 ← IO.monoMsNow
    let D1 := dilate g T wMid
    let D2 := dilate g D1 (wBig - wMid)
    IO.println s!"W {wMid} {wBig}; D2 size {D2.size} ({(← IO.monoMsNow) - t0} ms)"
    for kstr in ks do
      let k := kstr.toNat!
      let t1 ← IO.monoMsNow
      let kk := if k < 8000 then aKsweep g D1 PT RM (Int64.ofNat wMid) k
        else aKsweep g D2 PT RM (Int64.ofNat wBig) k
      IO.println s!"{k} {kk} {(← IO.monoMsNow) - t1}"
      (← IO.getStdout).flush
  | _ => IO.println "usage"
