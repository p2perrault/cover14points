import FCComp.Check
open FourteenCover.CK FourteenCover.C64

/-- Table chunk `c` of `nch` (rows), written to `dir/tab_c.bin` if missing. -/
def tableChunk (g : TGeom) (dir : String) (nch c : Nat) : IO Unit := do
  let path := s!"{dir}/tab_{c}.bin"
  if ← System.FilePath.pathExists path then return
  let rowsPer := (g.NI + nch - 1) / nch
  let r0 := c * rowsPer
  let r1 := min g.NI (r0 + rowsPer)
  let t0 ← IO.monoMsNow
  let b := tRows g (Int64.ofNat r0 - g.D) (r1 - r0) (ByteArray.mkEmpty (4 * g.NJ * (r1 - r0)))
  IO.FS.writeBinFile (path ++ ".tmp") b
  IO.FS.rename (path ++ ".tmp") path
  IO.println s!"chunk {c}: rows {r0}..{r1} ({(← IO.monoMsNow) - t0} ms)"
  (← IO.getStdout).flush

def loadTable (g : TGeom) (dir : String) (nch : Nat) : IO ByteArray := do
  let mut t := ByteArray.mkEmpty (4 * g.NJ * g.NI)
  for c in [0:nch] do
    t := t ++ (← IO.FS.readBinFile s!"{dir}/tab_{c}.bin")
  return t

def main (args : List String) : IO Unit := do
  match args with
  | ["table", cs, dir, nch, par, which] =>
    -- `which`: chunks c with c % par == which
    let g := mkGeom cs.toNat! 24
    for c in [0:nch.toNat!] do
      if c % par.toNat! == which.toNat! then tableChunk g dir nch.toNat! c
  | ["polar", dir] =>
    let path := s!"{dir}/polar.bin"
    if !(← System.FilePath.pathExists path) then
      let t0 ← IO.monoMsNow
      IO.FS.writeBinFile path (buildPolar 2)
      IO.println s!"polar ({(← IO.monoMsNow) - t0} ms)"
  | ["fo", cs, dir, nch, k0, k1, out] =>
    -- first-order bounds of the base intervals k ∈ [k0, k1): lines "k aM aK"
    let g := mkGeom cs.toNat! 24
    let need := (k1.toNat! > 600)
    let T ← if need then loadTable g dir nch.toNat! else pure ByteArray.empty
    let PT ← if need then IO.FS.readBinFile s!"{dir}/polar.bin" else pure ByteArray.empty
    let RM := ringMax PT
    -- dilations: W for w/2 = 0.00025 (r < 4) and 0.0005 (r ≥ 4)
    let cell : Float := Float.ofNat (2 ^ (cs.toNat!)) / 134217728.0
    let wMid : Nat := (Float.floor (0.00025 / cell)).toUInt64.toNat - 1
    let wBig : Nat := (Float.floor (0.0005 / cell)).toUInt64.toNat - 1
    IO.println s!"W mid {wMid} big {wBig}"
    let D1 := if need && wMid > 0 then dilate g T wMid else T
    let D2 := if need && wBig > wMid then dilate g D1 (wBig - wMid) else D1
    let h ← IO.FS.Handle.mk out IO.FS.Mode.append
    for k in [k0.toNat!:k1.toNat!] do
      let t0 ← IO.monoMsNow
      let m := aM k
      let kk := if k < 600 then aKarc k
        else if k < 8000 then aKsweep g D1 PT RM (Int64.ofNat wMid) k
        else aKsweep g D2 PT RM (Int64.ofNat wBig) k
      h.putStrLn s!"{k} {m} {kk} {(← IO.monoMsNow) - t0}"
      h.flush
  | _ => IO.println "usage"
