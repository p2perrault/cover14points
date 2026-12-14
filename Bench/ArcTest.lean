import FCComp.Engine
open FourteenCover.CA

/-- micro-units → scale 2^30, rounded down / up -/
def toSc (m : Int) (up : Bool) : Int :=
  if up then cdivZ (m * SC) 1000000 else (m * SC) / 1000000

def mainSingle (args : List String) : IO Unit := do
  match args with
  | ["m", a, b] =>
    let r1 := toSc a.toInt! false
    let r2 := toSc b.toInt! true
    let t0 ← IO.monoMsNow
    let v := singleM r1 r2
    let t1 ← IO.monoMsNow
    IO.println s!"M {v} = {(Float.ofInt v) / (Float.ofInt G) / 1099511627776.0}  ({t1 - t0} ms)"
  | ["k", a, b, st, nl] =>
    let r1 := toSc a.toInt! false
    let r2 := toSc b.toInt! true
    let t0 ← IO.monoMsNow
    let v := singleK r1 r2 st.toInt! nl.toInt!
    let t1 ← IO.monoMsNow
    let f := (Float.ofInt v) * 24.0 * 3.141592653589793 / (Float.ofInt G) / (Float.ofInt G) / (Float.ofInt nl.toInt!) / 1099511627776.0
    IO.println s!"K {v} = {f.toString}  ({t1 - t0} ms)"
  | _ => IO.println "usage"

def mainPairs (args : List String) : IO Unit := do
  match args with
  | a :: b :: c :: d :: st :: nl :: gs =>
    let r1a := toSc a.toInt! false
    let r1b := toSc b.toInt! true
    let r2a := toSc c.toInt! false
    let r2b := toSc d.toInt! true
    let rec pairsOf : List String → List (Int × Int)
      | x :: y :: rest => ((x.toInt! * G) / 1000000000, cdivZ (y.toInt! * G) 1000000000) :: pairsOf rest
      | _ => []
    let nlev := nl.toInt!
    let t0 ← IO.monoMsNow
    let res := pairsRun r1a r1b r2a r2b st.toInt! nlev (pairsOf gs)
    for v in res do
      let f := (Float.ofInt v) / (Float.ofInt nlev) / (Float.ofInt G) / (Float.ofInt G) / 1099511627776.0 / 1.0e15
      IO.println s!"O {f.toString}"
    let t1 ← IO.monoMsNow
    IO.println s!"({t1 - t0} ms)"
  | _ => IO.println "usage"


def main (args : List String) : IO Unit := do
  match args with
  | "p" :: rest => mainPairs rest
  | _ => mainSingle args
