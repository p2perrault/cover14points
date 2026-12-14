import FCComp.KTab

/-!
# The table of cell bounds of `K` and the circle sweeps

* The table holds `⌈kcellRaw / 2²⁸⌉` (as `UInt32`, little endian in a `ByteArray`) for the cells
  `[i/N, (i+1)/N] × [j/N, (j+1)/N]`, `N = 2¹⁴`, `-D ≤ i < N + D`, `-D ≤ j < JM`, with
  `j < 0 ∨ 3j² ≤ (i + 1 + 4D)²` (a neighbourhood of the fundamental triangle `F`); other entries hold
  `0xFFFFFFFF` (unknown).
* The polar table holds the bounds of the polar cells `|v| ∈ [k ρ, (k+1) ρ]`,
  `arg v ∈ [j σ, (j+1) σ]` near the lattice point `0`.
* `sweepK r1 r2`: for the pieces `{r e^{iα} : r ∈ [r1, r2], α ∈ [a, b]}` of the twelfth of the circle,
  a centre `c` with lattice coordinates is folded exactly into `F` (the wallpaper group `p6m` acts by
  integer matrices on lattice coordinates); every point of the piece is within `eps` of `c`, so its
  image is within `eps` of the folded centre, and `K` is bounded by the maximum of the table over the
  cells of that ball.
-/

namespace FourteenCover.C64

/-! ### Packed tables -/

@[inline] def pushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  let n := v.toNat
  (((b.push (n % 256).toUInt8).push ((n / 256) % 256).toUInt8).push ((n / 65536) % 256).toUInt8).push
    (n / 16777216).toUInt8

@[inline] def getU32 (b : ByteArray) (k : Nat) : UInt32 :=
  let o := 4 * k
  ((b.get! o).toNat + 256 * (b.get! (o + 1)).toNat + 65536 * (b.get! (o + 2)).toNat +
    16777216 * (b.get! (o + 3)).toNat).toUInt32

/-- The unknown value. -/
def UNK : UInt32 := 0xFFFFFFFF

/-- Stored value of a raw bound: `⌈v / 2²⁸⌉` (`UNK` if too large). -/
@[inline] def toStored (v : I) : UInt32 :=
  if v ≤ 0 then 0 else
  let q := ceilShr v 28
  if q < 4294967295 then q.toNat.toUInt32 else UNK

/-! ### The Cartesian table -/

/-- Geometry of the table: cells of size `2^cs` (scale `2²⁷`), `N = 2^(27 − cs)` cells per unit, margin
`D` cells, `-D ≤ i < N + D`, `-D ≤ j < JM`. -/
structure TGeom where
  cs : I
  N : I
  D : I
  JM : I
  NJ : Nat
  NI : Nat

def mkGeom (cs D : Nat) : TGeom :=
  let N : Nat := 2 ^ (27 - cs)
  let JM : Nat := (Float.floor (Float.ofNat (N + 4 * D) / 1.7320508075688772)).toUInt64.toNat + 3
  ⟨Int64.ofNat cs, Int64.ofNat N, Int64.ofNat D, Int64.ofNat JM, JM + D, N + 2 * D⟩

/-- The cell `(i, j)` is computed. -/
@[inline] def tValid (g : TGeom) (i j : I) : Bool :=
  j < 0 || decide (3 * j * j ≤ (i + 1 + 4 * g.D) * (i + 1 + 4 * g.D))

/-- Row `i` of the table. -/
def tRow (g : TGeom) (i : I) (j : I) (n : Nat) (acc : ByteArray) : ByteArray :=
  match n with
  | 0 => acc
  | n + 1 =>
    let w : I := 1 <<< g.cs
    let v := if tValid g i j then toStored (kcellRaw (i * w) ((i + 1) * w) (j * w) ((j + 1) * w)) else UNK
    tRow g i (j + 1) n (pushU32 acc v)

/-- Rows `i ∈ [i, i + n)`. -/
def tRows (g : TGeom) (i : I) (n : Nat) (acc : ByteArray) : ByteArray :=
  match n with
  | 0 => acc
  | n + 1 => tRows g (i + 1) n (tRow g i (-g.D) g.NJ acc)

/-- The table, computed in `nch` parallel chunks of rows. -/
def buildTable (g : TGeom) (nch : Nat) : ByteArray :=
  let rowsPer := (g.NI + nch - 1) / nch
  let tasks := (List.range nch).map fun c =>
    Task.spawn fun _ =>
      let r0 := c * rowsPer
      let r1 := min g.NI (r0 + rowsPer)
      tRows g (Int64.ofNat r0 - g.D) (r1 - r0) (ByteArray.mkEmpty (4 * g.NJ * (r1 - r0)))
  tasks.foldl (fun acc t => acc ++ t.get) (ByteArray.mkEmpty (4 * g.NJ * g.NI))

/-! ### Dilation: `D(i, j) = max T(i', j')` over `|i' − i| ≤ W`, `|j' − j| ≤ W` (inside the domain) -/

/-- Maximum of `getU32 T (base + (lo + t) · stride)` over `t < n` (and `acc`). -/
def maxStride (T : ByteArray) (base stride : Nat) (lo : Nat) (n : Nat) (acc : UInt32) : UInt32 :=
  match n with
  | 0 => acc
  | n + 1 => maxStride T base stride (lo + 1) n (max acc (getU32 T (base + lo * stride)))

/-- Row `r` of the dilation along `j`, columns `c ∈ [c, c + n)`. -/
def dilJRow (g : TGeom) (T : ByteArray) (W : Nat) (r : Nat) (c : Nat) (n : Nat) (out : ByteArray) : ByteArray :=
  match n with
  | 0 => out
  | n + 1 =>
    let lo := c - W
    let hi := min (g.NJ - 1) (c + W)
    dilJRow g T W r (c + 1) n (pushU32 out (maxStride T (r * g.NJ) 1 lo (hi + 1 - lo) 0))

def dilJRows (g : TGeom) (T : ByteArray) (W : Nat) (r : Nat) (n : Nat) (out : ByteArray) : ByteArray :=
  match n with
  | 0 => out
  | n + 1 => dilJRows g T W (r + 1) n (dilJRow g T W r 0 g.NJ out)

/-- Dilation along `j` (within rows). -/
def dilJ (g : TGeom) (T : ByteArray) (W : Nat) : ByteArray :=
  dilJRows g T W 0 g.NI (ByteArray.mkEmpty (4 * g.NJ * g.NI))

/-- Row `r` of the dilation along `i`, columns `c ∈ [c, c + n)`. -/
def dilIRow (g : TGeom) (T : ByteArray) (W : Nat) (r : Nat) (c : Nat) (n : Nat) (out : ByteArray) : ByteArray :=
  match n with
  | 0 => out
  | n + 1 =>
    let lo := r - W
    let hi := min (g.NI - 1) (r + W)
    dilIRow g T W r (c + 1) n (pushU32 out (maxStride T c g.NJ lo (hi + 1 - lo) 0))

def dilIRows (g : TGeom) (T : ByteArray) (W : Nat) (r : Nat) (n : Nat) (out : ByteArray) : ByteArray :=
  match n with
  | 0 => out
  | n + 1 => dilIRows g T W (r + 1) n (dilIRow g T W r 0 g.NJ out)

/-- Dilation along `i`. -/
def dilI (g : TGeom) (T : ByteArray) (W : Nat) : ByteArray :=
  dilIRows g T W 0 g.NI (ByteArray.mkEmpty (4 * g.NJ * g.NI))

def dilate (g : TGeom) (T : ByteArray) (W : Nat) : ByteArray := dilI g (dilJ g T W) W

/-! ### The polar table -/

def PDR : I := 8192
def PNR : Nat := 983
def PSEC : I := 245760
def PNS : Nat := 512
def PR0 : I := 8052736

def pRow (k : Nat) (j : Nat) (n : Nat) (acc : ByteArray) : ByteArray :=
  match n with
  | 0 => acc
  | n + 1 =>
    let kk : I := Int64.ofNat k
    let jj : I := Int64.ofNat j
    let v := toStored (kpolarRaw (kk * PDR) ((kk + 1) * PDR) (jj * PSEC) ((jj + 1) * PSEC))
    pRow k (j + 1) n (pushU32 acc v)

def buildPolar (nch : Nat) : ByteArray :=
  let per := (PNR + nch - 1) / nch
  let tasks := (List.range nch).map fun c =>
    Task.spawn fun _ =>
      let k0 := c * per
      let k1 := min PNR (k0 + per)
      (List.range (k1 - k0)).foldl (fun acc t => pRow (k0 + t) 0 PNS acc) (ByteArray.mkEmpty (4 * PNS * (k1 - k0)))
  tasks.foldl (fun acc t => acc ++ t.get) (ByteArray.mkEmpty (4 * PNS * PNR))

/-! ### Folding onto `F` in lattice coordinates (scale `2²⁷`)

The point `a (2, 0) + b (1, √3)`; `F = {0 ≤ b ≤ a, 2a + b ≤ 1}`. Generators: translations,
`(a, b) ↦ (a + b, −b)` (conjugation), `(a, b) ↦ (b, a)` (reflection in the line at 30°),
`(a, b) ↦ (1 − a − b, b)` (reflection in `x = 1`). -/

def foldLoop (a b : I) : Nat → I × I
  | 0 => (a, b)
  | n + 1 =>
    if b < 0 then foldLoop (a + b) (-b) n
    else if a < b then foldLoop b a n
    else if 134217728 < 2 * a + b then foldLoop (134217728 - a - b) b n
    else (a, b)

/-- The two components of `foldLoop`, computed separately (no allocation). -/
def foldLoopA (a b : I) : Nat → I
  | 0 => a
  | n + 1 =>
    if b < 0 then foldLoopA (a + b) (-b) n
    else if a < b then foldLoopA b a n
    else if 134217728 < 2 * a + b then foldLoopA (134217728 - a - b) b n
    else a

def foldLoopB (a b : I) : Nat → I
  | 0 => b
  | n + 1 =>
    if b < 0 then foldLoopB (a + b) (-b) n
    else if a < b then foldLoopB b a n
    else if 134217728 < 2 * a + b then foldLoopB (134217728 - a - b) b n
    else b

/-- First reduction step (translations): `(a, b) ↦ (a − m, b − j)`. -/
@[inline] def foldPreB (b : I) : I := b - ((b + 67108864) >>> 27) * 134217728
@[inline] def foldPreA (a b : I) : I := a - ((2 * a + foldPreB b + 134217728) >>> 28) * 134217728

def foldLat (a b : I) : I × I := foldLoop (foldPreA a b) (foldPreB b) 64

/-! ### Lookups -/

/-- Maximum of `getU32 T` over the entries `base + k`, `k ∈ [k, k + n)`. -/
def maxRow (T : ByteArray) (base : Nat) (k : Nat) (n : Nat) (acc : UInt32) : UInt32 :=
  match n with
  | 0 => acc
  | n + 1 => maxRow T base (k + 1) n (max acc (getU32 T (base + k)))

/-- Maximum over the rows `r ∈ [r, r + n)` (row length `nj`), columns `[c, c + m)`. -/
def maxRect (T : ByteArray) (nj : Nat) (r : Nat) (n : Nat) (c m : Nat) (acc : UInt32) : UInt32 :=
  match n with
  | 0 => acc
  | n + 1 => maxRect T nj (r + 1) n c m (maxRow T (r * nj) c m acc)

/-- Maximum of the dilated table over the cells meeting the `e2`-neighbourhood of the box
`{qx} × [qyl, qyh]`; `-1`: outside the domain or unknown. -/
def cartMax (g : TGeom) (DT : ByteArray) (W qx qyl qyh e2 : I) : I :=
  let i0 := (qx - e2) >>> g.cs
  let i1 := (qx + e2) >>> g.cs
  let j0 := (qyl - e2) >>> g.cs
  let j1 := (qyh + e2) >>> g.cs
  if i0 - W < -g.D || g.N + g.D ≤ i1 + W || j0 - W < -g.D || g.JM ≤ j1 + W then -1 else
  let m := maxRect DT g.NJ (i0 + g.D).toNat (i1 - i0 + 1).toNat (j0 + g.D).toNat (j1 - j0 + 1).toNat 0
  if m == UNK then -1 else Int64.ofNat m.toNat

/-- Ring maxima of the polar table. -/
def ringMax (PT : ByteArray) : ByteArray :=
  (List.range PNR).foldl (fun acc k => pushU32 acc (maxRow PT (k * PNS) 0 PNS 0)) (ByteArray.mkEmpty (4 * PNR))

/-- Maximum of the polar table over the polar cells meeting the `eps`-ball around the box
`{qx} × [qyl, qyh]` (or its mirror images in the lines at 0° and 30°); `-1`: failure. -/
def polarJ (qx qyl qyh : I) (ql e : Int) : Int × Int :=
  if ql ≤ e then (0, PNS - 1) else
  match argBox qx qx qyl qyh with
  | none => (0, PNS - 1)
  | some (pl, ph) =>
    if pl < -754974720 || 754974720 < ph then (0, PNS - 1) else
    let s := (isqrtLo (toI (ql * ql - e * e))).toInt
    if s ≤ 0 then (0, PNS - 1) else
    let bg := FourteenCover.C.cdiv (e * 240317185) s
    (max 0 ((pl.toInt - bg) / 245760 - 1), min (PNS - 1 : Int) ((ph.toInt + bg) / 245760 + 1))

def polarMax (PT RM : ByteArray) (qx qyl qyh eps : I) : I :=
  if qx < 0 || qyl < 0 then -1 else
  let ql := (isqrtLo (qx * qx + qyl * qyl)).toInt
  let qh := (isqrtHi (qx * qx + qyh * qyh)).toInt
  let e := eps.toInt
  let k0 := max 0 ((ql - e) / 8192 - 1)
  let k1 := min (PNR - 1 : Int) ((qh + e) / 8192 + 1)
  let jr := polarJ qx qyl qyh ql e
  let j0 := jr.1
  let j1 := jr.2
  if k1 < k0 then -1 else
  let m :=
    if 4 * (j1 - j0 + 1) ≥ PNS then maxRow RM 0 k0.toNat (k1 - k0 + 1).toNat 0
    else maxRect PT PNS k0.toNat (k1 - k0 + 1).toNat j0.toNat (j1 - j0 + 1).toNat 0
  if m == UNK then -1 else Int64.ofNat m.toNat

/-! ### The sweep -/

/-- `G/12` (a twelfth of the circle, grid units). -/
def G12 : I := 125829120

/-- A centre with lattice coordinates near the box `[xl, xh] × [yl, yh]` (a Float proposal; any choice
is valid). -/
def pieceCentre (xl xh yl yh : I) : I × I :=
  let cyf := (i64F yl + i64F yh) / 2.0
  let cxf := (i64F xl + i64F xh) / 2.0
  let bcf := Float.round (cyf / 1.7320508075688772)
  (fromFloat (Float.round ((cxf - bcf) / 2.0)), fromFloat bcf)

/-- Lower bound of `√3 b` (scale `2²⁷`). -/
@[inline] def s3lo (b : I) : I := if 0 ≤ b then (b * S3LO27) >>> 27 else (b * S3HI27) >>> 27

/-- Upper bound of `√3 b` (scale `2²⁷`). -/
@[inline] def s3hi (b : I) : I := if 0 ≤ b then ceilShr (b * S3HI27) 27 else ceilShr (b * S3LO27) 27

/-- The tail of `pieceMax`: the folding of the centre `(ac, bc)` and the lookup within `eps`. -/
def pieceTail (g : TGeom) (DT PT RM : ByteArray) (W eps ac bc : I) : I :=
  let a0 := foldPreA ac bc
  let b0 := foldPreB bc
  let qa := foldLoopA a0 b0 64
  let qb := foldLoopB a0 b0 64
  let qx := 2 * qa + qb
  let qyl := s3lo qb
  let qyh := s3hi qb
  if 0 ≤ qx && 0 ≤ qyl && isqrtHi (qx * qx + qyh * qyh) + eps < PR0 then
    (if 0 ≤ qb && qb ≤ qa then polarMax PT RM qx qyl qyh eps else -1)
  else cartMax g DT W qx qyl qyh (max 0 (eps - (W <<< g.cs)))

/-- The radius around the centre `(ac, bc)` covering the piece (box `[xl, xh] × [yl, yh]`). -/
def pieceEps (xl xh yl yh ac bc half rmdphi : I) : I :=
  let cx := 2 * ac + bc
  let cyl := s3lo bc
  let cyh := s3hi bc
  let dx := max (iabs (xl - cx)) (iabs (xh - cx))
  let dy := max (iabs (yh - cyl)) (iabs (cyh - yl))
  half + rmdphi + dx + dy + 2

/-- One piece with midpoint angle `256 j` (`0 ≤ j ≤ 491520`): the bound of `K` (stored scale),
`-1` on failure. -/
def pieceMax (g : TGeom) (DT PT RM : ByteArray) (W rm half rmdphi : I) (j : Nat) : I :=
  let c := FourteenCover.C.cosTab[j]!
  let s := FourteenCover.C.cosTab[1474560 - j]!
  if !(small c.lo && small c.hi && small s.lo && small s.hi) then -1 else
  let xl := mulFl rm (toI c.lo)
  let xh := mulCe rm (toI c.hi)
  let yl := mulFl rm (toI s.lo)
  let yh := mulCe rm (toI s.hi)
  let ab := pieceCentre xl xh yl yh
  let ac := ab.1
  let bc := ab.2
  if !(inB ac 17179869184 && inB bc 17179869184) then -1 else
  pieceTail g DT PT RM W (pieceEps xl xh yl yh ac bc half rmdphi) ac bc

/-- Even divisors of `491520 = 2¹⁵ · 15` (piece lengths are `256 d` grid units). -/
def evenDivs : List Nat :=
  ((List.range 15).flatMap fun e => [1, 3, 5, 15].map fun f => 2 ^ (e + 1) * f).mergeSort (· ≥ ·)

/-- `Σ (b − a) · max_piece` over the pieces of `[0, G/12]` (`r1, r2` at scale `2²⁷`); `A_K(r) ≤ 3π · result / G²`
for `r ∈ [r1, r2]`. Pieces have length `256 d` (`d` even, `d ∣ 491520`), about `2/N` in arc length;
`DT` is the table dilated by `W`. A huge value signals a failure. -/
def sweepK (g : TGeom) (DT PT RM : ByteArray) (W : I) (r1 r2 : Int) : Int :=
  let Pneed : Int := max 8 (FourteenCover.C.cdiv (355 * r2 * g.N.toInt) (113 * 12 * 134217728))
  let d : Nat := ((evenDivs.filter fun (dd : Nat) => Pneed * (dd : Int) ≤ 491520).head?).getD 2
  let P : Nat := 491520 / d
  let rm : Int := (r1 + r2) / 2
  let half : Int := max (r2 - rm) (rm - r1)
  let rmdphi : Int := FourteenCover.C.cdiv (r2 * (128 * d) * 416118) 100000000000000
  let rmI := toI rm
  let halfI := toI half
  let rdI := toI rmdphi
  let rec go (k : Nat) (n : Nat) (acc : I) : I :=
    match n with
    | 0 => acc
    | n + 1 =>
      let v := pieceMax g DT PT RM W rmI halfI rdI (k * d + d / 2)
      if v < 0 then -1 else go (k + 1) n (acc + v)
  let s := go 0 P 0
  if s < 0 then 4611686018427387904 else (256 * d : Int) * s.toInt

end FourteenCover.C64
