import FourteenCover.KCellInt

/-!
# Packed tables: the semantics of `buildTable`, `buildPolar`, `ringMax`, the dilations and the
maximum lookups

A table is a `ByteArray` holding `UInt32` values (4 bytes each). `TabOK b n F` says that `b` holds the
values `F 0, …, F (n − 1)`.

Everything in this file is proved (no `sorry`).
-/

namespace FourteenCover.KT

open FourteenCover.C64 FourteenCover.I64 FourteenCover.KC

/-! ### Bytes -/

lemma size_eq_data (b : ByteArray) : b.size = b.data.size := by cases b; rfl

lemma data_push (b : ByteArray) (x : UInt8) : (b.push x).data = b.data.push x := by cases b; rfl

lemma size_push (b : ByteArray) (x : UInt8) : (b.push x).size = b.size + 1 := by
  rw [size_eq_data, size_eq_data, data_push, Array.size_push]

lemma data_append (a b : ByteArray) : (a ++ b).data = a.data ++ b.data := by
  cases a with
  | mk a =>
  cases b with
  | mk b =>
  show (ByteArray.copySlice ⟨b⟩ 0 ⟨a⟩ (ByteArray.size ⟨a⟩) (ByteArray.size ⟨b⟩) false).data = a ++ b
  simp only [ByteArray.copySlice, ByteArray.size, Nat.zero_add, Nat.sub_zero, Nat.min_self,
    Array.extract_all]
  rw [Array.extract_empty_of_stop_le_start _ (by omega), Array.append_nil]

lemma size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  rw [size_eq_data, size_eq_data, size_eq_data, data_append, Array.size_append]

lemma size_mkEmpty (c : ℕ) : (ByteArray.mkEmpty c).size = 0 := rfl

lemma get!_eq (b : ByteArray) (i : ℕ) (h : i < b.size) : b.get! i = b.data[i]'(by rwa [← size_eq_data]) := by
  cases b with
  | mk a =>
  show a.get! i = _
  simp only [Array.get!, Array.getD]
  rw [dif_pos (by simpa [ByteArray.size] using h)]
  rfl

lemma get!_push_lt (b : ByteArray) (x : UInt8) (i : ℕ) (h : i < b.size) : (b.push x).get! i = b.get! i := by
  rw [get!_eq _ _ (by rw [size_push]; omega), get!_eq _ _ h]
  simp only [data_push]
  rw [Array.getElem_push_lt]

lemma get!_push_eq (b : ByteArray) (x : UInt8) : (b.push x).get! b.size = x := by
  cases b with
  | mk a =>
  show (a.push x).get! a.size = x
  simp only [Array.get!, Array.getD, Array.size_push, Nat.lt_succ_self, dite_true]
  exact Array.getElem_push_eq a x

lemma get!_append_lt (a b : ByteArray) (i : ℕ) (h : i < a.size) : (a ++ b).get! i = a.get! i := by
  rw [get!_eq _ _ (by rw [size_append]; omega), get!_eq _ _ h]
  simp only [data_append]
  rw [Array.getElem_append_left]

lemma get!_append_ge (a b : ByteArray) (i : ℕ) (h1 : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b).get! i = b.get! (i - a.size) := by
  rw [get!_eq _ _ (by rw [size_append]; omega), get!_eq _ _ (by omega)]
  simp only [data_append]
  rw [Array.getElem_append_right (by rw [← size_eq_data]; omega)]
  simp only [size_eq_data]

/-! ### `UInt32` values -/

lemma toNat_toUInt8 (n : ℕ) : n.toUInt8.toNat = n % 256 := UInt8.toNat_ofNat

lemma toNat_toUInt32 (n : ℕ) : n.toUInt32.toNat = n % 4294967296 := UInt32.toNat_ofNat

lemma size_pushU32 (b : ByteArray) (v : UInt32) : (pushU32 b v).size = b.size + 4 := by
  unfold pushU32
  simp only [size_push]

lemma getU32_pushU32_lt (b : ByteArray) (v : UInt32) (k : ℕ) (h : 4 * k + 3 < b.size) :
    getU32 (pushU32 b v) k = getU32 b k := by
  unfold getU32 pushU32
  simp only
  rw [get!_push_lt _ _ _ (by simp only [size_push]; omega), get!_push_lt _ _ _ (by simp only [size_push]; omega),
    get!_push_lt _ _ _ (by simp only [size_push]; omega), get!_push_lt _ _ _ (by omega),
    get!_push_lt _ _ _ (by simp only [size_push]; omega), get!_push_lt _ _ _ (by simp only [size_push]; omega),
    get!_push_lt _ _ _ (by simp only [size_push]; omega), get!_push_lt _ _ _ (by omega),
    get!_push_lt _ _ _ (by simp only [size_push]; omega), get!_push_lt _ _ _ (by simp only [size_push]; omega),
    get!_push_lt _ _ _ (by simp only [size_push]; omega), get!_push_lt _ _ _ (by omega),
    get!_push_lt _ _ _ (by simp only [size_push]; omega), get!_push_lt _ _ _ (by simp only [size_push]; omega),
    get!_push_lt _ _ _ (by simp only [size_push]; omega), get!_push_lt _ _ _ (by omega)]

lemma getU32_pushU32_eq (b : ByteArray) (v : UInt32) (k : ℕ) (h : b.size = 4 * k) :
    getU32 (pushU32 b v) k = v := by
  unfold getU32 pushU32
  simp only
  rw [← h]
  have e1 : b.size + 1 = (b.push (v.toNat % 256).toUInt8).size := by rw [size_push]
  have e2 : b.size + 2 = ((b.push (v.toNat % 256).toUInt8).push ((v.toNat / 256) % 256).toUInt8).size := by
    simp only [size_push]
  have e3 : b.size + 3 = (((b.push (v.toNat % 256).toUInt8).push ((v.toNat / 256) % 256).toUInt8).push
      ((v.toNat / 65536) % 256).toUInt8).size := by simp only [size_push]
  rw [get!_push_lt _ _ _ (by simp only [size_push]; omega), get!_push_lt _ _ _ (by simp only [size_push]; omega),
    get!_push_lt _ _ _ (by omega), get!_push_eq]
  rw [get!_push_lt _ _ _ (by simp only [size_push]; omega), get!_push_lt _ _ _ (by simp only [size_push]; omega),
    e1, get!_push_eq]
  rw [get!_push_lt _ _ _ (by simp only [size_push]; omega), e2, get!_push_eq]
  rw [e3, get!_push_eq]
  apply UInt32.toNat.inj
  rw [toNat_toUInt32, toNat_toUInt8, toNat_toUInt8, toNat_toUInt8, toNat_toUInt8]
  have := v.toNat_lt_size
  have hs : UInt32.size = 4294967296 := rfl
  omega

lemma getU32_append_lt (a b : ByteArray) (k : ℕ) (h : 4 * k + 3 < a.size) :
    getU32 (a ++ b) k = getU32 a k := by
  unfold getU32
  simp only
  rw [get!_append_lt _ _ _ (by omega), get!_append_lt _ _ _ (by omega), get!_append_lt _ _ _ (by omega),
    get!_append_lt _ _ _ (by omega)]

lemma getU32_append_ge (a b : ByteArray) (k m : ℕ) (ha : a.size = 4 * m) (h1 : m ≤ k)
    (h2 : 4 * k + 3 < a.size + b.size) : getU32 (a ++ b) k = getU32 b (k - m) := by
  unfold getU32
  simp only
  rw [get!_append_ge _ _ _ (by omega) (by omega), get!_append_ge _ _ _ (by omega) (by omega),
    get!_append_ge _ _ _ (by omega) (by omega), get!_append_ge _ _ _ (by omega) (by omega)]
  have e0 : 4 * k - a.size = 4 * (k - m) := by omega
  have e1 : 4 * k + 1 - a.size = 4 * (k - m) + 1 := by omega
  have e2 : 4 * k + 2 - a.size = 4 * (k - m) + 2 := by omega
  have e3 : 4 * k + 3 - a.size = 4 * (k - m) + 3 := by omega
  rw [e0, e1, e2, e3]

/-! ### Tables -/

/-- `b` holds the values `F 0, …, F (n − 1)`. -/
def TabOK (b : ByteArray) (n : ℕ) (F : ℕ → UInt32) : Prop :=
  b.size = 4 * n ∧ ∀ k < n, getU32 b k = F k

lemma TabOK_empty (c : ℕ) (F : ℕ → UInt32) : TabOK (ByteArray.mkEmpty c) 0 F :=
  ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

lemma TabOK_push {b : ByteArray} {n : ℕ} {F : ℕ → UInt32} (h : TabOK b n F) {v : UInt32} (hv : F n = v) :
    TabOK (pushU32 b v) (n + 1) F := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [size_pushU32, h1]; ring, fun k hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
  · rw [getU32_pushU32_lt _ _ _ (by omega), h2 k hk]
  · subst hk
    rw [getU32_pushU32_eq _ _ _ h1, hv]

lemma TabOK_append {a b : ByteArray} {n m : ℕ} {F : ℕ → UInt32} (ha : TabOK a n F)
    (hb : TabOK b m (fun k => F (n + k))) : TabOK (a ++ b) (n + m) F := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  refine ⟨by rw [size_append, a1, b1]; ring, fun k hk => ?_⟩
  by_cases hkn : k < n
  · rw [getU32_append_lt _ _ _ (by omega), a2 k hkn]
  · rw [getU32_append_ge _ _ _ n a1 (by omega) (by rw [a1, b1]; omega), b2 (k - n) (by omega)]
    show F (n + (k - n)) = F k
    rw [Nat.add_sub_cancel' (by omega)]

/-! ### Maxima -/

lemma toNat_max (a b : UInt32) : (max a b).toNat = max a.toNat b.toNat := by
  show (if a ≤ b then b else a).toNat = _
  split_ifs with h
  · rw [UInt32.le_iff_toNat_le] at h; omega
  · rw [UInt32.le_iff_toNat_le] at h; omega

lemma maxStride_ge (T : ByteArray) (base stride : ℕ) :
    ∀ (n lo : ℕ) (acc : UInt32), acc.toNat ≤ (maxStride T base stride lo n acc).toNat ∧
      ∀ t < n, (getU32 T (base + (lo + t) * stride)).toNat ≤ (maxStride T base stride lo n acc).toNat
  | 0, lo, acc => ⟨le_refl _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | n + 1, lo, acc => by
    have ih := maxStride_ge T base stride n (lo + 1) (max acc (getU32 T (base + lo * stride)))
    unfold maxStride
    rw [toNat_max] at ih
    refine ⟨le_trans (le_max_left _ _) ih.1, fun t ht => ?_⟩
    rcases t with _ | t
    · simpa using le_trans (le_max_right _ _) ih.1
    · have := ih.2 t (by omega)
      rwa [show lo + 1 + t = lo + (t + 1) by ring] at this

lemma maxRow_ge (T : ByteArray) (base : ℕ) :
    ∀ (n k : ℕ) (acc : UInt32), acc.toNat ≤ (maxRow T base k n acc).toNat ∧
      ∀ t < n, (getU32 T (base + (k + t))).toNat ≤ (maxRow T base k n acc).toNat
  | 0, k, acc => ⟨le_refl _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | n + 1, k, acc => by
    have ih := maxRow_ge T base n (k + 1) (max acc (getU32 T (base + k)))
    unfold maxRow
    rw [toNat_max] at ih
    refine ⟨le_trans (le_max_left _ _) ih.1, fun t ht => ?_⟩
    rcases t with _ | t
    · simpa using le_trans (le_max_right _ _) ih.1
    · have := ih.2 t (by omega)
      rwa [show k + 1 + t = k + (t + 1) by ring] at this

lemma maxRect_ge (T : ByteArray) (nj c m : ℕ) :
    ∀ (n r : ℕ) (acc : UInt32), acc.toNat ≤ (maxRect T nj r n c m acc).toNat ∧
      ∀ t < n, ∀ u < m, (getU32 T ((r + t) * nj + (c + u))).toNat ≤ (maxRect T nj r n c m acc).toNat
  | 0, r, acc => ⟨le_refl _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | n + 1, r, acc => by
    have ih := maxRect_ge T nj c m n (r + 1) (maxRow T (r * nj) c m acc)
    have hrow := maxRow_ge T (r * nj) m c acc
    unfold maxRect
    refine ⟨le_trans hrow.1 ih.1, fun t ht u hu => ?_⟩
    rcases t with _ | t
    · simpa using le_trans (hrow.2 u hu) ih.1
    · have := ih.2 t (by omega) u hu
      rwa [show r + 1 + t = r + (t + 1) by ring] at this

/-! ### Folds over ranges and tasks -/

lemma foldl_range_inv {β : Type} (f : β → ℕ → β) (P : ℕ → β → Prop) (b0 : β) (h0 : P 0 b0)
    (hs : ∀ k b, P k b → P (k + 1) (f b k)) : ∀ n, P n ((List.range n).foldl f b0)
  | 0 => by simpa using h0
  | n + 1 => by
    rw [List.range_succ, List.foldl_append]
    exact hs n _ (foldl_range_inv f P b0 h0 hs n)

lemma foldl_tasks (f : ℕ → ByteArray) (nch : ℕ) (init : ByteArray) :
    ((List.range nch).map fun c => Task.spawn fun _ => f c).foldl (fun acc t => acc ++ t.get) init =
      (List.range nch).foldl (fun acc c => acc ++ f c) init := by
  rw [List.foldl_map]
  rfl

/-! ### Iterated increments -/

lemma iter_toInt : ∀ (t : ℕ) (x : Int64), -2 ^ 40 < x.toInt → x.toInt + t < 2 ^ 40 →
    ((· + 1)^[t] x).toInt = x.toInt + t
  | 0, x, _, _ => by simp
  | t + 1, x, h1, h2 => by
    rw [Function.iterate_succ_apply]
    have e1 : (1 : Int64).toInt = 1 := rfl
    have e : (x + 1).toInt = x.toInt + 1 := by
      rw [toInt_add _ _ (by rw [e1]; unfold T; omega) (by rw [e1]; unfold T; omega), e1]
    rw [iter_toInt t (x + 1) (by rw [e]; omega) (by rw [e]; push_cast at h2 ⊢; omega), e]
    push_cast; ring

/-! ### Geometry of the Cartesian table -/

/-- The geometry used: cells of `2¹³` (scale `2²⁷`), `N = 2¹⁴`, `D = 24`, `JM = 9517`. -/
structure GeomOK (g : TGeom) : Prop where
  cs : g.cs.toInt = 13
  N : g.N.toInt = 16384
  D : g.D.toInt = 24
  JM : g.JM.toInt = 9517
  NJ : g.NJ = 9541
  NI : g.NI = 16432

/-- The value of the cell `(i, j)`. -/
def cellV (g : TGeom) (i j : Int64) : UInt32 :=
  let w : Int64 := 1 <<< g.cs
  if tValid g i j then toStored (kcellRaw (i * w) ((i + 1) * w) (j * w) ((j + 1) * w)) else UNK

/-- The entry `idx` of the table: the cell `(idx / NJ − D, idx % NJ − D)`. -/
def tabF (g : TGeom) (idx : ℕ) : UInt32 :=
  cellV g (Int64.ofInt ((idx / g.NJ : ℕ) - 24)) (Int64.ofInt ((idx % g.NJ : ℕ) - 24))

lemma tRow_spec (g : TGeom) (i : Int64) {F : ℕ → UInt32} :
    ∀ (n : ℕ) (j : Int64) (acc : ByteArray) (base : ℕ), TabOK acc base F →
      (∀ t < n, F (base + t) = cellV g i ((· + 1)^[t] j)) → TabOK (tRow g i j n acc) (base + n) F
  | 0, j, acc, base, h, _ => by simpa [tRow] using h
  | n + 1, j, acc, base, h, hF => by
    unfold tRow
    have h1 : TabOK (pushU32 acc (cellV g i j)) (base + 1) F := TabOK_push h (by simpa using hF 0 (by omega))
    have := tRow_spec g i n (j + 1) _ (base + 1) h1 (fun t ht => by
      have := hF (t + 1) (by omega)
      rw [Function.iterate_succ_apply] at this
      rw [← this]; congr 1; ring)
    rw [show base + 1 + n = base + (n + 1) by ring] at this
    exact this

lemma tRows_spec (g : TGeom) {F : ℕ → UInt32} :
    ∀ (n : ℕ) (i : Int64) (acc : ByteArray) (base : ℕ), TabOK acc base F →
      (∀ t < n, ∀ u < g.NJ, F (base + t * g.NJ + u) = cellV g ((· + 1)^[t] i) ((· + 1)^[u] (-g.D))) →
      TabOK (tRows g i n acc) (base + n * g.NJ) F
  | 0, i, acc, base, h, _ => by simpa [tRows] using h
  | n + 1, i, acc, base, h, hF => by
    unfold tRows
    have h1 := tRow_spec g i g.NJ (-g.D) acc base h (fun u hu => by simpa using hF 0 (by omega) u hu)
    have := tRows_spec g n (i + 1) _ (base + g.NJ) h1 (fun t ht u hu => by
      have := hF (t + 1) (by omega) u hu
      rw [Function.iterate_succ_apply] at this
      rw [← this]; congr 1; ring)
    rw [show base + g.NJ + n * g.NJ = base + (n + 1) * g.NJ by ring] at this
    exact this

lemma neg_D_toInt (g : TGeom) (hg : GeomOK g) : (-g.D).toInt = -24 := by
  rw [toInt_neg _ (by rw [hg.D]; unfold T; norm_num), hg.D]

theorem buildTable_spec (g : TGeom) (hg : GeomOK g) (nch : ℕ) (hn : 0 < nch) :
    TabOK (buildTable g nch) (g.NI * g.NJ) (tabF g) := by
  unfold buildTable
  simp only
  rw [foldl_tasks]
  set rp := (g.NI + nch - 1) / nch with hrp
  have hrp1 : g.NI ≤ nch * rp := by
    have h1 := Nat.div_add_mod (g.NI + nch - 1) nch
    have h2 := Nat.mod_lt (g.NI + nch - 1) hn
    rw [← hrp] at h1
    generalize nch * rp = P at h1 ⊢
    omega
  have key := foldl_range_inv (fun acc c => acc ++ tRows g (Int64.ofNat (c * rp) - g.D)
      (min g.NI (c * rp + rp) - c * rp) (ByteArray.mkEmpty (4 * g.NJ * (min g.NI (c * rp + rp) - c * rp))))
    (fun c b => TabOK b (min g.NI (c * rp) * g.NJ) (tabF g)) (ByteArray.mkEmpty (4 * g.NJ * g.NI))
    (by simpa using TabOK_empty _ (tabF g))
    (fun c b hb => by
      dsimp only at hb ⊢
      by_cases hc : c * rp ≤ g.NI
      · have hm : min g.NI (c * rp) = c * rp := min_eq_right hc
        rw [hm] at hb
        have hm2 : min g.NI ((c + 1) * rp) = min g.NI (c * rp + rp) := by rw [add_mul, one_mul]
        rw [hm2]
        have hch := tRows_spec g (F := fun k => tabF g (c * rp * g.NJ + k))
          (min g.NI (c * rp + rp) - c * rp) (Int64.ofNat (c * rp) - g.D)
          (ByteArray.mkEmpty (4 * g.NJ * (min g.NI (c * rp + rp) - c * rp))) 0 (TabOK_empty _ _)
          (fun t ht u hu => by
            simp only [zero_add]
            unfold tabF
            have hidx : (c * rp * g.NJ + (t * g.NJ + u)) / g.NJ = c * rp + t := by
              rw [show c * rp * g.NJ + (t * g.NJ + u) = u + (c * rp + t) * g.NJ by ring,
                Nat.add_mul_div_right _ _ (by rw [hg.NJ]; norm_num), Nat.div_eq_of_lt hu, zero_add]
            have hmod : (c * rp * g.NJ + (t * g.NJ + u)) % g.NJ = u := by
              rw [show c * rp * g.NJ + (t * g.NJ + u) = u + (c * rp + t) * g.NJ by ring,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
            rw [hidx, hmod]
            have hNI := hg.NI
            have hNJ := hg.NJ
            have ht' : c * rp + t < 16432 := by omega
            congr 1
            · apply i64_ext
              have e0 : (Int64.ofNat (c * rp) - g.D).toInt = (c * rp : ℕ) - 24 := by
                rw [toInt_sub _ _ (by rw [toInt_ofNat _ (by unfold T; push_cast; omega), hg.D]; unfold T; omega)
                  (by rw [toInt_ofNat _ (by unfold T; push_cast; omega), hg.D]; unfold T; omega),
                  toInt_ofNat _ (by unfold T; push_cast; omega), hg.D]
              rw [iter_toInt _ _ (by rw [e0]; omega) (by rw [e0]; push_cast; omega), e0,
                toInt_ofInt _ (by unfold T; push_cast; omega) (by unfold T; push_cast; omega)]
              push_cast; ring
            · apply i64_ext
              rw [iter_toInt _ _ (by rw [neg_D_toInt g hg]; omega) (by rw [neg_D_toInt g hg]; omega),
                neg_D_toInt g hg, toInt_ofInt _ (by unfold T; omega) (by unfold T; omega)]
              ring)
        simp only [zero_add] at hch
        have := TabOK_append hb hch
        have hle : c * rp ≤ min g.NI (c * rp + rp) := le_min hc (Nat.le_add_right _ _)
        rwa [← add_mul, Nat.add_sub_cancel' hle] at this
      · push_neg at hc
        have hm : min g.NI (c * rp) = g.NI := min_eq_left hc.le
        have hm2 : min g.NI ((c + 1) * rp) = g.NI := min_eq_left (by nlinarith)
        rw [hm] at hb
        rw [hm2]
        have h0 : min g.NI (c * rp + rp) - c * rp = 0 := by omega
        rw [h0]
        have := TabOK_append hb (TabOK_empty (4 * g.NJ * 0) (fun k => tabF g (g.NI * g.NJ + k)))
        simpa using this) nch
  simp only at key
  rwa [min_eq_left hrp1] at key

/-! ### The polar table -/

/-- The entry of the polar cell `(k, j)`. -/
def polV (k j : ℕ) : UInt32 :=
  toStored (kpolarRaw (Int64.ofNat k * PDR) ((Int64.ofNat k + 1) * PDR) (Int64.ofNat j * PSEC)
    ((Int64.ofNat j + 1) * PSEC))

def polF (idx : ℕ) : UInt32 := polV (idx / 512) (idx % 512)

lemma pRow_spec (k : ℕ) {F : ℕ → UInt32} :
    ∀ (n j : ℕ) (acc : ByteArray) (base : ℕ), TabOK acc base F →
      (∀ t < n, F (base + t) = polV k (j + t)) → TabOK (pRow k j n acc) (base + n) F
  | 0, j, acc, base, h, _ => by simpa [pRow] using h
  | n + 1, j, acc, base, h, hF => by
    unfold pRow
    have h1 : TabOK (pushU32 acc (polV k j)) (base + 1) F := TabOK_push h (by simpa using hF 0 (by omega))
    have := pRow_spec k n (j + 1) _ (base + 1) h1 (fun t ht => by
      have := hF (t + 1) (by omega)
      rw [show j + 1 + t = j + (t + 1) by ring, ← this]; congr 1; ring)
    rw [show base + 1 + n = base + (n + 1) by ring] at this
    exact this

theorem buildPolar_spec (nch : ℕ) (hn : 0 < nch) : TabOK (buildPolar nch) (983 * 512) polF := by
  unfold buildPolar
  simp only
  rw [foldl_tasks]
  set per := (PNR + nch - 1) / nch with hper
  have hPNR : PNR = 983 := rfl
  have hPNS : PNS = 512 := rfl
  have hper1 : 983 ≤ nch * per := by
    have h1 := Nat.div_add_mod (PNR + nch - 1) nch
    have h2 := Nat.mod_lt (PNR + nch - 1) hn
    rw [← hper, hPNR] at h1
    rw [hPNR] at h2
    generalize nch * per = P at h1 ⊢
    omega
  have chunk : ∀ k0 m : ℕ, ∀ (init : ByteArray) (base : ℕ), TabOK init base polF → base = k0 * 512 →
      TabOK ((List.range m).foldl (fun acc t => pRow (k0 + t) 0 PNS acc) init) ((k0 + m) * 512) polF := by
    intro k0 m init base hinit hbase
    have := foldl_range_inv (fun acc t => pRow (k0 + t) 0 PNS acc)
      (fun t b => TabOK b ((k0 + t) * 512) polF) init (by subst hbase; simpa using hinit)
      (fun t b hb => by
        simp only
        have := pRow_spec (k0 + t) PNS 0 b _ hb (fun u hu => by
          rw [hPNS] at hu
          unfold polF
          have e1 : ((k0 + t) * 512 + u) / 512 = k0 + t := by omega
          have e2 : ((k0 + t) * 512 + u) % 512 = u := by omega
          rw [e1, e2, zero_add])
        rwa [hPNS, show (k0 + t) * 512 + 512 = (k0 + (t + 1)) * 512 by ring] at this) m
    exact this
  have key := foldl_range_inv (fun acc c => acc ++ (List.range (min PNR (c * per + per) - c * per)).foldl
      (fun acc t => pRow (c * per + t) 0 PNS acc) (ByteArray.mkEmpty (4 * PNS * (min PNR (c * per + per) - c * per))))
    (fun c b => TabOK b (min 983 (c * per) * 512) polF) (ByteArray.mkEmpty (4 * PNS * PNR))
    (by simpa using TabOK_empty _ polF)
    (fun c b hb => by
      dsimp only at hb ⊢
      rw [hPNR]
      by_cases hc : c * per ≤ 983
      · have hm : min 983 (c * per) = c * per := min_eq_right hc
        rw [hm] at hb
        have hm2 : min 983 ((c + 1) * per) = min 983 (c * per + per) := by rw [add_mul, one_mul]
        rw [hm2]
        -- the chunk, shifted
        have hch : TabOK ((List.range (min 983 (c * per + per) - c * per)).foldl
            (fun acc t => pRow (c * per + t) 0 PNS acc) (ByteArray.mkEmpty
              (4 * PNS * (min 983 (c * per + per) - c * per))))
            ((min 983 (c * per + per) - c * per) * 512) (fun k => polF (c * per * 512 + k)) := by
          have shift : ∀ m : ℕ, ∀ (init : ByteArray) (base : ℕ),
              TabOK init base (fun k => polF (c * per * 512 + k)) → base = 0 →
              TabOK ((List.range m).foldl (fun acc t => pRow (c * per + t) 0 PNS acc) init) (m * 512)
                (fun k => polF (c * per * 512 + k)) := by
            intro m init base hinit hbase
            exact foldl_range_inv (fun acc t => pRow (c * per + t) 0 PNS acc)
              (fun t b => TabOK b (t * 512) (fun k => polF (c * per * 512 + k))) init
              (by subst hbase; simpa using hinit)
              (fun t b hb => by
                simp only
                have := pRow_spec (c * per + t) PNS 0 b _ hb (fun u hu => by
                  rw [hPNS] at hu
                  unfold polF
                  have e1 : (c * per * 512 + (t * 512 + u)) / 512 = c * per + t := by omega
                  have e2 : (c * per * 512 + (t * 512 + u)) % 512 = u := by omega
                  simp only [e1, e2, zero_add])
                rwa [hPNS, show t * 512 + 512 = (t + 1) * 512 by ring] at this) m
          exact shift _ _ 0 (TabOK_empty _ _) rfl
        have := TabOK_append hb hch
        have hle : c * per ≤ min 983 (c * per + per) := le_min hc (Nat.le_add_right _ _)
        rwa [← add_mul, Nat.add_sub_cancel' hle] at this
      · push_neg at hc
        have hm : min 983 (c * per) = 983 := min_eq_left hc.le
        have hm2 : min 983 ((c + 1) * per) = 983 := min_eq_left (by nlinarith)
        rw [hm] at hb
        rw [hm2]
        have h0 : min 983 (c * per + per) - c * per = 0 := by omega
        rw [h0]
        have := TabOK_append hb (TabOK_empty (4 * PNS * 0) (fun k => polF (983 * 512 + k)))
        simpa using this) nch
  simp only at key
  rwa [min_eq_left hper1] at key

/-- The ring maxima. -/
theorem ringMax_spec (PT : ByteArray) :
    TabOK (ringMax PT) 983 (fun k => maxRow PT (k * 512) 0 512 0) := by
  unfold ringMax
  exact foldl_range_inv (fun acc k => pushU32 acc (maxRow PT (k * PNS) 0 PNS 0))
    (fun k b => TabOK b k (fun k => maxRow PT (k * 512) 0 512 0)) _ (TabOK_empty _ _)
    (fun k b hb => TabOK_push hb rfl) 983

/-! ### Dilations -/

/-- `DT` is a dilation of `T` by `W` cells (in the geometry `g`). -/
def DilOK (g : TGeom) (T DT : ByteArray) (W : ℕ) : Prop :=
  DT.size = 4 * (g.NI * g.NJ) ∧
  ∀ r r' c c' : ℕ, r < g.NI → r' < g.NI → c < g.NJ → c' < g.NJ → r' ≤ r + W → r ≤ r' + W →
    c' ≤ c + W → c ≤ c' + W → (getU32 T (r' * g.NJ + c')).toNat ≤ (getU32 DT (r * g.NJ + c)).toNat

def vJ (g : TGeom) (T : ByteArray) (W r c : ℕ) : UInt32 :=
  maxStride T (r * g.NJ) 1 (c - W) (min (g.NJ - 1) (c + W) + 1 - (c - W)) 0

def vI (g : TGeom) (T : ByteArray) (W r c : ℕ) : UInt32 :=
  maxStride T c g.NJ (r - W) (min (g.NI - 1) (r + W) + 1 - (r - W)) 0

lemma dilJRow_spec (g : TGeom) (T : ByteArray) (W r : ℕ) {F : ℕ → UInt32} :
    ∀ (n c : ℕ) (out : ByteArray) (base : ℕ), TabOK out base F →
      (∀ t < n, F (base + t) = vJ g T W r (c + t)) → TabOK (dilJRow g T W r c n out) (base + n) F
  | 0, c, out, base, h, _ => by simpa [dilJRow] using h
  | n + 1, c, out, base, h, hF => by
    unfold dilJRow
    have h1 : TabOK (pushU32 out (vJ g T W r c)) (base + 1) F := TabOK_push h (by simpa using hF 0 (by omega))
    have := dilJRow_spec g T W r n (c + 1) _ (base + 1) h1 (fun t ht => by
      have := hF (t + 1) (by omega)
      rw [show c + 1 + t = c + (t + 1) by ring, ← this]; congr 1; ring)
    rw [show base + 1 + n = base + (n + 1) by ring] at this
    exact this

lemma dilJRows_spec (g : TGeom) (T : ByteArray) (W : ℕ) {F : ℕ → UInt32} :
    ∀ (n r : ℕ) (out : ByteArray) (base : ℕ), TabOK out base F →
      (∀ t < n, ∀ u < g.NJ, F (base + t * g.NJ + u) = vJ g T W (r + t) u) →
      TabOK (dilJRows g T W r n out) (base + n * g.NJ) F
  | 0, r, out, base, h, _ => by simpa [dilJRows] using h
  | n + 1, r, out, base, h, hF => by
    unfold dilJRows
    have h1 := dilJRow_spec g T W r g.NJ 0 out base h (fun u hu => by simpa using hF 0 (by omega) u hu)
    have := dilJRows_spec g T W n (r + 1) _ (base + g.NJ) h1 (fun t ht u hu => by
      have := hF (t + 1) (by omega) u hu
      rw [show r + 1 + t = r + (t + 1) by ring, ← this]; congr 1; ring)
    rw [show base + g.NJ + n * g.NJ = base + (n + 1) * g.NJ by ring] at this
    exact this

lemma dilIRow_spec (g : TGeom) (T : ByteArray) (W r : ℕ) {F : ℕ → UInt32} :
    ∀ (n c : ℕ) (out : ByteArray) (base : ℕ), TabOK out base F →
      (∀ t < n, F (base + t) = vI g T W r (c + t)) → TabOK (dilIRow g T W r c n out) (base + n) F
  | 0, c, out, base, h, _ => by simpa [dilIRow] using h
  | n + 1, c, out, base, h, hF => by
    unfold dilIRow
    have h1 : TabOK (pushU32 out (vI g T W r c)) (base + 1) F := TabOK_push h (by simpa using hF 0 (by omega))
    have := dilIRow_spec g T W r n (c + 1) _ (base + 1) h1 (fun t ht => by
      have := hF (t + 1) (by omega)
      rw [show c + 1 + t = c + (t + 1) by ring, ← this]; congr 1; ring)
    rw [show base + 1 + n = base + (n + 1) by ring] at this
    exact this

lemma dilIRows_spec (g : TGeom) (T : ByteArray) (W : ℕ) {F : ℕ → UInt32} :
    ∀ (n r : ℕ) (out : ByteArray) (base : ℕ), TabOK out base F →
      (∀ t < n, ∀ u < g.NJ, F (base + t * g.NJ + u) = vI g T W (r + t) u) →
      TabOK (dilIRows g T W r n out) (base + n * g.NJ) F
  | 0, r, out, base, h, _ => by simpa [dilIRows] using h
  | n + 1, r, out, base, h, hF => by
    unfold dilIRows
    have h1 := dilIRow_spec g T W r g.NJ 0 out base h (fun u hu => by simpa using hF 0 (by omega) u hu)
    have := dilIRows_spec g T W n (r + 1) _ (base + g.NJ) h1 (fun t ht u hu => by
      have := hF (t + 1) (by omega) u hu
      rw [show r + 1 + t = r + (t + 1) by ring, ← this]; congr 1; ring)
    rw [show base + g.NJ + n * g.NJ = base + (n + 1) * g.NJ by ring] at this
    exact this

lemma idx_div (NJ r c : ℕ) (hc : c < NJ) : (r * NJ + c) / NJ = r := by
  rw [show r * NJ + c = c + r * NJ by ring, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]

lemma idx_mod (NJ r c : ℕ) (hc : c < NJ) : (r * NJ + c) % NJ = c := by
  rw [show r * NJ + c = c + r * NJ by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

lemma dilJ_tab (g : TGeom) (T : ByteArray) (W : ℕ) (hNJ : 0 < g.NJ) :
    TabOK (dilJ g T W) (g.NI * g.NJ) (fun idx => vJ g T W (idx / g.NJ) (idx % g.NJ)) := by
  unfold dilJ
  have := dilJRows_spec g T W (F := fun idx => vJ g T W (idx / g.NJ) (idx % g.NJ)) g.NI 0
    (ByteArray.mkEmpty (4 * g.NJ * g.NI)) 0 (TabOK_empty _ _) (fun t ht u hu => by
      simp only [zero_add]
      rw [idx_div _ _ _ hu, idx_mod _ _ _ hu])
  simpa using this

lemma dilI_tab (g : TGeom) (T : ByteArray) (W : ℕ) (hNJ : 0 < g.NJ) :
    TabOK (dilI g T W) (g.NI * g.NJ) (fun idx => vI g T W (idx / g.NJ) (idx % g.NJ)) := by
  unfold dilI
  have := dilIRows_spec g T W (F := fun idx => vI g T W (idx / g.NJ) (idx % g.NJ)) g.NI 0
    (ByteArray.mkEmpty (4 * g.NJ * g.NI)) 0 (TabOK_empty _ _) (fun t ht u hu => by
      simp only [zero_add]
      rw [idx_div _ _ _ hu, idx_mod _ _ _ hu])
  simpa using this

theorem dilate_spec (g : TGeom) (T : ByteArray) (W : ℕ) (hNJ : 0 < g.NJ) (hNI : 0 < g.NI) :
    DilOK g T (dilate g T W) W := by
  have hJ := dilJ_tab g T W hNJ
  have hI := dilI_tab g (dilJ g T W) W hNJ
  refine ⟨hI.1, fun r r' c c' hr hr' hc hc' h1 h2 h3 h4 => ?_⟩
  unfold dilate
  rw [hI.2 _ (by nlinarith)]
  dsimp only
  rw [idx_div _ _ _ hc, idx_mod _ _ _ hc]
  -- the `i` step: row `r'` of `dilJ`
  have s1 := (maxStride_ge (dilJ g T W) c g.NJ (min (g.NI - 1) (r + W) + 1 - (r - W)) (r - W) 0).2
    (r' - (r - W)) (by omega)
  rw [show r - W + (r' - (r - W)) = r' by omega] at s1
  rw [show c + r' * g.NJ = r' * g.NJ + c by ring, hJ.2 _ (by nlinarith)] at s1
  dsimp only at s1
  rw [idx_div _ _ _ hc, idx_mod _ _ _ hc] at s1
  -- the `j` step
  have s2 := (maxStride_ge T (r' * g.NJ) 1 (min (g.NJ - 1) (c + W) + 1 - (c - W)) (c - W) 0).2
    (c' - (c - W)) (by omega)
  rw [show c - W + (c' - (c - W)) = c' by omega, mul_one] at s2
  exact le_trans s2 s1

theorem DilOK_trans {g : TGeom} {T A B : ByteArray} {W1 W2 : ℕ} (h1 : DilOK g T A W1) (h2 : DilOK g A B W2) :
    DilOK g T B (W1 + W2) := by
  refine ⟨h2.1, fun r r' c c' hr hr' hc hc' a1 a2 a3 a4 => ?_⟩
  -- an intermediate cell
  set r'' := if r' ≤ r then max r' (r - W2) else min r' (r + W2) with hr''
  set c'' := if c' ≤ c then max c' (c - W2) else min c' (c + W2) with hc''
  have b1 : r'' < g.NI := by rw [hr'']; split_ifs <;> omega
  have b2 : c'' < g.NJ := by rw [hc'']; split_ifs <;> omega
  have := h1.2 r'' r' c'' c' b1 hr' b2 hc' (by rw [hr'']; split_ifs <;> omega) (by rw [hr'']; split_ifs <;> omega)
    (by rw [hc'']; split_ifs <;> omega) (by rw [hc'']; split_ifs <;> omega)
  exact le_trans this (h2.2 r r'' c c'' hr b1 hc b2 (by rw [hr'']; split_ifs <;> omega)
    (by rw [hr'']; split_ifs <;> omega) (by rw [hc'']; split_ifs <;> omega) (by rw [hc'']; split_ifs <;> omega))

end FourteenCover.KT
