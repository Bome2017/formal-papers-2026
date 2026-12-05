module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaël Champagne Gareau, Daniel Lemire,
   "Converting an Integer to a Decimal String in Under Two Nanoseconds", arXiv:2604.26019,
   https://arxiv.org/abs/2604.26019, DOI: https://doi.org/10.1002/spe.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26019.IFMAKernel
public import Papers.arxiv_2604_26019.ScalarConversion

/-!
# Masked AVX-512 Stores, Conversion Routines, and Dynamic Variant Selection

Formalization of AVX-512 masked byte stores, full 64-bit heterogeneous conversion
(`avx512_to_chars` and its 8-digit subpath), homogeneous fixed-length specializations
(`avx512_to_chars_homogeneous_17_20` and 1–20-digit paths), dynamic variant selection
(`alg:variant-selection`), and dataset properties from Jaël Champagne Gareau and Daniel Lemire,
*Converting an Integer to a Decimal String in Under Two Nanoseconds*
(`main.tex`).

## Main declarations

- **Masked SIMD vector stores and byte-buffer model**:
  `DecimalFormatting.avx512Mask16`, `DecimalFormatting.avx512Mask8`,
  `DecimalFormatting.maskedStoreEpi8`, `DecimalFormatting.maskedStore8Epi8`,
  `DecimalFormatting.writeBytesAt`, together with `_def`, `@[simp]` bit-mask characterizations,
  slice recovery, frame preservation, and sequential-append lemmas.
- **Tail byte slices and heterogeneous conversion (`sec:baseconv`, `fig:avx_512_to_chars`)**:
  `DecimalFormatting.tailBytes16`, `DecimalFormatting.tailBytes8`,
  `DecimalFormatting.maskedStoreEpi8_avx512Mask16_eq_writeBytesAt`,
  `DecimalFormatting.maskedStore8Epi8_avx512Mask8_eq_writeBytesAt`,
  `DecimalFormatting.drop_zeroPaddedDigits`,
  `DecimalFormatting.chars_tailBytes16_toStringAvx512Ifma`,
  `DecimalFormatting.chars_tailBytes8_toStringAvx512Ifma8`,
  `DecimalFormatting.avx512ToChars`, `DecimalFormatting.avx512ToCharsBuf`,
  `DecimalFormatting.avx512ToCharsWith8Subpath`, `DecimalFormatting.chars_avx512ToChars`,
  `DecimalFormatting.length_avx512ToChars`, `DecimalFormatting.sum_avx512ToChars_positional`,
  `DecimalFormatting.length_avx512ToChars_eq_fastDigitCount`,
  `DecimalFormatting.avx512ToChars_eq_mulShift`, `DecimalFormatting.avx512ToCharsBuf_slice`,
  `DecimalFormatting.avx512ToCharsBuf_eq_writeBytesAt`, `DecimalFormatting.avx512ToCharsBuf_frame`,
  `DecimalFormatting.avx512ToCharsWith8Subpath_eq`.
- **Homogeneous specialization (`sec:homogeneous_specialization`, `fig:homogeneous_17_20`)**:
  `DecimalFormatting.avx512ToCharsHom1720`, `DecimalFormatting.avx512ToCharsHom1720_eq_mulShift`,
  `DecimalFormatting.chars_avx512ToCharsHom1720`,
  `DecimalFormatting.avx512ToCharsHom1720_eq_avx512ToChars`,
  `DecimalFormatting.avx512ToCharsFixed`, `DecimalFormatting.avx512ToCharsHom`,
  `DecimalFormatting.chars_avx512ToCharsFixed`, `DecimalFormatting.chars_avx512ToCharsHom`,
  `DecimalFormatting.avx512ToCharsHom_eq`.
- **Dynamic variant selection and dataset properties (`alg:variant-selection`,
  `fig:datasets-histograms`)**:
  `DecimalFormatting.VariantChoice`, `DecimalFormatting.sampleSize`,
  `DecimalFormatting.lengthHistogram`, `DecimalFormatting.maxLengthCount`,
  `DecimalFormatting.dominantLengthRatio`, `DecimalFormatting.selectVariant`,
  `DecimalFormatting.selectVariantBatch`, `DecimalFormatting.map_chars_selectVariantBatch`,
  `DecimalFormatting.sampleSize_twitter`, `DecimalFormatting.sampleSize_citm`,
  `DecimalFormatting.twitter_sample_selects_heterogeneous`,
  `DecimalFormatting.citm_full_vs_one_percent_subsample`,
  `DecimalFormatting.synthetic_natural16_selects_homogeneous`,
  `DecimalFormatting.exists_intended_domain_batch_conversion`.

## Source correspondence

- `main.tex`:
  - Section 5.1 (`\label{fig:simd_kernel_visual}`, `line 771`): masked store
    `_mm_mask_storeu_epi8(dst - 16 + n, mask(n), digits)`.
  - Section 5.3 (`\label{sec:baseconv}`, `\label{fig:avx_512_to_chars}`, `lines 895–950`):
    `avx512_to_chars`, `div10000`, `write_four_digits_10000`, masked stores, `< 10^8` subpath.
  - Section 5.4 (`\label{sec:homogeneous_specialization}`, `\label{fig:homogeneous_17_20}`,
    `lines 967–1038`): `avx512_to_chars_homogeneous_17_20` and fixed-length 1–20 paths.
  - Section 5.5 (`\label{sec:dynamic_selection}`, `\label{alg:variant-selection}`,
    `lines 1040–1086`): dynamic sampling, histogram, dominant ratio, variant selection.
  - Section 6.2 (`\label{fig:datasets-histograms}`, `lines 1110–1201`) and
    `results/table_homogeneous_vs_heterogeneous_clang++.tex`
    (`\label{tab:homogeneous_vs_heterogeneous}`): Twitter, CITM, and `natural-16` analyses.

## Formalization notes

- Note that `\label{alg:variant-selection}` (`line 1066`) indexes histogram bins over
  `0..20` (`Fin 21`), where bin `0` is identically zero (`fast_digit_count(x) ≥ 1`), leaving `20`
  active bins (`line 1085`). In `\label{fig:datasets-histograms}` (`lines 1154–1159`), the CITM
  rounded percentages `(5.92, 0.38, 92.02, 1.69)` sum to `100.01%` due to rounding of the
  `14,392`-element counts `(852, 54, 13243, 243)`.
-/

@[expose] public section

namespace Papers.arxiv_2604_26019

namespace DecimalFormatting

/-! ### Private Helpers -/

private lemma uint8_toChar_injective : Function.Injective UInt8.toChar := by
  intro a b hab
  exact UInt8.toNat_inj.mp (by simpa [UInt8.toChar] using congrArg Char.toNat hab)

private lemma list_map_toChar_eq_iff (xs ys : List UInt8) :
    xs.map UInt8.toChar = ys.map UInt8.toChar ↔ xs = ys :=
  (List.map_injective_iff.mpr uint8_toChar_injective).eq_iff

private lemma fastDigitCount_eq_of_bounds {x : UInt64} {d : ℕ} (hd : 0 < d)
    (hlo : 10 ^ (d - 1) ≤ x.toNat) (hhi : x.toNat < 10 ^ d) :
    (fastDigitCount x).toNat = d := by
  rw [fastDigitCount_eq_decimalLength,
    decimalLength_eq_iff hd (lt_of_lt_of_le (Nat.pow_pos (by decide)) hlo)]
  exact ⟨hlo, hhi⟩

private lemma uint64_div_mod_pow_ten {x : UInt64} {k : ℕ} (hk : 10 ^ k < 2 ^ 64) :
    (x / UInt64.ofNat (10 ^ k)).toNat = x.toNat / 10 ^ k ∧
      (x % UInt64.ofNat (10 ^ k)).toNat = x.toNat % 10 ^ k := by
  have hpow := UInt64.toNat_ofNat_of_lt' hk
  exact ⟨by rw [UInt64.toNat_div, hpow], by rw [UInt64.toNat_mod, hpow]⟩

private lemma uint64_lt_pow_ten_iff {x : UInt64} {k : ℕ} (hk : 10 ^ k < 2 ^ 64) :
    x < UInt64.ofNat (10 ^ k) ↔ x.toNat < 10 ^ k := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hk]

private lemma uint64_sub_mul_pow_ten_eq {x : UInt64} {qNat k : ℕ}
    (hk : 10 ^ k < 2 ^ 64) (hq : qNat = x.toNat / 10 ^ k) :
    x - UInt64.ofNat qNat * UInt64.ofNat (10 ^ k) = UInt64.ofNat (x.toNat % 10 ^ k) := by
  have hq_lt : qNat < 2 ^ 64 := lt_of_le_of_lt (by rw [hq]; exact Nat.div_le_self _ _) x.toNat_lt
  have hprod_le : qNat * 10 ^ k ≤ x.toNat := by
    rw [hq, Nat.mul_comm]; exact Nat.mul_div_le x.toNat (10 ^ k)
  have hprod_lt : qNat * 10 ^ k < 2 ^ 64 := lt_of_le_of_lt hprod_le x.toNat_lt
  have hrem_lt : x.toNat % 10 ^ k < 2 ^ 64 := lt_of_le_of_lt (Nat.mod_le _ _) x.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' hq_lt,
    UInt64.toNat_ofNat_of_lt' hk, Nat.mod_eq_of_lt hprod_lt, UInt64.toNat_ofNat_of_lt' hrem_lt]
  have hsz : (2 ^ 64 : ℕ) - qNat * 10 ^ k + x.toNat =
      2 ^ 64 + (x.toNat - qNat * 10 ^ k) := by omega
  have hsub_eq : x.toNat - qNat * 10 ^ k = x.toNat % 10 ^ k := by
    rw [hq, Nat.mul_comm]; exact (Nat.mod_def x.toNat (10 ^ k)).symm
  rw [hsz, Nat.add_mod_left, hsub_eq, Nat.mod_eq_of_lt hrem_lt]

private lemma getLsbD_allOnes_shiftLeft {w n : ℕ} (j : Fin w) :
    (BitVec.allOnes w <<< (w - n)).getLsbD j.val = decide (w - n ≤ j.val) := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [j.isLt, decide_true, Bool.true_and]
  by_cases hlt : j.val < w - n
  · have hle : ¬ (w - n ≤ j.val) := by omega
    simp [hlt, hle]
  · have hle : w - n ≤ j.val := Nat.le_of_not_lt hlt
    have hk : j.val - (w - n) < w := by omega
    simp [hlt, hle, hk]

/-! ### Masked SIMD Vector Stores and Memory Buffer Model -/

/-- 16-bit AVX-512 write mask `0xFFFF <<< (16 - n)` enabling the upper `n` lanes `[16 - n, 16)`. -/
def avx512Mask16 (n : ℕ) : BitVec 16 := (0xFFFF#16 : BitVec 16) <<< (16 - n)

/-- Definitional expansion of `DecimalFormatting.avx512Mask16`. -/
theorem avx512Mask16_def (n : ℕ) :
    avx512Mask16 n = (0xFFFF#16 : BitVec 16) <<< (16 - n) := rfl

/-- Lane `j : Fin 16` of `avx512Mask16 n` (`getLsbD`) is enabled iff `16 - n ≤ j.val`. -/
theorem getLsbD_avx512Mask16 (n : ℕ) (j : Fin 16) :
    (avx512Mask16 n).getLsbD j.val = decide (16 - n ≤ j.val) := by
  have hall : (0xFFFF#16 : BitVec 16) = BitVec.allOnes 16 := by decide
  rw [avx512Mask16_def, hall]; exact getLsbD_allOnes_shiftLeft j

/-- Lane `j : Fin 16` of `avx512Mask16 n` is enabled if and only if `16 - n ≤ j.val`. -/
@[simp]
theorem getElem_avx512Mask16 (n : ℕ) (j : Fin 16) :
    (avx512Mask16 n)[j.val] = decide (16 - n ≤ j.val) := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_avx512Mask16]

/-- 8-bit AVX-512 write mask `0xFF <<< (8 - n)` enabling the upper `n` lanes `[8 - n, 8)`. -/
def avx512Mask8 (n : ℕ) : BitVec 8 := (0xFF#8 : BitVec 8) <<< (8 - n)

/-- Definitional expansion of `DecimalFormatting.avx512Mask8`. -/
theorem avx512Mask8_def (n : ℕ) :
    avx512Mask8 n = (0xFF#8 : BitVec 8) <<< (8 - n) := rfl

/-- Lane `j : Fin 8` of `avx512Mask8 n` (`getLsbD`) is enabled iff `8 - n ≤ j.val`. -/
theorem getLsbD_avx512Mask8 (n : ℕ) (j : Fin 8) :
    (avx512Mask8 n).getLsbD j.val = decide (8 - n ≤ j.val) := by
  have hall : (0xFF#8 : BitVec 8) = BitVec.allOnes 8 := by decide
  rw [avx512Mask8_def, hall]; exact getLsbD_allOnes_shiftLeft j

/-- Lane `j : Fin 8` of `avx512Mask8 n` is enabled if and only if `8 - n ≤ j.val`. -/
@[simp]
theorem getElem_avx512Mask8 (n : ℕ) (j : Fin 8) :
    (avx512Mask8 n)[j.val] = decide (8 - n ≤ j.val) := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_avx512Mask8]

/-- Models `_mm_mask_storeu_epi8(addr, mask, v)` on `buf : ℤ → UInt8`, writing `byte16 v j` at
`addr + j` whenever `mask.getLsbD j = true`. -/
def maskedStoreEpi8 (buf : ℤ → UInt8) (addr : ℤ) (mask : BitVec 16) (v : BitVec 128) :
    ℤ → UInt8 := fun a ↦
  if h : addr ≤ a ∧ a < addr + 16 then
    let j : Fin 16 := ⟨(a - addr).natAbs, by omega⟩
    if mask.getLsbD j.val then byte16 v j else buf a
  else buf a

/-- Definitional expansion of `DecimalFormatting.maskedStoreEpi8`. -/
theorem maskedStoreEpi8_def (buf : ℤ → UInt8) (addr : ℤ) (mask : BitVec 16) (v : BitVec 128) :
    maskedStoreEpi8 buf addr mask v = fun a ↦
      if h : addr ≤ a ∧ a < addr + 16 then
        let j : Fin 16 := ⟨(a - addr).natAbs, by omega⟩
        if mask.getLsbD j.val then byte16 v j else buf a
      else buf a := rfl

/-- Models an 8-byte masked store (`_mm_mask_storeu_epi8` on 8 lanes) on `buf : ℤ → UInt8`. -/
def maskedStore8Epi8 (buf : ℤ → UInt8) (addr : ℤ) (mask : BitVec 8) (v : BitVec 64) :
    ℤ → UInt8 := fun a ↦
  if h : addr ≤ a ∧ a < addr + 8 then
    let j : Fin 8 := ⟨(a - addr).natAbs, by omega⟩
    if mask.getLsbD j.val then byte8 v j else buf a
  else buf a

/-- Definitional expansion of `DecimalFormatting.maskedStore8Epi8`. -/
theorem maskedStore8Epi8_def (buf : ℤ → UInt8) (addr : ℤ) (mask : BitVec 8) (v : BitVec 64) :
    maskedStore8Epi8 buf addr mask v = fun a ↦
      if h : addr ≤ a ∧ a < addr + 8 then
        let j : Fin 8 := ⟨(a - addr).natAbs, by omega⟩
        if mask.getLsbD j.val then byte8 v j else buf a
      else buf a := rfl

/-- Writes a contiguous byte list `bs` into memory `buf : ℤ → UInt8` starting at `addr`. -/
def writeBytesAt (buf : ℤ → UInt8) (addr : ℤ) (bs : List UInt8) : ℤ → UInt8 := fun a ↦
  if h : addr ≤ a ∧ a < addr + bs.length then bs[(a - addr).natAbs]'(by omega) else buf a

/-- Definitional expansion of `DecimalFormatting.writeBytesAt`. -/
theorem writeBytesAt_def (buf : ℤ → UInt8) (addr : ℤ) (bs : List UInt8) :
    writeBytesAt buf addr bs = fun a ↦
      if h : addr ≤ a ∧ a < addr + bs.length then bs[(a - addr).natAbs]'(by omega) else buf a :=
  rfl

@[simp]
theorem writeBytesAt_nil (buf : ℤ → UInt8) (addr : ℤ) : writeBytesAt buf addr [] = buf := by
  funext a; simp [writeBytesAt_def]

/-- Reading `writeBytesAt buf addr bs` at offset `k < bs.length` recovers `bs[k]`. -/
@[simp]
theorem writeBytesAt_add_of_lt (buf : ℤ → UInt8) (addr : ℤ) (bs : List UInt8)
    {k : ℕ} (hk : k < bs.length) : writeBytesAt buf addr bs (addr + k) = bs[k] := by
  simp only [writeBytesAt_def]; rw [dite_eq_left (by omega)]; congr 1; omega

/-- `writeBytesAt buf addr bs` preserves memory strictly below `addr`. -/
theorem writeBytesAt_frame_lt (buf : ℤ → UInt8) (addr : ℤ) (bs : List UInt8)
    {a : ℤ} (ha : a < addr) : writeBytesAt buf addr bs a = buf a := by
  simp only [writeBytesAt_def]; exact dite_eq_right (by omega)

/-- `writeBytesAt buf addr bs` preserves memory at or above `addr + bs.length`. -/
theorem writeBytesAt_frame_le (buf : ℤ → UInt8) (addr : ℤ) (bs : List UInt8)
    {a : ℤ} (ha : addr + bs.length ≤ a) : writeBytesAt buf addr bs a = buf a := by
  simp only [writeBytesAt_def]; exact dite_eq_right (by omega)

/-- Sequential writes `bs₁` at `addr` and `bs₂` at `addr + bs₁.length` equal `bs₁ ++ bs₂`. -/
theorem writeBytesAt_append (buf : ℤ → UInt8) (addr : ℤ) (bs₁ bs₂ : List UInt8) :
    writeBytesAt (writeBytesAt buf addr bs₁) (addr + bs₁.length) bs₂ =
      writeBytesAt buf addr (bs₁ ++ bs₂) := by
  funext a
  by_cases h₂ : addr + bs₁.length ≤ a ∧ a < addr + bs₁.length + bs₂.length
  · have hsum : addr ≤ a ∧ a < addr + ↑(bs₁ ++ bs₂).length := by
      simp only [List.length_append, Nat.cast_add]; omega
    simp only [writeBytesAt_def]; rw [dite_eq_left h₂, dite_eq_left hsum]
    have hge : bs₁.length ≤ (a - addr).natAbs := by omega
    rw [List.getElem_append_right hge]; congr 1; omega
  · simp only [writeBytesAt_def]; rw [dite_eq_right h₂]
    by_cases h₁ : addr ≤ a ∧ a < addr + bs₁.length
    · have hsum : addr ≤ a ∧ a < addr + ↑(bs₁ ++ bs₂).length := by
        simp only [List.length_append, Nat.cast_add]; omega
      rw [dite_eq_left h₁, dite_eq_left hsum, List.getElem_append_left (by omega)]
    · have hnsum : ¬ (addr ≤ a ∧ a < addr + ↑(bs₁ ++ bs₂).length) := by
        simp only [List.length_append, Nat.cast_add]; omega
      rw [dite_eq_right h₁, dite_eq_right hnsum]

/-- Evaluates `maskedStoreEpi8 buf addr mask v` at `addr + j.val`. -/
theorem maskedStoreEpi8_add (buf : ℤ → UInt8) (addr : ℤ) (mask : BitVec 16) (v : BitVec 128)
    (j : Fin 16) : maskedStoreEpi8 buf addr mask v (addr + j.val) =
      if mask.getLsbD j.val then byte16 v j else buf (addr + j.val) := by
  have hnat : (addr + (j.val : ℤ) - addr).natAbs = j.val := by omega
  simp only [maskedStoreEpi8_def]
  rw [dite_eq_left (by omega : addr ≤ addr + j.val ∧ addr + j.val < addr + 16)]
  simp only [hnat]

/-- `maskedStoreEpi8 buf addr mask v` preserves memory outside `[addr, addr + 16)`. -/
theorem maskedStoreEpi8_frame_of_not_mem (buf : ℤ → UInt8) (addr : ℤ) (mask : BitVec 16)
    (v : BitVec 128) {a : ℤ} (ha : a < addr ∨ addr + 16 ≤ a) :
    maskedStoreEpi8 buf addr mask v a = buf a := by
  simp only [maskedStoreEpi8_def]; exact dite_eq_right (by omega)

/-- Slice recovery for `maskedStoreEpi8 buf (result - 16 + n) (avx512Mask16 n) v`. -/
theorem maskedStoreEpi8_avx512Mask16_add (buf : ℤ → UInt8) (result : ℤ) (v : BitVec 128)
    {n k : ℕ} (hn : n ≤ 16) (hk : k < n) :
    maskedStoreEpi8 buf (result - 16 + n) (avx512Mask16 n) v (result + k) =
      byte16 v ⟨16 - n + k, by omega⟩ := by
  have hres : result + k = (result - 16 + n) + ((⟨16 - n + k, by omega⟩ : Fin 16).val : ℤ) := by
    dsimp; omega
  rw [hres, maskedStoreEpi8_add, getLsbD_avx512Mask16]
  simp [show 16 - n ≤ 16 - n + k by omega]

/-- Frame preservation below `result` (including `[result - 16 + n, result)`). -/
theorem maskedStoreEpi8_avx512Mask16_frame_lt (buf : ℤ → UInt8) (result : ℤ) (v : BitVec 128)
    (n : ℕ) {a : ℤ} (ha : a < result) :
    maskedStoreEpi8 buf (result - 16 + n) (avx512Mask16 n) v a = buf a := by
  simp only [maskedStoreEpi8_def]
  split_ifs with hmem hbit
  · have hj := getLsbD_avx512Mask16 n ⟨(a - (result - 16 + n)).natAbs, by omega⟩
    dsimp only at hj
    rw [hj, decide_eq_true_eq] at hbit; omega
  · rfl
  · rfl

/-- Frame preservation at or above `result + n` for the 16-byte masked store. -/
theorem maskedStoreEpi8_avx512Mask16_frame_le (buf : ℤ → UInt8) (result : ℤ) (v : BitVec 128)
    (n : ℕ) {a : ℤ} (ha : result + n ≤ a) :
    maskedStoreEpi8 buf (result - 16 + n) (avx512Mask16 n) v a = buf a :=
  maskedStoreEpi8_frame_of_not_mem buf (result - 16 + n) (avx512Mask16 n) v (by omega)

/-- Evaluates `maskedStore8Epi8 buf addr mask v` at `addr + j.val`. -/
theorem maskedStore8Epi8_add (buf : ℤ → UInt8) (addr : ℤ) (mask : BitVec 8) (v : BitVec 64)
    (j : Fin 8) : maskedStore8Epi8 buf addr mask v (addr + j.val) =
      if mask.getLsbD j.val then byte8 v j else buf (addr + j.val) := by
  have hnat : (addr + (j.val : ℤ) - addr).natAbs = j.val := by omega
  simp only [maskedStore8Epi8_def]
  rw [dite_eq_left (by omega : addr ≤ addr + j.val ∧ addr + j.val < addr + 8)]
  simp only [hnat]

/-- `maskedStore8Epi8 buf addr mask v` preserves memory outside `[addr, addr + 8)`. -/
theorem maskedStore8Epi8_frame_of_not_mem (buf : ℤ → UInt8) (addr : ℤ) (mask : BitVec 8)
    (v : BitVec 64) {a : ℤ} (ha : a < addr ∨ addr + 8 ≤ a) :
    maskedStore8Epi8 buf addr mask v a = buf a := by
  simp only [maskedStore8Epi8_def]; exact dite_eq_right (by omega)

/-- Slice recovery for `maskedStore8Epi8 buf (result - 8 + n) (avx512Mask8 n) v`. -/
theorem maskedStore8Epi8_avx512Mask8_add (buf : ℤ → UInt8) (result : ℤ) (v : BitVec 64)
    {n k : ℕ} (hn : n ≤ 8) (hk : k < n) :
    maskedStore8Epi8 buf (result - 8 + n) (avx512Mask8 n) v (result + k) =
      byte8 v ⟨8 - n + k, by omega⟩ := by
  have hres : result + k = (result - 8 + n) + ((⟨8 - n + k, by omega⟩ : Fin 8).val : ℤ) := by
    dsimp; omega
  rw [hres, maskedStore8Epi8_add, getLsbD_avx512Mask8]
  simp [show 8 - n ≤ 8 - n + k by omega]

/-- Frame preservation below `result` for the 8-byte masked store. -/
theorem maskedStore8Epi8_avx512Mask8_frame_lt (buf : ℤ → UInt8) (result : ℤ) (v : BitVec 64)
    (n : ℕ) {a : ℤ} (ha : a < result) :
    maskedStore8Epi8 buf (result - 8 + n) (avx512Mask8 n) v a = buf a := by
  simp only [maskedStore8Epi8_def]
  split_ifs with hmem hbit
  · have hj := getLsbD_avx512Mask8 n ⟨(a - (result - 8 + n)).natAbs, by omega⟩
    dsimp only at hj
    rw [hj, decide_eq_true_eq] at hbit; omega
  · rfl
  · rfl

/-- Frame preservation at or above `result + n` for the 8-byte masked store. -/
theorem maskedStore8Epi8_avx512Mask8_frame_le (buf : ℤ → UInt8) (result : ℤ) (v : BitVec 64)
    (n : ℕ) {a : ℤ} (ha : result + n ≤ a) :
    maskedStore8Epi8 buf (result - 8 + n) (avx512Mask8 n) v a = buf a :=
  maskedStore8Epi8_frame_of_not_mem buf (result - 8 + n) (avx512Mask8 n) v (by omega)

/-! ### Tail Byte Slices and Heterogeneous Conversion (`avx512_to_chars`) -/

/-- Extracts the last `min n 16` bytes of a 128-bit register `v`. -/
def tailBytes16 (n : ℕ) (v : BitVec 128) : List UInt8 := (List.ofFn (byte16 v)).drop (16 - n)

/-- Definitional expansion of `DecimalFormatting.tailBytes16`. -/
theorem tailBytes16_def (n : ℕ) (v : BitVec 128) :
    tailBytes16 n v = (List.ofFn (byte16 v)).drop (16 - n) := rfl

@[simp]
theorem length_tailBytes16 (n : ℕ) (v : BitVec 128) :
    (tailBytes16 n v).length = min n 16 := by
  rw [tailBytes16_def, List.length_drop, List.length_ofFn]; omega

@[simp]
theorem getElem_tailBytes16 (n : ℕ) (v : BitVec 128) (k : ℕ)
    (hk : k < (tailBytes16 n v).length) : (tailBytes16 n v)[k] =
      byte16 v ⟨16 - n + k, by simp only [length_tailBytes16] at hk; omega⟩ := by
  simp only [tailBytes16, List.getElem_drop, List.getElem_ofFn]

/-- Extracts the last `min n 8` bytes of a 64-bit register `v`. -/
def tailBytes8 (n : ℕ) (v : BitVec 64) : List UInt8 := (List.ofFn (byte8 v)).drop (8 - n)

/-- Definitional expansion of `DecimalFormatting.tailBytes8`. -/
theorem tailBytes8_def (n : ℕ) (v : BitVec 64) :
    tailBytes8 n v = (List.ofFn (byte8 v)).drop (8 - n) := rfl

@[simp]
theorem length_tailBytes8 (n : ℕ) (v : BitVec 64) :
    (tailBytes8 n v).length = min n 8 := by
  rw [tailBytes8_def, List.length_drop, List.length_ofFn]; omega

@[simp]
theorem getElem_tailBytes8 (n : ℕ) (v : BitVec 64) (k : ℕ)
    (hk : k < (tailBytes8 n v).length) : (tailBytes8 n v)[k] =
      byte8 v ⟨8 - n + k, by simp only [length_tailBytes8] at hk; omega⟩ := by
  simp only [tailBytes8, List.getElem_drop, List.getElem_ofFn]

/-- For `n ≤ 16`, masked store at `result - 16 + n` with `avx512Mask16 n` equals
`writeBytesAt buf result (tailBytes16 n v)`. -/
theorem maskedStoreEpi8_avx512Mask16_eq_writeBytesAt (buf : ℤ → UInt8) (result : ℤ)
    (v : BitVec 128) {n : ℕ} (hn : n ≤ 16) :
    maskedStoreEpi8 buf (result - 16 + n) (avx512Mask16 n) v =
      writeBytesAt buf result (tailBytes16 n v) := by
  funext a
  have hlen : (tailBytes16 n v).length = n := by rw [length_tailBytes16]; omega
  by_cases hlt : a < result
  · rw [maskedStoreEpi8_avx512Mask16_frame_lt buf result v n hlt,
      writeBytesAt_frame_lt buf result _ hlt]
  · by_cases hge : result + n ≤ a
    · rw [maskedStoreEpi8_avx512Mask16_frame_le buf result v n hge,
        writeBytesAt_frame_le buf result _ (by omega)]
    · have hk : (a - result).natAbs < n := by omega
      have ha : a = result + ((a - result).natAbs : ℤ) := by omega
      rw [ha, maskedStoreEpi8_avx512Mask16_add buf result v hn hk,
        writeBytesAt_add_of_lt buf result _ (by omega), getElem_tailBytes16]

/-- For `n ≤ 8`, 8-byte masked store at `result - 8 + n` with `avx512Mask8 n` equals
`writeBytesAt buf result (tailBytes8 n v)`. -/
theorem maskedStore8Epi8_avx512Mask8_eq_writeBytesAt (buf : ℤ → UInt8) (result : ℤ)
    (v : BitVec 64) {n : ℕ} (hn : n ≤ 8) :
    maskedStore8Epi8 buf (result - 8 + n) (avx512Mask8 n) v =
      writeBytesAt buf result (tailBytes8 n v) := by
  funext a
  have hlen : (tailBytes8 n v).length = n := by rw [length_tailBytes8]; omega
  by_cases hlt : a < result
  · rw [maskedStore8Epi8_avx512Mask8_frame_lt buf result v n hlt,
      writeBytesAt_frame_lt buf result _ hlt]
  · by_cases hge : result + n ≤ a
    · rw [maskedStore8Epi8_avx512Mask8_frame_le buf result v n hge,
        writeBytesAt_frame_le buf result _ (by omega)]
    · have hk : (a - result).natAbs < n := by omega
      have ha : a = result + ((a - result).natAbs : ℤ) := by omega
      rw [ha, maskedStore8Epi8_avx512Mask8_add buf result v hn hk,
        writeBytesAt_add_of_lt buf result _ (by omega), getElem_tailBytes8]

/-- Dropping the `k - decimalLength n` leading `'0'`s from `zeroPaddedDigits k n` recovers
`Nat.toDigits 10 n`. -/
theorem drop_zeroPaddedDigits (k n : ℕ) :
    (zeroPaddedDigits k n).drop (k - decimalLength n) = Nat.toDigits 10 n := by
  rw [zeroPaddedDigits_def, decimalLength_eq_length_toDigits]; exact List.drop_left' (by simp)

/-- For `n < 10 ^ 16`, `(tailBytes16 (decimalLength n) (toStringAvx512Ifma (UInt64.ofNat n))).map
UInt8.toChar = Nat.toDigits 10 n`. -/
theorem chars_tailBytes16_toStringAvx512Ifma {n : ℕ} (hn : n < 10 ^ 16) :
    (tailBytes16 (decimalLength n) (toStringAvx512Ifma (UInt64.ofNat n))).map UInt8.toChar =
      Nat.toDigits 10 n := by
  rw [tailBytes16_def, List.map_drop, List.map_ofFn]
  simp only [Function.comp_def]
  rw [chars_toStringAvx512Ifma hn, drop_zeroPaddedDigits]

/-- For `n < 10 ^ 8`, `(tailBytes8 (decimalLength n) (toStringAvx512Ifma8 (UInt64.ofNat n))).map
UInt8.toChar = Nat.toDigits 10 n`. -/
theorem chars_tailBytes8_toStringAvx512Ifma8 {n : ℕ} (hn : n < 10 ^ 8) :
    (tailBytes8 (decimalLength n) (toStringAvx512Ifma8 (UInt64.ofNat n))).map UInt8.toChar =
      Nat.toDigits 10 n := by
  rw [tailBytes8_def, List.map_drop, List.map_ofFn]
  simp only [Function.comp_def]
  rw [chars_toStringAvx512Ifma8 hn, drop_zeroPaddedDigits]

/-- Simplified heterogeneous conversion routine (`avx512_to_chars` in `fig:avx_512_to_chars`). -/
def avx512ToChars (value : UInt64) : List UInt8 :=
  let n := (fastDigitCount value).toNat
  if value < UInt64.ofNat (10 ^ 16) then
    tailBytes16 n (toStringAvx512Ifma value)
  else
    let q := value / UInt64.ofNat (10 ^ 4)
    let r := UInt32.ofNat (value % UInt64.ofNat (10 ^ 4)).toNat
    let nq := n - 4
    tailBytes16 nq (toStringAvx512Ifma q) ++ writeFourDigits10000 r

/-- Definitional expansion of `DecimalFormatting.avx512ToChars`. -/
theorem avx512ToChars_def (value : UInt64) :
    avx512ToChars value =
      let n := (fastDigitCount value).toNat
      if value < UInt64.ofNat (10 ^ 16) then tailBytes16 n (toStringAvx512Ifma value)
      else
        let q := value / UInt64.ofNat (10 ^ 4)
        let r := UInt32.ofNat (value % UInt64.ofNat (10 ^ 4)).toNat
        let nq := n - 4
        tailBytes16 nq (toStringAvx512Ifma q) ++ writeFourDigits10000 r := rfl

/-- Buffer-writing version of `avx512ToChars` matching `_mm_mask_storeu_epi8` and
`write_four_digits_10000` in `fig:avx_512_to_chars`. -/
def avx512ToCharsBuf (value : UInt64) (buf : ℤ → UInt8) (result : ℤ) : ℤ → UInt8 :=
  let n := (fastDigitCount value).toNat
  if value < UInt64.ofNat (10 ^ 16) then
    maskedStoreEpi8 buf (result - 16 + n) (avx512Mask16 n) (toStringAvx512Ifma value)
  else
    let q := value / UInt64.ofNat (10 ^ 4)
    let r := UInt32.ofNat (value % UInt64.ofNat (10 ^ 4)).toNat
    let nq := n - 4
    let buf' := maskedStoreEpi8 buf (result - 16 + nq) (avx512Mask16 nq) (toStringAvx512Ifma q)
    writeBytesAt buf' (result + nq) (writeFourDigits10000 r)

/-- Definitional expansion of `DecimalFormatting.avx512ToCharsBuf`. -/
theorem avx512ToCharsBuf_def (value : UInt64) (buf : ℤ → UInt8) (result : ℤ) :
    avx512ToCharsBuf value buf result =
      let n := (fastDigitCount value).toNat
      if value < UInt64.ofNat (10 ^ 16) then
        maskedStoreEpi8 buf (result - 16 + n) (avx512Mask16 n) (toStringAvx512Ifma value)
      else
        let q := value / UInt64.ofNat (10 ^ 4)
        let r := UInt32.ofNat (value % UInt64.ofNat (10 ^ 4)).toNat
        let nq := n - 4
        let buf' := maskedStoreEpi8 buf (result - 16 + nq) (avx512Mask16 nq) (toStringAvx512Ifma q)
        writeBytesAt buf' (result + nq) (writeFourDigits10000 r) := rfl

/-- Full heterogeneous conversion path including the `< 10 ^ 8` 8-digit SIMD subpath. -/
def avx512ToCharsWith8Subpath (value : UInt64) : List UInt8 :=
  let n := (fastDigitCount value).toNat
  if value < UInt64.ofNat (10 ^ 8) then
    tailBytes8 n (toStringAvx512Ifma8 value)
  else if value < UInt64.ofNat (10 ^ 16) then
    tailBytes16 n (toStringAvx512Ifma value)
  else
    let q := value / UInt64.ofNat (10 ^ 4)
    let r := UInt32.ofNat (value % UInt64.ofNat (10 ^ 4)).toNat
    let nq := n - 4
    tailBytes16 nq (toStringAvx512Ifma q) ++ writeFourDigits10000 r

/-- Definitional expansion of `DecimalFormatting.avx512ToCharsWith8Subpath`. -/
theorem avx512ToCharsWith8Subpath_def (value : UInt64) :
    avx512ToCharsWith8Subpath value =
      let n := (fastDigitCount value).toNat
      if value < UInt64.ofNat (10 ^ 8) then tailBytes8 n (toStringAvx512Ifma8 value)
      else if value < UInt64.ofNat (10 ^ 16) then tailBytes16 n (toStringAvx512Ifma value)
      else
        let q := value / UInt64.ofNat (10 ^ 4)
        let r := UInt32.ofNat (value % UInt64.ofNat (10 ^ 4)).toNat
        let nq := n - 4
        tailBytes16 nq (toStringAvx512Ifma q) ++ writeFourDigits10000 r := rfl

/-- For every `x : UInt64`, `(avx512ToChars x).map UInt8.toChar = Nat.toDigits 10 x.toNat`. -/
theorem chars_avx512ToChars (x : UInt64) :
    (avx512ToChars x).map UInt8.toChar = Nat.toDigits 10 x.toNat := by
  rw [avx512ToChars_def]
  dsimp only
  rw [fastDigitCount_eq_decimalLength]
  by_cases hx : x < UInt64.ofNat (10 ^ 16)
  · have hx_lt : x.toNat < 10 ^ 16 := (uint64_lt_pow_ten_iff (by norm_num)).mp hx
    rw [ite_eq_left hx]
    simpa [UInt64.ofNat_toNat] using chars_tailBytes16_toStringAvx512Ifma hx_lt
  · have hx_ge : 10 ^ 16 ≤ x.toNat := by
      have hnot := (uint64_lt_pow_ten_iff (by norm_num)).not.mp hx; omega
    obtain ⟨hq_lt, _, _, hlen_eq, hr_lt⟩ :=
      div_pow_four_bounds_of_lt_two_pow_64 hx_ge x.toNat_lt
    obtain ⟨hq_toNat, hr_toNat⟩ := uint64_div_mod_pow_ten (x := x) (k := 4) (by norm_num)
    have hq_pos : 0 < x.toNat / 10 ^ 4 := Nat.div_pos (le_trans (by norm_num) hx_ge) (by decide)
    have hnq : decimalLength x.toNat - 4 = decimalLength (x.toNat / 10 ^ 4) := by omega
    have hr_ui : (UInt32.ofNat (x % UInt64.ofNat (10 ^ 4)).toNat).toNat = x.toNat % 10 ^ 4 := by
      rw [UInt32.toNat_ofNat_of_lt' (by rw [hr_toNat]; exact lt_trans hr_lt (by decide)), hr_toNat]
    have hq_of : UInt64.ofNat (x.toNat / 10 ^ 4) = x / UInt64.ofNat (10 ^ 4) := by
      apply UInt64.toNat_inj.mp
      rw [hq_toNat, UInt64.toNat_ofNat_of_lt' (lt_trans hq_lt (by norm_num))]
    rw [ite_eq_right hx, List.map_append, hnq, ← hq_of,
      chars_tailBytes16_toStringAvx512Ifma hq_lt,
      chars_writeFourDigits10000 (by rw [hr_ui]; exact hr_lt), hr_ui]
    simpa [Nat.div_add_mod'] using
      (toDigits_ten_mul_pow_add (k := 4) (by decide) hq_pos hr_lt).symm

/-- For every `x : UInt64`, `(avx512ToChars x).length = decimalLength x.toNat`. -/
theorem length_avx512ToChars (x : UInt64) : (avx512ToChars x).length = decimalLength x.toNat := by
  have h := congrArg List.length (chars_avx512ToChars x)
  rw [List.length_map, ← decimalLength_eq_length_toDigits] at h; exact h

/-- For every `x : UInt64`, `(avx512ToChars x).length = (fastDigitCount x).toNat`. -/
theorem length_avx512ToChars_eq_fastDigitCount (x : UInt64) :
    (avx512ToChars x).length = (fastDigitCount x).toNat := by
  rw [length_avx512ToChars, fastDigitCount_eq_decimalLength]

/-- For every `x : UInt64`, the big-endian positional sum of `avx512ToChars x` equals `x.toNat`. -/
theorem sum_avx512ToChars_positional (x : UInt64) :
    ∑ i : Fin (avx512ToChars x).length,
        ((avx512ToChars x)[i].toNat - 48) * 10 ^ ((avx512ToChars x).length - 1 - i.val) =
      x.toNat := by
  have hchars := chars_avx512ToChars x
  have hlen : (avx512ToChars x).length = (Nat.toDigits 10 x.toNat).length := by
    rw [← hchars, List.length_map]
  have hsum :
      ∑ i : Fin (avx512ToChars x).length,
          ((avx512ToChars x)[i].toNat - 48) * 10 ^ ((avx512ToChars x).length - 1 - i.val) =
        ∑ j : Fin (Nat.toDigits 10 x.toNat).length,
          ((Nat.toDigits 10 x.toNat)[j].toNat - '0'.toNat) *
            10 ^ ((Nat.toDigits 10 x.toNat).length - 1 - j.val) := by
    refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
    have hget : (Nat.toDigits 10 x.toNat)[i.val]'(by omega) = ((avx512ToChars x)[i]).toChar := by
      simp [← hchars]
    have hget_nat : ((Nat.toDigits 10 x.toNat)[i.val]'(by omega)).toNat =
        (avx512ToChars x)[i].toNat := by rw [hget]; rfl
    have h0 : ('0' : Char).toNat = 48 := rfl
    simp [Fin.getElem_fin, hget_nat, h0, hlen]
  rw [hsum]; exact sum_toDigits_ten_positional x.toNat

/-- Compiler multiply-shift equivalence for `avx512ToChars` using `3777893186295716171` (`2^75`)
for `div 10^4` and `12379400392853802749` (`2^90`) inside the `< 10^16` kernel. -/
theorem avx512ToChars_eq_mulShift (x : UInt64) :
    let n := (fastDigitCount x).toNat
    let ifmaShift := fun v : UInt64 ↦
      let q8 := UInt64.ofNat ((12379400392853802749 * v.toNat) / 2 ^ 90)
      let r8 := v - q8 * UInt64.ofNat (10 ^ 8)
      cast128 (permutex2varEpi8 (toString8Digits q8) ifmaPermCtrl (toString8Digits r8))
    avx512ToChars x =
      if x < UInt64.ofNat (10 ^ 16) then tailBytes16 n (ifmaShift x)
      else
        let q := UInt64.ofNat ((3777893186295716171 * x.toNat) / 2 ^ 75)
        let r := UInt32.ofNat (x - q * UInt64.ofNat (10 ^ 4)).toNat
        tailBytes16 (n - 4) (ifmaShift q) ++ writeFourDigits10000 r := by
  dsimp only; rw [avx512ToChars_def]; dsimp only
  by_cases hx : x < UInt64.ofNat (10 ^ 16)
  · rw [ite_eq_left hx, ite_eq_left hx, toStringAvx512Ifma_eq_mulShift x]
  · have hqNat : (3777893186295716171 * x.toNat) / 2 ^ 75 = x.toNat / 10 ^ 4 :=
      (Nat.div_ten_pow_four_eq_mul_div_two_pow_75 x.toNat x.toNat_lt).symm
    obtain ⟨hq_toNat, hr_toNat⟩ := uint64_div_mod_pow_ten (x := x) (k := 4) (by norm_num)
    have hq_eq : UInt64.ofNat ((3777893186295716171 * x.toNat) / 2 ^ 75) =
        x / UInt64.ofNat (10 ^ 4) := by
      rw [hqNat]; apply UInt64.toNat_inj.mp
      rw [hq_toNat, UInt64.toNat_ofNat_of_lt' (lt_of_le_of_lt (Nat.div_le_self _ _) x.toNat_lt)]
    have hr_eq : x - UInt64.ofNat ((3777893186295716171 * x.toNat) / 2 ^ 75) *
          UInt64.ofNat (10 ^ 4) = x % UInt64.ofNat (10 ^ 4) := by
      rw [uint64_sub_mul_pow_ten_eq (by norm_num) hqNat]; apply UInt64.toNat_inj.mp
      rw [hr_toNat, UInt64.toNat_ofNat_of_lt' (lt_of_le_of_lt (Nat.mod_le _ _) x.toNat_lt)]
    rw [ite_eq_right hx, ite_eq_right hx, hr_eq, hq_eq, toStringAvx512Ifma_eq_mulShift]

/-- `avx512ToCharsBuf x buf result` equals `writeBytesAt buf result (avx512ToChars x)`. -/
theorem avx512ToCharsBuf_eq_writeBytesAt (x : UInt64) (buf : ℤ → UInt8) (result : ℤ) :
    avx512ToCharsBuf x buf result = writeBytesAt buf result (avx512ToChars x) := by
  rw [avx512ToCharsBuf_def, avx512ToChars_def]; dsimp only; rw [fastDigitCount_eq_decimalLength]
  by_cases hx : x < UInt64.ofNat (10 ^ 16)
  · have hlen : decimalLength x.toNat ≤ 16 :=
      (decimalLength_le_iff (by decide)).mpr ((uint64_lt_pow_ten_iff (by norm_num)).mp hx)
    rw [ite_eq_left hx, ite_eq_left hx]
    exact maskedStoreEpi8_avx512Mask16_eq_writeBytesAt buf result (toStringAvx512Ifma x) hlen
  · have hx_ge : 10 ^ 16 ≤ x.toNat := by
      have hnot := (uint64_lt_pow_ten_iff (by norm_num)).not.mp hx; omega
    obtain ⟨_, _, _, hlen_eq, _⟩ := div_pow_four_bounds_of_lt_two_pow_64 hx_ge x.toNat_lt
    have hnq_le : decimalLength x.toNat - 4 ≤ 16 := by omega
    have htail_len : ((tailBytes16 (decimalLength x.toNat - 4)
        (toStringAvx512Ifma (x / UInt64.ofNat (10 ^ 4)))).length : ℤ) =
        ↑(decimalLength x.toNat - 4) := by rw [length_tailBytes16]; omega
    rw [ite_eq_right hx, ite_eq_right hx,
      maskedStoreEpi8_avx512Mask16_eq_writeBytesAt buf result _ hnq_le, ← htail_len]
    exact writeBytesAt_append buf result _ _

/-- Output slice recovery for `avx512ToCharsBuf`: `result + k` holds `(avx512ToChars x)[k]`. -/
theorem avx512ToCharsBuf_slice (x : UInt64) (buf : ℤ → UInt8) (result : ℤ)
    {k : ℕ} (hk : k < decimalLength x.toNat) : avx512ToCharsBuf x buf result (result + k) =
      (avx512ToChars x)[k]'(by rw [length_avx512ToChars]; exact hk) := by
  rw [avx512ToCharsBuf_eq_writeBytesAt]
  exact writeBytesAt_add_of_lt buf result (avx512ToChars x) (by rw [length_avx512ToChars]; exact hk)

/-- Frame preservation for `avx512ToCharsBuf`: addresses outside
`[result, result + decimalLength x.toNat)` (including `[result - 16 + n, result)`) retain
`buf a`. -/
theorem avx512ToCharsBuf_frame (x : UInt64) (buf : ℤ → UInt8) (result : ℤ)
    {a : ℤ} (ha : a < result ∨ result + decimalLength x.toNat ≤ a) :
    avx512ToCharsBuf x buf result a = buf a := by
  rw [avx512ToCharsBuf_eq_writeBytesAt]
  rcases ha with hlt | hge
  · exact writeBytesAt_frame_lt buf result _ hlt
  · exact writeBytesAt_frame_le buf result _ (by rw [length_avx512ToChars]; exact hge)

/-- `avx512ToCharsWith8Subpath x` equals `avx512ToChars x` for every `x : UInt64`. -/
theorem avx512ToCharsWith8Subpath_eq (x : UInt64) :
    avx512ToCharsWith8Subpath x = avx512ToChars x := by
  rw [avx512ToCharsWith8Subpath_def]; dsimp only
  by_cases h8 : x < UInt64.ofNat (10 ^ 8)
  · have hx8 : x.toNat < 10 ^ 8 := (uint64_lt_pow_ten_iff (by norm_num)).mp h8
    have hx16 : x.toNat < 10 ^ 16 := lt_trans hx8 (by norm_num)
    have h16 : x < UInt64.ofNat (10 ^ 16) := (uint64_lt_pow_ten_iff (by norm_num)).mpr hx16
    rw [ite_eq_left h8, avx512ToChars_def]; dsimp only
    rw [ite_eq_left h16, fastDigitCount_eq_decimalLength, ← list_map_toChar_eq_iff]
    simpa [UInt64.ofNat_toNat] using
      (chars_tailBytes8_toStringAvx512Ifma8 hx8).trans
        (chars_tailBytes16_toStringAvx512Ifma hx16).symm
  · rw [ite_eq_right h8, avx512ToChars_def]

/-- For every `x : UInt64`, `(avx512ToCharsWith8Subpath x).map UInt8.toChar =
Nat.toDigits 10 x.toNat`. -/
theorem chars_avx512ToCharsWith8Subpath (x : UInt64) :
    (avx512ToCharsWith8Subpath x).map UInt8.toChar = Nat.toDigits 10 x.toNat := by
  rw [avx512ToCharsWith8Subpath_eq, chars_avx512ToChars]

/-! ### Homogeneous Specialization (`avx512_to_chars_homogeneous_17_20` and Fixed-Length Paths) -/

/-- Homogeneous 17–20-digit specialization (`avx512_to_chars_homogeneous_17_20` in
`fig:homogeneous_17_20`). -/
def avx512ToCharsHom1720 (value : UInt64) : List UInt8 :=
  let q := UInt32.ofNat (value / UInt64.ofNat (10 ^ 16)).toNat
  let r := value % UInt64.ofNat (10 ^ 16)
  writeOneToFourDigits10000 q ++ List.ofFn (byte16 (toStringAvx512Ifma r))

/-- Definitional expansion of `DecimalFormatting.avx512ToCharsHom1720`. -/
theorem avx512ToCharsHom1720_def (value : UInt64) :
    avx512ToCharsHom1720 value =
      let q := UInt32.ofNat (value / UInt64.ofNat (10 ^ 16)).toNat
      let r := value % UInt64.ofNat (10 ^ 16)
      writeOneToFourDigits10000 q ++ List.ofFn (byte16 (toStringAvx512Ifma r)) := rfl

/-- Compiler multiply-shift equivalence for `avx512ToCharsHom1720` using `4153837486827862103`
(`2^115`) for `div 10^16`. -/
theorem avx512ToCharsHom1720_eq_mulShift (x : UInt64) :
    let qNat := (4153837486827862103 * x.toNat) / 2 ^ 115
    let q := UInt32.ofNat qNat
    let r := x - UInt64.ofNat qNat * UInt64.ofNat (10 ^ 16)
    avx512ToCharsHom1720 x =
      writeOneToFourDigits10000 q ++ List.ofFn (byte16 (toStringAvx512Ifma r)) := by
  dsimp only
  have hqNat : (4153837486827862103 * x.toNat) / 2 ^ 115 = x.toNat / 10 ^ 16 :=
    (Nat.div_ten_pow_sixteen_eq_mul_div_two_pow_115 x.toNat x.toNat_lt).symm
  obtain ⟨hq_toNat, hr_toNat⟩ := uint64_div_mod_pow_ten (x := x) (k := 16) (by norm_num)
  have hr_eq : x - UInt64.ofNat ((4153837486827862103 * x.toNat) / 2 ^ 115) *
        UInt64.ofNat (10 ^ 16) = x % UInt64.ofNat (10 ^ 16) := by
    rw [uint64_sub_mul_pow_ten_eq (by norm_num) hqNat]; apply UInt64.toNat_inj.mp
    rw [hr_toNat, UInt64.toNat_ofNat_of_lt' (lt_of_le_of_lt (Nat.mod_le _ _) x.toNat_lt)]
  rw [avx512ToCharsHom1720_def]; dsimp only; rw [hr_eq, hqNat, hq_toNat]

/-- For `10 ^ 16 ≤ x.toNat`, `(avx512ToCharsHom1720 x).map UInt8.toChar =
Nat.toDigits 10 x.toNat`. -/
theorem chars_avx512ToCharsHom1720 {x : UInt64} (hx : 10 ^ 16 ≤ x.toNat) :
    (avx512ToCharsHom1720 x).map UInt8.toChar = Nat.toDigits 10 x.toNat := by
  obtain ⟨hq_toNat, hr_toNat⟩ := uint64_div_mod_pow_ten (x := x) (k := 16) (by norm_num)
  have hr_lt : x.toNat % 10 ^ 16 < 10 ^ 16 := Nat.mod_lt _ (by decide)
  have hr_of : x % UInt64.ofNat (10 ^ 16) = UInt64.ofNat (x.toNat % 10 ^ 16) := by
    apply UInt64.toNat_inj.mp
    rw [hr_toNat, UInt64.toNat_ofNat_of_lt' (lt_trans hr_lt (by norm_num))]
  rw [avx512ToCharsHom1720_def]; dsimp only
  rw [List.map_append, hq_toNat, hr_of, List.map_ofFn]
  simp only [Function.comp_def]
  rw [chars_toStringAvx512Ifma hr_lt]
  exact chars_writeOneToFourDigits10000_div_pow_sixteen hx

/-- On `10 ^ 16 ≤ x.toNat`, `avx512ToCharsHom1720 x = avx512ToChars x`. -/
theorem avx512ToCharsHom1720_eq_avx512ToChars {x : UInt64} (hx : 10 ^ 16 ≤ x.toNat) :
    avx512ToCharsHom1720 x = avx512ToChars x := by
  rw [← list_map_toChar_eq_iff, chars_avx512ToCharsHom1720 hx, chars_avx512ToChars x]

/-- Specialized unmasked fixed-length paths for `len ≤ 4`, `5..8`, `9..16`, and `17..20`. -/
def avx512ToCharsFixed (len : ℕ) (x : UInt64) : List UInt8 :=
  if len ≤ 4 then writeOneToFourDigits10000 (UInt32.ofNat x.toNat)
  else if len ≤ 8 then tailBytes8 len (toStringAvx512Ifma8 x)
  else if len ≤ 16 then tailBytes16 len (toStringAvx512Ifma x)
  else avx512ToCharsHom1720 x

/-- Definitional expansion of `DecimalFormatting.avx512ToCharsFixed`. -/
theorem avx512ToCharsFixed_def (len : ℕ) (x : UInt64) :
    avx512ToCharsFixed len x =
      if len ≤ 4 then writeOneToFourDigits10000 (UInt32.ofNat x.toNat)
      else if len ≤ 8 then tailBytes8 len (toStringAvx512Ifma8 x)
      else if len ≤ 16 then tailBytes16 len (toStringAvx512Ifma x)
      else avx512ToCharsHom1720 x := rfl

/-- Homogeneous dispatcher (`§5.4`) routing to `avx512ToCharsFixed (fastDigitCount x).toNat x`. -/
def avx512ToCharsHom (x : UInt64) : List UInt8 :=
  avx512ToCharsFixed (fastDigitCount x).toNat x

/-- Definitional expansion of `DecimalFormatting.avx512ToCharsHom`. -/
theorem avx512ToCharsHom_def (x : UInt64) :
    avx512ToCharsHom x = avx512ToCharsFixed (fastDigitCount x).toNat x := rfl

/-- Correctness of `avx512ToCharsFixed len x` whenever `len = decimalLength x.toNat`. -/
theorem chars_avx512ToCharsFixed {len : ℕ} {x : UInt64} (hlen : len = decimalLength x.toNat) :
    (avx512ToCharsFixed len x).map UInt8.toChar = Nat.toDigits 10 x.toNat := by
  rw [avx512ToCharsFixed_def]
  by_cases h4 : len ≤ 4
  · have hx4 : x.toNat < 10 ^ 4 := (decimalLength_le_iff (by decide)).mp (hlen ▸ h4)
    have htoNat : (UInt32.ofNat x.toNat).toNat = x.toNat :=
      UInt32.toNat_ofNat_of_lt' (lt_trans hx4 (by decide))
    rw [ite_eq_left h4, chars_writeOneToFourDigits10000 (by rw [htoNat]; exact hx4), htoNat]
  · rw [ite_eq_right h4]
    by_cases h8 : len ≤ 8
    · have hx8 : x.toNat < 10 ^ 8 := (decimalLength_le_iff (by decide)).mp (hlen ▸ h8)
      rw [ite_eq_left h8, hlen]
      simpa [UInt64.ofNat_toNat] using chars_tailBytes8_toStringAvx512Ifma8 hx8
    · rw [ite_eq_right h8]
      by_cases h16 : len ≤ 16
      · have hx16 : x.toNat < 10 ^ 16 := (decimalLength_le_iff (by decide)).mp (hlen ▸ h16)
        rw [ite_eq_left h16, hlen]
        simpa [UInt64.ofNat_toNat] using chars_tailBytes16_toStringAvx512Ifma hx16
      · have hx_ge : 10 ^ 16 ≤ x.toNat := (lt_decimalLength_iff (by decide)).mp (by omega)
        rw [ite_eq_right h16]; exact chars_avx512ToCharsHom1720 hx_ge

/-- For every `x : UInt64`, `(avx512ToCharsHom x).map UInt8.toChar = Nat.toDigits 10 x.toNat`. -/
theorem chars_avx512ToCharsHom (x : UInt64) :
    (avx512ToCharsHom x).map UInt8.toChar = Nat.toDigits 10 x.toNat :=
  chars_avx512ToCharsFixed (fastDigitCount_eq_decimalLength x)

/-- For every `x : UInt64`, `avx512ToCharsHom x = avx512ToChars x`. -/
theorem avx512ToCharsHom_eq (x : UInt64) : avx512ToCharsHom x = avx512ToChars x := by
  rw [← list_map_toChar_eq_iff, chars_avx512ToCharsHom x, chars_avx512ToChars x]

/-! ### Dynamic Variant Selection (`alg:variant-selection`) and Dataset Properties -/

/-- Variant selected by the dynamic batch heuristic (`alg:variant-selection`). -/
inductive VariantChoice where
  | homogeneous
  | heterogeneous
  deriving DecidableEq, Repr

/-- Sample size `⌈α · N⌉` computed in Algorithm 1 (`alg:variant-selection`). -/
noncomputable def sampleSize (N : ℕ) (α : ℝ) : ℕ := Nat.ceil (α * (N : ℝ))

/-- Definitional expansion of `DecimalFormatting.sampleSize`. -/
theorem sampleSize_def (N : ℕ) (α : ℝ) : sampleSize N α = Nat.ceil (α * (N : ℝ)) := rfl

/-- For `α > 0` and `N > 0`, `sampleSize N α > 0`. -/
theorem sampleSize_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (hN : 0 < N) : 0 < sampleSize N α := by
  rw [sampleSize_def, Nat.ceil_pos]; exact mul_pos hα (Nat.cast_pos.mpr hN)

/-- Whenever `α ≤ 1`, `sampleSize N α ≤ N`. -/
theorem sampleSize_le {N : ℕ} {α : ℝ} (hα : α ≤ 1) : sampleSize N α ≤ N := by
  rw [sampleSize_def, Nat.ceil_le]; exact mul_le_of_le_one_left (Nat.cast_nonneg N) hα

/-- Histogram of decimal digit lengths over `0..20` (`Fin 21`) via `fastDigitCount`. -/
def lengthHistogram (s : List UInt64) : Fin 21 → ℕ :=
  fun ℓ ↦ s.countP (fun x ↦ (fastDigitCount x).toNat = ℓ.val)

/-- Definitional expansion of `DecimalFormatting.lengthHistogram`. -/
theorem lengthHistogram_def (s : List UInt64) (ℓ : Fin 21) :
    lengthHistogram s ℓ = s.countP (fun x ↦ (fastDigitCount x).toNat = ℓ.val) := rfl

@[simp]
theorem lengthHistogram_nil (ℓ : Fin 21) : lengthHistogram [] ℓ = 0 := by simp [lengthHistogram_def]

/-- Cons equation for `lengthHistogram`. -/
theorem lengthHistogram_cons (x : UInt64) (xs : List UInt64) (ℓ : Fin 21) :
    lengthHistogram (x :: xs) ℓ =
      (if (fastDigitCount x).toNat = ℓ.val then 1 else 0) + lengthHistogram xs ℓ := by
  rw [lengthHistogram_def, lengthHistogram_def, List.countP_cons]
  by_cases h : (fastDigitCount x).toNat = ℓ.val <;> simp [h, Nat.add_comm]

/-- Append equation for `lengthHistogram`. -/
theorem lengthHistogram_append (s₁ s₂ : List UInt64) (ℓ : Fin 21) :
    lengthHistogram (s₁ ++ s₂) ℓ = lengthHistogram s₁ ℓ + lengthHistogram s₂ ℓ := by
  rw [lengthHistogram_def, lengthHistogram_def, lengthHistogram_def, List.countP_append]

/-- Replicate equation for `lengthHistogram`. -/
theorem lengthHistogram_replicate (k : ℕ) (x : UInt64) (ℓ : Fin 21) :
    lengthHistogram (List.replicate k x) ℓ =
      if (fastDigitCount x).toNat = ℓ.val then k else 0 := by
  rw [lengthHistogram_def, List.countP_replicate]
  by_cases h : (fastDigitCount x).toNat = ℓ.val <;> simp [h]

/-- Bin `0` of `lengthHistogram s` is identically `0`. -/
theorem lengthHistogram_zero (s : List UInt64) : lengthHistogram s 0 = 0 := by
  rw [lengthHistogram_def, List.countP_eq_zero]
  intro x _; rw [fastDigitCount_eq_decimalLength]
  have hpos := decimalLength_pos x.toNat; simp; omega

/-- Histogram conservation: `∑ ℓ : Fin 21, lengthHistogram s ℓ = s.length`. -/
theorem sum_lengthHistogram (s : List UInt64) :
    ∑ ℓ : Fin 21, lengthHistogram s ℓ = s.length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp_rw [lengthHistogram_cons, Finset.sum_add_distrib, ih]
    have hlt : (fastDigitCount x).toNat < 21 := by
      rw [fastDigitCount_eq_decimalLength]
      exact lt_of_le_of_lt (decimalLength_uint64_le x) (by decide)
    let ℓ₀ : Fin 21 := ⟨(fastDigitCount x).toNat, hlt⟩
    have hsingle : (∑ ℓ : Fin 21, if (fastDigitCount x).toNat = ℓ.val then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single ℓ₀]
      · simp [ℓ₀]
      · intro ℓ _ hne
        have hne' : (fastDigitCount x).toNat ≠ ℓ.val := fun h ↦ hne (Fin.ext h.symm)
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ ℓ₀) hmem
    rw [hsingle, List.length_cons, Nat.add_comm]

/-- Maximum bin count `c_max = max_ℓ counts[ℓ]` across `Fin 21`. -/
def maxLengthCount (s : List UInt64) : ℕ := Finset.univ.sup (lengthHistogram s)

/-- Definitional expansion of `DecimalFormatting.maxLengthCount`. -/
theorem maxLengthCount_def (s : List UInt64) :
    maxLengthCount s = Finset.univ.sup (lengthHistogram s) := rfl

/-- Every bin count `lengthHistogram s ℓ` is bounded above by `maxLengthCount s`. -/
theorem lengthHistogram_le_maxLengthCount (s : List UInt64) (ℓ : Fin 21) :
    lengthHistogram s ℓ ≤ maxLengthCount s := Finset.le_sup (Finset.mem_univ ℓ)

/-- `maxLengthCount s ≤ s.length` for every sample `s`. -/
theorem maxLengthCount_le_length (s : List UInt64) : maxLengthCount s ≤ s.length := by
  rw [maxLengthCount_def]; refine Finset.sup_le fun ℓ _ ↦ ?_
  rw [← sum_lengthHistogram s]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)

/-- Pigeonhole bound: `s.length ≤ 20 * maxLengthCount s` because bin `0` is empty. -/
theorem maxLengthCount_ge_pigeonhole (s : List UInt64) : s.length ≤ 20 * maxLengthCount s := by
  have hsum : s.length = ∑ ℓ ∈ Finset.univ.erase (0 : Fin 21), lengthHistogram s ℓ := by
    rw [← sum_lengthHistogram s,
      ← Finset.add_sum_erase Finset.univ (lengthHistogram s) (Finset.mem_univ 0),
      lengthHistogram_zero, Nat.zero_add]
  have hle : ∑ ℓ ∈ Finset.univ.erase (0 : Fin 21), lengthHistogram s ℓ ≤
      ∑ _ℓ ∈ Finset.univ.erase (0 : Fin 21), maxLengthCount s :=
    Finset.sum_le_sum fun ℓ _ ↦ lengthHistogram_le_maxLengthCount s ℓ
  have hcard : (Finset.univ.erase (0 : Fin 21)).card = 20 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
  rw [hsum]
  exact hle.trans (by rw [Finset.sum_const, smul_eq_mul, hcard])

/-- Top-1 dominant length ratio `ρ_max = c_max / s.length` (guarded at `0` for empty samples). -/
noncomputable def dominantLengthRatio (s : List UInt64) : ℝ :=
  if s.length = 0 then 0 else (maxLengthCount s : ℝ) / (s.length : ℝ)

/-- Definitional expansion of `DecimalFormatting.dominantLengthRatio`. -/
theorem dominantLengthRatio_def (s : List UInt64) :
    dominantLengthRatio s =
      if s.length = 0 then 0 else (maxLengthCount s : ℝ) / (s.length : ℝ) := rfl

@[simp]
theorem dominantLengthRatio_nil : dominantLengthRatio [] = 0 := by simp [dominantLengthRatio_def]

/-- For every nonempty sample `s ≠ []`, `dominantLengthRatio s = maxLengthCount s / s.length`. -/
theorem dominantLengthRatio_of_ne_nil {s : List UInt64} (hs : s ≠ []) :
    dominantLengthRatio s = (maxLengthCount s : ℝ) / (s.length : ℝ) := by
  rw [dominantLengthRatio_def, ite_eq_right (List.length_pos_iff_ne_nil.mpr hs).ne']

/-- `0 ≤ dominantLengthRatio s` for every sample `s`. -/
theorem dominantLengthRatio_nonneg (s : List UInt64) : 0 ≤ dominantLengthRatio s := by
  rw [dominantLengthRatio_def]; split_ifs <;> positivity

/-- `dominantLengthRatio s ≤ 1` for every sample `s`. -/
theorem dominantLengthRatio_le_one (s : List UInt64) : dominantLengthRatio s ≤ 1 := by
  rw [dominantLengthRatio_def]
  split_ifs with h0
  · norm_num
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr
      (Nat.cast_le.mpr (maxLengthCount_le_length s))

/-- For every nonempty sample `s ≠ []`, `1 / 20 ≤ dominantLengthRatio s`. -/
theorem one_div_twenty_le_dominantLengthRatio {s : List UInt64} (hs : s ≠ []) :
    (1 : ℝ) / 20 ≤ dominantLengthRatio s := by
  rw [dominantLengthRatio_of_ne_nil hs]
  have hpos : (0 : ℝ) < (s.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hs)
  have hpig : (s.length : ℝ) ≤ 20 * (maxLengthCount s : ℝ) := by
    exact_mod_cast maxLengthCount_ge_pigeonhole s
  rw [div_le_div_iff₀ (by norm_num) hpos]; linarith

/-- Dynamic variant selection (`alg:variant-selection`): `.homogeneous` iff
`τ ≤ dominantLengthRatio s`. -/
noncomputable def selectVariant (s : List UInt64) (τ : ℝ) : VariantChoice :=
  if τ ≤ dominantLengthRatio s then .homogeneous else .heterogeneous

/-- Definitional expansion of `DecimalFormatting.selectVariant`. -/
theorem selectVariant_def (s : List UInt64) (τ : ℝ) :
    selectVariant s τ =
      if τ ≤ dominantLengthRatio s then .homogeneous else .heterogeneous := rfl

/-- Any nonempty sample of constant digit length selects `.homogeneous` for every `τ ≤ 1`. -/
theorem selectVariant_homogeneous_of_const_length {s : List UInt64} (hs : s ≠ [])
    {k : ℕ} (hk : ∀ x ∈ s, (fastDigitCount x).toNat = k) {τ : ℝ} (hτ : τ ≤ 1) :
    selectVariant s τ = .homogeneous := by
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil s hs
  have hk_lt : k < 21 := by
    rw [← hk x₀ hx₀, fastDigitCount_eq_decimalLength]
    exact lt_of_le_of_lt (decimalLength_uint64_le x₀) (by decide)
  let ℓ₀ : Fin 21 := ⟨k, hk_lt⟩
  have hcnt : lengthHistogram s ℓ₀ = s.length := by
    rw [lengthHistogram_def, List.countP_eq_length]; intro x hx; simp [ℓ₀, hk x hx]
  have hmax : maxLengthCount s = s.length :=
    Nat.le_antisymm (maxLengthCount_le_length s) (hcnt ▸ lengthHistogram_le_maxLengthCount s ℓ₀)
  have hratio : dominantLengthRatio s = 1 := by
    have hpos : (s.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff_ne_nil.mpr hs).ne'
    rw [dominantLengthRatio_of_ne_nil hs, hmax, div_self hpos]
  rw [selectVariant_def, hratio, ite_eq_left hτ]

/-- Whenever `(maxLengthCount s : ℝ) < τ * (s.length : ℝ)`, `selectVariant s τ = .heterogeneous`. -/
theorem selectVariant_heterogeneous_of_maxLengthCount_lt {s : List UInt64} {τ : ℝ}
    (hτ : (maxLengthCount s : ℝ) < τ * (s.length : ℝ)) :
    selectVariant s τ = .heterogeneous := by
  have hs_len : s.length ≠ 0 := by
    intro h0; have hle : (0 : ℝ) ≤ (maxLengthCount s : ℝ) := Nat.cast_nonneg _
    rw [h0, Nat.cast_zero, mul_zero] at hτ; linarith
  have hs : s ≠ [] := List.length_pos_iff_ne_nil.mp (Nat.pos_of_ne_zero hs_len)
  have hpos : (0 : ℝ) < (s.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs_len)
  have hlt : dominantLengthRatio s < τ := by
    rw [dominantLengthRatio_of_ne_nil hs, div_lt_iff₀ hpos]; exact hτ
  rw [selectVariant_def, ite_eq_right (not_le_of_gt hlt)]

/-- Converts `data : List UInt64` using the variant chosen by `selectVariant sample τ`. -/
noncomputable def selectVariantBatch (sample data : List UInt64) (τ : ℝ) : List (List UInt8) :=
  match selectVariant sample τ with
  | .homogeneous => data.map avx512ToCharsHom
  | .heterogeneous => data.map avx512ToChars

/-- Definitional expansion of `DecimalFormatting.selectVariantBatch`. -/
theorem selectVariantBatch_def (sample data : List UInt64) (τ : ℝ) :
    selectVariantBatch sample data τ =
      match selectVariant sample τ with
      | .homogeneous => data.map avx512ToCharsHom
      | .heterogeneous => data.map avx512ToChars := rfl

/-- Batch semantic invariance: `(selectVariantBatch sample data τ).map (List.map UInt8.toChar)`
always equals `data.map (fun x ↦ Nat.toDigits 10 x.toNat)`. -/
theorem map_chars_selectVariantBatch (sample data : List UInt64) (τ : ℝ) :
    (selectVariantBatch sample data τ).map (List.map UInt8.toChar) =
      data.map (fun x ↦ Nat.toDigits 10 x.toNat) := by
  rw [selectVariantBatch_def]
  cases selectVariant sample τ <;> simp only [List.map_map, Function.comp_def]
  · exact List.map_congr_left fun x _ ↦ chars_avx512ToCharsHom x
  · exact List.map_congr_left fun x _ ↦ chars_avx512ToChars x

/-! ### Dataset Sampling, Histogram Theorems, and Joint Intended-Domain Non-Vacuity -/

private lemma sampleSize_eq_of_bounds {N : ℕ} {α : ℝ} {m : ℕ} (hm : m ≠ 0)
    (hlo : (m - 1 : ℝ) < α * (N : ℝ)) (hhi : α * (N : ℝ) ≤ (m : ℝ)) :
    sampleSize N α = m := by
  rw [sampleSize_def, Nat.ceil_eq_iff hm]
  exact ⟨by simpa [Nat.cast_sub (Nat.pos_of_ne_zero hm)] using hlo, hhi⟩

private lemma selectVariant_heterogeneous_of_mul_le {s : List UInt64} (hs : s ≠ [])
    {a b : ℕ} {τ : ℝ} (hdiv : (b : ℝ) < τ * a) (hle : a * maxLengthCount s ≤ b * s.length) :
    selectVariant s τ = .heterogeneous := by
  have ha : (0 : ℝ) < a := by
    by_contra h0
    have ha0 : (a : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg a)
    rw [ha0, mul_zero] at hdiv
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b; linarith
  have hpos : (0 : ℝ) < s.length := Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hs)
  have hleR : (a : ℝ) * maxLengthCount s ≤ (b : ℝ) * s.length := by exact_mod_cast hle
  have hlt : (a : ℝ) * maxLengthCount s < (a : ℝ) * (τ * s.length) := by nlinarith
  exact selectVariant_heterogeneous_of_maxLengthCount_lt (lt_of_mul_lt_mul_left hlt ha.le)

private lemma selectVariant_homogeneous_of_le_mul {s : List UInt64} (hs : s ≠ [])
    {ℓ : Fin 21} {a b : ℕ} {τ : ℝ} (hb : 0 < b) (hτ : τ * b ≤ a)
    (hle : a * s.length ≤ b * lengthHistogram s ℓ) :
    selectVariant s τ = .homogeneous := by
  have hpos : (0 : ℝ) < s.length := Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hs)
  have hmax : a * s.length ≤ b * maxLengthCount s :=
    le_trans hle (Nat.mul_le_mul_left b (lengthHistogram_le_maxLengthCount s ℓ))
  have hmaxR : (a : ℝ) * s.length ≤ (b : ℝ) * maxLengthCount s := by exact_mod_cast hmax
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hratio : τ ≤ dominantLengthRatio s := by
    rw [dominantLengthRatio_of_ne_nil hs, le_div_iff₀ hpos]; nlinarith
  rw [selectVariant_def, ite_eq_left hratio]

/-- The 1% sample size for the 2,108-element Twitter dataset is `22`. -/
theorem sampleSize_twitter : sampleSize 2108 (1 / 100) = 22 :=
  sampleSize_eq_of_bounds (by decide) (by norm_num) (by norm_num)

/-- The 1% sample size for the 14,392-element CITM catalog dataset is `144`. -/
theorem sampleSize_citm : sampleSize 14392 (1 / 100) = 144 :=
  sampleSize_eq_of_bounds (by decide) (by norm_num) (by norm_num)

/-- Twitter JSON distribution (`fig:datasets-histograms`): `2837 + 1712 + 2382 = 6931` (`69.31%`
have `≤ 3` digits), `2837 / 10000 < 95 / 100`, any sample with mode `≤ 28.37%` selects
`.heterogeneous`, and a concrete 22-element 1% sample witnesses `.heterogeneous`. -/
theorem twitter_sample_selects_heterogeneous :
    sampleSize 2108 (1 / 100) = 22 ∧
      2837 + 1712 + 2382 = 6931 ∧
      2837 + 1712 + 2382 + 498 + 280 + 33 + 47 + 195 + 1067 + 935 + 14 = 10000 ∧
      (2837 : ℝ) / 10000 < 95 / 100 ∧
      (∀ s : List UInt64, s ≠ [] → 10000 * maxLengthCount s ≤ 2837 * s.length →
        selectVariant s (95 / 100) = .heterogeneous) ∧
      ∃ s : List UInt64, s.length = sampleSize 2108 (1 / 100) ∧
        s.countP (fun x ↦ (fastDigitCount x).toNat ≤ 3) = 15 ∧
        selectVariant s (95 / 100) = .heterogeneous := by
  refine ⟨sampleSize_twitter, by decide, by decide, by norm_num, ?_, ?_⟩
  · exact fun s hs hmax ↦
      selectVariant_heterogeneous_of_mul_le hs (a := 10000) (b := 2837) (by norm_num) hmax
  · let s : List UInt64 :=
      List.replicate 6 0 ++ List.replicate 4 12 ++ List.replicate 5 123 ++
        List.replicate 1 1234 ++ List.replicate 1 10000 ++ List.replicate 2 1000000000 ++
        List.replicate 2 100000000000000000 ++ List.replicate 1 18446744073709551615
    have h0 : (fastDigitCount 0).toNat = 1 := by rw [fastDigitCount_eq_decimalLength]; decide
    have h12 : (fastDigitCount 12).toNat = 2 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have h123 : (fastDigitCount 123).toNat = 3 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have h1234 : (fastDigitCount 1234).toNat = 4 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have h10k : (fastDigitCount 10000).toNat = 5 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have h10e9 : (fastDigitCount 1000000000).toNat = 10 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have h10e17 : (fastDigitCount 100000000000000000).toNat = 18 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have hmax64 : (fastDigitCount 18446744073709551615).toNat = 20 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have hlen : s.length = sampleSize 2108 (1 / 100) := by
      rw [sampleSize_twitter]; simp only [s, List.length_append, List.length_replicate]
    have hle3 : s.countP (fun x ↦ (fastDigitCount x).toNat ≤ 3) = 15 := by
      simp only [s, List.countP_append, List.countP_replicate, h0, h12, h123, h1234, h10k, h10e9,
        h10e17, hmax64]; decide
    have hmax : maxLengthCount s ≤ 6 := by
      rw [maxLengthCount_def]; refine Finset.sup_le fun ℓ _ ↦ ?_
      simp only [s, lengthHistogram_append, lengthHistogram_replicate, h0, h12, h123, h1234, h10k,
        h10e9, h10e17, hmax64]; split_ifs <;> omega
    have hsel : selectVariant s (95 / 100) = .heterogeneous :=
      selectVariant_heterogeneous_of_mul_le (a := 22) (b := 6)
        (List.length_pos_iff_ne_nil.mp (by rw [hlen, sampleSize_twitter]; decide))
        (by norm_num) (by rw [hlen, sampleSize_twitter]; omega)
    exact ⟨s, hlen, hle3, hsel⟩

/-- Full CITM catalog (`9202 / 10000 < 95 / 100`, selecting `.heterogeneous`) vs. 1% subsample
of size `sampleSize 14392 (1 / 100) = 144` with `≥ 137` 9-digit entries (`137 / 144 ≥ 95 / 100`,
selecting `.homogeneous`, matching `tab:homogeneous_vs_heterogeneous`). -/
theorem citm_full_vs_one_percent_subsample :
    sampleSize 14392 (1 / 100) = 144 ∧
      (9202 : ℝ) / 10000 < 95 / 100 ∧
      (95 : ℝ) / 100 ≤ 137 / 144 ∧
      (∀ full : List UInt64, full ≠ [] → 10000 * maxLengthCount full ≤ 9202 * full.length →
        selectVariant full (95 / 100) = .heterogeneous) ∧
      (∀ sub : List UInt64, sub.length = 144 → 137 ≤ lengthHistogram sub 9 →
        selectVariant sub (95 / 100) = .homogeneous) ∧
      (∃ full : List UInt64, full.length = 14392 ∧
        lengthHistogram full 5 = 852 ∧ lengthHistogram full 6 = 54 ∧
        lengthHistogram full 9 = 13243 ∧ lengthHistogram full 13 = 243 ∧
        selectVariant full (95 / 100) = .heterogeneous) ∧
      (∃ sub : List UInt64, sub.length = sampleSize 14392 (1 / 100) ∧
        137 ≤ lengthHistogram sub 9 ∧ selectVariant sub (95 / 100) = .homogeneous) := by
  have hsub_gen : ∀ sub : List UInt64, sub.length = 144 → 137 ≤ lengthHistogram sub 9 →
      selectVariant sub (95 / 100) = .homogeneous := fun sub hlen h9 ↦
    selectVariant_homogeneous_of_le_mul (ℓ := 9) (a := 137) (b := 144)
      (List.length_pos_iff_ne_nil.mp (by omega)) (by decide) (by norm_num)
      (by rw [hlen]; exact Nat.mul_le_mul_left 144 h9)
  refine ⟨sampleSize_citm, by norm_num, by norm_num, ?_, hsub_gen, ?_, ?_⟩
  · exact fun full hfull hmax ↦
      selectVariant_heterogeneous_of_mul_le hfull (a := 10000) (b := 9202) (by norm_num) hmax
  · let full : List UInt64 :=
      List.replicate 852 10000 ++ List.replicate 54 100000 ++
        List.replicate 13243 100000000 ++ List.replicate 243 1000000000000
    have h5d : (fastDigitCount 10000).toNat = 5 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have h6d : (fastDigitCount 100000).toNat = 6 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have h9d : (fastDigitCount 100000000).toNat = 9 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have h13d : (fastDigitCount 1000000000000).toNat = 13 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have hlen : full.length = 14392 := by
      simp only [full, List.length_append, List.length_replicate]
    have hmax : maxLengthCount full ≤ 13243 := by
      rw [maxLengthCount_def]; refine Finset.sup_le fun ℓ _ ↦ ?_
      simp only [full, lengthHistogram_append, lengthHistogram_replicate, h5d, h6d, h9d, h13d]
      split_ifs <;> omega
    have hsel : selectVariant full (95 / 100) = .heterogeneous :=
      selectVariant_heterogeneous_of_mul_le (a := 14392) (b := 13243)
        (List.length_pos_iff_ne_nil.mp (by omega)) (by norm_num) (by rw [hlen]; omega)
    refine ⟨full, hlen, ?_, ?_, ?_, ?_, hsel⟩ <;>
      simp only [full, lengthHistogram_append, lengthHistogram_replicate, h5d, h6d, h9d, h13d] <;>
      decide
  · let sub : List UInt64 := List.replicate 137 100000000 ++ List.replicate 7 10000
    have h5d : (fastDigitCount 10000).toNat = 5 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have h9d : (fastDigitCount 100000000).toNat = 9 :=
      fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
    have hlen : sub.length = 144 := by simp only [sub, List.length_append, List.length_replicate]
    have h9 : 137 ≤ lengthHistogram sub 9 := by
      simp only [sub, lengthHistogram_append, lengthHistogram_replicate, h5d, h9d]; decide
    exact ⟨sub, by rw [hlen, sampleSize_citm], h9, hsub_gen sub hlen h9⟩

/-- Synthetic `natural-16` distribution (`968 / 1000 ≥ 95 / 100`): any nonempty sample with at least
`96.8%` 16-digit entries selects `.homogeneous`, witnessed by a 1,000-element sample. -/
theorem synthetic_natural16_selects_homogeneous :
    (95 : ℝ) / 100 ≤ 968 / 1000 ∧
      (∀ s : List UInt64, s ≠ [] → 968 * s.length ≤ 1000 * lengthHistogram s 16 →
        selectVariant s (95 / 100) = .homogeneous) ∧
      ∃ s : List UInt64, s.length = sampleSize 100000 (1 / 100) ∧
        dominantLengthRatio s = 968 / 1000 ∧
        selectVariant s (95 / 100) = .homogeneous := by
  have hgen : ∀ s : List UInt64, s ≠ [] → 968 * s.length ≤ 1000 * lengthHistogram s 16 →
      selectVariant s (95 / 100) = .homogeneous := fun s hs h16 ↦
    selectVariant_homogeneous_of_le_mul (ℓ := 16) (a := 968) (b := 1000)
      hs (by decide) (by norm_num) h16
  refine ⟨by norm_num, hgen, ?_⟩
  let s : List UInt64 :=
    List.replicate 968 1000000000000000 ++ List.replicate 32 123456789012345
  have h15d : (fastDigitCount 123456789012345).toNat = 15 :=
    fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
  have h16d : (fastDigitCount 1000000000000000).toNat = 16 :=
    fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
  have hsamp : sampleSize 100000 (1 / 100) = 1000 :=
    sampleSize_eq_of_bounds (by decide) (by norm_num) (by norm_num)
  have hlen : s.length = 1000 := by simp only [s, List.length_append, List.length_replicate]
  have hs : s ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have h16 : lengthHistogram s 16 = 968 := by
    simp only [s, lengthHistogram_append, lengthHistogram_replicate, h15d, h16d]; decide
  have hmax_le : maxLengthCount s ≤ 968 := by
    rw [maxLengthCount_def]; refine Finset.sup_le fun ℓ _ ↦ ?_
    simp only [s, lengthHistogram_append, lengthHistogram_replicate, h15d, h16d]
    split_ifs <;> omega
  have hmax : maxLengthCount s = 968 :=
    Nat.le_antisymm hmax_le (h16 ▸ lengthHistogram_le_maxLengthCount s 16)
  have hratio : dominantLengthRatio s = 968 / 1000 := by
    rw [dominantLengthRatio_of_ne_nil hs, hlen, hmax]; norm_num
  exact ⟨s, by rw [hlen, hsamp], hratio, hgen s hs (by rw [hlen, h16])⟩

/-- Joint intended-domain non-vacuity theorem: exhibits a concrete heterogeneous 64-bit batch
spanning `0`, `1234` (`≤ 4` digits), `1234567` (`5..8` digits), `123456789012345` (`9..16` digits),
and `18446744073709551615 = 2 ^ 64 - 1` (`17..20` digits), witnessing all conversion routines,
buffer slice/frame properties, and dynamic batch selection across all regimes. -/
theorem exists_intended_domain_batch_conversion :
    ∃ batch : List UInt64,
      batch = [0, 1234, 1234567, 123456789012345, 18446744073709551615] ∧
      selectVariant batch (95 / 100) = .heterogeneous ∧
      (selectVariantBatch batch batch (95 / 100)).map (List.map UInt8.toChar) =
        batch.map (fun x ↦ Nat.toDigits 10 x.toNat) ∧
      (batch.map fun x ↦ (avx512ToChars x).length) = [1, 4, 7, 15, 20] ∧
      avx512ToCharsHom1720 18446744073709551615 = avx512ToChars 18446744073709551615 ∧
      (∀ x ∈ batch,
        avx512ToCharsWith8Subpath x = avx512ToChars x ∧
        avx512ToCharsHom x = avx512ToChars x ∧
        (avx512ToChars x).map UInt8.toChar = Nat.toDigits 10 x.toNat ∧
        ∀ (buf : ℤ → UInt8) (result : ℤ),
          (∀ k (hk : k < decimalLength x.toNat),
            avx512ToCharsBuf x buf result (result + k) =
              (avx512ToChars x)[k]'(by rw [length_avx512ToChars]; exact hk)) ∧
          (∀ a : ℤ, a < result ∨ result + decimalLength x.toNat ≤ a →
            avx512ToCharsBuf x buf result a = buf a)) := by
  let batch : List UInt64 := [0, 1234, 1234567, 123456789012345, 18446744073709551615]
  have h1 : (fastDigitCount 0).toNat = 1 := by rw [fastDigitCount_eq_decimalLength]; decide
  have h4 : (fastDigitCount 1234).toNat = 4 :=
    fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
  have h7 : (fastDigitCount 1234567).toNat = 7 :=
    fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
  have h15 : (fastDigitCount 123456789012345).toNat = 15 :=
    fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
  have h20 : (fastDigitCount 18446744073709551615).toNat = 20 :=
    fastDigitCount_eq_of_bounds (by decide) (by norm_num) (by norm_num)
  have hmax : maxLengthCount batch ≤ 1 := by
    rw [maxLengthCount_def]; refine Finset.sup_le fun ℓ _ ↦ ?_
    simp only [batch, lengthHistogram_cons, lengthHistogram_nil, h1, h4, h7, h15, h20]
    split_ifs <;> omega
  have hsel : selectVariant batch (95 / 100) = .heterogeneous :=
    selectVariant_heterogeneous_of_mul_le (a := 5) (b := 1) (by simp [batch])
      (by norm_num) (by simpa [batch] using hmax)
  have hlens : (batch.map fun x ↦ (avx512ToChars x).length) = [1, 4, 7, 15, 20] := by
    simp only [batch, List.map_cons, List.map_nil, length_avx512ToChars,
      ← fastDigitCount_eq_decimalLength, h1, h4, h7, h15, h20]
  refine ⟨batch, rfl, hsel, map_chars_selectVariantBatch batch batch (95 / 100), hlens,
    avx512ToCharsHom1720_eq_avx512ToChars (by norm_num), ?_⟩
  intro x _
  exact ⟨avx512ToCharsWith8Subpath_eq x, avx512ToCharsHom_eq x, chars_avx512ToChars x,
    fun buf result ↦ ⟨fun _ hk ↦ avx512ToCharsBuf_slice x buf result hk,
      fun _ ha ↦ avx512ToCharsBuf_frame x buf result ha⟩⟩

end DecimalFormatting

end Papers.arxiv_2604_26019
