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

public import Papers.arxiv_2604_26019.DigitLength

import Papers.arxiv_2604_26019.FloorDivision

/-!
# AVX-512 IFMA Kernel, SIMD Packing, and Multiplicative Division Splitting

Formalization of the little-endian x86-64 512-bit, 128-bit, and 64-bit SIMD packing/unpacking
primitives, the AVX-512 IFMA (`vpmadd52lo`, `vpmadd52hi`) and byte crossbar (`permutex2var_epi8`)
intrinsics, the 8-digit and 16-digit decimal conversion kernels (`to_string_8digits`,
`to_string_avx512ifma`, and the `< 10^8` 8-digit subpath), the `fig:mathcheck` verification of
the precomputed reciprocals $\lfloor 2^{52} / 10^k \rfloor$, and the 64-bit multiplicative
division identities for $10^4$, $10^8$, and $10^{16}$ from Jaël Champagne Gareau and Daniel Lemire,
*Converting an Integer to a Decimal String in Under Two Nanoseconds*
(`main.tex`).

## Main declarations

- **SIMD register packing and little-endian byte/lane accessors**:
  - `DecimalFormatting.lane64`, `DecimalFormatting.packLanes64`, `DecimalFormatting.byte64`,
    `DecimalFormatting.packBytes64`, `DecimalFormatting.cast128`, `DecimalFormatting.cast64`,
    `DecimalFormatting.byte16`, `DecimalFormatting.byte8`, `DecimalFormatting.set1Epi64`,
    `DecimalFormatting.setrEpi64`, together with `_def`, `@[simp]` evaluation, and extensionality
    lemmas (`eq_of_forall_lane64`, `eq_of_forall_byte64`, `eq_of_forall_byte16`,
    `eq_of_forall_byte8`).
- **AVX-512 IFMA and byte crossbar intrinsics**:
  - `DecimalFormatting.vpmadd52lo`, `DecimalFormatting.vpmadd52hi`,
    `DecimalFormatting.permutex2varEpi8`, with `_def` and `@[simp]` lane/byte evaluation lemmas.
- **IFMA reciprocal constants and `fig:mathcheck`**:
  - `DecimalFormatting.ifmaRecipConst`, `DecimalFormatting.ifmaRecipVec`,
    `DecimalFormatting.toNat_ifmaRecipConst`, `DecimalFormatting.toNat_ifmaRecipConst_lt`,
    `DecimalFormatting.ifmaRecip_fig_mathcheck`, `DecimalFormatting.ifmaRecip_digit_exact`.
- **8-digit, 16-digit, and 8-digit-subpath SIMD kernels**:
  - `DecimalFormatting.toString8Digits`, `DecimalFormatting.lane64_toString8Digits`,
    `DecimalFormatting.byte64_toString8Digits_zero_lane`, `DecimalFormatting.ifmaPermCtrl`,
    `DecimalFormatting.toStringAvx512Ifma`, `DecimalFormatting.byte16_toStringAvx512Ifma`,
    `DecimalFormatting.chars_toStringAvx512Ifma`, `DecimalFormatting.ifmaPermCtrl8`,
    `DecimalFormatting.toStringAvx512Ifma8`, `DecimalFormatting.byte8_toStringAvx512Ifma8`,
    `DecimalFormatting.chars_toStringAvx512Ifma8`.
- **64-bit multiplicative division splitting**:
  - `DecimalFormatting.toStringAvx512Ifma_split_eq_mulShift`,
    `DecimalFormatting.toStringAvx512Ifma_eq_mulShift`,
    `Nat.div_ten_pow_four_eq_mul_div_two_pow_75`,
    `Nat.div_ten_pow_sixteen_eq_mul_div_two_pow_115`.

## Source correspondence

- `main.tex`:
  - Section 3 (`lines 488–546`): 512-bit SIMD lanes/bytes and `vpmadd52luq`/`vpmadd52huq`
    52-bit unsigned fused multiply-add semantics.
  - Section 5.1 (`lines 672–691`) and `\label{fig:simd_kernel_visual}` (`lines 708–798`):
    16-digit IFMA kernel `to_string_avx512ifma`, byte permutation `ifmaPermCtrl`, and
    `⌈2^90 / 10^8⌉` multiplicative chunk splitting.
  - Section 5.2, `\label{fig:eightdigitscpp}` (`lines 808–818`) and `\label{fig:mathcheck}`
    (`lines 866–870`): `toString8Digits`, reciprocal vector `ifmaRecipConst`, and exactness for
    all `n < 10 ^ 8`.
  - Section 5.3 (`lines 911–913, 922–923, 946–948`) and Section 5.4 (`lines 1011–1022`):
    `10^4` and `10^{16}` multiplicative division constants and the `< 10^8` 8-digit subpath
    `toStringAvx512Ifma8`.

## Formalization notes

- Section 5.2 (`line 789`) describes the precomputed IFMA constants as
  $c_k = \lceil 2^{52} / 10^k \rceil$ (ceiling) instead of the floor $\lfloor 2^{52} / 10^k \rfloor$
  used in `line 747`, `\label{fig:eightdigitscpp}` (`lines 811–813`), `line 847`, and
  `\label{fig:mathcheck}` (`line 869`). For `k = 1`, $\lceil 2^{52} / 10 \rceil = 450359962737050$
  exceeds $2^{52} / 10$ and fails digit extraction (already at `n = 9`); the floor values in
  `DecimalFormatting.ifmaRecipConst` (ordered `k = 8, ..., 1` across little-endian lanes `0..7`)
  are exact.
-/

@[expose] public section

namespace Papers.arxiv_2604_26019

namespace DecimalFormatting

/-! ### Private Base-`B` Positional Helpers -/

private theorem sum_mul_pow_lt {k B : ℕ} (hB : 0 < B) (f : Fin k → ℕ)
    (hf : ∀ i : Fin k, f i < B) :
    ∑ i : Fin k, f i * B ^ i.val < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    have hmul : f (Fin.last k) * B ^ k ≤ (B - 1) * B ^ k :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hf (Fin.last k)))
    calc
      ∑ i : Fin k, f i.castSucc * B ^ i.castSucc.val + f (Fin.last k) * B ^ (Fin.last k).val
        = ∑ i : Fin k, f i.castSucc * B ^ i.val + f (Fin.last k) * B ^ k := by simp
      _ < B ^ k + (B - 1) * B ^ k := Nat.add_lt_add_of_lt_of_le hlt hmul
      _ = (1 + (B - 1)) * B ^ k := by ring
      _ = B ^ (k + 1) := by rw [Nat.add_sub_of_le hB, Nat.pow_succ']

private theorem sum_mul_pow_div_mod {k B : ℕ} (hB : 0 < B) (f : Fin k → ℕ)
    (hf : ∀ i : Fin k, f i < B) (j : Fin k) :
    (∑ i : Fin k, f i * B ^ i.val) / B ^ j.val % B = f j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hsum_eq :
        ∑ i : Fin k, f i.succ * B ^ i.succ.val = B * ∑ i : Fin k, f i.succ * B ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, Nat.pow_succ']
      ring
    simp only [Fin.val_zero, Nat.pow_zero, Nat.mul_one, hsum_eq]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩
    · rw [Fin.val_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0)]
    · rw [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      exact ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ) t

private theorem eq_of_forall_div_mod_pow {k B x y : ℕ} (hB : 0 < B)
    (hx : x < B ^ k) (hy : y < B ^ k)
    (h : ∀ i : Fin k, (x / B ^ i.val) % B = (y / B ^ i.val) % B) : x = y := by
  induction k generalizing x y with
  | zero => simp only [Nat.pow_zero] at hx hy; omega
  | succ k ih =>
    have h0 := h 0
    simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one] at h0
    have hx_div : x / B < B ^ k := by
      rw [Nat.div_lt_iff_lt_mul hB]; simpa [Nat.pow_succ] using hx
    have hy_div : y / B < B ^ k := by
      rw [Nat.div_lt_iff_lt_mul hB]; simpa [Nat.pow_succ] using hy
    have hdiv : x / B = y / B := ih hx_div hy_div fun i ↦ by
      have hi := h i.succ
      simpa [Fin.val_succ, Nat.pow_succ', Nat.div_div_eq_div_mul] using hi
    rw [← Nat.div_add_mod x B, ← Nat.div_add_mod y B, hdiv, h0]

private theorem sum_decimal_digits_eq {m n : ℕ} (hn : n < 10 ^ m) :
    ∑ t : Fin m, ((n / 10 ^ (m - 1 - t.val)) % 10) * 10 ^ (m - 1 - t.val) = n := by
  induction m generalizing n with
  | zero => simp only [Nat.pow_zero] at hn; simp [show n = 0 by omega]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hq_lt : n / 10 < 10 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [Nat.pow_succ] using hn
    have hcast :
        ∑ t : Fin m,
            ((n / 10 ^ (m + 1 - 1 - t.castSucc.val)) % 10) *
              10 ^ (m + 1 - 1 - t.castSucc.val) = 10 * (n / 10) := by
      calc
        ∑ t : Fin m,
            ((n / 10 ^ (m + 1 - 1 - t.castSucc.val)) % 10) *
              10 ^ (m + 1 - 1 - t.castSucc.val)
          = ∑ t : Fin m,
              (((n / 10) / 10 ^ (m - 1 - t.val)) % 10) * (10 ^ (m - 1 - t.val) * 10) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hexp : m + 1 - 1 - t.castSucc.val = (m - 1 - t.val) + 1 := by
              rw [Fin.val_castSucc]; omega
            rw [hexp, Nat.pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm 10]
        _ = (∑ t : Fin m, (((n / 10) / 10 ^ (m - 1 - t.val)) % 10) * 10 ^ (m - 1 - t.val)) *
              10 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ ↦ by ring
        _ = (n / 10) * 10 := by rw [ih hq_lt]
        _ = 10 * (n / 10) := Nat.mul_comm _ _
    rw [hcast]
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one,
      Nat.mul_one]
    exact Nat.div_add_mod n 10

private theorem isDigit_digitChar_of_lt_ten {d : ℕ} (hd : d < 10) :
    (Nat.digitChar d).isDigit = true := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt32.le_iff_toNat_le]
  change 48 ≤ (Nat.digitChar d).toNat ∧ (Nat.digitChar d).toNat ≤ 57
  rw [Nat.toNat_digitChar_of_lt_ten hd]
  omega

private theorem ofFn_digitChar_eq_zeroPaddedDigits {k n : ℕ} (hk : 0 < k) (hn : n < 10 ^ k) :
    (List.ofFn fun j : Fin k ↦ (asciiDigitByte ((n / 10 ^ (k - 1 - j.val)) % 10)).toChar) =
      zeroPaddedDigits k n := by
  have hchar :
      (List.ofFn fun j : Fin k ↦ (asciiDigitByte ((n / 10 ^ (k - 1 - j.val)) % 10)).toChar) =
        List.ofFn fun j : Fin k ↦ Nat.digitChar ((n / 10 ^ (k - 1 - j.val)) % 10) :=
    congrArg List.ofFn (funext fun _ ↦ asciiDigitByte_toChar (Nat.mod_lt _ (by decide)))
  rw [hchar, zeroPaddedDigits_def]
  set m : ℕ := decimalLength n
  have hm_pos : 1 ≤ m := decimalLength_pos n
  have hm_le : m ≤ k := (decimalLength_le_iff hk).mpr hn
  have hlen_dig : (Nat.toDigits 10 n).length = m := (decimalLength_eq_length_toDigits n).symm
  let suf : List Char :=
    List.ofFn fun t : Fin m ↦ Nat.digitChar ((n / 10 ^ (m - 1 - t.val)) % 10)
  have hsuf_len : suf.length = m := List.length_ofFn
  have hsuf_ne : suf ≠ [] := List.length_pos_iff.mp (by omega)
  have hsuf_dig : ∀ c ∈ suf, c.isDigit = true := by
    intro c hc
    rw [List.mem_ofFn] at hc
    obtain ⟨t, rfl⟩ := hc
    exact isDigit_digitChar_of_lt_ten (Nat.mod_lt _ (by decide))
  have hsuf_lead : suf.length = 1 ∨ suf.head hsuf_ne ≠ '0' := by
    rcases eq_or_lt_of_le hm_pos with hm1 | hm1
    · left; omega
    · right
      have hn_ne : n ≠ 0 := by
        intro h0
        subst h0
        simp only [m, decimalLength_zero] at hm1
        omega
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
      have hdiv_ge : 1 ≤ n / 10 ^ (m - 1) :=
        Nat.div_pos (pow_sub_one_le_of_pos hn_pos) (Nat.pow_pos (by decide))
      have hdiv_lt : n / 10 ^ (m - 1) < 10 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        have hm_pow : 10 * 10 ^ (m - 1) = 10 ^ m := by
          conv_rhs => rw [← Nat.sub_add_cancel hm_pos, Nat.pow_succ']
        rw [hm_pow]
        exact lt_pow_decimalLength n
      have hhead : suf.head hsuf_ne = Nat.digitChar ((n / 10 ^ (m - 1)) % 10) := by
        rw [List.head_eq_getElem, List.getElem_ofFn]; simp
      rw [hhead, ne_eq, Nat.digitChar_eq_zero, Nat.mod_eq_of_lt hdiv_lt]
      omega
  have hsuf_sum :
      ∑ i : Fin suf.length, (suf[i].toNat - '0'.toNat) * 10 ^ (suf.length - 1 - i.val) = n := by
    have hsub :
        ∑ i : Fin suf.length, (suf[i].toNat - '0'.toNat) * 10 ^ (suf.length - 1 - i.val) =
          ∑ t : Fin m, ((n / 10 ^ (m - 1 - t.val)) % 10) * 10 ^ (m - 1 - t.val) := by
      refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun t _ ↦ ⟨⟨t.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
      simp only [suf, Fin.getElem_fin, List.getElem_ofFn,
        Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by decide)), hsuf_len]
      change (48 + (n / 10 ^ (m - 1 - i.val)) % 10 - 48) * 10 ^ (m - 1 - i.val) = _
      rw [Nat.add_sub_cancel_left]
    rw [hsub]
    exact sum_decimal_digits_eq (lt_pow_decimalLength n)
  rw [hlen_dig, ← eq_toDigits_ten_of_positional hsuf_ne hsuf_dig hsuf_lead hsuf_sum]
  refine List.ext_getElem (by simp [hsuf_len, hm_le]) fun j hj1 hj2 ↦ ?_
  rw [List.getElem_ofFn]
  have hj_lt : j < k := by simpa using hj1
  by_cases hj_pad : j < k - m
  · rw [List.getElem_append_left (by simpa using hj_pad), List.getElem_replicate]
    have hn_lt : n < 10 ^ (k - 1 - j) :=
      lt_of_lt_of_le (lt_pow_decimalLength n) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hn_lt, Nat.zero_mod]
    exact Nat.digitChar_eq_zero.mpr rfl
  · have hlen_pad : (List.replicate (k - m) '0').length ≤ j := by
      simpa using Nat.le_of_not_lt hj_pad
    rw [List.getElem_append_right hlen_pad]
    simp only [suf, List.length_replicate, List.getElem_ofFn]
    rw [show m - 1 - (j - (k - m)) = k - 1 - j by omega]

private theorem toNat_bitVec_pack_lt {k b : ℕ} (f : Fin k → ℕ) (hf : ∀ i : Fin k, f i < 2 ^ b) :
    ∑ i : Fin k, f i * 2 ^ (i.val * b) < (2 ^ b) ^ k := by
  have hsum_eq : ∑ i : Fin k, f i * 2 ^ (i.val * b) = ∑ i : Fin k, f i * (2 ^ b) ^ i.val := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Nat.pow_mul, Nat.mul_comm b i.val]
  rw [hsum_eq]
  exact sum_mul_pow_lt (Nat.pow_pos (by decide)) f hf

private theorem sum_mul_two_pow_div_mod {k b : ℕ} (f : Fin k → ℕ)
    (hf : ∀ i : Fin k, f i < 2 ^ b) (j : Fin k) :
    (∑ i : Fin k, f i * 2 ^ (i.val * b)) / 2 ^ (j.val * b) % 2 ^ b = f j := by
  have hsum_eq : ∑ i : Fin k, f i * 2 ^ (i.val * b) = ∑ i : Fin k, f i * (2 ^ b) ^ i.val := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Nat.pow_mul, Nat.mul_comm b i.val]
  rw [hsum_eq, show 2 ^ (j.val * b) = (2 ^ b) ^ j.val by rw [← Nat.pow_mul, Nat.mul_comm]]
  exact sum_mul_pow_div_mod (Nat.pow_pos (by decide)) f hf j

/-! ### SIMD Register Packing and Little-Endian Byte/Lane Accessors -/

/-- Extracts the `i`-th little-endian 64-bit lane (bits `[64*i, 64*i + 64)`) from a 512-bit
register. -/
def lane64 (v : BitVec 512) (i : Fin 8) : UInt64 :=
  UInt64.ofNat ((v.toNat >>> (i.val * 64)) % 2 ^ 64)

/-- Definitional expansion of `DecimalFormatting.lane64`. -/
theorem lane64_def (v : BitVec 512) (i : Fin 8) :
    lane64 v i = UInt64.ofNat ((v.toNat >>> (i.val * 64)) % 2 ^ 64) :=
  rfl

/-- Natural-number value of the `i`-th 64-bit lane of a 512-bit register. -/
@[simp]
theorem toNat_lane64 (v : BitVec 512) (i : Fin 8) :
    (lane64 v i).toNat = (v.toNat / 2 ^ (i.val * 64)) % 2 ^ 64 := by
  rw [lane64_def, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

/-- Packs eight little-endian 64-bit lanes into a 512-bit register. -/
def packLanes64 (f : Fin 8 → UInt64) : BitVec 512 :=
  BitVec.ofNat 512 (∑ i : Fin 8, (f i).toNat * 2 ^ (i.val * 64))

/-- Definitional expansion of `DecimalFormatting.packLanes64`. -/
theorem packLanes64_def (f : Fin 8 → UInt64) :
    packLanes64 f = BitVec.ofNat 512 (∑ i : Fin 8, (f i).toNat * 2 ^ (i.val * 64)) :=
  rfl

/-- Natural-number value of `packLanes64 f`. -/
theorem toNat_packLanes64 (f : Fin 8 → UInt64) :
    (packLanes64 f).toNat = ∑ i : Fin 8, (f i).toNat * 2 ^ (i.val * 64) := by
  have hlt : ∑ i : Fin 8, (f i).toNat * 2 ^ (i.val * 64) < (2 ^ 64) ^ 8 :=
    toNat_bitVec_pack_lt (b := 64) (fun i ↦ (f i).toNat) fun i ↦ (f i).toNat_lt
  rw [← Nat.pow_mul, show (64 * 8 : ℕ) = 512 by decide] at hlt
  rw [packLanes64_def, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

/-- Extracting lane `i` from `packLanes64 f` recovers `f i`. -/
@[simp]
theorem lane64_packLanes64 (f : Fin 8 → UInt64) (i : Fin 8) :
    lane64 (packLanes64 f) i = f i := by
  apply UInt64.toNat_inj.mp
  rw [toNat_lane64, toNat_packLanes64]
  exact sum_mul_two_pow_div_mod (fun k ↦ (f k).toNat) (fun k ↦ (f k).toNat_lt) i

/-- Extracts the `j`-th little-endian byte (bits `[8*j, 8*j + 8)`) from a 512-bit register. -/
def byte64 (v : BitVec 512) (j : Fin 64) : UInt8 :=
  UInt8.ofNat ((v.toNat >>> (j.val * 8)) % 2 ^ 8)

/-- Definitional expansion of `DecimalFormatting.byte64`. -/
theorem byte64_def (v : BitVec 512) (j : Fin 64) :
    byte64 v j = UInt8.ofNat ((v.toNat >>> (j.val * 8)) % 2 ^ 8) :=
  rfl

/-- Natural-number value of the `j`-th byte of a 512-bit register. -/
@[simp]
theorem toNat_byte64 (v : BitVec 512) (j : Fin 64) :
    (byte64 v j).toNat = (v.toNat / 2 ^ (j.val * 8)) % 2 ^ 8 := by
  rw [byte64_def, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

/-- Packs 64 little-endian bytes into a 512-bit register. -/
def packBytes64 (f : Fin 64 → UInt8) : BitVec 512 :=
  BitVec.ofNat 512 (∑ j : Fin 64, (f j).toNat * 2 ^ (j.val * 8))

/-- Definitional expansion of `DecimalFormatting.packBytes64`. -/
theorem packBytes64_def (f : Fin 64 → UInt8) :
    packBytes64 f = BitVec.ofNat 512 (∑ j : Fin 64, (f j).toNat * 2 ^ (j.val * 8)) :=
  rfl

/-- Natural-number value of `packBytes64 f`. -/
theorem toNat_packBytes64 (f : Fin 64 → UInt8) :
    (packBytes64 f).toNat = ∑ j : Fin 64, (f j).toNat * 2 ^ (j.val * 8) := by
  have hlt : ∑ j : Fin 64, (f j).toNat * 2 ^ (j.val * 8) < (2 ^ 8) ^ 64 :=
    toNat_bitVec_pack_lt (b := 8) (fun j ↦ (f j).toNat) fun j ↦ (f j).toNat_lt
  rw [← Nat.pow_mul, show (8 * 64 : ℕ) = 512 by decide] at hlt
  rw [packBytes64_def, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

/-- Extracting byte `j` from `packBytes64 f` recovers `f j`. -/
@[simp]
theorem byte64_packBytes64 (f : Fin 64 → UInt8) (j : Fin 64) :
    byte64 (packBytes64 f) j = f j := by
  apply UInt8.toNat_inj.mp
  rw [toNat_byte64, toNat_packBytes64]
  exact sum_mul_two_pow_div_mod (fun k ↦ (f k).toNat) (fun k ↦ (f k).toNat_lt) j

/-- Truncates a 512-bit register to its low 128 bits (`_mm512_castsi512_si128`). -/
def cast128 (v : BitVec 512) : BitVec 128 :=
  BitVec.ofNat 128 (v.toNat % 2 ^ 128)

/-- Definitional expansion of `DecimalFormatting.cast128`. -/
theorem cast128_def (v : BitVec 512) :
    cast128 v = BitVec.ofNat 128 (v.toNat % 2 ^ 128) :=
  rfl

/-- Truncates a 512-bit register to its low 64 bits (`_mm512_castsi512_si64` / `cvtsi512_si64`). -/
def cast64 (v : BitVec 512) : BitVec 64 :=
  BitVec.ofNat 64 (v.toNat % 2 ^ 64)

/-- Definitional expansion of `DecimalFormatting.cast64`. -/
theorem cast64_def (v : BitVec 512) :
    cast64 v = BitVec.ofNat 64 (v.toNat % 2 ^ 64) :=
  rfl

/-- Extracts the `j`-th little-endian byte from a 128-bit register. -/
def byte16 (v : BitVec 128) (j : Fin 16) : UInt8 :=
  UInt8.ofNat ((v.toNat >>> (j.val * 8)) % 2 ^ 8)

/-- Definitional expansion of `DecimalFormatting.byte16`. -/
theorem byte16_def (v : BitVec 128) (j : Fin 16) :
    byte16 v j = UInt8.ofNat ((v.toNat >>> (j.val * 8)) % 2 ^ 8) :=
  rfl

/-- Natural-number value of the `j`-th byte of a 128-bit register. -/
@[simp]
theorem toNat_byte16 (v : BitVec 128) (j : Fin 16) :
    (byte16 v j).toNat = (v.toNat / 2 ^ (j.val * 8)) % 2 ^ 8 := by
  rw [byte16_def, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

/-- Extracts the `j`-th little-endian byte from a 64-bit register. -/
def byte8 (v : BitVec 64) (j : Fin 8) : UInt8 :=
  UInt8.ofNat ((v.toNat >>> (j.val * 8)) % 2 ^ 8)

/-- Definitional expansion of `DecimalFormatting.byte8`. -/
theorem byte8_def (v : BitVec 64) (j : Fin 8) :
    byte8 v j = UInt8.ofNat ((v.toNat >>> (j.val * 8)) % 2 ^ 8) :=
  rfl

/-- Natural-number value of the `j`-th byte of a 64-bit register. -/
@[simp]
theorem toNat_byte8 (v : BitVec 64) (j : Fin 8) :
    (byte8 v j).toNat = (v.toNat / 2 ^ (j.val * 8)) % 2 ^ 8 := by
  rw [byte8_def, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem mod_two_pow_div_mod_byte {n w k : ℕ} (hk : k * 8 + 8 ≤ w) :
    ((n % 2 ^ w) / 2 ^ (k * 8)) % 2 ^ 8 = (n / 2 ^ (k * 8)) % 2 ^ 8 := by
  have hw : 2 ^ w = 2 ^ (k * 8) * (2 ^ 8 * 2 ^ (w - (k * 8 + 8))) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [hw, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ 8) _)

/-- Byte `j` of `cast128 v` equals byte `j` of `v`. -/
@[simp]
theorem byte16_cast128 (v : BitVec 512) (j : Fin 16) :
    byte16 (cast128 v) j = byte64 v ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ := by
  apply UInt8.toNat_inj.mp
  rw [toNat_byte16, toNat_byte64, cast128_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  exact mod_two_pow_div_mod_byte (by omega)

/-- Byte `j` of `cast64 v` equals byte `j` of `v`. -/
@[simp]
theorem byte8_cast64 (v : BitVec 512) (j : Fin 8) :
    byte8 (cast64 v) j = byte64 v ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ := by
  apply UInt8.toNat_inj.mp
  rw [toNat_byte8, toNat_byte64, cast64_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  exact mod_two_pow_div_mod_byte (by omega)

/-- Broadcasts a 64-bit unsigned integer across all eight 64-bit lanes (`_mm512_set1_epi64`). -/
def set1Epi64 (x : UInt64) : BitVec 512 :=
  packLanes64 (fun _ ↦ x)

/-- Definitional expansion of `DecimalFormatting.set1Epi64`. -/
theorem set1Epi64_def (x : UInt64) :
    set1Epi64 x = packLanes64 (fun _ ↦ x) :=
  rfl

/-- Every lane of `set1Epi64 x` equals `x`. -/
@[simp]
theorem lane64_set1Epi64 (x : UInt64) (i : Fin 8) :
    lane64 (set1Epi64 x) i = x := by
  rw [set1Epi64_def, lane64_packLanes64]

/-- Packs eight explicit 64-bit integers into lanes `0` through `7` (`_mm512_setr_epi64`). -/
def setrEpi64 (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : UInt64) : BitVec 512 :=
  packLanes64 ![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇]

/-- Definitional expansion of `DecimalFormatting.setrEpi64`. -/
theorem setrEpi64_def (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : UInt64) :
    setrEpi64 x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ = packLanes64 ![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] :=
  rfl

/-- Evaluating lane `i` of `setrEpi64` selects the `i`-th argument. -/
@[simp]
theorem lane64_setrEpi64 (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : UInt64) (i : Fin 8) :
    lane64 (setrEpi64 x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇) i = ![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] i := by
  rw [setrEpi64_def, lane64_packLanes64]

/-- Byte `8 * i` of a 512-bit register is the low byte of lane `i`. -/
@[simp]
theorem byte64_mul_eight (v : BitVec 512) (i : Fin 8) (h : 8 * i.val < 64) :
    byte64 v ⟨8 * i.val, h⟩ = (lane64 v i).toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [toNat_byte64, UInt64.toNat_toUInt8, toNat_lane64]
  have hmul : 8 * i.val * 8 = i.val * 64 := by ring
  rw [hmul]
  have hdvd : 2 ^ 8 ∣ 2 ^ 64 := ⟨2 ^ 56, by norm_num⟩
  exact (Nat.mod_mod_of_dvd _ hdvd).symm

/-- Byte `8 * i` of `packLanes64 f` is the low byte `(f i).toUInt8` of `f i`. -/
theorem byte64_packLanes64_mul_eight (f : Fin 8 → UInt64) (i : Fin 8) (h : 8 * i.val < 64) :
    byte64 (packLanes64 f) ⟨8 * i.val, h⟩ = (f i).toUInt8 := by
  rw [byte64_mul_eight, lane64_packLanes64]

/-- Two 512-bit registers are equal if all eight 64-bit lanes agree. -/
theorem eq_of_forall_lane64 {u v : BitVec 512} (h : ∀ i : Fin 8, lane64 u i = lane64 v i) :
    u = v := by
  apply BitVec.eq_of_toNat_eq
  have hu : u.toNat < (2 ^ 64) ^ 8 := by
    rw [← Nat.pow_mul, show 64 * 8 = 512 by decide]; exact u.isLt
  have hv : v.toNat < (2 ^ 64) ^ 8 := by
    rw [← Nat.pow_mul, show 64 * 8 = 512 by decide]; exact v.isLt
  refine eq_of_forall_div_mod_pow (k := 8) (B := 2 ^ 64) (by decide) hu hv fun i ↦ ?_
  have hi := congrArg UInt64.toNat (h i)
  rw [toNat_lane64, toNat_lane64] at hi
  rwa [← Nat.pow_mul, Nat.mul_comm 64 i.val]

/-- Two 512-bit registers are equal if all 64 bytes agree. -/
theorem eq_of_forall_byte64 {u v : BitVec 512} (h : ∀ j : Fin 64, byte64 u j = byte64 v j) :
    u = v := by
  apply BitVec.eq_of_toNat_eq
  have hu : u.toNat < (2 ^ 8) ^ 64 := by
    rw [← Nat.pow_mul, show 8 * 64 = 512 by decide]; exact u.isLt
  have hv : v.toNat < (2 ^ 8) ^ 64 := by
    rw [← Nat.pow_mul, show 8 * 64 = 512 by decide]; exact v.isLt
  refine eq_of_forall_div_mod_pow (k := 64) (B := 2 ^ 8) (by decide) hu hv fun j ↦ ?_
  have hj := congrArg UInt8.toNat (h j)
  rw [toNat_byte64, toNat_byte64] at hj
  rwa [← Nat.pow_mul, Nat.mul_comm 8 j.val]

/-- Two 128-bit registers are equal if all 16 bytes agree. -/
theorem eq_of_forall_byte16 {u v : BitVec 128} (h : ∀ j : Fin 16, byte16 u j = byte16 v j) :
    u = v := by
  apply BitVec.eq_of_toNat_eq
  have hu : u.toNat < (2 ^ 8) ^ 16 := by
    rw [← Nat.pow_mul, show 8 * 16 = 128 by decide]; exact u.isLt
  have hv : v.toNat < (2 ^ 8) ^ 16 := by
    rw [← Nat.pow_mul, show 8 * 16 = 128 by decide]; exact v.isLt
  refine eq_of_forall_div_mod_pow (k := 16) (B := 2 ^ 8) (by decide) hu hv fun j ↦ ?_
  have hj := congrArg UInt8.toNat (h j)
  rw [toNat_byte16, toNat_byte16] at hj
  rwa [← Nat.pow_mul, Nat.mul_comm 8 j.val]

/-- Two 64-bit registers are equal if all 8 bytes agree. -/
theorem eq_of_forall_byte8 {u v : BitVec 64} (h : ∀ j : Fin 8, byte8 u j = byte8 v j) :
    u = v := by
  apply BitVec.eq_of_toNat_eq
  have hu : u.toNat < (2 ^ 8) ^ 8 := by
    rw [← Nat.pow_mul, show 8 * 8 = 64 by decide]; exact u.isLt
  have hv : v.toNat < (2 ^ 8) ^ 8 := by
    rw [← Nat.pow_mul, show 8 * 8 = 64 by decide]; exact v.isLt
  refine eq_of_forall_div_mod_pow (k := 8) (B := 2 ^ 8) (by decide) hu hv fun j ↦ ?_
  have hj := congrArg UInt8.toNat (h j)
  rw [toNat_byte8, toNat_byte8] at hj
  rwa [← Nat.pow_mul, Nat.mul_comm 8 j.val]

/-! ### AVX-512 IFMA and Byte Crossbar Intrinsics -/

/-- AVX-512 IFMA low 52-bit fused multiply-add (`_mm512_madd52lo_epu64` / `vpmadd52luq`):
in each 64-bit lane, multiplies the low 52 bits of `b` and `c` and adds bits `[51:0]` of the
104-bit product to the 64-bit lane of `a` modulo `2 ^ 64`. -/
def vpmadd52lo (a b c : BitVec 512) : BitVec 512 :=
  packLanes64 fun i ↦
    UInt64.ofNat
      ((lane64 a i).toNat + ((lane64 b i).toNat % 2 ^ 52 * ((lane64 c i).toNat % 2 ^ 52)) % 2 ^ 52)

/-- Definitional expansion of `DecimalFormatting.vpmadd52lo`. -/
theorem vpmadd52lo_def (a b c : BitVec 512) :
    vpmadd52lo a b c =
      packLanes64 fun i ↦
        UInt64.ofNat
          ((lane64 a i).toNat +
            ((lane64 b i).toNat % 2 ^ 52 * ((lane64 c i).toNat % 2 ^ 52)) % 2 ^ 52) :=
  rfl

/-- Lane evaluation of `vpmadd52lo`. -/
@[simp]
theorem lane64_vpmadd52lo (a b c : BitVec 512) (i : Fin 8) :
    lane64 (vpmadd52lo a b c) i =
      UInt64.ofNat
        ((lane64 a i).toNat +
          ((lane64 b i).toNat % 2 ^ 52 * ((lane64 c i).toNat % 2 ^ 52)) % 2 ^ 52) := by
  rw [vpmadd52lo_def, lane64_packLanes64]

/-- AVX-512 IFMA high 52-bit fused multiply-add (`_mm512_madd52hi_epu64` / `vpmadd52huq`):
in each 64-bit lane, multiplies the low 52 bits of `b` and `c` and adds bits `[103:52]` of the
104-bit product to the 64-bit lane of `a` modulo `2 ^ 64`. -/
def vpmadd52hi (a b c : BitVec 512) : BitVec 512 :=
  packLanes64 fun i ↦
    UInt64.ofNat
      ((lane64 a i).toNat + ((lane64 b i).toNat % 2 ^ 52 * ((lane64 c i).toNat % 2 ^ 52)) / 2 ^ 52)

/-- Definitional expansion of `DecimalFormatting.vpmadd52hi`. -/
theorem vpmadd52hi_def (a b c : BitVec 512) :
    vpmadd52hi a b c =
      packLanes64 fun i ↦
        UInt64.ofNat
          ((lane64 a i).toNat +
            ((lane64 b i).toNat % 2 ^ 52 * ((lane64 c i).toNat % 2 ^ 52)) / 2 ^ 52) :=
  rfl

/-- Lane evaluation of `vpmadd52hi`. -/
@[simp]
theorem lane64_vpmadd52hi (a b c : BitVec 512) (i : Fin 8) :
    lane64 (vpmadd52hi a b c) i =
      UInt64.ofNat
        ((lane64 a i).toNat +
          ((lane64 b i).toNat % 2 ^ 52 * ((lane64 c i).toNat % 2 ^ 52)) / 2 ^ 52) := by
  rw [vpmadd52hi_def, lane64_packLanes64]

/-- AVX-512 two-source byte permutation (`_mm512_permutex2var_epi8`): for each byte `j`, uses
`k = (byte64 idx j).toNat % 128` to select byte `k` of `a` (`k < 64`) or byte `k - 64` of `b`
(`64 ≤ k`). -/
def permutex2varEpi8 (a idx b : BitVec 512) : BitVec 512 :=
  packBytes64 fun j ↦
    if hk : (byte64 idx j).toNat % 128 < 64 then
      byte64 a ⟨(byte64 idx j).toNat % 128, hk⟩
    else
      byte64 b ⟨(byte64 idx j).toNat % 128 - 64, by omega⟩

/-- Definitional expansion of `DecimalFormatting.permutex2varEpi8`. -/
theorem permutex2varEpi8_def (a idx b : BitVec 512) :
    permutex2varEpi8 a idx b =
      packBytes64 fun j ↦
        if hk : (byte64 idx j).toNat % 128 < 64 then
          byte64 a ⟨(byte64 idx j).toNat % 128, hk⟩
        else
          byte64 b ⟨(byte64 idx j).toNat % 128 - 64, by omega⟩ :=
  rfl

/-- Byte evaluation of `permutex2varEpi8`. -/
@[simp]
theorem byte64_permutex2varEpi8 (a idx b : BitVec 512) (j : Fin 64) :
    byte64 (permutex2varEpi8 a idx b) j =
      if hk : (byte64 idx j).toNat % 128 < 64 then
        byte64 a ⟨(byte64 idx j).toNat % 128, hk⟩
      else
        byte64 b ⟨(byte64 idx j).toNat % 128 - 64, by omega⟩ := by
  rw [permutex2varEpi8_def, byte64_packBytes64]

/-! ### IFMA Reciprocal Constants and `fig:mathcheck` -/

/-- The eight precomputed 52-bit reciprocal constants `⌊2 ^ 52 / 10 ^ (8 - i)⌋` (`i = 0, ..., 7`)
used in `to_string_8digits`. -/
def ifmaRecipConst : Fin 8 → UInt64 :=
  ![45035996, 450359962, 4503599627, 45035996273,
    450359962737, 4503599627370, 45035996273704, 450359962737049]

/-- Definitional expansion of `DecimalFormatting.ifmaRecipConst`. -/
theorem ifmaRecipConst_def :
    ifmaRecipConst =
      ![45035996, 450359962, 4503599627, 45035996273,
        450359962737, 4503599627370, 45035996273704, 450359962737049] :=
  rfl

/-- The 512-bit AVX-512 constant vector packing `ifmaRecipConst` across lanes `0..7`. -/
def ifmaRecipVec : BitVec 512 :=
  packLanes64 ifmaRecipConst

/-- Definitional expansion of `DecimalFormatting.ifmaRecipVec`. -/
theorem ifmaRecipVec_def : ifmaRecipVec = packLanes64 ifmaRecipConst :=
  rfl

/-- Lane `i` of `ifmaRecipVec` equals `ifmaRecipConst i`. -/
@[simp]
theorem lane64_ifmaRecipVec (i : Fin 8) : lane64 ifmaRecipVec i = ifmaRecipConst i := by
  rw [ifmaRecipVec_def, lane64_packLanes64]

/-- Each entry of `ifmaRecipConst` equals `2 ^ 52 / 10 ^ (8 - i.val)`. -/
theorem toNat_ifmaRecipConst (i : Fin 8) :
    (ifmaRecipConst i).toNat = 2 ^ 52 / 10 ^ (8 - i.val) := by
  rw [ifmaRecipConst_def]
  fin_cases i <;> norm_num

/-- Every entry of `ifmaRecipConst` fits strictly below `2 ^ 52`. -/
theorem toNat_ifmaRecipConst_lt (i : Fin 8) :
    (ifmaRecipConst i).toNat < 2 ^ 52 := by
  rw [toNat_ifmaRecipConst]
  have hten : 1 < 10 ^ (8 - i.val) :=
    Nat.one_lt_pow (by omega) (by decide)
  exact Nat.div_lt_self (by norm_num) hten

/-- Verification matching `fig:mathcheck`: for every `1 ≤ k ≤ 8`, the floor reciprocal
`2 ^ 52 / 10 ^ k` satisfies `(10 ^ 8 - 1) * 2 ^ 52 ≤ (2 ^ 52 / 10 ^ k) * 10 ^ k * 10 ^ 8`. -/
theorem ifmaRecip_fig_mathcheck :
    ∀ k : ℕ, 1 ≤ k → k ≤ 8 →
      (10 ^ 8 - 1) * 2 ^ 52 ≤ (2 ^ 52 / 10 ^ k) * 10 ^ k * 10 ^ 8 := by
  intro k hk1 hk8
  interval_cases k <;> norm_num

/-- Exactness of the IFMA reciprocal formula for every lane `i : Fin 8` and `n < 10 ^ 8`:
the `(7 - i)`-th decimal digit `(n / 10 ^ (7 - i.val)) % 10` equals
`((c * n + c) % 2 ^ 52 * 10) / 2 ^ 52` where `c = (ifmaRecipConst i).toNat`. -/
theorem ifmaRecip_digit_exact (i : Fin 8) {n : ℕ} (hn : n < 10 ^ 8) :
    (n / 10 ^ (7 - i.val)) % 10 =
      ((ifmaRecipConst i).toNat * n + (ifmaRecipConst i).toNat) % 2 ^ 52 * 10 / 2 ^ 52 := by
  set k : ℕ := 8 - i.val
  have hk1 : 1 ≤ k := by omega
  have hk8 : k ≤ 8 := by omega
  have hlo : (10 ^ 8 - 1) * 2 ^ 52 ≤ (ifmaRecipConst i).toNat * 10 ^ k * (10 ^ 8 - 1 + 1) := by
    rw [toNat_ifmaRecipConst, Nat.sub_add_cancel (by norm_num : 1 ≤ 10 ^ 8)]
    exact ifmaRecip_fig_mathcheck k hk1 hk8
  have hhi : (ifmaRecipConst i).toNat * 10 ^ k < 2 ^ 52 := by
    dsimp [k]
    fin_cases i <;> norm_num [ifmaRecipConst_def]
  have hmain := Nat.mod_div_pow_eq_mul_mod_div_of_mul_le (d := 10) (k := k) (N := 10 ^ 8 - 1)
    (c := (ifmaRecipConst i).toNat) (m := 2 ^ 52) (by decide) hk1 hlo hhi n
    (Nat.le_sub_one_of_lt hn)
  simpa [k, show 8 - i.val - 1 = 7 - i.val by omega] using hmain

/-! ### 8-Digit, 16-Digit, and 8-Digit-Subpath SIMD Kernels -/

/-- Computes all eight ASCII decimal digits of an 8-digit integer `n < 10 ^ 8` in parallel across
the eight 64-bit lanes of a 512-bit register (`to_string_8digits`). -/
def toString8Digits (n : UInt64) : BitVec 512 :=
  let vn := set1Epi64 n
  let low := vpmadd52lo ifmaRecipVec vn ifmaRecipVec
  vpmadd52hi (set1Epi64 48) (set1Epi64 10) low

/-- Definitional expansion of `DecimalFormatting.toString8Digits`. -/
theorem toString8Digits_def (n : UInt64) :
    toString8Digits n =
      let vn := set1Epi64 n
      let low := vpmadd52lo ifmaRecipVec vn ifmaRecipVec
      vpmadd52hi (set1Epi64 48) (set1Epi64 10) low :=
  rfl

/-- Lane `i` of `toString8Digits (UInt64.ofNat n)` for `n < 10 ^ 8` holds `48 + digit`,
handling any bit-52 carry in `low` dropped by `% 2 ^ 52` in `vpmadd52hi`. -/
theorem lane64_toString8Digits {n : ℕ} (hn : n < 10 ^ 8) (i : Fin 8) :
    (lane64 (toString8Digits (UInt64.ofNat n)) i).toNat = 48 + (n / 10 ^ (7 - i.val)) % 10 := by
  set c : ℕ := (ifmaRecipConst i).toNat
  have hc52 : c < 2 ^ 52 := toNat_ifmaRecipConst_lt i
  have hn_nat : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (lt_trans hn (by norm_num))
  have hc_mod : c % 2 ^ 52 = c := Nat.mod_eq_of_lt hc52
  have hn_mod : n % 2 ^ 52 = n := Nat.mod_eq_of_lt (lt_trans hn (by norm_num))
  let low := vpmadd52lo ifmaRecipVec (set1Epi64 (UInt64.ofNat n)) ifmaRecipVec
  have hlow_sum_lt : c + (n * c) % 2 ^ 52 < 2 ^ 64 := by
    have hrem : (n * c) % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    have h53 : (2 ^ 52 : ℕ) + 2 ^ 52 < 2 ^ 64 := by norm_num
    omega
  have hlow_nat : (lane64 low i).toNat = c + (n * c) % 2 ^ 52 := by
    simp only [low, lane64_vpmadd52lo, lane64_ifmaRecipVec, lane64_set1Epi64, hn_nat]
    change (UInt64.ofNat (c + n % 2 ^ 52 * (c % 2 ^ 52) % 2 ^ 52)).toNat = _
    rw [hn_mod, hc_mod]
    exact UInt64.toNat_ofNat_of_lt' hlow_sum_lt
  have hlow_mod52 : (lane64 low i).toNat % 2 ^ 52 = (c * n + c) % 2 ^ 52 := by
    rw [hlow_nat, Nat.add_mod_mod, Nat.mul_comm n, Nat.add_comm]
  have hdigit := ifmaRecip_digit_exact i hn
  have hres_lt : (48 : ℕ) + (10 * ((lane64 low i).toNat % 2 ^ 52)) / 2 ^ 52 < 2 ^ 64 := by
    rw [Nat.mul_comm 10, hlow_mod52, ← hdigit]
    have hd10 : (n / 10 ^ (7 - i.val)) % 10 < 10 := Nat.mod_lt _ (by decide)
    have h58 : (58 : ℕ) < 2 ^ 64 := by norm_num
    omega
  rw [toString8Digits_def]
  dsimp only
  change (lane64 (vpmadd52hi (set1Epi64 48) (set1Epi64 10) low) i).toNat = _
  rw [lane64_vpmadd52hi, lane64_set1Epi64, lane64_set1Epi64]
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h10 : (10 : UInt64).toNat = 10 := rfl
  have h10_mod : (10 : ℕ) % 2 ^ 52 = 10 := by norm_num
  rw [h48, h10, h10_mod, UInt64.toNat_ofNat_of_lt' hres_lt, Nat.mul_comm 10, hlow_mod52, ← hdigit]

/-- Byte `8 * i` (byte `0` of lane `i`) of `toString8Digits (UInt64.ofNat n)` for `n < 10 ^ 8`
equals `asciiDigitByte ((n / 10 ^ (7 - i.val)) % 10)`. -/
theorem byte64_toString8Digits_zero_lane {n : ℕ} (hn : n < 10 ^ 8) (i : Fin 8)
    (h : 8 * i.val < 64 := by omega) :
    byte64 (toString8Digits (UInt64.ofNat n)) ⟨8 * i.val, h⟩ =
      asciiDigitByte ((n / 10 ^ (7 - i.val)) % 10) := by
  rw [byte64_mul_eight, ← UInt8.ofNat_uInt64ToNat, lane64_toString8Digits hn i, asciiDigitByte_def]

/-- Byte permutation control mask `Π` gathering byte `0` of each 64-bit lane from the high
8-digit register (`0, 8, ..., 56`) followed by the low 8-digit register (`64, 72, ..., 120`). -/
def ifmaPermCtrl : BitVec 512 :=
  packBytes64 fun j ↦ if j.val < 16 then UInt8.ofNat (8 * j.val) else 0

/-- Definitional expansion of `DecimalFormatting.ifmaPermCtrl`. -/
theorem ifmaPermCtrl_def :
    ifmaPermCtrl = packBytes64 fun j ↦ if j.val < 16 then UInt8.ofNat (8 * j.val) else 0 :=
  rfl

/-- Byte evaluation of `ifmaPermCtrl`. -/
@[simp]
theorem byte64_ifmaPermCtrl (j : Fin 64) :
    byte64 ifmaPermCtrl j = if j.val < 16 then UInt8.ofNat (8 * j.val) else 0 := by
  rw [ifmaPermCtrl_def, byte64_packBytes64]

/-- 16-digit AVX-512 IFMA kernel (`to_string_avx512ifma`): splits `n` at `10 ^ 8`, converts both
8-digit chunks with `toString8Digits`, gathers their 16 ASCII bytes via `permutex2varEpi8`, and
casts the low 128 bits. -/
def toStringAvx512Ifma (n : UInt64) : BitVec 128 :=
  let nHi := n / UInt64.ofNat (10 ^ 8)
  let nLo := n % UInt64.ofNat (10 ^ 8)
  let hiDigits := toString8Digits nHi
  let loDigits := toString8Digits nLo
  cast128 (permutex2varEpi8 hiDigits ifmaPermCtrl loDigits)

/-- Definitional expansion of `DecimalFormatting.toStringAvx512Ifma`. -/
theorem toStringAvx512Ifma_def (n : UInt64) :
    toStringAvx512Ifma n =
      let nHi := n / UInt64.ofNat (10 ^ 8)
      let nLo := n % UInt64.ofNat (10 ^ 8)
      let hiDigits := toString8Digits nHi
      let loDigits := toString8Digits nLo
      cast128 (permutex2varEpi8 hiDigits ifmaPermCtrl loDigits) :=
  rfl

private theorem uint64_div_mod_ten_pow_eight {n : ℕ} (hn : n < 2 ^ 64) :
    UInt64.ofNat n / UInt64.ofNat (10 ^ 8) = UInt64.ofNat (n / 10 ^ 8) ∧
      UInt64.ofNat n % UInt64.ofNat (10 ^ 8) = UInt64.ofNat (n % 10 ^ 8) := by
  have hn_nat : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' hn
  have h10e8 : (UInt64.ofNat (10 ^ 8)).toNat = 10 ^ 8 :=
    UInt64.toNat_ofNat_of_lt' (by norm_num)
  refine ⟨UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_⟩
  · rw [UInt64.toNat_div, hn_nat, h10e8, UInt64.toNat_ofNat_of_lt']
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hn
  · rw [UInt64.toNat_mod, hn_nat, h10e8, UInt64.toNat_ofNat_of_lt']
    exact lt_trans (Nat.mod_lt _ (by decide)) (by norm_num)

/-- For `n < 10 ^ 16` and `j : Fin 16`, byte `j` of `toStringAvx512Ifma (UInt64.ofNat n)` equals
`asciiDigitByte ((n / 10 ^ (15 - j.val)) % 10)`. -/
theorem byte16_toStringAvx512Ifma {n : ℕ} (hn : n < 10 ^ 16) (j : Fin 16) :
    byte16 (toStringAvx512Ifma (UInt64.ofNat n)) j =
      asciiDigitByte ((n / 10 ^ (15 - j.val)) % 10) := by
  obtain ⟨hhi_eq, hlo_eq⟩ := uint64_div_mod_ten_pow_eight (lt_trans hn (by norm_num))
  have hhi_lt : n / 10 ^ 8 < 10 ^ 8 := (div_pow_eight_bounds_of_lt_pow_sixteen hn).1
  have hlo_lt : n % 10 ^ 8 < 10 ^ 8 := (div_pow_eight_bounds_of_lt_pow_sixteen hn).2
  have hj16 : j.val < 16 := j.isLt
  have hctrl_val :
      (byte64 ifmaPermCtrl ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩).toNat % 128 = 8 * j.val := by
    simp only [byte64_ifmaPermCtrl, hj16, ↓reduceIte, UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [toStringAvx512Ifma_def]
  dsimp only
  rw [hhi_eq, hlo_eq, byte16_cast128, byte64_permutex2varEpi8]
  split_ifs with hbranch
  · rw [hctrl_val] at hbranch
    let i : Fin 8 := ⟨j.val, by omega⟩
    have hidx :
        (⟨(byte64 ifmaPermCtrl ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩).toNat % 128, by
          omega⟩ : Fin 64) = ⟨8 * i.val, by omega⟩ :=
      Fin.ext hctrl_val
    rw [hidx, byte64_toString8Digits_zero_lane hhi_lt i]
    have hpow : 10 ^ (15 - j.val) = 10 ^ 8 * 10 ^ (7 - i.val) := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [i]
      omega
    rw [hpow, Nat.div_div_eq_div_mul]
  · rw [hctrl_val] at hbranch
    let i : Fin 8 := ⟨j.val - 8, by omega⟩
    have hidx :
        (⟨(byte64 ifmaPermCtrl ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩).toNat % 128 - 64, by
          omega⟩ : Fin 64) = ⟨8 * i.val, by omega⟩ := by
      apply Fin.ext
      change (byte64 ifmaPermCtrl ⟨j.val, _⟩).toNat % 128 - 64 = 8 * i.val
      rw [hctrl_val]
      dsimp [i]
      omega
    rw [hidx, byte64_toString8Digits_zero_lane hlo_lt i]
    have hexp : 7 - i.val = 15 - j.val := by dsimp [i]; omega
    have hpow8 : 10 ^ 8 = 10 ^ (15 - j.val) * (10 * 10 ^ (7 - (15 - j.val))) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1
      omega
    rw [hexp]
    conv_lhs => rw [hpow8, Nat.mod_mul_right_div_self]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _)]

/-- For `n < 10 ^ 16`, converting all 16 bytes of `toStringAvx512Ifma (UInt64.ofNat n)` to `Char`
yields `zeroPaddedDigits 16 n`. -/
theorem chars_toStringAvx512Ifma {n : ℕ} (hn : n < 10 ^ 16) :
    (List.ofFn fun j : Fin 16 ↦ (byte16 (toStringAvx512Ifma (UInt64.ofNat n)) j).toChar) =
      zeroPaddedDigits 16 n := by
  have hfn :
      (List.ofFn fun j : Fin 16 ↦ (byte16 (toStringAvx512Ifma (UInt64.ofNat n)) j).toChar) =
        List.ofFn fun j : Fin 16 ↦ (asciiDigitByte ((n / 10 ^ (15 - j.val)) % 10)).toChar :=
    congrArg List.ofFn (funext fun j ↦ by rw [byte16_toStringAvx512Ifma hn j])
  rw [hfn]
  exact ofFn_digitChar_eq_zeroPaddedDigits (by decide) hn

/-- Byte permutation control mask for the 8-digit (`< 10 ^ 8`) subpath, gathering byte `0` of
lanes `0..7` (`0, 8, ..., 56`) into the low 64 bits. -/
def ifmaPermCtrl8 : BitVec 512 :=
  packBytes64 fun j ↦ if j.val < 8 then UInt8.ofNat (8 * j.val) else 0

/-- Definitional expansion of `DecimalFormatting.ifmaPermCtrl8`. -/
theorem ifmaPermCtrl8_def :
    ifmaPermCtrl8 = packBytes64 fun j ↦ if j.val < 8 then UInt8.ofNat (8 * j.val) else 0 :=
  rfl

/-- Byte evaluation of `ifmaPermCtrl8`. -/
@[simp]
theorem byte64_ifmaPermCtrl8 (j : Fin 64) :
    byte64 ifmaPermCtrl8 j = if j.val < 8 then UInt8.ofNat (8 * j.val) else 0 := by
  rw [ifmaPermCtrl8_def, byte64_packBytes64]

/-- 8-digit AVX-512 IFMA subpath kernel for inputs `< 10 ^ 8`: converts `n` with a single
`toString8Digits` call, packs bytes `0, 8, ..., 56` into the low 8 bytes via `permutex2varEpi8`,
and casts to 64 bits. -/
def toStringAvx512Ifma8 (n : UInt64) : BitVec 64 :=
  let digits := toString8Digits n
  cast64 (permutex2varEpi8 digits ifmaPermCtrl8 digits)

/-- Definitional expansion of `DecimalFormatting.toStringAvx512Ifma8`. -/
theorem toStringAvx512Ifma8_def (n : UInt64) :
    toStringAvx512Ifma8 n =
      let digits := toString8Digits n
      cast64 (permutex2varEpi8 digits ifmaPermCtrl8 digits) :=
  rfl

/-- For `n < 10 ^ 8` and `j : Fin 8`, byte `j` of `toStringAvx512Ifma8 (UInt64.ofNat n)` equals
`asciiDigitByte ((n / 10 ^ (7 - j.val)) % 10)`. -/
theorem byte8_toStringAvx512Ifma8 {n : ℕ} (hn : n < 10 ^ 8) (j : Fin 8) :
    byte8 (toStringAvx512Ifma8 (UInt64.ofNat n)) j =
      asciiDigitByte ((n / 10 ^ (7 - j.val)) % 10) := by
  have hj8 : j.val < 8 := j.isLt
  have hctrl_val :
      (byte64 ifmaPermCtrl8 ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩).toNat % 128 = 8 * j.val := by
    simp only [byte64_ifmaPermCtrl8, hj8, ↓reduceIte, UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [toStringAvx512Ifma8_def]
  dsimp only
  rw [byte8_cast64, byte64_permutex2varEpi8]
  split_ifs with hlt
  · have hidx :
        (⟨(byte64 ifmaPermCtrl8 ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩).toNat % 128, hlt⟩ :
          Fin 64) = ⟨8 * j.val, by omega⟩ :=
      Fin.ext hctrl_val
    rw [hidx, byte64_toString8Digits_zero_lane hn j]
  · exfalso; rw [hctrl_val] at hlt; omega

/-- For `n < 10 ^ 8`, converting all 8 bytes of `toStringAvx512Ifma8 (UInt64.ofNat n)` to `Char`
yields `zeroPaddedDigits 8 n`. -/
theorem chars_toStringAvx512Ifma8 {n : ℕ} (hn : n < 10 ^ 8) :
    (List.ofFn fun j : Fin 8 ↦ (byte8 (toStringAvx512Ifma8 (UInt64.ofNat n)) j).toChar) =
      zeroPaddedDigits 8 n := by
  have hfn :
      (List.ofFn fun j : Fin 8 ↦ (byte8 (toStringAvx512Ifma8 (UInt64.ofNat n)) j).toChar) =
        List.ofFn fun j : Fin 8 ↦ (asciiDigitByte ((n / 10 ^ (7 - j.val)) % 10)).toChar :=
    congrArg List.ofFn (funext fun j ↦ by rw [byte8_toStringAvx512Ifma8 hn j])
  rw [hfn]
  exact ofFn_digitChar_eq_zeroPaddedDigits (by decide) hn

/-! ### 64-Bit Multiplicative Division Splitting -/

/-- Equivalence between the `n / 10 ^ 8` and `n % 10 ^ 8` chunk split in `toStringAvx512Ifma`
and the compiler's `⌈2 ^ 90 / 10 ^ 8⌉` multiply-shift quotient
`q = (12379400392853802749 * n) / 2 ^ 90` and multiply-subtract remainder `r = n - q * 10 ^ 8`
for all `n < 2 ^ 64`. -/
theorem toStringAvx512Ifma_split_eq_mulShift {n : ℕ} (hn : n < 2 ^ 64) :
    let q := (12379400392853802749 * n) / 2 ^ 90
    let r := n - q * 10 ^ 8
    toStringAvx512Ifma (UInt64.ofNat n) =
      cast128
        (permutex2varEpi8 (toString8Digits (UInt64.ofNat q)) ifmaPermCtrl
          (toString8Digits (UInt64.ofNat r))) := by
  obtain ⟨hdiv, hmod⟩ := uint64_div_mod_ten_pow_eight hn
  have hq : n / 10 ^ 8 = (12379400392853802749 * n) / 2 ^ 90 :=
    Nat.div_ten_pow_eight_eq_mul_div_two_pow_ninety n hn
  have hr : n % 10 ^ 8 = n - ((12379400392853802749 * n) / 2 ^ 90) * 10 ^ 8 := by
    rw [← hq, Nat.mod_def, Nat.mul_comm (10 ^ 8)]
  rw [toStringAvx512Ifma_def]
  dsimp only
  rw [hdiv, hmod, hq, hr]

/-- `UInt64` form of `toStringAvx512Ifma_split_eq_mulShift`: replacing `x / 10 ^ 8` and
`x % 10 ^ 8` with `q = UInt64.ofNat ((12379400392853802749 * x.toNat) / 2 ^ 90)` and
`r = x - q * UInt64.ofNat (10 ^ 8)` produces the identical 128-bit result. -/
theorem toStringAvx512Ifma_eq_mulShift (x : UInt64) :
    let q : UInt64 := UInt64.ofNat ((12379400392853802749 * x.toNat) / 2 ^ 90)
    let r : UInt64 := x - q * UInt64.ofNat (10 ^ 8)
    toStringAvx512Ifma x =
      cast128 (permutex2varEpi8 (toString8Digits q) ifmaPermCtrl (toString8Digits r)) := by
  have hx : x.toNat < 2 ^ 64 := x.toNat_lt
  have hnat := toStringAvx512Ifma_split_eq_mulShift hx
  dsimp only at hnat ⊢
  rw [UInt64.ofNat_toNat] at hnat
  rw [hnat]
  set qn : ℕ := (12379400392853802749 * x.toNat) / 2 ^ 90
  have hq_eq : qn = x.toNat / 10 ^ 8 :=
    (Nat.div_ten_pow_eight_eq_mul_div_two_pow_ninety x.toNat hx).symm
  have hq_nat : (UInt64.ofNat qn).toNat = qn := by
    rw [hq_eq]; exact UInt64.toNat_ofNat_of_lt' (lt_of_le_of_lt (Nat.div_le_self _ _) hx)
  have hprod_le : qn * 10 ^ 8 ≤ x.toNat := by
    rw [hq_eq, Nat.mul_comm]; exact Nat.mul_div_le x.toNat (10 ^ 8)
  have hprod_lt : qn * 10 ^ 8 < 2 ^ 64 := lt_of_le_of_lt hprod_le hx
  have hr_eq :
      x - UInt64.ofNat qn * UInt64.ofNat (10 ^ 8) = UInt64.ofNat (x.toNat - qn * 10 ^ 8) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub, UInt64.toNat_mul, hq_nat,
      UInt64.toNat_ofNat_of_lt' (by norm_num : 10 ^ 8 < 2 ^ 64),
      Nat.mod_eq_of_lt hprod_lt, UInt64.toNat_ofNat_of_lt' (lt_of_le_of_lt (Nat.sub_le _ _) hx)]
    rw [show 2 ^ 64 - qn * 10 ^ 8 + x.toNat = 2 ^ 64 + (x.toNat - qn * 10 ^ 8) by omega,
      Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hx)
  rw [hr_eq]

end DecimalFormatting

namespace Nat

/-- Compiler constant-division identity for dividing a 64-bit unsigned integer by `10 ^ 4`
using `⌈2 ^ 75 / 10 ^ 4⌉ = 3777893186295716171`: for every `n < 2 ^ 64`,
`n / 10 ^ 4 = (3777893186295716171 * n) / 2 ^ 75`. -/
theorem div_ten_pow_four_eq_mul_div_two_pow_75 :
    ∀ n < 2 ^ 64, n / 10 ^ 4 = (3777893186295716171 * n) / 2 ^ 75 := by
  intro n hn
  exact Nat.div_eq_mul_div_of_mul_lt (d := 10 ^ 4) (N := 2 ^ 64 - 1)
    (c := 3777893186295716171) (m := 2 ^ 75)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    n (Nat.le_sub_one_of_lt hn)

/-- Compiler constant-division identity for dividing a 64-bit unsigned integer by `10 ^ 16`
using `⌈2 ^ 115 / 10 ^ 16⌉ = 4153837486827862103`: for every `n < 2 ^ 64`,
`n / 10 ^ 16 = (4153837486827862103 * n) / 2 ^ 115`. -/
theorem div_ten_pow_sixteen_eq_mul_div_two_pow_115 :
    ∀ n < 2 ^ 64, n / 10 ^ 16 = (4153837486827862103 * n) / 2 ^ 115 := by
  intro n hn
  exact Nat.div_eq_mul_div_of_mul_lt (d := 10 ^ 16) (N := 2 ^ 64 - 1)
    (c := 4153837486827862103) (m := 2 ^ 115)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    n (Nat.le_sub_one_of_lt hn)

end Nat

end Papers.arxiv_2604_26019
