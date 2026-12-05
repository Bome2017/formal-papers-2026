module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyrylo Riabov, Serhii Kryvyi, "Canonical
   Byte-String Encoding for Finite-Ring Cryptosystems", arXiv:2603.23364 (v2),
   https://arxiv.org/abs/2603.23364. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23364.Stream
public import Mathlib.Data.ZMod.Defs

/-!
# Finite-Ring Residue Interface, Instantiations, Rate Evaluation, and Joint Witnesses

This module formalizes the word-width-parametric `ZMod m` residue-stream interface, ceiling-
logarithm prefix width and monotonicity properties, concrete `64`-, `128`-, and `256`-bit
instantiations and smoke theorems, Section 5 (`w = 64`) numerical header-width and payload-rate
evaluations, decoder/validator error-branch characterizations, component-wise worked example
decomposition, and unconditional non-degenerate joint witnesses.

## Main declarations

* `encodeZMod`, `encodeZMod_def`, `decodeZMod`, `decodeZMod_def`, `length_encodeZMod`,
  `decodeZMod_encodeZMod_append`, `decodeZMod_encodeZMod`, `encodeZMod_injective`: canonical
  base-`m`-len wire encoder and suffix-tolerant decoder over finite rings `ZMod m` at word width
  `w`.
* `ceil_logb_pow_eq_prefixWidth`, `ceil_logb_u64_eq_prefixWidth`, `prefixWidth_antitoneOn`,
  `asymptoticRate_strictAntiOn`: ceiling-logarithm header width
  `Nat.ceil (Real.logb m (2 ^ w)) = prefixWidth w m`, its `w = 64` specialization, and antitone
  behavior of header width and asymptotic payload rate.
* `supportedModulus_25`, `supportedModulus_50`, `supportedModulus_257`, `prefixWidth_25`,
  `prefixWidth_50`, `prefixWidth_257`, `header_digits_intervals`: Section 5 (`w = 64`) supported
  moduli, prefix widths, and seven-interval step-function header cost `2 * prefixWidth 64 m` on
  `25 ≤ m ≤ 257`.
* `asymptoticRate_25_bounds`, `asymptoticRate_25_approx`, `asymptoticRate_50_bounds`,
  `asymptoticRate_50_approx`, `asymptoticRate_257_bounds`, `asymptoticRate_257_approx`: verified
  numerical bounds on `Real.logb m 256` at `m ∈ {25, 50, 257}`.
* `hiBytes`, `encode_hi_50`, `decode_hi_50`, `worked_example_hi_50`: Section 5 (`w = 64`) worked
  example for `"Hi"` (`[72, 105]`) at `m = 50` and its component-wise decomposition.
* `maxSupportedModulus_64_eq`, `isSupportedModulus_64_max`, `not_isSupportedModulus_64_succ_max`,
  `maxSupportedModulus_128_eq`, `isSupportedModulus_128_max`,
  `not_isSupportedModulus_128_succ_max`, `maxSupportedModulus_256_eq`,
  `isSupportedModulus_256_max`, `not_isSupportedModulus_256_succ_max`, `supportedModulus_128_50`,
  `supportedModulus_256_50`, `supportedModulus_128_257`, `supportedModulus_256_257`,
  `prefixWidth_128_257`, `prefixWidth_256_257`, `hiBytes128`, `hiBytes256`, `smoke_roundtrip_64`,
  `smoke_roundtrip_128`, `smoke_roundtrip_256`: concrete `64`-, `128`-, and `256`-bit
  instantiations, sharp modulus bounds, and smoke roundtrip theorems across `Fin m` and `ZMod m`.
* `encodeRaw_of_not_supported`, `decodeRaw_of_not_supported`, `decode_unexpectedEof_example`,
  `decode_invalidLengthPrefix_nil`: explicit error characterizations for unsupported moduli,
  truncated payload streams, and empty streams.
* `baseMLen_joint_witness`, `baseMLen_joint_witness_128_256`: unconditional non-degenerate joint
  witnesses inhabiting all core codec invariants simultaneously at `w = 64` and across
  `w ∈ {128, 256}`.

## Source correspondence

* `article.tex` (`arXiv:2603.23364v2`):
  * Title, Abstract, `\label{sec:intro}`, `\label{sec:conclusion}` — `encodeZMod`, `decodeZMod`,
    `decodeZMod_encodeZMod_append`, `decodeZMod_encodeZMod`, `encodeZMod_injective`.
  * `\label{def:supported-modulus}`, `\label{subsec:assumptions}` — `maxSupportedModulus_64_eq`,
    `isSupportedModulus_64_max`, `not_isSupportedModulus_64_succ_max`,
    `maxSupportedModulus_128_eq`, `isSupportedModulus_128_max`,
    `not_isSupportedModulus_128_succ_max`, `maxSupportedModulus_256_eq`,
    `isSupportedModulus_256_max`, `not_isSupportedModulus_256_succ_max`,
    `encodeRaw_of_not_supported`, `decodeRaw_of_not_supported`, `decode_unexpectedEof_example`,
    `decode_invalidLengthPrefix_nil`.
  * `\label{subsec:boundary}` — concrete `64`-, `128`-, and `256`-bit instantiations and
    smoke roundtrip theorems `supportedModulus_128_50`, `supportedModulus_256_50`,
    `supportedModulus_128_257`, `supportedModulus_256_257`, `prefixWidth_128_257`,
    `prefixWidth_256_257`, `hiBytes128`, `hiBytes256`, `smoke_roundtrip_64`,
    `smoke_roundtrip_128`, `smoke_roundtrip_256`.
  * `\label{lst:lstlisting}` — `hiBytes`, `encode_hi_50`, `decode_hi_50`, `worked_example_hi_50`.
  * `\label{thm:stream-roundtrip}`, `\label{thm:k-minimal}`, `\label{prop:state-window}` —
    `baseMLen_joint_witness`, `baseMLen_joint_witness_128_256`.
  * `\label{subsec:expansion}`, `\label{fig:expansion-curves}`, `\label{tab:expansion}` —
    `ceil_logb_pow_eq_prefixWidth`, `ceil_logb_u64_eq_prefixWidth`, `prefixWidth_antitoneOn`,
    `asymptoticRate_strictAntiOn`, `supportedModulus_25`, `supportedModulus_50`,
    `supportedModulus_257`, `prefixWidth_25`, `prefixWidth_50`, `prefixWidth_257`,
    `header_digits_intervals`, `asymptoticRate_25_bounds`, `asymptoticRate_25_approx`,
    `asymptoticRate_50_bounds`, `asymptoticRate_50_approx`, `asymptoticRate_257_bounds`,
    `asymptoticRate_257_approx`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23364

/-! ### Finite-Ring Residue Stream Interface (`ZMod m`) -/

/-- Canonical base-`m`-len wire encoder at word width `w` targeting finite-ring residue streams
`List (ZMod m)`. -/
@[expose] def encodeZMod (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    List (ZMod m) :=
  have : NeZero m := ⟨hm.pos.ne'⟩
  (encode w m hm bytes).map fun d ↦ (d.val : ZMod m)

/-- Definitional expansion of `encodeZMod`. -/
theorem encodeZMod_def (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    encodeZMod w m hm bytes =
      have : NeZero m := ⟨hm.pos.ne'⟩
      (encode w m hm bytes).map fun d ↦ (d.val : ZMod m) :=
  rfl

/-- Canonical base-`m`-len wire decoder at word width `w` from finite-ring residue streams
`List (ZMod m)`. -/
@[expose] def decodeZMod (w m : ℕ) (hm : IsSupportedModulus w m) (digits : List (ZMod m)) :
    Except CodecError (ByteString w) :=
  have : NeZero m := ⟨hm.pos.ne'⟩
  decode w m hm (digits.map fun z ↦ ⟨ZMod.val z, ZMod.val_lt z⟩)

/-- Definitional expansion of `decodeZMod`. -/
theorem decodeZMod_def (w m : ℕ) (hm : IsSupportedModulus w m) (digits : List (ZMod m)) :
    decodeZMod w m hm digits =
      have : NeZero m := ⟨hm.pos.ne'⟩
      decode w m hm (digits.map fun z ↦ ⟨ZMod.val z, ZMod.val_lt z⟩) :=
  rfl

/-- `encodeZMod` emits the same number of digits as `encode`. -/
@[simp]
theorem length_encodeZMod (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    (encodeZMod w m hm bytes).length = (encode w m hm bytes).length := by
  simp [encodeZMod_def]

/-- Suffix-tolerant stream roundtrip over `ZMod m` at word width `w`: decoding
`encodeZMod w m hm bytes ++ suffix` recovers `Except.ok bytes` for any trailing residue list
`suffix : List (ZMod m)`. -/
theorem decodeZMod_encodeZMod_append (w m : ℕ) (hm : IsSupportedModulus w m)
    (bytes : ByteString w) (suffix : List (ZMod m)) :
    decodeZMod w m hm (encodeZMod w m hm bytes ++ suffix) = Except.ok bytes := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  have hMap :
      ((encodeZMod w m hm bytes ++ suffix).map fun z : ZMod m ↦
          (⟨ZMod.val z, ZMod.val_lt z⟩ : Fin m)) =
        encode w m hm bytes ++
          suffix.map fun z : ZMod m ↦ (⟨ZMod.val z, ZMod.val_lt z⟩ : Fin m) := by
    rw [List.map_append, encodeZMod_def, List.map_map]
    congr 1
    have hId :
        ((fun z : ZMod m ↦ (⟨ZMod.val z, ZMod.val_lt z⟩ : Fin m)) ∘
          fun d : Fin m ↦ (d.val : ZMod m)) = id := by
      funext d
      ext
      exact ZMod.val_natCast_of_lt d.isLt
    rw [hId, List.map_id]
  change
    decode w m hm
        ((encodeZMod w m hm bytes ++ suffix).map fun z : ZMod m ↦
          (⟨ZMod.val z, ZMod.val_lt z⟩ : Fin m)) =
      Except.ok bytes
  rw [hMap]
  exact decode_encode_append w m hm bytes _

/-- Exact stream roundtrip over `ZMod m` at word width `w`:
`decodeZMod w m hm (encodeZMod w m hm bytes) = Except.ok bytes`. -/
theorem decodeZMod_encodeZMod (w m : ℕ) (hm : IsSupportedModulus w m) (bytes : ByteString w) :
    decodeZMod w m hm (encodeZMod w m hm bytes) = Except.ok bytes := by
  rw [← List.append_nil (encodeZMod w m hm bytes)]
  exact decodeZMod_encodeZMod_append w m hm bytes []

/-- Injectivity of `encodeZMod w m hm` for every word width `w` and supported modulus `m`. -/
theorem encodeZMod_injective (w m : ℕ) (hm : IsSupportedModulus w m) :
    Function.Injective (encodeZMod w m hm) := by
  intro b₁ b₂ hEnc
  have hDec :
      decodeZMod w m hm (encodeZMod w m hm b₁) =
        decodeZMod w m hm (encodeZMod w m hm b₂) :=
    congrArg (decodeZMod w m hm) hEnc
  rw [decodeZMod_encodeZMod w m hm b₁, decodeZMod_encodeZMod w m hm b₂] at hDec
  cases hDec
  rfl

/-! ### Ceiling-Log Header Width and Monotonicity -/

/-- Ceiling-logarithm characterization of the fixed header width at word width `w`: for every
supported modulus `m`, `Nat.ceil (Real.logb m (2 ^ w)) = prefixWidth w m`. -/
theorem ceil_logb_pow_eq_prefixWidth (w m : ℕ) (hm : IsSupportedModulus w m) :
    Nat.ceil (Real.logb m (2 ^ w)) = prefixWidth w m := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm.one_lt
  have hkPos : 0 < prefixWidth w m := prefixWidth_pos w m hm
  have hUpper : Real.logb (m : ℝ) ((2 : ℝ) ^ w) ≤ (prefixWidth w m : ℝ) := by
    rw [Real.logb_le_iff_le_rpow hm1 (by positivity), Real.rpow_natCast]
    exact_mod_cast pow_prefixWidth_ge w m hm
  have hLtNat : m ^ (prefixWidth w m - 1) < 2 ^ w :=
    pow_lt_of_lt_prefixWidth w m hm (Nat.sub_lt hkPos (by decide))
  have hLower : ((prefixWidth w m - 1 : ℕ) : ℝ) < Real.logb (m : ℝ) ((2 : ℝ) ^ w) := by
    rw [Real.lt_logb_iff_rpow_lt hm1 (by positivity), Real.rpow_natCast]
    exact_mod_cast hLtNat
  rw [Nat.ceil_eq_iff hkPos.ne']
  exact ⟨hLower, hUpper⟩

/-- Ceiling-logarithm characterization of the fixed header width at `w = 64`: for every supported
modulus `m`, `Nat.ceil (Real.logb m (2 ^ 64)) = prefixWidth 64 m`. -/
theorem ceil_logb_u64_eq_prefixWidth (m : ℕ) (hm : IsSupportedModulus 64 m) :
    Nat.ceil (Real.logb m (2 ^ 64)) = prefixWidth 64 m :=
  ceil_logb_pow_eq_prefixWidth 64 m hm

/-- Monotonicity of the fixed header width: `prefixWidth w` is antitone on `{m : ℕ | 2 ≤ m}` for
every word width `w`. -/
theorem prefixWidth_antitoneOn (w : ℕ) : AntitoneOn (prefixWidth w) (Set.Ici 2) := by
  intro m₁ hm₁ m₂ hm₂ hm₁₂
  have hm₁_gt : 1 < m₁ := lt_of_lt_of_le (by decide) hm₁
  have hm₂_gt : 1 < m₂ := lt_of_lt_of_le (by decide) hm₂
  rw [prefixWidth_def, prefixWidth_def, Nat.clog_le_iff_le_pow hm₂_gt]
  exact le_trans (Nat.le_pow_clog hm₁_gt (2 ^ w)) (Nat.pow_le_pow_left hm₁₂ _)

/-- Monotonicity of the asymptotic payload rate: `asymptoticRate` is strictly antitone on
`(1, ∞)`. -/
theorem asymptoticRate_strictAntiOn : StrictAntiOn asymptoticRate (Set.Ioi (1 : ℝ)) := by
  intro m₁ hm₁ m₂ hm₂ hm₁₂
  have hm₁' : 1 < m₁ := hm₁
  rw [asymptoticRate_eq_eight_div hm₁', asymptoticRate_eq_eight_div hm₂]
  have hlog₁ : 0 < Real.logb 2 m₁ := Real.logb_pos (by norm_num) hm₁'
  have hlog_lt : Real.logb 2 m₁ < Real.logb 2 m₂ :=
    Real.logb_lt_logb (by norm_num) (by linarith) hm₁₂
  exact div_lt_div_of_pos_left (by norm_num) hlog₁ hlog_lt

/-! ### Section 5 (`w = 64`) Evaluation Theorems and Worked Example -/

/-- Modulus `25` is supported at `w = 64`. -/
theorem supportedModulus_25 : IsSupportedModulus 64 25 :=
  isSupportedModulus_iff_bounds.mpr (by decide)

/-- Modulus `50` is supported at `w = 64`. -/
theorem supportedModulus_50 : IsSupportedModulus 64 50 :=
  isSupportedModulus_iff_bounds.mpr (by decide)

/-- Modulus `257` is supported at `w = 64`. -/
theorem supportedModulus_257 : IsSupportedModulus 64 257 :=
  isSupportedModulus_iff_bounds.mpr (by decide)

private theorem prefixWidth_of_bounds {a b k m : ℕ}
    (ha : 2 ≤ a) (hb : b ≤ (2 ^ 64 - 1) / 256)
    (hLow : 2 ^ 64 ≤ a ^ (k + 1)) (hHigh : b ^ k < 2 ^ 64)
    (ham : a ≤ m) (hmb : m ≤ b) :
    prefixWidth 64 m = k + 1 := by
  have hm : IsSupportedModulus 64 m :=
    isSupportedModulus_iff_bounds.mpr ⟨by omega, by omega⟩
  have hle : prefixWidth 64 m ≤ k + 1 :=
    (isLeast_prefixWidth 64 m hm).2 (le_trans hLow (Nat.pow_le_pow_left ham (k + 1)))
  have hgt : k < prefixWidth 64 m := by
    by_contra! hle'
    have hpow : m ^ prefixWidth 64 m < 2 ^ 64 :=
      calc
        m ^ prefixWidth 64 m ≤ m ^ k := Nat.pow_le_pow_right hm.pos hle'
        _ ≤ b ^ k := Nat.pow_le_pow_left hmb k
        _ < 2 ^ 64 := hHigh
    exact absurd (pow_prefixWidth_ge 64 m hm) (Nat.not_le_of_gt hpow)
  omega

private theorem two_mul_prefixWidth_of_bounds {a b k m : ℕ}
    (ha : 2 ≤ a) (hb : b ≤ (2 ^ 64 - 1) / 256)
    (hLow : 2 ^ 64 ≤ a ^ (k + 1)) (hHigh : b ^ k < 2 ^ 64)
    (ham : a ≤ m) (hmb : m ≤ b) :
    2 * prefixWidth 64 m = 2 * (k + 1) := by
  rw [prefixWidth_of_bounds ha hb hLow hHigh ham hmb]

/-- Fixed-width prefix length at `w = 64` and modulus `25` is `14`. -/
theorem prefixWidth_25 : prefixWidth 64 25 = 14 :=
  prefixWidth_of_bounds (a := 25) (b := 30) (k := 13)
    (by decide) (by decide) (by decide) (by decide) le_rfl (by decide)

/-- Fixed-width prefix length at `w = 64` and modulus `50` is `12`. -/
theorem prefixWidth_50 : prefixWidth 64 50 = 12 :=
  prefixWidth_of_bounds (a := 41) (b := 56) (k := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Fixed-width prefix length at `w = 64` and modulus `257` is `8`. -/
theorem prefixWidth_257 : prefixWidth 64 257 = 8 :=
  prefixWidth_of_bounds (a := 256) (b := 257) (k := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl

/-- Piecewise-constant two-header digit cost `2 * prefixWidth 64 m` across the seven step
intervals covering `25 ≤ m ≤ 257`. -/
theorem header_digits_intervals (m : ℕ) :
    (25 ≤ m → m ≤ 30 → 2 * prefixWidth 64 m = 28) ∧
    (31 ≤ m → m ≤ 40 → 2 * prefixWidth 64 m = 26) ∧
    (41 ≤ m → m ≤ 56 → 2 * prefixWidth 64 m = 24) ∧
    (57 ≤ m → m ≤ 84 → 2 * prefixWidth 64 m = 22) ∧
    (85 ≤ m → m ≤ 138 → 2 * prefixWidth 64 m = 20) ∧
    (139 ≤ m → m ≤ 255 → 2 * prefixWidth 64 m = 18) ∧
    (256 ≤ m → m ≤ 257 → 2 * prefixWidth 64 m = 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact two_mul_prefixWidth_of_bounds (a := 25) (b := 30) (k := 13)
      (by decide) (by decide) (by decide) (by decide)
  · exact two_mul_prefixWidth_of_bounds (a := 31) (b := 40) (k := 12)
      (by decide) (by decide) (by decide) (by decide)
  · exact two_mul_prefixWidth_of_bounds (a := 41) (b := 56) (k := 11)
      (by decide) (by decide) (by decide) (by decide)
  · exact two_mul_prefixWidth_of_bounds (a := 57) (b := 84) (k := 10)
      (by decide) (by decide) (by decide) (by decide)
  · exact two_mul_prefixWidth_of_bounds (a := 85) (b := 138) (k := 9)
      (by decide) (by decide) (by decide) (by decide)
  · exact two_mul_prefixWidth_of_bounds (a := 139) (b := 255) (k := 8)
      (by decide) (by decide) (by decide) (by decide)
  · exact two_mul_prefixWidth_of_bounds (a := 256) (b := 257) (k := 7)
      (by decide) (by decide) (by decide) (by decide)

private theorem pow_split256 (a n : ℕ) :
    a ^ n = (a ^ (n / 256)) ^ 256 * a ^ (n % 256) := by
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

private theorem rat_div_lt_asymptoticRate {m p q : ℕ} (hm : 1 < m) (hq : 0 < q)
    (hpow : m ^ p < 256 ^ q) : (p : ℝ) / (q : ℝ) < asymptoticRate (m : ℝ) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hreal : ((m ^ p : ℕ) : ℝ) < ((256 ^ q : ℕ) : ℝ) := by exact_mod_cast hpow
  have hrpow_lt : ((m : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q < (256 : ℝ) ^ q := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
      ← Real.rpow_mul hm0, div_mul_cancel₀ _ hq0, Real.rpow_natCast]
    push_cast at hreal ⊢
    exact hreal
  have hbase_lt : (m : ℝ) ^ ((p : ℝ) / (q : ℝ)) < (256 : ℝ) :=
    lt_of_pow_lt_pow_left₀ q (by positivity) hrpow_lt
  rw [asymptoticRate_def, Real.lt_logb_iff_rpow_lt hm1 (by norm_num)]
  exact hbase_lt

private theorem asymptoticRate_lt_rat_div {m p q : ℕ} (hm : 1 < m) (hq : 0 < q)
    (hpow : 256 ^ q < m ^ p) : asymptoticRate (m : ℝ) < (p : ℝ) / (q : ℝ) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hreal : ((256 ^ q : ℕ) : ℝ) < ((m ^ p : ℕ) : ℝ) := by exact_mod_cast hpow
  have hrpow_lt : (256 : ℝ) ^ q < ((m : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
      ← Real.rpow_mul hm0, div_mul_cancel₀ _ hq0, Real.rpow_natCast]
    push_cast at hreal ⊢
    exact hreal
  have hbase_lt : (256 : ℝ) < (m : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
    lt_of_pow_lt_pow_left₀ q (by positivity) hrpow_lt
  rw [asymptoticRate_def, Real.logb_lt_iff_lt_rpow hm1 (by norm_num)]
  exact hbase_lt

/-- Four-decimal approximation for `asymptoticRate 25` (`1.7227 ± 10⁻⁴`, Figure 1). -/
theorem asymptoticRate_25_approx :
    |asymptoticRate 25 - 17227 / 10000| < 1 / 10000 := by
  have hLow : (8613 : ℝ) / 5000 < asymptoticRate (25 : ℕ) := by
    refine rat_div_lt_asymptoticRate (m := 25) (p := 8613) (q := 5000) (by decide) (by decide) ?_
    rw [pow_split256 25 8613, pow_split256 256 5000]
    norm_num
  have hHigh : asymptoticRate (25 : ℕ) < (4307 : ℝ) / 2500 := by
    refine asymptoticRate_lt_rat_div (m := 25) (p := 4307) (q := 2500) (by decide) (by decide) ?_
    rw [pow_split256 256 2500, pow_split256 25 4307]
    norm_num
  norm_num at hLow hHigh
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Three-decimal interval bound for `asymptoticRate 25` (`(1.722, 1.723)`, Table 1). -/
theorem asymptoticRate_25_bounds :
    (1722 : ℝ) / 1000 < asymptoticRate 25 ∧ asymptoticRate 25 < 1723 / 1000 := by
  have h := abs_sub_lt_iff.mp asymptoticRate_25_approx
  exact ⟨by linarith, by linarith⟩

/-- Four-decimal approximation for `asymptoticRate 50` (`1.4175 ± 10⁻⁴`, Figure 1). -/
theorem asymptoticRate_50_approx :
    |asymptoticRate 50 - 14175 / 10000| < 1 / 10000 := by
  have hLow : (7087 : ℝ) / 5000 < asymptoticRate (50 : ℕ) := by
    refine rat_div_lt_asymptoticRate (m := 50) (p := 7087) (q := 5000) (by decide) (by decide) ?_
    rw [pow_split256 50 7087, pow_split256 256 5000]
    norm_num
  have hHigh : asymptoticRate (50 : ℕ) < (886 : ℝ) / 625 := by
    refine asymptoticRate_lt_rat_div (m := 50) (p := 886) (q := 625) (by decide) (by decide) ?_
    rw [pow_split256 256 625, pow_split256 50 886]
    norm_num
  norm_num at hLow hHigh
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Three-decimal interval bound for `asymptoticRate 50` (`(1.417, 1.418)`, Table 1). -/
theorem asymptoticRate_50_bounds :
    (1417 : ℝ) / 1000 < asymptoticRate 50 ∧ asymptoticRate 50 < 1418 / 1000 := by
  have h := abs_sub_lt_iff.mp asymptoticRate_50_approx
  exact ⟨by linarith, by linarith⟩

/-- Four-decimal approximation for `asymptoticRate 257` (`0.9993 ± 10⁻⁴`, Figure 1). -/
theorem asymptoticRate_257_approx :
    |asymptoticRate 257 - 9993 / 10000| < 1 / 10000 := by
  have hLow : (1249 : ℝ) / 1250 < asymptoticRate (257 : ℕ) := by
    refine rat_div_lt_asymptoticRate (m := 257) (p := 1249) (q := 1250) (by decide) (by decide) ?_
    rw [pow_split256 257 1249, pow_split256 256 1250]
    norm_num
  have hHigh : asymptoticRate (257 : ℕ) < (4997 : ℝ) / 5000 := by
    refine asymptoticRate_lt_rat_div (m := 257) (p := 4997) (q := 5000) (by decide) (by decide) ?_
    rw [pow_split256 256 5000, pow_split256 257 4997]
    norm_num
  norm_num at hLow hHigh
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Four-decimal interval bound for `asymptoticRate 257` (`(0.9992, 0.9994)`, Table 1). -/
theorem asymptoticRate_257_bounds :
    (9992 : ℝ) / 10000 < asymptoticRate 257 ∧ asymptoticRate 257 < 9994 / 10000 := by
  have h := abs_sub_lt_iff.mp asymptoticRate_257_approx
  exact ⟨by linarith, by linarith⟩

/-- Admissible 64-bit-bounded byte string representing the two-byte ASCII message `"Hi"`
(`[72, 105]`). -/
@[expose] def hiBytes : ByteString64 :=
  ⟨[⟨72, by decide⟩, ⟨105, by decide⟩], by decide⟩

/-- Base-`50` wire encoding of `"Hi"` (`[72, 105]`) at `w = 64`. -/
theorem encode_hi_50 :
    (encode 64 50 supportedModulus_50 hiBytes).map Fin.val =
      [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 8, 11, 36, 6, 32, 19, 0, 38, 1, 49, 1, 1, 48] := by
  have hRen1 :
      encodeRenorm 64 50 supportedModulus_50 (decoderLowerBound 64 50) =
        (decoderLowerBound 64 50 / 50,
          [⟨decoderLowerBound 64 50 % 50, Nat.mod_lt _ supportedModulus_50.pos⟩]) := by
    rw [encodeRenorm_of_gt 64 50 supportedModulus_50 (by decide),
      encodeRenorm_of_le 64 50 supportedModulus_50 (by decide)]
    rfl
  set s₁ : ℕ := 256 * (decoderLowerBound 64 50 / 50) + 105
  have hRen2 :
      encodeRenorm 64 50 supportedModulus_50 s₁ =
        (s₁ / 50, [⟨s₁ % 50, Nat.mod_lt _ supportedModulus_50.pos⟩]) := by
    rw [encodeRenorm_of_gt 64 50 supportedModulus_50 (by decide),
      encodeRenorm_of_le 64 50 supportedModulus_50 (by decide)]
    rfl
  have hState : payloadState 64 50 supportedModulus_50 hiBytes.val = 256 * (s₁ / 50) + 72 := by
    change payloadState 64 50 supportedModulus_50 [⟨72, by decide⟩, ⟨105, by decide⟩] = _
    rw [payloadState_cons, payloadState_cons, payloadState_nil, hRen1]
    change 256 * (encodeRenorm 64 50 supportedModulus_50 s₁).1 + 72 = _
    rw [hRen2]
  have hDigits :
      payloadDigits 64 50 supportedModulus_50 hiBytes.val =
        [⟨s₁ % 50, Nat.mod_lt _ supportedModulus_50.pos⟩,
          ⟨decoderLowerBound 64 50 % 50, Nat.mod_lt _ supportedModulus_50.pos⟩] := by
    change payloadDigits 64 50 supportedModulus_50 [⟨72, by decide⟩, ⟨105, by decide⟩] = _
    rw [payloadDigits_cons, payloadDigits_cons, payloadDigits_nil,
      payloadState_cons, payloadState_nil, hRen1]
    change (encodeRenorm 64 50 supportedModulus_50 s₁).2 ++
      ([⟨decoderLowerBound 64 50 % 50, Nat.mod_lt _ supportedModulus_50.pos⟩] ++ []) = _
    rw [hRen2]
    rfl
  have hLenU64 : (⟨hiBytes.val.length, hiBytes.property⟩ : UInt64Nat) = ⟨2, by decide⟩ := rfl
  have hStateU64 :
      (⟨payloadState 64 50 supportedModulus_50 hiBytes.val,
          payloadState_lt_pow 64 50 supportedModulus_50 hiBytes.val⟩ : UInt64Nat) =
        ⟨256 * (s₁ / 50) + 72, by decide⟩ :=
    Subtype.ext hState
  rw [encode_def, hLenU64, hStateU64, hDigits]
  decide

/-- Base-`50` wire decoding of `encode 64 50 supportedModulus_50 hiBytes` recovers `hiBytes`. -/
theorem decode_hi_50 :
    decode 64 50 supportedModulus_50 (encode 64 50 supportedModulus_50 hiBytes) =
      Except.ok hiBytes :=
  decode_encode 64 50 supportedModulus_50 hiBytes

/-- Component-wise decomposition of the worked example for `"Hi"` (`[72, 105]`) at `m = 50` and
`w = 64`: total stream length `26`, 12-digit length prefix for `2`, 12-digit final payload state
prefix, 2-digit payload stream `[1, 48]`, and exact decoding back to `hiBytes`. -/
theorem worked_example_hi_50 :
    (encode 64 50 supportedModulus_50 hiBytes).length = 26 ∧
      (encodePrefix 64 50 supportedModulus_50 ⟨hiBytes.val.length, hiBytes.property⟩).map
          Fin.val =
        [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      (encodePrefix 64 50 supportedModulus_50
        ⟨payloadState 64 50 supportedModulus_50 hiBytes.val,
          payloadState_lt_pow 64 50 supportedModulus_50 hiBytes.val⟩).map Fin.val =
        [12, 8, 11, 36, 6, 32, 19, 0, 38, 1, 49, 1] ∧
      (payloadDigits 64 50 supportedModulus_50 hiBytes.val).map Fin.val = [1, 48] ∧
      decode 64 50 supportedModulus_50 (encode 64 50 supportedModulus_50 hiBytes) =
        Except.ok hiBytes := by
  let lenPfx :=
    (encodePrefix 64 50 supportedModulus_50 ⟨hiBytes.val.length, hiBytes.property⟩).map Fin.val
  let statePfx :=
    (encodePrefix 64 50 supportedModulus_50
      ⟨payloadState 64 50 supportedModulus_50 hiBytes.val,
        payloadState_lt_pow 64 50 supportedModulus_50 hiBytes.val⟩).map Fin.val
  let payDigits := (payloadDigits 64 50 supportedModulus_50 hiBytes.val).map Fin.val
  have hAll :
      lenPfx ++ (statePfx ++ payDigits) =
        [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 8, 11, 36, 6, 32, 19, 0, 38, 1, 49, 1, 1, 48] := by
    simpa [lenPfx, statePfx, payDigits, encode_def, List.map_append, List.append_assoc] using
      encode_hi_50
  have hLen1 : lenPfx.length = 12 := by
    simp [lenPfx, prefixWidth_50]
  have hLen2 : statePfx.length = 12 := by
    simp [statePfx, prefixWidth_50]
  have hLenTot : (encode 64 50 supportedModulus_50 hiBytes).length = 26 := by
    rw [← List.length_map Fin.val, encode_hi_50]
    rfl
  have hPart1 : lenPfx = [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    have h := congrArg (List.take 12) hAll
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h
    exact h
  have hTail1 :
      statePfx ++ payDigits = [12, 8, 11, 36, 6, 32, 19, 0, 38, 1, 49, 1, 1, 48] := by
    have h := congrArg (List.drop 12) hAll
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append] at h
    exact h
  have hPart2 : statePfx = [12, 8, 11, 36, 6, 32, 19, 0, 38, 1, 49, 1] := by
    have h := congrArg (List.take 12) hTail1
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h
    exact h
  have hPart3 : payDigits = [1, 48] := by
    have h := congrArg (List.drop 12) hTail1
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append] at h
    exact h
  exact ⟨hLenTot, hPart1, hPart2, hPart3, decode_hi_50⟩

/-! ### Concrete 64-, 128-, and 256-Bit Instantiations and Smoke Theorems -/

/-- Exact evaluation of the 64-bit supported-modulus upper bound
`(2 ^ 64 - 1) / 256 = 2 ^ 56 - 1`. -/
theorem maxSupportedModulus_64_eq : (2 ^ 64 - 1) / 256 = 2 ^ 56 - 1 :=
  maxSupportedModulus_eq (by decide)

/-- The maximum 64-bit modulus `2 ^ 56 - 1` is supported at `w = 64`. -/
theorem isSupportedModulus_64_max : IsSupportedModulus 64 (2 ^ 56 - 1) :=
  isSupportedModulus_max (by decide)

/-- The successor modulus `2 ^ 56` exceeds `(2 ^ 64 - 1) / 256` and is not supported at `w = 64`. -/
theorem not_isSupportedModulus_64_succ_max : ¬ IsSupportedModulus 64 (2 ^ 56) :=
  not_isSupportedModulus_succ_max (by decide)

/-- Exact evaluation of the 128-bit supported-modulus upper bound
`(2 ^ 128 - 1) / 256 = 2 ^ 120 - 1`. -/
theorem maxSupportedModulus_128_eq : (2 ^ 128 - 1) / 256 = 2 ^ 120 - 1 :=
  maxSupportedModulus_eq (by decide)

/-- The maximum 128-bit modulus `2 ^ 120 - 1` is supported at `w = 128`. -/
theorem isSupportedModulus_128_max : IsSupportedModulus 128 (2 ^ 120 - 1) :=
  isSupportedModulus_max (by decide)

/-- The successor modulus `2 ^ 120` exceeds `(2 ^ 128 - 1) / 256` and is not supported at
`w = 128`. -/
theorem not_isSupportedModulus_128_succ_max : ¬ IsSupportedModulus 128 (2 ^ 120) :=
  not_isSupportedModulus_succ_max (by decide)

/-- Exact evaluation of the 256-bit supported-modulus upper bound
`(2 ^ 256 - 1) / 256 = 2 ^ 248 - 1`. -/
theorem maxSupportedModulus_256_eq : (2 ^ 256 - 1) / 256 = 2 ^ 248 - 1 :=
  maxSupportedModulus_eq (by decide)

/-- The maximum 256-bit modulus `2 ^ 248 - 1` is supported at `w = 256`. -/
theorem isSupportedModulus_256_max : IsSupportedModulus 256 (2 ^ 248 - 1) :=
  isSupportedModulus_max (by decide)

/-- The successor modulus `2 ^ 248` exceeds `(2 ^ 256 - 1) / 256` and is not supported at
`w = 256`. -/
theorem not_isSupportedModulus_256_succ_max : ¬ IsSupportedModulus 256 (2 ^ 248) :=
  not_isSupportedModulus_succ_max (by decide)

/-- Modulus `50` is supported at `w = 128`. -/
theorem supportedModulus_128_50 : IsSupportedModulus 128 50 := by
  rw [isSupportedModulus_iff_bounds, maxSupportedModulus_128_eq]
  have hpow : 2 ^ 9 ≤ 2 ^ 120 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- Modulus `50` is supported at `w = 256`. -/
theorem supportedModulus_256_50 : IsSupportedModulus 256 50 := by
  rw [isSupportedModulus_iff_bounds, maxSupportedModulus_256_eq]
  have hpow : 2 ^ 9 ≤ 2 ^ 248 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- Modulus `257` is supported at `w = 128`. -/
theorem supportedModulus_128_257 : IsSupportedModulus 128 257 := by
  rw [isSupportedModulus_iff_bounds, maxSupportedModulus_128_eq]
  have hpow : 2 ^ 9 ≤ 2 ^ 120 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- Modulus `257` is supported at `w = 256`. -/
theorem supportedModulus_256_257 : IsSupportedModulus 256 257 := by
  rw [isSupportedModulus_iff_bounds, maxSupportedModulus_256_eq]
  have hpow : 2 ^ 9 ≤ 2 ^ 248 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- Fixed-width prefix length at `w = 128` and modulus `257` is `16`. -/
theorem prefixWidth_128_257 : prefixWidth 128 257 = 16 := by
  have hm := supportedModulus_128_257
  have hLow : 2 ^ 128 ≤ 257 ^ 16 := by
    calc
      2 ^ 128 = (2 ^ 8) ^ 16 := by norm_num
      _ ≤ 257 ^ 16 := Nat.pow_le_pow_left (by decide) 16
  have hHigh : 257 ^ 15 < 2 ^ 128 := by norm_num
  have hle : prefixWidth 128 257 ≤ 16 := (isLeast_prefixWidth 128 257 hm).2 hLow
  have hgt : 15 < prefixWidth 128 257 := by
    by_contra! hle'
    have hpow : 257 ^ prefixWidth 128 257 < 2 ^ 128 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hm.pos hle') hHigh
    exact absurd (pow_prefixWidth_ge 128 257 hm) (Nat.not_le_of_gt hpow)
  omega

/-- Fixed-width prefix length at `w = 256` and modulus `257` is `32`. -/
theorem prefixWidth_256_257 : prefixWidth 256 257 = 32 := by
  have hm := supportedModulus_256_257
  have hLow : 2 ^ 256 ≤ 257 ^ 32 := by
    calc
      2 ^ 256 = (2 ^ 8) ^ 32 := by norm_num
      _ ≤ 257 ^ 32 := Nat.pow_le_pow_left (by decide) 32
  have hHigh : 257 ^ 31 < 2 ^ 256 := by norm_num
  have hle : prefixWidth 256 257 ≤ 32 := (isLeast_prefixWidth 256 257 hm).2 hLow
  have hgt : 31 < prefixWidth 256 257 := by
    by_contra! hle'
    have hpow : 257 ^ prefixWidth 256 257 < 2 ^ 256 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hm.pos hle') hHigh
    exact absurd (pow_prefixWidth_ge 256 257 hm) (Nat.not_le_of_gt hpow)
  omega

/-- Admissible 128-bit-bounded byte string representing `"Hi"` (`[72, 105]`). -/
@[expose] def hiBytes128 : ByteString 128 :=
  ⟨[⟨72, by decide⟩, ⟨105, by decide⟩], by decide⟩

/-- Admissible 256-bit-bounded byte string representing `"Hi"` (`[72, 105]`). -/
@[expose] def hiBytes256 : ByteString 256 :=
  ⟨[⟨72, by decide⟩, ⟨105, by decide⟩], by decide⟩

/-- Smoke roundtrip theorem at `w = 64` for `"Hi"` (`[72, 105]`) at moduli `50` and `257` across
both `Fin m` and `ZMod m` interfaces. -/
theorem smoke_roundtrip_64 :
    decode 64 50 supportedModulus_50 (encode 64 50 supportedModulus_50 hiBytes) =
        Except.ok hiBytes ∧
      decode 64 257 supportedModulus_257 (encode 64 257 supportedModulus_257 hiBytes) =
        Except.ok hiBytes ∧
      decodeZMod 64 50 supportedModulus_50 (encodeZMod 64 50 supportedModulus_50 hiBytes) =
        Except.ok hiBytes ∧
      decodeZMod 64 257 supportedModulus_257 (encodeZMod 64 257 supportedModulus_257 hiBytes) =
        Except.ok hiBytes :=
  ⟨decode_encode 64 50 supportedModulus_50 hiBytes,
   decode_encode 64 257 supportedModulus_257 hiBytes,
   decodeZMod_encodeZMod 64 50 supportedModulus_50 hiBytes,
   decodeZMod_encodeZMod 64 257 supportedModulus_257 hiBytes⟩

/-- Smoke roundtrip theorem at `w = 128` for `"Hi"` (`[72, 105]`) at moduli `50` and `257` across
both `Fin m` and `ZMod m` interfaces. -/
theorem smoke_roundtrip_128 :
    decode 128 50 supportedModulus_128_50
          (encode 128 50 supportedModulus_128_50 hiBytes128) =
        Except.ok hiBytes128 ∧
      decode 128 257 supportedModulus_128_257
          (encode 128 257 supportedModulus_128_257 hiBytes128) =
        Except.ok hiBytes128 ∧
      decodeZMod 128 50 supportedModulus_128_50
          (encodeZMod 128 50 supportedModulus_128_50 hiBytes128) =
        Except.ok hiBytes128 ∧
      decodeZMod 128 257 supportedModulus_128_257
          (encodeZMod 128 257 supportedModulus_128_257 hiBytes128) =
        Except.ok hiBytes128 :=
  ⟨decode_encode 128 50 supportedModulus_128_50 hiBytes128,
   decode_encode 128 257 supportedModulus_128_257 hiBytes128,
   decodeZMod_encodeZMod 128 50 supportedModulus_128_50 hiBytes128,
   decodeZMod_encodeZMod 128 257 supportedModulus_128_257 hiBytes128⟩

/-- Smoke roundtrip theorem at `w = 256` for `"Hi"` (`[72, 105]`) at moduli `50` and `257` across
both `Fin m` and `ZMod m` interfaces. -/
theorem smoke_roundtrip_256 :
    decode 256 50 supportedModulus_256_50
          (encode 256 50 supportedModulus_256_50 hiBytes256) =
        Except.ok hiBytes256 ∧
      decode 256 257 supportedModulus_256_257
          (encode 256 257 supportedModulus_256_257 hiBytes256) =
        Except.ok hiBytes256 ∧
      decodeZMod 256 50 supportedModulus_256_50
          (encodeZMod 256 50 supportedModulus_256_50 hiBytes256) =
        Except.ok hiBytes256 ∧
      decodeZMod 256 257 supportedModulus_256_257
          (encodeZMod 256 257 supportedModulus_256_257 hiBytes256) =
        Except.ok hiBytes256 :=
  ⟨decode_encode 256 50 supportedModulus_256_50 hiBytes256,
   decode_encode 256 257 supportedModulus_256_257 hiBytes256,
   decodeZMod_encodeZMod 256 50 supportedModulus_256_50 hiBytes256,
   decodeZMod_encodeZMod 256 257 supportedModulus_256_257 hiBytes256⟩

/-! ### Error-Branch Characterizations -/

/-- `encodeRaw` rejects any unsupported modulus at word width `w` with
`CodecError.unsupportedModulus`. -/
theorem encodeRaw_of_not_supported {w m : ℕ} (hm : ¬ IsSupportedModulus w m) (bs : List ℕ) :
    encodeRaw w m bs = Except.error CodecError.unsupportedModulus := by
  rw [encodeRaw_def]
  split_ifs
  rfl

/-- `decodeRaw` rejects any unsupported modulus at word width `w` with
`CodecError.unsupportedModulus`. -/
theorem decodeRaw_of_not_supported {w m : ℕ} (hm : ¬ IsSupportedModulus w m) (ds : List ℕ) :
    decodeRaw w m ds = Except.error CodecError.unsupportedModulus := by
  rw [decodeRaw_def]
  split_ifs
  rfl

/-- Existence of a valid-header stream that fails with `CodecError.unexpectedEof` during payload
renormalization when the payload stream ends prematurely. -/
theorem decode_unexpectedEof_example :
    ∃ (w m : ℕ) (hm : IsSupportedModulus w m) (digits : List (Fin m)),
      decode w m hm digits = Except.error CodecError.unexpectedEof := by
  refine ⟨64, 257, supportedModulus_257,
    encodePrefix 64 257 supportedModulus_257 ⟨1, by decide⟩ ++
      encodePrefix 64 257 supportedModulus_257 ⟨0, by decide⟩, ?_⟩
  rw [decode_def, takePrefix_encodePrefix_append]
  dsimp only
  rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    ← List.append_nil (encodePrefix 64 257 supportedModulus_257 ⟨0, by decide⟩),
    takePrefix_encodePrefix_append]
  dsimp only
  have hPay :
      decodePayload 64 257 supportedModulus_257 1 0 [] =
        Except.error CodecError.unexpectedEof := by
    rw [decodePayload_succ,
      decodeRenorm_nil_of_lt 257 (decoderLowerBound 64 257) (by decide)]
  split
  · next err hDec =>
      rw [hPay] at hDec
      cases hDec
      rfl
  · next bs sFinal tail hDec =>
      rw [hPay] at hDec
      cases hDec

/-- Decoding the empty residue stream at any word width `w` and supported modulus `m` fails with
`CodecError.invalidLengthPrefix`. -/
theorem decode_invalidLengthPrefix_nil {w m : ℕ} (hm : IsSupportedModulus w m) :
    decode w m hm [] = Except.error CodecError.invalidLengthPrefix := by
  have hk : 0 < prefixWidth w m := prefixWidth_pos w m hm
  have htakeFixed : takeFixedDigits m (prefixWidth w m) [] = none := by
    rw [← Nat.succ_pred_eq_of_pos hk, takeFixedDigits_succ_nil]
  have htake : takePrefix w m hm [] = none := by
    rw [takePrefix_def, htakeFixed]
  rw [decode_def, htake]

/-! ### Joint Non-Degenerate Witnesses -/

/-- Unconditional non-degenerate joint witness at `w = 64` simultaneously inhabiting supported
moduli `50` and `257`, a nonempty byte string `hiBytes`, header correctness, payload-state window
bounds, suffix roundtrip across `Fin m`, raw `ℕ`, and `ZMod m` interfaces, and strict compression
at `m = 257`. -/
theorem baseMLen_joint_witness :
    IsSupportedModulus 64 50 ∧
      IsSupportedModulus 64 257 ∧
      hiBytes.val ≠ [] ∧
      (2 ^ 64 ≤ 50 ^ prefixWidth 64 50 ∧
        (∀ j < prefixWidth 64 50, 50 ^ j < 2 ^ 64) ∧
        (∀ x : UInt64Nat,
          decodePrefix 64 50 supportedModulus_50
              (encodePrefix 64 50 supportedModulus_50 x) =
            some x)) ∧
      (decoderLowerBound 64 50 ≤ payloadState 64 50 supportedModulus_50 hiBytes.val ∧
        payloadState 64 50 supportedModulus_50 hiBytes.val < decoderLowerBound 64 50 * 50 ∧
        payloadState 64 50 supportedModulus_50 hiBytes.val < 2 ^ 64) ∧
      decode 64 50 supportedModulus_50
          (encode 64 50 supportedModulus_50 hiBytes ++ [⟨17, by decide⟩]) =
        Except.ok hiBytes ∧
      (∃ out, encodeRaw 64 50 [72, 105] = Except.ok out ∧
        decodeRaw 64 50 (out ++ [17]) = Except.ok [72, 105]) ∧
      decodeZMod 64 50 supportedModulus_50
          (encodeZMod 64 50 supportedModulus_50 hiBytes ++ [(17 : ZMod 50)]) =
        Except.ok hiBytes ∧
      asymptoticRate 257 < 1 :=
  ⟨supportedModulus_50,
   supportedModulus_257,
   by decide,
   header_correctness 64 50 supportedModulus_50,
   payloadState_window 64 50 supportedModulus_50 hiBytes.val,
   decode_encode_append 64 50 supportedModulus_50 hiBytes [⟨17, by decide⟩],
   decodeRaw_encodeRaw_append supportedModulus_50 (by decide) (by decide) (by decide),
   decodeZMod_encodeZMod_append 64 50 supportedModulus_50 hiBytes [(17 : ZMod 50)],
   asymptoticRate_lt_one_of_gt (by norm_num)⟩

/-- Unconditional non-degenerate joint witness covering word widths `w = 128` and `w = 256`,
simultaneously inhabiting supported moduli `50` and `257`, exact prefix widths `16` and `32`,
nonempty byte strings `hiBytes128` and `hiBytes256`, header correctness, payload-state window
bounds, and suffix-tolerant roundtrip across `Fin m`, raw `ℕ`, and `ZMod m` interfaces. -/
theorem baseMLen_joint_witness_128_256 :
    (IsSupportedModulus 128 50 ∧
      IsSupportedModulus 128 257 ∧
      prefixWidth 128 257 = 16 ∧
      hiBytes128.val ≠ [] ∧
      (2 ^ 128 ≤ 257 ^ prefixWidth 128 257 ∧
        (∀ j < prefixWidth 128 257, 257 ^ j < 2 ^ 128) ∧
        (∀ x : WordNat 128,
          decodePrefix 128 257 supportedModulus_128_257
              (encodePrefix 128 257 supportedModulus_128_257 x) =
            some x)) ∧
      (decoderLowerBound 128 257 ≤ payloadState 128 257 supportedModulus_128_257 hiBytes128.val ∧
        payloadState 128 257 supportedModulus_128_257 hiBytes128.val <
          decoderLowerBound 128 257 * 257 ∧
        payloadState 128 257 supportedModulus_128_257 hiBytes128.val < 2 ^ 128) ∧
      decode 128 257 supportedModulus_128_257
          (encode 128 257 supportedModulus_128_257 hiBytes128 ++ [⟨42, by decide⟩]) =
        Except.ok hiBytes128 ∧
      (∃ out, encodeRaw 128 257 [72, 105] = Except.ok out ∧
        decodeRaw 128 257 (out ++ [42]) = Except.ok [72, 105]) ∧
      decodeZMod 128 257 supportedModulus_128_257
          (encodeZMod 128 257 supportedModulus_128_257 hiBytes128 ++ [(42 : ZMod 257)]) =
        Except.ok hiBytes128) ∧
    (IsSupportedModulus 256 50 ∧
      IsSupportedModulus 256 257 ∧
      prefixWidth 256 257 = 32 ∧
      hiBytes256.val ≠ [] ∧
      (2 ^ 256 ≤ 257 ^ prefixWidth 256 257 ∧
        (∀ j < prefixWidth 256 257, 257 ^ j < 2 ^ 256) ∧
        (∀ x : WordNat 256,
          decodePrefix 256 257 supportedModulus_256_257
              (encodePrefix 256 257 supportedModulus_256_257 x) =
            some x)) ∧
      (decoderLowerBound 256 257 ≤ payloadState 256 257 supportedModulus_256_257 hiBytes256.val ∧
        payloadState 256 257 supportedModulus_256_257 hiBytes256.val <
          decoderLowerBound 256 257 * 257 ∧
        payloadState 256 257 supportedModulus_256_257 hiBytes256.val < 2 ^ 256) ∧
      decode 256 257 supportedModulus_256_257
          (encode 256 257 supportedModulus_256_257 hiBytes256 ++ [⟨42, by decide⟩]) =
        Except.ok hiBytes256 ∧
      (∃ out, encodeRaw 256 257 [72, 105] = Except.ok out ∧
        decodeRaw 256 257 (out ++ [42]) = Except.ok [72, 105]) ∧
      decodeZMod 256 257 supportedModulus_256_257
          (encodeZMod 256 257 supportedModulus_256_257 hiBytes256 ++ [(42 : ZMod 257)]) =
        Except.ok hiBytes256) :=
  ⟨⟨supportedModulus_128_50,
    supportedModulus_128_257,
    prefixWidth_128_257,
    by decide,
    header_correctness 128 257 supportedModulus_128_257,
    payloadState_window 128 257 supportedModulus_128_257 hiBytes128.val,
    decode_encode_append 128 257 supportedModulus_128_257 hiBytes128 [⟨42, by decide⟩],
    decodeRaw_encodeRaw_append supportedModulus_128_257 (by decide) (by norm_num) (by decide),
    decodeZMod_encodeZMod_append 128 257 supportedModulus_128_257 hiBytes128 [(42 : ZMod 257)]⟩,
   ⟨supportedModulus_256_50,
    supportedModulus_256_257,
    prefixWidth_256_257,
    by decide,
    header_correctness 256 257 supportedModulus_256_257,
    payloadState_window 256 257 supportedModulus_256_257 hiBytes256.val,
    decode_encode_append 256 257 supportedModulus_256_257 hiBytes256 [⟨42, by decide⟩],
    decodeRaw_encodeRaw_append supportedModulus_256_257 (by decide) (by norm_num) (by decide),
    decodeZMod_encodeZMod_append 256 257 supportedModulus_256_257 hiBytes256 [(42 : ZMod 257)]⟩⟩

end Papers.arxiv_2603_23364
