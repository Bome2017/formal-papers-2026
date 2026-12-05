module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Ziegler, "Orkan: Cache-friendly
   simulation of quantum operations on hermitian operators", arXiv:2604.15765,
   https://arxiv.org/abs/2604.15765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2604_15765.BitInsert
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packed and Tiled Lower-Triangular Layouts and Frobenius Expectation Value

This module formalizes Section 3.1 (`sec:PackedLimitations`, `main.tex:341-350`), Section 3.2
(`sec:TiledFormat`, `main.tex:352-389`), the `k`-local tile-span count (`main.tex:454`), and the
tiled expectation-value / Frobenius inner product formula (`main.tex:537-542`) of Timo Ziegler,
*"Orkan: Cache-friendly simulation of quantum operations on hermitian operators"*
(`arXiv:2604.15765`).

## Main definitions

- `packedStorageCount`, `packedOffset`: packed column-major lower-triangular layout
  (`main.tex:344-346`).
- `tileGridDim`, `numTiles`, `tiledStorageCount`: tile grid dimensions (`⌈N / M⌉`), tile count,
  and total complex entry count (`main.tex:355, 367, 407`).
- `lowerTriTileIdx`, `lowerTriTileEquiv`: row-major lower-triangular tile indexing
  `t_i (t_i + 1) / 2 + t_j` (`main.tex:357, 503-505`).
- `Tile`, `TiledArray`, `tileFlatIdx`, `extractTileMatrix`, `encodeTiled`, `decodeTiled`:
  row-major tiled storage representation with zero padding when `N < M` (`main.tex:355-363`).

## Main results

- `isHermitian_eq_of_lowerTriangular_eq`: a Hermitian matrix is determined by its lower triangle
  (`main.tex:336`).
- `packedOffset_stride`: exact logical distance `2^a (2(N - j) - 2^a - 1) / 2` between coupled
  columns in packed column-major storage (`main.tex:346`).
- `tiledStorageCount_of_le`, `tiledStorageCount_sub_packed`, `tiled_overhead_lt_point_one_percent`,
  `tiledStorageCount_zero_eq_packed`, and `table_memory_footprint_bytes` (`main.tex:367-388, 583`).
- `decodeTiled_encodeTiled`: lossless reconstruction of every Hermitian matrix from its tiled
  lower-triangular encoding.
- `kLocal_tile_span_card`: a `k`-local block spans `2^{2 |A^{\ge m}|}` grid tiles
  (`main.tex:454`).
- `trace_mul_eq_tiled_frobenius`: exact repaired expectation-value formula using strict
  `t_i > t_j` in the off-diagonal sum, plus `tiled_expectation_ge_counterexample` refuting the
  literal `t_i ≥ t_j` sum at `main.tex:539`.
-/

public section

namespace Papers.arxiv_2604_15765

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

private lemma two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  have hev : Even (k * (k + 1)) := Nat.even_mul_succ_self k
  obtain ⟨r, hr⟩ := hev
  omega

private lemma tri_succ (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h1 := two_mul_tri k
  have h2 := two_mul_tri (k + 1)
  have h3 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

/-! ### Hermitian lower-triangular uniqueness and packed storage (§3.1) -/

/-- Any Hermitian `N × N` matrix is uniquely determined by its lower-triangular entries `i ≥ j`
(`main.tex:336`). -/
theorem isHermitian_eq_of_lowerTriangular_eq {N : ℕ}
    {H₁ H₂ : Matrix (Fin N) (Fin N) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (hlow : ∀ i j : Fin N, j ≤ i → H₁ i j = H₂ i j) : H₁ = H₂ := by
  ext i j
  by_cases hji : j ≤ i
  · exact hlow i j hji
  · have hij : i ≤ j := le_of_lt (lt_of_not_ge hji)
    have h1 : H₁ i j = star (H₁ j i) := by
      have := congrFun (congrFun h₁.eq i) j
      simpa [Matrix.conjTranspose_apply] using this.symm
    have h2 : H₂ i j = star (H₂ j i) := by
      have := congrFun (congrFun h₂.eq i) j
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [h1, h2, hlow j i hij]

/-- Number of stored elements `N (N + 1) / 2` in the packed lower-triangular format
(`main.tex:336, 344`). -/
def packedStorageCount (N : ℕ) : ℕ :=
  N * (N + 1) / 2

/-- Flat offset of lower-triangular entry `(i, j)` (`j ≤ i < N`) in packed column-major storage
(`main.tex:344-346`): column `c` occupies `N - c` contiguous entries. -/
def packedOffset (N i j : ℕ) : ℕ :=
  j * N - j * (j + 1) / 2 + i

private lemma tri_le_mul_of_lt {N j : ℕ} (hj : j < N) : j * (j + 1) / 2 ≤ j * N := by
  have h1 : j * (j + 1) / 2 ≤ j * (j + 1) := Nat.div_le_self _ _
  have h2 : j * (j + 1) ≤ j * N := Nat.mul_le_mul_left j hj
  exact le_trans h1 h2

/-- Range bound for packed column-major storage offsets. -/
theorem packedOffset_lt {N i j : ℕ} (hji : j ≤ i) (hi : i < N) :
    packedOffset N i j < packedStorageCount N := by
  unfold packedOffset packedStorageCount
  have hj : j < N := lt_of_le_of_lt hji hi
  have htri_j := two_mul_tri j
  have htri_N := two_mul_tri N
  have hle := tri_le_mul_of_lt hj
  have hquad : 2 * (j * N) + 2 * i < N * (N + 1) + j * (j + 1) := by
    have h1 : 2 * i ≤ 2 * (N - 1) := by omega
    have hdiff : (N - 1 - j) * (N - j) ≥ 0 := Nat.zero_le _
    zify [hj.le, hji, (show 1 ≤ N by omega)] at hdiff ⊢
    nlinarith
  omega

/-- Strict column-major ordering of `packedOffset`: smaller column index strictly precedes larger
column index regardless of row indices. -/
theorem packedOffset_lt_of_col_lt {N i₁ j₁ i₂ j₂ : ℕ}
    (hji₁ : j₁ ≤ i₁) (hi₁ : i₁ < N) (hji₂ : j₂ ≤ i₂) (hi₂ : i₂ < N) (hjlt : j₁ < j₂) :
    packedOffset N i₁ j₁ < packedOffset N i₂ j₂ := by
  unfold packedOffset
  have hj₁ : j₁ < N := lt_of_le_of_lt hji₁ hi₁
  have hj₂ : j₂ < N := lt_of_le_of_lt hji₂ hi₂
  have hle₁ := tri_le_mul_of_lt hj₁
  have hle₂ := tri_le_mul_of_lt hj₂
  have ht1 := two_mul_tri j₁
  have ht2 := two_mul_tri j₂
  have hq : 2 * (j₁ * N) + j₂ * (j₂ + 1) + 2 * i₁ < 2 * (j₂ * N) + j₁ * (j₁ + 1) + 2 * i₂ := by
    zify [hji₁, hi₁.le, hji₂, hi₂.le, hjlt.le, hj₁.le]
    nlinarith
  omega

/-- Injectivity of `packedOffset` on the lower triangle `0 ≤ j ≤ i < N`. -/
theorem packedOffset_inj {N i₁ j₁ i₂ j₂ : ℕ}
    (hji₁ : j₁ ≤ i₁) (hi₁ : i₁ < N) (hji₂ : j₂ ≤ i₂) (hi₂ : i₂ < N)
    (heq : packedOffset N i₁ j₁ = packedOffset N i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (packedOffset_lt_of_col_lt hji₁ hi₁ hji₂ hi₂ hlt))
  · unfold packedOffset at heq
    exact ⟨by omega, rfl⟩
  · exact absurd heq (ne_of_gt (packedOffset_lt_of_col_lt hji₂ hi₂ hji₁ hi₁ hgt))

/-- Exact logical stride formula in packed column-major storage (`main.tex:346`):
for an operation on qubit `a`, coupled entries `(i, j)` and `(i, j + 2^a)` (with
`j + 2^a ≤ i < N`) sit at logical distance `2^a * (2(N - j) - 2^a - 1) / 2` in contiguous
memory. -/
theorem packedOffset_stride {N a i j : ℕ} (hji : j + 2 ^ a ≤ i) (hi : i < N) :
    packedOffset N i (j + 2 ^ a) - packedOffset N i j =
      2 ^ a * (2 * (N - j) - 2 ^ a - 1) / 2 := by
  unfold packedOffset
  set d := 2 ^ a
  have hd_pos : 0 < d := by positivity
  have hj1 : j < N := by omega
  have hj2 : j + d < N := lt_of_le_of_lt hji hi
  have hle1 := tri_le_mul_of_lt hj1
  have hle2 := tri_le_mul_of_lt hj2
  have ht1 := two_mul_tri j
  have ht2 := two_mul_tri (j + d)
  have heven : 2 ∣ d * (2 * (N - j) - d - 1) := by
    cases a with
    | zero =>
      simp only [d, pow_zero, one_mul]
      exact ⟨N - j - 1, by omega⟩
    | succ k =>
      have hd : d = 2 * 2 ^ k := by simp [d, pow_succ']
      rw [hd, mul_assoc]
      exact dvd_mul_right 2 _
  have hdiv : 2 * (d * (2 * (N - j) - d - 1) / 2) = d * (2 * (N - j) - d - 1) :=
    Nat.mul_div_cancel' heven
  have hdle : d ≤ 2 * (N - j) := by omega
  have hsub1 : 1 ≤ 2 * (N - j) - d := by omega
  have hlin_raw : 2 * ((j + d) * N) + j * (j + 1) =
      2 * (j * N) + (j + d) * (j + d + 1) + d * (2 * (N - j) - d - 1) := by
    zify [hj1.le, hdle, hsub1]
    ring
  omega

/-! ### Tiled lower-triangular layout (§3.2, `main.tex:352-389`) -/

/-- Number of tiles along each side of the tile grid (`N_t = ⌈N / M⌉`, `main.tex:355, 407`). -/
def tileGridDim (n m : ℕ) : ℕ :=
  (2 ^ n + 2 ^ m - 1) / 2 ^ m

/-- Number of stored lower-triangular tiles `N_t (N_t + 1) / 2` (`main.tex:407`). -/
def numTiles (n m : ℕ) : ℕ :=
  tileGridDim n m * (tileGridDim n m + 1) / 2

lemma numTiles_eq (n m : ℕ) : numTiles n m = tileGridDim n m * (tileGridDim n m + 1) / 2 := by
  rfl

/-- Total number of stored complex entries in the tiled format (`numTiles n m * M^2`). -/
def tiledStorageCount (n m : ℕ) : ℕ :=
  numTiles n m * (2 ^ m) ^ 2

lemma tiledStorageCount_eq (n m : ℕ) : tiledStorageCount n m = numTiles n m * (2 ^ m) ^ 2 := by
  rfl

/-- When `m ≤ n` (`M ≤ N`), the tile grid dimension is `N / M = 2 ^ (n - m)`. -/
theorem tileGridDim_of_le {n m : ℕ} (h : m ≤ n) : tileGridDim n m = 2 ^ (n - m) := by
  unfold tileGridDim
  have hpow : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hM : 0 < 2 ^ m := by positivity
  have hsub : 2 ^ n + 2 ^ m - 1 = 2 ^ (n - m) * 2 ^ m + (2 ^ m - 1) := by omega
  rw [hsub, mul_comm (2 ^ (n - m)), Nat.mul_add_div hM,
    Nat.div_eq_of_lt (show 2 ^ m - 1 < 2 ^ m by omega), add_zero]

/-- When `n < m` (`N < M`), the padded matrix fits in a single tile (`tileGridDim n m = 1`,
`main.tex:356, 387`). -/
theorem tileGridDim_of_lt {n m : ℕ} (h : n < m) : tileGridDim n m = 1 := by
  unfold tileGridDim
  have hN : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) h
  have hNpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hM : 0 < 2 ^ m := by positivity
  have hsum : 2 ^ n + 2 ^ m - 1 = (2 ^ n - 1) + 2 ^ m := by omega
  rw [hsum, Nat.add_div_right _ hM, Nat.div_eq_of_lt (by omega), zero_add]

lemma tileGridDim_pos (n m : ℕ) : 0 < tileGridDim n m := by
  by_cases h : m ≤ n
  · rw [tileGridDim_of_le h]; positivity
  · rw [tileGridDim_of_lt (lt_of_not_ge h)]; omega

lemma two_pow_le_tileGridDim_mul (n m : ℕ) : 2 ^ n ≤ tileGridDim n m * 2 ^ m := by
  by_cases h : m ≤ n
  · rw [tileGridDim_of_le h, ← pow_add, Nat.sub_add_cancel h]
  · rw [tileGridDim_of_lt (lt_of_not_ge h), one_mul]
    exact le_of_lt (Nat.pow_lt_pow_right (by norm_num) (lt_of_not_ge h))

/-- Storage count formula (`main.tex:367`): for `m ≤ n`, the tiled format stores exactly
`N (N + M) / 2` complex numbers. -/
theorem tiledStorageCount_of_le {n m : ℕ} (h : m ≤ n) :
    tiledStorageCount n m = 2 ^ n * (2 ^ n + 2 ^ m) / 2 := by
  unfold tiledStorageCount numTiles
  rw [tileGridDim_of_le h]
  set Nt := 2 ^ (n - m)
  set M := 2 ^ m
  have hN : 2 ^ n = Nt * M := by rw [← pow_add, Nat.sub_add_cancel h]
  have ht := two_mul_tri Nt
  have hev : 2 ∣ 2 ^ n * (2 ^ n + M) := by
    rw [hN]
    have hfac : Nt * M * (Nt * M + M) = Nt * (Nt + 1) * M ^ 2 := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (Nat.even_mul_succ_self Nt)) _
  have hdiv : 2 * (2 ^ n * (2 ^ n + M) / 2) = 2 ^ n * (2 ^ n + M) := Nat.mul_div_cancel' hev
  have hmul : 2 * (Nt * (Nt + 1) / 2 * M ^ 2) = 2 ^ n * (2 ^ n + M) := by
    calc 2 * (Nt * (Nt + 1) / 2 * M ^ 2) = (2 * (Nt * (Nt + 1) / 2)) * M ^ 2 := by ring
      _ = Nt * (Nt + 1) * M ^ 2 := by rw [ht]
      _ = Nt * M * (Nt * M + M) := by ring
      _ = 2 ^ n * (2 ^ n + M) := by rw [hN]
  omega

/-- Overhead over packed storage (`main.tex:367`): for `m ≤ n`, the tiled format exceeds the
packed format by exactly `N (M - 1) / 2` complex numbers. -/
theorem tiledStorageCount_sub_packed {n m : ℕ} (h : m ≤ n) :
    tiledStorageCount n m - packedStorageCount (2 ^ n) = 2 ^ n * (2 ^ m - 1) / 2 := by
  rw [tiledStorageCount_of_le h, packedStorageCount]
  set N := 2 ^ n
  set M := 2 ^ m
  have hM1 : 1 ≤ M := Nat.one_le_pow m 2 (by norm_num)
  have htN := two_mul_tri N
  have hev1 : 2 ∣ N * (N + M) := by
    by_cases hn : n = 0
    · have hm : m = 0 := Nat.le_zero.mp (hn ▸ h)
      simp [N, M, hn, hm]
    · have h2N : 2 ∣ N := dvd_pow_self 2 hn
      exact dvd_mul_of_dvd_left h2N _
  have hev2 : 2 ∣ N * (M - 1) := by
    by_cases hn : n = 0
    · have hm : m = 0 := Nat.le_zero.mp (hn ▸ h)
      simp [N, M, hn, hm]
    · have h2N : 2 ∣ N := dvd_pow_self 2 hn
      exact dvd_mul_of_dvd_left h2N _
  have h1 := Nat.mul_div_cancel' hev1
  have h2 := Nat.mul_div_cancel' hev2
  have hsum : N * (N + M) = N * (N + 1) + N * (M - 1) := by
    zify [hM1]; ring
  omega

/-- For `n < m`, the tiled format allocates exactly one full tile of `M^2` complex entries
(`main.tex:387`). -/
theorem tiledStorageCount_of_lt {n m : ℕ} (h : n < m) :
    tiledStorageCount n m = (2 ^ m) ^ 2 := by
  unfold tiledStorageCount numTiles
  rw [tileGridDim_of_lt h]
  simp

/-- Setting `m = 0` (`M = 1`) recovers the exact packed storage count (`main.tex:583`). -/
theorem tiledStorageCount_zero_eq_packed (n : ℕ) :
    tiledStorageCount n 0 = packedStorageCount (2 ^ n) := by
  rw [tiledStorageCount_of_le (Nat.zero_le n), pow_zero, packedStorageCount]

/-- Overhead bound at the benchmarking limit `n = 15, m = 5` (`main.tex:367`): the storage
overhead over the packed format is strictly less than `0.1%`. -/
theorem tiled_overhead_lt_point_one_percent :
    ((tiledStorageCount 15 5 - packedStorageCount (2 ^ 15) : ℕ) : ℚ) /
        (packedStorageCount (2 ^ 15) : ℚ) < 1 / 1000 := by
  rw [tiledStorageCount_sub_packed (by omega), packedStorageCount]
  norm_num

/-- Exact Table 1 memory footprints in bytes (`tab:MemoryFootprint`, `main.tex:371-388`, 16 bytes
per complex double-precision number, `m = 5`, `M = 32`). -/
theorem table_memory_footprint_bytes :
    16 * tiledStorageCount 1 5 = 16 * 1024 ∧
    16 * tiledStorageCount 2 5 = 16 * 1024 ∧
    16 * tiledStorageCount 5 5 = 16 * 1024 ∧
    16 * tiledStorageCount 10 5 = 8448 * 1024 ∧
    16 * tiledStorageCount 15 5 = 8598323200 ∧
    16 * packedStorageCount (2 ^ 1) = 48 ∧
    16 * packedStorageCount (2 ^ 2) = 160 ∧
    16 * packedStorageCount (2 ^ 5) = 8448 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tiledStorageCount_of_lt (by omega)]; norm_num
  · rw [tiledStorageCount_of_lt (by omega)]; norm_num
  · rw [tiledStorageCount_of_le (by omega)]; norm_num
  · rw [tiledStorageCount_of_le (by omega)]; norm_num
  · rw [tiledStorageCount_of_le (by omega)]; norm_num
  · unfold packedStorageCount; norm_num
  · unfold packedStorageCount; norm_num
  · unfold packedStorageCount; norm_num

/-! ### Lower-triangular tile indexing and lossless encoding/decoding -/

/-- Row-major flat tile index of tile `T_{t_i, t_j}` (`t_j ≤ t_i`) in the lower-triangular tile
grid (`main.tex:357, 503-505`). -/
def lowerTriTileIdx (ti tj : ℕ) : ℕ :=
  ti * (ti + 1) / 2 + tj

/-- Range bound for `lowerTriTileIdx`. -/
theorem lowerTriTileIdx_lt {Nt ti tj : ℕ} (htj : tj ≤ ti) (hti : ti < Nt) :
    lowerTriTileIdx ti tj < Nt * (Nt + 1) / 2 := by
  unfold lowerTriTileIdx
  have h1 : ti * (ti + 1) / 2 + tj < (ti + 1) * (ti + 2) / 2 := by
    rw [tri_succ]; omega
  exact lt_of_lt_of_le h1 (tri_mono hti)

/-- Strict row-major ordering of `lowerTriTileIdx`. -/
theorem lowerTriTileIdx_lt_of_row_lt {ti₁ tj₁ ti₂ tj₂ : ℕ}
    (htj₁ : tj₁ ≤ ti₁) (hrow : ti₁ < ti₂) :
    lowerTriTileIdx ti₁ tj₁ < lowerTriTileIdx ti₂ tj₂ := by
  unfold lowerTriTileIdx
  have h1 : ti₁ * (ti₁ + 1) / 2 + tj₁ < (ti₁ + 1) * (ti₁ + 2) / 2 := by
    rw [tri_succ]; omega
  have h2 : (ti₁ + 1) * (ti₁ + 2) / 2 ≤ ti₂ * (ti₂ + 1) / 2 := tri_mono hrow
  omega

/-- Injectivity of `lowerTriTileIdx` on the lower-triangular tile grid `tj ≤ ti`. -/
theorem lowerTriTileIdx_inj {ti₁ tj₁ ti₂ tj₂ : ℕ}
    (htj₁ : tj₁ ≤ ti₁) (htj₂ : tj₂ ≤ ti₂)
    (heq : lowerTriTileIdx ti₁ tj₁ = lowerTriTileIdx ti₂ tj₂) :
    ti₁ = ti₂ ∧ tj₁ = tj₂ := by
  rcases lt_trichotomy ti₁ ti₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (lowerTriTileIdx_lt_of_row_lt htj₁ hlt))
  · unfold lowerTriTileIdx at heq
    exact ⟨rfl, by omega⟩
  · exact absurd heq (ne_of_gt (lowerTriTileIdx_lt_of_row_lt htj₂ hgt))

private lemma card_lowerTriPairs (Nt : ℕ) :
    Fintype.card { p : Fin Nt × Fin Nt // p.2 ≤ p.1 } = Nt * (Nt + 1) / 2 := by
  induction Nt with
  | zero => simp
  | succ k ih =>
    rw [tri_succ, ← ih]
    -- Partition pairs in Fin (k+1) × Fin (k+1) with p.2 ≤ p.1 into p.1 < k and p.1 = k
    let e : { p : Fin (k + 1) × Fin (k + 1) // p.2 ≤ p.1 } ≃
        { p : Fin k × Fin k // p.2 ≤ p.1 } ⊕ Fin (k + 1) :=
      { toFun := fun ⟨⟨i, j⟩, h⟩ ↦
          if hi : i.val < k then
            Sum.inl ⟨(⟨i.val, hi⟩, ⟨j.val, lt_of_le_of_lt h hi⟩), h⟩
          else
            Sum.inr j
        invFun := fun s ↦ match s with
          | Sum.inl ⟨⟨i, j⟩, h⟩ => ⟨(i.castSucc, j.castSucc), h⟩
          | Sum.inr j => ⟨(Fin.last k, j), Fin.le_last j⟩
        left_inv := fun ⟨⟨i, j⟩, h⟩ ↦ by
          by_cases hi : i.val < k
          · simp [hi]
          · have hlast : i = Fin.last k := Fin.ext (by
              have := i.isLt
              simp only [Fin.val_last]
              omega)
            simp [hlast]
        right_inv := fun s ↦ by
          cases s with
          | inl p =>
            rcases p with ⟨⟨i, j⟩, h⟩
            simp [i.isLt]
          | inr j =>
            simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]

/-- Bijection between lower-triangular tile grid coordinates `{(ti, tj) | tj ≤ ti < Nt}` and
flat tile indices `Fin (Nt * (Nt + 1) / 2)`. -/
noncomputable def lowerTriTileEquiv (Nt : ℕ) :
    { p : Fin Nt × Fin Nt // p.2 ≤ p.1 } ≃ Fin (Nt * (Nt + 1) / 2) :=
  Equiv.ofBijective
    (fun p ↦ ⟨lowerTriTileIdx p.1.1.val p.1.2.val, lowerTriTileIdx_lt p.2 p.1.1.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun p q hpq ↦ by
        have hval : lowerTriTileIdx p.1.1.val p.1.2.val = lowerTriTileIdx q.1.1.val q.1.2.val :=
          congrArg Fin.val hpq
        have ⟨h1, h2⟩ := lowerTriTileIdx_inj p.2 q.2 hval
        exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)),
      by rw [card_lowerTriPairs, Fintype.card_fin]⟩)

@[simp]
lemma lowerTriTileEquiv_apply_val {Nt : ℕ} (p : { p : Fin Nt × Fin Nt // p.2 ≤ p.1 }) :
    (lowerTriTileEquiv Nt p).val = lowerTriTileIdx p.1.1.val p.1.2.val := by
  rfl

/-- Row-major intra-tile offset `r * M + c` (`main.tex:357, 423`). -/
def tileElemIdx (m r c : ℕ) : ℕ :=
  r * 2 ^ m + c

lemma tileElemIdx_eq (m r c : ℕ) : tileElemIdx m r c = r * 2 ^ m + c := by
  rfl

lemma tileElemIdx_lt {m r c : ℕ} (hr : r < 2 ^ m) (hc : c < 2 ^ m) :
    tileElemIdx m r c < (2 ^ m) ^ 2 := by
  unfold tileElemIdx
  have h1 : (r + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hr
  nlinarith

/-- Flat index inside the contiguous tiled array `h[]` (`main.tex:413, 423, 503-505`):
`lowerTriTileIdx ti tj * M^2 + r * M + c`. -/
def tileFlatIdx (m ti tj r c : ℕ) : ℕ :=
  lowerTriTileIdx ti tj * (2 ^ m) ^ 2 + tileElemIdx m r c

lemma tileFlatIdx_eq (m ti tj r c : ℕ) :
    tileFlatIdx m ti tj r c = lowerTriTileIdx ti tj * (2 ^ m) ^ 2 + tileElemIdx m r c := by
  rfl

/-- Range bound for `tileFlatIdx`. -/
theorem tileFlatIdx_lt {n m ti tj r c : ℕ} (htj : tj ≤ ti) (hti : ti < tileGridDim n m)
    (hr : r < 2 ^ m) (hc : c < 2 ^ m) :
    tileFlatIdx m ti tj r c < tiledStorageCount n m := by
  unfold tileFlatIdx tiledStorageCount numTiles
  have ht : lowerTriTileIdx ti tj < tileGridDim n m * (tileGridDim n m + 1) / 2 :=
    lowerTriTileIdx_lt htj hti
  have he : tileElemIdx m r c < (2 ^ m) ^ 2 := tileElemIdx_lt hr hc
  have hmul : (lowerTriTileIdx ti tj + 1) * (2 ^ m) ^ 2 ≤
      tileGridDim n m * (tileGridDim n m + 1) / 2 * (2 ^ m) ^ 2 :=
    Nat.mul_le_mul_right _ ht
  nlinarith

/-- Injectivity of `tileFlatIdx`: a flat array index uniquely determines `(ti, tj, r, c)`. -/
theorem tileFlatIdx_inj {m ti₁ tj₁ r₁ c₁ ti₂ tj₂ r₂ c₂ : ℕ}
    (htj₁ : tj₁ ≤ ti₁) (htj₂ : tj₂ ≤ ti₂)
    (hr₁ : r₁ < 2 ^ m) (hc₁ : c₁ < 2 ^ m) (hr₂ : r₂ < 2 ^ m) (hc₂ : c₂ < 2 ^ m)
    (heq : tileFlatIdx m ti₁ tj₁ r₁ c₁ = tileFlatIdx m ti₂ tj₂ r₂ c₂) :
    ti₁ = ti₂ ∧ tj₁ = tj₂ ∧ r₁ = r₂ ∧ c₁ = c₂ := by
  unfold tileFlatIdx at heq
  have he1 : tileElemIdx m r₁ c₁ < (2 ^ m) ^ 2 := tileElemIdx_lt hr₁ hc₁
  have he2 : tileElemIdx m r₂ c₂ < (2 ^ m) ^ 2 := tileElemIdx_lt hr₂ hc₂
  have hM2 : 0 < (2 ^ m) ^ 2 := by positivity
  have hdiv1 : (lowerTriTileIdx ti₁ tj₁ * (2 ^ m) ^ 2 + tileElemIdx m r₁ c₁) / (2 ^ m) ^ 2 =
      lowerTriTileIdx ti₁ tj₁ := by
    rw [mul_comm, Nat.mul_add_div hM2, Nat.div_eq_of_lt he1, add_zero]
  have hdiv2 : (lowerTriTileIdx ti₂ tj₂ * (2 ^ m) ^ 2 + tileElemIdx m r₂ c₂) / (2 ^ m) ^ 2 =
      lowerTriTileIdx ti₂ tj₂ := by
    rw [mul_comm, Nat.mul_add_div hM2, Nat.div_eq_of_lt he2, add_zero]
  have ht_eq : lowerTriTileIdx ti₁ tj₁ = lowerTriTileIdx ti₂ tj₂ := by
    rw [← hdiv1, heq, hdiv2]
  have ⟨hti, htj⟩ := lowerTriTileIdx_inj htj₁ htj₂ ht_eq
  have helem : tileElemIdx m r₁ c₁ = tileElemIdx m r₂ c₂ := by
    rw [ht_eq] at heq; omega
  unfold tileElemIdx at helem
  have hM : 0 < 2 ^ m := by positivity
  have hr_eq : r₁ = r₂ := by
    have hd1 : (r₁ * 2 ^ m + c₁) / 2 ^ m = r₁ := by
      rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hc₁, add_zero]
    have hd2 : (r₂ * 2 ^ m + c₂) / 2 ^ m = r₂ := by
      rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hc₂, add_zero]
    rw [← hd1, helem, hd2]
  have hc_eq : c₁ = c₂ := by rw [hr_eq] at helem; omega
  exact ⟨hti, htj, hr_eq, hc_eq⟩

/-- A single `M × M` tile (`M = 2 ^ m`) stored in row-major order. -/
abbrev Tile (m : ℕ) := Fin ((2 ^ m) ^ 2) → ℂ

/-- Contiguous lower-triangular tiled array `h[]` for an `n`-qubit Hermitian matrix with tile
size `M = 2 ^ m` (`main.tex:355-363`). -/
abbrev TiledArray (n m : ℕ) := Fin (tiledStorageCount n m) → ℂ

/-- Extracts the `(ti, tj)`-th `M × M` tile of `H`, extending by zero rows and columns when
`N < M` (`main.tex:356`). -/
def extractTileMatrix (n m : ℕ) (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ti tj : Fin (tileGridDim n m)) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.of fun r c ↦
    if hI : ti.val * 2 ^ m + r.val < 2 ^ n then
      if hJ : tj.val * 2 ^ m + c.val < 2 ^ n then
        H ⟨ti.val * 2 ^ m + r.val, hI⟩ ⟨tj.val * 2 ^ m + c.val, hJ⟩
      else 0
    else 0

@[simp]
lemma extractTileMatrix_apply {n m : ℕ} (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ti tj : Fin (tileGridDim n m)) (r c : Fin (2 ^ m)) :
    extractTileMatrix n m H ti tj r c =
      if hI : ti.val * 2 ^ m + r.val < 2 ^ n then
        if hJ : tj.val * 2 ^ m + c.val < 2 ^ n then
          H ⟨ti.val * 2 ^ m + r.val, hI⟩ ⟨tj.val * 2 ^ m + c.val, hJ⟩
        else 0
      else 0 := by
  rfl

/-- Conjugate transpose of an extracted tile of a Hermitian matrix is the transposed tile:
`T_{t_i, t_j}† = T_{t_j, t_i}` (`main.tex:471-472`). -/
theorem extractTileMatrix_conjTranspose {n m : ℕ}
    {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hH : H.IsHermitian)
    (ti tj : Fin (tileGridDim n m)) :
    (extractTileMatrix n m H ti tj)ᴴ = extractTileMatrix n m H tj ti := by
  ext r c
  simp only [Matrix.conjTranspose_apply, extractTileMatrix_apply]
  by_cases hI : ti.val * 2 ^ m + c.val < 2 ^ n
  · by_cases hJ : tj.val * 2 ^ m + r.val < 2 ^ n
    · simp only [hI, hJ, ↓reduceDIte]
      have := congrFun (congrFun hH.eq ⟨tj.val * 2 ^ m + r.val, hJ⟩)
        ⟨ti.val * 2 ^ m + c.val, hI⟩
      simpa [Matrix.conjTranspose_apply] using this
    · simp [hI, hJ]
  · by_cases hJ : tj.val * 2 ^ m + r.val < 2 ^ n <;> simp [hI, hJ]

/-- Encodes a matrix `H` into its contiguous lower-triangular tiled array `h[]`
(`main.tex:355-363`). -/
noncomputable def encodeTiled (n m : ℕ) (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    TiledArray n m :=
  fun idx ↦
    let M := 2 ^ m
    have hM : 0 < M := by positivity
    have hM2 : 0 < M ^ 2 := by positivity
    let t : Fin (numTiles n m) :=
      ⟨idx.val / M ^ 2, (Nat.div_lt_iff_lt_mul hM2).mpr idx.isLt⟩
    let elem : ℕ := idx.val % M ^ 2
    have helem : elem < M ^ 2 := Nat.mod_lt _ hM2
    let p := (lowerTriTileEquiv (tileGridDim n m)).symm t
    let r : Fin M := ⟨elem / M, (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [sq] using helem)⟩
    let c : Fin M := ⟨elem % M, Nat.mod_lt _ hM⟩
    extractTileMatrix n m H p.1.1 p.1.2 r c

/-- Exact entry evaluation of `encodeTiled` at a lower-triangular tile position
`tileFlatIdx m ti tj r c`. -/
theorem encodeTiled_at {n m ti tj r c : ℕ}
    (htj : tj ≤ ti) (hti : ti < tileGridDim n m) (hr : r < 2 ^ m) (hc : c < 2 ^ m)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    encodeTiled n m H ⟨tileFlatIdx m ti tj r c, tileFlatIdx_lt htj hti hr hc⟩ =
      extractTileMatrix n m H ⟨ti, hti⟩ ⟨tj, lt_of_le_of_lt htj hti⟩ ⟨r, hr⟩ ⟨c, hc⟩ := by
  unfold encodeTiled
  set M := 2 ^ m
  have hM : 0 < M := by positivity
  have hM2 : 0 < M ^ 2 := by positivity
  have he : tileElemIdx m r c < M ^ 2 := tileElemIdx_lt hr hc
  have hdiv : tileFlatIdx m ti tj r c / M ^ 2 = lowerTriTileIdx ti tj := by
    unfold tileFlatIdx
    rw [mul_comm, Nat.mul_add_div hM2, Nat.div_eq_of_lt he, add_zero]
  have hmod : tileFlatIdx m ti tj r c % M ^ 2 = tileElemIdx m r c := by
    unfold tileFlatIdx
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt he]
  have ht_eq : (⟨tileFlatIdx m ti tj r c / M ^ 2,
      (Nat.div_lt_iff_lt_mul hM2).mpr (tileFlatIdx_lt htj hti hr hc)⟩ : Fin (numTiles n m)) =
      lowerTriTileEquiv (tileGridDim n m)
        ⟨(⟨ti, hti⟩, ⟨tj, lt_of_le_of_lt htj hti⟩), htj⟩ := by
    ext
    exact hdiv
  have hr_eq : tileElemIdx m r c / M = r := by
    unfold tileElemIdx
    rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hc, add_zero]
  have hc_eq : tileElemIdx m r c % M = c := by
    unfold tileElemIdx
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc]
  dsimp only
  rw [ht_eq, Equiv.symm_apply_apply]
  congr 1
  · exact Fin.ext (by change tileFlatIdx m ti tj r c % (2 ^ m) ^ 2 / 2 ^ m = r; rw [hmod, hr_eq])
  · exact Fin.ext (by change tileFlatIdx m ti tj r c % (2 ^ m) ^ 2 % 2 ^ m = c; rw [hmod, hc_eq])

/-- Decodes a tiled array `h[]` back into an `N × N` matrix using lower-triangular storage and
Hermitian symmetry `h_{I, J} = conj(h_{J, I})` for upper-triangular tiles `t_i < t_j`. -/
def decodeTiled (n m : ℕ) (h : TiledArray n m) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun I J ↦
    let M := 2 ^ m
    have hM : 0 < M := by positivity
    let ti := I.val / M
    let r := I.val % M
    let tj := J.val / M
    let c := J.val % M
    have hti : ti < tileGridDim n m := by
      rw [Nat.div_lt_iff_lt_mul hM]
      exact lt_of_lt_of_le I.isLt (two_pow_le_tileGridDim_mul n m)
    have htj_lt : tj < tileGridDim n m := by
      rw [Nat.div_lt_iff_lt_mul hM]
      exact lt_of_lt_of_le J.isLt (two_pow_le_tileGridDim_mul n m)
    have hr : r < M := Nat.mod_lt _ hM
    have hc : c < M := Nat.mod_lt _ hM
    if hle : tj ≤ ti then
      h ⟨tileFlatIdx m ti tj r c, tileFlatIdx_lt hle hti hr hc⟩
    else
      star (h ⟨tileFlatIdx m tj ti c r, tileFlatIdx_lt (le_of_lt (lt_of_not_ge hle)) htj_lt hc hr⟩)

/-- Lossless round-trip theorem for the tiled lower-triangular format (`main.tex:336, 355-363`):
for every Hermitian `N × N` matrix `H`, `decodeTiled n m (encodeTiled n m H) = H`. -/
theorem decodeTiled_encodeTiled {n m : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) :
    decodeTiled n m (encodeTiled n m H) = H := by
  ext I J
  unfold decodeTiled
  simp only [Matrix.of_apply]
  have hM : 0 < 2 ^ m := by positivity
  have hI_eq : I.val / 2 ^ m * 2 ^ m + I.val % 2 ^ m = I.val := by
    rw [mul_comm]; exact Nat.div_add_mod I.val (2 ^ m)
  have hJ_eq : J.val / 2 ^ m * 2 ^ m + J.val % 2 ^ m = J.val := by
    rw [mul_comm]; exact Nat.div_add_mod J.val (2 ^ m)
  have hti : I.val / 2 ^ m < tileGridDim n m := by
    rw [Nat.div_lt_iff_lt_mul hM]
    exact lt_of_lt_of_le I.isLt (two_pow_le_tileGridDim_mul n m)
  have htj : J.val / 2 ^ m < tileGridDim n m := by
    rw [Nat.div_lt_iff_lt_mul hM]
    exact lt_of_lt_of_le J.isLt (two_pow_le_tileGridDim_mul n m)
  have hr : I.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ hM
  have hc : J.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ hM
  split_ifs with hle
  · rw [encodeTiled_at hle hti hr hc]
    simp only [extractTileMatrix_apply, hI_eq, hJ_eq, I.isLt, J.isLt, ↓reduceDIte]
  · rw [encodeTiled_at (le_of_lt (lt_of_not_ge hle)) htj hc hr]
    simp only [extractTileMatrix_apply, hI_eq, hJ_eq, I.isLt, J.isLt, ↓reduceDIte]
    have := congrFun (congrFun hH.eq I) J
    simpa [Matrix.conjTranspose_apply] using this

/-- A tiled array whose diagonal tiles are Hermitian decodes to a Hermitian matrix. -/
theorem isHermitian_decodeTiled {n m : ℕ} {h : TiledArray n m}
    (hdiag : ∀ (t : ℕ) (ht : t < tileGridDim n m) (r c : ℕ) (hr : r < 2 ^ m) (hc : c < 2 ^ m),
      h ⟨tileFlatIdx m t t r c, tileFlatIdx_lt (le_refl t) ht hr hc⟩ =
        star (h ⟨tileFlatIdx m t t c r, tileFlatIdx_lt (le_refl t) ht hc hr⟩)) :
    (decodeTiled n m h).IsHermitian := by
  ext I J
  simp only [Matrix.conjTranspose_apply, decodeTiled, Matrix.of_apply]
  rcases lt_trichotomy (I.val / 2 ^ m) (J.val / 2 ^ m) with hlt | heq | hgt
  · have h1 : ¬ (I.val / 2 ^ m ≤ J.val / 2 ^ m) → False := fun hn ↦ hn (le_of_lt hlt)
    have h2 : ¬ (J.val / 2 ^ m ≤ I.val / 2 ^ m) := not_le.mpr hlt
    simp only [le_of_lt hlt, ↓reduceDIte, h2]
  · have hle1 : I.val / 2 ^ m ≤ J.val / 2 ^ m := le_of_eq heq
    have hle2 : J.val / 2 ^ m ≤ I.val / 2 ^ m := le_of_eq heq.symm
    simp only [hle1, hle2, ↓reduceDIte]
    have hM : 0 < 2 ^ m := by positivity
    have ht : J.val / 2 ^ m < tileGridDim n m := by
      rw [Nat.div_lt_iff_lt_mul hM]
      exact lt_of_lt_of_le J.isLt (two_pow_le_tileGridDim_mul n m)
    have hstep := hdiag (J.val / 2 ^ m) ht (J.val % 2 ^ m) (I.val % 2 ^ m)
      (Nat.mod_lt _ hM) (Nat.mod_lt _ hM)
    have hstar := congrArg star hstep
    rw [star_star] at hstar
    simpa [heq] using hstar
  · have h1 : ¬ (I.val / 2 ^ m ≤ J.val / 2 ^ m) := not_le.mpr hgt
    have h2 : J.val / 2 ^ m ≤ I.val / 2 ^ m := le_of_lt hgt
    simp only [h1, h2, ↓reduceDIte, star_star]

/-- Right inverse on valid tiled arrays: if diagonal tiles of `h` are Hermitian and any padded
entries outside `[0, 2^n)^2` vanish, then `encodeTiled n m (decodeTiled n m h) = h`. -/
theorem encodeTiled_decodeTiled {n m : ℕ} {h : TiledArray n m}
    (hpad : ∀ (ti tj r c : ℕ) (htj : tj ≤ ti) (hti : ti < tileGridDim n m)
      (hr : r < 2 ^ m) (hc : c < 2 ^ m),
      (2 ^ n ≤ ti * 2 ^ m + r ∨ 2 ^ n ≤ tj * 2 ^ m + c) →
      h ⟨tileFlatIdx m ti tj r c, tileFlatIdx_lt htj hti hr hc⟩ = 0) :
    encodeTiled n m (decodeTiled n m h) = h := by
  ext idx
  set M := 2 ^ m
  have hM : 0 < M := by positivity
  have hM2 : 0 < M ^ 2 := by positivity
  let t : Fin (numTiles n m) := ⟨idx.val / M ^ 2, (Nat.div_lt_iff_lt_mul hM2).mpr idx.isLt⟩
  let p := (lowerTriTileEquiv (tileGridDim n m)).symm t
  let elem := idx.val % M ^ 2
  have helem : elem < M ^ 2 := Nat.mod_lt _ hM2
  let r := elem / M
  let c := elem % M
  have hr : r < M := (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [sq] using helem)
  have hc : c < M := Nat.mod_lt _ hM
  have hflat : idx = ⟨tileFlatIdx m p.1.1.val p.1.2.val r c,
      tileFlatIdx_lt p.2 p.1.1.isLt hr hc⟩ := by
    apply Fin.ext
    change idx.val = lowerTriTileIdx p.1.1.val p.1.2.val * (2 ^ m) ^ 2 + (r * 2 ^ m + c)
    have hlt_eq : lowerTriTileIdx p.1.1.val p.1.2.val = t.val := by
      have := congrArg Fin.val ((lowerTriTileEquiv (tileGridDim n m)).apply_symm_apply t)
      simpa using this
    rw [hlt_eq]
    have hrc : r * 2 ^ m + c = elem := by rw [mul_comm]; exact Nat.div_add_mod elem (2 ^ m)
    rw [hrc]
    change idx.val = idx.val / (2 ^ m) ^ 2 * (2 ^ m) ^ 2 + idx.val % (2 ^ m) ^ 2
    rw [mul_comm (idx.val / (2 ^ m) ^ 2)]
    exact (Nat.div_add_mod idx.val ((2 ^ m) ^ 2)).symm
  rw [hflat, encodeTiled_at p.2 p.1.1.isLt hr hc]
  simp only [extractTileMatrix_apply]
  split_ifs with hI hJ
  · unfold decodeTiled
    simp only [Matrix.of_apply]
    have hIdiv : (p.1.1.val * 2 ^ m + r) / 2 ^ m = p.1.1.val := by
      rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hr, add_zero]
    have hImod : (p.1.1.val * 2 ^ m + r) % 2 ^ m = r := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
    have hJdiv : (p.1.2.val * 2 ^ m + c) / 2 ^ m = p.1.2.val := by
      rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hc, add_zero]
    have hJmod : (p.1.2.val * 2 ^ m + c) % 2 ^ m = c := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc]
    have hle : (p.1.2.val * 2 ^ m + c) / 2 ^ m ≤ (p.1.1.val * 2 ^ m + r) / 2 ^ m := by
      rw [hIdiv, hJdiv]; exact p.2
    simp only [hle, ↓reduceDIte]
    congr 1
    apply Fin.ext
    change tileFlatIdx m ((p.1.1.val * 2 ^ m + r) / 2 ^ m) ((p.1.2.val * 2 ^ m + c) / 2 ^ m)
      ((p.1.1.val * 2 ^ m + r) % 2 ^ m) ((p.1.2.val * 2 ^ m + c) % 2 ^ m) =
      tileFlatIdx m p.1.1.val p.1.2.val r c
    rw [hIdiv, hImod, hJdiv, hJmod]
  · exact (hpad _ _ _ _ p.2 p.1.1.isLt hr hc (Or.inr (Nat.le_of_not_lt hJ))).symm
  · exact (hpad _ _ _ _ p.2 p.1.1.isLt hr hc (Or.inl (Nat.le_of_not_lt hI))).symm

/-! ### `k`-local tile span (`main.tex:454`) -/

/-- When every active qubit `p ∈ A` satisfies `p < m`, every `2^k × 2^k` invariant block lies
entirely inside a single tile (`main.tex:454`). -/
theorem intraTile_kLocal_same_tile {n m : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    (hlt : ∀ p ∈ A, p < m) (s : ℕ) (a₁ a₂ : ℕ) :
    insertBits s a₁ A / 2 ^ m = insertBits s a₂ A / 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have hnot : j + m ∉ A := fun hmem ↦ by
    have := hlt (j + m) hmem
    omega
  rw [testBit_insertBits_of_not_mem hA.pairwise hnot,
    testBit_insertBits_of_not_mem hA.pairwise hnot]

/-- Exact tile-span theorem (`main.tex:454`): for a `k`-local operation on active qubits `A`
with `m ≤ n`, each invariant-subspace row spans `2^{|A^{\ge m}|}` tile rows, and each
`2^k × 2^k` invariant block spans exactly `2^{2 |A^{\ge m}|}` tiles of the tile grid, where
`A^{\ge m} = {p ∈ A | p ≥ m}`. -/
theorem kLocal_tile_span_card {n m : ℕ} {A : List ℕ} (hA : ValidActiveQubits n A)
    (s s' : Fin (2 ^ (n - A.length))) :
    let tileRow : Fin (2 ^ A.length) → ℕ := fun a ↦ insertBits s.val a.val A / 2 ^ m
    let tileCol : Fin (2 ^ A.length) → ℕ := fun a' ↦ insertBits s'.val a'.val A / 2 ^ m
    (Finset.univ.image tileRow).card = 2 ^ (A.filter (m ≤ ·)).length ∧
      (Finset.univ.image (fun p : Fin (2 ^ A.length) × Fin (2 ^ A.length) ↦
          (tileRow p.1, tileCol p.2))).card =
        2 ^ (2 * (A.filter (m ≤ ·)).length) := by
  intro tileRow tileCol
  have hrow : ∀ x : Fin (2 ^ (n - A.length)),
      (Finset.univ.image (fun a : Fin (2 ^ A.length) ↦ insertBits x.val a.val A / 2 ^ m)).card =
        2 ^ (A.filter (m ≤ ·)).length := by
    intro x
    let S : Finset (Fin A.length) := Finset.univ.filter (fun i ↦ m ≤ A[i.val])
    let proj : Fin (2 ^ A.length) → (S → Bool) := fun a i ↦ a.val.testBit i.1.val
    let f : Fin (2 ^ A.length) → ℕ := fun a ↦ insertBits x.val a.val A / 2 ^ m
    have hcardS : S.card = (A.filter (m ≤ ·)).length := by
      have hmap : (List.finRange A.length).map (fun i ↦ A[i.val]) = A := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      have hfilt : (List.filter (fun p ↦ decide (m ≤ p)) A).length =
          (List.filter (fun i : Fin A.length ↦ decide (m ≤ A[i.val]))
            (List.finRange A.length)).length := by
        conv_lhs => rw [← hmap]
        rw [List.filter_map, List.length_map]
        rfl
      rw [hfilt]
      have hnd : (List.filter (fun i : Fin A.length ↦ decide (m ≤ A[i.val]))
          (List.finRange A.length)).Nodup := (List.nodup_finRange _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext i
      simp [S]
    have hsurj : Function.Surjective proj := by
      intro g
      let full : Fin A.length → Bool := fun i ↦ if hi : i ∈ S then g ⟨i, hi⟩ else false
      refine ⟨(finPowTwoEquiv A.length).symm full, ?_⟩
      ext ⟨i, hi⟩
      change ((finPowTwoEquiv A.length).symm full).val.testBit i.val = g ⟨i, hi⟩
      have hbit := congrFun ((finPowTwoEquiv A.length).apply_symm_apply full) i
      simpa [finPowTwoEquiv_apply, full, hi] using hbit
    have hfiber : ∀ a₁ a₂ : Fin (2 ^ A.length), f a₁ = f a₂ ↔ proj a₁ = proj a₂ := by
      intro a₁ a₂
      constructor
      · intro heq
        ext ⟨i, hi⟩
        have hmi : m ≤ A[i.val] := (Finset.mem_filter.mp hi).2
        have hbit := congrArg (fun z ↦ z.testBit (A[i.val] - m)) heq
        simp only [f, Nat.testBit_div_two_pow, Nat.sub_add_cancel hmi] at hbit
        rw [testBit_insertBits_of_mem hA.pairwise i.val i.isLt,
          testBit_insertBits_of_mem hA.pairwise i.val i.isLt] at hbit
        exact hbit
      · intro hproj
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [f, Nat.testBit_div_two_pow]
        by_cases hmem : j + m ∈ A
        · obtain ⟨i, hi, hij⟩ := List.getElem_of_mem hmem
          rw [← hij, testBit_insertBits_of_mem hA.pairwise i hi,
            testBit_insertBits_of_mem hA.pairwise i hi]
          have hiS : ⟨i, hi⟩ ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          exact congrFun hproj ⟨⟨i, hi⟩, hiS⟩
        · rw [testBit_insertBits_of_not_mem hA.pairwise hmem,
            testBit_insertBits_of_not_mem hA.pairwise hmem]
    let g : (S → Bool) → ℕ := fun u ↦ f (hsurj u).choose
    have hg_inj : Function.Injective g := by
      intro u₁ u₂ hu
      have h1 : proj (hsurj u₁).choose = u₁ := (hsurj u₁).choose_spec
      have h2 : proj (hsurj u₂).choose = u₂ := (hsurj u₂).choose_spec
      rw [← h1, ← h2]
      exact (hfiber _ _).mp hu
    have himg_eq : Finset.univ.image f = Finset.univ.image g := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨proj a, ?_⟩
        exact (hfiber _ _).mpr (hsurj (proj a)).choose_spec
      · rintro ⟨u, rfl⟩
        exact ⟨(hsurj u).choose, rfl⟩
    have hcard_img : (Finset.univ.image f).card = Fintype.card (S → Bool) := by
      rw [himg_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
    rw [hcard_img, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcardS]
  refine ⟨hrow s, ?_⟩
  have hprod :
      Finset.univ.image (fun p : Fin (2 ^ A.length) × Fin (2 ^ A.length) ↦
          (tileRow p.1, tileCol p.2)) =
        (Finset.univ.image tileRow) ×ˢ (Finset.univ.image tileCol) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, a'⟩, rfl, rfl⟩
      exact ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩
    · rintro ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩
      exact ⟨⟨a, a'⟩, rfl, rfl⟩
  rw [hprod, Finset.card_product, hrow s, hrow s', ← pow_add, two_mul]

/-! ### Tiled expectation value / Frobenius inner product formula (`main.tex:537-542`) -/

/-- Bound ensuring a tile slot `lowerTriTileIdx ti tj * M² + elem` lies within
`tiledStorageCount n m`. -/
lemma tileSlot_lt {n m ti tj elem : ℕ} (htj : tj ≤ ti) (hti : ti < tileGridDim n m)
    (helem : elem < (2 ^ m) ^ 2) :
    lowerTriTileIdx ti tj * (2 ^ m) ^ 2 + elem < tiledStorageCount n m := by
  unfold tiledStorageCount numTiles
  have ht := lowerTriTileIdx_lt htj hti
  have hmul : (lowerTriTileIdx ti tj + 1) * (2 ^ m) ^ 2 ≤
      tileGridDim n m * (tileGridDim n m + 1) / 2 * (2 ^ m) ^ 2 :=
    Nat.mul_le_mul_right _ ht
  nlinarith

/-- Reads the lower-triangular tile `T_{ti, tj}` (`tj ≤ ti < tileGridDim n m`) from `h[]`. -/
def readTile (n m : ℕ) (h : TiledArray n m) (ti tj : ℕ) (htj : tj ≤ ti)
    (hti : ti < tileGridDim n m) : Tile m :=
  fun elem ↦ h ⟨lowerTriTileIdx ti tj * (2 ^ m) ^ 2 + elem.val, tileSlot_lt htj hti elem.isLt⟩

/-- Pointwise evaluation of `readTile` at an intra-tile flat index `elem`. -/
theorem readTile_apply {n m ti tj : ℕ} (h : TiledArray n m) (htj : tj ≤ ti)
    (hti : ti < tileGridDim n m) (elem : Fin ((2 ^ m) ^ 2)) :
    readTile n m h ti tj htj hti elem =
      h ⟨lowerTriTileIdx ti tj * (2 ^ m) ^ 2 + elem.val, tileSlot_lt htj hti elem.isLt⟩ := by
  rfl

/-- Writes a tile `T` into slot `T_{ti, tj}` of `h[]`, leaving all other tiles unchanged. -/
def writeTile (n m : ℕ) (h : TiledArray n m) (ti tj : ℕ) (T : Tile m) : TiledArray n m :=
  fun idx ↦
    if idx.val / (2 ^ m) ^ 2 = lowerTriTileIdx ti tj then
      T ⟨idx.val % (2 ^ m) ^ 2, Nat.mod_lt _ (by positivity)⟩
    else h idx

/-- Reading back a tile immediately after writing it returns the written tile. -/
theorem readTile_writeTile_self {n m ti tj : ℕ} (h : TiledArray n m)
    (htj : tj ≤ ti) (hti : ti < tileGridDim n m) (T : Tile m) :
    readTile n m (writeTile n m h ti tj T) ti tj htj hti = T := by
  ext elem
  unfold readTile writeTile
  have hM2 : 0 < (2 ^ m) ^ 2 := by positivity
  have hdiv : (lowerTriTileIdx ti tj * (2 ^ m) ^ 2 + elem.val) / (2 ^ m) ^ 2 =
      lowerTriTileIdx ti tj := by
    rw [mul_comm, Nat.mul_add_div hM2, Nat.div_eq_of_lt elem.isLt, add_zero]
  have hmod : (lowerTriTileIdx ti tj * (2 ^ m) ^ 2 + elem.val) % (2 ^ m) ^ 2 = elem.val := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt elem.isLt]
  simp only [hdiv, ↓reduceIte]
  congr 1
  exact Fin.ext hmod

/-- Writing tile `(ti₁, tj₁)` leaves any distinct tile `(ti₂, tj₂)` unchanged. -/
theorem readTile_writeTile_of_ne {n m ti₁ tj₁ ti₂ tj₂ : ℕ} (h : TiledArray n m)
    (htj₁ : tj₁ ≤ ti₁) (htj₂ : tj₂ ≤ ti₂) (hti₂ : ti₂ < tileGridDim n m)
    (hne : (ti₁, tj₁) ≠ (ti₂, tj₂)) (T : Tile m) :
    readTile n m (writeTile n m h ti₁ tj₁ T) ti₂ tj₂ htj₂ hti₂ =
      readTile n m h ti₂ tj₂ htj₂ hti₂ := by
  ext elem
  unfold readTile writeTile
  have hM2 : 0 < (2 ^ m) ^ 2 := by positivity
  have hdiv : (lowerTriTileIdx ti₂ tj₂ * (2 ^ m) ^ 2 + elem.val) / (2 ^ m) ^ 2 =
      lowerTriTileIdx ti₂ tj₂ := by
    rw [mul_comm, Nat.mul_add_div hM2, Nat.div_eq_of_lt elem.isLt, add_zero]
  have hne_idx : lowerTriTileIdx ti₂ tj₂ ≠ lowerTriTileIdx ti₁ tj₁ := by
    intro heq
    have ⟨h1, h2⟩ := lowerTriTileIdx_inj htj₂ htj₁ heq
    exact hne (Prod.ext h1.symm h2.symm)
  simp only [hdiv, hne_idx, ↓reduceIte]

/-- Reading a tile from `encodeTiled n m H` at intra-tile offset `(r, c)` yields
`extractTileMatrix n m H ti tj r c`. -/
theorem readTile_encodeTiled {n m ti tj r c : ℕ}
    (htj : tj ≤ ti) (hti : ti < tileGridDim n m) (hr : r < 2 ^ m) (hc : c < 2 ^ m)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    readTile n m (encodeTiled n m H) ti tj htj hti ⟨tileElemIdx m r c, tileElemIdx_lt hr hc⟩ =
      extractTileMatrix n m H ⟨ti, hti⟩ ⟨tj, lt_of_le_of_lt htj hti⟩ ⟨r, hr⟩ ⟨c, hc⟩ := by
  unfold readTile
  exact encodeTiled_at htj hti hr hc H

/-- Extensionality for `TiledArray n m` by tiles: two tiled arrays are equal iff `readTile`
agrees on all lower-triangular tile coordinates `(ti, tj)` (`tj ≤ ti < tileGridDim n m`). -/
theorem tiledArray_ext_tiles {n m : ℕ} {h₁ h₂ : TiledArray n m}
    (h : ∀ (ti tj : ℕ) (htj : tj ≤ ti) (hti : ti < tileGridDim n m),
      readTile n m h₁ ti tj htj hti = readTile n m h₂ ti tj htj hti) :
    h₁ = h₂ := by
  ext idx
  have hM2 : 0 < (2 ^ m) ^ 2 := by positivity
  let t : Fin (numTiles n m) := ⟨idx.val / (2 ^ m) ^ 2, (Nat.div_lt_iff_lt_mul hM2).mpr idx.isLt⟩
  let p := (lowerTriTileEquiv (tileGridDim n m)).symm t
  let elem : Fin ((2 ^ m) ^ 2) := ⟨idx.val % (2 ^ m) ^ 2, Nat.mod_lt _ hM2⟩
  have hlt_eq : lowerTriTileIdx p.1.1.val p.1.2.val = idx.val / (2 ^ m) ^ 2 := by
    have := congrArg Fin.val ((lowerTriTileEquiv (tileGridDim n m)).apply_symm_apply t)
    simpa [t] using this
  have hidx_eq : lowerTriTileIdx p.1.1.val p.1.2.val * (2 ^ m) ^ 2 + elem.val = idx.val := by
    rw [hlt_eq, mul_comm]
    exact Nat.div_add_mod idx.val ((2 ^ m) ^ 2)
  have htile := congrFun (h p.1.1.val p.1.2.val p.2 p.1.1.isLt) elem
  unfold readTile at htile
  have hfin : (⟨lowerTriTileIdx p.1.1.val p.1.2.val * (2 ^ m) ^ 2 + elem.val,
      by rw [hidx_eq]; exact idx.isLt⟩ : Fin (tiledStorageCount n m)) = idx :=
    Fin.ext hidx_eq
  simpa [hfin] using htile

/-- Tiled expectation value formula (`main.tex:539`, repaired with strict `t_j < t_i` in the
off-diagonal sum): for any two Hermitian `N × N` matrices `ρ, O`,
`tr(ρ O) = ∑_{t_i} Re ⟪O_{t_i,t_i}, ρ_{t_i,t_i}⟫_F + 2 ∑_{t_i > t_j} Re ⟪O_{t_i,t_j}, ρ_{t_i,t_j}⟫`.
Uses the canonical Frobenius inner product `⟪A, B⟫_ℂ = tr(A† B)` from
`TauCeti.Analysis.Matrix.Frobenius`. -/
theorem trace_mul_eq_tiled_frobenius {n m : ℕ}
    {ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hρ : ρ.IsHermitian) (hO : O.IsHermitian) :
    (ρ * O).trace =
      (((∑ ti : Fin (tileGridDim n m),
            (⟪extractTileMatrix n m O ti ti, extractTileMatrix n m ρ ti ti⟫_ℂ).re) +
        2 * ∑ ti : Fin (tileGridDim n m),
            ∑ tj ∈ Finset.univ.filter (fun tj : Fin (tileGridDim n m) ↦ tj < ti),
              (⟪extractTileMatrix n m O ti tj, extractTileMatrix n m ρ ti tj⟫_ℂ).re : ℝ) : ℂ) := by
  -- Step 1: Express tr(ρ O) as the full grid sum of Frobenius inner products ⟪O_{ti,tj}, ρ_{ti,tj}⟫
  have hfull : (ρ * O).trace =
      ∑ ti : Fin (tileGridDim n m), ∑ tj : Fin (tileGridDim n m),
        ⟪extractTileMatrix n m O ti tj, extractTileMatrix n m ρ ti tj⟫_ℂ := by
    have htr : (ρ * O).trace = ⟪O, ρ⟫_ℂ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hO.eq, Matrix.trace_mul_comm]
    rw [htr, Matrix.frobenius_inner_eq_sum_conj_mul]
    simp_rw [Matrix.frobenius_inner_eq_sum_conj_mul]
    have hM : 0 < 2 ^ m := by positivity
    let emb : Fin (2 ^ n) → Fin (tileGridDim n m) × Fin (2 ^ m) := fun I ↦
      (⟨I.val / 2 ^ m, (Nat.div_lt_iff_lt_mul hM).mpr
          (lt_of_lt_of_le I.isLt (two_pow_le_tileGridDim_mul n m))⟩,
       ⟨I.val % 2 ^ m, Nat.mod_lt _ hM⟩)
    have hemb_inj : Function.Injective emb := by
      intro I J hIJ
      have h1 : I.val / 2 ^ m = J.val / 2 ^ m := congrArg (fun p ↦ p.1.val) hIJ
      have h2 : I.val % 2 ^ m = J.val % 2 ^ m := congrArg (fun p ↦ p.2.val) hIJ
      ext
      calc I.val = 2 ^ m * (I.val / 2 ^ m) + I.val % 2 ^ m :=
            (Nat.div_add_mod I.val (2 ^ m)).symm
        _ = 2 ^ m * (J.val / 2 ^ m) + J.val % 2 ^ m := by rw [h1, h2]
        _ = J.val := Nat.div_add_mod J.val (2 ^ m)
    have hsum_single : ∀ (f : Fin (tileGridDim n m) × Fin (2 ^ m) → ℂ),
        (∀ p : Fin (tileGridDim n m) × Fin (2 ^ m),
          2 ^ n ≤ p.1.val * 2 ^ m + p.2.val → f p = 0) →
        ∑ I : Fin (2 ^ n), f (emb I) =
          ∑ t : Fin (tileGridDim n m), ∑ r : Fin (2 ^ m), f (t, r) := by
      intro f hf
      rw [← Fintype.sum_prod_type']
      have himg : ∑ I : Fin (2 ^ n), f (emb I) = ∑ p ∈ Finset.univ.image emb, f p := by
        rw [Finset.sum_image (fun x _ y _ hxy ↦ hemb_inj hxy)]
      rw [himg]
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp_not ↦ ?_
      apply hf
      by_contra hlt
      push Not at hlt
      apply hp_not
      rw [Finset.mem_image]
      refine ⟨⟨p.1.val * 2 ^ m + p.2.val, hlt⟩, Finset.mem_univ _, ?_⟩
      ext
      · simp only [emb]
        rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt p.2.isLt, add_zero]
      · simp only [emb]
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt p.2.isLt]
    have hcell : ∀ (I J : Fin (2 ^ n)),
        star (O I J) * ρ I J =
          star (extractTileMatrix n m O (emb I).1 (emb J).1 (emb I).2 (emb J).2) *
            extractTileMatrix n m ρ (emb I).1 (emb J).1 (emb I).2 (emb J).2 := by
      intro I J
      have hI : (emb I).1.val * 2 ^ m + (emb I).2.val = I.val := by
        simp only [emb]; rw [mul_comm]; exact Nat.div_add_mod I.val (2 ^ m)
      have hJ : (emb J).1.val * 2 ^ m + (emb J).2.val = J.val := by
        simp only [emb]; rw [mul_comm]; exact Nat.div_add_mod J.val (2 ^ m)
      simp only [extractTileMatrix_apply, hI, hJ, I.isLt, J.isLt, ↓reduceDIte]
    have houter :
        ∑ I : Fin (2 ^ n), ∑ J : Fin (2 ^ n), star (O I J) * ρ I J =
          ∑ ti : Fin (tileGridDim n m), ∑ r : Fin (2 ^ m),
            ∑ tj : Fin (tileGridDim n m), ∑ c : Fin (2 ^ m),
              star (extractTileMatrix n m O ti tj r c) *
                extractTileMatrix n m ρ ti tj r c := by
      have h1 : ∀ I : Fin (2 ^ n),
          ∑ J : Fin (2 ^ n), star (O I J) * ρ I J =
            ∑ tj : Fin (tileGridDim n m), ∑ c : Fin (2 ^ m),
              star (extractTileMatrix n m O (emb I).1 tj (emb I).2 c) *
                extractTileMatrix n m ρ (emb I).1 tj (emb I).2 c := by
        intro I
        have hstep := hsum_single (fun q ↦
            star (extractTileMatrix n m O (emb I).1 q.1 (emb I).2 q.2) *
              extractTileMatrix n m ρ (emb I).1 q.1 (emb I).2 q.2) (by
          intro q hq
          have hnot : ¬ (q.1.val * 2 ^ m + q.2.val < 2 ^ n) := not_lt.mpr hq
          simp [extractTileMatrix_apply, hnot])
        rw [← hstep]
        exact Finset.sum_congr rfl fun J _ ↦ hcell I J
      simp_rw [h1]
      exact hsum_single (fun p ↦
          ∑ tj : Fin (tileGridDim n m), ∑ c : Fin (2 ^ m),
            star (extractTileMatrix n m O p.1 tj p.2 c) *
              extractTileMatrix n m ρ p.1 tj p.2 c) (by
        intro p hp
        have hnot : ¬ (p.1.val * 2 ^ m + p.2.val < 2 ^ n) := not_lt.mpr hp
        simp [extractTileMatrix_apply, hnot])
    simp_rw [← Complex.star_def]
    rw [houter]
    refine Finset.sum_congr rfl fun ti _ ↦ ?_
    rw [Finset.sum_comm]
  -- Step 2: Conjugate symmetry ⟪O_{tj, ti}, ρ_{tj, ti}⟫ = star ⟪O_{ti, tj}, ρ_{ti, tj}⟫
  have hconj : ∀ ti tj : Fin (tileGridDim n m),
      ⟪extractTileMatrix n m O tj ti, extractTileMatrix n m ρ tj ti⟫_ℂ =
        star ⟪extractTileMatrix n m O ti tj, extractTileMatrix n m ρ ti tj⟫_ℂ := by
    intro ti tj
    rw [← extractTileMatrix_conjTranspose hO ti tj, ← extractTileMatrix_conjTranspose hρ ti tj,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  -- Step 3: Diagonal terms are real; upper and lower terms pair up as z + conj z = 2 Re z
  have hdiag_real : ∀ ti : Fin (tileGridDim n m),
      ⟪extractTileMatrix n m O ti ti, extractTileMatrix n m ρ ti ti⟫_ℂ =
        ((⟪extractTileMatrix n m O ti ti, extractTileMatrix n m ρ ti ti⟫_ℂ).re : ℂ) := by
    intro ti
    have hself := hconj ti ti
    exact (Complex.conj_eq_iff_re.mp hself.symm).symm
  rw [hfull]
  -- Split ∑ ti, ∑ tj into tj = ti, tj < ti, and ti < tj
  let F : Fin (tileGridDim n m) → Fin (tileGridDim n m) → ℂ :=
    fun ti tj ↦ ⟪extractTileMatrix n m O ti tj, extractTileMatrix n m ρ ti tj⟫_ℂ
  have hsplit : ∀ ti : Fin (tileGridDim n m),
      ∑ tj : Fin (tileGridDim n m), F ti tj =
        F ti ti +
        (∑ tj ∈ Finset.univ.filter (fun tj ↦ tj < ti), F ti tj) +
        (∑ tj ∈ Finset.univ.filter (fun tj ↦ ti < tj), F ti tj) := by
    intro ti
    have hunion : (Finset.univ : Finset (Fin (tileGridDim n m))) =
        insert ti (Finset.univ.filter (fun tj ↦ tj < ti) ∪
          Finset.univ.filter (fun tj ↦ ti < tj)) := by
      ext tj
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy tj ti with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hnotmem : ti ∉ Finset.univ.filter (fun tj ↦ tj < ti) ∪
        Finset.univ.filter (fun tj ↦ ti < tj) := by
      simp
    have hdisj : Disjoint (Finset.univ.filter (fun tj ↦ tj < ti))
        (Finset.univ.filter (fun tj ↦ ti < tj)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact lt_asymm hx1 hx2
    conv_lhs => rw [hunion]
    rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj, add_assoc]
  have hupper :
      (∑ ti : Fin (tileGridDim n m), ∑ tj ∈ Finset.univ.filter (fun tj ↦ ti < tj), F ti tj) =
      (∑ ti : Fin (tileGridDim n m),
        ∑ tj ∈ Finset.univ.filter (fun tj ↦ tj < ti), star (F ti tj)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ti _ ↦ Finset.sum_congr rfl fun tj _ ↦ ?_
    split_ifs with h
    · exact hconj ti tj
    · rfl
  simp_rw [show ∀ ti tj, ⟪extractTileMatrix n m O ti tj, extractTileMatrix n m ρ ti tj⟫_ℂ =
      F ti tj from fun _ _ ↦ rfl]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hupper]
  rw [add_assoc, ← Finset.sum_add_distrib]
  have hpair : ∀ ti : Fin (tileGridDim n m),
      (∑ tj ∈ Finset.univ.filter (fun tj ↦ tj < ti), F ti tj) +
      (∑ tj ∈ Finset.univ.filter (fun tj ↦ tj < ti), star (F ti tj)) =
      2 * ∑ tj ∈ Finset.univ.filter (fun tj ↦ tj < ti), ((F ti tj).re : ℂ) := by
    intro ti
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tj _ ↦ ?_
    rw [Complex.star_def, Complex.add_conj]
    push_cast
    ring
  simp_rw [hpair, ← Finset.mul_sum]
  have hdiag_sum : ∑ ti : Fin (tileGridDim n m), F ti ti =
      ∑ ti : Fin (tileGridDim n m), ((F ti ti).re : ℂ) :=
    Finset.sum_congr rfl fun ti _ ↦ hdiag_real ti
  rw [hdiag_sum]
  push_cast
  rfl

/-- Formalization Note counterexample (`main.tex:539`):
the literal formula with non-strict `t_j ≤ t_i` in the second sum triple-counts the diagonal
tiles. For `n = 1`, `m = 0`, and `ρ = O = I₂` (Hermitian identity), `tr(I₂ * I₂) = 2`, whereas
the literal `t_j ≤ t_i` formula evaluates to `6 ≠ 2`. -/
theorem tiled_expectation_ge_counterexample :
    let ρ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := 1
    let O : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := 1
    ρ.IsHermitian ∧ O.IsHermitian ∧
      (ρ * O).trace ≠
        (((∑ ti : Fin (tileGridDim 1 0),
              (⟪extractTileMatrix 1 0 O ti ti, extractTileMatrix 1 0 ρ ti ti⟫_ℂ).re) +
          2 * ∑ ti : Fin (tileGridDim 1 0),
              ∑ tj ∈ Finset.univ.filter (fun tj : Fin (tileGridDim 1 0) ↦ tj ≤ ti),
                (⟪extractTileMatrix 1 0 O ti tj, extractTileMatrix 1 0 ρ ti tj⟫_ℂ).re : ℝ)
          : ℂ) := by
  intro ρ O
  refine ⟨Matrix.isHermitian_one, Matrix.isHermitian_one, ?_⟩
  have hrep := trace_mul_eq_tiled_frobenius (n := 1) (m := 0)
    (ρ := ρ) (O := O) Matrix.isHermitian_one Matrix.isHermitian_one
  have hdiag : ∀ ti : Fin (tileGridDim 1 0),
      (⟪extractTileMatrix 1 0 O ti ti, extractTileMatrix 1 0 ρ ti ti⟫_ℂ).re = 1 := by
    intro ti
    rw [Matrix.frobenius_inner_eq_sum_conj_mul]
    have hti : ti.val < 2 := by
      have hdim : tileGridDim 1 0 = 2 := by
        simpa using tileGridDim_of_le (n := 1) (m := 0) (by omega)
      have := ti.isLt
      omega
    simp [extractTileMatrix, ρ, O, hti]
  have htr : (ρ * O).trace = 2 := by
    simp [ρ, O, Matrix.trace]
  have hge : ∑ ti : Fin (tileGridDim 1 0),
      ∑ tj ∈ Finset.univ.filter (fun tj : Fin (tileGridDim 1 0) ↦ tj ≤ ti),
        (⟪extractTileMatrix 1 0 O ti tj, extractTileMatrix 1 0 ρ ti tj⟫_ℂ).re =
      (∑ ti : Fin (tileGridDim 1 0),
        (⟪extractTileMatrix 1 0 O ti ti, extractTileMatrix 1 0 ρ ti ti⟫_ℂ).re) +
      (∑ ti : Fin (tileGridDim 1 0),
        ∑ tj ∈ Finset.univ.filter (fun tj : Fin (tileGridDim 1 0) ↦ tj < ti),
          (⟪extractTileMatrix 1 0 O ti tj, extractTileMatrix 1 0 ρ ti tj⟫_ℂ).re) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ti _ ↦ ?_
    have hunion : Finset.univ.filter (fun tj : Fin (tileGridDim 1 0) ↦ tj ≤ ti) =
        insert ti (Finset.univ.filter (fun tj : Fin (tileGridDim 1 0) ↦ tj < ti)) := by
      ext tj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    rw [hunion, Finset.sum_insert (by simp)]
  have hsum_diag : ∑ ti : Fin (tileGridDim 1 0),
      (⟪extractTileMatrix 1 0 O ti ti, extractTileMatrix 1 0 ρ ti ti⟫_ℂ).re = 2 := by
    simp_rw [hdiag]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, tileGridDim_of_le (by omega)]
    norm_num
  have hoff_zero : ∑ ti : Fin (tileGridDim 1 0),
      ∑ tj ∈ Finset.univ.filter (fun tj : Fin (tileGridDim 1 0) ↦ tj < ti),
        (⟪extractTileMatrix 1 0 O ti tj, extractTileMatrix 1 0 ρ ti tj⟫_ℂ).re = 0 := by
    have hre := congrArg Complex.re hrep
    rw [htr] at hre
    simp only [Complex.re_ofNat, Complex.ofReal_re, hsum_diag] at hre
    linarith
  rw [htr, hge, hsum_diag, hoff_zero]
  intro heq
  have hre := congrArg Complex.re heq
  norm_num at hre

end Papers.arxiv_2604_15765

end
