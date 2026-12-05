module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Herrera, John Driscoll, Sigal Gottlieb,
   Zachary J. Grant, Tej Sai Kakumanu, and Andrew Christlieb, "Performance Evaluation of Stabilized
   Corrections for Mixed Precision Runge--Kutta Methods", arXiv:2607.10967,
   https://arxiv.org/abs/2607.10967. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   models, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardware Compute-Roof, Memory-Traffic, and Speedup Decomposition Models

Hardware throughput ceilings and mixed-precision runtime speedup decomposition explaining why
half-precision mixed-precision Runge–Kutta variants exceed the nominal SIMD compute-roof ratio.

## Main declarations

- **AVX-512 platform and benchmark specification**:
  `Papers.arxiv_2607_10967.AVX512Platform`, `Papers.arxiv_2607_10967.AVX512Platform.IsValid`,
  `Papers.arxiv_2607_10967.AVX512Platform.isValid_def`,
  `Papers.arxiv_2607_10967.AVX512Platform.isValid_iff`,
  `Papers.arxiv_2607_10967.xeonPlatinum8480Plus`,
  `Papers.arxiv_2607_10967.isValid_xeonPlatinum8480Plus`.
- **SIMD register lanes and byte-traffic ratios**:
  `Papers.arxiv_2607_10967.vectorLanes`, `Papers.arxiv_2607_10967.realVectorLanes`,
  `Papers.arxiv_2607_10967.realVectorLanes_div`, `Papers.arxiv_2607_10967.storageBytes`,
  `Papers.arxiv_2607_10967.four_mul_storageBytes_fp16`.
- **AVX-512 and Intel AMX compute roofs**:
  `Papers.arxiv_2607_10967.tflop`, `Papers.arxiv_2607_10967.computeRoof`,
  `Papers.arxiv_2607_10967.computeRoof_div_computeRoof`,
  `Papers.arxiv_2607_10967.computeRoof_fp16_eq_four_mul_fp64`,
  `Papers.arxiv_2607_10967.computeRoof_fp16_div_fp64`,
  `Papers.arxiv_2607_10967.computeRoof_xeon8480_fp64`,
  `Papers.arxiv_2607_10967.computeRoof_xeon8480_fp64_approx`,
  `Papers.arxiv_2607_10967.computeRoof_xeon8480_fp32`,
  `Papers.arxiv_2607_10967.computeRoof_xeon8480_fp16`,
  `Papers.arxiv_2607_10967.computeRoof_xeon8480_fp16_approx`,
  `Papers.arxiv_2607_10967.amxComputeRoof`,
  `Papers.arxiv_2607_10967.amxComputeRoof_xeon8480_bf16`,
  `Papers.arxiv_2607_10967.amxComputeRoof_xeon8480_bf16_approx`,
  `Papers.arxiv_2607_10967.amxComputeRoof_xeon8480_bf16_eq_eight_mul_fp16`.
- **Mixed-precision runtime and effective speedup decomposition**:
  `Papers.arxiv_2607_10967.totalRuntime`, `Papers.arxiv_2607_10967.effectiveSpeedup`,
  `Papers.arxiv_2607_10967.effectiveSpeedup_decomposition`,
  `Papers.arxiv_2607_10967.effectiveSpeedup_gt_laneRatio_iff`,
  `Papers.arxiv_2607_10967.effectiveSpeedup_gt_laneRatio_of`,
  `Papers.arxiv_2607_10967.effectiveSpeedup_ge_of_relOverhead`,
  `Papers.arxiv_2607_10967.effectiveSpeedup_gt_of_relOverhead`,
  `Papers.arxiv_2607_10967.effectiveSpeedup_xeon8480_fp16_gt_four_of`,
  `Papers.arxiv_2607_10967.effectiveSpeedup_xeon8480_fp16_gt_eight_witness`,
  `Papers.arxiv_2607_10967.effectiveSpeedup_gt_seventyTwo_witness`.

## Source correspondence

- `conference_101719.tex`, Section 5 (*Interpretation of the
  observed speedups*, lines 894–914):
  - Intel Xeon Platinum 8480+ platform parameters (`56` cores, `2.00 GHz` base frequency, `2`
    AVX-512 FMA units per core, `512`-bit vector width):
    `AVX512Platform`, `AVX512Platform.IsValid`, `xeonPlatinum8480Plus`,
    `isValid_xeonPlatinum8480Plus`.
  - AVX-512 SIMD register-lane counts (`512 / 64 = 8`, `512 / 32 = 16`, `512 / 16 = 32`) and
    storage byte footprint (`8` bytes for FP64 vs. `2` bytes for FP16):
    `vectorLanes`, `realVectorLanes`, `storageBytes`, `four_mul_storageBytes_fp16`.
  - Ideal vector FMA peak rate formula $P_{\max} = N_{\mathrm{core}} f_{\mathrm{Chip\,Clock}}
    N_{\mathrm{FMA}} (512 / b) \cdot 2$ and numerical estimates (`≈ 3.6 TFLOP/s` for FP64,
    `≈ 14.3 TFLOP/s` for FP16):
    `computeRoof`, `computeRoof_div_computeRoof`, `computeRoof_fp16_eq_four_mul_fp64`,
    `computeRoof_xeon8480_fp64`, `computeRoof_xeon8480_fp64_approx`,
    `computeRoof_xeon8480_fp32`, `computeRoof_xeon8480_fp16`,
    `computeRoof_xeon8480_fp16_approx`.
  - Intel AMX BF16 peak model (`1024` BF16 ops/cycle/core, `114.69 TFLOP/s` peak):
    `amxComputeRoof`, `amxComputeRoof_xeon8480_bf16`, `amxComputeRoof_xeon8480_bf16_approx`,
    `amxComputeRoof_xeon8480_bf16_eq_eight_mul_fp16`.
  - Decomposition of total runtime into nonlinear-solve work, per-step cost, and overhead
    explaining speedups strictly above the `4×` compute-roof ratio (reaching `8×–72×`):
    `totalRuntime`, `effectiveSpeedup`, `effectiveSpeedup_decomposition`,
    `effectiveSpeedup_gt_laneRatio_of`, `effectiveSpeedup_ge_of_relOverhead`,
    `effectiveSpeedup_gt_of_relOverhead`, `effectiveSpeedup_xeon8480_fp16_gt_four_of`,
    `effectiveSpeedup_xeon8480_fp16_gt_eight_witness`,
    `effectiveSpeedup_gt_seventyTwo_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10967

/-! ### 1. AVX-512 Hardware Platform and Validity -/

section Platform

/-- Hardware parameters for a vector SIMD compute platform: physical core count, base chip clock
frequency (in Hz), number of vector FMA units per core, and vector register width (in bits). -/
@[ext]
structure AVX512Platform where
  /-- Number of physical processor cores. -/
  cores : ℕ
  /-- Base chip clock frequency in Hz. -/
  clockHz : ℝ
  /-- Number of fused multiply-add (FMA) vector units per core. -/
  fmaUnits : ℕ
  /-- Width of each SIMD vector register in bits. -/
  vectorWidthBits : ℕ

namespace AVX512Platform

/-- Positivity conditions for a physically valid compute platform `P`: nonzero core count,
positive clock frequency, nonzero FMA units per core, and positive vector width. -/
def IsValid (P : AVX512Platform) : Prop :=
  0 < P.cores ∧ 0 < P.clockHz ∧ 0 < P.fmaUnits ∧ 0 < P.vectorWidthBits

/-- Definitional unfolding of `AVX512Platform.IsValid`. -/
lemma isValid_def (P : AVX512Platform) :
    P.IsValid = (0 < P.cores ∧ 0 < P.clockHz ∧ 0 < P.fmaUnits ∧ 0 < P.vectorWidthBits) :=
  rfl

/-- Characterization of `AVX512Platform.IsValid`. -/
@[simp, grind =]
lemma isValid_iff {P : AVX512Platform} :
    P.IsValid ↔ 0 < P.cores ∧ 0 < P.clockHz ∧ 0 < P.fmaUnits ∧ 0 < P.vectorWidthBits :=
  Iff.rfl

/-- A valid platform has a positive number of cores. -/
theorem IsValid.cores_pos {P : AVX512Platform} (h : P.IsValid) : 0 < P.cores := h.1

/-- A valid platform has a positive base clock frequency. -/
theorem IsValid.clockHz_pos {P : AVX512Platform} (h : P.IsValid) : 0 < P.clockHz := h.2.1

/-- A valid platform has at least one FMA unit per core. -/
theorem IsValid.fmaUnits_pos {P : AVX512Platform} (h : P.IsValid) : 0 < P.fmaUnits := h.2.2.1

/-- A valid platform has a positive SIMD vector register width. -/
theorem IsValid.vectorWidthBits_pos {P : AVX512Platform} (h : P.IsValid) :
    0 < P.vectorWidthBits :=
  h.2.2.2

end AVX512Platform

/-- Canonical Intel Xeon Platinum 8480+ hardware platform: `56` cores, `2.00 GHz` base frequency,
`2` AVX-512 FMA units per core, and `512`-bit vector registers. -/
def xeonPlatinum8480Plus : AVX512Platform := ⟨56, 2e9, 2, 512⟩

/-- Definitional unfolding of `xeonPlatinum8480Plus`. -/
lemma xeonPlatinum8480Plus_def : xeonPlatinum8480Plus = ⟨56, 2e9, 2, 512⟩ := rfl

@[simp, grind =]
lemma xeonPlatinum8480Plus_cores : xeonPlatinum8480Plus.cores = 56 := rfl

@[simp, grind =]
lemma xeonPlatinum8480Plus_clockHz : xeonPlatinum8480Plus.clockHz = 2e9 := rfl

@[simp, grind =]
lemma xeonPlatinum8480Plus_fmaUnits : xeonPlatinum8480Plus.fmaUnits = 2 := rfl

@[simp, grind =]
lemma xeonPlatinum8480Plus_vectorWidthBits : xeonPlatinum8480Plus.vectorWidthBits = 512 := rfl

/-- The Intel Xeon Platinum 8480+ benchmark platform satisfies `AVX512Platform.IsValid`. -/
theorem isValid_xeonPlatinum8480Plus : xeonPlatinum8480Plus.IsValid := by
  rw [AVX512Platform.isValid_iff]
  norm_num

end Platform

/-! ### 2. SIMD Vector Lanes and Storage Traffic -/

section LanesAndStorage

/-- Number of `elemBits`-bit lanes packed into a `widthBits`-bit SIMD vector register (integer
quotient `widthBits / elemBits`). -/
def vectorLanes (widthBits elemBits : ℕ) : ℕ := widthBits / elemBits

/-- Definitional unfolding of `vectorLanes`. -/
lemma vectorLanes_def (widthBits elemBits : ℕ) :
    vectorLanes widthBits elemBits = widthBits / elemBits :=
  rfl

/-- Evaluation formula for `vectorLanes`. -/
@[simp, grind =]
lemma vectorLanes_apply (widthBits elemBits : ℕ) :
    vectorLanes widthBits elemBits = widthBits / elemBits :=
  rfl

/-- A 512-bit AVX-512 register holds `8` double-precision (`64`-bit) values. -/
theorem vectorLanes_avx512_fp64 : vectorLanes 512 64 = 8 := by norm_num

/-- A 512-bit AVX-512 register holds `16` single-precision (`32`-bit) values. -/
theorem vectorLanes_avx512_fp32 : vectorLanes 512 32 = 16 := by norm_num

/-- A 512-bit AVX-512 register holds `32` half-precision (`16`-bit) values. -/
theorem vectorLanes_avx512_fp16 : vectorLanes 512 16 = 32 := by norm_num

/-- Real-valued lane count `(widthBits : ℝ) / (elemBits : ℝ)` for a `widthBits`-bit SIMD vector
register holding `elemBits`-bit operands. -/
noncomputable def realVectorLanes (widthBits elemBits : ℕ) : ℝ :=
  (widthBits : ℝ) / (elemBits : ℝ)

/-- Definitional unfolding of `realVectorLanes`. -/
lemma realVectorLanes_def (widthBits elemBits : ℕ) :
    realVectorLanes widthBits elemBits = (widthBits : ℝ) / (elemBits : ℝ) :=
  rfl

/-- Evaluation formula for `realVectorLanes`. -/
@[simp, grind =]
lemma realVectorLanes_apply (widthBits elemBits : ℕ) :
    realVectorLanes widthBits elemBits = (widthBits : ℝ) / (elemBits : ℝ) :=
  rfl

/-- When `0 < elemBits` and `elemBits ∣ widthBits`, `realVectorLanes` coincides with the cast of
`vectorLanes`. -/
theorem realVectorLanes_eq_natCast_of_dvd {widthBits elemBits : ℕ} (hb : 0 < elemBits)
    (hdvd : elemBits ∣ widthBits) :
    realVectorLanes widthBits elemBits = (vectorLanes widthBits elemBits : ℝ) := by
  rw [realVectorLanes_apply, vectorLanes_apply]
  have hb_ne : (elemBits : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [div_eq_iff hb_ne, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]

/-- Inverse-bit-width scaling of `realVectorLanes` for positive register and element bit widths. -/
theorem realVectorLanes_div {widthBits b₁ b₂ : ℕ} (hw : 0 < widthBits) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    realVectorLanes widthBits b₁ / realVectorLanes widthBits b₂ = (b₂ : ℝ) / (b₁ : ℝ) := by
  rw [realVectorLanes_apply, realVectorLanes_apply]
  have hw_ne : (widthBits : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  have hb₁_ne : (b₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
  have hb₂_ne : (b₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
  rw [div_eq_div_iff (div_ne_zero hw_ne hb₂_ne) hb₁_ne, div_mul_cancel₀ _ hb₁_ne,
    mul_div_cancel₀ _ hb₂_ne]

/-- Real-valued AVX-512 lane count for `64`-bit double precision equals `8`. -/
theorem realVectorLanes_avx512_fp64 : realVectorLanes 512 64 = 8 := by
  rw [realVectorLanes_apply]
  norm_num

/-- Real-valued AVX-512 lane count for `32`-bit single precision equals `16`. -/
theorem realVectorLanes_avx512_fp32 : realVectorLanes 512 32 = 16 := by
  rw [realVectorLanes_apply]
  norm_num

/-- Real-valued AVX-512 lane count for `16`-bit half precision equals `32`. -/
theorem realVectorLanes_avx512_fp16 : realVectorLanes 512 16 = 32 := by
  rw [realVectorLanes_apply]
  norm_num

/-- Storage size in bytes for an `elemBits`-bit floating-point scalar (`elemBits / 8`). -/
def storageBytes (elemBits : ℕ) : ℕ := elemBits / 8

/-- Definitional unfolding of `storageBytes`. -/
lemma storageBytes_def (elemBits : ℕ) : storageBytes elemBits = elemBits / 8 := rfl

/-- Evaluation formula for `storageBytes`. -/
@[simp, grind =]
lemma storageBytes_apply (elemBits : ℕ) : storageBytes elemBits = elemBits / 8 := rfl

/-- Quadruple-precision (`128`-bit) scalars occupy `16` bytes. -/
theorem storageBytes_fp128 : storageBytes 128 = 16 := by norm_num

/-- Double-precision (`64`-bit) scalars occupy `8` bytes. -/
theorem storageBytes_fp64 : storageBytes 64 = 8 := by norm_num

/-- Single-precision (`32`-bit) scalars occupy `4` bytes. -/
theorem storageBytes_fp32 : storageBytes 32 = 4 := by norm_num

/-- Half-precision (`16`-bit) scalars occupy `2` bytes. -/
theorem storageBytes_fp16 : storageBytes 16 = 2 := by norm_num

/-- A double-precision scalar occupies four times the storage of a half-precision scalar. -/
theorem four_mul_storageBytes_fp16 : 4 * storageBytes 16 = storageBytes 64 := by norm_num

end LanesAndStorage

/-! ### 3. Precision-Dependent AVX-512 and Intel AMX Compute Roofs -/

section ComputeRoofs

/-- One teraflop per second (`10 ^ 12` FLOP/s). -/
def tflop : ℝ := 10 ^ 12

/-- Definitional unfolding of `tflop`. -/
lemma tflop_def : tflop = 10 ^ 12 := rfl

/-- Positivity of `tflop`. -/
theorem tflop_pos : 0 < tflop := by
  rw [tflop_def]
  positivity

/-- Nonvanishing of `tflop`. -/
theorem tflop_ne_zero : tflop ≠ 0 := tflop_pos.ne'

/-- Ideal peak vector FMA compute rate (in FLOP/s) for platform `P` and `elemBits`-bit values:
`(P.cores : ℝ) * P.clockHz * (P.fmaUnits : ℝ) * ((P.vectorWidthBits : ℝ) / (elemBits : ℝ)) * 2`,
where the factor of `2` counts the multiply and add in each FMA operation. -/
noncomputable def computeRoof (P : AVX512Platform) (elemBits : ℕ) : ℝ :=
  (P.cores : ℝ) * P.clockHz * (P.fmaUnits : ℝ) *
    ((P.vectorWidthBits : ℝ) / (elemBits : ℝ)) * 2

/-- Definitional unfolding of `computeRoof`. -/
lemma computeRoof_def (P : AVX512Platform) (elemBits : ℕ) :
    computeRoof P elemBits = (P.cores : ℝ) * P.clockHz * (P.fmaUnits : ℝ) *
      ((P.vectorWidthBits : ℝ) / (elemBits : ℝ)) * 2 :=
  rfl

/-- Evaluation formula for `computeRoof`. -/
@[simp, grind =]
lemma computeRoof_apply (P : AVX512Platform) (elemBits : ℕ) :
    computeRoof P elemBits = (P.cores : ℝ) * P.clockHz * (P.fmaUnits : ℝ) *
      ((P.vectorWidthBits : ℝ) / (elemBits : ℝ)) * 2 :=
  rfl

/-- Expression of `computeRoof` in terms of `realVectorLanes`. -/
theorem computeRoof_eq_mul_realVectorLanes (P : AVX512Platform) (elemBits : ℕ) :
    computeRoof P elemBits = (P.cores : ℝ) * P.clockHz * (P.fmaUnits : ℝ) *
      realVectorLanes P.vectorWidthBits elemBits * 2 := by
  rw [computeRoof_apply, realVectorLanes_apply]

/-- For a valid platform `P` and positive bit width `elemBits`, `computeRoof P elemBits` is
strictly positive. -/
theorem computeRoof_pos {P : AVX512Platform} (hP : P.IsValid) {elemBits : ℕ}
    (hb : 0 < elemBits) : 0 < computeRoof P elemBits := by
  rw [computeRoof_apply]
  have hc : (0 : ℝ) < P.cores := Nat.cast_pos.mpr hP.cores_pos
  have hf : 0 < P.clockHz := hP.clockHz_pos
  have hu : (0 : ℝ) < P.fmaUnits := Nat.cast_pos.mpr hP.fmaUnits_pos
  have hw : (0 : ℝ) < P.vectorWidthBits := Nat.cast_pos.mpr hP.vectorWidthBits_pos
  have hb' : (0 : ℝ) < elemBits := Nat.cast_pos.mpr hb
  positivity

/-- For a valid platform `P` and positive bit width `elemBits`, `computeRoof P elemBits` is
nonzero. -/
theorem computeRoof_ne_zero {P : AVX512Platform} (hP : P.IsValid) {elemBits : ℕ}
    (hb : 0 < elemBits) : computeRoof P elemBits ≠ 0 :=
  (computeRoof_pos hP hb).ne'

/-- Exact inverse-bit-width scaling of the AVX-512 compute roof on any valid platform:
`computeRoof P b₁ / computeRoof P b₂ = (b₂ : ℝ) / (b₁ : ℝ)` for `0 < b₁`, `0 < b₂`. -/
theorem computeRoof_div_computeRoof {P : AVX512Platform} (hP : P.IsValid) {b₁ b₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    computeRoof P b₁ / computeRoof P b₂ = (b₂ : ℝ) / (b₁ : ℝ) := by
  have hc : (P.cores : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.cores_pos.ne'
  have hf : P.clockHz ≠ 0 := hP.clockHz_pos.ne'
  have hu : (P.fmaUnits : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.fmaUnits_pos.ne'
  have hconst : (P.cores : ℝ) * P.clockHz * (P.fmaUnits : ℝ) * 2 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hf) hu) (by norm_num)
  calc
    computeRoof P b₁ / computeRoof P b₂
        = (realVectorLanes P.vectorWidthBits b₁ *
            ((P.cores : ℝ) * P.clockHz * (P.fmaUnits : ℝ) * 2)) /
          (realVectorLanes P.vectorWidthBits b₂ *
            ((P.cores : ℝ) * P.clockHz * (P.fmaUnits : ℝ) * 2)) := by
          simp only [computeRoof_apply, realVectorLanes_apply]
          ring
    _ = realVectorLanes P.vectorWidthBits b₁ / realVectorLanes P.vectorWidthBits b₂ :=
          mul_div_mul_right _ _ hconst
    _ = (b₂ : ℝ) / (b₁ : ℝ) :=
          realVectorLanes_div hP.vectorWidthBits_pos hb₁ hb₂

/-- On any platform, the IEEE FP16 vector FMA peak equals four times the FP64 peak. -/
theorem computeRoof_fp16_eq_four_mul_fp64 (P : AVX512Platform) :
    computeRoof P 16 = 4 * computeRoof P 64 := by
  rw [computeRoof_apply, computeRoof_apply]
  ring

/-- On any valid platform, the ratio of IEEE FP16 to FP64 compute roofs equals `4`. -/
theorem computeRoof_fp16_div_fp64 {P : AVX512Platform} (hP : P.IsValid) :
    computeRoof P 16 / computeRoof P 64 = 4 := by
  rw [computeRoof_div_computeRoof hP (by norm_num) (by norm_num)]
  norm_num

/-- Exact FP64 AVX-512 peak compute roof on the Intel Xeon Platinum 8480+: `3.584 TFLOP/s`. -/
theorem computeRoof_xeon8480_fp64 : computeRoof xeonPlatinum8480Plus 64 = 3.584 * tflop := by
  rw [computeRoof_apply, tflop_def]
  simp only [xeonPlatinum8480Plus_cores, xeonPlatinum8480Plus_clockHz,
    xeonPlatinum8480Plus_fmaUnits, xeonPlatinum8480Plus_vectorWidthBits]
  norm_num

/-- The Intel Xeon Platinum 8480+ FP64 peak compute roof is within `0.02 TFLOP/s` of `3.6`. -/
theorem computeRoof_xeon8480_fp64_approx :
    |computeRoof xeonPlatinum8480Plus 64 / tflop - 3.6| < 0.02 := by
  rw [computeRoof_xeon8480_fp64, mul_div_cancel_right₀ _ tflop_ne_zero]
  norm_num

/-- Exact FP32 AVX-512 peak compute roof on the Intel Xeon Platinum 8480+: `7.168 TFLOP/s`. -/
theorem computeRoof_xeon8480_fp32 : computeRoof xeonPlatinum8480Plus 32 = 7.168 * tflop := by
  rw [computeRoof_apply, tflop_def]
  simp only [xeonPlatinum8480Plus_cores, xeonPlatinum8480Plus_clockHz,
    xeonPlatinum8480Plus_fmaUnits, xeonPlatinum8480Plus_vectorWidthBits]
  norm_num

/-- Exact IEEE FP16 AVX-512 peak compute roof on the Intel Xeon Platinum 8480+:
`14.336 TFLOP/s`. -/
theorem computeRoof_xeon8480_fp16 : computeRoof xeonPlatinum8480Plus 16 = 14.336 * tflop := by
  rw [computeRoof_apply, tflop_def]
  simp only [xeonPlatinum8480Plus_cores, xeonPlatinum8480Plus_clockHz,
    xeonPlatinum8480Plus_fmaUnits, xeonPlatinum8480Plus_vectorWidthBits]
  norm_num

/-- The Intel Xeon Platinum 8480+ IEEE FP16 peak compute roof is within `0.04 TFLOP/s` of
`14.3`. -/
theorem computeRoof_xeon8480_fp16_approx :
    |computeRoof xeonPlatinum8480Plus 16 / tflop - 14.3| < 0.04 := by
  rw [computeRoof_xeon8480_fp16, mul_div_cancel_right₀ _ tflop_ne_zero]
  norm_num

/-- Peak tile matrix-multiplication compute rate (in ops/s) for Intel AMX on platform `P`
executing `opsPerCycle` operations per cycle per core:
`(P.cores : ℝ) * P.clockHz * (opsPerCycle : ℝ)`. -/
def amxComputeRoof (P : AVX512Platform) (opsPerCycle : ℕ) : ℝ :=
  (P.cores : ℝ) * P.clockHz * (opsPerCycle : ℝ)

/-- Definitional unfolding of `amxComputeRoof`. -/
lemma amxComputeRoof_def (P : AVX512Platform) (opsPerCycle : ℕ) :
    amxComputeRoof P opsPerCycle = (P.cores : ℝ) * P.clockHz * (opsPerCycle : ℝ) :=
  rfl

/-- Evaluation formula for `amxComputeRoof`. -/
@[simp, grind =]
lemma amxComputeRoof_apply (P : AVX512Platform) (opsPerCycle : ℕ) :
    amxComputeRoof P opsPerCycle = (P.cores : ℝ) * P.clockHz * (opsPerCycle : ℝ) :=
  rfl

/-- For a valid platform `P` and `0 < opsPerCycle`, `amxComputeRoof P opsPerCycle` is positive. -/
theorem amxComputeRoof_pos {P : AVX512Platform} (hP : P.IsValid) {opsPerCycle : ℕ}
    (hops : 0 < opsPerCycle) : 0 < amxComputeRoof P opsPerCycle := by
  rw [amxComputeRoof_apply]
  have hc : (0 : ℝ) < P.cores := Nat.cast_pos.mpr hP.cores_pos
  have hf : 0 < P.clockHz := hP.clockHz_pos
  have ho : (0 : ℝ) < opsPerCycle := Nat.cast_pos.mpr hops
  positivity

/-- Exact Intel AMX BF16 peak compute rate on the Xeon Platinum 8480+ at `1024` BF16
operations per cycle per core: `114.688 TFLOP/s`. -/
theorem amxComputeRoof_xeon8480_bf16 :
    amxComputeRoof xeonPlatinum8480Plus 1024 = 114.688 * tflop := by
  rw [amxComputeRoof_apply, tflop_def]
  simp only [xeonPlatinum8480Plus_cores, xeonPlatinum8480Plus_clockHz]
  norm_num

/-- The Intel Xeon Platinum 8480+ AMX BF16 peak compute rate is within `0.003 TFLOP/s` of
`114.69`. -/
theorem amxComputeRoof_xeon8480_bf16_approx :
    |amxComputeRoof xeonPlatinum8480Plus 1024 / tflop - 114.69| < 0.003 := by
  rw [amxComputeRoof_xeon8480_bf16, mul_div_cancel_right₀ _ tflop_ne_zero]
  norm_num

/-- On the Intel Xeon Platinum 8480+, the BF16 AMX peak is eight times the IEEE FP16 AVX-512
compute roof (and thirty-two times the FP64 compute roof). -/
theorem amxComputeRoof_xeon8480_bf16_eq_eight_mul_fp16 :
    amxComputeRoof xeonPlatinum8480Plus 1024 = 8 * computeRoof xeonPlatinum8480Plus 16 := by
  rw [amxComputeRoof_xeon8480_bf16, computeRoof_xeon8480_fp16]
  ring

/-- On the Intel Xeon Platinum 8480+, the BF16 AMX peak is thirty-two times the FP64 AVX-512
compute roof. -/
theorem amxComputeRoof_xeon8480_bf16_eq_thirtyTwo_mul_fp64 :
    amxComputeRoof xeonPlatinum8480Plus 1024 = 32 * computeRoof xeonPlatinum8480Plus 64 := by
  rw [amxComputeRoof_xeon8480_bf16_eq_eight_mul_fp16, computeRoof_fp16_eq_four_mul_fp64]
  ring

end ComputeRoofs

/-! ### 4. Effective Mixed-Precision Speedup Decomposition -/

section SpeedupModel

/-- Total solver runtime modeled as nonlinear-solve work multiplied by per-unit solve step cost
plus correction/setup overhead: `solveWork * solveStepCost + overhead`. -/
def totalRuntime (solveWork solveStepCost overhead : ℝ) : ℝ :=
  solveWork * solveStepCost + overhead

/-- Definitional unfolding of `totalRuntime`. -/
lemma totalRuntime_def (solveWork solveStepCost overhead : ℝ) :
    totalRuntime solveWork solveStepCost overhead = solveWork * solveStepCost + overhead :=
  rfl

/-- Evaluation formula for `totalRuntime`. -/
@[simp, grind =]
lemma totalRuntime_apply (solveWork solveStepCost overhead : ℝ) :
    totalRuntime solveWork solveStepCost overhead = solveWork * solveStepCost + overhead :=
  rfl

/-- Total runtime is strictly positive when solve work and step cost are positive and overhead is
nonnegative. -/
theorem totalRuntime_pos {solveWork solveStepCost overhead : ℝ} (hw : 0 < solveWork)
    (hc : 0 < solveStepCost) (ho : 0 ≤ overhead) :
    0 < totalRuntime solveWork solveStepCost overhead := by
  rw [totalRuntime_apply]
  linarith [mul_pos hw hc]

/-- Effective runtime speedup of a mixed-precision configuration over a baseline runtime:
`baselineRuntime / mixedRuntime`. -/
noncomputable def effectiveSpeedup (baselineRuntime mixedRuntime : ℝ) : ℝ :=
  baselineRuntime / mixedRuntime

/-- Definitional unfolding of `effectiveSpeedup`. -/
lemma effectiveSpeedup_def (baselineRuntime mixedRuntime : ℝ) :
    effectiveSpeedup baselineRuntime mixedRuntime = baselineRuntime / mixedRuntime :=
  rfl

/-- Evaluation formula for `effectiveSpeedup`. -/
@[simp, grind =]
lemma effectiveSpeedup_apply (baselineRuntime mixedRuntime : ℝ) :
    effectiveSpeedup baselineRuntime mixedRuntime = baselineRuntime / mixedRuntime :=
  rfl

/-- Exact decomposition of mixed-precision speedup into effective throughput ratio `c₁ / c₂`,
nonlinear-solve work ratio `n₁ / n₂`, and relative correction overhead
`overhead / (n₂ * (1 / c₁))`. Here `c₂` is baseline throughput, `c₁` is reduced-precision
throughput, `n₁` is baseline solve work, and `n₂` is reduced-precision solve work. -/
theorem effectiveSpeedup_decomposition {c₁ c₂ n₁ n₂ overhead : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn₂ : 0 < n₂) (ho : 0 ≤ overhead) :
    effectiveSpeedup (totalRuntime n₁ (1 / c₂) 0) (totalRuntime n₂ (1 / c₁) overhead) =
      (c₁ / c₂) * (n₁ / n₂) / (1 + overhead / (n₂ * (1 / c₁))) := by
  rw [effectiveSpeedup_apply, totalRuntime_apply, totalRuntime_apply, add_zero]
  have hstep : 0 < n₂ * (1 / c₁) := mul_pos hn₂ (one_div_pos.mpr hc₁)
  have hmix_ne : n₂ * (1 / c₁) + overhead ≠ 0 := by linarith
  have hden_ne : 1 + overhead / (n₂ * (1 / c₁)) ≠ 0 := by
    have : 0 ≤ overhead / (n₂ * (1 / c₁)) := div_nonneg ho hstep.le
    linarith
  rw [div_eq_div_iff hmix_ne hden_ne]
  have hratio : (c₁ / c₂) * (n₁ / n₂) = (n₁ * (1 / c₂)) / (n₂ * (1 / c₁)) := by
    symm
    rw [div_mul_div_comm, div_eq_div_iff hstep.ne' (mul_ne_zero hc₂.ne' hn₂.ne')]
    calc
      n₁ * (1 / c₂) * (c₂ * n₂) = n₁ * ((1 / c₂) * c₂) * n₂ := by ring
      _ = n₁ * n₂ := by rw [one_div_mul_cancel hc₂.ne', mul_one]
      _ = (c₁ * (1 / c₁)) * n₁ * n₂ := by rw [mul_one_div_cancel hc₁.ne', one_mul]
      _ = c₁ * n₁ * (n₂ * (1 / c₁)) := by ring
  rw [mul_add, mul_one, mul_add, hratio, div_mul_cancel₀ _ hstep.ne', div_mul_eq_mul_div,
    mul_div_assoc]

/-- Characterization of when the effective mixed-precision speedup strictly exceeds `4`. -/
theorem effectiveSpeedup_gt_laneRatio_iff {c₁ c₂ n₁ n₂ overhead : ℝ} (hc₁ : 0 < c₁)
    (hn₂ : 0 < n₂) (ho : 0 ≤ overhead) :
    4 < effectiveSpeedup (totalRuntime n₁ (1 / c₂) 0) (totalRuntime n₂ (1 / c₁) overhead) ↔
      4 * totalRuntime n₂ (1 / c₁) overhead < totalRuntime n₁ (1 / c₂) 0 := by
  have hmix_pos : 0 < totalRuntime n₂ (1 / c₁) overhead :=
    totalRuntime_pos hn₂ (one_div_pos.mpr hc₁) ho
  rw [effectiveSpeedup_apply, lt_div_iff₀ hmix_pos]

/-- Speedup decomposition bound explaining why mixed-precision runtimes exceed the `4×` SIMD
compute-roof ratio: when the effective throughput ratio satisfies `c₁ / c₂ ≥ 4`, the Newton
nonlinear-solve work ratio satisfies `n₁ / n₂ ≥ 1`, and nonnegative correction overhead is
strictly below either the solve-work savings `(n₁ - n₂) / c₁` or the excess throughput savings
`n₂ * (1 / (4 * c₂) - 1 / c₁)`, the total effective speedup strictly exceeds `4`. -/
theorem effectiveSpeedup_gt_laneRatio_of {c₁ c₂ n₁ n₂ overhead : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (htp : 4 ≤ c₁ / c₂) (hwork : 1 ≤ n₁ / n₂) (ho0 : 0 ≤ overhead)
    (ho_lt : overhead < max ((n₁ - n₂) / c₁) (n₂ * (1 / (4 * c₂) - 1 / c₁))) :
    4 < effectiveSpeedup (totalRuntime n₁ (1 / c₂) 0) (totalRuntime n₂ (1 / c₁) overhead) := by
  rw [effectiveSpeedup_gt_laneRatio_iff hc₁ hn₂ ho0, totalRuntime_apply, totalRuntime_apply,
    add_zero]
  have hc_le : 4 * c₂ ≤ c₁ := (le_div_iff₀ hc₂).mp htp
  have hn_le : n₂ ≤ n₁ := by simpa [one_mul] using (le_div_iff₀ hn₂).mp hwork
  have hfour_inv : ∀ x : ℝ, 4 * (x * (1 / (4 * c₂))) = x * (1 / c₂) := fun x ↦ by
    calc
      4 * (x * (1 / (4 * c₂))) = (4 * x) / (4 * c₂) := by rw [mul_one_div, mul_div_assoc]
      _ = x / c₂ := mul_div_mul_left _ _ (by norm_num)
      _ = x * (1 / c₂) := (mul_one_div x c₂).symm
  rcases lt_max_iff.mp ho_lt with h_work_gap | h_tp_gap
  · have h_step_lt : n₂ * (1 / c₁) + overhead < n₁ * (1 / c₁) := by
      have ho_mul : overhead * c₁ < n₁ - n₂ := (lt_div_iff₀ hc₁).mp h_work_gap
      have hmul : (n₂ * (1 / c₁) + overhead) * c₁ < (n₁ * (1 / c₁)) * c₁ := by
        have h1 : (n₂ * (1 / c₁) + overhead) * c₁ = n₂ + overhead * c₁ := by
          rw [add_mul, mul_assoc, one_div_mul_cancel hc₁.ne', mul_one]
        have h2 : (n₁ * (1 / c₁)) * c₁ = n₁ := by
          rw [mul_assoc, one_div_mul_cancel hc₁.ne', mul_one]
        linarith
      exact lt_of_mul_lt_mul_right hmul hc₁.le
    have h_inv : 1 / c₁ ≤ 1 / (4 * c₂) :=
      one_div_le_one_div_of_le (by positivity) hc_le
    have h_mul : n₁ * (1 / c₁) ≤ n₁ * (1 / (4 * c₂)) :=
      mul_le_mul_of_nonneg_left h_inv hn₁.le
    have h_eq := hfour_inv n₁
    linarith
  · have h_step_lt : 4 * (n₂ * (1 / c₁) + overhead) < n₂ * (1 / c₂) := by
      have h_eq : 4 * (n₂ * (1 / c₁) + n₂ * (1 / (4 * c₂) - 1 / c₁)) = n₂ * (1 / c₂) := by
        have hcancel :
            4 * (n₂ * (1 / c₁) + n₂ * (1 / (4 * c₂) - 1 / c₁)) =
              4 * (n₂ * (1 / (4 * c₂))) := by
          ring
        rw [hcancel, hfour_inv n₂]
      linarith
    have h_le : n₂ * (1 / c₂) ≤ n₁ * (1 / c₂) :=
      mul_le_mul_of_nonneg_right hn_le (one_div_nonneg.mpr hc₂.le)
    linarith

/-- Multiplicative lower bound on effective speedup under a relative overhead bound
`overhead ≤ δ * (n₂ * (1 / c₁))`: if `(1 + δ) * R ≤ (c₁ / c₂) * (n₁ / n₂)`, then total speedup
is at least `R`. -/
theorem effectiveSpeedup_ge_of_relOverhead {c₁ c₂ n₁ n₂ overhead R δ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (ho0 : 0 ≤ overhead)
    (hR : (1 + δ) * R ≤ (c₁ / c₂) * (n₁ / n₂)) (ho_le : overhead ≤ δ * (n₂ * (1 / c₁))) :
    R ≤ effectiveSpeedup (totalRuntime n₁ (1 / c₂) 0) (totalRuntime n₂ (1 / c₁) overhead) := by
  rw [effectiveSpeedup_decomposition hc₁ hc₂ hn₂ ho0]
  have hstep : 0 < n₂ * (1 / c₁) := mul_pos hn₂ (one_div_pos.mpr hc₁)
  have hden_le : 1 + overhead / (n₂ * (1 / c₁)) ≤ 1 + δ := by
    gcongr
    exact (div_le_iff₀ hstep).mpr ho_le
  have hden_pos : 0 < 1 + overhead / (n₂ * (1 / c₁)) := by
    have : 0 ≤ overhead / (n₂ * (1 / c₁)) := div_nonneg ho0 hstep.le
    linarith
  rw [le_div_iff₀ hden_pos]
  have hprod_nonneg : 0 ≤ (c₁ / c₂) * (n₁ / n₂) := by positivity
  calc
    R * (1 + overhead / (n₂ * (1 / c₁)))
        ≤ (c₁ / c₂) * (n₁ / n₂) := by
          rcases le_total 0 R with hR0 | hR0
          · calc
              R * (1 + overhead / (n₂ * (1 / c₁))) ≤ R * (1 + δ) :=
                mul_le_mul_of_nonneg_left hden_le hR0
              _ = (1 + δ) * R := mul_comm _ _
              _ ≤ (c₁ / c₂) * (n₁ / n₂) := hR
          · exact (mul_nonpos_of_nonpos_of_nonneg hR0 hden_pos.le).trans hprod_nonneg

/-- Strict multiplicative lower bound on effective speedup under a relative overhead bound
`overhead ≤ δ * (n₂ * (1 / c₁))`: if `(1 + δ) * R < (c₁ / c₂) * (n₁ / n₂)`, then total speedup
strictly exceeds `R`. -/
theorem effectiveSpeedup_gt_of_relOverhead {c₁ c₂ n₁ n₂ overhead R δ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (ho0 : 0 ≤ overhead)
    (hR : (1 + δ) * R < (c₁ / c₂) * (n₁ / n₂)) (ho_le : overhead ≤ δ * (n₂ * (1 / c₁))) :
    R < effectiveSpeedup (totalRuntime n₁ (1 / c₂) 0) (totalRuntime n₂ (1 / c₁) overhead) := by
  rw [effectiveSpeedup_decomposition hc₁ hc₂ hn₂ ho0]
  have hstep : 0 < n₂ * (1 / c₁) := mul_pos hn₂ (one_div_pos.mpr hc₁)
  have hden_le : 1 + overhead / (n₂ * (1 / c₁)) ≤ 1 + δ := by
    gcongr
    exact (div_le_iff₀ hstep).mpr ho_le
  have hden_pos : 0 < 1 + overhead / (n₂ * (1 / c₁)) := by
    have : 0 ≤ overhead / (n₂ * (1 / c₁)) := div_nonneg ho0 hstep.le
    linarith
  rw [lt_div_iff₀ hden_pos]
  have hprod_pos : 0 < (c₁ / c₂) * (n₁ / n₂) := by positivity
  rcases le_total 0 R with hR0 | hR0
  · exact (mul_le_mul_of_nonneg_left hden_le hR0).trans_lt (by rw [mul_comm]; exact hR)
  · exact (mul_nonpos_of_nonpos_of_nonneg hR0 hden_pos.le).trans_lt hprod_pos

/-- Instantiation on the Intel Xeon Platinum 8480+ AVX-512 compute roofs: comparing IEEE FP16
throughput against FP64 throughput (ratio `4`), any reduction in nonlinear-solve work `n₂ < n₁`
with correction overhead strictly below `(n₁ - n₂) / computeRoof xeonPlatinum8480Plus 16` yields
effective speedup strictly above `4`. -/
theorem effectiveSpeedup_xeon8480_fp16_gt_four_of {n₁ n₂ overhead : ℝ} (hn₂ : 0 < n₂)
    (hn_lt : n₂ < n₁) (ho0 : 0 ≤ overhead)
    (ho_lt : overhead < (n₁ - n₂) / computeRoof xeonPlatinum8480Plus 16) :
    4 < effectiveSpeedup
      (totalRuntime n₁ (1 / computeRoof xeonPlatinum8480Plus 64) 0)
      (totalRuntime n₂ (1 / computeRoof xeonPlatinum8480Plus 16) overhead) := by
  have hc16 : 0 < computeRoof xeonPlatinum8480Plus 16 :=
    computeRoof_pos isValid_xeonPlatinum8480Plus (by norm_num)
  have hc64 : 0 < computeRoof xeonPlatinum8480Plus 64 :=
    computeRoof_pos isValid_xeonPlatinum8480Plus (by norm_num)
  have htp : 4 ≤ computeRoof xeonPlatinum8480Plus 16 / computeRoof xeonPlatinum8480Plus 64 := by
    rw [computeRoof_fp16_div_fp64 isValid_xeonPlatinum8480Plus]
  have hwork : 1 ≤ n₁ / n₂ := (one_le_div hn₂).mpr hn_lt.le
  exact effectiveSpeedup_gt_laneRatio_of hc16 hc64 (hn₂.trans hn_lt) hn₂ htp hwork ho0
    (lt_of_lt_of_le ho_lt (le_max_left _ _))

/-- Concrete Xeon Platinum 8480+ mixed-precision speedup witness reaching above `8×`: using
the `4×` AVX-512 FP16/FP64 compute roof ratio together with reduced Newton work (`n₁ = 9`,
`n₂ = 4`) and a `10%` correction overhead (`δ = 1 / 10`), the effective speedup strictly
exceeds `8`. -/
theorem effectiveSpeedup_xeon8480_fp16_gt_eight_witness :
    8 < effectiveSpeedup
      (totalRuntime 9 (1 / computeRoof xeonPlatinum8480Plus 64) 0)
      (totalRuntime 4 (1 / computeRoof xeonPlatinum8480Plus 16)
        ((1 / 10 : ℝ) * (4 * (1 / computeRoof xeonPlatinum8480Plus 16)))) := by
  have hc16 : 0 < computeRoof xeonPlatinum8480Plus 16 :=
    computeRoof_pos isValid_xeonPlatinum8480Plus (by norm_num)
  have hc64 : 0 < computeRoof xeonPlatinum8480Plus 64 :=
    computeRoof_pos isValid_xeonPlatinum8480Plus (by norm_num)
  refine effectiveSpeedup_gt_of_relOverhead hc16 hc64 (by norm_num) (by norm_num)
    (by positivity) ?_ (le_refl _)
  rw [computeRoof_fp16_div_fp64 isValid_xeonPlatinum8480Plus]
  norm_num

/-- Concrete combined-effect speedup witness reaching above `72×`: when reduced memory
traffic, cache residency, and hardware low-precision execution yield `c₁ = 40 * c₂` together
with halved nonlinear-solve work (`n₁ = 2`, `n₂ = 1`) and `10%` correction overhead
(`δ = 1 / 10`), the effective speedup strictly exceeds `72`. -/
theorem effectiveSpeedup_gt_seventyTwo_witness {c₂ : ℝ} (hc₂ : 0 < c₂) :
    72 < effectiveSpeedup
      (totalRuntime 2 (1 / c₂) 0)
      (totalRuntime 1 (1 / (40 * c₂)) ((1 / 10 : ℝ) * (1 * (1 / (40 * c₂))))) := by
  have hc₁ : 0 < 40 * c₂ := by positivity
  refine effectiveSpeedup_gt_of_relOverhead hc₁ hc₂ (by norm_num) (by norm_num)
    (by positivity) ?_ (le_refl _)
  rw [mul_div_cancel_right₀ _ hc₂.ne']
  norm_num

end SpeedupModel

end Papers.arxiv_2607_10967
