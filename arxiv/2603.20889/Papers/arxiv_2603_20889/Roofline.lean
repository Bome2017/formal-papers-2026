module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Thies, Melven Röhrig-Zöllner,
   "Implementation of QR factorization of tall and very skinny matrices on current GPUs",
   arXiv:2603.20889 (v1), https://arxiv.org/abs/2603.20889v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Roofline Performance Model and Kernel Intensity Bounds

This module formalizes the Roofline performance model, kernel arithmetic intensities, and
communication/operation bounds for tall-and-very-skinny matrix QR factorization on GPUs,
following Jonas Thies and Melven Röhrig-Zöllner, *Implementation of QR factorization of tall and
very skinny matrices on current GPUs* (`arXiv:2603.20889v1`, Sections 3 and 4).

## Main declarations

- **Roofline model**: `rooflinePerf`, `machineBalance`, `IsMemoryBound`, `IsComputeBound`,
  `arithmeticIntensity`, `rooflineTime`, regime characterizations
  (`rooflinePerf_eq_mul_of_isMemoryBound`, `rooflinePerf_eq_peak_of_isComputeBound`,
  `rooflinePerf_kink`), and `rooflineTime_eq_max`.
- **Kernel traffic and flop counts**: `fp64MatrixBytes`, `tsmttsmFlops`, `tsmRttsmRFlops`,
  `tsmmttsmmFlops`, `tsqrFlops`, their exact arithmetic intensity formulas (`n / 4`, `3 * n / 8`,
  `n / 2`, and `n / 4`), and their strict ordering for `m, n > 0`.
- **Algorithm-level comparisons**: leading-order byte and flop counts and Roofline execution times
  for Q-less TSQR, Q-less CholQR2, Q-less SVQB2, and naive Q-storing CholQR2, establishing the
  `1/2` and `1/4` memory-bound byte/time reductions and `1/3` compute-bound flop/time reductions.
- **Hardware instantiations**: `GpuSpec` instantiated on the NVIDIA H100 (measured mixbench
  bandwidth `2.15` TB/s and theoretical `3.4` TB/s), NVIDIA B100, AMD MI300X, and AMD MI350X, with
  machine balance bounds (`15 < M < 16` for measured H100), regime crossover proofs at `n = 32`
  and `n = 64`, and quantitative Roofline runtime bounds.

## Source correspondence

- `methodology_EP.tex` (Section 3, Eq. (1), lines 7–18): `rooflinePerf`, `machineBalance`,
  `IsMemoryBound`, `IsComputeBound`, `rooflinePerf_kink`, `rooflineTime_eq_max`.
- `methodology_EP.tex` (Section 3.1, lines 42–58): `fp64MatrixBytes`, `tsmttsmFlops`,
  `tsmRttsmRFlops`, `tsmmttsmmFlops`, `tsmttsmIntensity_eq`, `tsmRttsmRIntensity_eq`,
  `tsmmttsmmIntensity_eq`.
- `methodology_EP.tex` (Section 3.2, lines 126–136): `tsqrFlops`, `tsqrIntensity_eq`.
- `experimental_results_EP.tex` (Section 4, `gpu_table.tex`, Tables 1–2, Figs. 1–4):
  `qlessTsqrBytes`, `qlessCholQR2Bytes`, `qlessSVQB2Bytes`, `naiveCholQR2Bytes`,
  `GpuSpec`, `h100MeasuredGpuSpec`, `h100TheoreticalGpuSpec`, `b100GpuSpec`, `mi300xGpuSpec`,
  `mi350xGpuSpec`, and concrete H100 regime and runtime bounds.

## Formalization Notes

None. All Roofline formulas, arithmetic intensities, and regime inequalities are verified under
standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2603_20889

/-! ### 1. Roofline Performance Model -/

/-- The Roofline performance bound `min R_peak (I * b)` for a device with peak floating-point
throughput `peakFlops`, memory bandwidth `bandwidth`, and kernel arithmetic intensity
`intensity`. -/
def rooflinePerf (peakFlops bandwidth intensity : ℝ) : ℝ :=
  min peakFlops (intensity * bandwidth)

/-- The machine balance (ridge point) `R_peak / b` of a device with peak floating-point
throughput `peakFlops` and memory bandwidth `bandwidth`. -/
noncomputable def machineBalance (peakFlops bandwidth : ℝ) : ℝ :=
  peakFlops / bandwidth

/-- Predicate asserting that a kernel with arithmetic intensity `intensity` is memory-bound on
a device with peak performance `peakFlops` and memory bandwidth `bandwidth`, i.e., its intensity
lies strictly below the machine balance. -/
def IsMemoryBound (peakFlops bandwidth intensity : ℝ) : Prop :=
  intensity < machineBalance peakFlops bandwidth

/-- Predicate asserting that a kernel with arithmetic intensity `intensity` is compute-bound on
a device with peak performance `peakFlops` and memory bandwidth `bandwidth`, i.e., its intensity
is at least the machine balance. -/
def IsComputeBound (peakFlops bandwidth intensity : ℝ) : Prop :=
  machineBalance peakFlops bandwidth ≤ intensity

/-- Arithmetic (computational) intensity `flops / bytes` of a kernel performing `flops`
floating-point operations while transferring `bytes` bytes of memory. -/
noncomputable def arithmeticIntensity (flops bytes : ℝ) : ℝ :=
  flops / bytes

/-- Ideal Roofline execution time `flops / R_roof` for a kernel performing `flops`
floating-point operations and transferring `bytes` bytes of memory on a device with peak
performance `peakFlops` and memory bandwidth `bandwidth`. -/
noncomputable def rooflineTime (peakFlops bandwidth flops bytes : ℝ) : ℝ :=
  flops / rooflinePerf peakFlops bandwidth (arithmeticIntensity flops bytes)

/-- Unfolding equation for `rooflinePerf`. -/
theorem rooflinePerf_def (peakFlops bandwidth intensity : ℝ) :
    rooflinePerf peakFlops bandwidth intensity = min peakFlops (intensity * bandwidth) := rfl

/-- Unfolding equation for `machineBalance`. -/
theorem machineBalance_def (peakFlops bandwidth : ℝ) :
    machineBalance peakFlops bandwidth = peakFlops / bandwidth := rfl

/-- Unfolding equivalence for `IsMemoryBound`. -/
@[simp, grind =]
theorem isMemoryBound_iff (peakFlops bandwidth intensity : ℝ) :
    IsMemoryBound peakFlops bandwidth intensity ↔
      intensity < machineBalance peakFlops bandwidth := Iff.rfl

/-- Unfolding equivalence for `IsComputeBound`. -/
@[simp, grind =]
theorem isComputeBound_iff (peakFlops bandwidth intensity : ℝ) :
    IsComputeBound peakFlops bandwidth intensity ↔
      machineBalance peakFlops bandwidth ≤ intensity := Iff.rfl

/-- Unfolding equation for `arithmeticIntensity`. -/
theorem arithmeticIntensity_def (flops bytes : ℝ) :
    arithmeticIntensity flops bytes = flops / bytes := rfl

/-- Unfolding equation for `rooflineTime`. -/
theorem rooflineTime_def (peakFlops bandwidth flops bytes : ℝ) :
    rooflineTime peakFlops bandwidth flops bytes =
      flops / rooflinePerf peakFlops bandwidth (arithmeticIntensity flops bytes) := rfl

/-- A kernel is not memory-bound if and only if it is compute-bound. -/
theorem not_isMemoryBound_iff_isComputeBound (peakFlops bandwidth intensity : ℝ) :
    ¬ IsMemoryBound peakFlops bandwidth intensity ↔
      IsComputeBound peakFlops bandwidth intensity := by
  simp [not_lt]

/-- Every kernel is either memory-bound or compute-bound. -/
theorem isMemoryBound_or_isComputeBound (peakFlops bandwidth intensity : ℝ) :
    IsMemoryBound peakFlops bandwidth intensity ∨
      IsComputeBound peakFlops bandwidth intensity := by
  simpa using lt_or_ge intensity (machineBalance peakFlops bandwidth)

/-- For positive bandwidth, a kernel is memory-bound iff `intensity * bandwidth < peakFlops`. -/
theorem isMemoryBound_iff_mul_lt_peak {peakFlops bandwidth intensity : ℝ}
    (hb : 0 < bandwidth) :
    IsMemoryBound peakFlops bandwidth intensity ↔ intensity * bandwidth < peakFlops := by
  rw [isMemoryBound_iff, machineBalance_def, lt_div_iff₀ hb]

/-- For positive bandwidth, a kernel is compute-bound iff `peakFlops ≤ intensity * bandwidth`. -/
theorem isComputeBound_iff_peak_le_mul {peakFlops bandwidth intensity : ℝ}
    (hb : 0 < bandwidth) :
    IsComputeBound peakFlops bandwidth intensity ↔ peakFlops ≤ intensity * bandwidth := by
  rw [isComputeBound_iff, machineBalance_def, div_le_iff₀ hb]

/-- In the memory-bound regime (`0 < bandwidth`), Roofline performance equals
`intensity * bandwidth`. -/
theorem rooflinePerf_eq_mul_of_isMemoryBound {peakFlops bandwidth intensity : ℝ}
    (hb : 0 < bandwidth) (hmem : IsMemoryBound peakFlops bandwidth intensity) :
    rooflinePerf peakFlops bandwidth intensity = intensity * bandwidth := by
  rw [isMemoryBound_iff_mul_lt_peak hb] at hmem
  exact min_eq_right (le_of_lt hmem)

/-- In the compute-bound regime (`0 < bandwidth`), Roofline performance equals `peakFlops`. -/
theorem rooflinePerf_eq_peak_of_isComputeBound {peakFlops bandwidth intensity : ℝ}
    (hb : 0 < bandwidth) (hcomp : IsComputeBound peakFlops bandwidth intensity) :
    rooflinePerf peakFlops bandwidth intensity = peakFlops := by
  rw [isComputeBound_iff_peak_le_mul hb] at hcomp
  exact min_eq_left hcomp

/-- At the machine balance kink `intensity = peakFlops / bandwidth` (`0 < bandwidth`), the
memory and compute limits coincide at `peakFlops`. -/
theorem rooflinePerf_kink {peakFlops bandwidth : ℝ} (hb : 0 < bandwidth) :
    rooflinePerf peakFlops bandwidth (machineBalance peakFlops bandwidth) = peakFlops := by
  apply rooflinePerf_eq_peak_of_isComputeBound hb
  simp

/-- Roofline performance never exceeds peak floating-point throughput. -/
theorem rooflinePerf_le_peak (peakFlops bandwidth intensity : ℝ) :
    rooflinePerf peakFlops bandwidth intensity ≤ peakFlops :=
  min_le_left _ _

/-- Roofline performance never exceeds the memory-bandwidth ceiling `intensity * bandwidth`. -/
theorem rooflinePerf_le_mul (peakFlops bandwidth intensity : ℝ) :
    rooflinePerf peakFlops bandwidth intensity ≤ intensity * bandwidth :=
  min_le_right _ _

/-- Roofline performance is strictly positive when peak throughput, bandwidth, and intensity are
all strictly positive. -/
theorem rooflinePerf_pos {peakFlops bandwidth intensity : ℝ}
    (hp : 0 < peakFlops) (hb : 0 < bandwidth) (hi : 0 < intensity) :
    0 < rooflinePerf peakFlops bandwidth intensity :=
  lt_min hp (mul_pos hi hb)

/-- Roofline performance is monotone nondecreasing in arithmetic intensity for `0 ≤ bandwidth`. -/
theorem rooflinePerf_monotone_intensity {peakFlops bandwidth i₁ i₂ : ℝ}
    (hb : 0 ≤ bandwidth) (hi : i₁ ≤ i₂) :
    rooflinePerf peakFlops bandwidth i₁ ≤ rooflinePerf peakFlops bandwidth i₂ :=
  min_le_min_left peakFlops (mul_le_mul_of_nonneg_right hi hb)

/-- In the memory-bound regime, Roofline execution time equals the memory transfer time
`bytes / bandwidth`. -/
theorem rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound
    {peakFlops bandwidth flops bytes : ℝ}
    (hf : 0 < flops) (hbytes : 0 < bytes) (hb : 0 < bandwidth)
    (hmem : IsMemoryBound peakFlops bandwidth (arithmeticIntensity flops bytes)) :
    rooflineTime peakFlops bandwidth flops bytes = bytes / bandwidth := by
  rw [rooflineTime_def, rooflinePerf_eq_mul_of_isMemoryBound hb hmem, arithmeticIntensity_def]
  have hf_ne : flops ≠ 0 := ne_of_gt hf
  have hbytes_ne : bytes ≠ 0 := ne_of_gt hbytes
  have hb_ne : bandwidth ≠ 0 := ne_of_gt hb
  field_simp

/-- In the compute-bound regime, Roofline execution time equals the arithmetic time
`flops / peakFlops`. -/
theorem rooflineTime_eq_flops_div_peak_of_isComputeBound
    {peakFlops bandwidth flops bytes : ℝ}
    (hb : 0 < bandwidth)
    (hcomp : IsComputeBound peakFlops bandwidth (arithmeticIntensity flops bytes)) :
    rooflineTime peakFlops bandwidth flops bytes = flops / peakFlops := by
  rw [rooflineTime_def, rooflinePerf_eq_peak_of_isComputeBound hb hcomp]

/-- For positive work (`0 < flops`), positive data volume (`0 < bytes`), and positive hardware
rates (`0 < peakFlops`, `0 < bandwidth`), the Roofline execution time equals
`max (flops / peakFlops) (bytes / bandwidth)`. -/
theorem rooflineTime_eq_max {peakFlops bandwidth flops bytes : ℝ}
    (hf : 0 < flops) (hbytes : 0 < bytes) (hp : 0 < peakFlops) (hb : 0 < bandwidth) :
    rooflineTime peakFlops bandwidth flops bytes =
      max (flops / peakFlops) (bytes / bandwidth) := by
  rcases isMemoryBound_or_isComputeBound peakFlops bandwidth
      (arithmeticIntensity flops bytes) with hmem | hcomp
  · rw [rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound hf hbytes hb hmem]
    have hlt : flops / bytes < peakFlops / bandwidth := by
      simpa [IsMemoryBound, arithmeticIntensity, machineBalance] using hmem
    have hle : flops / peakFlops ≤ bytes / bandwidth := by
      rw [div_le_div_iff₀ hp hb]
      rw [div_lt_div_iff₀ hbytes hb] at hlt
      have hmul : flops * bandwidth ≤ bytes * peakFlops := by linarith
      linarith [mul_comm bytes peakFlops]
    exact (max_eq_right hle).symm
  · rw [rooflineTime_eq_flops_div_peak_of_isComputeBound hb hcomp]
    have hge : peakFlops / bandwidth ≤ flops / bytes := by
      simpa [IsComputeBound, arithmeticIntensity, machineBalance] using hcomp
    have hle : bytes / bandwidth ≤ flops / peakFlops := by
      rw [div_le_div_iff₀ hb hp]
      rw [div_le_div_iff₀ hb hbytes] at hge
      linarith [mul_comm bytes peakFlops]
    exact (max_eq_left hle).symm

/-- Roofline execution time is nonnegative whenever `0 ≤ flops` and `0 ≤ peakFlops` and
`0 ≤ bandwidth` and `0 ≤ bytes`. -/
theorem rooflineTime_nonneg {peakFlops bandwidth flops bytes : ℝ}
    (hf : 0 ≤ flops) (hbytes : 0 ≤ bytes) (hp : 0 ≤ peakFlops) (hb : 0 ≤ bandwidth) :
    0 ≤ rooflineTime peakFlops bandwidth flops bytes := by
  rw [rooflineTime_def]
  have hi : 0 ≤ arithmeticIntensity flops bytes := div_nonneg hf hbytes
  have hr : 0 ≤ rooflinePerf peakFlops bandwidth (arithmeticIntensity flops bytes) :=
    le_min hp (mul_nonneg hi hb)
  exact div_nonneg hf hr

/-! ### 2. Kernel Memory Traffic, Flops, and Arithmetic Intensities -/

/-- Double-precision (FP64, 8 bytes/entry) global memory footprint `8 m n` (in bytes). -/
def fp64MatrixBytes (m n : ℕ) : ℝ := 8 * (m : ℝ) * (n : ℝ)

/-- Leading-order FP64 flops `2 m n²` for `Xᵀ X` (`tsmttsm`) on an `m × n` matrix `X`. -/
def tsmttsmFlops (m n : ℕ) : ℝ := 2 * (m : ℝ) * (n : ℝ) ^ 2

/-- Leading-order FP64 flops `3 m n²` for `(X R⁻¹)ᵀ (X R⁻¹)` (`tsmRttsmR`). -/
def tsmRttsmRFlops (m n : ℕ) : ℝ := 3 * (m : ℝ) * (n : ℝ) ^ 2

/-- Leading-order FP64 flops `4 m n²` for `(X B)ᵀ (X B)` (`tsmmttsmm`). -/
def tsmmttsmmFlops (m n : ℕ) : ℝ := 4 * (m : ℝ) * (n : ℝ) ^ 2

/-- Leading-order FP64 flops `2 m n²` for Q-less Householder TSQR (`Qless_hhTSQR`). -/
def tsqrFlops (m n : ℕ) : ℝ := 2 * (m : ℝ) * (n : ℝ) ^ 2

/-- Arithmetic intensity of the `tsmttsm` kernel (`Xᵀ X`) on an `m × n` FP64 matrix. -/
noncomputable def tsmttsmIntensity (m n : ℕ) : ℝ :=
  arithmeticIntensity (tsmttsmFlops m n) (fp64MatrixBytes m n)

/-- Arithmetic intensity of the `tsmRttsmR` kernel (`(X R⁻¹)ᵀ (X R⁻¹)`) on an `m × n` FP64
matrix. -/
noncomputable def tsmRttsmRIntensity (m n : ℕ) : ℝ :=
  arithmeticIntensity (tsmRttsmRFlops m n) (fp64MatrixBytes m n)

/-- Arithmetic intensity of the `tsmmttsmm` kernel (`(X B)ᵀ (X B)`) on an `m × n` FP64
matrix. -/
noncomputable def tsmmttsmmIntensity (m n : ℕ) : ℝ :=
  arithmeticIntensity (tsmmttsmmFlops m n) (fp64MatrixBytes m n)

/-- Arithmetic intensity of Q-less Householder TSQR on an `m × n` FP64 matrix. -/
noncomputable def tsqrIntensity (m n : ℕ) : ℝ :=
  arithmeticIntensity (tsqrFlops m n) (fp64MatrixBytes m n)

/-- For `0 < m` and `0 < n`, `fp64MatrixBytes m n` is strictly positive. -/
theorem fp64MatrixBytes_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : 0 < fp64MatrixBytes m n := by
  unfold fp64MatrixBytes; positivity

/-- For `0 < m` and `0 < n`, the arithmetic intensity of `tsmttsm` equals `n / 4` flops/byte. -/
theorem tsmttsmIntensity_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    arithmeticIntensity (tsmttsmFlops m n) (fp64MatrixBytes m n) = (n : ℝ) / 4 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold arithmeticIntensity tsmttsmFlops fp64MatrixBytes; field_simp; ring

/-- For `0 < m` and `0 < n`, the arithmetic intensity of `tsmRttsmR` equals `3 * n / 8`
flops/byte. -/
theorem tsmRttsmRIntensity_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    arithmeticIntensity (tsmRttsmRFlops m n) (fp64MatrixBytes m n) = 3 * (n : ℝ) / 8 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold arithmeticIntensity tsmRttsmRFlops fp64MatrixBytes; field_simp

/-- For `0 < m` and `0 < n`, the arithmetic intensity of `tsmmttsmm` equals `n / 2`
flops/byte. -/
theorem tsmmttsmmIntensity_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    arithmeticIntensity (tsmmttsmmFlops m n) (fp64MatrixBytes m n) = (n : ℝ) / 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold arithmeticIntensity tsmmttsmmFlops fp64MatrixBytes; field_simp; ring

/-- For `0 < m` and `0 < n`, the arithmetic intensity of Q-less Householder TSQR equals `n / 4`
flops/byte. -/
theorem tsqrIntensity_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    arithmeticIntensity (tsqrFlops m n) (fp64MatrixBytes m n) = (n : ℝ) / 4 :=
  tsmttsmIntensity_eq hm hn

/-- Q-less Householder TSQR has the same arithmetic intensity as `tsmttsm`. -/
theorem tsqrIntensity_eq_tsmttsmIntensity (m n : ℕ) :
    arithmeticIntensity (tsqrFlops m n) (fp64MatrixBytes m n) =
      arithmeticIntensity (tsmttsmFlops m n) (fp64MatrixBytes m n) :=
  rfl

/-- For `0 < m` and `0 < n`, `tsmttsm` has strictly lower arithmetic intensity than
`tsmRttsmR`. -/
theorem tsmttsmIntensity_lt_tsmRttsmRIntensity {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    arithmeticIntensity (tsmttsmFlops m n) (fp64MatrixBytes m n) <
      arithmeticIntensity (tsmRttsmRFlops m n) (fp64MatrixBytes m n) := by
  rw [tsmttsmIntensity_eq hm hn, tsmRttsmRIntensity_eq hm hn]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  linarith

/-- For `0 < m` and `0 < n`, `tsmRttsmR` has strictly lower arithmetic intensity than
`tsmmttsmm`. -/
theorem tsmRttsmRIntensity_lt_tsmmttsmmIntensity {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    arithmeticIntensity (tsmRttsmRFlops m n) (fp64MatrixBytes m n) <
      arithmeticIntensity (tsmmttsmmFlops m n) (fp64MatrixBytes m n) := by
  rw [tsmRttsmRIntensity_eq hm hn, tsmmttsmmIntensity_eq hm hn]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  linarith

/-! ### 3. Algorithm-Level Transfer, Flop, and Roofline Runtime Comparison -/

/-- Leading-order global memory traffic `8 m n` (in bytes) of Q-less Householder TSQR. -/
def qlessTsqrBytes (m n : ℕ) : ℝ := fp64MatrixBytes m n

/-- Leading-order FP64 floating-point operations `2 m n²` of Q-less Householder TSQR. -/
def qlessTsqrFlops (m n : ℕ) : ℝ := tsqrFlops m n

/-- Leading-order global memory traffic `16 m n` (in bytes) of Q-less CholQR2 (two reads of
`X`). -/
def qlessCholQR2Bytes (m n : ℕ) : ℝ := 2 * fp64MatrixBytes m n

/-- Leading-order FP64 floating-point operations `5 m n²` (`2 m n² + 3 m n²`) of Q-less
CholQR2. -/
def qlessCholQR2Flops (m n : ℕ) : ℝ := tsmttsmFlops m n + tsmRttsmRFlops m n

/-- Leading-order global memory traffic `16 m n` (in bytes) of Q-less SVQB2 (two reads of `X`). -/
def qlessSVQB2Bytes (m n : ℕ) : ℝ := 2 * fp64MatrixBytes m n

/-- Leading-order FP64 floating-point operations `6 m n²` (`2 m n² + 4 m n²`) of Q-less SVQB2. -/
def qlessSVQB2Flops (m n : ℕ) : ℝ := tsmttsmFlops m n + tsmmttsmmFlops m n

/-- Leading-order global memory traffic `32 m n` (in bytes) of naive Q-storing CholQR2 (reading
`X`, writing `Q`, and reading `Q` twice). -/
def naiveCholQR2Bytes (m n : ℕ) : ℝ := 4 * fp64MatrixBytes m n

/-- Leading-order FP64 floating-point operations `6 m n²` (`2 m n² + 2 m n² + 2 m n²`) of naive
Q-storing CholQR2. -/
def naiveCholQR2Flops (m n : ℕ) : ℝ := 3 * tsmttsmFlops m n

/-- Closed-form expression `5 m n²` for `qlessCholQR2Flops m n`. -/
theorem qlessCholQR2Flops_eq (m n : ℕ) : qlessCholQR2Flops m n = 5 * (m : ℝ) * (n : ℝ) ^ 2 := by
  unfold qlessCholQR2Flops tsmttsmFlops tsmRttsmRFlops; ring

/-- Closed-form expression `6 m n²` for `qlessSVQB2Flops m n`. -/
theorem qlessSVQB2Flops_eq (m n : ℕ) : qlessSVQB2Flops m n = 6 * (m : ℝ) * (n : ℝ) ^ 2 := by
  unfold qlessSVQB2Flops tsmttsmFlops tsmmttsmmFlops; ring

/-- Closed-form expression `6 m n²` for `naiveCholQR2Flops m n`. -/
theorem naiveCholQR2Flops_eq (m n : ℕ) : naiveCholQR2Flops m n = 6 * (m : ℝ) * (n : ℝ) ^ 2 := by
  unfold naiveCholQR2Flops tsmttsmFlops; ring

/-- Q-less TSQR transfers half the global memory bytes of Q-less CholQR2. -/
theorem qlessTsqrBytes_eq_half_qlessCholQR2Bytes (m n : ℕ) :
    qlessTsqrBytes m n = (1 / 2) * qlessCholQR2Bytes m n := by
  unfold qlessTsqrBytes qlessCholQR2Bytes; ring

/-- Q-less TSQR transfers half the global memory bytes of Q-less SVQB2. -/
theorem qlessTsqrBytes_eq_half_qlessSVQB2Bytes (m n : ℕ) :
    qlessTsqrBytes m n = (1 / 2) * qlessSVQB2Bytes m n := by
  unfold qlessTsqrBytes qlessSVQB2Bytes; ring

/-- Q-less TSQR transfers one quarter of the global memory bytes of naive Q-storing CholQR2. -/
theorem qlessTsqrBytes_eq_quarter_naiveCholQR2Bytes (m n : ℕ) :
    qlessTsqrBytes m n = (1 / 4) * naiveCholQR2Bytes m n := by
  unfold qlessTsqrBytes naiveCholQR2Bytes; ring

/-- Q-less TSQR performs two fifths of the FP64 operations of Q-less CholQR2. -/
theorem qlessTsqrFlops_eq_two_fifths_qlessCholQR2Flops (m n : ℕ) :
    qlessTsqrFlops m n = (2 / 5) * qlessCholQR2Flops m n := by
  rw [qlessCholQR2Flops_eq]; unfold qlessTsqrFlops tsqrFlops; ring

/-- Q-less TSQR performs one third of the FP64 operations of Q-less SVQB2. -/
theorem qlessTsqrFlops_eq_third_qlessSVQB2Flops (m n : ℕ) :
    qlessTsqrFlops m n = (1 / 3) * qlessSVQB2Flops m n := by
  rw [qlessSVQB2Flops_eq]; unfold qlessTsqrFlops tsqrFlops; ring

/-- Q-less TSQR performs one third of the FP64 operations of naive Q-storing CholQR2. -/
theorem qlessTsqrFlops_eq_third_naiveCholQR2Flops (m n : ℕ) :
    qlessTsqrFlops m n = (1 / 3) * naiveCholQR2Flops m n := by
  rw [naiveCholQR2Flops_eq]; unfold qlessTsqrFlops tsqrFlops; ring

/-- In the memory-bound regime (`0 < m`, `0 < n`, `0 < bandwidth`), Q-less TSQR has half the
Roofline runtime of Q-less CholQR2. -/
theorem rooflineTime_tsqr_eq_half_qlessCholQR2_of_isMemoryBound
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hb : 0 < bandwidth)
    (h1 : IsMemoryBound peakFlops bandwidth
      (arithmeticIntensity (qlessTsqrFlops m n) (qlessTsqrBytes m n)))
    (h2 : IsMemoryBound peakFlops bandwidth
      (arithmeticIntensity (qlessCholQR2Flops m n) (qlessCholQR2Bytes m n))) :
    rooflineTime peakFlops bandwidth (qlessTsqrFlops m n) (qlessTsqrBytes m n) =
      (1 / 2) * rooflineTime peakFlops bandwidth
        (qlessCholQR2Flops m n) (qlessCholQR2Bytes m n) := by
  have hbytes : 0 < fp64MatrixBytes m n := fp64MatrixBytes_pos hm hn
  have hf1 : 0 < qlessTsqrFlops m n := by unfold qlessTsqrFlops tsqrFlops; positivity
  have hb1 : 0 < qlessTsqrBytes m n := hbytes
  have hf2 : 0 < qlessCholQR2Flops m n := by rw [qlessCholQR2Flops_eq]; positivity
  have hb2 : 0 < qlessCholQR2Bytes m n := by unfold qlessCholQR2Bytes; linarith
  rw [rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound hf1 hb1 hb h1,
    rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound hf2 hb2 hb h2,
    qlessTsqrBytes_eq_half_qlessCholQR2Bytes]; ring

/-- In the memory-bound regime (`0 < m`, `0 < n`, `0 < bandwidth`), Q-less TSQR has half the
Roofline runtime of Q-less SVQB2. -/
theorem rooflineTime_tsqr_eq_half_qlessSVQB2_of_isMemoryBound
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hb : 0 < bandwidth)
    (h1 : IsMemoryBound peakFlops bandwidth
      (arithmeticIntensity (qlessTsqrFlops m n) (qlessTsqrBytes m n)))
    (h2 : IsMemoryBound peakFlops bandwidth
      (arithmeticIntensity (qlessSVQB2Flops m n) (qlessSVQB2Bytes m n))) :
    rooflineTime peakFlops bandwidth (qlessTsqrFlops m n) (qlessTsqrBytes m n) =
      (1 / 2) * rooflineTime peakFlops bandwidth
        (qlessSVQB2Flops m n) (qlessSVQB2Bytes m n) := by
  have hbytes : 0 < fp64MatrixBytes m n := fp64MatrixBytes_pos hm hn
  have hf1 : 0 < qlessTsqrFlops m n := by unfold qlessTsqrFlops tsqrFlops; positivity
  have hb1 : 0 < qlessTsqrBytes m n := hbytes
  have hf2 : 0 < qlessSVQB2Flops m n := by rw [qlessSVQB2Flops_eq]; positivity
  have hb2 : 0 < qlessSVQB2Bytes m n := by unfold qlessSVQB2Bytes; linarith
  rw [rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound hf1 hb1 hb h1,
    rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound hf2 hb2 hb h2,
    qlessTsqrBytes_eq_half_qlessSVQB2Bytes]; ring

/-- In the memory-bound regime (`0 < m`, `0 < n`, `0 < bandwidth`), Q-less TSQR has one quarter
the Roofline runtime of naive Q-storing CholQR2. -/
theorem rooflineTime_tsqr_eq_quarter_naive_of_isMemoryBound
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hb : 0 < bandwidth)
    (h1 : IsMemoryBound peakFlops bandwidth
      (arithmeticIntensity (qlessTsqrFlops m n) (qlessTsqrBytes m n)))
    (h2 : IsMemoryBound peakFlops bandwidth
      (arithmeticIntensity (naiveCholQR2Flops m n) (naiveCholQR2Bytes m n))) :
    rooflineTime peakFlops bandwidth (qlessTsqrFlops m n) (qlessTsqrBytes m n) =
      (1 / 4) * rooflineTime peakFlops bandwidth
        (naiveCholQR2Flops m n) (naiveCholQR2Bytes m n) := by
  have hbytes : 0 < fp64MatrixBytes m n := fp64MatrixBytes_pos hm hn
  have hf1 : 0 < qlessTsqrFlops m n := by unfold qlessTsqrFlops tsqrFlops; positivity
  have hb1 : 0 < qlessTsqrBytes m n := hbytes
  have hf2 : 0 < naiveCholQR2Flops m n := by rw [naiveCholQR2Flops_eq]; positivity
  have hb2 : 0 < naiveCholQR2Bytes m n := by unfold naiveCholQR2Bytes; linarith
  rw [rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound hf1 hb1 hb h1,
    rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound hf2 hb2 hb h2,
    qlessTsqrBytes_eq_quarter_naiveCholQR2Bytes]; ring

/-- In the compute-bound regime (`0 < bandwidth`), Q-less TSQR has one third the Roofline
runtime of Q-less SVQB2. -/
theorem rooflineTime_tsqr_eq_third_qlessSVQB2_of_isComputeBound
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hb : 0 < bandwidth)
    (h1 : IsComputeBound peakFlops bandwidth
      (arithmeticIntensity (qlessTsqrFlops m n) (qlessTsqrBytes m n)))
    (h2 : IsComputeBound peakFlops bandwidth
      (arithmeticIntensity (qlessSVQB2Flops m n) (qlessSVQB2Bytes m n))) :
    rooflineTime peakFlops bandwidth (qlessTsqrFlops m n) (qlessTsqrBytes m n) =
      (1 / 3) * rooflineTime peakFlops bandwidth
        (qlessSVQB2Flops m n) (qlessSVQB2Bytes m n) := by
  rw [rooflineTime_eq_flops_div_peak_of_isComputeBound hb h1,
    rooflineTime_eq_flops_div_peak_of_isComputeBound hb h2,
    qlessTsqrFlops_eq_third_qlessSVQB2Flops]; ring

/-- In the compute-bound regime (`0 < bandwidth`), Q-less TSQR has one third the Roofline
runtime of naive Q-storing CholQR2. -/
theorem rooflineTime_tsqr_eq_third_naive_of_isComputeBound
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hb : 0 < bandwidth)
    (h1 : IsComputeBound peakFlops bandwidth
      (arithmeticIntensity (qlessTsqrFlops m n) (qlessTsqrBytes m n)))
    (h2 : IsComputeBound peakFlops bandwidth
      (arithmeticIntensity (naiveCholQR2Flops m n) (naiveCholQR2Bytes m n))) :
    rooflineTime peakFlops bandwidth (qlessTsqrFlops m n) (qlessTsqrBytes m n) =
      (1 / 3) * rooflineTime peakFlops bandwidth
        (naiveCholQR2Flops m n) (naiveCholQR2Bytes m n) := by
  rw [rooflineTime_eq_flops_div_peak_of_isComputeBound hb h1,
    rooflineTime_eq_flops_div_peak_of_isComputeBound hb h2,
    qlessTsqrFlops_eq_third_naiveCholQR2Flops]; ring

/-- In the compute-bound regime (`0 < bandwidth`), Q-less SVQB2 and naive Q-storing CholQR2
have identical Roofline execution time. -/
theorem rooflineTime_qlessSVQB2_eq_naive_of_isComputeBound
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hb : 0 < bandwidth)
    (h1 : IsComputeBound peakFlops bandwidth
      (arithmeticIntensity (qlessSVQB2Flops m n) (qlessSVQB2Bytes m n)))
    (h2 : IsComputeBound peakFlops bandwidth
      (arithmeticIntensity (naiveCholQR2Flops m n) (naiveCholQR2Bytes m n))) :
    rooflineTime peakFlops bandwidth (qlessSVQB2Flops m n) (qlessSVQB2Bytes m n) =
      rooflineTime peakFlops bandwidth (naiveCholQR2Flops m n) (naiveCholQR2Bytes m n) := by
  rw [rooflineTime_eq_flops_div_peak_of_isComputeBound hb h1,
    rooflineTime_eq_flops_div_peak_of_isComputeBound hb h2,
    qlessSVQB2Flops_eq, naiveCholQR2Flops_eq]

/-- Monotonicity of `rooflineTime` in floating-point operations and memory traffic. -/
private theorem rooflineTime_le_of_le
    {peakFlops bandwidth f₁ f₂ b₁ b₂ : ℝ}
    (hp : 0 < peakFlops) (hb : 0 < bandwidth)
    (hf1 : 0 ≤ f₁) (hf12 : f₁ ≤ f₂) (hb1 : 0 ≤ b₁) (hb12 : b₁ ≤ b₂)
    (hpos : 0 < f₁ → 0 < b₁) :
    rooflineTime peakFlops bandwidth f₁ b₁ ≤ rooflineTime peakFlops bandwidth f₂ b₂ := by
  rcases eq_or_lt_of_le hf1 with rfl | hf1_pos
  · simp only [rooflineTime, zero_div]
    exact rooflineTime_nonneg hf12 (le_trans hb1 hb12) (le_of_lt hp) (le_of_lt hb)
  · have hb1_pos : 0 < b₁ := hpos hf1_pos
    have hf2_pos : 0 < f₂ := lt_of_lt_of_le hf1_pos hf12
    have hb2_pos : 0 < b₂ := lt_of_lt_of_le hb1_pos hb12
    rw [rooflineTime_eq_max hf1_pos hb1_pos hp hb, rooflineTime_eq_max hf2_pos hb2_pos hp hb]
    exact max_le_max (div_le_div_of_nonneg_right hf12 (le_of_lt hp))
      (div_le_div_of_nonneg_right hb12 (le_of_lt hb))

/-- Positive TSQR flop count implies positive TSQR byte traffic. -/
private theorem qlessTsqrBytes_pos_of_flops_pos {m n : ℕ}
    (hf : 0 < qlessTsqrFlops m n) : 0 < qlessTsqrBytes m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [qlessTsqrFlops, tsqrFlops] at hf
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [qlessTsqrFlops, tsqrFlops] at hf
  exact fp64MatrixBytes_pos hm hn

/-- Across all regimes (`0 < peakFlops`, `0 < bandwidth`), Q-less TSQR Roofline runtime is at
most Q-less CholQR2 Roofline runtime. -/
theorem rooflineTime_tsqr_le_rooflineTime_qlessCholQR2
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hp : 0 < peakFlops) (hb : 0 < bandwidth) :
    rooflineTime peakFlops bandwidth (qlessTsqrFlops m n) (qlessTsqrBytes m n) ≤
      rooflineTime peakFlops bandwidth (qlessCholQR2Flops m n) (qlessCholQR2Bytes m n) := by
  refine rooflineTime_le_of_le hp hb (by unfold qlessTsqrFlops tsqrFlops; positivity) ?_
    (by unfold qlessTsqrBytes fp64MatrixBytes; positivity) ?_ qlessTsqrBytes_pos_of_flops_pos
  · have hmn : 0 ≤ (m : ℝ) * (n : ℝ) ^ 2 := by positivity
    rw [qlessTsqrFlops_eq_two_fifths_qlessCholQR2Flops, qlessCholQR2Flops_eq]; linarith
  · have hbytes : 0 ≤ fp64MatrixBytes m n := by unfold fp64MatrixBytes; positivity
    rw [qlessTsqrBytes_eq_half_qlessCholQR2Bytes]; unfold qlessCholQR2Bytes; linarith

/-- Across all regimes (`0 < peakFlops`, `0 < bandwidth`), Q-less TSQR Roofline runtime is at
most Q-less SVQB2 Roofline runtime. -/
theorem rooflineTime_tsqr_le_rooflineTime_qlessSVQB2
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hp : 0 < peakFlops) (hb : 0 < bandwidth) :
    rooflineTime peakFlops bandwidth (qlessTsqrFlops m n) (qlessTsqrBytes m n) ≤
      rooflineTime peakFlops bandwidth (qlessSVQB2Flops m n) (qlessSVQB2Bytes m n) := by
  refine rooflineTime_le_of_le hp hb (by unfold qlessTsqrFlops tsqrFlops; positivity) ?_
    (by unfold qlessTsqrBytes fp64MatrixBytes; positivity) ?_ qlessTsqrBytes_pos_of_flops_pos
  · have hmn : 0 ≤ (m : ℝ) * (n : ℝ) ^ 2 := by positivity
    rw [qlessTsqrFlops_eq_third_qlessSVQB2Flops, qlessSVQB2Flops_eq]; linarith
  · have hbytes : 0 ≤ fp64MatrixBytes m n := by unfold fp64MatrixBytes; positivity
    rw [qlessTsqrBytes_eq_half_qlessSVQB2Bytes]; unfold qlessSVQB2Bytes; linarith

/-- Across all regimes (`0 < peakFlops`, `0 < bandwidth`), Q-less TSQR Roofline runtime is at
most naive Q-storing CholQR2 Roofline runtime. -/
theorem rooflineTime_tsqr_le_rooflineTime_naive
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hp : 0 < peakFlops) (hb : 0 < bandwidth) :
    rooflineTime peakFlops bandwidth (qlessTsqrFlops m n) (qlessTsqrBytes m n) ≤
      rooflineTime peakFlops bandwidth (naiveCholQR2Flops m n) (naiveCholQR2Bytes m n) := by
  refine rooflineTime_le_of_le hp hb (by unfold qlessTsqrFlops tsqrFlops; positivity) ?_
    (by unfold qlessTsqrBytes fp64MatrixBytes; positivity) ?_ qlessTsqrBytes_pos_of_flops_pos
  · have hmn : 0 ≤ (m : ℝ) * (n : ℝ) ^ 2 := by positivity
    rw [qlessTsqrFlops_eq_third_naiveCholQR2Flops, naiveCholQR2Flops_eq]; linarith
  · have hbytes : 0 ≤ fp64MatrixBytes m n := by unfold fp64MatrixBytes; positivity
    rw [qlessTsqrBytes_eq_quarter_naiveCholQR2Bytes]; unfold naiveCholQR2Bytes; linarith

/-- Multi-pass Roofline runtime `t_{XᵀX} + t_{(XM)ᵀ(XM)}` of Q-less SVQB2, summing the
individual kernel Roofline limits of the two passes. -/
noncomputable def qlessSVQB2MultiPassTime (peakFlops bandwidth : ℝ) (m n : ℕ) : ℝ :=
  rooflineTime peakFlops bandwidth (tsmttsmFlops m n) (fp64MatrixBytes m n) +
    rooflineTime peakFlops bandwidth (tsmmttsmmFlops m n) (fp64MatrixBytes m n)

/-- Multi-pass Roofline runtime `t_{XᵀX} + t_{XM} + t_{XᵀX}` of naive Q-storing CholQR2,
summing the individual kernel Roofline limits of the three passes. -/
noncomputable def naiveCholQR2MultiPassTime (peakFlops bandwidth : ℝ) (m n : ℕ) : ℝ :=
  rooflineTime peakFlops bandwidth (tsmttsmFlops m n) (fp64MatrixBytes m n) +
    rooflineTime peakFlops bandwidth (tsmttsmFlops m n) (2 * fp64MatrixBytes m n) +
    rooflineTime peakFlops bandwidth (tsmttsmFlops m n) (fp64MatrixBytes m n)

/-- Across all regimes (`0 < peakFlops`, `0 < bandwidth`), Q-less TSQR Roofline runtime is at
most the two-pass Roofline runtime of Q-less SVQB2. -/
theorem rooflineTime_tsqr_le_qlessSVQB2MultiPassTime
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hp : 0 < peakFlops) (hb : 0 < bandwidth) :
    rooflineTime peakFlops bandwidth (qlessTsqrFlops m n) (qlessTsqrBytes m n) ≤
      qlessSVQB2MultiPassTime peakFlops bandwidth m n := by
  have h1 : rooflineTime peakFlops bandwidth (qlessTsqrFlops m n) (qlessTsqrBytes m n) =
      rooflineTime peakFlops bandwidth (tsmttsmFlops m n) (fp64MatrixBytes m n) := rfl
  have h2 : 0 ≤ rooflineTime peakFlops bandwidth (tsmmttsmmFlops m n) (fp64MatrixBytes m n) := by
    apply rooflineTime_nonneg _ _ (le_of_lt hp) (le_of_lt hb)
    · unfold tsmmttsmmFlops; positivity
    · unfold fp64MatrixBytes; positivity
  unfold qlessSVQB2MultiPassTime
  linarith

/-- Across all regimes (`0 < peakFlops`, `0 < bandwidth`), the two-pass Roofline runtime of
Q-less SVQB2 is at most the three-pass Roofline runtime of naive Q-storing CholQR2. -/
theorem qlessSVQB2MultiPassTime_le_naiveCholQR2MultiPassTime
    {peakFlops bandwidth : ℝ} {m n : ℕ}
    (hp : 0 < peakFlops) (hb : 0 < bandwidth) :
    qlessSVQB2MultiPassTime peakFlops bandwidth m n ≤
      naiveCholQR2MultiPassTime peakFlops bandwidth m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [qlessSVQB2MultiPassTime, naiveCholQR2MultiPassTime, rooflineTime,
      tsmttsmFlops, tsmmttsmmFlops]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [qlessSVQB2MultiPassTime, naiveCholQR2MultiPassTime, rooflineTime,
      tsmttsmFlops, tsmmttsmmFlops]
  have hf_mm : 0 < tsmmttsmmFlops m n := by unfold tsmmttsmmFlops; positivity
  have hf_tsm : 0 < tsmttsmFlops m n := by unfold tsmttsmFlops; positivity
  have hbytes : 0 < fp64MatrixBytes m n := fp64MatrixBytes_pos hm hn
  have hbytes2 : 0 < 2 * fp64MatrixBytes m n := by linarith
  have hmid : rooflineTime peakFlops bandwidth (tsmmttsmmFlops m n) (fp64MatrixBytes m n) ≤
      rooflineTime peakFlops bandwidth (tsmttsmFlops m n) (2 * fp64MatrixBytes m n) +
        rooflineTime peakFlops bandwidth (tsmttsmFlops m n) (fp64MatrixBytes m n) := by
    rw [rooflineTime_eq_max hf_mm hbytes hp hb,
      rooflineTime_eq_max hf_tsm hbytes2 hp hb,
      rooflineTime_eq_max hf_tsm hbytes hp hb]
    have hfl : tsmmttsmmFlops m n / peakFlops =
        tsmttsmFlops m n / peakFlops + tsmttsmFlops m n / peakFlops := by
      unfold tsmmttsmmFlops tsmttsmFlops; ring
    have hnonneg : 0 ≤ max (tsmttsmFlops m n / peakFlops)
        ((2 * fp64MatrixBytes m n) / bandwidth) :=
      le_trans (div_nonneg (le_of_lt hbytes2) (le_of_lt hb)) (le_max_right _ _)
    refine max_le ?_ ?_
    · rw [hfl]; exact add_le_add (le_max_left _ _) (le_max_left _ _)
    · linarith [le_max_right (tsmttsmFlops m n / peakFlops) (fp64MatrixBytes m n / bandwidth)]
  unfold qlessSVQB2MultiPassTime naiveCholQR2MultiPassTime
  linarith

/-! ### 4. Hardware Instantiations & Concrete Witnesses -/

/-- Hardware Roofline parameters of a GPU: peak FP64 throughput `peakFlops` (in TFlop/s) and
effective HBM memory bandwidth `bandwidth` (in TB/s). -/
@[ext]
structure GpuSpec where
  /-- Peak FP64 floating-point throughput in TFlop/s. -/
  peakFlops : ℝ
  /-- Effective HBM memory bandwidth in TB/s. -/
  bandwidth : ℝ
  /-- Strict positivity of peak FP64 throughput. -/
  peakFlops_pos : 0 < peakFlops
  /-- Strict positivity of memory bandwidth. -/
  bandwidth_pos : 0 < bandwidth

/-- Machine balance `peakFlops / bandwidth` (in flops/byte) of a GPU specification. -/
noncomputable def GpuSpec.machineBalance (gpu : GpuSpec) : ℝ :=
  Papers.arxiv_2603_20889.machineBalance gpu.peakFlops gpu.bandwidth

/-- Roofline performance limit (in TFlop/s) of a GPU specification at arithmetic intensity
`intensity`. -/
def GpuSpec.rooflinePerf (gpu : GpuSpec) (intensity : ℝ) : ℝ :=
  Papers.arxiv_2603_20889.rooflinePerf gpu.peakFlops gpu.bandwidth intensity

/-- Predicate asserting that `intensity` is memory-bound on `gpu`. -/
def GpuSpec.IsMemoryBound (gpu : GpuSpec) (intensity : ℝ) : Prop :=
  Papers.arxiv_2603_20889.IsMemoryBound gpu.peakFlops gpu.bandwidth intensity

/-- Predicate asserting that `intensity` is compute-bound on `gpu`. -/
def GpuSpec.IsComputeBound (gpu : GpuSpec) (intensity : ℝ) : Prop :=
  Papers.arxiv_2603_20889.IsComputeBound gpu.peakFlops gpu.bandwidth intensity

/-- Ideal Roofline runtime (in seconds when `flops` is in TFlop and `bytes` is in TB) on `gpu`. -/
noncomputable def GpuSpec.rooflineTime (gpu : GpuSpec) (flops bytes : ℝ) : ℝ :=
  Papers.arxiv_2603_20889.rooflineTime gpu.peakFlops gpu.bandwidth flops bytes

/-- NVIDIA H100 specification using peak FP64 throughput `34` TFlop/s and measured mixbench
bandwidth `2.15` TB/s (`2150` GB/s). -/
def h100MeasuredGpuSpec : GpuSpec :=
  ⟨34, 2.15, by norm_num, by norm_num⟩

/-- NVIDIA H100 specification using peak FP64 throughput `34` TFlop/s and theoretical HBM
bandwidth `3.4` TB/s. -/
def h100TheoreticalGpuSpec : GpuSpec :=
  ⟨34, 3.4, by norm_num, by norm_num⟩

/-- NVIDIA B100 specification with peak FP64 throughput `30` TFlop/s and HBM bandwidth
`8.0` TB/s. -/
def b100GpuSpec : GpuSpec :=
  ⟨30, 8.0, by norm_num, by norm_num⟩

/-- AMD MI300X specification with rounded peak FP64 throughput `82` TFlop/s and HBM bandwidth
`5.3` TB/s. -/
def mi300xGpuSpec : GpuSpec :=
  ⟨82, 5.3, by norm_num, by norm_num⟩

/-- AMD MI350X specification with rounded peak FP64 throughput `72` TFlop/s and HBM bandwidth
`8.0` TB/s. -/
def mi350xGpuSpec : GpuSpec :=
  ⟨72, 8.0, by norm_num, by norm_num⟩

/-- On the measured NVIDIA H100 (`34` TFlop/s, `2.15` TB/s), the machine balance lies strictly
between `15` and `16` flops/byte (`34 / 2.15 = 680 / 43 ≈ 15.814`). -/
theorem h100Measured_machineBalance_bounds :
    15 < h100MeasuredGpuSpec.machineBalance ∧ h100MeasuredGpuSpec.machineBalance < 16 := by
  unfold GpuSpec.machineBalance machineBalance h100MeasuredGpuSpec; norm_num

/-- On the theoretical NVIDIA H100 (`34` TFlop/s, `3.4` TB/s), the machine balance equals `10`
flops/byte. -/
theorem h100Theoretical_machineBalance_eq : h100TheoreticalGpuSpec.machineBalance = 10 := by
  unfold GpuSpec.machineBalance machineBalance h100TheoreticalGpuSpec; norm_num

/-- On the measured NVIDIA H100, Q-less TSQR (`I = n / 4`) is strictly memory-bound for every
column count `1 ≤ n ≤ 63` (in particular for `n ∈ {1, 2, 4, 8, 16, 32}`). -/
theorem h100Measured_tsqr_isMemoryBound_of_le_63 {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hn63 : n ≤ 63) :
    h100MeasuredGpuSpec.IsMemoryBound (tsqrIntensity m n) := by
  unfold GpuSpec.IsMemoryBound tsqrIntensity
  rw [isMemoryBound_iff, tsqrIntensity_eq hm hn]
  have hbal : 15.75 < h100MeasuredGpuSpec.machineBalance := by
    unfold GpuSpec.machineBalance machineBalance h100MeasuredGpuSpec; norm_num
  have hn' : (n : ℝ) ≤ 63 := Nat.cast_le.mpr hn63
  unfold GpuSpec.machineBalance at hbal
  linarith

/-- On the measured NVIDIA H100, Q-less TSQR (`I = n / 4`) crosses into the compute-bound regime
for every `n ≥ 64` (since `64 / 4 = 16 > 34 / 2.15`). -/
theorem h100Measured_tsqr_isComputeBound_of_ge_64 {m n : ℕ}
    (hm : 0 < m) (hn64 : 64 ≤ n) :
    h100MeasuredGpuSpec.IsComputeBound (tsqrIntensity m n) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by norm_num) hn64
  unfold GpuSpec.IsComputeBound tsqrIntensity
  rw [isComputeBound_iff, tsqrIntensity_eq hm hn]
  have hbal : h100MeasuredGpuSpec.machineBalance < 16 := h100Measured_machineBalance_bounds.2
  have hn' : (64 : ℝ) ≤ n := Nat.cast_le.mpr hn64
  unfold GpuSpec.machineBalance at hbal
  linarith

/-- On the measured NVIDIA H100, the SVQB2 fused kernel `tsmmttsmm` (`I = n / 2`) is already
compute-bound at `n = 32` (`I = 16 > 34 / 2.15`). -/
theorem h100Measured_tsmmttsmm_isComputeBound_of_ge_32 {m n : ℕ}
    (hm : 0 < m) (hn32 : 32 ≤ n) :
    h100MeasuredGpuSpec.IsComputeBound (tsmmttsmmIntensity m n) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by norm_num) hn32
  unfold GpuSpec.IsComputeBound tsmmttsmmIntensity
  rw [isComputeBound_iff, tsmmttsmmIntensity_eq hm hn]
  have hbal : h100MeasuredGpuSpec.machineBalance < 16 := h100Measured_machineBalance_bounds.2
  have hn' : (32 : ℝ) ≤ n := Nat.cast_le.mpr hn32
  unfold GpuSpec.machineBalance at hbal
  linarith

/-- Ideal Roofline runtime verification on the measured NVIDIA H100 for `m = 8.192 × 10⁶`,
`n = 8`, reading `X` and writing `Q` (`2 × 8 m n` bytes): the predicted runtime in milliseconds
lies strictly between `0.48` ms and `0.49` ms (`≈ 0.488` ms). -/
theorem h100Measured_table2_roofline_ms_bounds :
    let flopsTFlop : ℝ := tsqrFlops 8192000 8 / 1e12
    let bytesTB : ℝ := (2 * fp64MatrixBytes 8192000 8) / 1e12
    0.48 < 1000 * h100MeasuredGpuSpec.rooflineTime flopsTFlop bytesTB ∧
      1000 * h100MeasuredGpuSpec.rooflineTime flopsTFlop bytesTB < 0.49 := by
  dsimp only
  have htime :
      h100MeasuredGpuSpec.rooflineTime
          (tsqrFlops 8192000 8 / 1e12) ((2 * fp64MatrixBytes 8192000 8) / 1e12) =
        ((2 * fp64MatrixBytes 8192000 8) / 1e12) / h100MeasuredGpuSpec.bandwidth := by
    apply rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound
    · unfold tsqrFlops; norm_num
    · unfold fp64MatrixBytes; norm_num
    · exact h100MeasuredGpuSpec.bandwidth_pos
    · unfold IsMemoryBound arithmeticIntensity machineBalance h100MeasuredGpuSpec
        tsqrFlops fp64MatrixBytes
      norm_num
  rw [htime]; unfold h100MeasuredGpuSpec fp64MatrixBytes; norm_num

/-- Ideal Roofline runtime bounds (in milliseconds) on the measured NVIDIA H100 at
`m = 8.192 × 10⁷`, `n = 8` (memory-bound regime, `mn = 6.5536 × 10⁸`): Q-less TSQR takes
`≈ 2.44` ms, Q-less SVQB2 takes `≈ 4.88` ms, and naive Q-storing CholQR2 takes `≈ 9.75` ms. -/
theorem h100Measured_fig4_memoryBound_ms_bounds :
    let tsqrMs := 1000 * h100MeasuredGpuSpec.rooflineTime
      (qlessTsqrFlops 81920000 8 / 1e12) (qlessTsqrBytes 81920000 8 / 1e12)
    let svqb2Ms := 1000 * h100MeasuredGpuSpec.rooflineTime
      (qlessSVQB2Flops 81920000 8 / 1e12) (qlessSVQB2Bytes 81920000 8 / 1e12)
    let naiveMs := 1000 * h100MeasuredGpuSpec.rooflineTime
      (naiveCholQR2Flops 81920000 8 / 1e12) (naiveCholQR2Bytes 81920000 8 / 1e12)
    (2.43 < tsqrMs ∧ tsqrMs < 2.44) ∧
      (4.87 < svqb2Ms ∧ svqb2Ms < 4.88) ∧
      (9.75 < naiveMs ∧ naiveMs < 9.76) := by
  dsimp only
  have h1 :
      h100MeasuredGpuSpec.rooflineTime
          (qlessTsqrFlops 81920000 8 / 1e12) (qlessTsqrBytes 81920000 8 / 1e12) =
        (qlessTsqrBytes 81920000 8 / 1e12) / h100MeasuredGpuSpec.bandwidth := by
    apply rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound
    · unfold qlessTsqrFlops tsqrFlops; norm_num
    · unfold qlessTsqrBytes fp64MatrixBytes; norm_num
    · exact h100MeasuredGpuSpec.bandwidth_pos
    · unfold IsMemoryBound arithmeticIntensity machineBalance h100MeasuredGpuSpec
        qlessTsqrFlops tsqrFlops qlessTsqrBytes fp64MatrixBytes
      norm_num
  have h2 :
      h100MeasuredGpuSpec.rooflineTime
          (qlessSVQB2Flops 81920000 8 / 1e12) (qlessSVQB2Bytes 81920000 8 / 1e12) =
        (qlessSVQB2Bytes 81920000 8 / 1e12) / h100MeasuredGpuSpec.bandwidth := by
    apply rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound
    · rw [qlessSVQB2Flops_eq]; norm_num
    · unfold qlessSVQB2Bytes fp64MatrixBytes; norm_num
    · exact h100MeasuredGpuSpec.bandwidth_pos
    · rw [qlessSVQB2Flops_eq]
      unfold IsMemoryBound arithmeticIntensity machineBalance h100MeasuredGpuSpec
        qlessSVQB2Bytes fp64MatrixBytes
      norm_num
  have h3 :
      h100MeasuredGpuSpec.rooflineTime
          (naiveCholQR2Flops 81920000 8 / 1e12) (naiveCholQR2Bytes 81920000 8 / 1e12) =
        (naiveCholQR2Bytes 81920000 8 / 1e12) / h100MeasuredGpuSpec.bandwidth := by
    apply rooflineTime_eq_bytes_div_bandwidth_of_isMemoryBound
    · rw [naiveCholQR2Flops_eq]; norm_num
    · unfold naiveCholQR2Bytes fp64MatrixBytes; norm_num
    · exact h100MeasuredGpuSpec.bandwidth_pos
    · rw [naiveCholQR2Flops_eq]
      unfold IsMemoryBound arithmeticIntensity machineBalance h100MeasuredGpuSpec
        naiveCholQR2Bytes fp64MatrixBytes
      norm_num
  rw [h1, h2, h3]
  unfold h100MeasuredGpuSpec qlessTsqrBytes qlessSVQB2Bytes naiveCholQR2Bytes fp64MatrixBytes
  norm_num

/-- Ideal Roofline runtime bounds (in milliseconds) on the measured NVIDIA H100 at
`m = 5.12 × 10⁶`, `n = 128` (compute-bound regime, `mn = 6.5536 × 10⁸`): Q-less TSQR takes
`≈ 4.93` ms while both Q-less SVQB2 and naive Q-storing CholQR2 take `≈ 14.80` ms. -/
theorem h100Measured_fig4_computeBound_ms_bounds :
    let tsqrMs := 1000 * h100MeasuredGpuSpec.rooflineTime
      (qlessTsqrFlops 5120000 128 / 1e12) (qlessTsqrBytes 5120000 128 / 1e12)
    let svqb2Ms := 1000 * h100MeasuredGpuSpec.rooflineTime
      (qlessSVQB2Flops 5120000 128 / 1e12) (qlessSVQB2Bytes 5120000 128 / 1e12)
    let naiveMs := 1000 * h100MeasuredGpuSpec.rooflineTime
      (naiveCholQR2Flops 5120000 128 / 1e12) (naiveCholQR2Bytes 5120000 128 / 1e12)
    (4.93 < tsqrMs ∧ tsqrMs < 4.94) ∧
      (14.80 < svqb2Ms ∧ svqb2Ms < 14.81) ∧
      svqb2Ms = naiveMs := by
  dsimp only
  have h1 :
      h100MeasuredGpuSpec.rooflineTime
          (qlessTsqrFlops 5120000 128 / 1e12) (qlessTsqrBytes 5120000 128 / 1e12) =
        (qlessTsqrFlops 5120000 128 / 1e12) / h100MeasuredGpuSpec.peakFlops := by
    apply rooflineTime_eq_flops_div_peak_of_isComputeBound h100MeasuredGpuSpec.bandwidth_pos
    unfold IsComputeBound arithmeticIntensity machineBalance h100MeasuredGpuSpec
      qlessTsqrFlops tsqrFlops qlessTsqrBytes fp64MatrixBytes
    norm_num
  have h2 :
      h100MeasuredGpuSpec.rooflineTime
          (qlessSVQB2Flops 5120000 128 / 1e12) (qlessSVQB2Bytes 5120000 128 / 1e12) =
        (qlessSVQB2Flops 5120000 128 / 1e12) / h100MeasuredGpuSpec.peakFlops := by
    apply rooflineTime_eq_flops_div_peak_of_isComputeBound h100MeasuredGpuSpec.bandwidth_pos
    rw [qlessSVQB2Flops_eq]
    unfold IsComputeBound arithmeticIntensity machineBalance h100MeasuredGpuSpec
      qlessSVQB2Bytes fp64MatrixBytes
    norm_num
  have h3 :
      h100MeasuredGpuSpec.rooflineTime
          (naiveCholQR2Flops 5120000 128 / 1e12) (naiveCholQR2Bytes 5120000 128 / 1e12) =
        (naiveCholQR2Flops 5120000 128 / 1e12) / h100MeasuredGpuSpec.peakFlops := by
    apply rooflineTime_eq_flops_div_peak_of_isComputeBound h100MeasuredGpuSpec.bandwidth_pos
    rw [naiveCholQR2Flops_eq]
    unfold IsComputeBound arithmeticIntensity machineBalance h100MeasuredGpuSpec
      naiveCholQR2Bytes fp64MatrixBytes
    norm_num
  rw [h1, h2, h3, qlessSVQB2Flops_eq, naiveCholQR2Flops_eq]
  unfold h100MeasuredGpuSpec qlessTsqrFlops tsqrFlops; norm_num

end Papers.arxiv_2603_20889
