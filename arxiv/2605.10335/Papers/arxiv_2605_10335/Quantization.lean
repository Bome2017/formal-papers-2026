module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Lu, Dengdong Fan, Shixun Zhang,
   Yonghong Tian, "PowerStep: Memory-Efficient Adaptive Optimization via $\ell_p$-Norm Steepest
   Descent", arXiv:2605.10335 (v2), https://arxiv.org/abs/2605.10335v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2605_10335.SignedPower
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Low-Precision Training, Stored-State Error Recursion, and Update Sensitivity

This module formalizes Section 4 and Appendix
`\label{sec:quantization-analysis}` (`quantization_analysis.tex`) of `arXiv:2605.10335v2`:

1. **In-place low-precision PowerStep, blockwise `int8` quantization, and memory accounting**:
   `lowPrecisionPowerStepStep`, `quantizedPowerStepTheta`, `IsInt8Quantized`, `int8QuantizeCode`,
   `int8DynamicQuantize`, exact preservation of zero blocks (`int8DynamicQuantize_zero`), the
   uniform rounding error bound $\|\mathcal{Q}(\mathbf{x}) - \mathbf{x}\|_\infty \le
   \|\mathbf{x}\|_\infty / 254$, and the memory ratios $1 + 4/128 = 1.03125$ bytes/param and
   $1 - (1 + 4/128)/8 = 0.87109375$.
2. **Stored-state error recursion and dual-geometry Hölder bound**: `quantizedAccumulator`,
`quantizedBuffer`, `referenceBuffer`,
   `quantStateErr`, `quantRoundErr`, the linear error recurrence
   $\mathbf{e}_t = \gamma \mathbf{e}_{t-1} + \boldsymbol{\delta}_t$ and unrolled $\ell_q$ bound,
   and $\|\Phi_\beta(\mathbf{a}_{t+1}) - \Phi_\beta(\mathbf{m}_{t+1})\|_p \le
   2^{1-\beta} \gamma^\beta \|\mathbf{e}_t\|_q^\beta$ via `lpNorm_dual_signedPower_sub_le`.
3. **Relative sensitivity away from zero**:
   `hasDerivAt_scalarSignedPower`, `deriv_scalarSignedPower`, sign preservation
   `sign_add_eq_of_abs_le_mul`, the relative sensitivity bound
   $|\phi_\beta(x + \delta) - \phi_\beta(x)| / |\phi_\beta(x)| \le
   \beta (1 - \rho)^{\beta - 1} (|\delta| / |x|)$, and the $\beta = 0.1, \rho = 0.01$ example.
4. **Second-moment quantization sensitivity in AdamW**: `quantizedAdamWUpdate`, `adamRecipSqrt`,
   `adamRecipSqrtDeriv`, `hasDerivAt_adamRecipSqrt`, `adamRecipSqrt_isLittleO_firstOrderTaylor`,
   the exact rounding-to-zero amplification ratio $(\sqrt{v} + \epsilon) / \epsilon$
   (`adamRecipSqrt_round_zero_ratio`, evaluating to $10{,}001$ at $v = \epsilon = 10^{-8}$),
   and quadratic $c^2$ scaling of `adamSecondMomentRollout`.

## Source correspondence (`arXiv:2605.10335v2`)

* `main.tex` Section 4 & Section 5:
  `lowPrecisionPowerStepStep`, `lowPrecisionPowerStepStep_fst_eq_powerStepStep_fst`,
  `lowPrecisionPowerStepStep_id`, `quantizedPowerStepTheta`, `memory_bytes_per_param_int8`,
  `memory_reduction_fraction_int8`, `memory_compression_ratio_int8_gt`.
* `quantization_analysis.tex` Subsection 1 (`Linear Block Quantization and Memory Accounting`):
  `IsInt8Quantized`, `int8QuantizeCode`, `int8DynamicQuantize`, `int8DynamicQuantize_zero`,
  `int8QuantizeCode_mem_Icc`, `lpNorm_top_int8DynamicQuantize_sub_le`,
  `isInt8Quantized_int8DynamicQuantize`.
* `quantization_analysis.tex` Subsection 2: `quantizedAccumulator`, `quantizedBuffer`,
  `referenceBuffer`,
  `referenceBuffer_eq_powerStepRollout_snd`, `quantStateErr`, `quantRoundErr`,
  `quantStateErr_zero`, `quantStateErr_succ`, `quantizedAccumulator_sub_referenceBuffer`,
  `quantStateErr_unroll`, `lpNorm_quantStateErr_le`,
  `lpNorm_dual_signedPower_quantizedAccumulator_sub_le`, `int8_error_rpow_point_one_bounds`.
* `quantization_analysis.tex` Subsection 3:
  `hasDerivAt_scalarSignedPower`, `deriv_scalarSignedPower`, `sign_add_eq_of_abs_le_mul`,
  `abs_scalarSignedPower_add_sub_div_le`, `relative_power_sensitivity_point_one_example`.
* `quantization_analysis.tex` Subsection 4 (`Why Second-Moment Quantization Can Be Sensitive`):
  `quantizedAdamWUpdate`, `adamRecipSqrt`, `adamRecipSqrtDeriv`, `hasDerivAt_adamRecipSqrt`,
  `deriv_adamRecipSqrt`, `adamRecipSqrtFirstOrderTaylor`, `adamRecipSqrt_firstOrderTaylor`,
  `adamRecipSqrt_isLittleO_firstOrderTaylor`, `adamRecipSqrt_round_zero_ratio`,
  `adamRecipSqrt_round_zero_ratio_ten_neg_eight`, `secondMomentUnroll`,
  `adamSecondMomentRollout`, `adamSecondMomentRollout_eq_mul_secondMomentUnroll`,
  `secondMomentUnroll_smul`, `adamSecondMomentRollout_smul`.

## Formalization Notes

None. (This formalizes the corrected `arXiv:2605.10335v2` analysis.)
-/

public section

namespace Papers.arxiv_2605_10335

open Filter Topology
open scoped BigOperators InnerProductSpace ENNReal

/-! ### Section 1: Low-Precision PowerStep, Blockwise `int8` Quantization, and Memory Accounting -/

/-- In-place low-precision PowerStep update reusing the gradient buffer:
1. $\mathbf{a}_t \leftarrow \mathbf{g}_t + \gamma \cdot \mathrm{dequantize}(\mathbf{m}_{t-1})$,
2. $\mathbf{m}_t \leftarrow \mathrm{quantize}(\mathbf{a}_t)$,
3. $\mathbf{u}_t \leftarrow \Phi_\beta(\mathbf{a}_t)$,
4. $\boldsymbol{\theta}_t \leftarrow \boldsymbol{\theta}_{t-1} -
   \eta_t (\mathbf{u}_t + \lambda \boldsymbol{\theta}_{t-1})$. -/
noncomputable def lowPrecisionPowerStepStep {d : ℕ}
    (quantize dequantize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let gAcc := grad + γ • dequantize state.2
  let mNew := quantize gAcc
  let u := signedPower β gAcc
  (state.1 - η • (u + lam • state.1), mNew)

theorem lowPrecisionPowerStepStep_def {d : ℕ}
    (quantize dequantize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    lowPrecisionPowerStepStep quantize dequantize γ β lam η state grad =
      (state.1 - η • (signedPower β (grad + γ • dequantize state.2) + lam • state.1),
        quantize (grad + γ • dequantize state.2)) := by
  rfl

@[simp, grind =]
theorem lowPrecisionPowerStepStep_snd {d : ℕ}
    (quantize dequantize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    (lowPrecisionPowerStepStep quantize dequantize γ β lam η state grad).2 =
      quantize (grad + γ • dequantize state.2) := by
  rfl

@[simp, grind =]
theorem lowPrecisionPowerStepStep_fst {d : ℕ}
    (quantize dequantize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    (lowPrecisionPowerStepStep quantize dequantize γ β lam η state grad).1 =
      state.1 - η • (signedPower β (grad + γ • dequantize state.2) + lam • state.1) := by
  rfl

/-- When the stored momentum buffer is losslessly round-tripped by `dequantize` (i.e.,
$\mathrm{dequantize}(\mathrm{quantize}(\mathbf{m})) = \mathbf{m}$), the parameter update of
`lowPrecisionPowerStepStep` coincides with the exact `powerStepStep` parameter update. -/
theorem lowPrecisionPowerStepStep_fst_eq_powerStepStep_fst {d : ℕ}
    (quantize dequantize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h_exact : ∀ x, dequantize (quantize x) = x)
    (γ β lam η : ℝ)
    (theta mPrev grad : EuclideanSpace ℝ (Fin d)) :
    (lowPrecisionPowerStepStep quantize dequantize γ β lam η (theta, quantize mPrev) grad).1 =
      (powerStepStep γ β lam η (theta, mPrev) grad).1 := by
  simp [h_exact, add_comm]

/-- When `dequantize` fixes the current momentum buffer, `lowPrecisionPowerStepStep` produces the
exact `powerStepStep` parameter vector. -/
theorem lowPrecisionPowerStepStep_fst_of_dequantize_eq {d : ℕ}
    (quantize dequantize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d))
    (hdeq : dequantize state.2 = state.2) :
    (lowPrecisionPowerStepStep quantize dequantize γ β lam η state grad).1 =
      (powerStepStep γ β lam η state grad).1 := by
  simp [hdeq, add_comm]

@[simp, grind =]
theorem lowPrecisionPowerStepStep_id {d : ℕ} (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    lowPrecisionPowerStepStep id id γ β lam η state grad =
      powerStepStep γ β lam η state grad := by
  apply Prod.ext
  · rw [lowPrecisionPowerStepStep_fst, powerStepStep_fst, id, add_comm grad]
  · rw [lowPrecisionPowerStepStep_snd, powerStepStep_snd, id, id, add_comm grad]

/-- PowerStep parameter update from a quantized/perturbed momentum buffer $\tilde{\mathbf{m}}_t$:
$\boldsymbol{\theta}_t = \boldsymbol{\theta}_{t-1} - \eta \Phi_\beta(\tilde{\mathbf{m}}_t)$. -/
noncomputable def quantizedPowerStepTheta {d : ℕ} (η β : ℝ)
    (θ mTilde : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  θ - η • signedPower β mTilde

theorem quantizedPowerStepTheta_def {d : ℕ} (η β : ℝ)
    (θ mTilde : EuclideanSpace ℝ (Fin d)) :
    quantizedPowerStepTheta η β θ mTilde = θ - η • signedPower β mTilde := by
  rfl

@[simp, grind =]
theorem quantizedPowerStepTheta_apply {d : ℕ} (η β : ℝ)
    (θ mTilde : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    quantizedPowerStepTheta η β θ mTilde i = θ i - η * scalarSignedPower β (mTilde i) := by
  rw [quantizedPowerStepTheta_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    signedPower_apply]

/-- When weight decay is zero, the parameter update of `lowPrecisionPowerStepStep` is given by
`quantizedPowerStepTheta` evaluated on the accumulated buffer
$\mathbf{a}_t = \mathbf{g}_t + \gamma \cdot \mathrm{dequantize}(\mathbf{m}_{t-1})$. -/
theorem lowPrecisionPowerStepStep_fst_eq_quantizedPowerStepTheta {d : ℕ}
    (quantize dequantize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ β η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    (lowPrecisionPowerStepStep quantize dequantize γ β 0 η state grad).1 =
      quantizedPowerStepTheta η β state.1 (grad + γ • dequantize state.2) := by
  simp [quantizedPowerStepTheta_def]

/-- Blockwise dynamic `int8` quantization error bound:
$\mathcal{Q}(\mathbf{x}) = \mathbf{x} + \boldsymbol{\delta}$ with
$\|\boldsymbol{\delta}\|_\infty \le \|\mathbf{x}\|_\infty / 128$. -/
def IsInt8Quantized {d : ℕ} (x qx : EuclideanSpace ℝ (Fin d)) : Prop :=
  Convex.lpNorm ⊤ (qx - x) ≤ Convex.lpNorm ⊤ x / 128

theorem isInt8Quantized_def {d : ℕ} (x qx : EuclideanSpace ℝ (Fin d)) :
    IsInt8Quantized x qx = (Convex.lpNorm ⊤ (qx - x) ≤ Convex.lpNorm ⊤ x / 128) := by
  rfl

@[simp, grind =]
theorem isInt8Quantized_iff {d : ℕ} (x qx : EuclideanSpace ℝ (Fin d)) :
    IsInt8Quantized x qx ↔ Convex.lpNorm ⊤ (qx - x) ≤ Convex.lpNorm ⊤ x / 128 := by
  rfl

/-- Exact representation ($\tilde{\mathbf{x}} = \mathbf{x}$) satisfies the `int8` quantization
error bound. -/
theorem isInt8Quantized_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsInt8Quantized x x := by
  rw [isInt8Quantized_iff, sub_self, Convex.lpNorm_zero]
  exact div_nonneg (Convex.lpNorm_nonneg ⊤ x) (by norm_num)

theorem abs_sub_le_of_isInt8Quantized {d : ℕ} {x qx : EuclideanSpace ℝ (Fin d)}
    (hq : IsInt8Quantized x qx) (i : Fin d) :
    |qx i - x i| ≤ Convex.lpNorm ⊤ x / 128 :=
  (Convex.abs_apply_le_lpNorm ENNReal.zero_lt_top (qx - x) i).trans hq

/-- Symmetric signed 8-bit integer quantization code
$q_i = \lfloor 127 x_i / \|\mathbf{x}\|_\infty + 1/2 \rfloor \in [-127, 127] \subseteq [-128, 127]$
for linear blockwise dynamic `int8` quantization. -/
noncomputable def int8QuantizeCode {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℤ :=
  ⌊127 * x i / Convex.lpNorm ⊤ x + 1 / 2⌋

theorem int8QuantizeCode_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    int8QuantizeCode x i = ⌊127 * x i / Convex.lpNorm ⊤ x + 1 / 2⌋ := by
  rfl

/-- Concrete symmetric blockwise linear `int8` quantizer $Q(\mathbf{x})$ on
`EuclideanSpace ℝ (Fin d)`, mapping each coordinate $x_i$ to $s \cdot \mathrm{round}(x_i / s)$
with block scale $s = \|\mathbf{x}\|_\infty / 127$. -/
noncomputable def int8DynamicQuantize {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (Convex.lpNorm ⊤ x / 127) * (int8QuantizeCode x i : ℝ))

theorem int8DynamicQuantize_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    int8DynamicQuantize x =
      WithLp.toLp 2 (fun i : Fin d ↦ (Convex.lpNorm ⊤ x / 127) * (int8QuantizeCode x i : ℝ)) := by
  rfl

@[simp, grind =]
theorem int8DynamicQuantize_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    int8DynamicQuantize x i = (Convex.lpNorm ⊤ x / 127) * (int8QuantizeCode x i : ℝ) := by
  rfl

/-- Zero blocks are quantized exactly by `int8DynamicQuantize`. -/
@[simp, grind =]
theorem int8DynamicQuantize_zero {d : ℕ} :
    int8DynamicQuantize (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  simp

private theorem abs_floor_add_half_sub_le (u : ℝ) :
    |(⌊u + 1 / 2⌋ : ℝ) - u| ≤ 1 / 2 := by
  have h1 : (⌊u + 1 / 2⌋ : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have h2 : u + 1 / 2 < (⌊u + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-- Every integer code produced by `int8QuantizeCode` lies in the symmetric signed `int8` range
$[-127, 127] \subseteq [-128, 127]$. -/
theorem int8QuantizeCode_mem_Icc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    -127 ≤ int8QuantizeCode x i ∧ int8QuantizeCode x i ≤ 127 := by
  have hM : 0 ≤ Convex.lpNorm ⊤ x := Convex.lpNorm_nonneg ⊤ x
  have habs : |x i| ≤ Convex.lpNorm ⊤ x := Convex.abs_apply_le_lpNorm ENNReal.zero_lt_top x i
  have hbounds :
      -127 ≤ 127 * x i / Convex.lpNorm ⊤ x ∧ 127 * x i / Convex.lpNorm ⊤ x ≤ 127 := by
    rcases eq_or_lt_of_le hM with h0 | hpos
    · rw [← h0]
      norm_num
    · rw [abs_le] at habs
      constructor
      · rw [le_div_iff₀ hpos]
        linarith
      · rw [div_le_iff₀ hpos]
        linarith
  rw [int8QuantizeCode]
  constructor
  · refine Int.le_floor.mpr ?_
    push_cast
    linarith
  · refine Int.floor_le_iff.mpr ?_
    push_cast
    linarith

/-- The explicit dynamic quantizer `int8DynamicQuantize` achieves uniform error at most $s / 2 =
\|\mathbf{x}\|_\infty / 254$. -/
theorem lpNorm_top_int8DynamicQuantize_sub_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm ⊤ (int8DynamicQuantize x - x) ≤ Convex.lpNorm ⊤ x / 254 := by
  have hM : 0 ≤ Convex.lpNorm ⊤ x := Convex.lpNorm_nonneg ⊤ x
  rw [lpNorm_top_le_iff (div_nonneg hM (by norm_num))]
  intro i
  change |int8DynamicQuantize x i - x i| ≤ Convex.lpNorm ⊤ x / 254
  rcases eq_or_lt_of_le hM with h0 | hpos
  · have hxi : x i = 0 :=
      abs_nonpos_iff.mp (h0 ▸ Convex.abs_apply_le_lpNorm ENNReal.zero_lt_top x i)
    simp [int8DynamicQuantize, ← h0, hxi]
  · have hrewrite :
        int8DynamicQuantize x i - x i =
          (Convex.lpNorm ⊤ x / 127) *
            ((⌊127 * x i / Convex.lpNorm ⊤ x + 1 / 2⌋ : ℝ) -
              127 * x i / Convex.lpNorm ⊤ x) := by
      rw [int8DynamicQuantize_apply, int8QuantizeCode]
      field_simp [hpos.ne']
    rw [hrewrite, abs_mul, abs_of_pos (div_pos hpos (by norm_num))]
    have hround := abs_floor_add_half_sub_le (127 * x i / Convex.lpNorm ⊤ x)
    calc
      Convex.lpNorm ⊤ x / 127 *
          |(⌊127 * x i / Convex.lpNorm ⊤ x + 1 / 2⌋ : ℝ) - 127 * x i / Convex.lpNorm ⊤ x|
          ≤ Convex.lpNorm ⊤ x / 127 * (1 / 2) :=
        mul_le_mul_of_nonneg_left hround (div_nonneg hM (by norm_num))
      _ = Convex.lpNorm ⊤ x / 254 := by ring

/-- The explicit dynamic quantizer `int8DynamicQuantize` satisfies `IsInt8Quantized` for every
vector $\mathbf{x} \in \mathbb{R}^d$. -/
theorem isInt8Quantized_int8DynamicQuantize {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsInt8Quantized x (int8DynamicQuantize x) := by
  rw [isInt8Quantized_iff]
  have h := lpNorm_top_int8DynamicQuantize_sub_le x
  have hM : 0 ≤ Convex.lpNorm ⊤ x := Convex.lpNorm_nonneg ⊤ x
  linarith

/-- One `int8` state byte plus one `fp32` scale per 128-coordinate block uses $1 + 4/128 =
1.03125$ bytes per parameter. -/
theorem memory_bytes_per_param_int8 : (1 : ℝ) + 4 / 128 = 1.03125 := by
  norm_num

/-- Relative optimizer-state memory reduction versus two `fp32` moments (8 bytes per parameter):
$1 - (1 + 4/128)/8 = 0.87109375$ ($\approx 87.1\%$). -/
theorem memory_reduction_fraction_int8 : 1 - ((1 : ℝ) + 4 / 128) / 8 = 0.87109375 := by
  norm_num

/-- Idealized optimizer-state memory compression ratio versus `fp32` AdamW exceeds $7.75\times$. -/
theorem memory_compression_ratio_int8_gt : (7.75 : ℝ) < 8 / ((1 : ℝ) + 4 / 128) := by
  norm_num

/-! ### Section 2: Stored-State Error Recursion and Dual-Geometry Hölder Bound -/

/-- Dequantized stored momentum buffer $\widehat{\mathbf{m}}_t$ under state quantizer $Q$:
$\widehat{\mathbf{m}}_0 = \mathbf{0}$,
$\widehat{\mathbf{m}}_t = Q(\gamma \widehat{\mathbf{m}}_{t-1} + \mathbf{g}_t)$. -/
noncomputable def quantizedBuffer {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => Q (γ • quantizedBuffer Q γ g t + g (t + 1))

@[simp, grind =]
theorem quantizedBuffer_zero {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    quantizedBuffer Q γ g 0 = 0 := by
  rfl

@[simp, grind =]
theorem quantizedBuffer_succ {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    quantizedBuffer Q γ g (t + 1) = Q (γ • quantizedBuffer Q γ g t + g (t + 1)) := by
  rfl

/-- Full-precision accumulator $\mathbf{a}_t = \gamma \widehat{\mathbf{m}}_{t-1} + \mathbf{g}_t$
(with $\mathbf{a}_0 = \mathbf{0}$) from which $\mathbf{u}_t = \Phi_\beta(\mathbf{a}_t)$ is
computed in Section 4. -/
noncomputable def quantizedAccumulator {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => γ • quantizedBuffer Q γ g t + g (t + 1)

@[simp, grind =]
theorem quantizedAccumulator_zero {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    quantizedAccumulator Q γ g 0 = 0 := by
  rfl

@[simp, grind =]
theorem quantizedAccumulator_succ {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    quantizedAccumulator Q γ g (t + 1) = γ • quantizedBuffer Q γ g t + g (t + 1) := by
  rfl

theorem quantizedBuffer_succ_eq_quantize_accumulator {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    quantizedBuffer Q γ g (t + 1) = Q (quantizedAccumulator Q γ g (t + 1)) := by
  rfl

/-- Exact-precision reference momentum buffer $\mathbf{m}_t = \gamma \mathbf{m}_{t-1} +
\mathbf{g}_t$ on the same gradient sequence, starting from $\mathbf{m}_0 = \mathbf{0}$. -/
noncomputable def referenceBuffer {d : ℕ} (γ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => γ • referenceBuffer γ g t + g (t + 1)

@[simp, grind =]
theorem referenceBuffer_zero {d : ℕ} (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    referenceBuffer γ g 0 = 0 := by
  rfl

@[simp, grind =]
theorem referenceBuffer_succ {d : ℕ} (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    referenceBuffer γ g (t + 1) = γ • referenceBuffer γ g t + g (t + 1) := by
  rfl

/-- `referenceBuffer` coincides identically with the second component of `powerStepRollout`. -/
theorem referenceBuffer_eq_powerStepRollout_snd {d : ℕ} (γ β lam : ℝ) (eta : ℕ → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (theta0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    referenceBuffer γ g t = (powerStepRollout γ β lam eta g theta0 t).2 := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

/-- Stored-state error $\mathbf{e}_t = \widehat{\mathbf{m}}_t - \mathbf{m}_t$. -/
noncomputable def quantStateErr {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  quantizedBuffer Q γ g t - referenceBuffer γ g t

theorem quantStateErr_def {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    quantStateErr Q γ g t = quantizedBuffer Q γ g t - referenceBuffer γ g t := by
  rfl

/-- Single-step quantization rounding error $\boldsymbol{\delta}_t = Q(\mathbf{a}_t) -
\mathbf{a}_t$. -/
noncomputable def quantRoundErr {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  Q (quantizedAccumulator Q γ g t) - quantizedAccumulator Q γ g t

theorem quantRoundErr_def {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    quantRoundErr Q γ g t = Q (quantizedAccumulator Q γ g t) - quantizedAccumulator Q γ g t := by
  rfl

@[simp, grind =]
theorem quantStateErr_zero {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    quantStateErr Q γ g 0 = 0 := by
  simp [quantStateErr]

/-- Stored-state error recursion $\mathbf{e}_{t+1} = \gamma \mathbf{e}_t +
\boldsymbol{\delta}_{t+1}$. -/
theorem quantStateErr_succ {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    quantStateErr Q γ g (t + 1) =
      γ • quantStateErr Q γ g t + quantRoundErr Q γ g (t + 1) := by
  rw [quantStateErr_def, quantStateErr_def, quantRoundErr_def,
    quantizedBuffer_succ_eq_quantize_accumulator,
    quantizedAccumulator_succ, referenceBuffer_succ, smul_sub]
  abel

/-- Accumulator deviation from the exact-precision reference buffer:
$\mathbf{a}_{t+1} - \mathbf{m}_{t+1} = \gamma \mathbf{e}_t$. -/
theorem quantizedAccumulator_sub_referenceBuffer {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    quantizedAccumulator Q γ g (t + 1) - referenceBuffer γ g (t + 1) =
      γ • quantStateErr Q γ g t := by
  rw [quantizedAccumulator_succ, referenceBuffer_succ, quantStateErr_def, smul_sub]
  abel

/-- Unrolled stored-state error $\mathbf{e}_t = \sum_{s=1}^t \gamma^{t-s}
\boldsymbol{\delta}_s$. -/
theorem quantStateErr_unroll {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    quantStateErr Q γ g t =
      ∑ s ∈ Finset.Icc 1 t, (γ ^ (t - s)) • quantRoundErr Q γ g s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [quantStateErr_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1),
      Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
    rw [smul_smul, ← pow_succ', show t + 1 - s = t - s + 1 by omega]

private theorem lpNorm_sum_le {ι : Type*} {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm q (∑ k ∈ s, f k) ≤ ∑ k ∈ s, Convex.lpNorm q (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Convex.lpNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Convex.lpNorm_add_le hq _ _).trans (add_le_add le_rfl ih)

/-- Triangle-inequality bound on the stored-state error:
$\|\mathbf{e}_t\|_q \le \sum_{s=1}^t \gamma^{t-s} \|\boldsymbol{\delta}_s\|_q$ for
$\gamma \ge 0$ and $q = 1 + \beta \ge 1$. -/
theorem lpNorm_quantStateErr_le {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Convex.lpNorm (ENNReal.ofReal (1 + β)) (quantStateErr Q γ g t) ≤
      ∑ s ∈ Finset.Icc 1 t,
        γ ^ (t - s) * Convex.lpNorm (ENNReal.ofReal (1 + β)) (quantRoundErr Q γ g s) := by
  have h1β : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + β) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [quantStateErr_unroll]
  refine (lpNorm_sum_le h1β _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Convex.lpNorm_smul h1β, abs_of_nonneg (pow_nonneg hγ _)]

/-- Dual-norm Hölder perturbation bound on the transformed update direction
(`quantization_analysis.tex`, Equation `\label{eq:quant-holder}`):
$\|\Phi_\beta(\mathbf{a}_{t+1}) - \Phi_\beta(\mathbf{m}_{t+1})\|_p \le
2^{1-\beta} \gamma^\beta \|\mathbf{e}_t\|_q^\beta$ for $0 < \beta \le 1$, $\gamma \ge 0$,
$q = 1 + \beta$, and $p = (1 + \beta) / \beta$. -/
theorem lpNorm_dual_signedPower_quantizedAccumulator_sub_le {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ β : ℝ} (hγ : 0 ≤ γ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Convex.lpNorm (ENNReal.ofReal (dualExp β))
        (signedPower β (quantizedAccumulator Q γ g (t + 1)) -
          signedPower β (referenceBuffer γ g (t + 1))) ≤
      (2 : ℝ) ^ (1 - β) * γ ^ β *
        Convex.lpNorm (ENNReal.ofReal (1 + β)) (quantStateErr Q γ g t) ^ β := by
  have h1β : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + β) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hholder := lpNorm_dual_signedPower_sub_le hβ0 hβ1
    (quantizedAccumulator Q γ g (t + 1)) (referenceBuffer γ g (t + 1))
  rw [quantizedAccumulator_sub_referenceBuffer, Convex.lpNorm_smul h1β, abs_of_nonneg hγ,
    Real.mul_rpow hγ (Convex.lpNorm_nonneg _ _)] at hholder
  linarith

/-- Numerical illustration of the Hölder exponent $\beta = 0.1$ at $1/128$:
$(1/128)^{0.1} \in (0.61, 0.62)$ (so $(1/128)^{0.1} \approx 0.616$). -/
theorem int8_error_rpow_point_one_bounds :
    (0.61 : ℝ) < (1 / 128 : ℝ) ^ (0.1 : ℝ) ∧ (1 / 128 : ℝ) ^ (0.1 : ℝ) < 0.62 := by
  have h061 : (0.61 : ℝ) = ((0.61 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h062 : (0.62 : ℝ) = ((0.62 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · rw [h061]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  · rw [h062]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)

/-! ### Section 3: Relative Sensitivity of $\Phi_\beta$ Away from Zero -/

private theorem hasDerivAt_scalarSignedPower_of_pos {β x : ℝ} (hx : 0 < x) :
    HasDerivAt (scalarSignedPower β) (β * |x| ^ (β - 1)) x := by
  have h_rpow : HasDerivAt (fun y : ℝ ↦ y ^ β) (β * x ^ (β - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h_eq : (fun y : ℝ ↦ y ^ β) =ᶠ[nhds x] scalarSignedPower β := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (scalarSignedPower_of_pos hy).symm
  rw [abs_of_pos hx]
  exact h_rpow.congr_of_eventuallyEq h_eq.symm

/-- For any $\beta \in \mathbb{R}$ and $x \ne 0$, the scalar signed power transform
$\phi_\beta(x) = \mathrm{sign}(x) |x|^\beta$ is differentiable at $x$ with derivative
$\frac{d}{dx}\phi_\beta(x) = \beta |x|^{\beta - 1}$. -/
theorem hasDerivAt_scalarSignedPower {β x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (scalarSignedPower β) (β * |x| ^ (β - 1)) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hpos_neg : 0 < -x := neg_pos.mpr hneg
    have h1 := hasDerivAt_scalarSignedPower_of_pos (β := β) hpos_neg
    have h2 : HasDerivAt (fun y : ℝ ↦ scalarSignedPower β (-y))
        ((β * |-x| ^ (β - 1)) * (-1)) x :=
      HasDerivAt.comp x h1 (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun y : ℝ ↦ -scalarSignedPower β (-y))
        (-(β * |-x| ^ (β - 1) * (-1))) x :=
      HasDerivAt.neg h2
    have hfn : (fun y : ℝ ↦ -scalarSignedPower β (-y)) = scalarSignedPower β := by
      ext y
      rw [scalarSignedPower_neg, neg_neg]
    rw [hfn, abs_neg, mul_neg_one, neg_neg] at h3
    exact h3
  · exact hasDerivAt_scalarSignedPower_of_pos hpos

/-- Coordinate derivative of the signed power transform away from zero:
$\frac{d}{dx}\phi_\beta(x) = \beta |x|^{\beta - 1}$ for $x \ne 0$. -/
theorem deriv_scalarSignedPower {β x : ℝ} (hx : x ≠ 0) :
    deriv (scalarSignedPower β) x = β * |x| ^ (β - 1) :=
  (hasDerivAt_scalarSignedPower hx).deriv

/-- If $x \ne 0$ and $|\delta| \le \rho |x|$ with $0 \le \rho < 1$, then $x + \delta$ has the
same sign as $x$ and is nonzero. -/
theorem sign_add_eq_of_abs_le_mul {x δ ρ : ℝ} (hx : x ≠ 0) (_hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hδ : |δ| ≤ ρ * |x|) :
    Real.sign (x + δ) = Real.sign x ∧ x + δ ≠ 0 := by
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have hlt : |δ| < |x| := lt_of_le_of_lt hδ ((mul_lt_iff_lt_one_left habs_pos).mpr hρ1)
  rw [abs_lt] at hlt
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hsum_neg : x + δ < 0 := by
      rw [abs_of_neg hx_neg] at hlt
      linarith
    exact ⟨by rw [Real.sign_of_neg hsum_neg, Real.sign_of_neg hx_neg], hsum_neg.ne⟩
  · have hsum_pos : 0 < x + δ := by
      rw [abs_of_pos hx_pos] at hlt
      linarith
    exact ⟨by rw [Real.sign_of_pos hsum_pos, Real.sign_of_pos hx_pos], hsum_pos.ne'⟩

private theorem mul_abs_le_abs_of_mem_Icc {x δ ρ z : ℝ} (hx : x ≠ 0) (hρ1 : ρ < 1)
    (hδ : |δ| ≤ ρ * |x|) (hz : z ∈ Set.Icc (min x (x + δ)) (max x (x + δ))) :
    (1 - ρ) * |x| ≤ |z| ∧ z ≠ 0 := by
  have hz_sub : |z - x| ≤ |δ| := by
    rw [abs_le]
    rcases le_total 0 δ with hδ0 | hδ0
    · rw [Set.mem_Icc, min_eq_left (by linarith), max_eq_right (by linarith)] at hz
      rw [abs_of_nonneg hδ0]
      constructor <;> linarith [hz.1, hz.2]
    · rw [Set.mem_Icc, min_eq_right (by linarith), max_eq_left (by linarith)] at hz
      rw [abs_of_nonpos hδ0]
      constructor <;> linarith [hz.1, hz.2]
  have hlower : (1 - ρ) * |x| ≤ |z| := by
    have htri : |x| - |z| ≤ |x - z| := abs_sub_abs_le_abs_sub x z
    rw [abs_sub_comm] at htri
    linarith
  have hpos : 0 < (1 - ρ) * |x| := mul_pos (sub_pos.mpr hρ1) (abs_pos.mpr hx)
  exact ⟨hlower, abs_pos.mp (lt_of_lt_of_le hpos hlower)⟩

/-- Relative sensitivity of $\phi_\beta$ away from zero (`quantization_analysis.tex`, Equation
`\label{eq:relative-power-sensitivity}`): for $0 < \beta \le 1$, $x \ne 0$, $0 \le \rho < 1$, and
$|\delta| \le \rho |x|$,
$\frac{|\phi_\beta(x + \delta) - \phi_\beta(x)|}{|\phi_\beta(x)|} \le
\beta (1 - \rho)^{\beta - 1} \frac{|\delta|}{|x|}$. -/
theorem abs_scalarSignedPower_add_sub_div_le {β x δ ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hx : x ≠ 0) (_hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : |δ| ≤ ρ * |x|) :
    |scalarSignedPower β (x + δ) - scalarSignedPower β x| / |scalarSignedPower β x| ≤
      β * (1 - ρ) ^ (β - 1) * (|δ| / |x|) := by
  let s : Set ℝ := Set.Icc (min x (x + δ)) (max x (x + δ))
  let C : ℝ := β * ((1 - ρ) * |x|) ^ (β - 1)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have hbase_pos : 0 < (1 - ρ) * |x| := mul_pos h1ρ habs_pos
  have hderiv : ∀ z ∈ s, HasDerivWithinAt (scalarSignedPower β) (β * |z| ^ (β - 1)) s z := by
    intro z hz
    exact (hasDerivAt_scalarSignedPower (mul_abs_le_abs_of_mem_Icc hx hρ1 hδ hz).2).hasDerivWithinAt
  have hbound : ∀ z ∈ s, ‖β * |z| ^ (β - 1)‖ ≤ C := by
    intro z hz
    have hlow := (mul_abs_le_abs_of_mem_Icc hx hρ1 hδ hz).1
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg (abs_nonneg z) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hbase_pos hlow (sub_nonpos.mpr hβ1)) hβ0.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  have hx_pow_pos : 0 < |x| ^ β := Real.rpow_pos_of_pos habs_pos β
  have hx_pow_split : |x| ^ β = |x| ^ (β - 1) * |x| := by
    conv_lhs => rw [← sub_add_cancel β 1, Real.rpow_add habs_pos, Real.rpow_one]
  have hC_eq : C = β * (1 - ρ) ^ (β - 1) * |x| ^ (β - 1) := by
    dsimp [C]
    rw [Real.mul_rpow h1ρ.le habs_pos.le, mul_assoc]
  rw [abs_scalarSignedPower hβ0 x]
  refine (div_le_div_of_nonneg_right hmvt hx_pow_pos.le).trans_eq ?_
  rw [hC_eq, hx_pow_split]
  have hpow1_ne : |x| ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos habs_pos _).ne'
  field_simp [habs_pos.ne', hpow1_ne]

/-- Numerical example of relative power sensitivity at $\beta = 0.1$ and $\rho = 0.01$:
$\beta (1 - \rho)^{\beta - 1} \rho < 0.00101$. -/
theorem relative_power_sensitivity_point_one_example :
    (0.1 : ℝ) * (1 - 0.01 : ℝ) ^ ((0.1 : ℝ) - 1) * 0.01 < 0.00101 := by
  have hpow : (100 / 99 : ℝ) ^ (9 : ℕ) < (101 / 100 : ℝ) ^ (10 : ℕ) := by norm_num
  have hrpow := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 10)
  have hlhs : ((100 / 99 : ℝ) ^ (9 : ℕ)) ^ (1 / 10 : ℝ) = (1 - 0.01 : ℝ) ^ ((0.1 : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (100 / 99 : ℝ) = (99 / 100 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    norm_num
  have hrhs : ((101 / 100 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = (101 / 100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hlhs, hrhs] at hrpow
  linarith

/-! ### Section 4: Second-Moment Quantization Sensitivity in AdamW -/

/-- Quantized AdamW parameter update (without weight decay):
$\theta_{t,i} = \theta_{t-1,i} -
\eta \cdot \frac{\tilde{m}_{t,i}}{\sqrt{\tilde{v}_{t,i}} + \epsilon}$. -/
noncomputable def quantizedAdamWUpdate {d : ℕ} (η ε : ℝ)
    (θ mTilde vTilde : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ θ i - η * (mTilde i / (Real.sqrt (vTilde i) + ε)))

theorem quantizedAdamWUpdate_def {d : ℕ} (η ε : ℝ)
    (θ mTilde vTilde : EuclideanSpace ℝ (Fin d)) :
    quantizedAdamWUpdate η ε θ mTilde vTilde =
      WithLp.toLp 2 (fun i : Fin d ↦ θ i - η * (mTilde i / (Real.sqrt (vTilde i) + ε))) := by
  rfl

@[simp, grind =]
theorem quantizedAdamWUpdate_apply {d : ℕ} (η ε : ℝ)
    (θ mTilde vTilde : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    quantizedAdamWUpdate η ε θ mTilde vTilde i =
      θ i - η * (mTilde i / (Real.sqrt (vTilde i) + ε)) := by
  rfl

/-- AdamW's stabilized reciprocal square-root scaling function
$r_\epsilon(v) = \frac{1}{\sqrt{v} + \epsilon}$. -/
noncomputable def adamRecipSqrt (ε x : ℝ) : ℝ :=
  1 / (Real.sqrt x + ε)

theorem adamRecipSqrt_def (ε x : ℝ) :
    adamRecipSqrt ε x = 1 / (Real.sqrt x + ε) := by
  rfl

/-- First derivative of AdamW's reciprocal square-root scaling function:
$r'_\epsilon(v) = -\frac{1}{2 \sqrt{v} (\sqrt{v} + \epsilon)^2}$. -/
noncomputable def adamRecipSqrtDeriv (ε x : ℝ) : ℝ :=
  -1 / (2 * Real.sqrt x * (Real.sqrt x + ε) ^ 2)

theorem adamRecipSqrtDeriv_def (ε x : ℝ) :
    adamRecipSqrtDeriv ε x = -1 / (2 * Real.sqrt x * (Real.sqrt x + ε) ^ 2) := by
  rfl

theorem quantizedAdamWUpdate_apply_eq_mul_adamRecipSqrt {d : ℕ} (η ε : ℝ)
    (θ mTilde vTilde : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    quantizedAdamWUpdate η ε θ mTilde vTilde i =
      θ i - η * mTilde i * adamRecipSqrt ε (vTilde i) := by
  rw [quantizedAdamWUpdate_apply, adamRecipSqrt_def]
  ring

/-- For $x > 0$ and $\epsilon \ge 0$, `adamRecipSqrt ε` has derivative
`adamRecipSqrtDeriv ε x` at $x$. -/
theorem hasDerivAt_adamRecipSqrt {ε x : ℝ} (hx : 0 < x) (hε : 0 ≤ ε) :
    HasDerivAt (adamRecipSqrt ε) (adamRecipSqrtDeriv ε x) x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hden_pos : 0 < Real.sqrt x + ε := by linarith
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.sqrt y + ε) (1 / (2 * Real.sqrt x)) x :=
    (Real.hasDerivAt_sqrt hx.ne').add_const ε
  have h2 : HasDerivAt (adamRecipSqrt ε)
      ((0 * (Real.sqrt x + ε) - 1 * (1 / (2 * Real.sqrt x))) / (Real.sqrt x + ε) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div h1 hden_pos.ne'
  refine h2.congr_deriv ?_
  rw [adamRecipSqrtDeriv]
  field_simp [hsqrt_pos.ne', hden_pos.ne']
  ring

/-- Exact derivative formula for `adamRecipSqrt ε` at $x > 0$ when $\epsilon \ge 0$. -/
theorem deriv_adamRecipSqrt {ε x : ℝ} (hx : 0 < x) (hε : 0 ≤ ε) :
    deriv (adamRecipSqrt ε) x = adamRecipSqrtDeriv ε x :=
  (hasDerivAt_adamRecipSqrt hx hε).deriv

/-- First-order Taylor approximation of `adamRecipSqrt ε` around $v$ with perturbation $\delta$:
$r_\epsilon(v) + r'_\epsilon(v) \delta$. -/
noncomputable def adamRecipSqrtFirstOrderTaylor (ε v δ : ℝ) : ℝ :=
  adamRecipSqrt ε v + adamRecipSqrtDeriv ε v * δ

theorem adamRecipSqrtFirstOrderTaylor_def (ε v δ : ℝ) :
    adamRecipSqrtFirstOrderTaylor ε v δ = adamRecipSqrt ε v + adamRecipSqrtDeriv ε v * δ := by
  rfl

/-- Explicit reciprocal square-root first-order Taylor formula:
$r_\epsilon(v) + r'_\epsilon(v) \delta =
\frac{1}{\sqrt{v} + \epsilon} - \frac{\delta}{2 \sqrt{v} (\sqrt{v} + \epsilon)^2}$. -/
theorem adamRecipSqrt_firstOrderTaylor (ε v δ : ℝ) :
    adamRecipSqrtFirstOrderTaylor ε v δ =
      1 / (Real.sqrt v + ε) - δ / (2 * Real.sqrt v * (Real.sqrt v + ε) ^ 2) := by
  rw [adamRecipSqrtFirstOrderTaylor, adamRecipSqrt, adamRecipSqrtDeriv]
  ring

/-- Rigorous first-order Taylor expansion of `adamRecipSqrt ε` around $v > 0$:
$r_\epsilon(v + \delta) - (r_\epsilon(v) + r'_\epsilon(v)\delta) = o(\delta)$ as $\delta \to 0$. -/
theorem adamRecipSqrt_isLittleO_firstOrderTaylor {ε v : ℝ} (hv : 0 < v) (hε : 0 ≤ ε) :
    (fun δ : ℝ ↦ adamRecipSqrt ε (v + δ) - adamRecipSqrtFirstOrderTaylor ε v δ) =o[nhds 0]
      (id : ℝ → ℝ) := by
  have h1 : HasDerivAt (adamRecipSqrt ε) (adamRecipSqrtDeriv ε v) v :=
    hasDerivAt_adamRecipSqrt hv hε
  have ht : Tendsto (fun δ : ℝ ↦ v + δ) (nhds 0) (nhds v) := by
    simpa using (tendsto_const_nhds (x := v)).add (tendsto_id (x := nhds (0 : ℝ)))
  have ho := h1.isLittleO.comp_tendsto ht
  refine ho.congr' (Eventually.of_forall fun δ ↦ ?_) (Eventually.of_forall fun δ ↦ ?_)
  · simp only [Function.comp_apply, adamRecipSqrtFirstOrderTaylor, add_sub_cancel_left, smul_eq_mul]
    ring
  · simp

/-- Exact amplification of AdamW's reciprocal square-root factor when a second moment $v \ge 0$
is rounded to zero: $r_\epsilon(0) / r_\epsilon(v) = (\sqrt{v} + \epsilon) / \epsilon$. -/
theorem adamRecipSqrt_round_zero_ratio {ε v : ℝ} (_hv : 0 ≤ v) (hε : 0 < ε) :
    adamRecipSqrt ε 0 / adamRecipSqrt ε v = (Real.sqrt v + ε) / ε := by
  have hden : 0 < Real.sqrt v + ε := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg v) hε
  rw [adamRecipSqrt_def, adamRecipSqrt_def, Real.sqrt_zero, zero_add]
  field_simp [hε.ne', hden.ne']

private theorem sqrt_one_e_neg_eight : Real.sqrt (1e-8 : ℝ) = 1e-4 := by
  have h : (1e-8 : ℝ) = (1e-4 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- At $v = 10^{-8}$ and $\epsilon = 10^{-8}$, rounding $v$ to zero multiplies AdamW's
reciprocal square-root factor by exactly $10{,}001$. -/
theorem adamRecipSqrt_round_zero_ratio_ten_neg_eight :
    adamRecipSqrt 1e-8 0 / adamRecipSqrt 1e-8 1e-8 = 10001 := by
  rw [adamRecipSqrt_round_zero_ratio (by norm_num) (by norm_num), sqrt_one_e_neg_eight]
  norm_num

/-- Unrolled coordinate second-moment accumulator
$v_{t,i} = \sum_{k=0}^{t-1} \beta_2^k g_{t-k,i}^2$. -/
noncomputable def secondMomentUnroll {d : ℕ} (β₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) : ℝ :=
  ∑ k ∈ Finset.range t, β₂ ^ k * (g (t - k) i) ^ 2

theorem secondMomentUnroll_def {d : ℕ} (β₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    secondMomentUnroll β₂ g t i = ∑ k ∈ Finset.range t, β₂ ^ k * (g (t - k) i) ^ 2 := by
  rfl

/-- Adam's EMA second-moment accumulator $v_{0,i} = 0$,
$v_{t,i} = \beta_2 v_{t-1,i} + (1 - \beta_2) g_{t,i}^2$. -/
noncomputable def adamSecondMomentRollout {d : ℕ} (β₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → Fin d → ℝ
  | 0, _ => 0
  | t + 1, i => β₂ * adamSecondMomentRollout β₂ g t i + (1 - β₂) * (g (t + 1) i) ^ 2

@[simp, grind =]
theorem adamSecondMomentRollout_zero {d : ℕ} (β₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adamSecondMomentRollout β₂ g 0 i = 0 := by
  rfl

@[simp, grind =]
theorem adamSecondMomentRollout_succ {d : ℕ} (β₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    adamSecondMomentRollout β₂ g (t + 1) i =
      β₂ * adamSecondMomentRollout β₂ g t i + (1 - β₂) * (g (t + 1) i) ^ 2 := by
  rfl

theorem adamSecondMomentRollout_eq_mul_secondMomentUnroll {d : ℕ} (β₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    adamSecondMomentRollout β₂ g t i = (1 - β₂) * secondMomentUnroll β₂ g t i := by
  induction t with
  | zero => simp [secondMomentUnroll]
  | succ t ih =>
    rw [adamSecondMomentRollout_succ, ih, secondMomentUnroll_def, secondMomentUnroll_def,
      Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, mul_add]
    congr 1
    rw [← mul_assoc, mul_comm β₂ (1 - β₂), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ, ← mul_assoc, ← pow_succ']

/-- Second-moment accumulation scales quadratically by $c^2$ under uniform gradient scaling by
$c$. -/
theorem secondMomentUnroll_smul {d : ℕ} (β₂ c : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    secondMomentUnroll β₂ (fun s ↦ c • g s) t i = c ^ 2 * secondMomentUnroll β₂ g t i := by
  rw [secondMomentUnroll_def, secondMomentUnroll_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Adam's EMA second-moment rollout scales quadratically by $c^2$ under uniform gradient scaling
by $c$. -/
theorem adamSecondMomentRollout_smul {d : ℕ} (β₂ c : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    adamSecondMomentRollout β₂ (fun s ↦ c • g s) t i =
      c ^ 2 * adamSecondMomentRollout β₂ g t i := by
  rw [adamSecondMomentRollout_eq_mul_secondMomentUnroll,
    adamSecondMomentRollout_eq_mul_secondMomentUnroll, secondMomentUnroll_smul]
  ring

end Papers.arxiv_2605_10335
