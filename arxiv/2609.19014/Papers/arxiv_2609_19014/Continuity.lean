module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "A Direct Proof of the
   Locally Dense Graphon Inequality", arXiv:2609.19014, https://arxiv.org/abs/2609.19014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19014.KernelSetup

import Mathlib.MeasureTheory.Function.Floor

/-!
# `L^1` Continuity of Kernel Quadratic Forms and Dyadic Simple Approximations

This module establishes the `L^1` Lipschitz continuity estimate for `L^∞` kernel quadratic forms
together with the pointwise, measurability, simple-function, `L^1`, and quadratic-form approximation
properties of the dyadic floor truncations `f_N = 2^{-N} ⌊2^N f⌋` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_19014.kernelQuadForm_sub_kernelQuadForm`: bilinear telescoping identity
  `q(f) - q(g) = b(f - g, f) + b(g, f - g)` for integrable functions and `L^∞` kernels.
- `Papers.arxiv_2609_19014.abs_kernelBilinForm_le`,
  `Papers.arxiv_2609_19014.abs_kernelQuadForm_sub_le_of_integrable`: general `L^∞`-`L^1` bilinear
  and quadratic-form difference bounds on arbitrary measure spaces.
- `Papers.arxiv_2609_19014.abs_kernelQuadForm_sub_le`,
  `Papers.arxiv_2609_19014.abs_kernelQuadForm_sub_le_two_mul_measureReal`,
  `Papers.arxiv_2609_19014.mul_add_eLpNorm_one_le_two_mul`,
  `Papers.arxiv_2609_19014.abs_kernelQuadForm_sub_le_two_mul`: `[0, 1]`-valued `L^1` continuity
  bounds on finite and probability measure spaces.
- `Papers.arxiv_2609_19014.dyadicFloorApprox`,
  `Papers.arxiv_2609_19014.dyadicFloorSimpleFunc`: the dyadic floor approximations
  `f_N(x) = 2^{-N} ⌊2^N f(x)⌋` and their bundled `SimpleFunc` realization for `[0, 1]`-valued
  measurable functions.
- `Papers.arxiv_2609_19014.dyadicFloorApprox_le`,
  `Papers.arxiv_2609_19014.sub_dyadicFloorApprox_le`,
  `Papers.arxiv_2609_19014.abs_sub_dyadicFloorApprox_le`,
  `Papers.arxiv_2609_19014.dyadicFloorApprox_mem_Icc`,
  `Papers.arxiv_2609_19014.measurable_dyadicFloorApprox`,
  `Papers.arxiv_2609_19014.dyadicFloorApprox_eq_sum_indicator`: pointwise error bounds, `[0, 1]`
  range invariance, measurability, and explicit disjoint level-set indicator expansion of
  `dyadicFloorApprox`.
- `Papers.arxiv_2609_19014.eLpNorm_sub_dyadicFloorApprox_le_mul_measureReal`,
  `Papers.arxiv_2609_19014.eLpNorm_sub_dyadicFloorApprox_le`,
  `Papers.arxiv_2609_19014.abs_kernelQuadForm_sub_dyadicFloorApprox_le_mul_measureReal_sq`,
  `Papers.arxiv_2609_19014.abs_kernelQuadForm_sub_dyadicFloorApprox_le`,
  `Papers.arxiv_2609_19014.kernelQuadForm_dyadicFloorApprox_sub_le`: quantitative `2^{-N}` `L^1`
  bounds and `2^{1 - N} ‖K‖_∞` quadratic-form approximation bounds.

## Source correspondence

`locally_dense_graphon.tex` (`arXiv:2609.19014`):
- `\label{lem:continuity}` and `\label{eq:L1-bound}`:
  `kernelQuadForm_sub_kernelQuadForm`, `abs_kernelBilinForm_le`,
  `abs_kernelQuadForm_sub_le_of_integrable`, `abs_kernelQuadForm_sub_le`,
  `mul_add_eLpNorm_one_le_two_mul`, `abs_kernelQuadForm_sub_le_two_mul`,
  `abs_kernelQuadForm_sub_le_two_mul_measureReal`
- Dyadic simple approximations in the proofs of `\label{thm:kernel}` and `\label{cor:quantitative}`:
  `dyadicFloorApprox`, `dyadicFloorApprox_def`, `dyadicFloorApprox_apply`, `dyadicFloorApprox_le`,
  `sub_dyadicFloorApprox_le`, `abs_sub_dyadicFloorApprox_le`, `dyadicFloorApprox_mem_Icc`,
  `measurable_dyadicFloorApprox`, `dyadicFloorSimpleFunc`, `coe_dyadicFloorSimpleFunc`,
  `dyadicFloorApprox_eq_sum_indicator`, `eLpNorm_sub_dyadicFloorApprox_le_mul_measureReal`,
  `eLpNorm_sub_dyadicFloorApprox_le`,
  `abs_kernelQuadForm_sub_dyadicFloorApprox_le_mul_measureReal_sq`,
  `abs_kernelQuadForm_sub_dyadicFloorApprox_le`, `kernelQuadForm_dyadicFloorApprox_sub_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19014

open Function MeasureTheory Set
open scoped ENNReal

section IntegrableContinuity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : Ω → Ω → ℝ}

/-- Bilinear telescoping identity for kernel quadratic forms: for `K ∈ L^∞(μ.prod μ)` and
`μ`-integrable `f, g : Ω → ℝ`, `q(f) - q(g) = b(f - g, f) + b(g, f - g)`. -/
theorem kernelQuadForm_sub_kernelQuadForm
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    kernelQuadForm μ K f - kernelQuadForm μ K g =
      kernelBilinForm μ K (f - g) f + kernelBilinForm μ K g (f - g) := by
  have hff : Integrable (fun z : Ω × Ω ↦ f z.1 * K z.1 z.2 * f z.2) (μ.prod μ) :=
    integrable_kernelBilinIntegrand hK hf hf
  have hgg : Integrable (fun z : Ω × Ω ↦ g z.1 * K z.1 z.2 * g z.2) (μ.prod μ) :=
    integrable_kernelBilinIntegrand hK hg hg
  have hfgf : Integrable (fun z : Ω × Ω ↦ (f - g) z.1 * K z.1 z.2 * f z.2) (μ.prod μ) :=
    integrable_kernelBilinIntegrand hK (hf.sub hg) hf
  have hgfg : Integrable (fun z : Ω × Ω ↦ g z.1 * K z.1 z.2 * (f - g) z.2) (μ.prod μ) :=
    integrable_kernelBilinIntegrand hK hg (hf.sub hg)
  rw [kernelQuadForm_def, kernelQuadForm_def, kernelBilinForm_def, kernelBilinForm_def,
    ← integral_sub hff hgg, ← integral_add hfgf hgfg]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp; ring)

/-- `L^∞`-`L^1` estimate for the kernel bilinear pairing: for `K ∈ L^∞(μ.prod μ)` and
`μ`-integrable `h, k : Ω → ℝ`, `|b(h, k)| ≤ ‖K‖_∞ * ‖h‖_1 * ‖k‖_1`. -/
theorem abs_kernelBilinForm_le
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {h k : Ω → ℝ}
    (hh : Integrable h μ) (hk : Integrable k μ) :
    |kernelBilinForm μ K h k| ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        (eLpNorm h 1 μ).toReal * (eLpNorm k 1 μ).toReal := by
  have hae : ∀ᵐ z ∂(μ.prod μ),
      ‖h z.1 * K z.1 z.2 * k z.2‖ₑ ≤
        eLpNorm (uncurry K) ⊤ (μ.prod μ) * ‖h z.1‖ₑ * ‖k z.2‖ₑ := by
    refine (eNorm_ae_le_eLpNormEssSup (uncurry K) (μ.prod μ)).mono fun z hz ↦ ?_
    have hle : ‖K z.1 z.2‖ₑ ≤ eLpNorm (uncurry K) ⊤ (μ.prod μ) := by
      rw [eLpNorm_exponent_top hK.aestronglyMeasurable]
      exact hz
    calc
      ‖h z.1 * K z.1 z.2 * k z.2‖ₑ = ‖K z.1 z.2‖ₑ * ‖h z.1‖ₑ * ‖k z.2‖ₑ := by
        simp only [eNorm_mul]; ring
      _ ≤ eLpNorm (uncurry K) ⊤ (μ.prod μ) * ‖h z.1‖ₑ * ‖k z.2‖ₑ := by gcongr
  have henorm : ‖kernelBilinForm μ K h k‖ₑ ≤
      eLpNorm (uncurry K) ⊤ (μ.prod μ) * eLpNorm h 1 μ * eLpNorm k 1 μ := by
    rw [kernelBilinForm_def]
    calc
      ‖∫ z, h z.1 * K z.1 z.2 * k z.2 ∂(μ.prod μ)‖ₑ
          ≤ ∫⁻ z, ‖h z.1 * K z.1 z.2 * k z.2‖ₑ ∂(μ.prod μ) :=
        eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ z, eLpNorm (uncurry K) ⊤ (μ.prod μ) * ‖h z.1‖ₑ * ‖k z.2‖ₑ ∂(μ.prod μ) :=
        lintegral_mono_ae hae
      _ ≤ ∫⁻ x, ∫⁻ y, eLpNorm (uncurry K) ⊤ (μ.prod μ) * ‖h x‖ₑ * ‖k y‖ₑ ∂μ ∂μ :=
        lintegral_prod_le _
      _ = eLpNorm (uncurry K) ⊤ (μ.prod μ) * eLpNorm h 1 μ * eLpNorm k 1 μ := by
        simp_rw [lintegral_const_mul'' _ hk.aestronglyMeasurable.eNorm]
        rw [lintegral_mul_const'' _ (hh.aestronglyMeasurable.eNorm.const_mul _),
          lintegral_const_mul'' _ hh.aestronglyMeasurable.eNorm,
          eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable]
  have hfin : eLpNorm (uncurry K) ⊤ (μ.prod μ) * eLpNorm h 1 μ * eLpNorm k 1 μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.eLpNorm_lt_top.ne
      (memLp_one_iff_integrable.mpr hh).eLpNorm_lt_top.ne)
      (memLp_one_iff_integrable.mpr hk).eLpNorm_lt_top.ne
  simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin henorm

/-- General `L^1` difference estimate for kernel quadratic forms: for `K ∈ L^∞(μ.prod μ)` and
`μ`-integrable `f, g : Ω → ℝ`, `|q(f) - q(g)| ≤ ‖K‖_∞ * (‖f‖_1 + ‖g‖_1) * ‖f - g‖_1`. -/
theorem abs_kernelQuadForm_sub_le_of_integrable
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    |kernelQuadForm μ K f - kernelQuadForm μ K g| ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        ((eLpNorm f 1 μ).toReal + (eLpNorm g 1 μ).toReal) *
        (eLpNorm (f - g) 1 μ).toReal := by
  rw [kernelQuadForm_sub_kernelQuadForm hK hf hg]
  calc
    |kernelBilinForm μ K (f - g) f + kernelBilinForm μ K g (f - g)|
        ≤ |kernelBilinForm μ K (f - g) f| + |kernelBilinForm μ K g (f - g)| := abs_add_le _ _
    _ ≤ (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
          (eLpNorm (f - g) 1 μ).toReal * (eLpNorm f 1 μ).toReal +
        (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
          (eLpNorm g 1 μ).toReal * (eLpNorm (f - g) 1 μ).toReal :=
      add_le_add (abs_kernelBilinForm_le hK (hf.sub hg) hf)
        (abs_kernelBilinForm_le hK hg (hf.sub hg))
    _ = (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
          ((eLpNorm f 1 μ).toReal + (eLpNorm g 1 μ).toReal) *
          (eLpNorm (f - g) 1 μ).toReal := by ring

end IntegrableContinuity

section FiniteMeasureContinuity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma integrable_of_mem_Icc_zero_one {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) :
    Integrable f μ :=
  Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable (ae_of_all _ hf_mem)

private lemma eLpNorm_one_toReal_le_measureReal_univ {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) :
    (eLpNorm f 1 μ).toReal ≤ μ.real univ := by
  have hf_int : Integrable f μ := integrable_of_mem_Icc_zero_one hf_meas hf_mem
  rw [eLpNorm_one_toReal_eq_integral_of_nonneg hf_int (ae_of_all _ fun x ↦ (hf_mem x).1)]
  calc
    ∫ x, f x ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ :=
      integral_mono hf_int (integrable_const 1) (fun x ↦ (hf_mem x).2)
    _ = μ.real univ := by simp

/-- On a finite measure space, any measurable `f, g : Ω → [0, 1]` and `K ∈ L^∞(μ.prod μ)` satisfy
`|q(f) - q(g)| ≤ ‖K‖_∞ * (‖f‖_1 + ‖g‖_1) * ‖f - g‖_1`. -/
theorem abs_kernelQuadForm_sub_le {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {f g : Ω → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_mem : ∀ x, f x ∈ Icc 0 1) (hg_mem : ∀ x, g x ∈ Icc 0 1) :
    |kernelQuadForm μ K f - kernelQuadForm μ K g| ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        ((eLpNorm f 1 μ).toReal + (eLpNorm g 1 μ).toReal) *
        (eLpNorm (f - g) 1 μ).toReal :=
  abs_kernelQuadForm_sub_le_of_integrable hK
    (integrable_of_mem_Icc_zero_one hf_meas hf_mem)
    (integrable_of_mem_Icc_zero_one hg_meas hg_mem)

/-- On a finite measure space, any measurable `f, g : Ω → [0, 1]` and `K ∈ L^∞(μ.prod μ)` satisfy
`|q(f) - q(g)| ≤ 2 * μ.real univ * ‖K‖_∞ * ‖f - g‖_1`. -/
theorem abs_kernelQuadForm_sub_le_two_mul_measureReal {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {f g : Ω → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_mem : ∀ x, f x ∈ Icc 0 1) (hg_mem : ∀ x, g x ∈ Icc 0 1) :
    |kernelQuadForm μ K f - kernelQuadForm μ K g| ≤
      2 * μ.real univ * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        (eLpNorm (f - g) 1 μ).toReal := by
  have hf_le : (eLpNorm f 1 μ).toReal ≤ μ.real univ :=
    eLpNorm_one_toReal_le_measureReal_univ hf_meas hf_mem
  have hg_le : (eLpNorm g 1 μ).toReal ≤ μ.real univ :=
    eLpNorm_one_toReal_le_measureReal_univ hg_meas hg_mem
  refine (abs_kernelQuadForm_sub_le hK hf_meas hg_meas hf_mem hg_mem).trans ?_
  calc
    (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        ((eLpNorm f 1 μ).toReal + (eLpNorm g 1 μ).toReal) *
        (eLpNorm (f - g) 1 μ).toReal
        ≤ (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
            (μ.real univ + μ.real univ) * (eLpNorm (f - g) 1 μ).toReal := by
          gcongr
    _ = 2 * μ.real univ * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
          (eLpNorm (f - g) 1 μ).toReal := by ring

end FiniteMeasureContinuity

section ProbabilityMeasureContinuity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- On a probability space, measurable functions `f, g : Ω → [0, 1]` have `‖f‖_1 + ‖g‖_1 ≤ 2`, so
`‖K‖_∞ * (‖f‖_1 + ‖g‖_1) * ‖f - g‖_1 ≤ 2 * ‖K‖_∞ * ‖f - g‖_1`. -/
theorem mul_add_eLpNorm_one_le_two_mul {K : Ω → Ω → ℝ} {f g : Ω → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_mem : ∀ x, f x ∈ Icc 0 1) (hg_mem : ∀ x, g x ∈ Icc 0 1) :
    (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        ((eLpNorm f 1 μ).toReal + (eLpNorm g 1 μ).toReal) *
        (eLpNorm (f - g) 1 μ).toReal ≤
      2 * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        (eLpNorm (f - g) 1 μ).toReal := by
  have hf_le : (eLpNorm f 1 μ).toReal ≤ 1 := by
    simpa using eLpNorm_one_toReal_le_measureReal_univ (μ := μ) hf_meas hf_mem
  have hg_le : (eLpNorm g 1 μ).toReal ≤ 1 := by
    simpa using eLpNorm_one_toReal_le_measureReal_univ (μ := μ) hg_meas hg_mem
  calc
    (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        ((eLpNorm f 1 μ).toReal + (eLpNorm g 1 μ).toReal) *
        (eLpNorm (f - g) 1 μ).toReal
        ≤ (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal * (1 + 1) *
            (eLpNorm (f - g) 1 μ).toReal := by
          gcongr
    _ = 2 * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
          (eLpNorm (f - g) 1 μ).toReal := by ring

/-- **`L^1` continuity of kernel quadratic forms on probability spaces**: for `K ∈ L^∞(μ.prod μ)`
and measurable `f, g : Ω → [0, 1]`, `|q(f) - q(g)| ≤ 2 * ‖K‖_∞ * ‖f - g‖_1`. -/
theorem abs_kernelQuadForm_sub_le_two_mul {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {f g : Ω → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_mem : ∀ x, f x ∈ Icc 0 1) (hg_mem : ∀ x, g x ∈ Icc 0 1) :
    |kernelQuadForm μ K f - kernelQuadForm μ K g| ≤
      2 * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        (eLpNorm (f - g) 1 μ).toReal :=
  (abs_kernelQuadForm_sub_le hK hf_meas hg_meas hf_mem hg_mem).trans
    (mul_add_eLpNorm_one_le_two_mul hf_meas hg_meas hf_mem hg_mem)

end ProbabilityMeasureContinuity

section DyadicFloorPointwise

variable {Ω : Type*}

/-- The **dyadic floor approximation** `f_N(x) = 2^{-N} ⌊2^N f(x)⌋` of `f : Ω → ℝ` at scale
`N : ℕ`, written with the integer power `(2 : ℝ) ^ (-(N : ℤ))`. -/
noncomputable def dyadicFloorApprox (N : ℕ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  (2 : ℝ) ^ (-(N : ℤ)) * (⌊(2 : ℝ) ^ N * f x⌋ : ℝ)

/-- Unapplied function equation for `dyadicFloorApprox`. -/
theorem dyadicFloorApprox_def (N : ℕ) (f : Ω → ℝ) :
    dyadicFloorApprox N f = fun x ↦ (2 : ℝ) ^ (-(N : ℤ)) * (⌊(2 : ℝ) ^ N * f x⌋ : ℝ) := by
  rfl

/-- Pointwise evaluation of `dyadicFloorApprox`. -/
@[simp, grind =]
theorem dyadicFloorApprox_apply (N : ℕ) (f : Ω → ℝ) (x : Ω) :
    dyadicFloorApprox N f x = (2 : ℝ) ^ (-(N : ℤ)) * (⌊(2 : ℝ) ^ N * f x⌋ : ℝ) := by
  rfl

private lemma two_zpow_neg_mul_two_pow (N : ℕ) :
    (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ N = 1 := by
  rw [← zpow_natCast (2 : ℝ) N, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), neg_add_cancel,
    zpow_zero]

/-- Pointwise lower-approximation property: `dyadicFloorApprox N f x ≤ f x` for every `N : ℕ`,
`f : Ω → ℝ`, and `x : Ω`. -/
theorem dyadicFloorApprox_le (N : ℕ) (f : Ω → ℝ) (x : Ω) :
    dyadicFloorApprox N f x ≤ f x := by
  have hpos : 0 ≤ (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  calc
    dyadicFloorApprox N f x
        ≤ (2 : ℝ) ^ (-(N : ℤ)) * ((2 : ℝ) ^ N * f x) :=
      mul_le_mul_of_nonneg_left (Int.floor_le _) hpos
    _ = ((2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ N) * f x := by ring
    _ = f x := by rw [two_zpow_neg_mul_two_pow, one_mul]

/-- Pointwise upper error bound: `f x - dyadicFloorApprox N f x ≤ 2^{-N}` for every `N : ℕ`,
`f : Ω → ℝ`, and `x : Ω`. -/
theorem sub_dyadicFloorApprox_le (N : ℕ) (f : Ω → ℝ) (x : Ω) :
    f x - dyadicFloorApprox N f x ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
  have hpos : 0 ≤ (2 : ℝ) ^ (-(N : ℤ)) := by positivity
  have hlt : (2 : ℝ) ^ N * f x - (⌊(2 : ℝ) ^ N * f x⌋ : ℝ) ≤ 1 := by
    linarith [Int.lt_floor_add_one ((2 : ℝ) ^ N * f x)]
  have hsub : f x - dyadicFloorApprox N f x =
      (2 : ℝ) ^ (-(N : ℤ)) * ((2 : ℝ) ^ N * f x - (⌊(2 : ℝ) ^ N * f x⌋ : ℝ)) := by
    calc
      f x - dyadicFloorApprox N f x
          = ((2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ N) * f x -
              (2 : ℝ) ^ (-(N : ℤ)) * (⌊(2 : ℝ) ^ N * f x⌋ : ℝ) := by
            rw [dyadicFloorApprox_apply, two_zpow_neg_mul_two_pow, one_mul]
      _ = (2 : ℝ) ^ (-(N : ℤ)) * ((2 : ℝ) ^ N * f x - (⌊(2 : ℝ) ^ N * f x⌋ : ℝ)) := by ring
  rw [hsub]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hlt hpos

/-- Pointwise uniform error bound: `|f x - dyadicFloorApprox N f x| ≤ 2^{-N}` for every `N : ℕ`,
`f : Ω → ℝ`, and `x : Ω`. -/
theorem abs_sub_dyadicFloorApprox_le (N : ℕ) (f : Ω → ℝ) (x : Ω) :
    |f x - dyadicFloorApprox N f x| ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (dyadicFloorApprox_le N f x))]
  exact sub_dyadicFloorApprox_le N f x

/-- If `f` takes values in `[0, 1]`, then `dyadicFloorApprox N f` also takes values in `[0, 1]` for
every `N : ℕ`. -/
theorem dyadicFloorApprox_mem_Icc {N : ℕ} {f : Ω → ℝ}
    (hf : ∀ x, f x ∈ Icc 0 1) (x : Ω) :
    dyadicFloorApprox N f x ∈ Icc 0 1 := by
  refine ⟨?_, (dyadicFloorApprox_le N f x).trans (hf x).2⟩
  have hpow : 0 ≤ (2 : ℝ) ^ N * f x := mul_nonneg (by positivity) (hf x).1
  have hfloor : 0 ≤ (⌊(2 : ℝ) ^ N * f x⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hpow
  exact mul_nonneg (by positivity) hfloor

private lemma floor_two_pow_mul_mem_Icc {N : ℕ} {f : Ω → ℝ}
    (hf : ∀ x, f x ∈ Icc 0 1) (x : Ω) :
    ⌊(2 : ℝ) ^ N * f x⌋ ∈ Icc (0 : ℤ) ((2 ^ N : ℕ) : ℤ) := by
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) (hf x).1), ?_⟩
  rw [Int.floor_le_iff]
  have hle : (2 : ℝ) ^ N * f x ≤ (2 : ℝ) ^ N :=
    mul_le_of_le_one_right (by positivity) (hf x).2
  push_cast
  linarith

/-- Explicit finite disjoint level-set indicator expansion of `dyadicFloorApprox N f` for any
`[0, 1]`-valued function `f : Ω → ℝ`. -/
theorem dyadicFloorApprox_eq_sum_indicator (N : ℕ) {f : Ω → ℝ}
    (hf_mem : ∀ x, f x ∈ Icc 0 1) (x : Ω) :
    dyadicFloorApprox N f x =
      ∑ k ∈ Finset.Icc (0 : ℕ) (2 ^ N),
        ((2 : ℝ) ^ (-(N : ℤ)) * (k : ℝ)) *
          {y : Ω | ⌊(2 : ℝ) ^ N * f y⌋ = (k : ℤ)}.indicator 1 x := by
  obtain ⟨hk0, hk1⟩ := floor_two_pow_mul_mem_Icc (N := N) hf_mem x
  lift ⌊(2 : ℝ) ^ N * f x⌋ to ℕ using hk0 with k₀ hk₀
  have hk₀_mem : k₀ ∈ Finset.Icc (0 : ℕ) (2 ^ N) :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le k₀, Int.ofNat_le.mp hk1⟩
  rw [Finset.sum_eq_single k₀]
  · simp [dyadicFloorApprox_apply, ← hk₀]
  · intro k _ hk_ne
    have hnot : x ∉ {y : Ω | ⌊(2 : ℝ) ^ N * f y⌋ = (k : ℤ)} := by
      simp only [mem_ofPred_eq, ← hk₀, Nat.cast_inj]
      exact Ne.symm hk_ne
    simp [hnot]
  · intro hnot
    exact absurd hk₀_mem hnot

end DyadicFloorPointwise

section DyadicFloorSimpleFunc

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of `dyadicFloorApprox N f` for every measurable `f : Ω → ℝ` and `N : ℕ`. -/
theorem measurable_dyadicFloorApprox (N : ℕ) {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (dyadicFloorApprox N f) := by
  rw [dyadicFloorApprox_def]
  exact ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
    (hf.const_mul ((2 : ℝ) ^ N)).floor).const_mul _

/-- Bundled `MeasureTheory.SimpleFunc` realization of `dyadicFloorApprox N f` for any measurable
`f : Ω → [0, 1]` and `N : ℕ`. -/
noncomputable def dyadicFloorSimpleFunc (N : ℕ) (f : Ω → ℝ)
    (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) : SimpleFunc Ω ℝ where
  toFun := dyadicFloorApprox N f
  measurableSet_fiber' y := measurable_dyadicFloorApprox N hf (measurableSet_singleton y)
  finite_range' := by
    refine ((finite_Icc (0 : ℤ) ((2 ^ N : ℕ) : ℤ)).image
      (fun k : ℤ ↦ (2 : ℝ) ^ (-(N : ℤ)) * (k : ℝ))).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨⌊(2 : ℝ) ^ N * f x⌋, floor_two_pow_mul_mem_Icc hf_mem x, rfl⟩

/-- Coercion of `dyadicFloorSimpleFunc` to a function recovers `dyadicFloorApprox`. -/
@[simp, grind =]
theorem coe_dyadicFloorSimpleFunc (N : ℕ) (f : Ω → ℝ)
    (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) :
    ⇑(dyadicFloorSimpleFunc N f hf hf_mem) = dyadicFloorApprox N f := by
  rfl

end DyadicFloorSimpleFunc

section DyadicFloorApproximationBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a finite measure space, the `L^1` error of `dyadicFloorApprox N f` satisfies
`‖f - f_N‖_1 ≤ 2^{-N} * μ.real univ` for every measurable `f : Ω → [0, 1]` and `N : ℕ`. -/
theorem eLpNorm_sub_dyadicFloorApprox_le_mul_measureReal {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) (N : ℕ) :
    (eLpNorm (f - dyadicFloorApprox N f) 1 μ).toReal ≤
      (2 : ℝ) ^ (-(N : ℤ)) * μ.real univ := by
  have hf_int : Integrable f μ := integrable_of_mem_Icc_zero_one hf hf_mem
  have hfn_int : Integrable (dyadicFloorApprox N f) μ :=
    integrable_of_mem_Icc_zero_one (measurable_dyadicFloorApprox N hf)
      (dyadicFloorApprox_mem_Icc hf_mem)
  rw [eLpNorm_one_toReal_eq_integral_of_nonneg (hf_int.sub hfn_int)
    (ae_of_all _ fun x ↦ sub_nonneg.mpr (dyadicFloorApprox_le N f x))]
  calc
    ∫ x, (f - dyadicFloorApprox N f) x ∂μ
        ≤ ∫ _x, (2 : ℝ) ^ (-(N : ℤ)) ∂μ :=
      integral_mono (hf_int.sub hfn_int) (integrable_const _)
        (fun x ↦ sub_dyadicFloorApprox_le N f x)
    _ = (2 : ℝ) ^ (-(N : ℤ)) * μ.real univ := by
      simp [mul_comm]

/-- On a probability space, the `L^1` error of `dyadicFloorApprox N f` satisfies
`‖f - f_N‖_1 ≤ 2^{-N}` for every measurable `f : Ω → [0, 1]` and `N : ℕ`. -/
theorem eLpNorm_sub_dyadicFloorApprox_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) (N : ℕ) :
    (eLpNorm (f - dyadicFloorApprox N f) 1 μ).toReal ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
  simpa using eLpNorm_sub_dyadicFloorApprox_le_mul_measureReal (μ := μ) hf hf_mem N

/-- On a finite measure space, approximating `f : Ω → [0, 1]` by `dyadicFloorApprox N f` changes
`kernelQuadForm μ K` by at most `2^{1 - N} * ‖K‖_∞ * μ.real univ ^ 2`. -/
theorem abs_kernelQuadForm_sub_dyadicFloorApprox_le_mul_measureReal_sq
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {f : Ω → ℝ}
    (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) (N : ℕ) :
    |kernelQuadForm μ K f - kernelQuadForm μ K (dyadicFloorApprox N f)| ≤
      (2 : ℝ) ^ (1 - (N : ℤ)) * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        μ.real univ ^ 2 := by
  have hzpow : (2 : ℝ) ^ (1 - (N : ℤ)) = 2 * (2 : ℝ) ^ (-(N : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one]
  refine (abs_kernelQuadForm_sub_le_two_mul_measureReal hK hf
    (measurable_dyadicFloorApprox N hf) hf_mem (dyadicFloorApprox_mem_Icc hf_mem)).trans ?_
  calc
    2 * μ.real univ * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
        (eLpNorm (f - dyadicFloorApprox N f) 1 μ).toReal
        ≤ 2 * μ.real univ * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
            ((2 : ℝ) ^ (-(N : ℤ)) * μ.real univ) := by
          gcongr
          exact eLpNorm_sub_dyadicFloorApprox_le_mul_measureReal hf hf_mem N
    _ = (2 : ℝ) ^ (1 - (N : ℤ)) * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
          μ.real univ ^ 2 := by
      rw [hzpow]; ring

/-- On a probability space, approximating `f : Ω → [0, 1]` by `dyadicFloorApprox N f` changes
`kernelQuadForm μ K` by at most `2^{1 - N} * ‖K‖_∞`. -/
theorem abs_kernelQuadForm_sub_dyadicFloorApprox_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {f : Ω → ℝ}
    (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) (N : ℕ) :
    |kernelQuadForm μ K f - kernelQuadForm μ K (dyadicFloorApprox N f)| ≤
      (2 : ℝ) ^ (1 - (N : ℤ)) * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal := by
  simpa using abs_kernelQuadForm_sub_dyadicFloorApprox_le_mul_measureReal_sq hK hf hf_mem N

/-- Lower bound on `kernelQuadForm μ K f` in terms of its dyadic simple approximation
`dyadicFloorApprox N f` on a probability space: `q(f_N) - 2^{1 - N} * ‖K‖_∞ ≤ q(f)`. -/
theorem kernelQuadForm_dyadicFloorApprox_sub_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {f : Ω → ℝ}
    (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) (N : ℕ) :
    kernelQuadForm μ K (dyadicFloorApprox N f) -
        (2 : ℝ) ^ (1 - (N : ℤ)) * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal ≤
      kernelQuadForm μ K f := by
  have habs := abs_kernelQuadForm_sub_dyadicFloorApprox_le hK hf hf_mem N
  linarith [(abs_le.mp habs).1]

end DyadicFloorApproximationBounds

end Papers.arxiv_2609_19014
