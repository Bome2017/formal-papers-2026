module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yonghui Xia, Meirong Zhang, "A
   dynamical system framework yielding quantitative inverse spectral results for Sturm-Liouville
   operators", arXiv:2603.19824, https://arxiv.org/abs/2603.19824. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19824.Classification

/-!
# Amplitude Time-Map Integrals, Moment Functions, and Canonical Inverses

Formalization of the amplitude and moment integrals `\mathbb{V}_1, \mathbb{U}_1, \mathbb{V}_2,
\mathbb{U}_2, \mathbb{V}_3, \mathbb{U}_3`, their strict monotonicity, image characterizations,
canonical inverses `\mathbb{V}_1^{-1}, \mathbb{V}_2^{-1}, \mathbb{V}_3^{-1}`, and turning-amplitude
identities (`\eqref{a_m1}`, `\eqref{a_m2}`, `\eqref{a_m}`, and `λ_* = q₀`) from Section 4 of
`arXiv:2603.19824`, proved under standard Lean axioms.

## Main declarations

- **Amplitude and moment integrals (`\mathbb{V}_i, \mathbb{U}_i` and threshold moments `I₀, I₁`)**:
  `Papers.arxiv_2603_19824.funcV1`, `Papers.arxiv_2603_19824.funcU1`,
  `Papers.arxiv_2603_19824.funcV2`, `Papers.arxiv_2603_19824.funcU2`,
  `Papers.arxiv_2603_19824.funcV3`, `Papers.arxiv_2603_19824.funcU3`,
  `Papers.arxiv_2603_19824.thresholdMomentI0`, `Papers.arxiv_2603_19824.thresholdMomentI1`.
- **Dimensionless bridges, monotonicity, ranges, and canonical inverses**:
  `Papers.arxiv_2603_19824.funcV1_eq_halfWaveMoment`,
  `Papers.arxiv_2603_19824.funcU1_eq_halfWavePowerMoment`,
  `Papers.arxiv_2603_19824.funcV2_eq_halfWaveMoment`,
  `Papers.arxiv_2603_19824.funcU2_eq_halfWavePowerMoment`,
  `Papers.arxiv_2603_19824.signChangingTimeMap_eq_four_div_sqrt_mul_funcV3`,
  `Papers.arxiv_2603_19824.strictAntiOn_funcV1`, `Papers.arxiv_2603_19824.image_funcV1`,
  `Papers.arxiv_2603_19824.funcV1Inv`, `Papers.arxiv_2603_19824.funcV1Inv_eq_halfWaveMomentInv`,
  `Papers.arxiv_2603_19824.strictMonoOn_funcV2`, `Papers.arxiv_2603_19824.image_funcV2`,
  `Papers.arxiv_2603_19824.funcV2Inv`, `Papers.arxiv_2603_19824.funcV2Inv_eq_halfWaveMomentInv`,
  `Papers.arxiv_2603_19824.strictAntiOn_funcV3`, `Papers.arxiv_2603_19824.image_funcV3`,
  `Papers.arxiv_2603_19824.funcV3Inv`.
- **Turning-amplitude formulas (`\eqref{a_m1}`, `\eqref{a_m2}`, `\eqref{a_m}`, and `λ_* = q₀`)**:
  `Papers.arxiv_2603_19824.turningAmplitude_eq_funcV1Inv`,
  `Papers.arxiv_2603_19824.turningAmplitude_eq_funcV2Inv`,
  `Papers.arxiv_2603_19824.turningAmplitude_eq_funcV3Inv`,
  `Papers.arxiv_2603_19824.turningAmplitude_eq_at_priorValue`.

## Source correspondence

- Source file: `isp2603014_final_arxiv.tex` (`arXiv:2603.19824`).
- Section 4, `\eqref{V1}`–`\eqref{a_m1}` & `\mathbb{U}_1` (lines 608–619): `funcV1`, `funcU1`,
  `funcV1Inv`, `turningAmplitude_eq_funcV1Inv`.
- Section 4, `\eqref{a_m2}` & `\mathbb{V}_2, \mathbb{U}_2` (lines 629–642): `funcV2`, `funcU2`,
  `funcV2Inv`, `turningAmplitude_eq_funcV2Inv`.
- Section 4, `\eqref{a_m}` & `\mathbb{V}_3, \mathbb{U}_3` (lines 652–683): `funcV3`, `funcU3`,
  `funcV3Inv`, `turningAmplitude_eq_funcV3Inv`.
- Section 5, `\eqref{zuidazhi}` threshold branch (line 764): `thresholdMomentI0`,
  `turningAmplitude_eq_at_priorValue`.

## Formalization Notes

- **Domain of `\mathbb{V}_2` and `\mathbb{U}_2` (Section 4, lines 631 & 641)**: the paper prints
  `α ∈ (0, 1)` for `\mathbb{V}_2` and `α ∈ (0, +∞)` for `\mathbb{U}_2`, whereas the radicand is
  positive on `[0, 1)` if and only if `α ∈ (0, (lamStar - q₀)^((p - 1) / 2))` (matching line 539);
  `strictMonoOn_funcV2`, `image_funcV2`, and `funcV2Inv` use the true domain
  `Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2))`. See `README.md#formalization-notes` (Item 1).
-/

public section

namespace Papers.arxiv_2603_19824

open Filter MeasureTheory Set Topology

/-! ### 1. Canonical Functions `V₁, U₁, V₂, U₂, V₃, U₃` -/

private lemma two_mul_conjExponent_sub_two_mul_self {p : ℝ} (hp : 1 < p) :
    (2 * p.conjExponent - 2) * p = 2 * p.conjExponent := by
  rw [Real.conjExponent]
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  field_simp [hp1]
  ring

private lemma half_sub_one_mul_two_conj_sub_two {p : ℝ} (hp : 1 < p) :
    ((p - 1) / 2) * (2 * p.conjExponent - 2) = 1 := by
  rw [Real.conjExponent]
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  field_simp [hp1]
  ring

/-- Amplitude integral `\mathbb{V}_1(\alpha)` in the intermediate regime
`q₀ < lamStar < q₀ + m² π²`. -/
noncomputable def funcV1 (p q₀ lamStar α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / Real.sqrt ((1 - t ^ 2) +
    α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
      (1 - t ^ (2 * p.conjExponent)))

theorem funcV1_def (p q₀ lamStar : ℝ) :
    funcV1 p q₀ lamStar = fun α ↦ ∫ t in (0 : ℝ)..1, 1 / Real.sqrt ((1 - t ^ 2) +
      α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
        (1 - t ^ (2 * p.conjExponent))) := by rfl

@[simp]
theorem funcV1_apply (p q₀ lamStar α : ℝ) :
    funcV1 p q₀ lamStar α = ∫ t in (0 : ℝ)..1, 1 / Real.sqrt ((1 - t ^ 2) +
      α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
        (1 - t ^ (2 * p.conjExponent))) := by rfl

/-- Moment integral `\mathbb{U}_1(\alpha)` in the intermediate regime
`q₀ < lamStar < q₀ + m² π²`. -/
noncomputable def funcU1 (p q₀ lamStar α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, α ^ (2 * p.conjExponent) * (lamStar - q₀) ^ (-p) *
    (t ^ (2 * p.conjExponent) / Real.sqrt ((1 - t ^ 2) +
      α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
        (1 - t ^ (2 * p.conjExponent))))

theorem funcU1_def (p q₀ lamStar : ℝ) :
    funcU1 p q₀ lamStar = fun α ↦ ∫ t in (0 : ℝ)..1,
      α ^ (2 * p.conjExponent) * (lamStar - q₀) ^ (-p) *
        (t ^ (2 * p.conjExponent) / Real.sqrt ((1 - t ^ 2) +
          α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
            (1 - t ^ (2 * p.conjExponent)))) := by rfl

@[simp]
theorem funcU1_apply (p q₀ lamStar α : ℝ) :
    funcU1 p q₀ lamStar α = ∫ t in (0 : ℝ)..1,
      α ^ (2 * p.conjExponent) * (lamStar - q₀) ^ (-p) *
        (t ^ (2 * p.conjExponent) / Real.sqrt ((1 - t ^ 2) +
          α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
            (1 - t ^ (2 * p.conjExponent)))) := by rfl

/-- Amplitude integral `\mathbb{V}_2(\alpha)` in the focusing regime
`q₀ + m² π² < lamStar` on `(0, (lamStar - q₀)^((p - 1)/2))`. -/
noncomputable def funcV2 (p q₀ lamStar α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / Real.sqrt ((1 - t ^ 2) -
    α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
      (1 - t ^ (2 * p.conjExponent)))

theorem funcV2_def (p q₀ lamStar : ℝ) :
    funcV2 p q₀ lamStar = fun α ↦ ∫ t in (0 : ℝ)..1, 1 / Real.sqrt ((1 - t ^ 2) -
      α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
        (1 - t ^ (2 * p.conjExponent))) := by rfl

@[simp]
theorem funcV2_apply (p q₀ lamStar α : ℝ) :
    funcV2 p q₀ lamStar α = ∫ t in (0 : ℝ)..1, 1 / Real.sqrt ((1 - t ^ 2) -
      α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
        (1 - t ^ (2 * p.conjExponent))) := by rfl

/-- Moment integral `\mathbb{U}_2(\alpha)` in the focusing regime
`q₀ + m² π² < lamStar` on `(0, (lamStar - q₀)^((p - 1)/2))`. -/
noncomputable def funcU2 (p q₀ lamStar α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, α ^ (2 * p.conjExponent) * (lamStar - q₀) ^ (-p) *
    (t ^ (2 * p.conjExponent) / Real.sqrt ((1 - t ^ 2) -
      α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
        (1 - t ^ (2 * p.conjExponent))))

theorem funcU2_def (p q₀ lamStar : ℝ) :
    funcU2 p q₀ lamStar = fun α ↦ ∫ t in (0 : ℝ)..1,
      α ^ (2 * p.conjExponent) * (lamStar - q₀) ^ (-p) *
        (t ^ (2 * p.conjExponent) / Real.sqrt ((1 - t ^ 2) -
          α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
            (1 - t ^ (2 * p.conjExponent)))) := by rfl

@[simp]
theorem funcU2_apply (p q₀ lamStar α : ℝ) :
    funcU2 p q₀ lamStar α = ∫ t in (0 : ℝ)..1,
      α ^ (2 * p.conjExponent) * (lamStar - q₀) ^ (-p) *
        (t ^ (2 * p.conjExponent) / Real.sqrt ((1 - t ^ 2) -
          α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (lamStar - q₀)) *
            (1 - t ^ (2 * p.conjExponent)))) := by rfl

/-- Amplitude integral `\mathbb{V}_3(\alpha)` in the sub-prior regime `lamStar < q₀`. -/
noncomputable def funcV3 (p q₀ lamStar α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / Real.sqrt
    (α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
      (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2))

theorem funcV3_def (p q₀ lamStar : ℝ) :
    funcV3 p q₀ lamStar = fun α ↦ ∫ t in (0 : ℝ)..1, 1 / Real.sqrt
      (α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
        (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2)) := by rfl

@[simp]
theorem funcV3_apply (p q₀ lamStar α : ℝ) :
    funcV3 p q₀ lamStar α = ∫ t in (0 : ℝ)..1, 1 / Real.sqrt
      (α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
        (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2)) := by rfl

/-- Moment integral `\mathbb{U}_3(\alpha)` in the sub-prior regime `lamStar < q₀`. -/
noncomputable def funcU3 (p q₀ lamStar α : ℝ) : ℝ :=
  α ^ (2 * p.conjExponent) * (q₀ - lamStar) ^ (-p) *
    ∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) / Real.sqrt
      (α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
        (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2))

theorem funcU3_def (p q₀ lamStar : ℝ) :
    funcU3 p q₀ lamStar = fun α ↦ α ^ (2 * p.conjExponent) * (q₀ - lamStar) ^ (-p) *
      ∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) / Real.sqrt
        (α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
          (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2)) := by rfl

@[simp]
theorem funcU3_apply (p q₀ lamStar α : ℝ) :
    funcU3 p q₀ lamStar α = α ^ (2 * p.conjExponent) * (q₀ - lamStar) ^ (-p) *
      ∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) / Real.sqrt
        (α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
          (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2)) := by rfl

/-- Threshold moment `I₀ = ∫₀¹ (1 - t^{2p^*})^{-1/2} dt` at `lamStar = q₀`. -/
noncomputable def thresholdMomentI0 (p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ (2 * p.conjExponent))

theorem thresholdMomentI0_def (p : ℝ) :
    thresholdMomentI0 p = ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ (2 * p.conjExponent)) := by
  rfl

/-- Threshold moment `I₁ = ∫₀¹ t^{2p^*} (1 - t^{2p^*})^{-1/2} dt` at `lamStar = q₀`. -/
noncomputable def thresholdMomentI1 (p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) / Real.sqrt (1 - t ^ (2 * p.conjExponent))

theorem thresholdMomentI1_def (p : ℝ) :
    thresholdMomentI1 p =
      ∫ t in (0 : ℝ)..1, t ^ (2 * p.conjExponent) / Real.sqrt (1 - t ^ (2 * p.conjExponent)) := by
  rfl

/-! ### 2. Dimensionless Bridges, Monotonicity, and Canonical Inverses `\mathbb{V}_i^{-1}` -/

private lemma invFunOn_apply_eq {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (hinj : InjOn f s) (hx : x ∈ s) :
    Function.invFunOn f s (f x) = x :=
  hinj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)

/-- Exact dimensionless representation of `funcV1` via `ODE.halfWaveMoment 0 p`. -/
theorem funcV1_eq_halfWaveMoment (p q₀ lamStar α : ℝ) :
    funcV1 p q₀ lamStar α =
      ODE.halfWaveMoment 0 p (α ^ (2 * p.conjExponent - 2) / (lamStar - q₀)) := by
  rw [funcV1_apply, ODE.halfWaveMoment_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [ODE.halfWaveKernel_apply, pow_zero, div_div, mul_comm (lamStar - q₀) p.conjExponent]

/-- Exact dimensionless representation of `funcU1` via `ODE.halfWavePowerMoment`. -/
theorem funcU1_eq_halfWavePowerMoment {p q₀ lamStar α : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar)
    (hα : 0 ≤ α) :
    funcU1 p q₀ lamStar α =
      (α ^ (2 * p.conjExponent - 2) / (lamStar - q₀)) ^ p *
        ODE.halfWavePowerMoment (2 * p.conjExponent) p
          (α ^ (2 * p.conjExponent - 2) / (lamStar - q₀)) := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  have hscale : α ^ (2 * p.conjExponent) * (lamStar - q₀) ^ (-p) =
      (α ^ (2 * p.conjExponent - 2) / (lamStar - q₀)) ^ p := by
    rw [Real.div_rpow (Real.rpow_nonneg hα _) hμ.le, ← Real.rpow_mul hα,
      two_mul_conjExponent_sub_two_mul_self hp, Real.rpow_neg hμ.le, div_eq_mul_inv]
  rw [funcU1_apply, intervalIntegral.integral_const_mul, hscale, ODE.halfWavePowerMoment_apply]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [ODE.halfWaveKernel_apply, div_div, mul_comm (lamStar - q₀) p.conjExponent]

/-- Exact dimensionless representation of `funcV2` via `ODE.halfWaveMoment 0 p`. -/
theorem funcV2_eq_halfWaveMoment (p q₀ lamStar α : ℝ) :
    funcV2 p q₀ lamStar α =
      ODE.halfWaveMoment 0 p (-α ^ (2 * p.conjExponent - 2) / (lamStar - q₀)) := by
  rw [funcV2_apply, ODE.halfWaveMoment_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [ODE.halfWaveKernel_apply, pow_zero, neg_div, div_div,
    mul_comm (lamStar - q₀) p.conjExponent]
  congr 2
  ring

/-- Exact dimensionless representation of `funcU2` via `ODE.halfWavePowerMoment`. -/
theorem funcU2_eq_halfWavePowerMoment {p q₀ lamStar α : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar)
    (hα : 0 ≤ α) :
    funcU2 p q₀ lamStar α =
      (α ^ (2 * p.conjExponent - 2) / (lamStar - q₀)) ^ p *
        ODE.halfWavePowerMoment (2 * p.conjExponent) p
          (-α ^ (2 * p.conjExponent - 2) / (lamStar - q₀)) := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  have hscale : α ^ (2 * p.conjExponent) * (lamStar - q₀) ^ (-p) =
      (α ^ (2 * p.conjExponent - 2) / (lamStar - q₀)) ^ p := by
    rw [Real.div_rpow (Real.rpow_nonneg hα _) hμ.le, ← Real.rpow_mul hα,
      two_mul_conjExponent_sub_two_mul_self hp, Real.rpow_neg hμ.le, div_eq_mul_inv]
  rw [funcU2_apply, intervalIntegral.integral_const_mul, hscale, ODE.halfWavePowerMoment_apply]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 2
  simp only [ODE.halfWaveKernel_apply, neg_div, div_div, mul_comm (lamStar - q₀) p.conjExponent]
  ring

/-- Exact rescaling bridge from `ODE.signChangingTimeMap` (`lamStar < q₀, ε = -1`) to `funcV3`. -/
theorem signChangingTimeMap_eq_four_div_sqrt_mul_funcV3 {p q₀ lamStar α : ℝ} (hp : 1 < p)
    (hlt : lamStar < q₀) (hα : 0 < α) :
    ODE.signChangingTimeMap (lamStar - q₀) (-1) (2 * p.conjExponent - 1) α =
      4 / Real.sqrt (q₀ - lamStar) * funcV3 p q₀ lamStar α := by
  have hq : 0 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hμ : 0 < q₀ - lamStar := sub_pos.mpr hlt
  rw [ODE.signChangingTimeMap_eq_kernel_integral _ _ _ hα, funcV3_apply]
  have hrew : (∫ τ in (0 : ℝ)..1,
        (Real.sqrt (ODE.signChangingKernel (lamStar - q₀) (-1)
          (2 * p.conjExponent - 1) α τ))⁻¹) =
      (Real.sqrt (q₀ - lamStar))⁻¹ * ∫ t in (0 : ℝ)..1, 1 / Real.sqrt
        (α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
          (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hker : ODE.signChangingKernel (lamStar - q₀) (-1) (2 * p.conjExponent - 1) α t =
        (q₀ - lamStar) * (α ^ (2 * p.conjExponent - 2) / (p.conjExponent * (q₀ - lamStar)) *
          (1 - t ^ (2 * p.conjExponent)) - (1 - t ^ 2)) := by
      rw [ODE.signChangingKernel_apply,
        show (2 * p.conjExponent - 1) - 1 = 2 * p.conjExponent - 2 by ring,
        show (2 * p.conjExponent - 1) + 1 = 2 * p.conjExponent by ring]
      field_simp [hq.ne', hμ.ne']
      ring
    rw [hker, Real.sqrt_mul hμ.le, mul_inv, one_div]
  rw [hrew]
  ring

/-- `\mathbb{V}_1` is strictly decreasing on `(0, +∞)` when `1 < p` and `q₀ < lamStar`. -/
theorem strictAntiOn_funcV1 {p q₀ lamStar : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar) :
    StrictAntiOn (funcV1 p q₀ lamStar) (Ioi 0) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hexp : 0 < 2 * p.conjExponent - 2 := by linarith [hpq.symm.lt]
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  intro x hx y hy hxy
  rw [funcV1_eq_halfWaveMoment, funcV1_eq_halfWaveMoment]
  refine ODE.strictAntiOn_halfWaveMoment 0 hp ?_ ?_ ?_
  · exact lt_trans (by norm_num) (div_pos (Real.rpow_pos_of_pos hx _) hμ)
  · exact lt_trans (by norm_num) (div_pos (Real.rpow_pos_of_pos hy _) hμ)
  · exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hx.le hxy hexp) hμ

/-- Exact range `\mathbb{V}_1((0, +∞)) = (0, π / 2)` (`1 < p`, `q₀ < lamStar`). -/
theorem image_funcV1 {p q₀ lamStar : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar) :
    funcV1 p q₀ lamStar '' Ioi 0 = Ioo 0 (Real.pi / 2) := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  rw [← ODE.image_halfWaveMoment_zero_Ioi_zero hp]
  ext y
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α ^ (2 * p.conjExponent - 2) / (lamStar - q₀),
      div_pos (Real.rpow_pos_of_pos hα _) hμ, (funcV1_eq_halfWaveMoment p q₀ lamStar α).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    let α := ((lamStar - q₀) * σ) ^ ((p - 1) / 2)
    have hα : 0 < α := Real.rpow_pos_of_pos (mul_pos hμ hσ) _
    refine ⟨α, hα, ?_⟩
    rw [funcV1_eq_halfWaveMoment]
    congr 1
    dsimp [α]
    rw [← Real.rpow_mul (mul_pos hμ hσ).le, half_sub_one_mul_two_conj_sub_two hp, Real.rpow_one,
      mul_div_cancel_left₀ σ hμ.ne']

/-- Canonical inverse `\mathbb{V}_1^{-1}` of `funcV1` on `(0, +∞)`. -/
noncomputable def funcV1Inv (p q₀ lamStar : ℝ) : ℝ → ℝ :=
  Function.invFunOn (funcV1 p q₀ lamStar) (Ioi 0)

theorem funcV1Inv_def (p q₀ lamStar : ℝ) :
    funcV1Inv p q₀ lamStar = Function.invFunOn (funcV1 p q₀ lamStar) (Ioi 0) := by rfl

/-- Explicit formula for `funcV1Inv` via `ODE.halfWaveMomentInv` on `(0, π / 2)`. -/
theorem funcV1Inv_eq_halfWaveMomentInv {p q₀ lamStar y : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar)
    (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    funcV1Inv p q₀ lamStar y =
      ((lamStar - q₀) * ODE.halfWaveMomentInv p y) ^ ((p - 1) / 2) := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  have hσ_pos : 0 < ODE.halfWaveMomentInv p y := (ODE.halfWaveMomentInv_pos_iff hp hy.1).mpr hy.2
  set α := ((lamStar - q₀) * ODE.halfWaveMomentInv p y) ^ ((p - 1) / 2)
  have hα_pos : α ∈ Ioi (0 : ℝ) := Real.rpow_pos_of_pos (mul_pos hμ hσ_pos) _
  have hval : funcV1 p q₀ lamStar α = y := by
    rw [funcV1_eq_halfWaveMoment]
    have hpow : α ^ (2 * p.conjExponent - 2) / (lamStar - q₀) = ODE.halfWaveMomentInv p y := by
      dsimp [α]
      rw [← Real.rpow_mul (mul_pos hμ hσ_pos).le, half_sub_one_mul_two_conj_sub_two hp,
        Real.rpow_one, mul_div_cancel_left₀ _ hμ.ne']
    rw [hpow, ODE.halfWaveMoment_halfWaveMomentInv hp hy.1]
  have hinj : InjOn (funcV1 p q₀ lamStar) (Ioi 0) := (strictAntiOn_funcV1 hp hgt).injOn
  rw [funcV1Inv_def, ← hval]
  exact invFunOn_apply_eq hinj hα_pos

theorem funcV1Inv_mem_Ioi {p q₀ lamStar y : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar)
    (hy : y ∈ Ioo 0 (Real.pi / 2)) : 0 < funcV1Inv p q₀ lamStar y := by
  rw [funcV1Inv_eq_halfWaveMomentInv hp hgt hy]
  exact Real.rpow_pos_of_pos
    (mul_pos (sub_pos.mpr hgt) ((ODE.halfWaveMomentInv_pos_iff hp hy.1).mpr hy.2)) _

theorem funcV1_funcV1Inv {p q₀ lamStar y : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar)
    (hy : y ∈ Ioo 0 (Real.pi / 2)) : funcV1 p q₀ lamStar (funcV1Inv p q₀ lamStar y) = y := by
  have himg : y ∈ funcV1 p q₀ lamStar '' Ioi 0 := by rwa [image_funcV1 hp hgt]
  exact Function.invFunOn_eq himg

theorem funcV1Inv_funcV1 {p q₀ lamStar α : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar) (hα : 0 < α) :
    funcV1Inv p q₀ lamStar (funcV1 p q₀ lamStar α) = α :=
  invFunOn_apply_eq (strictAntiOn_funcV1 hp hgt).injOn hα

/-- `\mathbb{V}_2` is strictly increasing on its true positivity domain
`(0, (lamStar - q₀)^((p - 1)/2))` (`1 < p`, `q₀ < lamStar`). -/
theorem strictMonoOn_funcV2 {p q₀ lamStar : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar) :
    StrictMonoOn (funcV2 p q₀ lamStar) (Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2))) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hexp : 0 < 2 * p.conjExponent - 2 := by linarith [hpq.symm.lt]
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  have hbd : ∀ α ∈ Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2)),
      -1 < -α ^ (2 * p.conjExponent - 2) / (lamStar - q₀) := fun α hα ↦ by
    have hrpow := Real.rpow_lt_rpow hα.1.le hα.2 hexp
    rw [← Real.rpow_mul hμ.le, half_sub_one_mul_two_conj_sub_two hp, Real.rpow_one] at hrpow
    rw [neg_div, neg_lt_neg_iff]
    exact (div_lt_one hμ).mpr hrpow
  intro x hx y hy hxy
  rw [funcV2_eq_halfWaveMoment, funcV2_eq_halfWaveMoment]
  refine ODE.strictAntiOn_halfWaveMoment 0 hp (hbd y hy) (hbd x hx) ?_
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hx.1.le hxy hexp) hμ

/-- Exact range `\mathbb{V}_2((0, (lamStar - q₀)^((p - 1)/2))) = (π / 2, +∞)` (`1 < p`,
`q₀ < lamStar`). -/
theorem image_funcV2 {p q₀ lamStar : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar) :
    funcV2 p q₀ lamStar '' Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2)) = Ioi (Real.pi / 2) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hexp : 0 < 2 * p.conjExponent - 2 := by linarith [hpq.symm.lt]
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  rw [← ODE.image_halfWaveMoment_zero_Ioo_neg_one_zero hp]
  ext y
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hrpow := Real.rpow_lt_rpow hα.1.le hα.2 hexp
    rw [← Real.rpow_mul hμ.le, half_sub_one_mul_two_conj_sub_two hp, Real.rpow_one] at hrpow
    refine ⟨-α ^ (2 * p.conjExponent - 2) / (lamStar - q₀), ⟨?_, ?_⟩,
      (funcV2_eq_halfWaveMoment p q₀ lamStar α).symm⟩
    · rw [neg_div, neg_lt_neg_iff]; exact (div_lt_one hμ).mpr hrpow
    · rw [neg_div, neg_lt_zero]; exact div_pos (Real.rpow_pos_of_pos hα.1 _) hμ
  · rintro ⟨σ, hσ, rfl⟩
    have hneg : 0 < -σ := neg_pos.mpr hσ.2
    have hlt1 : -σ < 1 := by linarith [hσ.1]
    let α := ((lamStar - q₀) * (-σ)) ^ ((p - 1) / 2)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos (mul_pos hμ hneg) _
    have hα_lt : α < (lamStar - q₀) ^ ((p - 1) / 2) := by
      dsimp [α]
      exact Real.rpow_lt_rpow (mul_pos hμ hneg).le (by nlinarith) (by linarith)
    refine ⟨α, ⟨hα_pos, hα_lt⟩, ?_⟩
    rw [funcV2_eq_halfWaveMoment]
    congr 1
    dsimp [α]
    rw [← Real.rpow_mul (mul_pos hμ hneg).le, half_sub_one_mul_two_conj_sub_two hp,
      Real.rpow_one]
    field_simp [hμ.ne']

/-- Canonical inverse `\mathbb{V}_2^{-1}` of `funcV2` on `(0, (lamStar - q₀)^((p - 1)/2))`. -/
noncomputable def funcV2Inv (p q₀ lamStar : ℝ) : ℝ → ℝ :=
  Function.invFunOn (funcV2 p q₀ lamStar) (Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2)))

theorem funcV2Inv_def (p q₀ lamStar : ℝ) :
    funcV2Inv p q₀ lamStar =
      Function.invFunOn (funcV2 p q₀ lamStar) (Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2))) := by rfl

/-- Explicit formula for `funcV2Inv` via `ODE.halfWaveMomentInv` on `(π / 2, +∞)`. -/
theorem funcV2Inv_eq_halfWaveMomentInv {p q₀ lamStar y : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar)
    (hy : Real.pi / 2 < y) :
    funcV2Inv p q₀ lamStar y =
      ((lamStar - q₀) * (-ODE.halfWaveMomentInv p y)) ^ ((p - 1) / 2) := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  have hy_pos : 0 < y := lt_trans (half_pos Real.pi_pos) hy
  have hσ_gt : -1 < ODE.halfWaveMomentInv p y := ODE.halfWaveMomentInv_mem_Ioi hp hy_pos
  have hσ_neg : ODE.halfWaveMomentInv p y < 0 :=
    (ODE.halfWaveMomentInv_neg_iff hp hy_pos).mpr hy
  have hneg_pos : 0 < -ODE.halfWaveMomentInv p y := neg_pos.mpr hσ_neg
  set α := ((lamStar - q₀) * (-ODE.halfWaveMomentInv p y)) ^ ((p - 1) / 2)
  have hα_mem : α ∈ Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2)) :=
    ⟨Real.rpow_pos_of_pos (mul_pos hμ hneg_pos) _,
      Real.rpow_lt_rpow (mul_pos hμ hneg_pos).le (by nlinarith) (by linarith)⟩
  have hval : funcV2 p q₀ lamStar α = y := by
    rw [funcV2_eq_halfWaveMoment]
    have hpow : -α ^ (2 * p.conjExponent - 2) / (lamStar - q₀) = ODE.halfWaveMomentInv p y := by
      dsimp [α]
      rw [← Real.rpow_mul (mul_pos hμ hneg_pos).le, half_sub_one_mul_two_conj_sub_two hp,
        Real.rpow_one]
      field_simp [hμ.ne']
    rw [hpow, ODE.halfWaveMoment_halfWaveMomentInv hp hy_pos]
  rw [funcV2Inv_def, ← hval]
  exact invFunOn_apply_eq (strictMonoOn_funcV2 hp hgt).injOn hα_mem

theorem funcV2Inv_mem_Ioo {p q₀ lamStar y : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar)
    (hy : Real.pi / 2 < y) :
    funcV2Inv p q₀ lamStar y ∈ Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2)) := by
  have himg : y ∈ funcV2 p q₀ lamStar '' Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2)) := by
    rwa [image_funcV2 hp hgt]
  exact Function.invFunOn_mem himg

theorem funcV2_funcV2Inv {p q₀ lamStar y : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar)
    (hy : Real.pi / 2 < y) : funcV2 p q₀ lamStar (funcV2Inv p q₀ lamStar y) = y := by
  have himg : y ∈ funcV2 p q₀ lamStar '' Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2)) := by
    rwa [image_funcV2 hp hgt]
  exact Function.invFunOn_eq himg

theorem funcV2Inv_funcV2 {p q₀ lamStar α : ℝ} (hp : 1 < p) (hgt : q₀ < lamStar)
    (hα : α ∈ Ioo 0 ((lamStar - q₀) ^ ((p - 1) / 2))) :
    funcV2Inv p q₀ lamStar (funcV2 p q₀ lamStar α) = α :=
  invFunOn_apply_eq (strictMonoOn_funcV2 hp hgt).injOn hα

/-- `\mathbb{V}_3` is strictly decreasing on `((p^*(q₀ - lamStar))^((p - 1)/2), +∞)` (`1 < p`,
`lamStar < q₀`). -/
theorem strictAntiOn_funcV3 {p q₀ lamStar : ℝ} (hp : 1 < p) (hlt : lamStar < q₀) :
    StrictAntiOn (funcV3 p q₀ lamStar)
      (Ioi ((p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2))) := by
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  have hμ_neg : lamStar - q₀ < 0 := sub_neg.mpr hlt
  have hμ_pos : 0 < q₀ - lamStar := sub_pos.mpr hlt
  have hanti := ODE.strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_neg hμ_neg hq
  rw [planarZeroIntercept_critical_eq hp hlt] at hanti
  have hbase_nonneg : 0 ≤ (p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2) :=
    Real.rpow_nonneg
      (mul_nonneg (Real.HolderConjugate.conjExponent hp).symm.pos.le hμ_pos.le) _
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_le_of_lt hbase_nonneg hx
  have hy_pos : 0 < y := lt_of_le_of_lt hbase_nonneg hy
  have hlt_T := hanti hx hy hxy
  rw [signChangingTimeMap_eq_four_div_sqrt_mul_funcV3 hp hlt hx_pos,
    signChangingTimeMap_eq_four_div_sqrt_mul_funcV3 hp hlt hy_pos] at hlt_T
  exact (mul_lt_mul_iff_right₀ (div_pos (by norm_num) (Real.sqrt_pos.mpr hμ_pos))).mp hlt_T

/-- Exact range `\mathbb{V}_3(((p^*(q₀ - lamStar))^((p - 1)/2), +∞)) = (0, +∞)` (`1 < p`,
`lamStar < q₀`). -/
theorem image_funcV3 {p q₀ lamStar : ℝ} (hp : 1 < p) (hlt : lamStar < q₀) :
    funcV3 p q₀ lamStar '' Ioi ((p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2)) = Ioi 0 := by
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_criticalExponent hp
  have hμ_neg : lamStar - q₀ < 0 := sub_neg.mpr hlt
  have hμ_pos : 0 < q₀ - lamStar := sub_pos.mpr hlt
  have himg := ODE.image_signChangingTimeMap_neg_one_of_one_lt_neg hμ_neg hq
  rw [planarZeroIntercept_critical_eq hp hlt] at himg
  have hbase_nonneg : 0 ≤ (p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2) :=
    Real.rpow_nonneg
      (mul_nonneg (Real.HolderConjugate.conjExponent hp).symm.pos.le hμ_pos.le) _
  have hc_pos : 0 < 4 / Real.sqrt (q₀ - lamStar) :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr hμ_pos)
  ext y
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hα_pos : 0 < α := lt_of_le_of_lt hbase_nonneg hα
    have hT_pos : 0 < ODE.signChangingTimeMap (lamStar - q₀) (-1) (2 * p.conjExponent - 1) α := by
      have hmem : ODE.signChangingTimeMap (lamStar - q₀) (-1) (2 * p.conjExponent - 1) α ∈
          Ioi 0 := by
        rw [← himg]; exact ⟨α, hα, rfl⟩
      exact hmem
    rw [signChangingTimeMap_eq_four_div_sqrt_mul_funcV3 hp hlt hα_pos] at hT_pos
    exact (mul_pos_iff_of_pos_left hc_pos).mp hT_pos
  · intro hy
    have hcy_mem : 4 / Real.sqrt (q₀ - lamStar) * y ∈
        ODE.signChangingTimeMap (lamStar - q₀) (-1) (2 * p.conjExponent - 1) ''
          Ioi ((p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2)) := by
      rw [himg]; exact mul_pos hc_pos hy
    obtain ⟨α, hα, hT⟩ := hcy_mem
    have hα_pos : 0 < α := lt_of_le_of_lt hbase_nonneg hα
    rw [signChangingTimeMap_eq_four_div_sqrt_mul_funcV3 hp hlt hα_pos] at hT
    exact ⟨α, hα, mul_left_cancel₀ hc_pos.ne' hT⟩

/-- Canonical inverse `\mathbb{V}_3^{-1}` of `funcV3` on
`((p^*(q₀ - lamStar))^((p - 1)/2), +∞)`. -/
noncomputable def funcV3Inv (p q₀ lamStar : ℝ) : ℝ → ℝ :=
  Function.invFunOn (funcV3 p q₀ lamStar)
    (Ioi ((p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2)))

theorem funcV3Inv_def (p q₀ lamStar : ℝ) :
    funcV3Inv p q₀ lamStar = Function.invFunOn (funcV3 p q₀ lamStar)
      (Ioi ((p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2))) := by rfl

theorem funcV3Inv_mem_Ioi {p q₀ lamStar y : ℝ} (hp : 1 < p) (hlt : lamStar < q₀) (hy : 0 < y) :
    (p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2) < funcV3Inv p q₀ lamStar y := by
  have himg : y ∈ funcV3 p q₀ lamStar ''
      Ioi ((p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2)) := by
    rwa [image_funcV3 hp hlt]
  exact Function.invFunOn_mem himg

theorem funcV3_funcV3Inv {p q₀ lamStar y : ℝ} (hp : 1 < p) (hlt : lamStar < q₀) (hy : 0 < y) :
    funcV3 p q₀ lamStar (funcV3Inv p q₀ lamStar y) = y := by
  have himg : y ∈ funcV3 p q₀ lamStar ''
      Ioi ((p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2)) := by
    rwa [image_funcV3 hp hlt]
  exact Function.invFunOn_eq himg

theorem funcV3Inv_funcV3 {p q₀ lamStar α : ℝ} (hp : 1 < p) (hlt : lamStar < q₀)
    (hα : (p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2) < α) :
    funcV3Inv p q₀ lamStar (funcV3 p q₀ lamStar α) = α :=
  invFunOn_apply_eq (strictAntiOn_funcV3 hp hlt).injOn hα

/-! ### 3. Turning-Amplitude Formulas (`\eqref{a_m1}`, `\eqref{a_m2}`, `\eqref{a_m}`, `λ_* = q₀`) -/

/-- Turning amplitude formula in the intermediate regime `q₀ < lamStar` (`ε = -1`). -/
theorem turningAmplitude_eq_funcV1Inv {p q₀ lamStar a_m : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (hgt : q₀ < lamStar) (ha : 0 < a_m)
    (htime : ODE.signChangingTimeMap (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m =
      2 / (m : ℝ)) :
    a_m = funcV1Inv p q₀ lamStar (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ))) := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [ODE.signChangingTimeMap_eq_four_div_sqrt_mul_halfWaveMoment hμ ha] at htime
  have hneg_eq : -(-1 : ℝ) * a_m ^ (2 * p.conjExponent - 2) / (lamStar - q₀) =
      a_m ^ (2 * p.conjExponent - 2) / (lamStar - q₀) := by ring
  have hV1 : funcV1 p q₀ lamStar a_m = Real.sqrt (lamStar - q₀) / (2 * (m : ℝ)) := by
    rw [funcV1_eq_halfWaveMoment]
    rw [hneg_eq] at htime
    have hsqrt : Real.sqrt (lamStar - q₀) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    field_simp [hsqrt, hm_pos.ne'] at htime ⊢
    linarith
  rw [← hV1, funcV1Inv_funcV1 hp hgt ha]

/-- Turning amplitude formula in the focusing regime `q₀ + m² π² < lamStar` (`ε = +1`). -/
theorem turningAmplitude_eq_funcV2Inv {p q₀ lamStar a_m : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (hgt : q₀ + ((m : ℝ) * Real.pi) ^ 2 < lamStar) (ha : 0 < a_m)
    (hQ : ODE.planarForceQ (lamStar - q₀) 1 (2 * p.conjExponent - 1) a_m < 0)
    (htime : ODE.signChangingTimeMap (lamStar - q₀) 1 (2 * p.conjExponent - 1) a_m =
      2 / (m : ℝ)) :
    a_m = funcV2Inv p q₀ lamStar (Real.sqrt (lamStar - q₀) / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hgt0 : q₀ < lamStar := by
    have hpos : 0 < ((m : ℝ) * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos hm_pos Real.pi_pos)
    linarith
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt0
  have ha_lt : a_m < (lamStar - q₀) ^ ((p - 1) / 2) := turningAmplitude_lt_of_pos_one hp ha hQ
  rw [ODE.signChangingTimeMap_eq_four_div_sqrt_mul_halfWaveMoment hμ ha] at htime
  have hneg_eq : -(1 : ℝ) * a_m ^ (2 * p.conjExponent - 2) / (lamStar - q₀) =
      -a_m ^ (2 * p.conjExponent - 2) / (lamStar - q₀) := by ring
  have hV2 : funcV2 p q₀ lamStar a_m = Real.sqrt (lamStar - q₀) / (2 * (m : ℝ)) := by
    rw [funcV2_eq_halfWaveMoment]
    rw [hneg_eq] at htime
    have hsqrt : Real.sqrt (lamStar - q₀) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    field_simp [hsqrt, hm_pos.ne'] at htime ⊢
    linarith
  rw [← hV2, funcV2Inv_funcV2 hp hgt0 ⟨ha, ha_lt⟩]

/-- Turning amplitude formula in the sub-prior regime `lamStar < q₀` (`ε = -1`). -/
theorem turningAmplitude_eq_funcV3Inv {p q₀ lamStar a_m s : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (hlt : lamStar < q₀) (hs : 0 < s)
    (hturn : ODE.IsSignChangingTurningPoint (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m s)
    (htime : ODE.signChangingTimeMap (lamStar - q₀) (-1) (2 * p.conjExponent - 1) a_m =
      2 / (m : ℝ)) :
    a_m = funcV3Inv p q₀ lamStar (Real.sqrt (q₀ - lamStar) / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hμ_pos : 0 < q₀ - lamStar := sub_pos.mpr hlt
  have ha_gt : (p.conjExponent * (q₀ - lamStar)) ^ ((p - 1) / 2) < a_m :=
    turningAmplitude_gt_of_lt hp hlt hs hturn
  rw [signChangingTimeMap_eq_four_div_sqrt_mul_funcV3 hp hlt hturn.1] at htime
  have hV3 : funcV3 p q₀ lamStar a_m = Real.sqrt (q₀ - lamStar) / (2 * (m : ℝ)) := by
    have hsqrt : Real.sqrt (q₀ - lamStar) ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
    field_simp [hsqrt, hm_pos.ne'] at htime ⊢
    linarith
  rw [← hV3, funcV3Inv_funcV3 hp hlt ha_gt]

/-- Turning amplitude formula at the critical threshold `lamStar = q₀`:
`a_m = (2 m √(p^*) I₀)^(p - 1)`. -/
theorem turningAmplitude_eq_at_priorValue {p a_m : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (ha : 0 < a_m)
    (htime : ODE.signChangingTimeMap 0 (-1) (2 * p.conjExponent - 1) a_m = 2 / (m : ℝ)) :
    a_m = (2 * (m : ℝ) * Real.sqrt p.conjExponent * thresholdMomentI0 p) ^ (p - 1) := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have hpstar : 0 < p.conjExponent := hpq.symm.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [ODE.signChangingTimeMap_eq_kernel_integral _ _ _ ha] at htime
  have hker_int : (∫ τ in (0 : ℝ)..1,
        (Real.sqrt (ODE.signChangingKernel 0 (-1) (2 * p.conjExponent - 1) a_m τ))⁻¹) =
      (Real.sqrt (a_m ^ (2 * p.conjExponent - 2) / p.conjExponent))⁻¹ * thresholdMomentI0 p := by
    rw [thresholdMomentI0_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hker : ODE.signChangingKernel 0 (-1) (2 * p.conjExponent - 1) a_m t =
        (a_m ^ (2 * p.conjExponent - 2) / p.conjExponent) * (1 - t ^ (2 * p.conjExponent)) := by
      rw [ODE.signChangingKernel_apply,
        show (2 * p.conjExponent - 1) - 1 = 2 * p.conjExponent - 2 by ring,
        show (2 * p.conjExponent - 1) + 1 = 2 * p.conjExponent by ring]
      field_simp [hpstar.ne']; ring
    rw [hker, Real.sqrt_mul (div_nonneg (Real.rpow_nonneg ha.le _) hpstar.le), mul_inv, one_div]
  rw [hker_int] at htime
  have hsqrt_pos : 0 < Real.sqrt (a_m ^ (2 * p.conjExponent - 2) / p.conjExponent) :=
    Real.sqrt_pos.mpr (div_pos (Real.rpow_pos_of_pos ha _) hpstar)
  have hsqrt_eq : Real.sqrt (a_m ^ (2 * p.conjExponent - 2) / p.conjExponent) =
      2 * (m : ℝ) * thresholdMomentI0 p := by
    field_simp [hsqrt_pos.ne', hm_pos.ne'] at htime ⊢
    linarith
  have ha_pow : a_m ^ (p.conjExponent - 1) =
      2 * (m : ℝ) * Real.sqrt p.conjExponent * thresholdMomentI0 p := by
    have hdiv := Real.sqrt_div (Real.rpow_nonneg ha.le (2 * p.conjExponent - 2)) p.conjExponent
    have hrpow_sqrt : Real.sqrt (a_m ^ (2 * p.conjExponent - 2)) = a_m ^ (p.conjExponent - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le,
        show (2 * p.conjExponent - 2) * (1 / 2) = p.conjExponent - 1 by ring]
    rw [hdiv, hrpow_sqrt] at hsqrt_eq
    field_simp [(Real.sqrt_pos.mpr hpstar).ne'] at hsqrt_eq
    linarith
  have hexp_mul : (p.conjExponent - 1) * (p - 1) = 1 := by
    calc (p.conjExponent - 1) * (p - 1)
        = ((p - 1) / 2) * (2 * p.conjExponent - 2) := by ring
      _ = 1 := half_sub_one_mul_two_conj_sub_two hp
  calc a_m = (a_m ^ (p.conjExponent - 1)) ^ (p - 1) := by
        rw [← Real.rpow_mul ha.le, hexp_mul, Real.rpow_one]
    _ = (2 * (m : ℝ) * Real.sqrt p.conjExponent * thresholdMomentI0 p) ^ (p - 1) := by
        rw [ha_pow]

end Papers.arxiv_2603_19824

end
