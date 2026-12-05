module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Borković, Michael H. Gfrerer,
   Roger A. Sauer, "A computational model for short-range van der Waals interactions between
   beams and shells", arXiv:2602.24076 (v1), https://arxiv.org/abs/2602.24076v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24076.SBSLinearizationRF2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Consistent Linearization of the RF1 Surrogate Beam-Shell Formulation

This module formalizes Appendix E of Borković, Gfrerer, and Sauer (`arXiv:2602.24076v1`) on
smooth space curves `ℝ → EuclideanSpace ℝ (Fin 3)` and shell midsurface parametrizations
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24076.sbsWd`, `Papers.arxiv_2602_24076.sbsRF1_barK11`,
  `Papers.arxiv_2602_24076.sbsRF1_barK12`, `Papers.arxiv_2602_24076.sbsRF1_barK13`,
  `Papers.arxiv_2602_24076.sbsRF1_barK14`, `Papers.arxiv_2602_24076.sbsRF1_barK31`,
  `Papers.arxiv_2602_24076.sbsRF1_barK32`, `Papers.arxiv_2602_24076.sbsRF1_barK33`,
  `Papers.arxiv_2602_24076.sbsRF1_barK34`, `Papers.arxiv_2602_24076.sbsCosForceIncrement`,
  `Papers.arxiv_2602_24076.sbsCosTangentIntegrand_RF1`,
  `Papers.arxiv_2602_24076.sbsTangentStiffnessIntegrand_RF1`, and
  `Papers.arxiv_2602_24076.sbsTangentStiffness_RF1`: cosine-induced force sensitivity scalar
  `w_d`, Appendix E block tangent operators, consistent linearization of RF1 virtual work for
  general smooth potentials (`hasDerivAt_sbsVirtualWorkIntegrand_RF1`), even-in-cosine potentials
  valid up to `\cos\alpha = 0` (`hasDerivAt_sbsVirtualWorkIntegrand_RF1_cosSq`), specialization to
  the analytical `m = 6` disk-plate potential (`hasDerivAt_sbsVirtualWorkIntegrand_RF1_diskPlate6`),
  and non-symmetry of the RF1 tangent operator (`sbsTangentStiffnessIntegrand_RF1_not_symm`).

## Source correspondence

* `beamshell03.tex`, Appendix E (`4543-4618`): cosine-induced force increment
  `\Delta_{\cos\alpha}\bm{f}`, reduced mixed sensitivity `w_d = -\phi^R_{,d\cos\alpha} t_n`,
  `4 × 4` block tangent operator `\bm{K}_{\mathrm{T}}^{\mathrm{RF1}}`, complete RF1 tangent
  `\bm{K}_{\mathrm{T}}^{\mathrm{RF2}} + \bm{K}_{\mathrm{T}}^{\mathrm{RF1}}`, and non-symmetry
  of the RF1 tangent operator.

## Formalization Notes

* `beamshell03.tex`, Appendix E (`4555`, `4560`, `arXiv:2602.24076v1`): the first equality of line
  `4555` omits the normal unit vector `\hat{\bm{n}}` on the intermediate term
  `\phi_{,d\cos\alpha} \Delta\cos\alpha` (immediately restored in the next equality of line
  `4555`), and the prose on line `4560` writes `"when \cos\alpha = 1"` where the cancelled
  denominator in `w_d = -\phi_{,d\cos\alpha} (t_n / \cos\alpha)` is singular at
  `\cos\alpha = 0` (consistent with Section 5.2, line `2089`).
-/

@[expose] public section

open Filter Function MeasureTheory Matrix ParametricSurface Real Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2602_24076

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Appendix E: Consistent linearization and non-symmetry of the RF1 formulation -/

section RF1Linearization

/-- Cosine-induced force sensitivity scalar `w_d = -\phi^R_{,d\cos\alpha} t_n`. -/
def sbsWd (φ_dc_red : ℝ) (t n₀ : ℝ³) : ℝ := -φ_dc_red * ⟪t, n₀⟫

theorem sbsWd_def (φ_dc_red : ℝ) (t n₀ : ℝ³) : sbsWd φ_dc_red t n₀ = -φ_dc_red * ⟪t, n₀⟫ := rfl

@[simp, grind =]
theorem sbsWd_apply (φ_dc_red : ℝ) (t n₀ : ℝ³) : sbsWd φ_dc_red t n₀ = -φ_dc_red * ⟪t, n₀⟫ := rfl

/-- RF1 cosine tangent stiffness `(1, 1)` operator block:
`\bar{k}_{11} = (w_d / d) (n₀ ⊗ t - ∑ α ⟪t, g_α⟫ (n₀ ⊗ \bar{g}^α) - t_n (n₀ ⊗ n₀))`. -/
def sbsRF1_barK11 (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
  let n₀ := sbsNormal r_B r_S ξ θ
  let d := sbsDistance r_B r_S ξ θ
  (w_d / d) • (beamOuterProd n₀ t -
    (∑ α : Fin 2, ⟪t, paramTangent r_S θ α⟫ •
      beamOuterProd n₀ (sbsShiftedContravariant r_B r_S ξ θ α)) -
    ⟪t, n₀⟫ • beamOuterProd n₀ n₀)

theorem sbsRF1_barK11_def (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsRF1_barK11 w_d r_B r_S ξ θ =
      let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
      let n₀ := sbsNormal r_B r_S ξ θ
      (w_d / sbsDistance r_B r_S ξ θ) • (beamOuterProd n₀ t -
        (∑ α : Fin 2, ⟪t, paramTangent r_S θ α⟫ •
          beamOuterProd n₀ (sbsShiftedContravariant r_B r_S ξ θ α)) -
        ⟪t, n₀⟫ • beamOuterProd n₀ n₀) := rfl

@[simp, grind =]
theorem sbsRF1_barK11_apply (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (v : ℝ³) :
    sbsRF1_barK11 w_d r_B r_S ξ θ v =
      let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
      let n₀ := sbsNormal r_B r_S ξ θ
      (w_d / sbsDistance r_B r_S ξ θ) •
        (⟪t, v⟫ • n₀ -
          (∑ α : Fin 2, ⟪t, paramTangent r_S θ α⟫ •
            (⟪sbsShiftedContravariant r_B r_S ξ θ α, v⟫ • n₀)) -
          ⟪t, n₀⟫ • (⟪n₀, v⟫ • n₀)) := by
  rw [sbsRF1_barK11_def]
  simp only [smul_apply, sub_apply, sum_apply, beamOuterProd_apply]

/-- RF1 cosine tangent stiffness `(1, 2)` operator block:
`\bar{k}_{12} = (w_d / ‖r'_B‖) (n₀ ⊗ n₀ - t_n (n₀ ⊗ t))`. -/
def sbsRF1_barK12 (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
  let n₀ := sbsNormal r_B r_S ξ θ
  (w_d / ‖deriv r_B ξ‖) • (beamOuterProd n₀ n₀ - ⟪t, n₀⟫ • beamOuterProd n₀ t)

theorem sbsRF1_barK12_def (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsRF1_barK12 w_d r_B r_S ξ θ =
      let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
      let n₀ := sbsNormal r_B r_S ξ θ
      (w_d / ‖deriv r_B ξ‖) • (beamOuterProd n₀ n₀ - ⟪t, n₀⟫ • beamOuterProd n₀ t) := rfl

@[simp, grind =]
theorem sbsRF1_barK12_apply (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (v : ℝ³) :
    sbsRF1_barK12 w_d r_B r_S ξ θ v =
      let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
      let n₀ := sbsNormal r_B r_S ξ θ
      (w_d / ‖deriv r_B ξ‖) • (⟪n₀, v⟫ • n₀ - ⟪t, n₀⟫ • (⟪t, v⟫ • n₀)) := rfl

/-- RF1 cosine tangent stiffness `(1, 3)` operator block `\bar{k}_{13} = -\bar{k}_{11}`. -/
def sbsRF1_barK13 (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  -sbsRF1_barK11 w_d r_B r_S ξ θ

theorem sbsRF1_barK13_def (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsRF1_barK13 w_d r_B r_S ξ θ = -sbsRF1_barK11 w_d r_B r_S ξ θ := rfl

@[simp, grind =]
theorem sbsRF1_barK13_apply (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (v : ℝ³) :
    sbsRF1_barK13 w_d r_B r_S ξ θ v = -(sbsRF1_barK11 w_d r_B r_S ξ θ v) := rfl

/-- RF1 cosine tangent stiffness `(1, 4)` operator block:
`\bar{k}_{14}^β = -(w_d * ⟪t, \bar{g}^β⟫) (n₀ ⊗ n₀)`. -/
def sbsRF1_barK14 (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    ℝ³ →L[ℝ] ℝ³ :=
  (-(w_d * ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsShiftedContravariant r_B r_S ξ θ β⟫)) •
    beamOuterProd (sbsNormal r_B r_S ξ θ) (sbsNormal r_B r_S ξ θ)

theorem sbsRF1_barK14_def (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    sbsRF1_barK14 w_d r_B r_S ξ θ β =
      (-(w_d * ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsShiftedContravariant r_B r_S ξ θ β⟫)) •
        beamOuterProd (sbsNormal r_B r_S ξ θ) (sbsNormal r_B r_S ξ θ) := rfl

@[simp, grind =]
theorem sbsRF1_barK14_apply (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (β : Fin 2) (v : ℝ³) :
    sbsRF1_barK14 w_d r_B r_S ξ θ β v =
      (-(w_d * ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsShiftedContravariant r_B r_S ξ θ β⟫)) •
        (⟪sbsNormal r_B r_S ξ θ, v⟫ • sbsNormal r_B r_S ξ θ) := rfl

/-- RF1 cosine tangent stiffness `(3, 1)` operator block `\bar{k}_{31} = -\bar{k}_{11}`. -/
def sbsRF1_barK31 (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  -sbsRF1_barK11 w_d r_B r_S ξ θ

theorem sbsRF1_barK31_def (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsRF1_barK31 w_d r_B r_S ξ θ = -sbsRF1_barK11 w_d r_B r_S ξ θ := rfl

@[simp, grind =]
theorem sbsRF1_barK31_apply (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (v : ℝ³) :
    sbsRF1_barK31 w_d r_B r_S ξ θ v = -(sbsRF1_barK11 w_d r_B r_S ξ θ v) := rfl

/-- RF1 cosine tangent stiffness `(3, 2)` operator block `\bar{k}_{32} = -\bar{k}_{12}`. -/
def sbsRF1_barK32 (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  -sbsRF1_barK12 w_d r_B r_S ξ θ

theorem sbsRF1_barK32_def (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsRF1_barK32 w_d r_B r_S ξ θ = -sbsRF1_barK12 w_d r_B r_S ξ θ := rfl

@[simp, grind =]
theorem sbsRF1_barK32_apply (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (v : ℝ³) :
    sbsRF1_barK32 w_d r_B r_S ξ θ v = -(sbsRF1_barK12 w_d r_B r_S ξ θ v) := rfl

/-- RF1 cosine tangent stiffness `(3, 3)` operator block `\bar{k}_{33} = \bar{k}_{11}`. -/
def sbsRF1_barK33 (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  sbsRF1_barK11 w_d r_B r_S ξ θ

theorem sbsRF1_barK33_def (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsRF1_barK33 w_d r_B r_S ξ θ = sbsRF1_barK11 w_d r_B r_S ξ θ := rfl

@[simp, grind =]
theorem sbsRF1_barK33_apply (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (v : ℝ³) :
    sbsRF1_barK33 w_d r_B r_S ξ θ v = sbsRF1_barK11 w_d r_B r_S ξ θ v := rfl

/-- RF1 cosine tangent stiffness `(3, 4)` operator block `\bar{k}_{34}^β = -\bar{k}_{14}^β`. -/
def sbsRF1_barK34 (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    ℝ³ →L[ℝ] ℝ³ :=
  -sbsRF1_barK14 w_d r_B r_S ξ θ β

theorem sbsRF1_barK34_def (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    sbsRF1_barK34 w_d r_B r_S ξ θ β = -sbsRF1_barK14 w_d r_B r_S ξ θ β := rfl

@[simp, grind =]
theorem sbsRF1_barK34_apply (w_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (β : Fin 2) (v : ℝ³) :
    sbsRF1_barK34 w_d r_B r_S ξ θ β v = -(sbsRF1_barK14 w_d r_B r_S ξ θ β v) := rfl

/-- Cosine-induced interaction force increment `\Delta_{\cos\alpha} \bm{f}` assembled from
`\bar{k}_{11}, \bar{k}_{12}, \bar{k}_{13}, \bar{k}_{14}`. -/
def sbsCosForceIncrement (w_d : ℝ) (r_B Δu_B : ℝ → ℝ³) (r_S Δu_S : ℝ² → ℝ³)
    (ξ : ℝ) (θ : ℝ²) : ℝ³ :=
  sbsRF1_barK11 w_d r_B r_S ξ θ (Δu_B ξ) +
    sbsRF1_barK12 w_d r_B r_S ξ θ (deriv Δu_B ξ) +
    sbsRF1_barK13 w_d r_B r_S ξ θ (Δu_S θ) +
    ∑ β : Fin 2, sbsRF1_barK14 w_d r_B r_S ξ θ β (paramTangent Δu_S θ β)

theorem sbsCosForceIncrement_def (w_d : ℝ) (r_B Δu_B : ℝ → ℝ³) (r_S Δu_S : ℝ² → ℝ³)
    (ξ : ℝ) (θ : ℝ²) :
    sbsCosForceIncrement w_d r_B Δu_B r_S Δu_S ξ θ =
      sbsRF1_barK11 w_d r_B r_S ξ θ (Δu_B ξ) +
        sbsRF1_barK12 w_d r_B r_S ξ θ (deriv Δu_B ξ) +
        sbsRF1_barK13 w_d r_B r_S ξ θ (Δu_S θ) +
        ∑ β : Fin 2, sbsRF1_barK14 w_d r_B r_S ξ θ β (paramTangent Δu_S θ β) := rfl

/-- Exact identification of `sbsCosForceIncrement` with `w_d` times the kinematic tangent-normal
projection increment along `n₀`. -/
theorem sbsCosForceIncrement_eq_smul_normal (w_d : ℝ) (r_B Δu_B : ℝ → ℝ³) (r_S Δu_S : ℝ² → ℝ³)
    (ξ : ℝ) (θ : ℝ²) :
    sbsCosForceIncrement w_d r_B Δu_B r_S Δu_S ξ θ =
      (w_d * (⟪sbsTildeFCB r_B r_S ξ θ, deriv Δu_B ξ⟫ +
        ⟪sbsTildeFC r_B r_S ξ θ, Δu_B ξ - Δu_S θ⟫ -
        ∑ β : Fin 2, ⟪sbsTildeFCS r_B r_S ξ θ β, paramTangent Δu_S θ β⟫)) •
        sbsNormal r_B r_S ξ θ := by
  rw [sbsCosForceIncrement_def, sbsRF1_barK13_apply,
    show sbsRF1_barK11 w_d r_B r_S ξ θ (Δu_B ξ) + sbsRF1_barK12 w_d r_B r_S ξ θ (deriv Δu_B ξ) +
        -(sbsRF1_barK11 w_d r_B r_S ξ θ (Δu_S θ)) =
        sbsRF1_barK11 w_d r_B r_S ξ θ (Δu_B ξ - Δu_S θ) +
          sbsRF1_barK12 w_d r_B r_S ξ θ (deriv Δu_B ξ) by rw [map_sub]; abel]
  rw [sbsRF1_barK11_apply, sbsRF1_barK12_apply, sbsTildeFCB_def, sbsTildeFC_def]
  simp_rw [sbsRF1_barK14_apply, sbsTildeFCS_def]
  generalize ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ = t₀
  generalize sbsNormal r_B r_S ξ θ = n₀
  generalize sbsDistance r_B r_S ξ θ = d₀
  generalize Δu_B ξ - Δu_S θ = Δu
  have h1 : ⟪‖deriv r_B ξ‖⁻¹ • (n₀ - ⟪t₀, n₀⟫ • t₀), deriv Δu_B ξ⟫ =
      ‖deriv r_B ξ‖⁻¹ * (⟪n₀, deriv Δu_B ξ⟫ - ⟪t₀, n₀⟫ * ⟪t₀, deriv Δu_B ξ⟫) := by
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  have h2 : ⟪d₀⁻¹ • (t₀ - (∑ α : Fin 2, ⟪t₀, paramTangent r_S θ α⟫ •
        sbsShiftedContravariant r_B r_S ξ θ α) - ⟪t₀, n₀⟫ • n₀), Δu⟫ =
      d₀⁻¹ * (⟪t₀, Δu⟫ - (∑ α : Fin 2, ⟪t₀, paramTangent r_S θ α⟫ *
        ⟪sbsShiftedContravariant r_B r_S ξ θ α, Δu⟫) - ⟪t₀, n₀⟫ * ⟪n₀, Δu⟫) := by
    rw [real_inner_smul_left, inner_sub_left, inner_sub_left, sum_inner, real_inner_smul_left]
    congr 2; congr 1
    exact Finset.sum_congr rfl fun α _ ↦ by rw [real_inner_smul_left]
  have h3 : (∑ β : Fin 2, ⟪⟪t₀, sbsShiftedContravariant r_B r_S ξ θ β⟫ • n₀,
        paramTangent Δu_S θ β⟫) =
      ∑ β : Fin 2, ⟪t₀, sbsShiftedContravariant r_B r_S ξ θ β⟫ * ⟪n₀, paramTangent Δu_S θ β⟫ :=
    Finset.sum_congr rfl fun β _ ↦ by rw [real_inner_smul_left]
  rw [h1, h2, h3]
  ext k
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    div_eq_mul_inv]
  ring

/-- Pointwise RF1 cosine-increment tangent bilinear form
`\Delta_{\cos\alpha} \delta\phi = \delta\bm{u}_\alpha^{\mathrm{RF1}} \cdot
\bm{K}_{\mathrm{T}}^{\mathrm{RF1}} \cdot \Delta\bm{u}_\beta^{\mathrm{RF1}}`
(with zero rows 2 and 4). -/
def sbsCosTangentIntegrand_RF1 (w_d : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ :=
  ⟪δu_B ξ,
      sbsRF1_barK11 w_d r_B r_S ξ θ (Δu_B ξ) +
      sbsRF1_barK12 w_d r_B r_S ξ θ (deriv Δu_B ξ) +
      sbsRF1_barK13 w_d r_B r_S ξ θ (Δu_S θ) +
      ∑ β : Fin 2, sbsRF1_barK14 w_d r_B r_S ξ θ β (paramTangent Δu_S θ β)⟫ +
  ⟪δu_S θ,
      sbsRF1_barK31 w_d r_B r_S ξ θ (Δu_B ξ) +
      sbsRF1_barK32 w_d r_B r_S ξ θ (deriv Δu_B ξ) +
      sbsRF1_barK33 w_d r_B r_S ξ θ (Δu_S θ) +
      ∑ β : Fin 2, sbsRF1_barK34 w_d r_B r_S ξ θ β (paramTangent Δu_S θ β)⟫

theorem sbsCosTangentIntegrand_RF1_def (w_d : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsCosTangentIntegrand_RF1 w_d r_B δu_B Δu_B r_S δu_S Δu_S ξ θ =
      ⟪δu_B ξ,
          sbsRF1_barK11 w_d r_B r_S ξ θ (Δu_B ξ) +
          sbsRF1_barK12 w_d r_B r_S ξ θ (deriv Δu_B ξ) +
          sbsRF1_barK13 w_d r_B r_S ξ θ (Δu_S θ) +
          ∑ β : Fin 2, sbsRF1_barK14 w_d r_B r_S ξ θ β (paramTangent Δu_S θ β)⟫ +
      ⟪δu_S θ,
          sbsRF1_barK31 w_d r_B r_S ξ θ (Δu_B ξ) +
          sbsRF1_barK32 w_d r_B r_S ξ θ (deriv Δu_B ξ) +
          sbsRF1_barK33 w_d r_B r_S ξ θ (Δu_S θ) +
          ∑ β : Fin 2, sbsRF1_barK34 w_d r_B r_S ξ θ β (paramTangent Δu_S θ β)⟫ := by rfl

/-- Contraction form `sbsCosTangentIntegrand_RF1 = ⟪sbsCosForceIncrement, δu_B ξ - δu_S θ⟫`. -/
theorem sbsCosTangentIntegrand_RF1_eq (w_d : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsCosTangentIntegrand_RF1 w_d r_B δu_B Δu_B r_S δu_S Δu_S ξ θ =
      ⟪sbsCosForceIncrement w_d r_B Δu_B r_S Δu_S ξ θ, δu_B ξ - δu_S θ⟫ := by
  rw [sbsCosTangentIntegrand_RF1_def, sbsCosForceIncrement_def]
  have hrow3 :
      sbsRF1_barK31 w_d r_B r_S ξ θ (Δu_B ξ) +
        sbsRF1_barK32 w_d r_B r_S ξ θ (deriv Δu_B ξ) +
        sbsRF1_barK33 w_d r_B r_S ξ θ (Δu_S θ) +
        ∑ β : Fin 2, sbsRF1_barK34 w_d r_B r_S ξ θ β (paramTangent Δu_S θ β) =
      -(sbsRF1_barK11 w_d r_B r_S ξ θ (Δu_B ξ) +
        sbsRF1_barK12 w_d r_B r_S ξ θ (deriv Δu_B ξ) +
        sbsRF1_barK13 w_d r_B r_S ξ θ (Δu_S θ) +
        ∑ β : Fin 2, sbsRF1_barK14 w_d r_B r_S ξ θ β (paramTangent Δu_S θ β)) := by
    simp only [sbsRF1_barK31_apply, sbsRF1_barK32_apply, sbsRF1_barK33_apply, sbsRF1_barK34_apply,
      sbsRF1_barK13_apply, Finset.sum_neg_distrib]
    abel
  rw [hrow3, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, real_inner_comm]

/-- Complete pointwise RF1 tangent stiffness bilinear form `K_T^{RF2} + K_T^{RF1}`. -/
def sbsTangentStiffnessIntegrand_RF1 (φ_d φ_dd w_d : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ :=
  sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B δu_B Δu_B r_S δu_S Δu_S ξ θ +
    sbsCosTangentIntegrand_RF1 w_d r_B δu_B Δu_B r_S δu_S Δu_S ξ θ

theorem sbsTangentStiffnessIntegrand_RF1_def (φ_d φ_dd w_d : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsTangentStiffnessIntegrand_RF1 φ_d φ_dd w_d r_B δu_B Δu_B r_S δu_S Δu_S ξ θ =
      sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B δu_B Δu_B r_S δu_S Δu_S ξ θ +
        sbsCosTangentIntegrand_RF1 w_d r_B δu_B Δu_B r_S δu_S Δu_S ξ θ := by rfl

/-- Integrated RF1 tangent stiffness bilinear form over the reference beam domain `L_B ⊆ ℝ`
given scalar field evaluations `(φ_d, φ_dd, φ_dc_red)` of `(d, c)` at each integration point. -/
def sbsTangentStiffness_RF1 (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ_d φ_dd φ_dc_red : ℝ × ℝ → ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  ∫ ξ in L_B,
    let d := sbsDistance r_B r_S ξ (θ_cp ξ)
    let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
    let n₀ := sbsNormal r_B r_S ξ (θ_cp ξ)
    let c := sbsCosAngle t n₀
    sbsTangentStiffnessIntegrand_RF1 (φ_d (d, c)) (φ_dd (d, c))
      (sbsWd (φ_dc_red (d, c)) t n₀)
      r_B δu_B Δu_B r_S δu_S Δu_S ξ (θ_cp ξ) * ‖deriv R_B ξ‖

theorem sbsTangentStiffness_RF1_def (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ_d φ_dd φ_dc_red : ℝ × ℝ → ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    sbsTangentStiffness_RF1 L_B R_B φ_d φ_dd φ_dc_red r_B δu_B Δu_B r_S δu_S Δu_S θ_cp =
      ∫ ξ in L_B,
        let d := sbsDistance r_B r_S ξ (θ_cp ξ)
        let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
        let n₀ := sbsNormal r_B r_S ξ (θ_cp ξ)
        let c := sbsCosAngle t n₀
        sbsTangentStiffnessIntegrand_RF1 (φ_d (d, c)) (φ_dd (d, c))
          (sbsWd (φ_dc_red (d, c)) t n₀)
          r_B δu_B Δu_B r_S δu_S Δu_S ξ (θ_cp ξ) * ‖deriv R_B ξ‖ := by rfl

private lemma hasDerivAt_sbsVirtualWorkIntegrand_RF1_of_force_scalar
    {φ : ℝ × ℝ → ℝ} {φ_dd w_d : ℝ}
    (r_B0 δu_B Δu_B : ℝ → ℝ³) {r_S0 δu_S Δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
      (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hΔu_S : ContDiffAt ℝ 1 Δu_S θ₀)
    (hδu_S : DifferentiableAt ℝ δu_S θ₀) (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (hφd_deriv :
      HasDerivAt
        (fun ε : ℝ ↦
          fderiv ℝ φ
            (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s) (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
              sbsCosAngle
                (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ •
                  deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
                (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
                  (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)))
            (1, 0))
        (φ_dd * ⟪sbsNormal r_B0 r_S0 ξ θ₀, Δu_B ξ - Δu_S θ₀⟫ +
          w_d * (⟪sbsTildeFCB r_B0 r_S0 ξ θ₀, deriv Δu_B ξ⟫ +
            ⟪sbsTildeFC r_B0 r_S0 ξ θ₀, Δu_B ξ - Δu_S θ₀⟫ -
            ∑ β : Fin 2, ⟪sbsTildeFCS r_B0 r_S0 ξ θ₀ β, paramTangent Δu_S θ₀ β⟫)) (0 : ℝ)) :
    HasDerivAt
      (fun ε : ℝ ↦
        sbsVirtualWorkIntegrand_RF1 φ (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
          (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ε))
      (sbsTangentStiffnessIntegrand_RF1
        (fderiv ℝ φ
          (sbsDistance r_B0 r_S0 ξ θ₀,
            sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) (1, 0))
        φ_dd w_d r_B0 δu_B Δu_B r_S0 δu_S Δu_S ξ θ₀)
      (0 : ℝ) := by
  let d₀ := sbsDistance r_B0 r_S0 ξ θ₀
  let t₀ := ‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ
  let n₀ := sbsNormal r_B0 r_S0 ξ θ₀
  let c₀ := sbsCosAngle t₀ n₀
  let φ_d := fderiv ℝ φ (d₀, c₀) (1, 0)
  have hn_deriv := hasDerivAt_sbsNormal r_B0 Δu_B ξ horth hθ0 hr_S0 hΔu_S hθ hdet hd
  have hf_deriv := hφd_deriv.smul hn_deriv
  have hdisp : HasDerivAt (fun ε : ℝ ↦ δu_B ξ - δu_S (θcp ε))
      (-(∑ α : Fin 2, deriv θcp 0 α • paramTangent δu_S θ₀ α)) (0 : ℝ) := by
    have hcomp := hasDerivAt_deltaShellDisp_comp_closestPoint hδu_S hθ0 hθ.hasDerivAt
    simpa using (hasDerivAt_const (0 : ℝ) (δu_B ξ)).fun_sub hcomp
  have hprod := hf_deriv.inner ℝ hdisp
  have heq :
      (fun ε : ℝ ↦
        sbsVirtualWorkIntegrand_RF1 φ (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
          (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ε)) =
      fun ε : ℝ ↦
        ⟪fderiv ℝ φ
            (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s) (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
              sbsCosAngle
                (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ •
                  deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
                (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
                  (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)))
            (1, 0) •
          sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
            (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
          δu_B ξ - δu_S (θcp ε)⟫ := by
    funext ε; rw [sbsVirtualWorkIntegrand_RF1_def]; dsimp only; rw [sbsForce_apply]
  rw [heq]
  refine hprod.congr_deriv ?_
  have hd0 : sbsDistance (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0) = d₀ := by simp [hθ0, d₀]
  have ht0 : ‖deriv (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s) ξ‖⁻¹ •
      deriv (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s) ξ = t₀ := by simp [t₀]
  have hn0 : sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0) = n₀ := by simp [hθ0, n₀]
  rw [hd0, ht0, hn0, hθ0, sbsTangentStiffnessIntegrand_RF1_def, sbsCosTangentIntegrand_RF1_eq,
    sbsCosForceIncrement_eq_smul_normal]
  have hrf2 := sbsTangentStiffnessIntegrand_RF2_of_force_deriv (δu_S := δu_S)
    φ_d φ_dd r_B0 δu_B Δu_B ξ
    (fun α ↦ deriv_closestPoint_eq r_B0 Δu_B ξ horth hθ0 hr_S0 hΔu_S hθ.hasDerivAt hdet α) hr_S0
  rw [← hrf2, sbsForce_apply, add_smul, add_right_comm, inner_add_left]
  dsimp only [φ_d, d₀, t₀, n₀, c₀]
  have hsmul0 :
      ((fun ε : ℝ ↦
        fderiv ℝ φ
          (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s)
              (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
            sbsCosAngle
              (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ •
                deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
              (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
                (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))) (1, 0)) •
        fun ε : ℝ ↦
          sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
            (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)) (0 : ℝ) =
      fderiv ℝ φ
        (sbsDistance r_B0 r_S0 ξ θ₀,
          sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) (1, 0) •
        sbsNormal r_B0 r_S0 ξ θ₀ := by
    have h1 :
        ((fun ε : ℝ ↦
          fderiv ℝ φ
            (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s)
                (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
              sbsCosAngle
                (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ •
                  deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
                (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
                  (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))) (1, 0)) •
          fun ε : ℝ ↦
            sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
              (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)) (0 : ℝ) =
        fderiv ℝ φ
          (sbsDistance (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
              (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0),
            sbsCosAngle
              (‖deriv (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s) ξ‖⁻¹ •
                deriv (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s) ξ)
              (sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
                (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0))) (1, 0) •
          sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
            (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0) := rfl
    rw [h1, hd0, ht0, hn0]
  rw [hsmul0]
  simp only [inner_add_left]
  ring

private lemma continuousAt_sbsDistance_and_cos
    (r_B0 Δu_B : ℝ → ℝ³) {r_S0 Δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
      (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_B0 : DifferentiableAt ℝ r_B0 ξ) (hΔu_B : DifferentiableAt ℝ Δu_B ξ)
    (ha : deriv r_B0 ξ ≠ 0) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hΔu_S : ContDiffAt ℝ 1 Δu_S θ₀)
    (hθ : DifferentiableAt ℝ θcp (0 : ℝ)) (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0) :
    ContinuousAt
        (fun ε : ℝ ↦ sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s)
          (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)) (0 : ℝ) ∧
      ContinuousAt
        (fun ε : ℝ ↦ sbsCosAngle
          (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
          (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
            (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))) (0 : ℝ) := by
  have hd_cont : ContinuousAt
      (fun ε : ℝ ↦ sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s)
        (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)) (0 : ℝ) :=
    (hasDerivAt_sbsDistance r_B0 Δu_B ξ (hr_S0.differentiableAt (by norm_num))
      (hΔu_S.differentiableAt one_ne_zero).continuousAt hθ hθ0 hd
      (by simpa [hθ0] using horth.self_of_nhds)).continuousAt
  have hc_cont : ContinuousAt
      (fun ε : ℝ ↦ sbsCosAngle
        (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
        (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
          (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))) (0 : ℝ) := by
    have ht_c := (hasDerivAt_sbsBeamUnitTangent hr_B0 hΔu_B ha).continuousAt
    have hn_c := (hasDerivAt_sbsNormal r_B0 Δu_B ξ horth hθ0 hr_S0 hΔu_S hθ hdet hd).continuousAt
    have htn_c : ContinuousAt
        (fun ε : ℝ ↦
          ⟪‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ,
            sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
              (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)⟫) (0 : ℝ) := ht_c.inner hn_c
    have hsqrt : Continuous (fun x : ℝ ↦ √(1 - x ^ 2)) := by fun_prop
    simpa only [sbsCosAngle_def, Function.comp_def] using
      hsqrt.continuousAt.comp (x := (0 : ℝ)) htn_c
  exact ⟨hd_cont, hc_cont⟩

private lemma hasFDerivAt_pairCosSq (q : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1, p.2 ^ 2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * p.2)
      (q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
  have h2' : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simpa only [sq, two_mul, add_smul] using h2
  exact (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).prodMk h2'

/-- **Consistent linearization of the pointwise RF1 virtual work functional (general smooth
potential).** For `|⟪t₀, n₀⟫| < 1` (`\cos\alpha > 0`), differentiating
`ε ↦ sbsVirtualWorkIntegrand_RF1 φ (r_B0 + ε • Δu_B) δu_B (r_S0 + ε • Δu_S) δu_S ξ (θcp ε)`
at `ε = 0` equals `sbsTangentStiffnessIntegrand_RF1` with `w_d = sbsWd φ_dc_red t₀ n₀`. -/
theorem hasDerivAt_sbsVirtualWorkIntegrand_RF1
    {φ : ℝ × ℝ → ℝ} {φ_dc_red : ℝ}
    (r_B0 δu_B Δu_B : ℝ → ℝ³) {r_S0 δu_S Δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
      (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_B0 : DifferentiableAt ℝ r_B0 ξ) (hΔu_B : DifferentiableAt ℝ Δu_B ξ)
    (ha : deriv r_B0 ξ ≠ 0) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hΔu_S : ContDiffAt ℝ 1 Δu_S θ₀)
    (hδu_S : DifferentiableAt ℝ δu_S θ₀) (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (habs : |⟪‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ, sbsNormal r_B0 r_S0 ξ θ₀⟫| < 1)
    (hφd_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0))
      (sbsDistance r_B0 r_S0 ξ θ₀,
        sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)))
    (hφ_dc : fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0))
        (sbsDistance r_B0 r_S0 ξ θ₀,
          sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) (0, 1) =
      φ_dc_red * sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) :
    let d₀ := sbsDistance r_B0 r_S0 ξ θ₀
    let t₀ := ‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ
    let n₀ := sbsNormal r_B0 r_S0 ξ θ₀
    let c₀ := sbsCosAngle t₀ n₀
    let φ_d := fderiv ℝ φ (d₀, c₀) (1, 0)
    let φ_dd := fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) (d₀, c₀) (1, 0)
    let w_d := sbsWd φ_dc_red t₀ n₀
    HasDerivAt
      (fun ε : ℝ ↦ sbsVirtualWorkIntegrand_RF1 φ (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
        (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ε))
      (sbsTangentStiffnessIntegrand_RF1 φ_d φ_dd w_d r_B0 δu_B Δu_B r_S0 δu_S Δu_S ξ θ₀)
      (0 : ℝ) := by
  intro d₀ t₀ n₀ c₀ φ_d φ_dd w_d
  have hscalar := hasDerivAt_sbsPointwisePotential_FF
    (φ := fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) (φ_c_red := φ_dc_red)
    horth hθ0 hr_B0 hΔu_B ha hr_S0 hΔu_S hθ hdet hd habs hφd_diff hφ_dc
  have hscalar' : HasDerivAt
      (fun ε : ℝ ↦
        fderiv ℝ φ
          (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s) (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
            sbsCosAngle
              (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
              (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
                (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))) (1, 0))
      (φ_dd * ⟪n₀, Δu_B ξ - Δu_S θ₀⟫ +
        w_d * (⟪sbsTildeFCB r_B0 r_S0 ξ θ₀, deriv Δu_B ξ⟫ +
          ⟪sbsTildeFC r_B0 r_S0 ξ θ₀, Δu_B ξ - Δu_S θ₀⟫ -
          ∑ β : Fin 2, ⟪sbsTildeFCS r_B0 r_S0 ξ θ₀ β, paramTangent Δu_S θ₀ β⟫)) (0 : ℝ) := by
    refine hscalar.congr_deriv ?_
    dsimp only [φ_dd, w_d, d₀, t₀, n₀, c₀]
    simp only [sbsForce_apply, sbsFC_apply, sbsFCB_apply, sbsFCS_apply, sbsWd_apply,
      inner_add_left, real_inner_smul_left, ← Finset.mul_sum]
    ring
  exact hasDerivAt_sbsVirtualWorkIntegrand_RF1_of_force_scalar r_B0 δu_B Δu_B ξ horth hθ0
    hr_S0 hΔu_S hδu_S hθ hdet hd hscalar'

/-- **Consistent linearization of RF1 virtual work for even-in-`\cos\alpha` potentials
`φ(d, c) = ψ(d, c²)` without angle restriction** (valid even at `\cos\alpha = 0`, where
`|⟪t₀, n₀⟫| = 1`). -/
theorem hasDerivAt_sbsVirtualWorkIntegrand_RF1_cosSq
    {ψ : ℝ × ℝ → ℝ}
    (r_B0 δu_B Δu_B : ℝ → ℝ³) {r_S0 δu_S Δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
      (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_B0 : DifferentiableAt ℝ r_B0 ξ) (hΔu_B : DifferentiableAt ℝ Δu_B ξ)
    (ha : deriv r_B0 ξ ≠ 0) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hΔu_S : ContDiffAt ℝ 1 Δu_S θ₀)
    (hδu_S : DifferentiableAt ℝ δu_S θ₀) (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ (sbsDistance r_B0 r_S0 ξ θ₀,
      sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀) ^ 2)) :
    let φ : ℝ × ℝ → ℝ := fun p ↦ ψ (p.1, p.2 ^ 2)
    let d₀ := sbsDistance r_B0 r_S0 ξ θ₀
    let t₀ := ‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ
    let n₀ := sbsNormal r_B0 r_S0 ξ θ₀
    let c₀ := sbsCosAngle t₀ n₀
    let ψ_d : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ ψ q (1, 0)
    let φ_d := ψ_d (d₀, c₀ ^ 2)
    let φ_dd := fderiv ℝ ψ_d (d₀, c₀ ^ 2) (1, 0)
    let φ_dc_red := 2 * fderiv ℝ ψ_d (d₀, c₀ ^ 2) (0, 1)
    let w_d := sbsWd φ_dc_red t₀ n₀
    HasDerivAt
      (fun ε : ℝ ↦ sbsVirtualWorkIntegrand_RF1 φ (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
        (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ε))
      (sbsTangentStiffnessIntegrand_RF1 φ_d φ_dd w_d r_B0 δu_B Δu_B r_S0 δu_S Δu_S ξ θ₀)
      (0 : ℝ) := by
  intro φ d₀ t₀ n₀ c₀ ψ_d φ_d φ_dd φ_dc_red w_d
  have hψ_ev : ∀ᶠ q in 𝓝 (d₀, c₀ ^ 2), DifferentiableAt ℝ ψ q :=
    ((hψ.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hq ↦
      hq.differentiableAt one_ne_zero
  have hψd_diff : DifferentiableAt ℝ ψ_d (d₀, c₀ ^ 2) := by
    have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) (d₀, c₀ ^ 2) :=
      hψ.fderiv_right (by norm_num)
    let hev := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    exact hev.differentiableAt.comp (d₀, c₀ ^ 2) (hfd_c1.differentiableAt one_ne_zero)
  have hscalar := hasDerivAt_sbsPointwisePotential_FF_cosSq
    (ψ := ψ_d) horth hθ0 hr_B0 hΔu_B ha hr_S0 hΔu_S hθ hdet hd hψd_diff
  have hφ_eq_ψd : ∀ q : ℝ × ℝ, DifferentiableAt ℝ ψ (q.1, q.2 ^ 2) →
      fderiv ℝ φ q (1, 0) = ψ_d (q.1, q.2 ^ 2) := fun q hq ↦ by
    have hcomp := hq.hasFDerivAt.comp q (hasFDerivAt_pairCosSq q)
    change (fderiv ℝ (ψ ∘ fun p : ℝ × ℝ ↦ (p.1, p.2 ^ 2)) q) (1, 0) = ψ_d (q.1, q.2 ^ 2)
    rw [hcomp.fderiv]
    simp [ψ_d]
  obtain ⟨hd_cont, hc_cont⟩ :=
    continuousAt_sbsDistance_and_cos r_B0 Δu_B ξ horth hθ0 hr_B0 hΔu_B ha hr_S0 hΔu_S hθ hdet hd
  have hcsq_cont : ContinuousAt
      (fun ε : ℝ ↦ sbsCosAngle
        (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
        (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
          (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)) ^ 2) (0 : ℝ) :=
    hc_cont.pow 2
  have hp_tend : Tendsto
      (fun ε : ℝ ↦
        (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s) (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
          sbsCosAngle
            (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
            (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
              (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)) ^ 2))
      (𝓝 (0 : ℝ)) (𝓝 (d₀, c₀ ^ 2)) := by
    have h0 : (sbsDistance (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
          (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0),
        sbsCosAngle
          (‖deriv (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s) ξ‖⁻¹ •
            deriv (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s) ξ)
          (sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
            (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0)) ^ 2) = (d₀, c₀ ^ 2) := by
      simp [hθ0, d₀, t₀, n₀, c₀]
    rw [← h0]
    exact (hd_cont.prodMk hcsq_cont).tendsto
  have hev_eq :
      (fun ε : ℝ ↦
        fderiv ℝ φ
          (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s) (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
            sbsCosAngle
              (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
              (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
                (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))) (1, 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦
        ψ_d (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s) (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
          sbsCosAngle
            (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
            (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
              (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)) ^ 2) := by
    filter_upwards [hp_tend.eventually hψ_ev] with ε hε
    exact hφ_eq_ψd _ hε
  have hscalar' : HasDerivAt
      (fun ε : ℝ ↦
        fderiv ℝ φ
          (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s) (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
            sbsCosAngle
              (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
              (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
                (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))) (1, 0))
      (φ_dd * ⟪n₀, Δu_B ξ - Δu_S θ₀⟫ +
        w_d * (⟪sbsTildeFCB r_B0 r_S0 ξ θ₀, deriv Δu_B ξ⟫ +
          ⟪sbsTildeFC r_B0 r_S0 ξ θ₀, Δu_B ξ - Δu_S θ₀⟫ -
          ∑ β : Fin 2, ⟪sbsTildeFCS r_B0 r_S0 ξ θ₀ β, paramTangent Δu_S θ₀ β⟫)) (0 : ℝ) := by
    refine (hscalar.congr_of_eventuallyEq hev_eq).congr_deriv ?_
    dsimp only [φ_dd, φ_dc_red, w_d, ψ_d, d₀, t₀, n₀, c₀]
    simp only [sbsForce_apply, sbsFC_apply, sbsFCB_apply, sbsFCS_apply, sbsWd_apply,
      inner_add_left, real_inner_smul_left, ← Finset.mul_sum]
    ring
  have hφd_at0 : fderiv ℝ φ (d₀, c₀) (1, 0) = φ_d :=
    hφ_eq_ψd (d₀, c₀) (hψ.differentiableAt (by norm_num))
  have hmain := hasDerivAt_sbsVirtualWorkIntegrand_RF1_of_force_scalar r_B0 δu_B Δu_B ξ horth hθ0
    hr_S0 hΔu_S hδu_S hθ hdet hd hscalar'
  dsimp only [d₀, c₀, t₀, n₀] at hφd_at0
  rwa [hφd_at0] at hmain

private def diskPlateLaw6CosSq (R_B h : ℝ) (q : ℝ × ℝ) : ℝ :=
  (π ^ 2 * R_B ^ 2 / 6) *
    (((q.1 - h / 2) ^ 2 - R_B ^ 2 * q.2) ^ (-(3 : ℝ) / 2) -
      ((q.1 + h / 2) ^ 2 - R_B ^ 2 * q.2) ^ (-(3 : ℝ) / 2))

private lemma diskPlateLaw6CosSq_eq (R_B h d c : ℝ)
    (hgap_minus : R_B ^ 2 * c ^ 2 < (d - h / 2) ^ 2)
    (hgap_plus : R_B ^ 2 * c ^ 2 < (d + h / 2) ^ 2) :
    diskPlateLaw6CosSq R_B h (d, c ^ 2) = diskPlateLaw6 R_B d c h := by
  have hm : 0 ≤ (d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2 := (sub_pos.mpr hgap_minus).le
  have hp : 0 ≤ (d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2 := (sub_pos.mpr hgap_plus).le
  rw [diskPlateLaw6CosSq, diskPlateLaw6_def, diskHalfSpaceLaw6_def, diskHalfSpaceLaw6_def,
    show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hm, Real.rpow_neg hp]
  ring

private lemma contDiffAt_diskPlateLaw6CosSq (R_B h d s : ℝ)
    (hgap_minus : R_B ^ 2 * s < (d - h / 2) ^ 2)
    (hgap_plus : R_B ^ 2 * s < (d + h / 2) ^ 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (diskPlateLaw6CosSq R_B h) (d, s) := by
  have hm : (d - h / 2) ^ 2 - R_B ^ 2 * s ≠ 0 := (sub_pos.mpr hgap_minus).ne'
  have hp : (d + h / 2) ^ 2 - R_B ^ 2 * s ≠ 0 := (sub_pos.mpr hgap_plus).ne'
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ (q.1 - h / 2) ^ 2 - R_B ^ 2 * q.2) (d, s) :=
    ((contDiffAt_fst.sub contDiffAt_const).pow 2).sub (contDiffAt_const.mul contDiffAt_snd)
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ (q.1 + h / 2) ^ 2 - R_B ^ 2 * q.2) (d, s) :=
    ((contDiffAt_fst.add contDiffAt_const).pow 2).sub (contDiffAt_const.mul contDiffAt_snd)
  exact contDiffAt_const.mul ((h1.rpow_const_of_ne hm).sub (h2.rpow_const_of_ne hp))

private lemma diskPlateLaw6CosSq_mixed_eq (R_B h d c : ℝ)
    (hgap_minus : R_B ^ 2 * c ^ 2 < (d - h / 2) ^ 2)
    (hgap_plus : R_B ^ 2 * c ^ 2 < (d + h / 2) ^ 2) :
    2 * fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (diskPlateLaw6CosSq R_B h) q (1, 0))
      (d, c ^ 2) (0, 1) = sbsDiskPlateReducedMixedDeriv R_B d c h := by
  have hopen : ∀ᶠ q : ℝ × ℝ in 𝓝 (d, c ^ 2),
      R_B ^ 2 * q.2 < (q.1 - h / 2) ^ 2 ∧ R_B ^ 2 * q.2 < (q.1 + h / 2) ^ 2 := by
    have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 - h / 2) ^ 2 - R_B ^ 2 * q.2) (d, c ^ 2) := by
      fun_prop
    have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 + h / 2) ^ 2 - R_B ^ 2 * q.2) (d, c ^ 2) := by
      fun_prop
    filter_upwards [hc1.eventually (Ioi_mem_nhds (sub_pos.mpr hgap_minus)),
      hc2.eventually (Ioi_mem_nhds (sub_pos.mpr hgap_plus))] with q hq1 hq2
    exact ⟨sub_pos.mp hq1, sub_pos.mp hq2⟩
  have hψd_eq : (fun q : ℝ × ℝ ↦ fderiv ℝ (diskPlateLaw6CosSq R_B h) q (1, 0)) =ᶠ[𝓝 (d, c ^ 2)]
      fun q : ℝ × ℝ ↦ -(π ^ 2 * R_B ^ 2 / 2) *
        ((q.1 - h / 2) * ((q.1 - h / 2) ^ 2 - R_B ^ 2 * q.2) ^ (-(5 : ℝ) / 2) -
          (q.1 + h / 2) * ((q.1 + h / 2) ^ 2 - R_B ^ 2 * q.2) ^ (-(5 : ℝ) / 2)) := by
    filter_upwards [hopen] with q ⟨hqm, hqp⟩
    have hdiff := (contDiffAt_diskPlateLaw6CosSq R_B h q.1 q.2 hqm hqp).differentiableAt (by simp)
    have hslice : HasDerivAt (fun x : ℝ ↦ diskPlateLaw6CosSq R_B h (x, q.2))
        (fderiv ℝ (diskPlateLaw6CosSq R_B h) q (1, 0)) q.1 := by
      have hpair : HasDerivAt (fun x : ℝ ↦ (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact hdiff.hasFDerivAt.comp_hasDerivAt q.1 hpair
    have hum : HasDerivAt (fun x : ℝ ↦ (x - h / 2) ^ 2 - R_B ^ 2 * q.2)
        (2 * (q.1 - h / 2)) q.1 := by
      simpa using (((hasDerivAt_id q.1).sub_const (h / 2)).pow 2).sub_const (R_B ^ 2 * q.2)
    have hup : HasDerivAt (fun x : ℝ ↦ (x + h / 2) ^ 2 - R_B ^ 2 * q.2)
        (2 * (q.1 + h / 2)) q.1 := by
      simpa using (((hasDerivAt_id q.1).add_const (h / 2)).pow 2).sub_const (R_B ^ 2 * q.2)
    have hm := hum.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (sub_pos.mpr hqm).ne')
    have hp := hup.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (sub_pos.mpr hqp).ne')
    have hcalc : HasDerivAt (fun x : ℝ ↦ diskPlateLaw6CosSq R_B h (x, q.2))
        (-(π ^ 2 * R_B ^ 2 / 2) *
          ((q.1 - h / 2) * ((q.1 - h / 2) ^ 2 - R_B ^ 2 * q.2) ^ (-(5 : ℝ) / 2) -
            (q.1 + h / 2) * ((q.1 + h / 2) ^ 2 - R_B ^ 2 * q.2) ^ (-(5 : ℝ) / 2))) q.1 := by
      refine ((hm.fun_sub hp).const_mul (π ^ 2 * R_B ^ 2 / 6)).congr_deriv ?_
      rw [show (-(3 : ℝ) / 2) - 1 = -(5 : ℝ) / 2 by ring]; ring
    exact hslice.unique hcalc
  rw [hψd_eq.fderiv_eq]
  have hfm : HasDerivAt (fun s : ℝ ↦ (d - h / 2) ^ 2 - R_B ^ 2 * s) (-(R_B ^ 2)) (c ^ 2) := by
    simpa using (hasDerivAt_const (c ^ 2) ((d - h / 2) ^ 2)).fun_sub
      ((hasDerivAt_id (c ^ 2)).const_mul (R_B ^ 2))
  have hfp : HasDerivAt (fun s : ℝ ↦ (d + h / 2) ^ 2 - R_B ^ 2 * s) (-(R_B ^ 2)) (c ^ 2) := by
    simpa using (hasDerivAt_const (c ^ 2) ((d + h / 2) ^ 2)).fun_sub
      ((hasDerivAt_id (c ^ 2)).const_mul (R_B ^ 2))
  have hrm := (hfm.rpow_const (p := -(5 : ℝ) / 2) (Or.inl (sub_pos.mpr hgap_minus).ne')).const_mul
    (d - h / 2)
  have hrp := (hfp.rpow_const (p := -(5 : ℝ) / 2) (Or.inl (sub_pos.mpr hgap_plus).ne')).const_mul
    (d + h / 2)
  have hdir : HasDerivAt
      (fun s : ℝ ↦ -(π ^ 2 * R_B ^ 2 / 2) *
        ((d - h / 2) * ((d - h / 2) ^ 2 - R_B ^ 2 * s) ^ (-(5 : ℝ) / 2) -
          (d + h / 2) * ((d + h / 2) ^ 2 - R_B ^ 2 * s) ^ (-(5 : ℝ) / 2)))
      ((sbsDiskPlateReducedMixedDeriv R_B d c h) / 2) (c ^ 2) := by
    refine ((hrm.fun_sub hrp).const_mul (-(π ^ 2 * R_B ^ 2 / 2))).congr_deriv ?_
    rw [show (-(5 : ℝ) / 2) - 1 = -(7 : ℝ) / 2 by ring, sbsDiskPlateReducedMixedDeriv_def]; ring
  have hdiff_rhs : DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦ -(π ^ 2 * R_B ^ 2 / 2) *
        ((q.1 - h / 2) * ((q.1 - h / 2) ^ 2 - R_B ^ 2 * q.2) ^ (-(5 : ℝ) / 2) -
          (q.1 + h / 2) * ((q.1 + h / 2) ^ 2 - R_B ^ 2 * q.2) ^ (-(5 : ℝ) / 2))) (d, c ^ 2) := by
    have hu1 :
        DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.1 - h / 2) ^ 2 - R_B ^ 2 * q.2) (d, c ^ 2) := by
      fun_prop
    have hu2 :
        DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.1 + h / 2) ^ 2 - R_B ^ 2 * q.2) (d, c ^ 2) := by
      fun_prop
    have hr1 := hu1.rpow_const (p := -(5 : ℝ) / 2) (Or.inl (sub_pos.mpr hgap_minus).ne')
    have hr2 := hu2.rpow_const (p := -(5 : ℝ) / 2) (Or.inl (sub_pos.mpr hgap_plus).ne')
    have hm1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 - h / 2) (d, c ^ 2) := by fun_prop
    have hm2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 + h / 2) (d, c ^ 2) := by fun_prop
    exact ((hm1.mul hr1).sub (hm2.mul hr2)).const_mul _
  have hslice_s : HasDerivAt
      (fun s : ℝ ↦ -(π ^ 2 * R_B ^ 2 / 2) *
        ((d - h / 2) * ((d - h / 2) ^ 2 - R_B ^ 2 * s) ^ (-(5 : ℝ) / 2) -
          (d + h / 2) * ((d + h / 2) ^ 2 - R_B ^ 2 * s) ^ (-(5 : ℝ) / 2)))
      (fderiv ℝ (fun q : ℝ × ℝ ↦ -(π ^ 2 * R_B ^ 2 / 2) *
        ((q.1 - h / 2) * ((q.1 - h / 2) ^ 2 - R_B ^ 2 * q.2) ^ (-(5 : ℝ) / 2) -
          (q.1 + h / 2) * ((q.1 + h / 2) ^ 2 - R_B ^ 2 * q.2) ^ (-(5 : ℝ) / 2)))
        (d, c ^ 2) (0, 1))
      (c ^ 2) :=
    hdiff_rhs.hasFDerivAt.comp_hasDerivAt (c ^ 2)
      ((hasDerivAt_const (c ^ 2) d).prodMk (hasDerivAt_id (c ^ 2)))
  rw [hslice_s.unique hdir]; ring

/-- **Specialization of consistent RF1 linearization to the analytical `m = 6` disk–infinite-plate
potential `diskPlateLaw6`**, valid across the entire non-contact domain including `\cos\alpha = 0`,
with explicit reduced mixed derivative `sbsDiskPlateReducedMixedDeriv`. -/
theorem hasDerivAt_sbsVirtualWorkIntegrand_RF1_diskPlate6
    (R_B h : ℝ) (r_B0 δu_B Δu_B : ℝ → ℝ³) {r_S0 δu_S Δu_S : ℝ² → ℝ³}
    (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
      (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_B0 : DifferentiableAt ℝ r_B0 ξ) (hΔu_B : DifferentiableAt ℝ Δu_B ξ)
    (ha : deriv r_B0 ξ ≠ 0) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hΔu_S : ContDiffAt ℝ 1 Δu_S θ₀)
    (hδu_S : DifferentiableAt ℝ δu_S θ₀) (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (hgap_minus : R_B ^ 2 *
      sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀) ^ 2 <
      (sbsDistance r_B0 r_S0 ξ θ₀ - h / 2) ^ 2)
    (hgap_plus : R_B ^ 2 *
      sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀) ^ 2 <
      (sbsDistance r_B0 r_S0 ξ θ₀ + h / 2) ^ 2) :
    let φ : ℝ × ℝ → ℝ := fun p ↦ diskPlateLaw6 R_B p.1 p.2 h
    let d₀ := sbsDistance r_B0 r_S0 ξ θ₀
    let t₀ := ‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ
    let n₀ := sbsNormal r_B0 r_S0 ξ θ₀
    let c₀ := sbsCosAngle t₀ n₀
    let φ_d := fderiv ℝ φ (d₀, c₀) (1, 0)
    let φ_dd := fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) (d₀, c₀) (1, 0)
    let w_d := sbsWd (sbsDiskPlateReducedMixedDeriv R_B d₀ c₀ h) t₀ n₀
    HasDerivAt
      (fun ε : ℝ ↦ sbsVirtualWorkIntegrand_RF1 φ (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
        (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ε))
      (sbsTangentStiffnessIntegrand_RF1 φ_d φ_dd w_d r_B0 δu_B Δu_B r_S0 δu_S Δu_S ξ θ₀)
      (0 : ℝ) := by
  intro φ d₀ t₀ n₀ c₀ φ_d φ_dd w_d
  let ψ := diskPlateLaw6CosSq R_B h
  have hψ_smooth : ContDiffAt ℝ 2 ψ (d₀, c₀ ^ 2) :=
    (contDiffAt_diskPlateLaw6CosSq R_B h d₀ (c₀ ^ 2) hgap_minus hgap_plus).of_le (by simp)
  have hmain := hasDerivAt_sbsVirtualWorkIntegrand_RF1_cosSq (ψ := ψ) r_B0 δu_B Δu_B ξ horth hθ0
    hr_B0 hΔu_B ha hr_S0 hΔu_S hδu_S hθ hdet hd hψ_smooth
  -- `φ` agrees with `fun p ↦ ψ (p.1, p.2 ^ 2)` on a neighborhood of `(d₀, c₀)`.
  have hopen_p : ∀ᶠ p : ℝ × ℝ in 𝓝 (d₀, c₀),
      R_B ^ 2 * p.2 ^ 2 < (p.1 - h / 2) ^ 2 ∧ R_B ^ 2 * p.2 ^ 2 < (p.1 + h / 2) ^ 2 := by
    have hc1 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - h / 2) ^ 2 - R_B ^ 2 * p.2 ^ 2) (d₀, c₀) := by
      fun_prop
    have hc2 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 + h / 2) ^ 2 - R_B ^ 2 * p.2 ^ 2) (d₀, c₀) := by
      fun_prop
    filter_upwards [hc1.eventually (Ioi_mem_nhds (sub_pos.mpr hgap_minus)),
      hc2.eventually (Ioi_mem_nhds (sub_pos.mpr hgap_plus))] with p hp1 hp2
    exact ⟨sub_pos.mp hp1, sub_pos.mp hp2⟩
  have hφ_ev : φ =ᶠ[𝓝 (d₀, c₀)] fun p : ℝ × ℝ ↦ ψ (p.1, p.2 ^ 2) := by
    filter_upwards [hopen_p] with p ⟨hpm, hpp⟩
    exact (diskPlateLaw6CosSq_eq R_B h p.1 p.2 hpm hpp).symm
  have hfd_ev : (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) =ᶠ[𝓝 (d₀, c₀)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ ψ (q.1, q.2 ^ 2)) p (1, 0) :=
    hφ_ev.eventuallyEq_nhds.mono fun p hp ↦ by dsimp only; rw [hp.fderiv_eq]
  have hψ_open_q : ∀ᶠ p : ℝ × ℝ in 𝓝 (d₀, c₀), DifferentiableAt ℝ ψ (p.1, p.2 ^ 2) :=
    hopen_p.mono fun p ⟨hpm, hpp⟩ ↦
      (contDiffAt_diskPlateLaw6CosSq R_B h p.1 (p.2 ^ 2) hpm hpp).differentiableAt (by simp)
  have hfd_eq_ψd : (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) =ᶠ[𝓝 (d₀, c₀)]
      fun p : ℝ × ℝ ↦ fderiv ℝ ψ (p.1, p.2 ^ 2) (1, 0) := by
    filter_upwards [hfd_ev, hψ_open_q] with p hp hq
    rw [hp]
    change (fderiv ℝ (ψ ∘ fun q : ℝ × ℝ ↦ (q.1, q.2 ^ 2)) p) (1, 0) = _
    rw [(hq.hasFDerivAt.comp p (hasFDerivAt_pairCosSq p)).fderiv]; simp
  have hφd_eq : φ_d = fderiv ℝ ψ (d₀, c₀ ^ 2) (1, 0) := hfd_eq_ψd.self_of_nhds
  have hφdd_eq : φ_dd = fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ ψ q (1, 0)) (d₀, c₀ ^ 2) (1, 0) := by
    dsimp only [φ_dd]
    rw [hfd_eq_ψd.fderiv_eq]
    have hψd_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ ψ q (1, 0)) (d₀, c₀ ^ 2) := by
      have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) (d₀, c₀ ^ 2) :=
        hψ_smooth.fderiv_right (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt.comp (d₀, c₀ ^ 2)
        (hfd_c1.differentiableAt one_ne_zero)
    change (fderiv ℝ ((fun q : ℝ × ℝ ↦ fderiv ℝ ψ q (1, 0)) ∘
      fun q : ℝ × ℝ ↦ (q.1, q.2 ^ 2)) (d₀, c₀)) (1, 0) = _
    rw [(hψd_diff.hasFDerivAt.comp (d₀, c₀) (hasFDerivAt_pairCosSq (d₀, c₀))).fderiv]; simp
  have hwd_eq : w_d = sbsWd
      (2 * fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ ψ q (1, 0)) (d₀, c₀ ^ 2) (0, 1)) t₀ n₀ := by
    dsimp only [w_d, ψ]
    rw [diskPlateLaw6CosSq_mixed_eq R_B h d₀ c₀ hgap_minus hgap_plus]
  obtain ⟨hd_cont, hc_cont⟩ :=
    continuousAt_sbsDistance_and_cos r_B0 Δu_B ξ horth hθ0 hr_B0 hΔu_B ha hr_S0 hΔu_S hθ hdet hd
  have hp_tend : Tendsto
      (fun ε : ℝ ↦
        (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s) (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε),
          sbsCosAngle
            (‖deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • Δu_B s) ξ)
            (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
              (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))))
      (𝓝 (0 : ℝ)) (𝓝 (d₀, c₀)) := by
    have h0 : (sbsDistance (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
          (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0),
        sbsCosAngle
          (‖deriv (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s) ξ‖⁻¹ •
            deriv (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s) ξ)
          (sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
            (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0))) = (d₀, c₀) := by
      simp [hθ0, d₀, t₀, n₀, c₀]
    rw [← h0]; exact (hd_cont.prodMk hc_cont).tendsto
  have hint_ev :
      (fun ε : ℝ ↦
        sbsVirtualWorkIntegrand_RF1 φ
          (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
          (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦
        sbsVirtualWorkIntegrand_RF1 (fun p : ℝ × ℝ ↦ ψ (p.1, p.2 ^ 2))
          (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
          (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ε) := by
    filter_upwards [hp_tend.eventually hfd_ev] with ε hε
    simp only [sbsVirtualWorkIntegrand_RF1_def, hε]
  dsimp only at hmain
  rw [hφd_eq, hφdd_eq, hwd_eq]
  exact hmain.congr_of_eventuallyEq hint_ev

private lemma sbsDiskPlateReducedMixedDeriv_neg {R_B d c h : ℝ}
    (hR : 0 < R_B) (hh : 0 < h) (hd : h / 2 < d)
    (hgap_minus : R_B ^ 2 * c ^ 2 < (d - h / 2) ^ 2) :
    sbsDiskPlateReducedMixedDeriv R_B d c h < 0 := by
  have hm_pos : 0 < d - h / 2 := sub_pos.mpr hd
  have hp_pos : 0 < d + h / 2 := by linarith
  have hgap_plus : R_B ^ 2 * c ^ 2 < (d + h / 2) ^ 2 := by nlinarith
  have h1 : 0 < (d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2 := sub_pos.mpr hgap_minus
  have h2 : 0 < (d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2 := sub_pos.mpr hgap_plus
  rw [sbsDiskPlateReducedMixedDeriv_def]
  have hdiff_pos :
      (d + h / 2) * ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(7 : ℝ) / 2) <
        (d - h / 2) * ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(7 : ℝ) / 2) := by
    have hpow_lt :
        ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ ((7 : ℝ) / 2) * (d + h / 2) <
          ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ ((7 : ℝ) / 2) * (d - h / 2) := by
      have hsq_both :
          (((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ ((7 : ℝ) / 2) * (d + h / 2)) ^ 2 <
            (((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ ((7 : ℝ) / 2) * (d - h / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast h1.le, ← Real.rpow_mul_natCast h2.le]
        norm_num
        have hstep : ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d + h / 2) ^ 2 ≤
            ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d - h / 2) ^ 2 := by
          have hrc : 0 ≤ R_B ^ 2 * c ^ 2 := by positivity
          have hdh : 0 ≤ 2 * d * h := by nlinarith
          have hdiff :
              ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d - h / 2) ^ 2 -
                ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d + h / 2) ^ 2 =
              (R_B ^ 2 * c ^ 2) * (2 * d * h) := by ring
          linarith [mul_nonneg hrc hdh]
        have hstrict : ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 6 <
            ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 6 :=
          pow_lt_pow_left₀ (by nlinarith) h1.le (by decide)
        have hmul_pos : 0 < ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d + h / 2) ^ 2 := by positivity
        calc ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 7 * (d + h / 2) ^ 2
          _ = ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 6 *
                (((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d + h / 2) ^ 2) := by ring
          _ < ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 6 *
                (((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d + h / 2) ^ 2) :=
              mul_lt_mul_of_pos_right hstrict hmul_pos
          _ ≤ ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 6 *
                (((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d - h / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 7 * (d - h / 2) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_both
    rw [show -(7 : ℝ) / 2 = -((7 : ℝ) / 2) by ring, Real.rpow_neg h1.le, Real.rpow_neg h2.le,
      ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_lt_div_iff₀ (Real.rpow_pos_of_pos h2 _) (Real.rpow_pos_of_pos h1 _)]
    linarith
  have hcoef : 0 < 5 * π ^ 2 * R_B ^ 4 / 2 := by positivity
  nlinarith

/-- **Non-symmetry of the RF1 tangent stiffness operator.**
On a smooth tilted beam `r_B(ξ) = (ξ, 0, d + ξ)` above the flat shell `r_S(θ) = (θ₀, θ₁, 0)`
interacting via the analytical disk–infinite-plate law `diskPlateLaw6 R_B d c h` (for any
`0 < R_B`, `0 < h`, and non-contact separation `R_B / √2 + h / 2 < d`, where
`⟪t₀, n₀⟫ = 1 / √2 ∈ (0, 1)`), the smooth perturbations `δu_B(ξ) = e₃, δu_S = 0` and
`Δu_B(ξ) = ξ • e₃, Δu_S = 0` satisfy `sbsTangentStiffnessIntegrand_RF1 ... δ Δ ≠
sbsTangentStiffnessIntegrand_RF1 ... Δ δ` at `(ξ, θ) = (0, 0)`. -/
theorem sbsTangentStiffnessIntegrand_RF1_not_symm
    {R_B h d : ℝ} (hR : 0 < R_B) (hh : 0 < h) (hgap : R_B / √2 + h / 2 < d)
    (φ_d φ_dd : ℝ) :
    let r_B : ℝ → ℝ³ := fun ξ ↦ toLp 2 ![ξ, 0, d + ξ]
    let r_S : ℝ² → ℝ³ := flatPlaneParam
    let δu_B : ℝ → ℝ³ := fun _ ↦ EuclideanSpace.single 2 1
    let Δu_B : ℝ → ℝ³ := fun ξ ↦ ξ • (EuclideanSpace.single 2 1 : ℝ³)
    let δu_S : ℝ² → ℝ³ := fun _ ↦ 0
    let Δu_S : ℝ² → ℝ³ := fun _ ↦ 0
    let t₀ := ‖deriv r_B 0‖⁻¹ • deriv r_B 0
    let n₀ := sbsNormal r_B r_S 0 0
    let c₀ := sbsCosAngle t₀ n₀
    let w_d := sbsWd (sbsDiskPlateReducedMixedDeriv R_B (sbsDistance r_B r_S 0 0) c₀ h) t₀ n₀
    ContDiff ℝ (⊤ : ℕ∞) r_B ∧ ContDiff ℝ (⊤ : ℕ∞) r_S ∧
      IsClosestPointOrthogonal r_B r_S 0 0 ∧
      0 < |⟪t₀, n₀⟫| ∧ |⟪t₀, n₀⟫| < 1 ∧
      R_B ^ 2 * c₀ ^ 2 < (sbsDistance r_B r_S 0 0 - h / 2) ^ 2 ∧
      sbsTangentStiffnessIntegrand_RF1 φ_d φ_dd w_d r_B δu_B Δu_B r_S δu_S Δu_S 0 0 ≠
        sbsTangentStiffnessIntegrand_RF1 φ_d φ_dd w_d r_B Δu_B δu_B r_S Δu_S δu_S 0 0 := by
  intro r_B r_S δu_B Δu_B δu_S Δu_S t₀ n₀ c₀ w_d
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hd_pos : 0 < d := by
    have : 0 < R_B / √2 := div_pos hR (Real.sqrt_pos.mpr (by norm_num))
    linarith
  have hd_gt : h / 2 < d := by
    have : 0 < R_B / √2 := div_pos hR (Real.sqrt_pos.mpr (by norm_num))
    linarith
  have hrB_fun : r_B = fun ξ : ℝ ↦ d • e2 + ξ • (e0 + e2) := by
    funext ξ; ext k; fin_cases k <;> simp [r_B, e0, e2]
  have hrB_smooth : ContDiff ℝ (⊤ : ℕ∞) r_B := by
    rw [hrB_fun]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hrB_deriv : deriv r_B 0 = e0 + e2 := by
    have h1 : HasDerivAt r_B (e0 + e2) (0 : ℝ) := by
      rw [hrB_fun]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e0 + e2)).const_add (d • e2)
    exact h1.deriv
  have hrB_norm : ‖deriv r_B 0‖ = √2 := by
    rw [hrB_deriv]
    have hsq : ‖e0 + e2‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [e0, e2]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg (e0 + e2)), hsq]
  obtain ⟨hrS_smooth, hrS_t0, hrS_t1, _⟩ := flatPlane_deriv_data 0
  have hd_vec : sbsDistanceVec r_B r_S 0 0 = d • e2 := by
    ext k; fin_cases k <;> simp [sbsDistanceVec_apply, r_B, r_S, flatPlaneParam_def, e2]
  have hd_val : sbsDistance r_B r_S 0 0 = d := by
    rw [sbsDistance_def, hd_vec, norm_smul, Real.norm_of_nonneg hd_pos.le]; simp [e2]
  have hn_val : n₀ = e2 := by
    dsimp only [n₀]; rw [sbsNormal_def, hd_val, hd_vec, smul_smul, inv_mul_cancel₀ hd_pos.ne',
      one_smul]
  have horth : IsClosestPointOrthogonal r_B r_S 0 0 := by
    intro α; rw [hd_vec]
    fin_cases α
    · change ⟪d • e2, paramTangent flatPlaneParam 0 0⟫ = 0
      rw [hrS_t0, real_inner_smul_left]; simp [e2, EuclideanSpace.inner_single_left]
    · change ⟪d • e2, paramTangent flatPlaneParam 0 1⟫ = 0
      rw [hrS_t1, real_inner_smul_left]; simp [e2, EuclideanSpace.inner_single_left]
  have htn_val : ⟪t₀, n₀⟫ = (√2)⁻¹ := by
    dsimp only [t₀]
    rw [hrB_norm, hrB_deriv, hn_val, real_inner_smul_left, inner_add_left]
    simp [e0, e2, EuclideanSpace.inner_single_left]
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt1 : 1 < √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have htn_abs_pos : 0 < |⟪t₀, n₀⟫| := by
    rw [htn_val, abs_of_pos (inv_pos.mpr hsqrt2_pos)]; exact inv_pos.mpr hsqrt2_pos
  have htn_abs_lt1 : |⟪t₀, n₀⟫| < 1 := by
    rw [htn_val, abs_of_pos (inv_pos.mpr hsqrt2_pos)]
    exact inv_lt_one_of_one_lt₀ hsqrt2_gt1
  have hc_sq : c₀ ^ 2 = 1 / 2 := by
    dsimp only [c₀]
    rw [sbsCosAngle_def, htn_val, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (2 : ℝ)⁻¹)]
    norm_num
  have hgap_sq : R_B ^ 2 * c₀ ^ 2 < (sbsDistance r_B r_S 0 0 - h / 2) ^ 2 := by
    rw [hd_val, hc_sq]
    have h1 : R_B / √2 < d - h / 2 := by linarith
    have h2 : (R_B / √2) ^ 2 < (d - h / 2) ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_pos (div_pos hR hsqrt2_pos), abs_of_pos (sub_pos.mpr hd_gt)]
        exact h1)
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
    linarith
  have hwd_pos : 0 < w_d := by
    dsimp only [w_d]
    rw [sbsWd_apply, htn_val]
    have hmix_neg : sbsDiskPlateReducedMixedDeriv R_B (sbsDistance r_B r_S 0 0) c₀ h < 0 := by
      rw [hd_val]
      exact sbsDiskPlateReducedMixedDeriv_neg hR hh hd_gt (by rwa [hd_val] at hgap_sq)
    have hinv_pos : 0 < (√2)⁻¹ := inv_pos.mpr hsqrt2_pos
    nlinarith
  have hΔB_deriv : deriv Δu_B 0 = e2 := by
    have h1 : HasDerivAt Δu_B e2 (0 : ℝ) := by
      simpa [Δu_B, e2] using (hasDerivAt_id (0 : ℝ)).smul_const e2
    exact h1.deriv
  have hδB_deriv : deriv δu_B 0 = 0 := deriv_const 0 _
  have hδS_tang : ∀ α : Fin 2, paramTangent δu_S 0 α = 0 := fun α ↦ by
    rw [paramTangent_def, (hasFDerivAt_const (0 : ℝ³) (0 : ℝ²)).fderiv]; simp
  have hΔS_tang : ∀ α : Fin 2, paramTangent Δu_S 0 α = 0 := fun α ↦ by
    rw [paramTangent_def, (hasFDerivAt_const (0 : ℝ³) (0 : ℝ²)).fderiv]; simp
  have hfwd :
      sbsTangentStiffnessIntegrand_RF1 φ_d φ_dd w_d r_B δu_B Δu_B r_S δu_S Δu_S 0 0 =
        (w_d / √2) * (1 / 2) := by
    rw [sbsTangentStiffnessIntegrand_RF1_def, sbsTangentStiffnessIntegrand_RF2_eq,
      sbsCosTangentIntegrand_RF1_def]
    have hΔ0 : Δu_B 0 = 0 := by simp [Δu_B]
    have hδ0 : δu_B 0 = e2 := rfl
    have hδS0 : δu_S 0 = 0 := rfl
    have hΔS0 : Δu_S 0 = 0 := rfl
    simp only [hΔ0, hδ0, hδS0, hΔS0, hΔB_deriv, hδS_tang, hΔS_tang, sub_zero, map_zero,
      Finset.sum_const_zero, add_zero, zero_add, inner_zero_left, inner_zero_right]
    rw [sbsRF1_barK12_apply]
    change ⟪e2, (w_d / ‖deriv r_B 0‖) • (⟪n₀, e2⟫ • n₀ - ⟪t₀, n₀⟫ • (⟪t₀, e2⟫ • n₀))⟫ = _
    have hte2 : ⟪t₀, e2⟫ = (√2)⁻¹ := by simpa [hn_val] using htn_val
    rw [hrB_norm, htn_val, hn_val]
    have he22 : ⟪e2, e2⟫ = 1 := by simp [e2]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, he22, hte2]
    have hsq2 : (√2)⁻¹ * ((√2)⁻¹ * 1) = 1 / 2 := by
      rw [mul_one, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [hsq2]; ring
  have hrev :
      sbsTangentStiffnessIntegrand_RF1 φ_d φ_dd w_d r_B Δu_B δu_B r_S Δu_S δu_S 0 0 = 0 := by
    rw [sbsTangentStiffnessIntegrand_RF1_def, sbsTangentStiffnessIntegrand_RF2_eq,
      sbsCosTangentIntegrand_RF1_def]
    have hΔ0 : Δu_B 0 = 0 := by simp [Δu_B]
    have hδS0 : δu_S 0 = 0 := rfl
    have hΔS0 : Δu_S 0 = 0 := rfl
    simp [hΔ0, hδS0, hΔS0, hδS_tang, hΔS_tang]
  refine ⟨hrB_smooth, hrS_smooth, horth, htn_abs_pos, htn_abs_lt1, hgap_sq, ?_⟩
  rw [hfwd, hrev]
  exact ne_of_gt (mul_pos (div_pos hwd_pos hsqrt2_pos) (by norm_num))

end RF1Linearization

end Papers.arxiv_2602_24076
end
