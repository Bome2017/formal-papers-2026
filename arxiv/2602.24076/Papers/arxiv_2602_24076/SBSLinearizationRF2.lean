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

public import Papers.arxiv_2602_24076.BernoulliEulerBeam
public import Papers.arxiv_2602_24076.SBSVariation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Consistent Linearization of the RF2 Surrogate Beam-Shell Formulation

This module formalizes Appendix D of Borković, Gfrerer, and Sauer (`arXiv:2602.24076v1`) on
smooth space curves `ℝ → EuclideanSpace ℝ (Fin 3)` and shell midsurface parametrizations
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`, proved under standard Lean axioms.
Consistent linearization of the RF1 formulation (Appendix E) is formalized in
`Papers.arxiv_2602_24076.SBSLinearizationRF1`.

## Main declarations

* `Papers.arxiv_2602_24076.hasDerivAt_sbsForce_RF2` and
  `Papers.arxiv_2602_24076.hasDerivAt_deltaShellDisp_comp_closestPoint`: consistent linear
  increment of the RF2 interaction force `\Delta \bm{f}` and chain-rule increment
  `\Delta(\delta \hat{\bm{u}}_{\mathrm{S}}) = \sum_\alpha \Delta\hat{\theta}^\alpha
  \delta\hat{\bm{u}}_{\mathrm{S},\alpha}` of the virtual shell displacement evaluated at the
  moving closest point.
* `Papers.arxiv_2602_24076.sbsRF2_k11`, `Papers.arxiv_2602_24076.sbsRF2_k12`,
  `Papers.arxiv_2602_24076.sbsRF2_k13`, `Papers.arxiv_2602_24076.sbsRF2_k21`,
  `Papers.arxiv_2602_24076.sbsRF2_k22`, `Papers.arxiv_2602_24076.sbsRF2_k23`,
  `Papers.arxiv_2602_24076.sbsRF2_k31`, `Papers.arxiv_2602_24076.sbsRF2_k32`,
  `Papers.arxiv_2602_24076.sbsRF2_k33`, `Papers.arxiv_2602_24076.sbsRF2_k33_printed`,
  `Papers.arxiv_2602_24076.sbsTangentStiffnessIntegrand_RF2`, and
  `Papers.arxiv_2602_24076.sbsTangentStiffness_RF2`: explicit `3 × 3` block tangent operators
  for the RF2 formulation, pointwise and integrated RF2 tangent stiffness bilinear forms, exact
  consistent linearization (`hasDerivAt_sbsVirtualWorkIntegrand_RF2`), full `(δ, Δ)` symmetry
  (`sbsTangentStiffnessIntegrand_RF2_symm`, `sbsTangentStiffness_RF2_symm`), and the Appendix D
  `k_{33}` counterexample (`erratum_sbsRF2_k33_missing_phi_d`).

## Source correspondence

* `beamshell03.tex`, Appendix D (`4410-4532`): linear increments of `\bm{f}`,
  `\delta\hat{\bm{u}}_{\mathrm{S}}`, and
  RF2 virtual work; explicit `3 × 3` tangent blocks `\bm{k}_{ij}`; symmetry of
  `\bm{K}_{\mathrm{T}}^{\mathrm{RF2}}`.

## Formalization Notes

* `beamshell03.tex`, Appendix D (`4518`, `arXiv:2602.24076v1`): the
  displayed definition of the `(3, 3)` tangent block prints
  `\bm{k}_{33} := -d(\hat{\bm{n}} \otimes \hat{\bm{n}}) \hat{C}^{\alpha\beta}`, omitting
  the factor `\phi_{,d}` that is present in the preceding derivation on line `4494`
  (`+\phi_{,d} (\hat{\bm{n}} \otimes \hat{\bm{d}}) \hat{C}^{\alpha\beta}` before negating
  `\Delta(\bm{f} \cdot \delta\hat{\bm{u}}_{\mathrm{S}})` on line `4527`). The consistent
  block is `\bm{k}_{33} := -\phi_{,d} d \hat{C}^{\alpha\beta} (\hat{\bm{n}} \otimes
  \hat{\bm{n}})`. Verified on a smooth flat shell and parallel horizontal beam interacting via
  `diskPlateLaw6` (`erratum_sbsRF2_k33_missing_phi_d`).
-/

public section

open Filter Function MeasureTheory Matrix ParametricSurface Real Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2602_24076

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Appendix D: RF2 interaction force increment, tangent blocks, and symmetry -/

section RF2Linearization

/-- **Consistent linear increment of the RF2 interaction force.** Differentiating
`ε ↦ sbsForce (deriv φ_RF2 (sbsDistance (r_B ε) (r_S ε) ξ (θcp ε)))
(sbsNormal (r_B ε) (r_S ε) ξ (θcp ε))` at `ε = 0` along a closest-point path `θcp` yields
`φ_dd * Δd • n₀ + φ_d • Δn₀`. -/
theorem hasDerivAt_sbsForce_RF2
    {φ_RF2 : ℝ → ℝ} {φ_dd : ℝ}
    (r_B0 Δu_B : ℝ → ℝ³) {r_S0 Δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
      (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hΔu_S : ContDiffAt ℝ 1 Δu_S θ₀)
    (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (hφ_d : HasDerivAt (deriv φ_RF2) φ_dd (sbsDistance r_B0 r_S0 ξ θ₀)) :
    let d₀ := sbsDistance r_B0 r_S0 ξ θ₀
    let n₀ := sbsNormal r_B0 r_S0 ξ θ₀
    let φ_d := deriv φ_RF2 d₀
    let Δn₀ := (1 / d₀) •
        ((Δu_B ξ - Δu_S θ₀) -
          (∑ α : Fin 2, ⟪Δu_B ξ - Δu_S θ₀, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α⟫ •
            paramTangent r_S0 θ₀ α) -
          ⟪n₀, Δu_B ξ - Δu_S θ₀⟫ • n₀) -
      ∑ β : Fin 2, ⟪n₀, paramTangent Δu_S θ₀ β⟫ • sbsShiftedContravariant r_B0 r_S0 ξ θ₀ β
    HasDerivAt
      (fun ε : ℝ ↦
        sbsForce
          (deriv φ_RF2 (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s)
            (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)))
          (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
            (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)))
      ((φ_dd * ⟪n₀, Δu_B ξ - Δu_S θ₀⟫) • n₀ + φ_d • Δn₀) (0 : ℝ) := by
  intro d₀ n₀ φ_d Δn₀
  have horth0 : IsClosestPointOrthogonal r_B0 r_S0 ξ θ₀ := by simpa [hθ0] using horth.self_of_nhds
  have hd_deriv := hasDerivAt_sbsDistance r_B0 Δu_B ξ (hr_S0.differentiableAt (by norm_num))
    (hΔu_S.differentiableAt one_ne_zero).continuousAt hθ hθ0 hd horth0
  have hn_deriv := hasDerivAt_sbsNormal r_B0 Δu_B ξ horth hθ0 hr_S0 hΔu_S hθ hdet hd
  have hd0 : sbsDistance (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0) = d₀ := by
    simp [hθ0, d₀]
  have hφ_comp : HasDerivAt
      (fun ε : ℝ ↦ deriv φ_RF2 (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s)
        (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)))
      (φ_dd * ⟪n₀, Δu_B ξ - Δu_S θ₀⟫) (0 : ℝ) := by
    have hcomp := hφ_d.comp_of_eq (0 : ℝ) hd_deriv hd0.symm
    exact hcomp.congr_deriv rfl
  have hsmul := hφ_comp.smul hn_deriv
  have heq : (fun ε : ℝ ↦
      sbsForce
        (deriv φ_RF2 (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s)
          (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)))
        (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
          (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))) =
      fun ε : ℝ ↦
        deriv φ_RF2 (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s)
          (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)) •
        sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
          (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε) := by
    funext ε; exact sbsForce_apply _ _
  rw [heq]
  refine hsmul.congr_deriv ?_
  have hn0 : sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0) = n₀ := by
    simp [hθ0, n₀]
  rw [hd0, hn0]
  exact add_comm _ _

/-- **Chain-rule increment of virtual shell displacement at the moving closest point.**
Differentiating `ε ↦ δu_S (θcp ε)` at `ε = 0` yields `∑ α, Δθ α • paramTangent δu_S θ₀ α`. -/
theorem hasDerivAt_deltaShellDisp_comp_closestPoint
    {δu_S : ℝ² → ℝ³} {θcp : ℝ → ℝ²} {θ₀ Δθ : ℝ²}
    (hδu_S : DifferentiableAt ℝ δu_S θ₀) (hθ0 : θcp 0 = θ₀) (hθ : HasDerivAt θcp Δθ (0 : ℝ)) :
    HasDerivAt (fun ε : ℝ ↦ δu_S (θcp ε))
      (∑ α : Fin 2, Δθ α • paramTangent δu_S θ₀ α) (0 : ℝ) := by
  have hc := hδu_S.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hθ hθ0.symm
  rwa [fderiv_eq_sum_paramTangent] at hc

/-- RF2 tangent stiffness `(1, 1)` operator block:
`k_{11} = φ_{,dd} (n₀ ⊗ n₀) + (φ_{,d} / d) (I - ∑ α g_α ⊗ \bar{g}^α - n₀ ⊗ n₀)`. -/
def sbsRF2_k11 (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  let d := sbsDistance r_B r_S ξ θ
  let n₀ := sbsNormal r_B r_S ξ θ
  φ_dd • beamOuterProd n₀ n₀ +
    (φ_d / d) • (ContinuousLinearMap.id ℝ ℝ³ -
      (∑ α : Fin 2, beamOuterProd (paramTangent r_S θ α) (sbsShiftedContravariant r_B r_S ξ θ α)) -
      beamOuterProd n₀ n₀)

theorem sbsRF2_k11_def (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ =
      φ_dd • beamOuterProd (sbsNormal r_B r_S ξ θ) (sbsNormal r_B r_S ξ θ) +
        (φ_d / sbsDistance r_B r_S ξ θ) • (ContinuousLinearMap.id ℝ ℝ³ -
          (∑ α : Fin 2,
            beamOuterProd (paramTangent r_S θ α) (sbsShiftedContravariant r_B r_S ξ θ α)) -
          beamOuterProd (sbsNormal r_B r_S ξ θ) (sbsNormal r_B r_S ξ θ)) := by rfl

@[simp, grind =]
theorem sbsRF2_k11_apply (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (v : ℝ³) :
    sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ v =
      φ_dd • (⟪sbsNormal r_B r_S ξ θ, v⟫ • sbsNormal r_B r_S ξ θ) +
        (φ_d / sbsDistance r_B r_S ξ θ) •
          (v - (∑ α : Fin 2,
              ⟪sbsShiftedContravariant r_B r_S ξ θ α, v⟫ • paramTangent r_S θ α) -
            ⟪sbsNormal r_B r_S ξ θ, v⟫ • sbsNormal r_B r_S ξ θ) := by
  rw [sbsRF2_k11_def]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, sum_apply,
    beamOuterProd_apply]

/-- RF2 tangent stiffness `(1, 2)` operator block `k_{12} = -k_{11}`. -/
def sbsRF2_k12 (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  -sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ

theorem sbsRF2_k12_def (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsRF2_k12 φ_d φ_dd r_B r_S ξ θ = -sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ := by rfl

@[simp, grind =]
theorem sbsRF2_k12_apply (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (v : ℝ³) :
    sbsRF2_k12 φ_d φ_dd r_B r_S ξ θ v = -(sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ v) := by rfl

/-- RF2 tangent stiffness `(1, 3)` operator block `k_{13}^β = -φ_{,d} (\bar{g}^β ⊗ n₀)`. -/
def sbsRF2_k13 (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    ℝ³ →L[ℝ] ℝ³ :=
  (-φ_d) • beamOuterProd (sbsShiftedContravariant r_B r_S ξ θ β) (sbsNormal r_B r_S ξ θ)

theorem sbsRF2_k13_def (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    sbsRF2_k13 φ_d r_B r_S ξ θ β =
      (-φ_d) • beamOuterProd (sbsShiftedContravariant r_B r_S ξ θ β) (sbsNormal r_B r_S ξ θ) := by
  rfl

@[simp, grind =]
theorem sbsRF2_k13_apply (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (β : Fin 2) (v : ℝ³) :
    sbsRF2_k13 φ_d r_B r_S ξ θ β v =
      (-φ_d) • (⟪sbsNormal r_B r_S ξ θ, v⟫ • sbsShiftedContravariant r_B r_S ξ θ β) := by rfl

/-- RF2 tangent stiffness `(2, 1)` operator block `k_{21} = -k_{11}`. -/
def sbsRF2_k21 (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  -sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ

theorem sbsRF2_k21_def (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsRF2_k21 φ_d φ_dd r_B r_S ξ θ = -sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ := by rfl

@[simp, grind =]
theorem sbsRF2_k21_apply (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (v : ℝ³) :
    sbsRF2_k21 φ_d φ_dd r_B r_S ξ θ v = -(sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ v) := by rfl

/-- RF2 tangent stiffness `(2, 2)` operator block `k_{22} = k_{11}`. -/
def sbsRF2_k22 (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ →L[ℝ] ℝ³ :=
  sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ

theorem sbsRF2_k22_def (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsRF2_k22 φ_d φ_dd r_B r_S ξ θ = sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ := by rfl

@[simp, grind =]
theorem sbsRF2_k22_apply (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (v : ℝ³) :
    sbsRF2_k22 φ_d φ_dd r_B r_S ξ θ v = sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ v := by rfl

/-- RF2 tangent stiffness `(2, 3)` operator block `k_{23}^β = -k_{13}^β`. -/
def sbsRF2_k23 (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    ℝ³ →L[ℝ] ℝ³ :=
  -sbsRF2_k13 φ_d r_B r_S ξ θ β

theorem sbsRF2_k23_def (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    sbsRF2_k23 φ_d r_B r_S ξ θ β = -sbsRF2_k13 φ_d r_B r_S ξ θ β := by rfl

@[simp, grind =]
theorem sbsRF2_k23_apply (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (β : Fin 2) (v : ℝ³) :
    sbsRF2_k23 φ_d r_B r_S ξ θ β v = -(sbsRF2_k13 φ_d r_B r_S ξ θ β v) := by rfl

/-- RF2 tangent stiffness `(3, 1)` operator block `k_{31}^α = -φ_{,d} (n₀ ⊗ \bar{g}^α)`. -/
def sbsRF2_k31 (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (α : Fin 2) :
    ℝ³ →L[ℝ] ℝ³ :=
  (-φ_d) • beamOuterProd (sbsNormal r_B r_S ξ θ) (sbsShiftedContravariant r_B r_S ξ θ α)

theorem sbsRF2_k31_def (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (α : Fin 2) :
    sbsRF2_k31 φ_d r_B r_S ξ θ α =
      (-φ_d) • beamOuterProd (sbsNormal r_B r_S ξ θ) (sbsShiftedContravariant r_B r_S ξ θ α) := by
  rfl

@[simp, grind =]
theorem sbsRF2_k31_apply (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (α : Fin 2) (v : ℝ³) :
    sbsRF2_k31 φ_d r_B r_S ξ θ α v =
      (-φ_d) • (⟪sbsShiftedContravariant r_B r_S ξ θ α, v⟫ • sbsNormal r_B r_S ξ θ) := by rfl

/-- RF2 tangent stiffness `(3, 2)` operator block `k_{32}^α = -k_{31}^α`. -/
def sbsRF2_k32 (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (α : Fin 2) :
    ℝ³ →L[ℝ] ℝ³ :=
  -sbsRF2_k31 φ_d r_B r_S ξ θ α

theorem sbsRF2_k32_def (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (α : Fin 2) :
    sbsRF2_k32 φ_d r_B r_S ξ θ α = -sbsRF2_k31 φ_d r_B r_S ξ θ α := by rfl

@[simp, grind =]
theorem sbsRF2_k32_apply (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (α : Fin 2) (v : ℝ³) :
    sbsRF2_k32 φ_d r_B r_S ξ θ α v = -(sbsRF2_k31 φ_d r_B r_S ξ θ α v) := by rfl

/-- Consistent RF2 tangent stiffness `(3, 3)` operator block
`k_{33}^{αβ} = (-φ_{,d} * d * \hat{C}^{αβ}) (n₀ ⊗ n₀)`. -/
def sbsRF2_k33 (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (α β : Fin 2) :
    ℝ³ →L[ℝ] ℝ³ :=
  (-φ_d * sbsDistance r_B r_S ξ θ * sbsInvShiftTensor r_B r_S ξ θ α β) •
    beamOuterProd (sbsNormal r_B r_S ξ θ) (sbsNormal r_B r_S ξ θ)

theorem sbsRF2_k33_def (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (α β : Fin 2) :
    sbsRF2_k33 φ_d r_B r_S ξ θ α β =
      (-φ_d * sbsDistance r_B r_S ξ θ * sbsInvShiftTensor r_B r_S ξ θ α β) •
        beamOuterProd (sbsNormal r_B r_S ξ θ) (sbsNormal r_B r_S ξ θ) := by rfl

@[simp, grind =]
theorem sbsRF2_k33_apply (φ_d : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (α β : Fin 2) (v : ℝ³) :
    sbsRF2_k33 φ_d r_B r_S ξ θ α β v =
      (-φ_d * sbsDistance r_B r_S ξ θ * sbsInvShiftTensor r_B r_S ξ θ α β) •
        (⟪sbsNormal r_B r_S ξ θ, v⟫ • sbsNormal r_B r_S ξ θ) := by rfl

/-- Printed variant of the RF2 `(3, 3)` block omitting the `φ_{,d}` factor:
`(-d * \hat{C}^{αβ}) (n₀ ⊗ n₀)`. Used to state and refute the printed block discrepancy. -/
def sbsRF2_k33_printed (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (α β : Fin 2) :
    ℝ³ →L[ℝ] ℝ³ :=
  (-sbsDistance r_B r_S ξ θ * sbsInvShiftTensor r_B r_S ξ θ α β) •
    beamOuterProd (sbsNormal r_B r_S ξ θ) (sbsNormal r_B r_S ξ θ)

theorem sbsRF2_k33_printed_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (α β : Fin 2) :
    sbsRF2_k33_printed r_B r_S ξ θ α β =
      (-sbsDistance r_B r_S ξ θ * sbsInvShiftTensor r_B r_S ξ θ α β) •
        beamOuterProd (sbsNormal r_B r_S ξ θ) (sbsNormal r_B r_S ξ θ) := by rfl

@[simp, grind =]
theorem sbsRF2_k33_printed_apply (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (α β : Fin 2) (v : ℝ³) :
    sbsRF2_k33_printed r_B r_S ξ θ α β v =
      (-sbsDistance r_B r_S ξ θ * sbsInvShiftTensor r_B r_S ξ θ α β) •
        (⟪sbsNormal r_B r_S ξ θ, v⟫ • sbsNormal r_B r_S ξ θ) := by rfl

/-- Pointwise RF2 tangent stiffness bilinear form `δu_α · K_T^{RF2} · Δu_β` assembling all
nine blocks `sbsRF2_k11` through `sbsRF2_k33` on `(δu_B ξ, δu_S θ, paramTangent δu_S θ)` and
`(Δu_B ξ, Δu_S θ, paramTangent Δu_S θ)`. -/
def sbsTangentStiffnessIntegrand_RF2 (φ_d φ_dd : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ :=
  ⟪δu_B ξ,
      sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ (Δu_B ξ) +
      sbsRF2_k12 φ_d φ_dd r_B r_S ξ θ (Δu_S θ) +
      ∑ β : Fin 2, sbsRF2_k13 φ_d r_B r_S ξ θ β (paramTangent Δu_S θ β)⟫ +
  ⟪δu_S θ,
      sbsRF2_k21 φ_d φ_dd r_B r_S ξ θ (Δu_B ξ) +
      sbsRF2_k22 φ_d φ_dd r_B r_S ξ θ (Δu_S θ) +
      ∑ β : Fin 2, sbsRF2_k23 φ_d r_B r_S ξ θ β (paramTangent Δu_S θ β)⟫ +
  ∑ α : Fin 2, ⟪paramTangent δu_S θ α,
      sbsRF2_k31 φ_d r_B r_S ξ θ α (Δu_B ξ) +
      sbsRF2_k32 φ_d r_B r_S ξ θ α (Δu_S θ) +
      ∑ β : Fin 2, sbsRF2_k33 φ_d r_B r_S ξ θ α β (paramTangent Δu_S θ β)⟫

theorem sbsTangentStiffnessIntegrand_RF2_def (φ_d φ_dd : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B δu_B Δu_B r_S δu_S Δu_S ξ θ =
      ⟪δu_B ξ,
          sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ (Δu_B ξ) +
          sbsRF2_k12 φ_d φ_dd r_B r_S ξ θ (Δu_S θ) +
          ∑ β : Fin 2, sbsRF2_k13 φ_d r_B r_S ξ θ β (paramTangent Δu_S θ β)⟫ +
      ⟪δu_S θ,
          sbsRF2_k21 φ_d φ_dd r_B r_S ξ θ (Δu_B ξ) +
          sbsRF2_k22 φ_d φ_dd r_B r_S ξ θ (Δu_S θ) +
          ∑ β : Fin 2, sbsRF2_k23 φ_d r_B r_S ξ θ β (paramTangent Δu_S θ β)⟫ +
      ∑ α : Fin 2, ⟪paramTangent δu_S θ α,
          sbsRF2_k31 φ_d r_B r_S ξ θ α (Δu_B ξ) +
          sbsRF2_k32 φ_d r_B r_S ξ θ α (Δu_S θ) +
          ∑ β : Fin 2, sbsRF2_k33 φ_d r_B r_S ξ θ α β (paramTangent Δu_S θ β)⟫ := by rfl

/-- Compact bilinear expansion of `sbsTangentStiffnessIntegrand_RF2` in terms of
`δu_B ξ - δu_S θ`, `Δu_B ξ - Δu_S θ`, and the shell tangent derivatives. -/
theorem sbsTangentStiffnessIntegrand_RF2_eq (φ_d φ_dd : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B δu_B Δu_B r_S δu_S Δu_S ξ θ =
      ⟪δu_B ξ - δu_S θ,
          sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ (Δu_B ξ - Δu_S θ) +
          ∑ β : Fin 2, sbsRF2_k13 φ_d r_B r_S ξ θ β (paramTangent Δu_S θ β)⟫ +
      ∑ α : Fin 2, ⟪paramTangent δu_S θ α,
          sbsRF2_k31 φ_d r_B r_S ξ θ α (Δu_B ξ - Δu_S θ) +
          ∑ β : Fin 2, sbsRF2_k33 φ_d r_B r_S ξ θ α β (paramTangent Δu_S θ β)⟫ := by
  rw [sbsTangentStiffnessIntegrand_RF2_def]
  have h12 : sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ (Δu_B ξ) +
      sbsRF2_k12 φ_d φ_dd r_B r_S ξ θ (Δu_S θ) =
      sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ (Δu_B ξ - Δu_S θ) := by
    rw [sbsRF2_k12_apply, map_sub, sub_eq_add_neg]
  have h2122 : sbsRF2_k21 φ_d φ_dd r_B r_S ξ θ (Δu_B ξ) +
      sbsRF2_k22 φ_d φ_dd r_B r_S ξ θ (Δu_S θ) +
      ∑ β : Fin 2, sbsRF2_k23 φ_d r_B r_S ξ θ β (paramTangent Δu_S θ β) =
      -(sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ (Δu_B ξ - Δu_S θ) +
        ∑ β : Fin 2, sbsRF2_k13 φ_d r_B r_S ξ θ β (paramTangent Δu_S θ β)) := by
    simp only [sbsRF2_k21_apply, sbsRF2_k22_apply, sbsRF2_k23_apply, Finset.sum_neg_distrib,
      map_sub]
    abel
  have h3 : ∀ α : Fin 2,
      sbsRF2_k31 φ_d r_B r_S ξ θ α (Δu_B ξ) + sbsRF2_k32 φ_d r_B r_S ξ θ α (Δu_S θ) =
        sbsRF2_k31 φ_d r_B r_S ξ θ α (Δu_B ξ - Δu_S θ) := fun α ↦ by
    rw [sbsRF2_k32_apply, map_sub, sub_eq_add_neg]
  rw [h12, h2122, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
  simp_rw [h3]

/-- Integrated RF2 tangent stiffness bilinear form over the reference beam domain `L_B ⊆ ℝ`,
weighted by the beam arc-length Jacobian `‖deriv R_B ξ‖`. -/
def sbsTangentStiffness_RF2 (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ_RF2 : ℝ → ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  ∫ ξ in L_B,
    sbsTangentStiffnessIntegrand_RF2
      (deriv φ_RF2 (sbsDistance r_B r_S ξ (θ_cp ξ)))
      (deriv (deriv φ_RF2) (sbsDistance r_B r_S ξ (θ_cp ξ)))
      r_B δu_B Δu_B r_S δu_S Δu_S ξ (θ_cp ξ) * ‖deriv R_B ξ‖

theorem sbsTangentStiffness_RF2_def (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ_RF2 : ℝ → ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (r_S δu_S Δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    sbsTangentStiffness_RF2 L_B R_B φ_RF2 r_B δu_B Δu_B r_S δu_S Δu_S θ_cp =
      ∫ ξ in L_B,
        sbsTangentStiffnessIntegrand_RF2
          (deriv φ_RF2 (sbsDistance r_B r_S ξ (θ_cp ξ)))
          (deriv (deriv φ_RF2) (sbsDistance r_B r_S ξ (θ_cp ξ)))
          r_B δu_B Δu_B r_S δu_S Δu_S ξ (θ_cp ξ) * ‖deriv R_B ξ‖ := by rfl

/-- Algebraic assembly of `sbsTangentStiffnessIntegrand_RF2` from the force and closest-point
increments. -/
theorem sbsTangentStiffnessIntegrand_RF2_of_force_deriv
    (φ_d φ_dd : ℝ) (r_B0 δu_B Δu_B : ℝ → ℝ³) {r_S0 δu_S Δu_S : ℝ² → ℝ³} (ξ : ℝ) {θ₀ Δθ : ℝ²}
    (hΔθ : ∀ α : Fin 2, Δθ α =
      ⟪Δu_B ξ - Δu_S θ₀, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α⟫ +
        ∑ β : Fin 2, sbsInvShiftTensor r_B0 r_S0 ξ θ₀ β α *
          ⟪sbsDistanceVec r_B0 r_S0 ξ θ₀, paramTangent Δu_S θ₀ β⟫)
    (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) :
    let d₀ := sbsDistance r_B0 r_S0 ξ θ₀
    let n₀ := sbsNormal r_B0 r_S0 ξ θ₀
    let Δn₀ := (1 / d₀) •
        ((Δu_B ξ - Δu_S θ₀) -
          (∑ α : Fin 2, ⟪Δu_B ξ - Δu_S θ₀, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α⟫ •
            paramTangent r_S0 θ₀ α) -
          ⟪n₀, Δu_B ξ - Δu_S θ₀⟫ • n₀) -
      ∑ β : Fin 2, ⟪n₀, paramTangent Δu_S θ₀ β⟫ • sbsShiftedContravariant r_B0 r_S0 ξ θ₀ β
    ⟪sbsForce φ_d n₀, -(∑ α : Fin 2, Δθ α • paramTangent δu_S θ₀ α)⟫ +
      ⟪(φ_dd * ⟪n₀, Δu_B ξ - Δu_S θ₀⟫) • n₀ + φ_d • Δn₀, δu_B ξ - δu_S θ₀⟫ =
      sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B0 δu_B Δu_B r_S0 δu_S Δu_S ξ θ₀ := by
  intro d₀ n₀ Δn₀
  rw [sbsTangentStiffnessIntegrand_RF2_eq]
  have hforce : (φ_dd * ⟪n₀, Δu_B ξ - Δu_S θ₀⟫) • n₀ + φ_d • Δn₀ =
      sbsRF2_k11 φ_d φ_dd r_B0 r_S0 ξ θ₀ (Δu_B ξ - Δu_S θ₀) +
        ∑ β : Fin 2, sbsRF2_k13 φ_d r_B0 r_S0 ξ θ₀ β (paramTangent Δu_S θ₀ β) := by
    have hsum_comm : (∑ α : Fin 2,
        ⟪Δu_B ξ - Δu_S θ₀, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α⟫ •
          paramTangent r_S0 θ₀ α) =
        ∑ α : Fin 2,
          ⟪sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α, Δu_B ξ - Δu_S θ₀⟫ •
            paramTangent r_S0 θ₀ α :=
      Finset.sum_congr rfl fun α _ ↦ by rw [real_inner_comm]
    dsimp only [Δn₀, d₀, n₀]
    rw [hsum_comm, sbsRF2_k11_apply]
    ext k
    simp [sbsRF2_k13_apply, Fin.sum_univ_two, div_eq_mul_inv]
    ring
  have hpart1 : ⟪(φ_dd * ⟪n₀, Δu_B ξ - Δu_S θ₀⟫) • n₀ + φ_d • Δn₀, δu_B ξ - δu_S θ₀⟫ =
      ⟪δu_B ξ - δu_S θ₀,
        sbsRF2_k11 φ_d φ_dd r_B0 r_S0 ξ θ₀ (Δu_B ξ - Δu_S θ₀) +
          ∑ β : Fin 2, sbsRF2_k13 φ_d r_B0 r_S0 ξ θ₀ β (paramTangent Δu_S θ₀ β)⟫ := by
    rw [real_inner_comm, hforce]
  have hsym := sbsInvShiftTensor_isSymm (r_B := r_B0) (ξ := ξ) hr_S0
  have hd_inner : ∀ β : Fin 2,
      ⟪sbsDistanceVec r_B0 r_S0 ξ θ₀, paramTangent Δu_S θ₀ β⟫ =
        d₀ * ⟪n₀, paramTangent Δu_S θ₀ β⟫ := fun β ↦ by
    dsimp only [d₀, n₀]
    conv_lhs => rw [← sbsDistance_smul_sbsNormal r_B0 r_S0 ξ θ₀, real_inner_smul_left]
  have hpart2 : ⟪sbsForce φ_d n₀, -(∑ α : Fin 2, Δθ α • paramTangent δu_S θ₀ α)⟫ =
      ∑ α : Fin 2, ⟪paramTangent δu_S θ₀ α,
        sbsRF2_k31 φ_d r_B0 r_S0 ξ θ₀ α (Δu_B ξ - Δu_S θ₀) +
          ∑ β : Fin 2, sbsRF2_k33 φ_d r_B0 r_S0 ξ θ₀ α β (paramTangent Δu_S θ₀ β)⟫ := by
    rw [sbsForce_apply, inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [inner_add_right, inner_sum, sbsRF2_k31_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm (paramTangent δu_S θ₀ α) n₀,
      hΔθ α, add_mul, mul_add, neg_add]
    congr 1
    · rw [real_inner_comm (sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α)]; ring
    · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [sbsRF2_k33_apply, real_inner_smul_right, real_inner_smul_right, hd_inner β,
        hsym.apply α β]
      dsimp only [d₀, n₀]
      ring
  rw [hpart1, hpart2, add_comm]

/-- **Consistent linearization of the pointwise RF2 virtual work functional.**
Differentiating `ε ↦ sbsVirtualWorkIntegrand_RF2 φ_RF2 (r_B0 + ε • Δu_B) δu_B
(r_S0 + ε • Δu_S) δu_S ξ (θcp ε)` at `ε = 0` yields `sbsTangentStiffnessIntegrand_RF2`
with `φ_d = deriv φ_RF2 d₀` and `φ_dd = φ_dd`. -/
theorem hasDerivAt_sbsVirtualWorkIntegrand_RF2
    {φ_RF2 : ℝ → ℝ} {φ_dd : ℝ}
    (r_B0 δu_B Δu_B : ℝ → ℝ³) {r_S0 δu_S Δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
      (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hΔu_S : ContDiffAt ℝ 1 Δu_S θ₀)
    (hδu_S : DifferentiableAt ℝ δu_S θ₀) (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (hφ_d : HasDerivAt (deriv φ_RF2) φ_dd (sbsDistance r_B0 r_S0 ξ θ₀)) :
    HasDerivAt
      (fun ε : ℝ ↦
        sbsVirtualWorkIntegrand_RF2 φ_RF2
          (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
          (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ε))
      (sbsTangentStiffnessIntegrand_RF2
        (deriv φ_RF2 (sbsDistance r_B0 r_S0 ξ θ₀)) φ_dd
        r_B0 δu_B Δu_B r_S0 δu_S Δu_S ξ θ₀) (0 : ℝ) := by
  have hf := hasDerivAt_sbsForce_RF2 r_B0 Δu_B ξ horth hθ0 hr_S0 hΔu_S hθ hdet hd hφ_d
  have hdisp : HasDerivAt (fun ε : ℝ ↦ δu_B ξ - δu_S (θcp ε))
      (-(∑ α : Fin 2, deriv θcp 0 α • paramTangent δu_S θ₀ α)) (0 : ℝ) :=
    (hasDerivAt_deltaShellDisp_comp_closestPoint hδu_S hθ0 hθ.hasDerivAt).const_sub (δu_B ξ)
  have hprod := hf.inner ℝ hdisp
  have heq : (fun ε : ℝ ↦
      sbsVirtualWorkIntegrand_RF2 φ_RF2
        (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
        (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ε)) =
      fun ε : ℝ ↦
        ⟪sbsForce
          (deriv φ_RF2 (sbsDistance (fun s ↦ r_B0 s + ε • Δu_B s)
            (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)))
          (sbsNormal (fun s ↦ r_B0 s + ε • Δu_B s)
            (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε)),
          δu_B ξ - δu_S (θcp ε)⟫ := by
    funext ε; exact sbsVirtualWorkIntegrand_RF2_def _ _ _ _ _ _ _
  rw [heq]
  refine hprod.congr_deriv ?_
  have hd0 : sbsDistance (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0) = sbsDistance r_B0 r_S0 ξ θ₀ := by
    simp [hθ0]
  have hn0 : sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • Δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • Δu_S q) ξ (θcp 0) = sbsNormal r_B0 r_S0 ξ θ₀ := by
    simp [hθ0]
  rw [hd0, hn0, hθ0]
  exact sbsTangentStiffnessIntegrand_RF2_of_force_deriv
    (deriv φ_RF2 (sbsDistance r_B0 r_S0 ξ θ₀)) φ_dd r_B0 δu_B Δu_B ξ
    (fun α ↦ deriv_closestPoint_eq r_B0 Δu_B ξ horth hθ0 hr_S0 hΔu_S hθ.hasDerivAt hdet α) hr_S0

/-- Symmetry of the surface shifted-projection bilinear form
`⟪v, (∑ α, g_α ⊗ \bar{g}^α) w⟫` for all `v, w ∈ ℝ³` at a `C²` shell point. -/
theorem inner_sum_paramTangent_sbsShiftedContravariant_symm
    (r_B : ℝ → ℝ³) {r_S : ℝ² → ℝ³} (ξ : ℝ) {θ : ℝ²}
    (hr_S : ContDiffAt ℝ 2 r_S θ) (v w : ℝ³) :
    ⟪v, ∑ α : Fin 2, ⟪sbsShiftedContravariant r_B r_S ξ θ α, w⟫ • paramTangent r_S θ α⟫ =
      ⟪w, ∑ α : Fin 2, ⟪sbsShiftedContravariant r_B r_S ξ θ α, v⟫ • paramTangent r_S θ α⟫ := by
  have hsym := sbsInvShiftTensor_isSymm (r_B := r_B) (ξ := ξ) hr_S
  have hexpand : ∀ a b : ℝ³,
      ⟪a, ∑ α : Fin 2, ⟪sbsShiftedContravariant r_B r_S ξ θ α, b⟫ • paramTangent r_S θ α⟫ =
        ∑ α : Fin 2, ∑ β : Fin 2,
          sbsInvShiftTensor r_B r_S ξ θ β α *
            ⟪paramTangent r_S θ β, b⟫ * ⟪a, paramTangent r_S θ α⟫ := fun a b ↦ by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [real_inner_smul_right, sbsShiftedContravariant_def, sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [real_inner_smul_left]
  rw [hexpand v w, hexpand w v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hsym.apply α β, real_inner_comm v (paramTangent r_S θ β),
    real_inner_comm (paramTangent r_S θ α) w]
  ring

/-- Symmetry of the `k_{11}` operator block at any `C²` shell point. -/
theorem inner_sbsRF2_k11_symm (φ_d φ_dd : ℝ) (r_B : ℝ → ℝ³) {r_S : ℝ² → ℝ³} (ξ : ℝ) {θ : ℝ²}
    (hr_S : ContDiffAt ℝ 2 r_S θ) (v w : ℝ³) :
    ⟪v, sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ w⟫ = ⟪w, sbsRF2_k11 φ_d φ_dd r_B r_S ξ θ v⟫ := by
  simp only [sbsRF2_k11_apply, inner_add_right, inner_sub_right, real_inner_smul_right]
  rw [inner_sum_paramTangent_sbsShiftedContravariant_symm r_B ξ hr_S v w,
    real_inner_comm v w, real_inner_comm v (sbsNormal r_B r_S ξ θ),
    real_inner_comm w (sbsNormal r_B r_S ξ θ)]
  ring

/-- **Exact symmetry of the pointwise RF2 tangent stiffness bilinear form.**
At any `C²` shell point `θ`, `sbsTangentStiffnessIntegrand_RF2` is symmetric under exchanging
`(δu_B, δu_S)` and `(Δu_B, Δu_S)`. -/
theorem sbsTangentStiffnessIntegrand_RF2_symm (φ_d φ_dd : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) {r_S : ℝ² → ℝ³} (δu_S Δu_S : ℝ² → ℝ³) (ξ : ℝ) {θ : ℝ²}
    (hr_S : ContDiffAt ℝ 2 r_S θ) :
    sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B δu_B Δu_B r_S δu_S Δu_S ξ θ =
      sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B Δu_B δu_B r_S Δu_S δu_S ξ θ := by
  rw [sbsTangentStiffnessIntegrand_RF2_eq, sbsTangentStiffnessIntegrand_RF2_eq]
  simp only [inner_add_right, inner_sum, Finset.sum_add_distrib]
  have hk11 := inner_sbsRF2_k11_symm φ_d φ_dd r_B ξ hr_S (δu_B ξ - δu_S θ) (Δu_B ξ - Δu_S θ)
  have hk13_31 :
      (∑ β : Fin 2, ⟪δu_B ξ - δu_S θ, sbsRF2_k13 φ_d r_B r_S ξ θ β (paramTangent Δu_S θ β)⟫) =
        ∑ α : Fin 2, ⟪paramTangent Δu_S θ α, sbsRF2_k31 φ_d r_B r_S ξ θ α (δu_B ξ - δu_S θ)⟫ :=
    Finset.sum_congr rfl fun α _ ↦ by
      simp only [sbsRF2_k13_apply, sbsRF2_k31_apply, real_inner_smul_right]
      rw [real_inner_comm (δu_B ξ - δu_S θ) (sbsShiftedContravariant r_B r_S ξ θ α),
        real_inner_comm (paramTangent Δu_S θ α) (sbsNormal r_B r_S ξ θ)]
      ring
  have hk31_13 :
      (∑ α : Fin 2, ⟪paramTangent δu_S θ α, sbsRF2_k31 φ_d r_B r_S ξ θ α (Δu_B ξ - Δu_S θ)⟫) =
        ∑ β : Fin 2, ⟪Δu_B ξ - Δu_S θ, sbsRF2_k13 φ_d r_B r_S ξ θ β (paramTangent δu_S θ β)⟫ :=
    Finset.sum_congr rfl fun α _ ↦ by
      simp only [sbsRF2_k13_apply, sbsRF2_k31_apply, real_inner_smul_right]
      rw [real_inner_comm (Δu_B ξ - Δu_S θ) (sbsShiftedContravariant r_B r_S ξ θ α),
        real_inner_comm (paramTangent δu_S θ α) (sbsNormal r_B r_S ξ θ)]
      ring
  have hsym := sbsInvShiftTensor_isSymm (r_B := r_B) (ξ := ξ) hr_S
  have hk33 :
      (∑ α : Fin 2, ∑ β : Fin 2,
          ⟪paramTangent δu_S θ α, sbsRF2_k33 φ_d r_B r_S ξ θ α β (paramTangent Δu_S θ β)⟫) =
        ∑ α : Fin 2, ∑ β : Fin 2,
          ⟪paramTangent Δu_S θ α, sbsRF2_k33 φ_d r_B r_S ξ θ α β (paramTangent δu_S θ β)⟫ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [sbsRF2_k33_apply, real_inner_smul_right]
    rw [hsym.apply α β, real_inner_comm (paramTangent δu_S θ β) (sbsNormal r_B r_S ξ θ),
      real_inner_comm (paramTangent Δu_S θ α) (sbsNormal r_B r_S ξ θ)]
    ring
  rw [hk11, hk13_31, hk31_13, hk33]
  ring

/-- **Symmetry of the integrated RF2 tangent stiffness bilinear form over `L_B`.** -/
theorem sbsTangentStiffness_RF2_symm
    {L_B : Set ℝ} (hL : MeasurableSet L_B) (R_B : ℝ → ℝ³) (φ_RF2 : ℝ → ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) {r_S : ℝ² → ℝ³} (δu_S Δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²)
    (hr_S : ∀ ξ ∈ L_B, ContDiffAt ℝ 2 r_S (θ_cp ξ)) :
    sbsTangentStiffness_RF2 L_B R_B φ_RF2 r_B δu_B Δu_B r_S δu_S Δu_S θ_cp =
      sbsTangentStiffness_RF2 L_B R_B φ_RF2 r_B Δu_B δu_B r_S Δu_S δu_S θ_cp := by
  rw [sbsTangentStiffness_RF2_def, sbsTangentStiffness_RF2_def]
  refine setIntegral_congr_fun hL fun ξ hξ ↦ ?_
  rw [sbsTangentStiffnessIntegrand_RF2_symm _ _ _ _ _ _ _ _ (hr_S ξ hξ)]

/-! ### Appendix D erratum counterexample: omitted `φ_{,d}` factor in `k_{33}` -/

/-- Smoothness, coordinate tangent vectors, and vanishing second derivatives of
`flatPlaneParam`. -/
theorem flatPlane_deriv_data (q : ℝ²) :
    ContDiff ℝ (⊤ : ℕ∞) flatPlaneParam ∧
      paramTangent flatPlaneParam q 0 = (EuclideanSpace.single 0 1 : ℝ³) ∧
      paramTangent flatPlaneParam q 1 = (EuclideanSpace.single 1 1 : ℝ³) ∧
      (∀ α β : Fin 2, paramSecondDeriv flatPlaneParam q α β = 0) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  have hfun : flatPlaneParam = fun p : ℝ² ↦ P0 p • e0 + P1 p • e1 := by
    funext p; ext k; fin_cases k <;> simp [flatPlaneParam_def, P0, P1, e0, e1]
  have hfd : ∀ p : ℝ², fderiv ℝ flatPlaneParam p = P0.smulRight e0 + P1.smulRight e1 := fun p ↦ by
    rw [hfun, ((P0.hasFDerivAt.smul_const e0).fun_add (P1.hasFDerivAt.smul_const e1)).fderiv]
  have ht0 : ∀ p : ℝ², paramTangent flatPlaneParam p 0 = e0 := fun p ↦ by
    rw [paramTangent_def, hfd p]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  have ht1 : ∀ p : ℝ², paramTangent flatPlaneParam p 1 = e1 := fun p ↦ by
    rw [paramTangent_def, hfd p]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  refine ⟨?_, ht0 q, ht1 q, fun α β ↦ ?_⟩
  · rw [hfun]
    exact (P0.contDiff.smul contDiff_const).add (P1.contDiff.smul contDiff_const)
  · rw [paramSecondDeriv_def]
    fin_cases β
    · simp only [Fin.zero_eta, ht0]
      rw [(hasFDerivAt_const e0 q).fderiv]; simp
    · simp only [Fin.mk_one, ht1]
      rw [(hasFDerivAt_const e1 q).fderiv]; simp

private lemma hasDerivAt_diskHalfSpaceLaw6_dist (R_B d_HS c : ℝ)
    (hgap : R_B ^ 2 * c ^ 2 < d_HS ^ 2) :
    HasDerivAt (fun d : ℝ ↦ diskHalfSpaceLaw6 R_B d c)
      (-(π ^ 2 * R_B ^ 2 / 2) * d_HS * (d_HS ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2)) d_HS := by
  have hpos : 0 < d_HS ^ 2 - R_B ^ 2 * c ^ 2 := sub_pos.mpr hgap
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 2 - R_B ^ 2 * c ^ 2) d_HS := by fun_prop
  have hev_pos : ∀ᶠ x in 𝓝 d_HS, 0 < x ^ 2 - R_B ^ 2 * c ^ 2 :=
    hcont.eventually (Ioi_mem_nhds hpos)
  have hev_eq :
      (fun x : ℝ ↦ (π ^ 2 * R_B ^ 2 / 6) * (x ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(3 : ℝ) / 2)) =ᶠ[𝓝 d_HS]
        fun x : ℝ ↦ diskHalfSpaceLaw6 R_B x c := by
    filter_upwards [hev_pos] with x hx
    rw [diskHalfSpaceLaw6_def, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hx.le]
    ring
  have hu : HasDerivAt (fun x : ℝ ↦ x ^ 2 - R_B ^ 2 * c ^ 2) (2 * d_HS) d_HS := by
    simpa using (hasDerivAt_pow 2 d_HS).sub_const (R_B ^ 2 * c ^ 2)
  have hrpow := (hu.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hpos.ne')).const_mul
    (π ^ 2 * R_B ^ 2 / 6)
  refine (hrpow.congr_of_eventuallyEq hev_eq.symm).congr_deriv ?_
  rw [show (-(3 : ℝ) / 2) - 1 = -(5 : ℝ) / 2 by ring]; ring

private lemma hasDerivAt_diskPlateLaw6_dist (R_B d c h : ℝ)
    (hgap_minus : R_B ^ 2 * c ^ 2 < (d - h / 2) ^ 2)
    (hgap_plus : R_B ^ 2 * c ^ 2 < (d + h / 2) ^ 2) :
    HasDerivAt (fun x : ℝ ↦ diskPlateLaw6 R_B x c h)
      (-(π ^ 2 * R_B ^ 2 / 2) *
        ((d - h / 2) * ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2) -
          (d + h / 2) * ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2))) d := by
  have hm := (hasDerivAt_diskHalfSpaceLaw6_dist R_B (d - h / 2) c hgap_minus).comp d
    ((hasDerivAt_id d).sub_const (h / 2))
  have hp := (hasDerivAt_diskHalfSpaceLaw6_dist R_B (d + h / 2) c hgap_plus).comp d
    ((hasDerivAt_id d).add_const (h / 2))
  have hev : (fun x : ℝ ↦ diskHalfSpaceLaw6 R_B (x - h / 2) c -
      diskHalfSpaceLaw6 R_B (x + h / 2) c) =ᶠ[𝓝 d] fun x : ℝ ↦ diskPlateLaw6 R_B x c h :=
    Eventually.of_forall fun x ↦ (diskPlateLaw6_def R_B x c h).symm
  refine ((hm.fun_sub hp).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  ring

private lemma diskPlateLaw6_dist_deriv_neg {R_B d c h : ℝ}
    (hR : 0 < R_B) (hh : 0 < h) (hd : h / 2 < d)
    (hgap_minus : R_B ^ 2 * c ^ 2 < (d - h / 2) ^ 2) :
    deriv (fun x : ℝ ↦ diskPlateLaw6 R_B x c h) d < 0 := by
  have hm_pos : 0 < d - h / 2 := sub_pos.mpr hd
  have hp_pos : 0 < d + h / 2 := by linarith
  have hgap_plus : R_B ^ 2 * c ^ 2 < (d + h / 2) ^ 2 := by nlinarith
  have hd_val := (hasDerivAt_diskPlateLaw6_dist R_B d c h hgap_minus hgap_plus).deriv
  rw [hd_val]
  have h1 : 0 < (d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2 := sub_pos.mpr hgap_minus
  have h2 : 0 < (d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2 := sub_pos.mpr hgap_plus
  -- Compare `a / (a^2 - k)^(5/2) > b / (b^2 - k)^(5/2)` for `0 < a < b` and `k < a^2`.
  have hdiff_pos :
      (d + h / 2) * ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2) <
        (d - h / 2) * ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2) := by
    have hlt_sq : (d - h / 2) ^ 2 < (d + h / 2) ^ 2 := by nlinarith
    have hpow_lt :
        ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ ((5 : ℝ) / 2) * (d + h / 2) <
          ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ ((5 : ℝ) / 2) * (d - h / 2) := by
      have hsq_both :
          (((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ ((5 : ℝ) / 2) * (d + h / 2)) ^ 2 <
            (((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ ((5 : ℝ) / 2) * (d - h / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast h1.le, ← Real.rpow_mul_natCast h2.le]
        norm_num
        have hstep : ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d + h / 2) ^ 2 ≤
            ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d - h / 2) ^ 2 := by
          have hrc : 0 ≤ R_B ^ 2 * c ^ 2 := by positivity
          nlinarith
        have hstrict : ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 4 <
            ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 4 :=
          pow_lt_pow_left₀ (by linarith) h1.le (by decide)
        have hmul_pos : 0 < ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d + h / 2) ^ 2 := by positivity
        calc ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 5 * (d + h / 2) ^ 2
          _ = ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 4 *
                (((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d + h / 2) ^ 2) := by ring
          _ < ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 4 *
                (((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d + h / 2) ^ 2) :=
              mul_lt_mul_of_pos_right hstrict hmul_pos
          _ ≤ ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 4 *
                (((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) * (d - h / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ 5 * (d - h / 2) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_both
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg h1.le, Real.rpow_neg h2.le,
      ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_lt_div_iff₀ (Real.rpow_pos_of_pos h2 _) (Real.rpow_pos_of_pos h1 _)]
    linarith
  have hcoef : 0 < π ^ 2 * R_B ^ 2 / 2 := by positivity
  nlinarith

/-- **Erratum counterexample for the omitted `φ_{,d}` factor in the printed RF2 `k_{33}` block.**
On the smooth flat shell `r_S0(θ) = (θ₀, θ₁, 0)` and parallel horizontal beam
`r_B0(ξ) = (ξ, 0, 2)` interacting via the analytical disk–infinite-plate law
`φ_RF2(d) = diskPlateLaw6 1 d 1 1` with purely rotational shell perturbation
`δu_S(θ) = Δu_S(θ) = (0, 0, θ₀)` (`δu_B = Δu_B = 0`) along the exact closest-point path
`θcp(ε) = (2 ε / (1 + ε²), 0)` at `ξ = 0`:
1. All standing assumptions hold (`r_S0, Δu_S, δu_S` are `C^∞`, `d₀ = 2 > 0`, `IsUnit det(\hat{C})`,
   `IsClosestPointOrthogonal` holds for all `ε`, and `θcp` is `C^∞`).
2. `deriv φ_RF2 2 < 0` (in particular `deriv φ_RF2 2 ≠ 1`).
3. The exact directional derivative of `sbsVirtualWorkIntegrand_RF2` at `ε = 0` equals
   `sbsTangentStiffnessIntegrand_RF2` (`= -2 * deriv φ_RF2 2 > 0`), whereas substituting the
   printed block `sbsRF2_k33_printed` yields `-2 < 0`, so the two expressions strictly disagree. -/
theorem erratum_sbsRF2_k33_missing_phi_d :
    let φ_RF2 : ℝ → ℝ := fun d ↦ diskPlateLaw6 1 d 1 1
    let r_B0 : ℝ → ℝ³ := fun ξ ↦ toLp 2 ![ξ, 0, 2]
    let r_S0 : ℝ² → ℝ³ := flatPlaneParam
    let δu_B : ℝ → ℝ³ := fun _ ↦ 0
    let Δu_B : ℝ → ℝ³ := fun _ ↦ 0
    let δu_S : ℝ² → ℝ³ := fun θ ↦ toLp 2 ![0, 0, θ 0]
    let Δu_S : ℝ² → ℝ³ := fun θ ↦ toLp 2 ![0, 0, θ 0]
    let θcp : ℝ → ℝ² := fun ε ↦ toLp 2 ![2 * ε / (1 + ε ^ 2), 0]
    let φ_d := deriv φ_RF2 (sbsDistance r_B0 r_S0 0 0)
    let φ_dd := deriv (deriv φ_RF2) (sbsDistance r_B0 r_S0 0 0)
    let printedIntegrand :=
      ⟪δu_B 0,
          sbsRF2_k11 φ_d φ_dd r_B0 r_S0 0 0 (Δu_B 0) +
          sbsRF2_k12 φ_d φ_dd r_B0 r_S0 0 0 (Δu_S 0) +
          ∑ β : Fin 2, sbsRF2_k13 φ_d r_B0 r_S0 0 0 β (paramTangent Δu_S 0 β)⟫ +
      ⟪δu_S 0,
          sbsRF2_k21 φ_d φ_dd r_B0 r_S0 0 0 (Δu_B 0) +
          sbsRF2_k22 φ_d φ_dd r_B0 r_S0 0 0 (Δu_S 0) +
          ∑ β : Fin 2, sbsRF2_k23 φ_d r_B0 r_S0 0 0 β (paramTangent Δu_S 0 β)⟫ +
      ∑ α : Fin 2, ⟪paramTangent δu_S 0 α,
          sbsRF2_k31 φ_d r_B0 r_S0 0 0 α (Δu_B 0) +
          sbsRF2_k32 φ_d r_B0 r_S0 0 0 α (Δu_S 0) +
          ∑ β : Fin 2, sbsRF2_k33_printed r_B0 r_S0 0 0 α β (paramTangent Δu_S 0 β)⟫
    ContDiff ℝ (⊤ : ℕ∞) r_S0 ∧ ContDiff ℝ (⊤ : ℕ∞) Δu_S ∧
      (∀ ε : ℝ, IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
        (fun q ↦ r_S0 q + ε • Δu_S q) 0 (θcp ε)) ∧
      sbsDistance r_B0 r_S0 0 0 = 2 ∧
      IsUnit (sbsShiftTensor r_B0 r_S0 0 0).det ∧
      φ_d < 0 ∧
      HasDerivAt
        (fun ε : ℝ ↦
          sbsVirtualWorkIntegrand_RF2 φ_RF2
            (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
            (fun q ↦ r_S0 q + ε • Δu_S q) δu_S 0 (θcp ε))
        (sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B0 δu_B Δu_B r_S0 δu_S Δu_S 0 0) (0 : ℝ) ∧
      sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B0 δu_B Δu_B r_S0 δu_S Δu_S 0 0 ≠
        printedIntegrand := by
  intro φ_RF2 r_B0 r_S0 δu_B Δu_B δu_S Δu_S θcp φ_d φ_dd printedIntegrand
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  obtain ⟨hrS_smooth, hrS_t0, hrS_t1, hrS_snd⟩ := flatPlane_deriv_data 0
  have hΔ_fun : Δu_S = fun p : ℝ² ↦ P0 p • e2 := by
    funext p; ext k; fin_cases k <;> simp [Δu_S, P0, e2]
  have hΔ_smooth : ContDiff ℝ (⊤ : ℕ∞) Δu_S := by
    rw [hΔ_fun]; exact P0.contDiff.smul contDiff_const
  have hΔ_fd : ∀ p : ℝ², fderiv ℝ Δu_S p = P0.smulRight e2 := fun p ↦ by
    rw [hΔ_fun, (P0.hasFDerivAt.smul_const e2).fderiv]
  have hΔ_tang : ∀ p : ℝ², ∀ α : Fin 2, paramTangent Δu_S p α = if α = 0 then e2 else 0 :=
    fun p α ↦ by
      rw [paramTangent_def, hΔ_fd p]; fin_cases α <;> ext k <;> simp [P0, e2]
  have hdef_tang : ∀ ε : ℝ, ∀ p : ℝ², ∀ α : Fin 2,
      paramTangent (fun q ↦ r_S0 q + ε • Δu_S q) p α =
        if α = 0 then e0 + ε • e2 else e1 := fun ε p α ↦ by
    have hr_d : DifferentiableAt ℝ r_S0 p := hrS_smooth.differentiable (by simp) p
    have hΔ_d : DifferentiableAt ℝ Δu_S p := hΔ_smooth.differentiable (by simp) p
    rw [paramTangent_add_smul hr_d hΔ_d ε α]
    obtain ⟨_, ht0, ht1, _⟩ := flatPlane_deriv_data p
    fin_cases α
    · simp [r_S0, ht0, hΔ_tang, e0, e2]
    · simp [r_S0, ht1, hΔ_tang, e1]
  have horth_all : ∀ ε : ℝ, IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
      (fun q ↦ r_S0 q + ε • Δu_S q) 0 (θcp ε) := by
    intro ε α
    rw [sbsDistanceVec_apply, hdef_tang ε (θcp ε) α]
    fin_cases α
    · have hden : 1 + ε ^ 2 ≠ 0 := by positivity
      simp [Fin.zero_eta, inner_add_right, real_inner_smul_right, e0, e2,
        EuclideanSpace.inner_single_right, r_B0, r_S0, Δu_B, Δu_S, θcp, flatPlaneParam_def]
      field_simp [hden]; ring
    · simp [Fin.mk_one, e1, EuclideanSpace.inner_single_right, r_B0, r_S0, Δu_B, Δu_S, θcp,
        flatPlaneParam_def]
  have hd_vec : sbsDistanceVec r_B0 r_S0 0 0 = (2 : ℝ) • e2 := by
    ext k; fin_cases k <;> simp [sbsDistanceVec_apply, r_B0, r_S0, flatPlaneParam_def, e2]
  have hd_val : sbsDistance r_B0 r_S0 0 0 = 2 := by
    rw [sbsDistance_def, hd_vec, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simp [e2]
  have hn_val : sbsNormal r_B0 r_S0 0 0 = e2 := by
    rw [sbsNormal_def, hd_val, hd_vec, smul_smul]; norm_num
  have hC_eq : sbsShiftTensor r_B0 r_S0 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext α β
    rw [sbsShiftTensor_apply, firstFundForm_apply, hrS_snd α β, inner_zero_right, sub_zero]
    fin_cases α <;> fin_cases β <;>
      simp [r_S0, hrS_t0, hrS_t1, EuclideanSpace.inner_single_left]
  have hdet : IsUnit (sbsShiftTensor r_B0 r_S0 0 0).det := by
    rw [hC_eq, Matrix.det_one]; exact isUnit_one
  have hCinv : sbsInvShiftTensor r_B0 r_S0 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [sbsInvShiftTensor_def, hC_eq, inv_one]
  have hφd_neg : φ_d < 0 := by
    dsimp only [φ_d, φ_RF2]
    rw [hd_val]
    exact diskPlateLaw6_dist_deriv_neg one_pos one_pos (by norm_num) (by norm_num)
  have hφ_d2 : HasDerivAt (deriv φ_RF2) φ_dd (sbsDistance r_B0 r_S0 0 0) := by
    have hdiff_d : DifferentiableAt ℝ (deriv φ_RF2) (sbsDistance r_B0 r_S0 0 0) := by
      rw [hd_val]
      have hopen : ∀ᶠ x in 𝓝 (2 : ℝ),
          (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 < (x - (1 : ℝ) / 2) ^ 2 ∧
          (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 < (x + (1 : ℝ) / 2) ^ 2 := by
        have hc1 : ContinuousAt (fun x : ℝ ↦ (x - 1 / 2) ^ 2) 2 := by fun_prop
        have hc2 : ContinuousAt (fun x : ℝ ↦ (x + 1 / 2) ^ 2) 2 := by fun_prop
        exact (hc1.eventually
            (Ioi_mem_nhds (by norm_num : (1 : ℝ) ^ 2 * 1 ^ 2 < (2 - 1 / 2) ^ 2))).and
          (hc2.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) ^ 2 * 1 ^ 2 < (2 + 1 / 2) ^ 2)))
      have hev_deriv : deriv φ_RF2 =ᶠ[𝓝 (2 : ℝ)]
          fun x : ℝ ↦ -(π ^ 2 * 1 ^ 2 / 2) *
            ((x - 1 / 2) * ((x - 1 / 2) ^ 2 - 1 ^ 2 * 1 ^ 2) ^ (-(5 : ℝ) / 2) -
              (x + 1 / 2) * ((x + 1 / 2) ^ 2 - 1 ^ 2 * 1 ^ 2) ^ (-(5 : ℝ) / 2)) := by
        filter_upwards [hopen] with x ⟨hgm, hgp⟩
        exact (hasDerivAt_diskPlateLaw6_dist 1 x 1 1 hgm hgp).deriv
      have hsmooth_rhs : DifferentiableAt ℝ
          (fun x : ℝ ↦ -(π ^ 2 * 1 ^ 2 / 2) *
            ((x - 1 / 2) * ((x - 1 / 2) ^ 2 - 1 ^ 2 * 1 ^ 2) ^ (-(5 : ℝ) / 2) -
              (x + 1 / 2) * ((x + 1 / 2) ^ 2 - 1 ^ 2 * 1 ^ 2) ^ (-(5 : ℝ) / 2))) 2 := by
        have h1 : DifferentiableAt ℝ (fun x : ℝ ↦ (x - 1 / 2) ^ 2 - 1 ^ 2 * 1 ^ 2) 2 := by fun_prop
        have h2 : DifferentiableAt ℝ (fun x : ℝ ↦ (x + 1 / 2) ^ 2 - 1 ^ 2 * 1 ^ 2) 2 := by fun_prop
        have hr1 := h1.rpow_const (p := -(5 : ℝ) / 2) (Or.inl (by norm_num))
        have hr2 := h2.rpow_const (p := -(5 : ℝ) / 2) (Or.inl (by norm_num))
        have hm1 : DifferentiableAt ℝ (fun x : ℝ ↦ x - (1 : ℝ) / 2) 2 := by fun_prop
        have hm2 : DifferentiableAt ℝ (fun x : ℝ ↦ x + (1 : ℝ) / 2) 2 := by fun_prop
        exact ((hm1.mul hr1).sub (hm2.mul hr2)).const_mul _
      exact hsmooth_rhs.congr_of_eventuallyEq hev_deriv
    exact hdiff_d.hasDerivAt
  have hθ0 : θcp 0 = 0 := by ext i; fin_cases i <;> simp [θcp]
  have hθ_diff : DifferentiableAt ℝ θcp (0 : ℝ) := by
    have hfun : θcp = fun ε : ℝ ↦ (2 * ε / (1 + ε ^ 2)) • (EuclideanSpace.single 0 1 : ℝ²) := by
      funext ε; ext i; fin_cases i <;> simp [θcp]
    rw [hfun]
    have hq : DifferentiableAt ℝ (fun ε : ℝ ↦ 2 * ε / (1 + ε ^ 2)) 0 :=
      (differentiableAt_id.const_mul 2).div
        (differentiableAt_const 1 |>.add (differentiableAt_id.pow 2)) (by norm_num)
    exact hq.smul (differentiableAt_const _)
  have hlin := hasDerivAt_sbsVirtualWorkIntegrand_RF2 (φ_RF2 := φ_RF2) (φ_dd := φ_dd)
    r_B0 δu_B Δu_B 0 (Eventually.of_forall horth_all) hθ0
    (hrS_smooth.contDiffAt.of_le (by simp)) (hΔ_smooth.contDiffAt.of_le (by simp))
    (hΔ_smooth.differentiable (by simp) 0) hθ_diff hdet (by rw [hd_val]; norm_num) hφ_d2
  have hδ_eq : δu_S = Δu_S := rfl
  have hΔ0 : Δu_S 0 = 0 := by ext k; fin_cases k <;> simp [Δu_S]
  have htrue_val :
      sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B0 δu_B Δu_B r_S0 δu_S Δu_S 0 0 =
        -2 * φ_d := by
    rw [sbsTangentStiffnessIntegrand_RF2_def, hδ_eq]
    have hB0 : δu_B 0 = 0 := rfl
    have hΔB0 : Δu_B 0 = 0 := rfl
    rw [hB0, hΔ0, hΔB0, inner_zero_left, inner_zero_left, zero_add, zero_add]
    simp only [Fin.sum_univ_two, sbsRF2_k33_apply, hd_val, hn_val, hCinv]
    simp [hΔ_tang 0, EuclideanSpace.inner_single_left, e2]
    ring
  have hprinted_val : printedIntegrand = -2 := by
    dsimp only [printedIntegrand]
    have hB0 : δu_B 0 = 0 := rfl
    have hΔB0 : Δu_B 0 = 0 := rfl
    rw [hδ_eq, hB0, hΔ0, hΔB0, inner_zero_left, inner_zero_left, zero_add, zero_add]
    simp only [Fin.sum_univ_two, sbsRF2_k33_printed_apply, hd_val, hn_val, hCinv]
    simp [hΔ_tang 0, EuclideanSpace.inner_single_left, e2]
  refine ⟨hrS_smooth, hΔ_smooth, horth_all, hd_val, hdet, hφd_neg, hlin, ?_⟩
  rw [htrue_val, hprinted_val]
  linarith

end RF2Linearization


end Papers.arxiv_2602_24076
end
