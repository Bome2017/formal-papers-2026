module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.BoundaryElement.BlockConditioning
public import PaperLib.NumericalAnalysis.BoundaryElement.BlockScaling
public import PaperLib.NumericalAnalysis.BoundaryElement.BlockVectorScaling
public import PaperLib.NumericalAnalysis.BoundaryElement.ProjectionRescaling
public import PaperLib.NumericalAnalysis.BoundaryElement.QuasiHelmholtzProjector
public import PaperLib.NumericalAnalysis.BoundaryElement.SurfaceMeshExt
public import Papers.arxiv_2608_08314.FarField
public import Papers.arxiv_2608_08314.GalerkinMatrices
public import Papers.arxiv_2608_08314.IntegralOperators
public import Papers.arxiv_2608_08314.MFIE
public import Papers.arxiv_2608_08314.MFIEScaling

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Low-Frequency Regularization of the Müller Integral Equation

Formalization of Section III.A–III.B (continuous Müller formulation, mixed RWG--BC and classical
rotated-RWG discretizations, hyper-singularity cancellation in the single-layer off-diagonal
combination, $2 \times 2$ block extensions of projectors and Helmholtz bases, wave-speed invariance,
stabilized Müller formulation, $6 \times 6$ block scalings under literal and reordered dual bases,
balanced excitation scaling, low-frequency $l_2$ conditioning convergence, and discrete stabilized
far-field equivalence) of Chien V. Le and Kristof Cools, *Suppressing Low-Frequency Cancellation
Errors in Far-Field Computation with the MFIE, Müller, and Multitrace Müller Integral Equations*
(`arXiv:2608.08314v1`).

## Main declarations

* `Papers.arxiv_2608_08314.singleLayerOpMatrix`,
  `Papers.arxiv_2608_08314.singleLayerOpExtMatrix`,
  `Papers.arxiv_2608_08314.muellerOffDiagMatrix_eq_ext`,
  `Papers.arxiv_2608_08314.hasBlockScaling3_muellerOffDiagExt`,
  `Papers.arxiv_2608_08314.muellerContinuousOp`,
  `Papers.arxiv_2608_08314.muellerContinuousEq`,
  `Papers.arxiv_2608_08314.muellerSystemMatrix`,
  `Papers.arxiv_2608_08314.muellerRhsVector`,
  `Papers.arxiv_2608_08314.classicalMuellerSystemMatrix`,
  `Papers.arxiv_2608_08314.classicalMuellerRhsVector`.
* `Papers.arxiv_2608_08314.muellerGramMatrix`,
  `Papers.arxiv_2608_08314.muellerStarProjector`,
  `Papers.arxiv_2608_08314.muellerSolenoidalProjector`,
  `Papers.arxiv_2608_08314.muellerRescaling`,
  `Papers.arxiv_2608_08314.l2CondNumber_muellerRescaling_eq`,
  `Papers.arxiv_2608_08314.hasVecScaling2_muellerAuxUnknown`,
  `Papers.arxiv_2608_08314.muellerSpeedRatio`,
  `Papers.arxiv_2608_08314.muellerRescaling_speed_ratio`.
* `Papers.arxiv_2608_08314.stabilizedMuellerMatrix`,
  `Papers.arxiv_2608_08314.stabilizedMuellerRhs`,
  `Papers.arxiv_2608_08314.stabilizedMueller_mulVec_iff`.

## Source correspondence

* `arXiv_qHP_MFIE_Mueller.tex`:
  * Section III.A (, , ,
    , lines 393–465): `singleLayerOpMatrix`,
    `singleLayerOpExtMatrix`, `muellerOffDiagMatrix_eq_ext`, `muellerContinuousOp`,
    `muellerContinuousEq`, `muellerSystemMatrix`, `muellerSystemMatrix_offDiag_skew`,
    `muellerElectricRhsVector`, `muellerRhsVector`, `classicalMuellerSystemMatrix`,
    `classicalMuellerRhsVector`.
  * Section III.B (, lines 466–504): `muellerGramMatrix`,
    `muellerStarProjector`, `muellerSolenoidalProjector`, `muellerRescaling`,
    `l2CondNumber_muellerRescaling_eq`, `hasVecScaling2_muellerAuxUnknown`, `muellerSpeedRatio`,
    `muellerRescaling_speed_ratio`, `stabilizedMuellerMatrix`, `stabilizedMuellerRhs`,
    `stabilizedMueller_mulVec_iff`.
  * Stabilized Müller block scalings, balanced RHS scaling, conditioning convergence, and
    discrete stabilized far-field equivalence (lines 505–538) appear in
    `Papers/arxiv_2608_08314/MuellerScaling.lean`.

## Formalization notes

* Dual-basis row ordering (inherited from Section II.B into lines 506–518): under literal
  $\widetilde{D} = [\Lambda\;\mathrm{H}\;\Sigma]$, the diagonal blocks of the unscaled Müller
  matrix exhibit mirrored exponents `mfieUnscaledExponentsLiteralDual`, whereas
  $\widetilde{D}_{\mathrm{ord}} = [\Sigma\;\mathrm{H}\;\Lambda]$ reproduces the literal exponents
  written in lines 507–518 (`muellerUnscaledExponentsReordered`). Under both orderings, the
  stabilized system attains the exact exponent tensor `muellerStabilizedExponents` of lines
  522–534. See `Papers/arxiv_2608_08314/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Continuous and Discretized Müller Formulations (`§III.A`) -/

section Formulation

/-- Mixed Galerkin matrix $T^{(\kappa)}$ of the continuous single-layer operator:
$[T^{(\kappa)}]_{mk} = \langle g_m, T^{(\kappa)} f_k \rangle_{\times, \sigma}$. -/
noncomputable def singleLayerOpMatrix {α β : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) : Matrix α β ℂ :=
  skewGalerkinMatrix σ n g (fun k ↦ singleLayerOp σ n κ (f k) (divF k))

/-- Definitional expansion of `singleLayerOpMatrix`. -/
lemma singleLayerOpMatrix_def {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) :
    singleLayerOpMatrix σ n κ g f divF =
      skewGalerkinMatrix σ n g (fun k ↦ singleLayerOp σ n κ (f k) (divF k)) := by rfl

/-- Entry evaluation of `singleLayerOpMatrix`. -/
@[simp, grind =]
theorem singleLayerOpMatrix_apply {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) (m : α) (k : β) :
    singleLayerOpMatrix σ n κ g f divF m k =
      skewSurfacePairing σ n (g m) (singleLayerOp σ n κ (f k) (divF k)) := by
  rw [singleLayerOpMatrix_def, skewGalerkinMatrix_apply]

/-- Static-extracted single-layer Galerkin matrix $T_{\mathrm{ext}}^{(\kappa)}$:
$[T_{\mathrm{ext}}^{(\kappa)}]_{mk} =
\langle g_m, T_{\mathrm{ext}}^{(\kappa)} f_k \rangle_{\times, \sigma}$. -/
noncomputable def singleLayerOpExtMatrix {α β : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) : Matrix α β ℂ :=
  skewGalerkinMatrix σ n g (fun k ↦ singleLayerOpExt σ n κ (f k) (divF k))

/-- Definitional expansion of `singleLayerOpExtMatrix`. -/
lemma singleLayerOpExtMatrix_def {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) :
    singleLayerOpExtMatrix σ n κ g f divF =
      skewGalerkinMatrix σ n g (fun k ↦ singleLayerOpExt σ n κ (f k) (divF k)) := by rfl

/-- Entry evaluation of `singleLayerOpExtMatrix`. -/
@[simp, grind =]
theorem singleLayerOpExtMatrix_apply {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) (m : α) (k : β) :
    singleLayerOpExtMatrix σ n κ g f divF m k =
      skewSurfacePairing σ n (g m) (singleLayerOpExt σ n κ (f k) (divF k)) := by
  rw [singleLayerOpExtMatrix_def, skewGalerkinMatrix_apply]

/-- Exact hyper-singularity cancellation in the discretized Müller off-diagonal block (`(0, 1)`
entry `-c₁⁻¹ • T(κ₁) + c₀⁻¹ • T(κ₀)`): static scalar-potential hyper-singularities cancel
entrywise, reducing the combination to `singleLayerOpExtMatrix`. -/
theorem muellerOffDiagMatrix_eq_ext {α β : Type*} {σ : Measure Euclid3} [NullSingletonClass σ]
    (n : Euclid3 → Euclid3) {c₀ c₁ ω : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hω : ω ≠ 0)
    (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (divF : β → Euclid3 → ℂ)
    (hdiv : ∀ k, Integrable (divF k) σ)
    (hstat_int : ∀ k, ∀ᵐ x ∂σ, ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (n x) d) y * divF k y) σ)
    (hstat_diff : ∀ k, ∀ᵐ x ∂σ, ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (n x) d) y * divF k y ∂σ) 0)
    (hp1 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOp σ n ((ω / c₁ : ℝ) : ℂ) (f k) (divF k) x)) σ)
    (hp0 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOp σ n ((ω / c₀ : ℝ) : ℂ) (f k) (divF k) x)) σ)
    (hpe1 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOpExt σ n ((ω / c₁ : ℝ) : ℂ) (f k) (divF k) x)) σ)
    (hpe0 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOpExt σ n ((ω / c₀ : ℝ) : ℂ) (f k) (divF k) x)) σ) :
    -(c₁⁻¹ : ℂ) • singleLayerOpMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF +
        (c₀⁻¹ : ℂ) • singleLayerOpMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF =
      -(c₁⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF +
        (c₀⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF := by
  ext m k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, singleLayerOpMatrix_apply,
    singleLayerOpExtMatrix_apply, skewSurfacePairing_def]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hp1 m k).const_mul _) ((hp0 m k).const_mul _),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hpe1 m k).const_mul _) ((hpe0 m k).const_mul _)]
  refine integral_congr_ae (((hstat_int k).and (hstat_diff k)).mono fun x ⟨hi, hd⟩ ↦ ?_)
  dsimp only
  have hcomb := singleLayerOp_mueller_comb_eq_ext n hc₀ hc₁ hω (f k) (hdiv k) x hi hd
  have hdot := congrArg (dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))) hcomb
  simpa only [dotVec3C_add_right, dotVec3C_smul_right] using hdot

/-- Companion hyper-singularity cancellation identity for the `(1, 0)` Müller off-diagonal block
`c₁⁻¹ • T(κ₁) - c₀⁻¹ • T(κ₀)`. -/
theorem muellerOffDiagMatrix_sub_eq_ext {α β : Type*} {σ : Measure Euclid3}
    [NullSingletonClass σ] (n : Euclid3 → Euclid3) {c₀ c₁ ω : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hω : ω ≠ 0) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (divF : β → Euclid3 → ℂ)
    (hdiv : ∀ k, Integrable (divF k) σ)
    (hstat_int : ∀ k, ∀ᵐ x ∂σ, ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (n x) d) y * divF k y) σ)
    (hstat_diff : ∀ k, ∀ᵐ x ∂σ, ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (n x) d) y * divF k y ∂σ) 0)
    (hp1 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOp σ n ((ω / c₁ : ℝ) : ℂ) (f k) (divF k) x)) σ)
    (hp0 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOp σ n ((ω / c₀ : ℝ) : ℂ) (f k) (divF k) x)) σ)
    (hpe1 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOpExt σ n ((ω / c₁ : ℝ) : ℂ) (f k) (divF k) x)) σ)
    (hpe0 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOpExt σ n ((ω / c₀ : ℝ) : ℂ) (f k) (divF k) x)) σ) :
    (c₁⁻¹ : ℂ) • singleLayerOpMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF -
        (c₀⁻¹ : ℂ) • singleLayerOpMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF =
      (c₁⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF -
        (c₀⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF := by
  have h := congrArg Neg.neg
    (muellerOffDiagMatrix_eq_ext n hc₀ hc₁ hω g f divF hdiv hstat_int hstat_diff hp1 hp0 hpe1 hpe0)
  simpa only [neg_add, neg_smul, neg_neg, sub_eq_add_neg] using h

private lemma isBigO_const_zpow_zero (a : ℂ) :
    (fun _ : ℝ ↦ a) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω ^ (0 : ℤ) := by
  refine Asymptotics.IsBigO.of_bound ‖a‖ (Filter.Eventually.of_forall fun _ ↦ ?_)
  simp

/-- Uniform $\mathcal{O}(\omega)$ block scaling across all $3 \times 3$ Helmholtz blocks of the
static-extracted Müller `(0, 1)` off-diagonal combination
`-c₁⁻¹ T_ext(ω/c₁) + c₀⁻¹ T_ext(ω/c₀)`. -/
theorem hasBlockScaling3_muellerOffDiagExt {α₁ α₂ α₃ β₁ β₂ β₃ γ δ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype γ] [Fintype δ]
    (σ : Measure Euclid3) (n : Euclid3 → Euclid3) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (L : Matrix (α₁ ⊕ α₂ ⊕ α₃) γ ℂ) (R : Matrix δ (β₁ ⊕ β₂ ⊕ β₃) ℂ)
    (g : γ → Euclid3 → Vec3C) (f : δ → Euclid3 → Vec3C) (divF : δ → Euclid3 → ℂ)
    (hg : ∀ m, Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖) σ)
    (hf : ∀ k, AEStronglyMeasurable (f k) σ) (hdiv : ∀ k, Integrable (divF k) σ)
    (hvec : ∀ m k,
      Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖ * ∫ y, ‖staticGreen x y • f k y‖ ∂σ) σ) :
    HasBlockScaling3
      (fun ω ↦ L *
        (-(c₁⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF +
          (c₀⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF) * R)
      (fun _ _ ↦ 1) := by
  have hT₀ : HasBlockScaling3
      (fun ω ↦ L * singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF * R)
      (fun _ _ ↦ 1) := by
    simpa only [singleLayerOpExtMatrix_def] using
      hasBlockScaling3_singleLayerMatrixExt σ n hc₀ L R g f divF hg hf hdiv hvec
  have hT₁ : HasBlockScaling3
      (fun ω ↦ L * singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF * R)
      (fun _ _ ↦ 1) := by
    simpa only [singleLayerOpExtMatrix_def] using
      hasBlockScaling3_singleLayerMatrixExt σ n hc₁ L R g f divF hg hf hdiv hvec
  have hsum := (hT₁.smul (isBigO_const_zpow_zero (-(c₁⁻¹ : ℂ)))).add
    (hT₀.smul (isBigO_const_zpow_zero (c₀⁻¹ : ℂ)))
  have heq : (fun ω ↦ L *
        (-(c₁⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF +
          (c₀⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF) * R) =
      fun ω ↦ -(c₁⁻¹ : ℂ) • (L * singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF * R) +
        (c₀⁻¹ : ℂ) • (L * singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF * R) := by
    ext ω i j
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq]
  simpa using hsum

/-- Uniform $\mathcal{O}(\omega)$ block scaling for the static-extracted Müller `(1, 0)`
off-diagonal combination `c₁⁻¹ T_ext(ω/c₁) - c₀⁻¹ T_ext(ω/c₀)`. -/
theorem hasBlockScaling3_muellerOffDiagExt_sub {α₁ α₂ α₃ β₁ β₂ β₃ γ δ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype γ] [Fintype δ]
    (σ : Measure Euclid3) (n : Euclid3 → Euclid3) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (L : Matrix (α₁ ⊕ α₂ ⊕ α₃) γ ℂ) (R : Matrix δ (β₁ ⊕ β₂ ⊕ β₃) ℂ)
    (g : γ → Euclid3 → Vec3C) (f : δ → Euclid3 → Vec3C) (divF : δ → Euclid3 → ℂ)
    (hg : ∀ m, Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖) σ)
    (hf : ∀ k, AEStronglyMeasurable (f k) σ) (hdiv : ∀ k, Integrable (divF k) σ)
    (hvec : ∀ m k,
      Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖ * ∫ y, ‖staticGreen x y • f k y‖ ∂σ) σ) :
    HasBlockScaling3
      (fun ω ↦ L *
        ((c₁⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF -
          (c₀⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF) * R)
      (fun _ _ ↦ 1) := by
  have hneg := (hasBlockScaling3_muellerOffDiagExt σ n hc₀ hc₁ L R g f divF hg hf hdiv hvec).neg
  have heq : (fun ω ↦ L *
        ((c₁⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF -
          (c₀⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF) * R) =
      fun ω ↦ -(L * (-(c₁⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF +
        (c₀⁻¹ : ℂ) • singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF) * R) := by
    ext ω i j
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [heq]
  exact hneg

/-- Uniform $\mathcal{O}(\omega)$ block scaling for the unextracted Müller off-diagonal
combination `-c₁⁻¹ T(ω/c₁) + c₀⁻¹ T(ω/c₀)`, derived from hyper-singularity cancellation
`muellerOffDiagMatrix_eq_ext` and `hasBlockScaling3_muellerOffDiagExt`. -/
theorem hasBlockScaling3_muellerOffDiag {α₁ α₂ α₃ β₁ β₂ β₃ γ δ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype γ] [Fintype δ]
    {σ : Measure Euclid3} [NullSingletonClass σ] (n : Euclid3 → Euclid3)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (L : Matrix (α₁ ⊕ α₂ ⊕ α₃) γ ℂ) (R : Matrix δ (β₁ ⊕ β₂ ⊕ β₃) ℂ)
    (g : γ → Euclid3 → Vec3C) (f : δ → Euclid3 → Vec3C) (divF : δ → Euclid3 → ℂ)
    (hg : ∀ m, Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖) σ)
    (hf : ∀ k, AEStronglyMeasurable (f k) σ) (hdiv : ∀ k, Integrable (divF k) σ)
    (hvec : ∀ m k,
      Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖ * ∫ y, ‖staticGreen x y • f k y‖ ∂σ) σ)
    (hstat_int : ∀ k, ∀ᵐ x ∂σ, ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (n x) d) y * divF k y) σ)
    (hstat_diff : ∀ k, ∀ᵐ x ∂σ, ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (n x) d) y * divF k y ∂σ) 0)
    (hp : ∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
        (singleLayerOp σ n ((ω / c₁ : ℝ) : ℂ) (f k) (divF k) x)) σ) ∧
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
        (singleLayerOp σ n ((ω / c₀ : ℝ) : ℂ) (f k) (divF k) x)) σ) ∧
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
        (singleLayerOpExt σ n ((ω / c₁ : ℝ) : ℂ) (f k) (divF k) x)) σ) ∧
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
        (singleLayerOpExt σ n ((ω / c₀ : ℝ) : ℂ) (f k) (divF k) x)) σ)) :
    HasBlockScaling3
      (fun ω ↦ L *
        (-(c₁⁻¹ : ℂ) • singleLayerOpMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF +
          (c₀⁻¹ : ℂ) • singleLayerOpMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF) * R)
      (fun _ _ ↦ 1) := by
  have hext := hasBlockScaling3_muellerOffDiagExt σ n hc₀ hc₁ L R g f divF hg hf hdiv hvec
  rw [hasBlockScaling3_iff] at hext ⊢
  intro i j
  refine (hext i j).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hp, self_mem_nhdsWithin] with ω ⟨hp1, hp0, hpe1, hpe0⟩ (hω : 0 < ω)
  rw [muellerOffDiagMatrix_eq_ext n hc₀.ne' hc₁.ne' hω.ne' g f divF hdiv hstat_int hstat_diff
    hp1 hp0 hpe1 hpe0]

/-- Continuous $2 \times 2$ Müller boundary integral operator (,
lines 410–418) acting on `(m, j)` at point `x`. -/
noncomputable def muellerContinuousOp (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ) (κ₀ κ₁ : ℂ) (m j : Euclid3 → Vec3C)
    (divM divJ : Euclid3 → ℂ) (x : Euclid3) : Vec3C × Vec3C :=
  ((((ε₁ + ε₀) / 2 : ℝ) : ℂ) • m x + (ε₁ : ℂ) • mfieOp σ n κ₁ m x -
      (ε₀ : ℂ) • mfieOp σ n κ₀ m x - (c₁⁻¹ : ℂ) • singleLayerOp σ n κ₁ j divJ x +
      (c₀⁻¹ : ℂ) • singleLayerOp σ n κ₀ j divJ x,
    (c₁⁻¹ : ℂ) • singleLayerOp σ n κ₁ m divM x - (c₀⁻¹ : ℂ) • singleLayerOp σ n κ₀ m divM x +
      (((μ₁ + μ₀) / 2 : ℝ) : ℂ) • j x + (μ₁ : ℂ) • mfieOp σ n κ₁ j x -
      (μ₀ : ℂ) • mfieOp σ n κ₀ j x)

/-- Definitional expansion of `muellerContinuousOp`. -/
lemma muellerContinuousOp_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ) (κ₀ κ₁ : ℂ) (m j : Euclid3 → Vec3C)
    (divM divJ : Euclid3 → ℂ) (x : Euclid3) :
    muellerContinuousOp σ n ε₀ μ₀ ε₁ μ₁ c₀ c₁ κ₀ κ₁ m j divM divJ x =
      ((((ε₁ + ε₀) / 2 : ℝ) : ℂ) • m x + (ε₁ : ℂ) • mfieOp σ n κ₁ m x -
          (ε₀ : ℂ) • mfieOp σ n κ₀ m x - (c₁⁻¹ : ℂ) • singleLayerOp σ n κ₁ j divJ x +
          (c₀⁻¹ : ℂ) • singleLayerOp σ n κ₀ j divJ x,
        (c₁⁻¹ : ℂ) • singleLayerOp σ n κ₁ m divM x -
          (c₀⁻¹ : ℂ) • singleLayerOp σ n κ₀ m divM x + (((μ₁ + μ₀) / 2 : ℝ) : ℂ) • j x +
          (μ₁ : ℂ) • mfieOp σ n κ₁ j x - (μ₀ : ℂ) • mfieOp σ n κ₀ j x) := by rfl

/-- Pointwise evaluation of `muellerContinuousOp`. -/
@[simp, grind =]
theorem muellerContinuousOp_apply (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ) (κ₀ κ₁ : ℂ) (m j : Euclid3 → Vec3C)
    (divM divJ : Euclid3 → ℂ) (x : Euclid3) :
    muellerContinuousOp σ n ε₀ μ₀ ε₁ μ₁ c₀ c₁ κ₀ κ₁ m j divM divJ x =
      ((((ε₁ + ε₀) / 2 : ℝ) : ℂ) • m x + (ε₁ : ℂ) • mfieOp σ n κ₁ m x -
          (ε₀ : ℂ) • mfieOp σ n κ₀ m x - (c₁⁻¹ : ℂ) • singleLayerOp σ n κ₁ j divJ x +
          (c₀⁻¹ : ℂ) • singleLayerOp σ n κ₀ j divJ x,
        (c₁⁻¹ : ℂ) • singleLayerOp σ n κ₁ m divM x -
          (c₀⁻¹ : ℂ) • singleLayerOp σ n κ₀ m divM x + (((μ₁ + μ₀) / 2 : ℝ) : ℂ) • j x +
          (μ₁ : ℂ) • mfieOp σ n κ₁ j x - (μ₀ : ℂ) • mfieOp σ n κ₀ j x) := by rfl

/-- Tangential cross-product orientation identity
$\mathbf{e}^{\mathrm{inc}} \times \mathbf{n} = -\mathbf{n} \times \mathbf{e}^{\mathrm{inc}}$. -/
theorem crossVec3C_eInc_normal (n : Euclid3 → Euclid3) (eInc : Euclid3 → Vec3C) (x : Euclid3) :
    crossVec3C (eInc x) (realToVec3C (n x)) = -crossVec3C (realToVec3C (n x)) (eInc x) :=
  crossVec3C_anticomm _ _

/-- Continuous Müller integral equation (, lines 410–423):
$L_{\mathrm{M\ddot{u}ller}}(\mathbf{m}, \mathbf{j}) =
(\varepsilon_0\, \mathbf{e}^{\mathrm{inc}} \times \mathbf{n},
\mu_0\, \mathbf{n} \times \mathbf{h}^{\mathrm{inc}})$ $\sigma$-a.e. -/
def muellerContinuousEq (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ) (κ₀ κ₁ : ℂ) (m j : Euclid3 → Vec3C)
    (divM divJ : Euclid3 → ℂ) (eInc hInc : Euclid3 → Vec3C) : Prop :=
  ∀ᵐ x ∂σ,
    muellerContinuousOp σ n ε₀ μ₀ ε₁ μ₁ c₀ c₁ κ₀ κ₁ m j divM divJ x =
      ((ε₀ : ℂ) • crossVec3C (eInc x) (realToVec3C (n x)),
       (μ₀ : ℂ) • crossVec3C (realToVec3C (n x)) (hInc x))

/-- Definitional expansion of `muellerContinuousEq`. -/
lemma muellerContinuousEq_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ) (κ₀ κ₁ : ℂ) (m j : Euclid3 → Vec3C)
    (divM divJ : Euclid3 → ℂ) (eInc hInc : Euclid3 → Vec3C) :
    muellerContinuousEq σ n ε₀ μ₀ ε₁ μ₁ c₀ c₁ κ₀ κ₁ m j divM divJ eInc hInc ↔
      ∀ᵐ x ∂σ,
        muellerContinuousOp σ n ε₀ μ₀ ε₁ μ₁ c₀ c₁ κ₀ κ₁ m j divM divJ x =
          ((ε₀ : ℂ) • crossVec3C (eInc x) (realToVec3C (n x)),
           (μ₀ : ℂ) • crossVec3C (realToVec3C (n x)) (hInc x)) := by rfl

/-- Discretized $2 \times 2$ Müller system matrix $M_{\mu}$ (,
lines 425–438). -/
noncomputable def muellerSystemMatrix {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) : Matrix (α ⊕ α) (β ⊕ β) ℂ :=
  Matrix.fromBlocks
    ((((ε₁ + ε₀) / 2 : ℝ) : ℂ) • G + (ε₁ : ℂ) • K₁ - (ε₀ : ℂ) • K₀)
    (-(c₁⁻¹ : ℂ) • T₁ + (c₀⁻¹ : ℂ) • T₀)
    ((c₁⁻¹ : ℂ) • T₁ - (c₀⁻¹ : ℂ) • T₀)
    ((((μ₁ + μ₀) / 2 : ℝ) : ℂ) • G + (μ₁ : ℂ) • K₁ - (μ₀ : ℂ) • K₀)

/-- Definitional expansion of `muellerSystemMatrix`. -/
lemma muellerSystemMatrix_def {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) :
    muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁ =
      Matrix.fromBlocks
        ((((ε₁ + ε₀) / 2 : ℝ) : ℂ) • G + (ε₁ : ℂ) • K₁ - (ε₀ : ℂ) • K₀)
        (-(c₁⁻¹ : ℂ) • T₁ + (c₀⁻¹ : ℂ) • T₀)
        ((c₁⁻¹ : ℂ) • T₁ - (c₀⁻¹ : ℂ) • T₀)
        ((((μ₁ + μ₀) / 2 : ℝ) : ℂ) • G + (μ₁ : ℂ) • K₁ - (μ₀ : ℂ) • K₀) := by rfl

@[simp, grind =]
theorem muellerSystemMatrix_apply_inl_inl {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) (m : α) (k : β) :
    muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁ (Sum.inl m) (Sum.inl k) =
      (((ε₁ + ε₀) / 2 : ℝ) : ℂ) * G m k + (ε₁ : ℂ) * K₁ m k - (ε₀ : ℂ) * K₀ m k := by
  simp [muellerSystemMatrix_def]

@[simp, grind =]
theorem muellerSystemMatrix_apply_inl_inr {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) (m : α) (k : β) :
    muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁ (Sum.inl m) (Sum.inr k) =
      -(c₁⁻¹ : ℂ) * T₁ m k + (c₀⁻¹ : ℂ) * T₀ m k := by
  simp [muellerSystemMatrix_def]

@[simp, grind =]
theorem muellerSystemMatrix_apply_inr_inl {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) (m : α) (k : β) :
    muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁ (Sum.inr m) (Sum.inl k) =
      (c₁⁻¹ : ℂ) * T₁ m k - (c₀⁻¹ : ℂ) * T₀ m k := by
  simp [muellerSystemMatrix_def]

@[simp, grind =]
theorem muellerSystemMatrix_apply_inr_inr {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) (m : α) (k : β) :
    muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁ (Sum.inr m) (Sum.inr k) =
      (((μ₁ + μ₀) / 2 : ℝ) : ℂ) * G m k + (μ₁ : ℂ) * K₁ m k - (μ₀ : ℂ) * K₀ m k := by
  simp [muellerSystemMatrix_def]

theorem block2_muellerSystemMatrix_zero_zero {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) :
    block2 (muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁) 0 0 =
      (((ε₁ + ε₀) / 2 : ℝ) : ℂ) • G + (ε₁ : ℂ) • K₁ - (ε₀ : ℂ) • K₀ := by
  ext m k; simp

theorem block2_muellerSystemMatrix_zero_one {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) :
    block2 (muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁) 0 1 =
      -(c₁⁻¹ : ℂ) • T₁ + (c₀⁻¹ : ℂ) • T₀ := by
  ext m k; simp

theorem block2_muellerSystemMatrix_one_zero {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) :
    block2 (muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁) 1 0 =
      (c₁⁻¹ : ℂ) • T₁ - (c₀⁻¹ : ℂ) • T₀ := by
  ext m k; simp

theorem block2_muellerSystemMatrix_one_one {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) :
    block2 (muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁) 1 1 =
      (((μ₁ + μ₀) / 2 : ℝ) : ℂ) • G + (μ₁ : ℂ) • K₁ - (μ₀ : ℂ) • K₀ := by
  ext m k; simp

/-- Exact skew-symmetry of the Müller off-diagonal operator blocks: $M_{01} = -M_{10}$. -/
theorem muellerSystemMatrix_offDiag_skew {α β : Type*} (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ)
    (G K₀ K₁ T₀ T₁ : Matrix α β ℂ) :
    block2 (muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁) 0 1 =
      -block2 (muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁ T₀ T₁) 1 0 := by
  rw [block2_muellerSystemMatrix_zero_one, block2_muellerSystemMatrix_one_zero]
  ext m k; simp; ring

/-- Hyper-singularity cancellation inside the mixed discretized Müller system matrix:
replacing `singleLayerOpMatrix` by `singleLayerOpExtMatrix` leaves `muellerSystemMatrix`
identical. -/
theorem muellerSystemMatrix_eq_singleLayerExt {α β : Type*} {σ : Measure Euclid3}
    [NullSingletonClass σ] (n : Euclid3 → Euclid3) (ε₀ μ₀ ε₁ μ₁ : ℝ) {c₀ c₁ ω : ℝ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hω : ω ≠ 0) (G K₀ K₁ : Matrix α β ℂ)
    (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (divF : β → Euclid3 → ℂ)
    (hdiv : ∀ k, Integrable (divF k) σ)
    (hstat_int : ∀ k, ∀ᵐ x ∂σ, ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (n x) d) y * divF k y) σ)
    (hstat_diff : ∀ k, ∀ᵐ x ∂σ, ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (n x) d) y * divF k y ∂σ) 0)
    (hp1 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOp σ n ((ω / c₁ : ℝ) : ℂ) (f k) (divF k) x)) σ)
    (hp0 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOp σ n ((ω / c₀ : ℝ) : ℂ) (f k) (divF k) x)) σ)
    (hpe1 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOpExt σ n ((ω / c₁ : ℝ) : ℂ) (f k) (divF k) x)) σ)
    (hpe0 : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (singleLayerOpExt σ n ((ω / c₀ : ℝ) : ℂ) (f k) (divF k) x)) σ) :
    muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁
        (singleLayerOpMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF)
        (singleLayerOpMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF) =
      muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G K₀ K₁
        (singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF)
        (singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF) := by
  simp only [muellerSystemMatrix_def]
  congr 1
  · exact muellerOffDiagMatrix_eq_ext n hc₀ hc₁ hω g f divF hdiv hstat_int hstat_diff hp1 hp0
      hpe1 hpe0
  · exact muellerOffDiagMatrix_sub_eq_ext n hc₀ hc₁ hω g f divF hdiv hstat_int hstat_diff
      hp1 hp0 hpe1 hpe0

/-- Discretized Müller electric excitation vector:
$[e^{\mathrm{inc}}]_m = \langle g_m, e^{\mathrm{inc}} \times n \rangle_{\times, \sigma}$. -/
noncomputable def muellerElectricRhsVector {α : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (g : α → Euclid3 → Vec3C) (eInc : Euclid3 → Vec3C) : α → ℂ :=
  skewRhsVector σ n g (fun x ↦ crossVec3C (eInc x) (realToVec3C (n x)))

/-- Definitional expansion of `muellerElectricRhsVector`. -/
lemma muellerElectricRhsVector_def {α : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (eInc : Euclid3 → Vec3C) :
    muellerElectricRhsVector σ n g eInc =
      skewRhsVector σ n g (fun x ↦ crossVec3C (eInc x) (realToVec3C (n x))) := by rfl

/-- Entry evaluation of `muellerElectricRhsVector`. -/
@[simp, grind =]
theorem muellerElectricRhsVector_apply {α : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (eInc : Euclid3 → Vec3C) (m : α) :
    muellerElectricRhsVector σ n g eInc m =
      skewSurfacePairing σ n (g m) (fun x ↦ crossVec3C (eInc x) (realToVec3C (n x))) := by
  rw [muellerElectricRhsVector_def, skewRhsVector_apply]

/-- Combined $2$-block Müller right-hand side vector
$\mathbf{u}^{\mathrm{inc}} = (\varepsilon_0 \mathbf{e}^{\mathrm{inc}},
\mu_0 \mathbf{h}^{\mathrm{inc}})^\top$. -/
def muellerRhsVector {α : Type*} (ε₀ μ₀ : ℝ) (eIncVec hIncVec : α → ℂ) : α ⊕ α → ℂ :=
  Sum.elim ((ε₀ : ℂ) • eIncVec) ((μ₀ : ℂ) • hIncVec)

/-- Definitional expansion of `muellerRhsVector`. -/
lemma muellerRhsVector_def {α : Type*} (ε₀ μ₀ : ℝ) (eIncVec hIncVec : α → ℂ) :
    muellerRhsVector ε₀ μ₀ eIncVec hIncVec =
      Sum.elim ((ε₀ : ℂ) • eIncVec) ((μ₀ : ℂ) • hIncVec) := by rfl

@[simp, grind =]
theorem muellerRhsVector_inl {α : Type*} (ε₀ μ₀ : ℝ) (eIncVec hIncVec : α → ℂ) (m : α) :
    muellerRhsVector ε₀ μ₀ eIncVec hIncVec (Sum.inl m) = (ε₀ : ℂ) * eIncVec m := by rfl

@[simp, grind =]
theorem muellerRhsVector_inr {α : Type*} (ε₀ μ₀ : ℝ) (eIncVec hIncVec : α → ℂ) (m : α) :
    muellerRhsVector ε₀ μ₀ eIncVec hIncVec (Sum.inr m) = (μ₀ : ℂ) * hIncVec m := by rfl

theorem vecBlock2_muellerRhsVector_zero {α : Type*} (ε₀ μ₀ : ℝ) (eIncVec hIncVec : α → ℂ) :
    vecBlock2 (muellerRhsVector ε₀ μ₀ eIncVec hIncVec) 0 = (ε₀ : ℂ) • eIncVec := by
  ext m; simp

theorem vecBlock2_muellerRhsVector_one {α : Type*} (ε₀ μ₀ : ℝ) (eIncVec hIncVec : α → ℂ) :
    vecBlock2 (muellerRhsVector ε₀ μ₀ eIncVec hIncVec) 1 = (μ₀ : ℂ) • hIncVec := by
  ext m; simp

/-- Classical rotated-RWG Müller system matrix $\widetilde{M}_{\mu}$
(, line 460), obtained by testing with $n \times f_m$. -/
noncomputable def classicalMuellerSystemMatrix {α β : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ) (κ₀ κ₁ : ℂ)
    (f : α → Euclid3 → Vec3C) (fTrial : β → Euclid3 → Vec3C)
    (divTrial : β → Euclid3 → ℂ) : Matrix (α ⊕ α) (β ⊕ β) ℂ :=
  muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁
    (skewGalerkinMatrix σ n (rotatedRwgTest n f) fTrial)
    (mfieOpMatrix σ n κ₀ (rotatedRwgTest n f) fTrial)
    (mfieOpMatrix σ n κ₁ (rotatedRwgTest n f) fTrial)
    (singleLayerOpMatrix σ n κ₀ (rotatedRwgTest n f) fTrial divTrial)
    (singleLayerOpMatrix σ n κ₁ (rotatedRwgTest n f) fTrial divTrial)

/-- Definitional expansion of `classicalMuellerSystemMatrix`. -/
lemma classicalMuellerSystemMatrix_def {α β : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (ε₀ μ₀ ε₁ μ₁ c₀ c₁ : ℝ) (κ₀ κ₁ : ℂ)
    (f : α → Euclid3 → Vec3C) (fTrial : β → Euclid3 → Vec3C)
    (divTrial : β → Euclid3 → ℂ) :
    classicalMuellerSystemMatrix σ n ε₀ μ₀ ε₁ μ₁ c₀ c₁ κ₀ κ₁ f fTrial divTrial =
      muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁
        (skewGalerkinMatrix σ n (rotatedRwgTest n f) fTrial)
        (mfieOpMatrix σ n κ₀ (rotatedRwgTest n f) fTrial)
        (mfieOpMatrix σ n κ₁ (rotatedRwgTest n f) fTrial)
        (singleLayerOpMatrix σ n κ₀ (rotatedRwgTest n f) fTrial divTrial)
        (singleLayerOpMatrix σ n κ₁ (rotatedRwgTest n f) fTrial divTrial) := by rfl

/-- Classical rotated-RWG Müller right-hand side vector $\widetilde{\mathbf{u}}^{\mathrm{inc}}$
(, line 460). -/
noncomputable def classicalMuellerRhsVector {α : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (ε₀ μ₀ : ℝ) (f : α → Euclid3 → Vec3C)
    (eInc hInc : Euclid3 → Vec3C) : α ⊕ α → ℂ :=
  muellerRhsVector ε₀ μ₀
    (muellerElectricRhsVector σ n (rotatedRwgTest n f) eInc)
    (mfieRhsVector σ n (rotatedRwgTest n f) hInc)

/-- Definitional expansion of `classicalMuellerRhsVector`. -/
lemma classicalMuellerRhsVector_def {α : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (ε₀ μ₀ : ℝ) (f : α → Euclid3 → Vec3C) (eInc hInc : Euclid3 → Vec3C) :
    classicalMuellerRhsVector σ n ε₀ μ₀ f eInc hInc =
      muellerRhsVector ε₀ μ₀
        (muellerElectricRhsVector σ n (rotatedRwgTest n f) eInc)
        (mfieRhsVector σ n (rotatedRwgTest n f) hInc) := by rfl

/-- Entry evaluation of the electric block of `classicalMuellerRhsVector` for unit normal $n$
and tangential $f_m$. -/
theorem classicalMuellerRhsVector_apply_inl_of_orthogonal {α : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (ε₀ μ₀ : ℝ) (f : α → Euclid3 → Vec3C)
    (eInc hInc : Euclid3 → Vec3C) (m : α)
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1) (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (f m x) = 0) :
    classicalMuellerRhsVector σ n ε₀ μ₀ f eInc hInc (Sum.inl m) =
      (ε₀ : ℂ) * (-∫ x, dotVec3C (f m x) (crossVec3C (eInc x) (realToVec3C (n x))) ∂σ) := by
  rw [classicalMuellerRhsVector_def, muellerRhsVector_inl, muellerElectricRhsVector_apply,
    skewSurfacePairing_rotatedRwgTest_left σ n f m _ hn htan]

/-- Entry evaluation of the magnetic block of `classicalMuellerRhsVector` for unit normal $n$
and tangential $f_m$. -/
theorem classicalMuellerRhsVector_apply_inr_of_orthogonal {α : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (ε₀ μ₀ : ℝ) (f : α → Euclid3 → Vec3C)
    (eInc hInc : Euclid3 → Vec3C) (m : α)
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1) (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (f m x) = 0) :
    classicalMuellerRhsVector σ n ε₀ μ₀ f eInc hInc (Sum.inr m) =
      (μ₀ : ℂ) * (-∫ x, dotVec3C (f m x) (crossVec3C (realToVec3C (n x)) (hInc x)) ∂σ) := by
  rw [classicalMuellerRhsVector_def, muellerRhsVector_inr, mfieRhsVector_apply,
    skewSurfacePairing_rotatedRwgTest_left σ n f m _ hn htan]

end Formulation

/-! ### $2 \times 2$ Block Extensions, Conditioning, and Stabilized Formulation (`§III.B`) -/

section BlockExtensions

/-- $2 \times 2$ block-diagonal Gram matrix $\mathbf{G} = \mathrm{diag}(G, G)$. -/
def muellerGramMatrix {α β : Type*} (G : Matrix α β ℂ) : Matrix (α ⊕ α) (β ⊕ β) ℂ :=
  Matrix.fromBlocks G 0 0 G

/-- Definitional expansion of `muellerGramMatrix`. -/
lemma muellerGramMatrix_def {α β : Type*} (G : Matrix α β ℂ) :
    muellerGramMatrix G = Matrix.fromBlocks G 0 0 G := by rfl

@[simp, grind =]
theorem muellerGramMatrix_apply_inl_inl {α β : Type*} (G : Matrix α β ℂ) (i : α) (j : β) :
    muellerGramMatrix G (Sum.inl i) (Sum.inl j) = G i j := by rfl

@[simp, grind =]
theorem muellerGramMatrix_apply_inl_inr {α β : Type*} (G : Matrix α β ℂ) (i : α) (j : β) :
    muellerGramMatrix G (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =]
theorem muellerGramMatrix_apply_inr_inl {α β : Type*} (G : Matrix α β ℂ) (i : α) (j : β) :
    muellerGramMatrix G (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem muellerGramMatrix_apply_inr_inr {α β : Type*} (G : Matrix α β ℂ) (i : α) (j : β) :
    muellerGramMatrix G (Sum.inr i) (Sum.inr j) = G i j := by rfl

theorem isUnit_muellerGramMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix α α ℂ} (hG : IsUnit G) : IsUnit (muellerGramMatrix G) := by
  obtain ⟨u, hu⟩ := hG
  refine ⟨⟨muellerGramMatrix G, muellerGramMatrix u.inv, ?_, ?_⟩, rfl⟩
  · simp [muellerGramMatrix_def, Matrix.fromBlocks_multiply, ← hu, Matrix.fromBlocks_one]
  · simp [muellerGramMatrix_def, Matrix.fromBlocks_multiply, ← hu, Matrix.fromBlocks_one]

theorem inv_muellerGramMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix α α ℂ} (hG : IsUnit G) :
    (muellerGramMatrix G)⁻¹ = muellerGramMatrix G⁻¹ := by
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  refine Matrix.inv_eq_right_inv ?_
  simp [muellerGramMatrix_def, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hGdet,
    Matrix.fromBlocks_one]

/-- $2 \times 2$ block-diagonal non-solenoidal projector
$\mathbf{P}^{\Sigma} = \mathrm{diag}(P^{\Sigma}, P^{\Sigma})$. -/
noncomputable def muellerStarProjector (M : ClosedOrientableSurfaceMesh) :
    Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ :=
  Matrix.fromBlocks M.starProjectorComplex 0 0 M.starProjectorComplex

/-- Definitional expansion of `muellerStarProjector`. -/
lemma muellerStarProjector_def (M : ClosedOrientableSurfaceMesh) :
    muellerStarProjector M =
      Matrix.fromBlocks M.starProjectorComplex 0 0 M.starProjectorComplex := by rfl

/-- $2 \times 2$ block-diagonal solenoidal projector
$\mathbf{P}^{\Lambda\mathrm{H}} = \mathrm{diag}(P^{\Lambda\mathrm{H}}, P^{\Lambda\mathrm{H}})$. -/
noncomputable def muellerSolenoidalProjector (M : ClosedOrientableSurfaceMesh) :
    Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ :=
  Matrix.fromBlocks M.solenoidalProjectorComplex 0 0 M.solenoidalProjectorComplex

/-- Definitional expansion of `muellerSolenoidalProjector`. -/
lemma muellerSolenoidalProjector_def (M : ClosedOrientableSurfaceMesh) :
    muellerSolenoidalProjector M =
      Matrix.fromBlocks M.solenoidalProjectorComplex 0 0 M.solenoidalProjectorComplex := by rfl

@[simp, grind =]
theorem muellerStarProjector_mul_self (M : ClosedOrientableSurfaceMesh) :
    muellerStarProjector M * muellerStarProjector M = muellerStarProjector M := by
  rw [muellerStarProjector_def, Matrix.fromBlocks_multiply]
  simp

@[simp, grind =]
theorem muellerSolenoidalProjector_mul_self (M : ClosedOrientableSurfaceMesh) :
    muellerSolenoidalProjector M * muellerSolenoidalProjector M = muellerSolenoidalProjector M := by
  rw [muellerSolenoidalProjector_def, Matrix.fromBlocks_multiply]
  simp

@[simp, grind =]
theorem muellerStarProjector_mul_solenoidalProjector (M : ClosedOrientableSurfaceMesh) :
    muellerStarProjector M * muellerSolenoidalProjector M = 0 := by
  rw [muellerStarProjector_def, muellerSolenoidalProjector_def, Matrix.fromBlocks_multiply]
  simp

@[simp, grind =]
theorem muellerSolenoidalProjector_mul_starProjector (M : ClosedOrientableSurfaceMesh) :
    muellerSolenoidalProjector M * muellerStarProjector M = 0 := by
  rw [muellerStarProjector_def, muellerSolenoidalProjector_def, Matrix.fromBlocks_multiply]
  simp

@[simp, grind =]
theorem muellerStarProjector_add_solenoidalProjector (M : ClosedOrientableSurfaceMesh) :
    muellerStarProjector M + muellerSolenoidalProjector M = 1 := by
  rw [muellerStarProjector_def, muellerSolenoidalProjector_def, Matrix.fromBlocks_add,
    add_zero, M.starProjectorComplex_add_solenoidalProjectorComplex, Matrix.fromBlocks_one]

@[simp, grind =]
theorem muellerSolenoidalProjector_add_starProjector (M : ClosedOrientableSurfaceMesh) :
    muellerSolenoidalProjector M + muellerStarProjector M = 1 := by
  rw [add_comm, muellerStarProjector_add_solenoidalProjector]

theorem one_sub_muellerStarProjector (M : ClosedOrientableSurfaceMesh) :
    1 - muellerStarProjector M = muellerSolenoidalProjector M := by
  rw [← muellerStarProjector_add_solenoidalProjector M, add_sub_cancel_left]

theorem one_sub_muellerSolenoidalProjector (M : ClosedOrientableSurfaceMesh) :
    1 - muellerSolenoidalProjector M = muellerStarProjector M := by
  rw [← muellerSolenoidalProjector_add_starProjector M, add_sub_cancel_left]

@[simp]
theorem isHermitian_muellerStarProjector (M : ClosedOrientableSurfaceMesh) :
    (muellerStarProjector M).IsHermitian := by
  rw [muellerStarProjector_def]
  exact Matrix.IsHermitian.fromBlocks M.isHermitian_starProjectorComplex (by simp)
    M.isHermitian_starProjectorComplex

@[simp]
theorem isHermitian_muellerSolenoidalProjector (M : ClosedOrientableSurfaceMesh) :
    (muellerSolenoidalProjector M).IsHermitian := by
  rw [muellerSolenoidalProjector_def]
  exact Matrix.IsHermitian.fromBlocks M.isHermitian_solenoidalProjectorComplex (by simp)
    M.isHermitian_solenoidalProjectorComplex

theorem muellerStarProjector_ne_zero (M : ClosedOrientableSurfaceMesh) :
    muellerStarProjector M ≠ 0 := by
  intro h0
  refine M.starProjectorComplex_ne_zero ?_
  ext e₁ e₂
  have h := congrFun (congrFun h0 (Sum.inl e₁)) (Sum.inl e₂)
  simpa [muellerStarProjector_def] using h

theorem muellerSolenoidalProjector_ne_zero (M : ClosedOrientableSurfaceMesh) :
    muellerSolenoidalProjector M ≠ 0 := by
  intro h0
  refine M.solenoidalProjectorComplex_ne_zero ?_
  ext e₁ e₂
  have h := congrFun (congrFun h0 (Sum.inl e₁)) (Sum.inl e₂)
  simpa [muellerSolenoidalProjector_def] using h

/-- $2 \times 2$ block-diagonal right rescaling operator
$\mathbf{P}(\omega) = \mathrm{diag}(P(\omega), P(\omega))$. -/
noncomputable def muellerRescaling (M : ClosedOrientableSurfaceMesh) (c d ω : ℝ) :
    Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ :=
  Matrix.fromBlocks (mfieRightRescaling M c d ω) 0 0 (mfieRightRescaling M c d ω)

/-- Definitional expansion of `muellerRescaling`. -/
lemma muellerRescaling_def (M : ClosedOrientableSurfaceMesh) (c d ω : ℝ) :
    muellerRescaling M c d ω =
      Matrix.fromBlocks (mfieRightRescaling M c d ω) 0 0 (mfieRightRescaling M c d ω) := by rfl

/-- Identification of `muellerRescaling` with `projRescaling (muellerStarProjector M)`. -/
theorem muellerRescaling_eq_projRescaling (M : ClosedOrientableSurfaceMesh) (c d ω : ℝ) :
    muellerRescaling M c d ω =
      projRescaling (muellerStarProjector M) (Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ)) := by
  ext (i | i) (j | j) <;>
    simp [muellerRescaling_def, mfieRightRescaling_def, projRescaling_def,
      muellerStarProjector_def, Matrix.one_apply]

/-- Explicit projector decomposition $\mathbf{P}(\omega) = (\iota \omega c^{-1} d)
\mathbf{P}^{\Sigma} + \mathbf{P}^{\Lambda\mathrm{H}}$. -/
theorem muellerRescaling_eq (M : ClosedOrientableSurfaceMesh) (c d ω : ℝ) :
    muellerRescaling M c d ω =
      (Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ)) • muellerStarProjector M +
        muellerSolenoidalProjector M := by
  rw [muellerRescaling_eq_projRescaling, projRescaling_def, one_sub_muellerStarProjector]

private lemma imagFreqFactor_ne_zero' {c d ω : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) :
    Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ) ≠ 0 := by
  simp [Complex.I_ne_zero, hc, hd, hω]

theorem isUnit_muellerRescaling (M : ClosedOrientableSurfaceMesh) {c d ω : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) : IsUnit (muellerRescaling M c d ω) := by
  rw [muellerRescaling_eq_projRescaling]
  exact isUnit_projRescaling (muellerStarProjector_mul_self M)
    (imagFreqFactor_ne_zero' hc hd hω)

theorem inv_muellerRescaling (M : ClosedOrientableSurfaceMesh) {c d ω : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) :
    (muellerRescaling M c d ω)⁻¹ =
      Matrix.fromBlocks (mfieRightRescaling M c d ω)⁻¹ 0 0 (mfieRightRescaling M c d ω)⁻¹ := by
  have hdet : IsUnit (mfieRightRescaling M c d ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mfieRightRescaling M hc hd hω)
  refine Matrix.inv_eq_right_inv ?_
  simp [muellerRescaling_def, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hdet,
    Matrix.fromBlocks_one]

theorem inv_muellerRescaling_eq (M : ClosedOrientableSurfaceMesh) {c d ω : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) :
    (muellerRescaling M c d ω)⁻¹ =
      (Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))⁻¹ • muellerStarProjector M +
        muellerSolenoidalProjector M := by
  rw [muellerRescaling_eq_projRescaling,
    inv_projRescaling (muellerStarProjector_mul_self M) (imagFreqFactor_ne_zero' hc hd hω),
    projRescaling_def, one_sub_muellerStarProjector]

/-- Exact $l_2$-condition number of `muellerRescaling M c d ω`:
$\kappa_2(\mathbf{P}(\omega)) = (\omega c^{-1} d)^{-1}$ for $0 < \omega \le c / d$. -/
theorem l2CondNumber_muellerRescaling_eq (M : ClosedOrientableSurfaceMesh) {c d ω : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hω : 0 < ω) (hω_le : ω ≤ c / d) :
    (muellerRescaling M c d ω).l2CondNumber = (ω * c⁻¹ * d)⁻¹ := by
  rw [muellerRescaling_eq_projRescaling]
  exact l2CondNumber_projRescaling_imag_freq (isHermitian_muellerStarProjector M)
    (muellerStarProjector_mul_self M) (muellerStarProjector_ne_zero M)
    (by rw [one_sub_muellerStarProjector]; exact muellerSolenoidalProjector_ne_zero M)
    hc hd hω hω_le

/-- $2 \times 2$ block-diagonal discrete RWG Helmholtz basis
$\mathbf{D} = \mathrm{diag}(D, D)$. -/
noncomputable def muellerHelmholtzBasis (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.E ⊕ M.E) (M.HelmholtzIdx f₀ v₀ ⊕ M.HelmholtzIdx f₀ v₀) ℂ :=
  Matrix.fromBlocks (helmholtzBasisComplex M f₀ v₀ bH) 0 0 (helmholtzBasisComplex M f₀ v₀ bH)

/-- Definitional expansion of `muellerHelmholtzBasis`. -/
lemma muellerHelmholtzBasis_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerHelmholtzBasis M f₀ v₀ bH =
      Matrix.fromBlocks (helmholtzBasisComplex M f₀ v₀ bH) 0 0
        (helmholtzBasisComplex M f₀ v₀ bH) := by rfl

/-- Inverse of `muellerHelmholtzBasis`: $\mathbf{D}^{-1} = \mathrm{diag}(D^{-1}, D^{-1})$. -/
noncomputable def muellerHelmholtzBasisInv (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.HelmholtzIdx f₀ v₀ ⊕ M.HelmholtzIdx f₀ v₀) (M.E ⊕ M.E) ℂ :=
  Matrix.fromBlocks (helmholtzBasisInvComplex M f₀ v₀ bH) 0 0
    (helmholtzBasisInvComplex M f₀ v₀ bH)

/-- Definitional expansion of `muellerHelmholtzBasisInv`. -/
lemma muellerHelmholtzBasisInv_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerHelmholtzBasisInv M f₀ v₀ bH =
      Matrix.fromBlocks (helmholtzBasisInvComplex M f₀ v₀ bH) 0 0
        (helmholtzBasisInvComplex M f₀ v₀ bH) := by rfl

/-- $2 \times 2$ block-diagonal literal BC dual Helmholtz basis
$\widetilde{\mathbf{D}} = \mathrm{diag}(\widetilde{D}, \widetilde{D})$. -/
noncomputable def muellerDualHelmholtzBasis (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.E ⊕ M.E) (M.DualHelmholtzIdx f₀ v₀ ⊕ M.DualHelmholtzIdx f₀ v₀) ℂ :=
  Matrix.fromBlocks (dualHelmholtzBasisComplex M f₀ v₀ bH) 0 0
    (dualHelmholtzBasisComplex M f₀ v₀ bH)

/-- Definitional expansion of `muellerDualHelmholtzBasis`. -/
lemma muellerDualHelmholtzBasis_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerDualHelmholtzBasis M f₀ v₀ bH =
      Matrix.fromBlocks (dualHelmholtzBasisComplex M f₀ v₀ bH) 0 0
        (dualHelmholtzBasisComplex M f₀ v₀ bH) := by rfl

/-- Inverse of `muellerDualHelmholtzBasis`. -/
noncomputable def muellerDualHelmholtzBasisInv (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.DualHelmholtzIdx f₀ v₀ ⊕ M.DualHelmholtzIdx f₀ v₀) (M.E ⊕ M.E) ℂ :=
  Matrix.fromBlocks (dualHelmholtzBasisInvComplex M f₀ v₀ bH) 0 0
    (dualHelmholtzBasisInvComplex M f₀ v₀ bH)

/-- Definitional expansion of `muellerDualHelmholtzBasisInv`. -/
lemma muellerDualHelmholtzBasisInv_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerDualHelmholtzBasisInv M f₀ v₀ bH =
      Matrix.fromBlocks (dualHelmholtzBasisInvComplex M f₀ v₀ bH) 0 0
        (dualHelmholtzBasisInvComplex M f₀ v₀ bH) := by rfl

/-- $2 \times 2$ block-diagonal reordered BC dual Helmholtz basis
$\widetilde{\mathbf{D}}_{\mathrm{ord}} =
\mathrm{diag}(\widetilde{D}_{\mathrm{ord}}, \widetilde{D}_{\mathrm{ord}})$. -/
noncomputable def muellerReorderedDualHelmholtzBasis (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.E ⊕ M.E) (M.HelmholtzIdx f₀ v₀ ⊕ M.HelmholtzIdx f₀ v₀) ℂ :=
  Matrix.fromBlocks (reorderedDualHelmholtzBasisComplex M f₀ v₀ bH) 0 0
    (reorderedDualHelmholtzBasisComplex M f₀ v₀ bH)

/-- Definitional expansion of `muellerReorderedDualHelmholtzBasis`. -/
lemma muellerReorderedDualHelmholtzBasis_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerReorderedDualHelmholtzBasis M f₀ v₀ bH =
      Matrix.fromBlocks (reorderedDualHelmholtzBasisComplex M f₀ v₀ bH) 0 0
        (reorderedDualHelmholtzBasisComplex M f₀ v₀ bH) := by rfl

/-- Inverse of `muellerReorderedDualHelmholtzBasis`. -/
noncomputable def muellerReorderedDualHelmholtzBasisInv (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.HelmholtzIdx f₀ v₀ ⊕ M.HelmholtzIdx f₀ v₀) (M.E ⊕ M.E) ℂ :=
  Matrix.fromBlocks (reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH) 0 0
    (reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH)

/-- Definitional expansion of `muellerReorderedDualHelmholtzBasisInv`. -/
lemma muellerReorderedDualHelmholtzBasisInv_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerReorderedDualHelmholtzBasisInv M f₀ v₀ bH =
      Matrix.fromBlocks (reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH) 0 0
        (reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH) := by rfl

theorem muellerHelmholtzBasisInv_mul_matrix (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerHelmholtzBasisInv M f₀ v₀ bH * muellerHelmholtzBasis M f₀ v₀ bH = 1 := by
  rw [muellerHelmholtzBasisInv_def, muellerHelmholtzBasis_def, Matrix.fromBlocks_multiply]
  simp [helmholtzBasisInvComplex_mul_matrix, Matrix.fromBlocks_one]

theorem muellerHelmholtzBasis_mul_inv (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerHelmholtzBasis M f₀ v₀ bH * muellerHelmholtzBasisInv M f₀ v₀ bH = 1 := by
  rw [muellerHelmholtzBasis_def, muellerHelmholtzBasisInv_def, Matrix.fromBlocks_multiply]
  simp [helmholtzBasisComplex_mul_inv, Matrix.fromBlocks_one]

theorem muellerDualHelmholtzBasisInv_mul_matrix (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerDualHelmholtzBasisInv M f₀ v₀ bH * muellerDualHelmholtzBasis M f₀ v₀ bH = 1 := by
  rw [muellerDualHelmholtzBasisInv_def, muellerDualHelmholtzBasis_def, Matrix.fromBlocks_multiply]
  simp [dualHelmholtzBasisInvComplex_mul_matrix, Matrix.fromBlocks_one]

theorem muellerDualHelmholtzBasis_mul_inv (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerDualHelmholtzBasis M f₀ v₀ bH * muellerDualHelmholtzBasisInv M f₀ v₀ bH = 1 := by
  rw [muellerDualHelmholtzBasis_def, muellerDualHelmholtzBasisInv_def, Matrix.fromBlocks_multiply]
  simp [dualHelmholtzBasisComplex_mul_inv, Matrix.fromBlocks_one]

theorem muellerReorderedDualHelmholtzBasisInv_mul_matrix (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerReorderedDualHelmholtzBasisInv M f₀ v₀ bH *
      muellerReorderedDualHelmholtzBasis M f₀ v₀ bH = 1 := by
  rw [muellerReorderedDualHelmholtzBasisInv_def, muellerReorderedDualHelmholtzBasis_def,
    Matrix.fromBlocks_multiply]
  simp [reorderedDualHelmholtzBasisInvComplex_mul_matrix, Matrix.fromBlocks_one]

theorem muellerReorderedDualHelmholtzBasis_mul_inv (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    muellerReorderedDualHelmholtzBasis M f₀ v₀ bH *
      muellerReorderedDualHelmholtzBasisInv M f₀ v₀ bH = 1 := by
  rw [muellerReorderedDualHelmholtzBasis_def, muellerReorderedDualHelmholtzBasisInv_def,
    Matrix.fromBlocks_multiply]
  simp [reorderedDualHelmholtzBasisComplex_mul_inv, Matrix.fromBlocks_one]

theorem muellerHelmholtzBasisInv_mul_muellerRescaling_mul (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) (c d ω : ℝ) :
    muellerHelmholtzBasisInv M f₀ v₀ bH * muellerRescaling M c d ω *
        muellerHelmholtzBasis M f₀ v₀ bH =
      blockDiag2x3
        (α₁ := {f : M.F // f ≠ f₀}) (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
        (α₃ := {v : M.V // v ≠ v₀})
        (fun _ i ↦ match i with
          | 0 => Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ)
          | 1 => 1
          | 2 => 1) := by
  simp only [muellerHelmholtzBasisInv_def, muellerRescaling_def, muellerHelmholtzBasis_def,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    helmholtzBasisInv_mul_mfieRightRescaling_mul, blockDiag2x3_def]

theorem muellerHelmholtzBasisInv_mul_inv_muellerRescaling_mul (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) {c d ω : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) :
    muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹ *
        muellerHelmholtzBasis M f₀ v₀ bH =
      blockDiag2x3
        (α₁ := {f : M.F // f ≠ f₀}) (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
        (α₃ := {v : M.V // v ≠ v₀})
        (fun _ i ↦ match i with
          | 0 => (Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))⁻¹
          | 1 => 1
          | 2 => 1) := by
  simp only [muellerHelmholtzBasisInv_def, inv_muellerRescaling M hc hd hω,
    muellerHelmholtzBasis_def, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, helmholtzBasisInv_mul_inv_mfieRightRescaling_mul M f₀ v₀ bH hc hd hω,
    blockDiag2x3_def]

theorem muellerStarProjector_mulVec_inv_muellerRescaling (M : ClosedOrientableSurfaceMesh)
    {c d ω : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) (u : M.E ⊕ M.E → ℂ) :
    muellerStarProjector M *ᵥ ((muellerRescaling M c d ω)⁻¹ *ᵥ u) =
      (Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))⁻¹ • (muellerStarProjector M *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, inv_muellerRescaling_eq M hc hd hω, Matrix.mul_add, Matrix.mul_smul,
    muellerStarProjector_mul_self, muellerStarProjector_mul_solenoidalProjector, add_zero,
    Matrix.smul_mulVec]

theorem muellerSolenoidalProjector_mulVec_inv_muellerRescaling (M : ClosedOrientableSurfaceMesh)
    {c d ω : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) (u : M.E ⊕ M.E → ℂ) :
    muellerSolenoidalProjector M *ᵥ ((muellerRescaling M c d ω)⁻¹ *ᵥ u) =
      muellerSolenoidalProjector M *ᵥ u := by
  rw [Matrix.mulVec_mulVec, inv_muellerRescaling_eq M hc hd hω, Matrix.mul_add, Matrix.mul_smul,
    muellerSolenoidalProjector_mul_starProjector, smul_zero, zero_add,
    muellerSolenoidalProjector_mul_self]

/-- Balanced scaling of the $2$-block Müller auxiliary unknown
$\mathbf{v}(\omega) = \mathbf{P}(\omega)^{-1} \mathbf{u}(\omega)$ (Section III.B, lines 485–496):
if $\|\mathbf{P}^{\Sigma}\mathbf{u}(\omega)\| = \mathcal{O}(\omega)$ and
$\|\mathbf{P}^{\Lambda\mathrm{H}}\mathbf{u}(\omega)\| = \mathcal{O}(1)$ as $\omega \to 0^+$, then
$\|\mathbf{P}^{\Sigma}\mathbf{v}(\omega)\| = \mathcal{O}(1)$ and
$\|\mathbf{P}^{\Lambda\mathrm{H}}\mathbf{v}(\omega)\| = \mathcal{O}(1)$. -/
theorem hasVecScaling2_muellerAuxUnknown (M : ClosedOrientableSurfaceMesh) {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (u : ℝ → (M.E ⊕ M.E → ℂ))
    (hSigma : (fun ω ↦ ‖WithLp.toLp 2 (muellerStarProjector M *ᵥ u ω)‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω)
    (hSol : (fun ω ↦ ‖WithLp.toLp 2 (muellerSolenoidalProjector M *ᵥ u ω)‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) :
    ((fun ω ↦ ‖WithLp.toLp 2 (muellerStarProjector M *ᵥ
        ((muellerRescaling M c d ω)⁻¹ *ᵥ u ω))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) ∧
    ((fun ω ↦ ‖WithLp.toLp 2 (muellerSolenoidalProjector M *ᵥ
        ((muellerRescaling M c d ω)⁻¹ *ᵥ u ω))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) := by
  have h1 : (fun ω ↦ ‖WithLp.toLp 2 (muellerStarProjector M *ᵥ
      ((muellerRescaling M c d ω)⁻¹ *ᵥ u ω))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
    have hcoeff : (fun ω : ℝ ↦ ‖(Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))⁻¹‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω⁻¹ := by
      refine Asymptotics.IsBigO.of_bound (c / d) ?_
      filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_inv, Complex.norm_mul, Complex.norm_mul,
        Complex.norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hω.le, Real.norm_of_nonneg hc.le,
        Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (inv_nonneg.mpr hω.le)]
      refine le_of_eq ?_
      rw [div_eq_mul_inv]
      field_simp [hc.ne', hd.ne', hω.ne']
    have hmul := hcoeff.mul hSigma
    have hnorm : (fun ω ↦ ‖WithLp.toLp 2 (muellerStarProjector M *ᵥ
        ((muellerRescaling M c d ω)⁻¹ *ᵥ u ω))‖) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun ω ↦ ‖(Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))⁻¹‖ *
          ‖WithLp.toLp 2 (muellerStarProjector M *ᵥ u ω)‖ := by
      filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
      rw [muellerStarProjector_mulVec_inv_muellerRescaling M hc.ne' hd.ne' hω.ne']
      change ‖(Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))⁻¹ •
          WithLp.toLp 2 (muellerStarProjector M *ᵥ u ω)‖ = _
      exact norm_smul _ _
    have hid : (fun ω : ℝ ↦ ω⁻¹ * ω) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
      exact inv_mul_cancel₀ hω.ne'
    exact (hmul.congr' hnorm.symm Filter.EventuallyEq.rfl).trans_eventuallyEq hid
  have h2 : (fun ω ↦ ‖WithLp.toLp 2 (muellerSolenoidalProjector M *ᵥ
      ((muellerRescaling M c d ω)⁻¹ *ᵥ u ω))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
    refine hSol.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [muellerSolenoidalProjector_mulVec_inv_muellerRescaling M hc.ne' hd.ne' hω.ne']
  exact ⟨h1, h2⟩

/-- Constant ($\omega$-independent) projector ratio relating two wave-speed choices $c_0$ and $c_1$
in $\mathbf{P}(\omega)$ (Section III.B, line 476):
$(c_0 / c_1) \mathbf{P}^{\Sigma} + \mathbf{P}^{\Lambda\mathrm{H}}$. -/
noncomputable def muellerSpeedRatio (M : ClosedOrientableSurfaceMesh) (c₀ c₁ : ℝ) :
    Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ :=
  ((c₀ / c₁ : ℝ) : ℂ) • muellerStarProjector M + muellerSolenoidalProjector M

/-- Definitional expansion of `muellerSpeedRatio`. -/
lemma muellerSpeedRatio_def (M : ClosedOrientableSurfaceMesh) (c₀ c₁ : ℝ) :
    muellerSpeedRatio M c₀ c₁ =
      ((c₀ / c₁ : ℝ) : ℂ) • muellerStarProjector M + muellerSolenoidalProjector M := by rfl

theorem muellerSpeedRatio_eq_projRescaling (M : ClosedOrientableSurfaceMesh) (c₀ c₁ : ℝ) :
    muellerSpeedRatio M c₀ c₁ =
      projRescaling (muellerStarProjector M) ((c₀ / c₁ : ℝ) : ℂ) := by
  rw [muellerSpeedRatio_def, projRescaling_def, one_sub_muellerStarProjector]

theorem isUnit_muellerSpeedRatio (M : ClosedOrientableSurfaceMesh) {c₀ c₁ : ℝ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) : IsUnit (muellerSpeedRatio M c₀ c₁) := by
  rw [muellerSpeedRatio_eq_projRescaling]
  exact isUnit_projRescaling (muellerStarProjector_mul_self M)
    (Complex.ofReal_ne_zero.mpr (div_ne_zero hc₀ hc₁))

theorem inv_muellerSpeedRatio (M : ClosedOrientableSurfaceMesh) {c₀ c₁ : ℝ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    (muellerSpeedRatio M c₀ c₁)⁻¹ = muellerSpeedRatio M c₁ c₀ := by
  rw [muellerSpeedRatio_eq_projRescaling, muellerSpeedRatio_eq_projRescaling,
    inv_projRescaling (muellerStarProjector_mul_self M)
      (Complex.ofReal_ne_zero.mpr (div_ne_zero hc₀ hc₁)),
    ← Complex.ofReal_inv, inv_div]

theorem muellerHelmholtzBasisInv_mul_muellerSpeedRatio_mul (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) (c₀ c₁ : ℝ) :
    muellerHelmholtzBasisInv M f₀ v₀ bH * muellerSpeedRatio M c₀ c₁ *
        muellerHelmholtzBasis M f₀ v₀ bH =
      blockDiag2x3
        (α₁ := {f : M.F // f ≠ f₀}) (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
        (α₃ := {v : M.V // v ≠ v₀})
        (fun _ i ↦ match i with | 0 => ((c₀ / c₁ : ℝ) : ℂ) | 1 => 1 | 2 => 1) := by
  have hstar :
      muellerHelmholtzBasisInv M f₀ v₀ bH * muellerStarProjector M *
          muellerHelmholtzBasis M f₀ v₀ bH =
        Matrix.fromBlocks
          (blockDiag3 (α₁ := {f : M.F // f ≠ f₀})
            (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) (α₃ := {v : M.V // v ≠ v₀})
            1 0 0) 0 0
          (blockDiag3 1 0 0) := by
    simp only [muellerHelmholtzBasisInv_def, muellerStarProjector_def, muellerHelmholtzBasis_def,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      helmholtzBasisInv_mul_starProjectorComplex_mul]
  have hsol :
      muellerHelmholtzBasisInv M f₀ v₀ bH * muellerSolenoidalProjector M *
          muellerHelmholtzBasis M f₀ v₀ bH =
        Matrix.fromBlocks
          (blockDiag3 (α₁ := {f : M.F // f ≠ f₀})
            (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) (α₃ := {v : M.V // v ≠ v₀})
            0 1 1) 0 0
          (blockDiag3 0 1 1) := by
    simp only [muellerHelmholtzBasisInv_def, muellerSolenoidalProjector_def,
      muellerHelmholtzBasis_def, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, helmholtzBasisInv_mul_solenoidalProjectorComplex_mul]
  rw [muellerSpeedRatio_def, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    hstar, hsol, blockDiag2x3_def]
  ext ((i₁ | i₂ | i₃) | (i₁ | i₂ | i₃)) ((j₁ | j₂ | j₃) | (j₁ | j₂ | j₃)) <;>
    simp [blockDiag3_def]

/-- Wave-speed invariance of `muellerRescaling` (Section III.B, line 476):
for any $c_0, c_1, d, \omega \ne 0$, the product $\mathbf{P}_{c_0}(\omega)^{-1}
\mathbf{P}_{c_1}(\omega)$ equals the $\omega$-independent invertible matrix
`muellerSpeedRatio M c₀ c₁`, and the two auxiliary unknowns are related by
$\mathbf{P}_{c_0}(\omega)^{-1} \mathbf{u} = \mathrm{muellerSpeedRatio}\; M\; c_0\; c_1\;
(\mathbf{P}_{c_1}(\omega)^{-1} \mathbf{u})$. -/
theorem muellerRescaling_speed_ratio (M : ClosedOrientableSurfaceMesh) {c₀ c₁ d ω : ℝ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) :
    (muellerRescaling M c₀ d ω)⁻¹ * muellerRescaling M c₁ d ω = muellerSpeedRatio M c₀ c₁ ∧
      ∀ u : M.E ⊕ M.E → ℂ,
        (muellerRescaling M c₀ d ω)⁻¹ *ᵥ u =
          muellerSpeedRatio M c₀ c₁ *ᵥ ((muellerRescaling M c₁ d ω)⁻¹ *ᵥ u) := by
  have hmat :
      (muellerRescaling M c₀ d ω)⁻¹ * muellerRescaling M c₁ d ω = muellerSpeedRatio M c₀ c₁ := by
    rw [muellerRescaling_eq_projRescaling, muellerRescaling_eq_projRescaling,
      muellerSpeedRatio_eq_projRescaling,
      inv_projRescaling (muellerStarProjector_mul_self M) (imagFreqFactor_ne_zero' hc₀ hd hω),
      projRescaling_mul_projRescaling (muellerStarProjector_mul_self M)]
    congr 1
    push_cast
    field_simp [hc₀, hc₁, hd, hω, Complex.I_ne_zero]
  refine ⟨hmat, fun u ↦ ?_⟩
  have hdet₁ : IsUnit (muellerRescaling M c₁ d ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_muellerRescaling M hc₁ hd hω)
  calc (muellerRescaling M c₀ d ω)⁻¹ *ᵥ u
      = ((muellerRescaling M c₀ d ω)⁻¹ *
          (muellerRescaling M c₁ d ω * (muellerRescaling M c₁ d ω)⁻¹)) *ᵥ u := by
          rw [Matrix.mul_nonsing_inv _ hdet₁, Matrix.mul_one]
    _ = (((muellerRescaling M c₀ d ω)⁻¹ * muellerRescaling M c₁ d ω) *
          (muellerRescaling M c₁ d ω)⁻¹) *ᵥ u := by rw [Matrix.mul_assoc]
    _ = muellerSpeedRatio M c₀ c₁ *ᵥ ((muellerRescaling M c₁ d ω)⁻¹ *ᵥ u) := by
          rw [hmat, Matrix.mulVec_mulVec]

end BlockExtensions

section StabilizedMueller

/-- Stabilized $2 \times 2$ Müller system matrix (, line 502):
$\mathbf{P}(\omega)^{-1} \mathbf{G}^{-1} \mathbf{M}_{\mu} \mathbf{P}(\omega)$. -/
noncomputable def stabilizedMuellerMatrix (M : ClosedOrientableSurfaceMesh) (c d ω : ℝ)
    (G : Matrix M.E M.E ℂ) (Msys : Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ) :
    Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ :=
  (muellerRescaling M c d ω)⁻¹ * (muellerGramMatrix G)⁻¹ * Msys * muellerRescaling M c d ω

/-- Definitional expansion of `stabilizedMuellerMatrix`. -/
lemma stabilizedMuellerMatrix_def (M : ClosedOrientableSurfaceMesh) (c d ω : ℝ)
    (G : Matrix M.E M.E ℂ) (Msys : Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ) :
    stabilizedMuellerMatrix M c d ω G Msys =
      (muellerRescaling M c d ω)⁻¹ * (muellerGramMatrix G)⁻¹ * Msys *
        muellerRescaling M c d ω := by rfl

/-- Stabilized $2 \times 2$ Müller right-hand side vector (,
line 502): $\mathbf{P}(\omega)^{-1} \mathbf{G}^{-1} \mathbf{u}^{\mathrm{inc}}$. -/
noncomputable def stabilizedMuellerRhs (M : ClosedOrientableSurfaceMesh) (c d ω : ℝ)
    (G : Matrix M.E M.E ℂ) (uInc : M.E ⊕ M.E → ℂ) : M.E ⊕ M.E → ℂ :=
  (muellerRescaling M c d ω)⁻¹ *ᵥ ((muellerGramMatrix G)⁻¹ *ᵥ uInc)

/-- Definitional expansion of `stabilizedMuellerRhs`. -/
lemma stabilizedMuellerRhs_def (M : ClosedOrientableSurfaceMesh) (c d ω : ℝ)
    (G : Matrix M.E M.E ℂ) (uInc : M.E ⊕ M.E → ℂ) :
    stabilizedMuellerRhs M c d ω G uInc =
      (muellerRescaling M c d ω)⁻¹ *ᵥ ((muellerGramMatrix G)⁻¹ *ᵥ uInc) := by rfl

/-- Exact equivalence between the stabilized Müller system and
the original mixed Müller system: for `c ≠ 0`, `d ≠ 0`, `ω ≠ 0`,
`IsUnit G`, and $\mathbf{u} = \mathbf{P}(\omega) \mathbf{v}$,
$\mathbf{P}(\omega)^{-1} \mathbf{G}^{-1} \mathbf{M}_{\mu} \mathbf{P}(\omega) \mathbf{v} =
\mathbf{P}(\omega)^{-1} \mathbf{G}^{-1} \mathbf{u}^{\mathrm{inc}} \iff
\mathbf{M}_{\mu} \mathbf{u} = \mathbf{u}^{\mathrm{inc}}$. -/
theorem stabilizedMueller_mulVec_iff (M : ClosedOrientableSurfaceMesh) {c d ω : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (Msys : Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ) (v uInc : M.E ⊕ M.E → ℂ) :
    stabilizedMuellerMatrix M c d ω G Msys *ᵥ v = stabilizedMuellerRhs M c d ω G uInc ↔
      Msys *ᵥ (muellerRescaling M c d ω *ᵥ v) = uInc := by
  let P := muellerRescaling M c d ω
  let G₂ := muellerGramMatrix G
  have hPdet : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_muellerRescaling M hc hd hω)
  have hGdet : IsUnit G₂.det :=
    (Matrix.isUnit_iff_isUnit_det G₂).mp (isUnit_muellerGramMatrix hG)
  rw [stabilizedMuellerMatrix_def, stabilizedMuellerRhs_def]
  change (P⁻¹ * G₂⁻¹ * Msys * P) *ᵥ v = P⁻¹ *ᵥ (G₂⁻¹ *ᵥ uInc) ↔ Msys *ᵥ (P *ᵥ v) = uInc
  constructor
  · intro heq
    have hmul := congrArg (fun w ↦ G₂ *ᵥ (P *ᵥ w)) heq
    have hlhs : G₂ *ᵥ (P *ᵥ ((P⁻¹ * G₂⁻¹ * Msys * P) *ᵥ v)) = Msys *ᵥ (P *ᵥ v) := by
      calc G₂ *ᵥ (P *ᵥ ((P⁻¹ * G₂⁻¹ * Msys * P) *ᵥ v))
          = (((G₂ * P) * P⁻¹) * G₂⁻¹ * Msys * P) *ᵥ v := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Msys * P) *ᵥ v := by
              rw [Matrix.mul_assoc G₂ P P⁻¹, Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one,
                Matrix.mul_nonsing_inv _ hGdet, Matrix.one_mul]
        _ = Msys *ᵥ (P *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
    have hrhs : G₂ *ᵥ (P *ᵥ (P⁻¹ *ᵥ (G₂⁻¹ *ᵥ uInc))) = uInc := by
      calc G₂ *ᵥ (P *ᵥ (P⁻¹ *ᵥ (G₂⁻¹ *ᵥ uInc)))
          = ((G₂ * P * P⁻¹) * G₂⁻¹) *ᵥ uInc := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = uInc := by
              rw [Matrix.mul_assoc G₂ P P⁻¹, Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one,
                Matrix.mul_nonsing_inv _ hGdet, Matrix.one_mulVec]
    exact hlhs.symm.trans (hmul.trans hrhs)
  · intro heq
    have hlhs : (P⁻¹ * G₂⁻¹ * Msys * P) *ᵥ v = (P⁻¹ * G₂⁻¹) *ᵥ (Msys *ᵥ (P *ᵥ v)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hlhs, heq, ← Matrix.mulVec_mulVec]

end StabilizedMueller

end Papers.arxiv_2608_08314
