module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntao Wang, Jiwei Jia, Xinliang Liu,
   "Born-Preconditioned Learning for Iterative Neural PDE Solvers", arXiv:2603.18527,
   https://arxiv.org/abs/2603.18527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2603_18527.BornSplitting

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Riesz-Map Residual Metric and Neural Preconditioned Born Series (NPBS)

This module formalizes Section 2.3 (`L267-279`) and Section 3 of
Wang, Jia, and Liu, *Born-Preconditioned Learning for Iterative Neural PDE Solvers*
(`arXiv:2603.18527`):

1. **Riesz-map metric operator and geometry (`R_η := G_ηᴴ * G_η`)**:
   Hermitian positive-semidefiniteness (and positive-definiteness when `IsUnit G_η`), the
   induced sesquilinear form `rieszInner G_η x y = ⟪x, (rieszOp G_η).toEuclideanLin y⟫_𝕜`, the
   identity `rieszInner G_η x y = ⟪G_η.toEuclideanLin x, G_η.toEuclideanLin y⟫_𝕜`, the
   preconditioned norm `rieszNorm G_η x = ‖G_η.toEuclideanLin x‖`, agreement with
   `Matrix.weightedNorm` over `ℝ`, and triangle/definiteness properties.
2. **Direct vs. NPBS iterations**:
   `directStep` (`eq:direct_iter`), `npbsIntegralStep` (`eq:npbs_integral`), `npbsIterStep`
   (`eq:npbs_iter`), exact reductions of `npbsIntegralStep` to scalar CBS and exact one-step
   inversion, equivalence of integral and differential NPBS updates
   (`npbsIntegralStep_eq_npbsIterStep`), and fixed-point characterization.
3. **Training objectives and Proposition `prop:riesz_map`**:
   `lossDir` (`eq:L_dir`), `lossBsL2` (`eq:L_bs_l2`), `lossBsRieszIntegral`
   (`eq:L_bs_Reta_integral`), `lossBsGA` (`eq:L_bs_Reta_GA`), `lossBsRiesz` (`eq:L_bs_Reta_riesz`),
   the Riesz-map equivalence `prop_riesz_map` showing
   `lossBsRieszIntegral = lossBsGA = lossBsRiesz`, exact zero-loss optimality at
   `M = (G_η * A)⁻¹`, training/inference residual alignment (`Remark`), and the relative
   residual stopping tolerance `relResidualTol` (`eq:rtol`).
4. **Intended-domain complex Helmholtz witness**:
   joint verification of strict positivity of `rieszOp G_η`, nontrivial norm reweighting,
   exact zero loss at `(1 - G_η * V_η)⁻¹`, and Riesz-metric objective equivalence on a concrete
   complex damped Helmholtz splitting over `Fin 2`.

## Main declarations

- `Papers.arxiv_2603_18527.rieszOp`, `Papers.arxiv_2603_18527.rieszOp_isHermitian`,
  `Papers.arxiv_2603_18527.rieszOp_posSemidef`,
  `Papers.arxiv_2603_18527.rieszOp_posDef_of_isUnit`,
  `Papers.arxiv_2603_18527.rieszInner`, `Papers.arxiv_2603_18527.rieszInner_eq_inner`,
  `Papers.arxiv_2603_18527.rieszNorm`, `Papers.arxiv_2603_18527.rieszNorm_sq_eq_re_inner`,
  `Papers.arxiv_2603_18527.rieszNorm_residual_eq`,
  `Papers.arxiv_2603_18527.rieszNorm_eq_weightedNorm`,
  `Papers.arxiv_2603_18527.rieszNorm_eq_zero_iff_of_isUnit`.
- `Papers.arxiv_2603_18527.directStep`, `Papers.arxiv_2603_18527.npbsIntegralStep`,
  `Papers.arxiv_2603_18527.npbsIterStep`, `Papers.arxiv_2603_18527.npbsResidual`,
  `Papers.arxiv_2603_18527.npbsIntegralStep_scalar_eq_cbsStep`,
  `Papers.arxiv_2603_18527.npbsIntegralStep_exact_oneStep`,
  `Papers.arxiv_2603_18527.npbsIntegralStep_eq_npbsIterStep`,
  `Papers.arxiv_2603_18527.npbsIterStep_eq_directStep_comp`,
  `Papers.arxiv_2603_18527.npbsIterStep_fixed_iff`.
- `Papers.arxiv_2603_18527.lossDir`, `Papers.arxiv_2603_18527.lossBsL2`,
  `Papers.arxiv_2603_18527.lossBsRieszIntegral`, `Papers.arxiv_2603_18527.lossBsGA`,
  `Papers.arxiv_2603_18527.lossBsRiesz`, `Papers.arxiv_2603_18527.prop_riesz_map`,
  `Papers.arxiv_2603_18527.lossBsRiesz_eq_zero_of_exact`,
  `Papers.arxiv_2603_18527.lossDir_eq_zero_of_exact`,
  `Papers.arxiv_2603_18527.training_inference_consistency`,
  `Papers.arxiv_2603_18527.relResidualTol`,
  `Papers.arxiv_2603_18527.relResidualTol_le_iff`,
  `Papers.arxiv_2603_18527.riesz_metric_twoPoint_witness`.

## Source correspondence

- `main.tex` (`arXiv:2603.18527`):
  - Section `\label{sec:born_identity}` (`R_η = G_η^* G_η`, `‖f - A u‖_{R_η}^2`):
    `rieszOp`, `rieszInner`, `rieszNorm`, `rieszNorm_residual_eq`.
  - Section `\label{sec:direct_neural}`:
    `directStep`, `lossDir`, `lossDir_eq_zero_of_exact`.
  - Section `\label{sec:npbs_iter}`:
    `npbsIntegralStep`, `npbsIterStep`, `npbsResidual`, `npbsIntegralStep_scalar_eq_cbsStep`,
    `npbsIntegralStep_exact_oneStep`, `npbsIntegralStep_eq_npbsIterStep`,
    `npbsIterStep_fixed_iff`.
  - Section `\label{sec:bs_loss}` (`\label{eq:L_bs_l2}`, Remark):
    `lossBsL2`, `lossBsRieszIntegral`, `lossBsGA`, `lossBsRiesz`, `prop_riesz_map`,
    `lossBsRiesz_eq_zero_of_exact`, `training_inference_consistency`.
  - Section `\label{sec:numerical_results}`: `relResidualTol`,
    `relResidualTol_le_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18527

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-! ### 1. Riesz-Map Metric Operator, Inner Product, and Norm -/

section RieszMetricGeometry

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- The Riesz-map metric matrix `R_η := G_ηᴴ * G_η` induced by a reference Green operator `G_η`.
-/
def rieszOp (G_η : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  G_ηᴴ * G_η

/-- Definitional expansion of `rieszOp`. -/
theorem rieszOp_def (G_η : Matrix ι ι 𝕜) : rieszOp G_η = G_ηᴴ * G_η := by rfl

/-- `rieszOp G_η` is Hermitian for every matrix `G_η`. -/
theorem rieszOp_isHermitian (G_η : Matrix ι ι 𝕜) : (rieszOp G_η).IsHermitian := by
  rw [rieszOp_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- `rieszOp G_η` is always positive semidefinite. -/
theorem rieszOp_posSemidef (G_η : Matrix ι ι 𝕜) : (rieszOp G_η).PosSemidef := by
  rw [rieszOp_def]
  exact Matrix.posSemidef_conjTranspose_mul_self G_η

variable [DecidableEq ι]

/-- `rieszOp 1` reduces to the identity matrix `1`. -/
@[simp, grind =]
theorem rieszOp_one : rieszOp (1 : Matrix ι ι 𝕜) = 1 := by
  simp [rieszOp_def]

/-- When `G_η` is invertible (`IsUnit G_η`), `rieszOp G_η` is strictly positive definite. -/
theorem rieszOp_posDef_of_isUnit {G_η : Matrix ι ι 𝕜} (hG : IsUnit G_η) :
    (rieszOp G_η).PosDef := by
  rw [rieszOp_def]
  simpa only [Matrix.mul_one] using
    Matrix.PosDef.one.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hG)

private lemma toEuclideanLin_eq_toEuclideanCLM (M : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    M.toEuclideanLin x = Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M x := rfl

/-- The `R_η`-weighted inner product `⟨x, y⟩_{R_η} := ⟨x, R_η y⟩_2` on `EuclideanSpace 𝕜 ι`. -/
noncomputable def rieszInner (G_η : Matrix ι ι 𝕜) (x y : EuclideanSpace 𝕜 ι) : 𝕜 :=
  ⟪x, (rieszOp G_η).toEuclideanLin y⟫_𝕜

/-- Definitional expansion of `rieszInner`. -/
theorem rieszInner_def (G_η : Matrix ι ι 𝕜) (x y : EuclideanSpace 𝕜 ι) :
    rieszInner G_η x y = ⟪x, (rieszOp G_η).toEuclideanLin y⟫_𝕜 := by rfl

/-- Adjoint identity `⟨x, R_η y⟩_2 = ⟨G_η x, G_η y⟩_2`. -/
theorem rieszInner_eq_inner (G_η : Matrix ι ι 𝕜) (x y : EuclideanSpace 𝕜 ι) :
    rieszInner G_η x y = ⟪G_η.toEuclideanLin x, G_η.toEuclideanLin y⟫_𝕜 := by
  rw [rieszInner_def, rieszOp_def, toEuclideanLin_eq_toEuclideanCLM,
    toEuclideanLin_eq_toEuclideanCLM, toEuclideanLin_eq_toEuclideanCLM]
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)
  change ⟪x, (e (G_ηᴴ * G_η)) y⟫_𝕜 = ⟪e G_η x, e G_η y⟫_𝕜
  rw [map_mul, show e G_ηᴴ = ContinuousLinearMap.adjoint (e G_η) by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]; rfl]
  exact ContinuousLinearMap.adjoint_inner_right (e G_η) x (e G_η y)

/-- The `R_η`-induced norm `‖x‖_{R_η} := ‖G_η x‖_2` on `EuclideanSpace 𝕜 ι`. -/
noncomputable def rieszNorm (G_η : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) : ℝ :=
  ‖G_η.toEuclideanLin x‖

/-- Definitional expansion of `rieszNorm`. -/
theorem rieszNorm_def (G_η : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    rieszNorm G_η x = ‖G_η.toEuclideanLin x‖ := by rfl

/-- Over `ℝ`, `rieszNorm G_η` coincides with `Matrix.weightedNorm (rieszOp G_η)`. -/
theorem rieszNorm_eq_weightedNorm (G_η : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    rieszNorm G_η x = (rieszOp G_η).weightedNorm x := by
  rw [rieszNorm_def]
  refine (Matrix.weightedNorm_eq_norm_toEuclideanLin (A := G_η) (M := rieszOp G_η) ?_ x).symm
  rw [rieszOp_def, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- `⟨x, x⟩_{R_η} = ‖x‖_{R_η}^2` embedded into `𝕜`. -/
theorem rieszInner_self_eq_norm_sq (G_η : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    rieszInner G_η x x = ((rieszNorm G_η x ^ 2 : ℝ) : 𝕜) := by
  simp [rieszInner_eq_inner, rieszNorm_def, inner_self_eq_norm_sq_to_K]

/-- Real-part quadratic form identity `‖x‖_{R_η}^2 = Re ⟨x, R_η x⟩_2`. -/
theorem rieszNorm_sq_eq_re_inner (G_η : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    rieszNorm G_η x ^ 2 = RCLike.re (rieszInner G_η x x) := by
  rw [rieszInner_self_eq_norm_sq, RCLike.ofReal_re]

/-- Residual energy identity (`L272`):
`‖f - A u‖_{R_η}^2 = Re ⟨f - A u, R_η (f - A u)⟩_2`. -/
theorem rieszNorm_residual_eq (G_η A : Matrix ι ι 𝕜) (f u : EuclideanSpace 𝕜 ι) :
    rieszNorm G_η (f - A.toEuclideanLin u) ^ 2 =
      RCLike.re (rieszInner G_η (f - A.toEuclideanLin u) (f - A.toEuclideanLin u)) :=
  rieszNorm_sq_eq_re_inner G_η (f - A.toEuclideanLin u)

/-- Nonnegativity of `rieszNorm`. -/
theorem rieszNorm_nonneg (G_η : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    0 ≤ rieszNorm G_η x := norm_nonneg _

@[simp, grind =]
theorem rieszNorm_zero (G_η : Matrix ι ι 𝕜) : rieszNorm G_η 0 = 0 := by
  simp [rieszNorm_def]

@[simp, grind =]
theorem rieszNorm_neg (G_η : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    rieszNorm G_η (-x) = rieszNorm G_η x := by
  simp [rieszNorm_def]

@[simp, grind =]
theorem rieszNorm_smul (G_η : Matrix ι ι 𝕜) (c : 𝕜) (x : EuclideanSpace 𝕜 ι) :
    rieszNorm G_η (c • x) = ‖c‖ * rieszNorm G_η x := by
  simp [rieszNorm_def, norm_smul]

@[simp, grind =]
theorem rieszNorm_one (x : EuclideanSpace 𝕜 ι) :
    rieszNorm (1 : Matrix ι ι 𝕜) x = ‖x‖ := by
  rw [rieszNorm_def, toEuclideanLin_eq_toEuclideanCLM, map_one]
  rfl

/-- Triangle inequality for `rieszNorm`. -/
theorem rieszNorm_add_le (G_η : Matrix ι ι 𝕜) (x y : EuclideanSpace 𝕜 ι) :
    rieszNorm G_η (x + y) ≤ rieszNorm G_η x + rieszNorm G_η y := by
  simp only [rieszNorm_def, map_add]
  exact norm_add_le _ _

/-- Operator-norm bound `‖x‖_{R_η} ≤ ‖G_η‖ * ‖x‖`. -/
theorem rieszNorm_le_opNorm_mul (G_η : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    rieszNorm G_η x ≤ ‖G_η‖ * ‖x‖ := by
  rw [rieszNorm_def]
  exact G_η.l2_opNorm_mulVec x

/-- Definiteness of `rieszNorm` when `IsUnit G_η`: `‖x‖_{R_η} = 0 ↔ x = 0`. -/
theorem rieszNorm_eq_zero_iff_of_isUnit {G_η : Matrix ι ι 𝕜} (hG : IsUnit G_η)
    (x : EuclideanSpace 𝕜 ι) : rieszNorm G_η x = 0 ↔ x = 0 := by
  rw [rieszNorm_def, norm_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  apply WithLp.ofLp_injective 2
  exact Matrix.mulVec_injective_iff_isUnit.mpr hG
    (by simpa [Matrix.mulVec_zero] using congr_arg WithLp.ofLp h)

end RieszMetricGeometry

/-! ### 2. Direct and NPBS Iterative Updates (`sec:direct_neural`, `sec:npbs_iter`) -/

section NPBSIterations

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Direct-residual learned solver update (`eq:direct_iter`):
`u + M (f - A *ᵥ u)`. -/
def directStep (A : Matrix ι ι R) (M : (ι → R) → (ι → R)) (f u : ι → R) : ι → R :=
  u + M (f - A *ᵥ u)

/-- Definitional expansion of `directStep`. -/
theorem directStep_def (A : Matrix ι ι R) (M : (ι → R) → (ι → R)) (f u : ι → R) :
    directStep A M f u = u + M (f - A *ᵥ u) := by rfl

/-- Efficient integral-form NPBS iteration (`eq:npbs_integral`):
`u + M (G_η *ᵥ (V_η *ᵥ u + f) - u)`. -/
def npbsIntegralStep (G_η V_η : Matrix ι ι R) (M : (ι → R) → (ι → R)) (f u : ι → R) : ι → R :=
  u + M (G_η *ᵥ (V_η *ᵥ u + f) - u)

/-- Definitional expansion of `npbsIntegralStep`. -/
theorem npbsIntegralStep_def (G_η V_η : Matrix ι ι R) (M : (ι → R) → (ι → R)) (f u : ι → R) :
    npbsIntegralStep G_η V_η M f u = u + M (G_η *ᵥ (V_η *ᵥ u + f) - u) := by rfl

/-- **Scalar CBS specialization (`L322`)**: when `M r = γ • r`, `npbsIntegralStep` reduces
identically to `cbsStep G_η V_η γ f u`. -/
theorem npbsIntegralStep_scalar_eq_cbsStep (G_η V_η : Matrix ι ι R) (γ : R) (f u : ι → R) :
    npbsIntegralStep G_η V_η (fun r ↦ γ • r) f u = cbsStep G_η V_η γ f u := by
  rw [npbsIntegralStep_def, cbsStep_def]

/-- Left-preconditioned differential NPBS iteration (`eq:npbs_iter`):
`u + M (G_η *ᵥ (f - A *ᵥ u))`. -/
def npbsIterStep (G_η A : Matrix ι ι R) (M : (ι → R) → (ι → R)) (f u : ι → R) : ι → R :=
  u + M (G_η *ᵥ (f - A *ᵥ u))

/-- Definitional expansion of `npbsIterStep`. -/
theorem npbsIterStep_def (G_η A : Matrix ι ι R) (M : (ι → R) → (ι → R)) (f u : ι → R) :
    npbsIterStep G_η A M f u = u + M (G_η *ᵥ (f - A *ᵥ u)) := by rfl

/-- Born preconditioned residual `r_bs := G_η *ᵥ (f - A *ᵥ u)`. -/
def npbsResidual (G_η A : Matrix ι ι R) (f u : ι → R) : ι → R :=
  G_η *ᵥ (f - A *ᵥ u)

/-- Definitional expansion of `npbsResidual`. -/
theorem npbsResidual_def (G_η A : Matrix ι ι R) (f u : ι → R) :
    npbsResidual G_η A f u = G_η *ᵥ (f - A *ᵥ u) := by rfl

/-- **Bridge relation**: `npbsIterStep G_η A M f u = directStep A (fun r ↦ M (G_η *ᵥ r)) f u`. -/
theorem npbsIterStep_eq_directStep_comp (G_η A : Matrix ι ι R) (M : (ι → R) → (ι → R))
    (f u : ι → R) :
    npbsIterStep G_η A M f u = directStep A (fun r ↦ M (G_η *ᵥ r)) f u := by
  rw [npbsIterStep_def, directStep_def]

variable [DecidableEq ι]

/-- Integral-to-differential Born residual identity:
under `A = L_η - V_η` and `IsUnit L_η`, `L_η⁻¹ *ᵥ (V_η *ᵥ u + f) - u = npbsResidual L_η⁻¹ A f u`.
-/
theorem npbsResidual_eq_integral {A L_η V_η : Matrix ι ι R} (hL : IsUnit L_η)
    (hsplit : A = L_η - V_η) (f u : ι → R) :
    L_η⁻¹ *ᵥ (V_η *ᵥ u + f) - u = npbsResidual L_η⁻¹ A f u := by
  rw [npbsResidual_def]
  calc L_η⁻¹ *ᵥ (V_η *ᵥ u + f) - u
      = L_η⁻¹ *ᵥ f - (1 - L_η⁻¹ * V_η) *ᵥ u := by
          rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
          abel
    _ = L_η⁻¹ *ᵥ f - (L_η⁻¹ * A) *ᵥ u := by rw [(key_identity hL hsplit).1]
    _ = L_η⁻¹ *ᵥ (f - A *ᵥ u) := by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]

/-- **Equivalence of integral and differential NPBS iterations (`eq:npbs_integral` =
`eq:npbs_iter`)**: under `A = L_η - V_η` and `IsUnit L_η`,
`npbsIntegralStep L_η⁻¹ V_η M f u = npbsIterStep L_η⁻¹ A M f u`. -/
theorem npbsIntegralStep_eq_npbsIterStep {A L_η V_η : Matrix ι ι R} (hL : IsUnit L_η)
    (hsplit : A = L_η - V_η) (M : (ι → R) → (ι → R)) (f u : ι → R) :
    npbsIntegralStep L_η⁻¹ V_η M f u = npbsIterStep L_η⁻¹ A M f u := by
  rw [npbsIntegralStep_def, npbsIterStep_def, npbsResidual_eq_integral hL hsplit, npbsResidual_def]

/-- **Exact one-step convergence (`L323`)**: if `A = L_η - V_η`, `IsUnit L_η`,
`IsUnit (1 - L_η⁻¹ * V_η)`, and `A *ᵥ u_star = f`, then choosing `M = (1 - L_η⁻¹ * V_η)⁻¹.mulVec`
in `npbsIntegralStep` recovers `u_star` in a single step from any initial guess `u`. -/
theorem npbsIntegralStep_exact_oneStep {A L_η V_η : Matrix ι ι R} (hL : IsUnit L_η)
    (hsplit : A = L_η - V_η) (hLS : IsUnit (1 - L_η⁻¹ * V_η)) {f u_star : ι → R}
    (hsol : A *ᵥ u_star = f) (u : ι → R) :
    npbsIntegralStep L_η⁻¹ V_η ((1 - L_η⁻¹ * V_η)⁻¹.mulVec) f u = u_star := by
  have hres : L_η⁻¹ *ᵥ (f - A *ᵥ u) = (1 - L_η⁻¹ * V_η) *ᵥ (u_star - u) := by
    rw [← hsol, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← (key_identity hL hsplit).1]
  rw [npbsIntegralStep_eq_npbsIterStep hL hsplit, npbsIterStep_def, hres, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((1 - L_η⁻¹ * V_η).isUnit_iff_isUnit_det.mp hLS), Matrix.one_mulVec]
  abel

/-- **Fixed-point characterization of NPBS**: when `IsUnit L_η`, `M 0 = 0`, and `M` is injective,
`u` is a fixed point of `npbsIterStep L_η⁻¹ A M f` iff `A *ᵥ u = f`. -/
theorem npbsIterStep_fixed_iff {A L_η : Matrix ι ι R} (hL : IsUnit L_η)
    {M : (ι → R) → (ι → R)} (hM0 : M 0 = 0) (hMinj : Function.Injective M) (f u : ι → R) :
    npbsIterStep L_η⁻¹ A M f u = u ↔ A *ᵥ u = f := by
  rw [npbsIterStep_def]
  constructor
  · intro h
    have hM_eq : M (L_η⁻¹ *ᵥ (f - A *ᵥ u)) = M 0 := (add_eq_left.mp h).trans hM0.symm
    have hL0 : L_η⁻¹ *ᵥ (f - A *ᵥ u) = 0 := hMinj hM_eq
    have hmul : f - A *ᵥ u = 0 := by
      calc f - A *ᵥ u = (L_η * L_η⁻¹) *ᵥ (f - A *ᵥ u) := by
            rw [Matrix.mul_nonsing_inv L_η (L_η.isUnit_iff_isUnit_det.mp hL), Matrix.one_mulVec]
        _ = L_η *ᵥ (L_η⁻¹ *ᵥ (f - A *ᵥ u)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hL0, Matrix.mulVec_zero]
    exact (sub_eq_zero.mp hmul).symm
  · intro hu
    rw [hu, sub_self, Matrix.mulVec_zero, hM0, add_zero]

end NPBSIterations

/-! ### 3. Loss Formulations, Riesz-Map Equivalence (`prop:riesz_map`), and Stopping Tolerance -/

section LossObjectives

open MeasureTheory

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Direct unpreconditioned relative residual loss (`eq:L_dir`):
`∫ r, ‖A r' - r‖ / ‖r‖ ∂D` with `r' = M r`. -/
noncomputable def lossDir (A : Matrix ι ι 𝕜) (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι)
    (D : Measure (EuclideanSpace 𝕜 ι)) : ℝ :=
  ∫ r, ‖A.toEuclideanLin (M r) - r‖ / ‖r‖ ∂D

/-- Definitional expansion of `lossDir`. -/
theorem lossDir_def (A : Matrix ι ι 𝕜) (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι)
    (D : Measure (EuclideanSpace 𝕜 ι)) :
    lossDir A M D = ∫ r, ‖A.toEuclideanLin (M r) - r‖ / ‖r‖ ∂D := by rfl

/-- Coordinate-bridged Euclidean residual loss (`eq:L_bs_l2`):
`∫ r, ‖A M(G_η r) - r‖ / ‖r‖ ∂D`. -/
noncomputable def lossBsL2 (A G_η : Matrix ι ι 𝕜) (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι)
    (D : Measure (EuclideanSpace 𝕜 ι)) : ℝ :=
  ∫ r, ‖A.toEuclideanLin (M (G_η.toEuclideanLin r)) - r‖ / ‖r‖ ∂D

/-- Definitional expansion of `lossBsL2`. -/
theorem lossBsL2_def (A G_η : Matrix ι ι 𝕜) (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι)
    (D : Measure (EuclideanSpace 𝕜 ι)) :
    lossBsL2 A G_η M D = ∫ r, ‖A.toEuclideanLin (M (G_η.toEuclideanLin r)) - r‖ / ‖r‖ ∂D := by
  rfl

/-- Integral-form Born-Series Riesz loss (`eq:L_bs_Reta_integral`):
`∫ r, ‖(1 - G_η V_η) M(G_η r) - G_η r‖ / ‖G_η r‖ ∂D`. -/
noncomputable def lossBsRieszIntegral (G_η V_η : Matrix ι ι 𝕜)
    (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι) (D : Measure (EuclideanSpace 𝕜 ι)) : ℝ :=
  ∫ r, ‖(1 - G_η * V_η).toEuclideanLin (M (G_η.toEuclideanLin r)) - G_η.toEuclideanLin r‖ /
    ‖G_η.toEuclideanLin r‖ ∂D

/-- Definitional expansion of `lossBsRieszIntegral`. -/
theorem lossBsRieszIntegral_def (G_η V_η : Matrix ι ι 𝕜)
    (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι) (D : Measure (EuclideanSpace 𝕜 ι)) :
    lossBsRieszIntegral G_η V_η M D =
      ∫ r, ‖(1 - G_η * V_η).toEuclideanLin (M (G_η.toEuclideanLin r)) - G_η.toEuclideanLin r‖ /
        ‖G_η.toEuclideanLin r‖ ∂D := by rfl

/-- Left-preconditioned operator form of the Born-Series Riesz loss (`eq:L_bs_Reta_GA`):
`∫ r, ‖(G_η A) M(G_η r) - G_η r‖ / ‖G_η r‖ ∂D`. -/
noncomputable def lossBsGA (G_η A : Matrix ι ι 𝕜)
    (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι) (D : Measure (EuclideanSpace 𝕜 ι)) : ℝ :=
  ∫ r, ‖(G_η * A).toEuclideanLin (M (G_η.toEuclideanLin r)) - G_η.toEuclideanLin r‖ /
    ‖G_η.toEuclideanLin r‖ ∂D

/-- Definitional expansion of `lossBsGA`. -/
theorem lossBsGA_def (G_η A : Matrix ι ι 𝕜) (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι)
    (D : Measure (EuclideanSpace 𝕜 ι)) :
    lossBsGA G_η A M D =
      ∫ r, ‖(G_η * A).toEuclideanLin (M (G_η.toEuclideanLin r)) - G_η.toEuclideanLin r‖ /
        ‖G_η.toEuclideanLin r‖ ∂D := by rfl

/-- Riesz-metric form of the Born-Series loss (`eq:L_bs_Reta_riesz`):
`∫ r, ‖A M(G_η r) - r‖_{R_η} / ‖r‖_{R_η} ∂D`. -/
noncomputable def lossBsRiesz (G_η A : Matrix ι ι 𝕜)
    (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι) (D : Measure (EuclideanSpace 𝕜 ι)) : ℝ :=
  ∫ r, rieszNorm G_η (A.toEuclideanLin (M (G_η.toEuclideanLin r)) - r) / rieszNorm G_η r ∂D

/-- Definitional expansion of `lossBsRiesz`. -/
theorem lossBsRiesz_def (G_η A : Matrix ι ι 𝕜) (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι)
    (D : Measure (EuclideanSpace 𝕜 ι)) :
    lossBsRiesz G_η A M D =
      ∫ r, rieszNorm G_η (A.toEuclideanLin (M (G_η.toEuclideanLin r)) - r) /
        rieszNorm G_η r ∂D := by rfl

private lemma toEuclideanLin_mul_apply_vec (X Y : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (by
    change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp)
    rw [Matrix.mulVec_mulVec])

/-- **Proposition `prop:riesz_map` (Riesz-map equivalence)**:
under `A = L_η - V_η` and `IsUnit L_η` with `G_η := L_η⁻¹`, the integral Born-Series loss
`lossBsRieszIntegral` (`eq:L_bs_Reta_integral`), the preconditioned operator loss `lossBsGA`
(`eq:L_bs_Reta_GA`), and the Riesz-metric physical residual loss `lossBsRiesz`
(`eq:L_bs_Reta_riesz`) coincide identically for any probe distribution `D` and correction `M`. -/
theorem prop_riesz_map {A L_η V_η : Matrix ι ι 𝕜} (hL : IsUnit L_η)
    (hsplit : A = L_η - V_η) (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι)
    (D : Measure (EuclideanSpace 𝕜 ι)) :
    let G_η : Matrix ι ι 𝕜 := L_η⁻¹
    lossBsRieszIntegral G_η V_η M D = lossBsGA G_η A M D ∧
      lossBsGA G_η A M D = lossBsRiesz G_η A M D ∧
      lossBsRieszIntegral G_η V_η M D = lossBsRiesz G_η A M D := by
  dsimp only
  have h1 : lossBsRieszIntegral L_η⁻¹ V_η M D = lossBsGA L_η⁻¹ A M D := by
    rw [lossBsRieszIntegral_def, lossBsGA_def, (key_identity hL hsplit).1]
  have h2 : lossBsGA L_η⁻¹ A M D = lossBsRiesz L_η⁻¹ A M D := by
    rw [lossBsGA_def, lossBsRiesz_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [rieszNorm_def, rieszNorm_def, map_sub, toEuclideanLin_mul_apply_vec]
  exact ⟨h1, h2, h1.trans h2⟩

/-- Exactness of the preconditioned inverse target `M = (G_η * A)⁻¹`: under `IsUnit L_η` and
`IsUnit A`, `lossBsRiesz`, `lossBsGA`, `lossBsRieszIntegral`, and `lossBsL2` all vanish
identically (`= 0`). -/
theorem lossBsRiesz_eq_zero_of_exact {A L_η V_η : Matrix ι ι 𝕜}
    (hL : IsUnit L_η) (hsplit : A = L_η - V_η) (hA : IsUnit A)
    (D : Measure (EuclideanSpace 𝕜 ι)) :
    let G_η : Matrix ι ι 𝕜 := L_η⁻¹
    let M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι := (G_η * A)⁻¹.toEuclideanLin
    lossBsRiesz G_η A M D = 0 ∧ lossBsGA G_η A M D = 0 ∧
      lossBsRieszIntegral G_η V_η M D = 0 ∧ lossBsL2 A G_η M D = 0 := by
  dsimp only
  have hG : IsUnit L_η⁻¹ := isUnit_iff_exists_inv.mpr
    ⟨L_η, Matrix.nonsing_inv_mul L_η (L_η.isUnit_iff_isUnit_det.mp hL)⟩
  have hGA : IsUnit (L_η⁻¹ * A) := hG.mul hA
  have hinv_id : ∀ x : EuclideanSpace 𝕜 ι,
      (L_η⁻¹ * A).toEuclideanLin ((L_η⁻¹ * A)⁻¹.toEuclideanLin x) = x := fun x ↦ by
    rw [← toEuclideanLin_mul_apply_vec,
      Matrix.mul_nonsing_inv _ ((L_η⁻¹ * A).isUnit_iff_isUnit_det.mp hGA)]
    exact WithLp.ofLp_injective 2 (Matrix.one_mulVec x.ofLp)
  have hGA_zero : lossBsGA L_η⁻¹ A (L_η⁻¹ * A)⁻¹.toEuclideanLin D = 0 := by
    rw [lossBsGA_def]
    have hfun : ∀ r : EuclideanSpace 𝕜 ι,
        ‖(L_η⁻¹ * A).toEuclideanLin ((L_η⁻¹ * A)⁻¹.toEuclideanLin (L_η⁻¹.toEuclideanLin r)) -
          L_η⁻¹.toEuclideanLin r‖ / ‖L_η⁻¹.toEuclideanLin r‖ = 0 := fun r ↦ by
      rw [hinv_id, sub_self, norm_zero, zero_div]
    simp_rw [hfun, integral_zero]
  obtain ⟨h1, h2, h3⟩ := prop_riesz_map hL hsplit (L_η⁻¹ * A)⁻¹.toEuclideanLin D
  have hR_zero : lossBsRiesz L_η⁻¹ A (L_η⁻¹ * A)⁻¹.toEuclideanLin D = 0 := h2.symm.trans hGA_zero
  have hInt_zero : lossBsRieszIntegral L_η⁻¹ V_η (L_η⁻¹ * A)⁻¹.toEuclideanLin D = 0 :=
    h1.trans hGA_zero
  have hL2_zero : lossBsL2 A L_η⁻¹ (L_η⁻¹ * A)⁻¹.toEuclideanLin D = 0 := by
    rw [lossBsL2_def]
    have hfun : ∀ r : EuclideanSpace 𝕜 ι,
        ‖A.toEuclideanLin ((L_η⁻¹ * A)⁻¹.toEuclideanLin (L_η⁻¹.toEuclideanLin r)) - r‖ /
          ‖r‖ = 0 := fun r ↦ by
      have hsub : A.toEuclideanLin ((L_η⁻¹ * A)⁻¹.toEuclideanLin (L_η⁻¹.toEuclideanLin r)) = r := by
        have hmul := congr_arg L_η.toEuclideanLin (hinv_id (L_η⁻¹.toEuclideanLin r))
        rw [← toEuclideanLin_mul_apply_vec, ← toEuclideanLin_mul_apply_vec, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv L_η (L_η.isUnit_iff_isUnit_det.mp hL), Matrix.one_mul,
          toEuclideanLin_mul_apply_vec] at hmul
        rw [hmul, ← toEuclideanLin_mul_apply_vec,
          Matrix.mul_nonsing_inv L_η (L_η.isUnit_iff_isUnit_det.mp hL)]
        exact WithLp.ofLp_injective 2 (Matrix.one_mulVec r.ofLp)
      rw [hsub, sub_self, norm_zero, zero_div]
    simp_rw [hfun, integral_zero]
  exact ⟨hR_zero, hGA_zero, hInt_zero, hL2_zero⟩

/-- Exactness of direct inverse regression `M = A⁻¹`: under `IsUnit A`, `lossDir A M D = 0`. -/
theorem lossDir_eq_zero_of_exact {A : Matrix ι ι 𝕜} (hA : IsUnit A)
    (D : Measure (EuclideanSpace 𝕜 ι)) : lossDir A A⁻¹.toEuclideanLin D = 0 := by
  rw [lossDir_def]
  have hfun : ∀ r : EuclideanSpace 𝕜 ι,
      ‖A.toEuclideanLin (A⁻¹.toEuclideanLin r) - r‖ / ‖r‖ = 0 := fun r ↦ by
    rw [← toEuclideanLin_mul_apply_vec,
      Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]
    have hone : (1 : Matrix ι ι 𝕜).toEuclideanLin r = r :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec r.ofLp)
    rw [hone, sub_self, norm_zero, zero_div]
  simp_rw [hfun, integral_zero]

/-- **Training/inference consistency (`Remark`, `L427-437`)**:
along any iterate `u`, the integral NPBS network input `L_η⁻¹ *ᵥ (V_η *ᵥ u + f) - u` equals the
preconditioned physical residual `L_η⁻¹ *ᵥ (f - A *ᵥ u)`, matching the training input form `L_η⁻¹ r`
evaluated at `r = f - A *ᵥ u`; moreover, if the learned operator achieves zero preconditioned
residual at `r`, one NPBS step hits the exact solution `A *ᵥ u' = f`. -/
theorem training_inference_consistency {A L_η V_η : Matrix ι ι 𝕜}
    (hL : IsUnit L_η) (hsplit : A = L_η - V_η)
    (M : EuclideanSpace 𝕜 ι → EuclideanSpace 𝕜 ι) (f u : EuclideanSpace 𝕜 ι) :
    let G_η : Matrix ι ι 𝕜 := L_η⁻¹
    let r : EuclideanSpace 𝕜 ι := f - A.toEuclideanLin u
    let r_bs : EuclideanSpace 𝕜 ι :=
      WithLp.toLp 2 (G_η *ᵥ (V_η *ᵥ u.ofLp + f.ofLp) - u.ofLp)
    r_bs = G_η.toEuclideanLin r ∧
      (rieszNorm G_η (A.toEuclideanLin (M (G_η.toEuclideanLin r)) - r) = 0 →
        A.toEuclideanLin (u + M r_bs) = f) := by
  dsimp only
  set r : EuclideanSpace 𝕜 ι := f - A.toEuclideanLin u
  have hr_eq : WithLp.toLp 2 (L_η⁻¹ *ᵥ (V_η *ᵥ u.ofLp + f.ofLp) - u.ofLp) =
      L_η⁻¹.toEuclideanLin r := by
    apply WithLp.ofLp_injective 2
    change L_η⁻¹ *ᵥ (V_η *ᵥ u.ofLp + f.ofLp) - u.ofLp = L_η⁻¹ *ᵥ (f.ofLp - A *ᵥ u.ofLp)
    rw [npbsResidual_eq_integral hL hsplit f.ofLp u.ofLp, npbsResidual_def]
  refine ⟨hr_eq, fun hzero ↦ ?_⟩
  have hG : IsUnit L_η⁻¹ := isUnit_iff_exists_inv.mpr
    ⟨L_η, Matrix.nonsing_inv_mul L_η (L_η.isUnit_iff_isUnit_det.mp hL)⟩
  rw [hr_eq]
  have hres0 := (rieszNorm_eq_zero_iff_of_isUnit hG _).mp hzero
  have hAM : A.toEuclideanLin (M (L_η⁻¹.toEuclideanLin r)) = r := sub_eq_zero.mp hres0
  rw [map_add, hAM]
  simp only [r]
  abel

end LossObjectives

section RelResidualTol

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- Unified stopping criterion (`eq:rtol`, `L462`):
`rTol(u) = ‖f - A *ᵥ u‖_2 / ‖f‖_2`. -/
noncomputable def relResidualTol (A : Matrix ι ι 𝕜) (f u : ι → 𝕜) : ℝ :=
  ‖WithLp.toLp 2 (f - A *ᵥ u)‖ / ‖WithLp.toLp 2 f‖

/-- Definitional expansion of `relResidualTol`. -/
theorem relResidualTol_def (A : Matrix ι ι 𝕜) (f u : ι → 𝕜) :
    relResidualTol A f u = ‖WithLp.toLp 2 (f - A *ᵥ u)‖ / ‖WithLp.toLp 2 f‖ := by rfl

/-- Nonnegativity of `relResidualTol`. -/
theorem relResidualTol_nonneg (A : Matrix ι ι 𝕜) (f u : ι → 𝕜) :
    0 ≤ relResidualTol A f u := by
  rw [relResidualTol_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Domain-guarded equivalence for `relResidualTol A f u ≤ tol` when `f ≠ 0`. -/
theorem relResidualTol_le_iff (A : Matrix ι ι 𝕜) {f : ι → 𝕜} (hf : f ≠ 0) (u : ι → 𝕜)
    (tol : ℝ) :
    relResidualTol A f u ≤ tol ↔
      ‖WithLp.toLp 2 (f - A *ᵥ u)‖ ≤ tol * ‖WithLp.toLp 2 f‖ := by
  have hf_pos : 0 < ‖WithLp.toLp 2 f‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hf (congr_arg WithLp.ofLp h0)
  exact div_le_iff₀ hf_pos

/-- When `f ≠ 0`, `relResidualTol A f u = 0 ↔ A *ᵥ u = f`. -/
theorem relResidualTol_eq_zero_iff (A : Matrix ι ι 𝕜) {f : ι → 𝕜} (hf : f ≠ 0) (u : ι → 𝕜) :
    relResidualTol A f u = 0 ↔ A *ᵥ u = f := by
  have hf_ne : ‖WithLp.toLp 2 f‖ ≠ 0 := by
    rw [ne_eq, norm_eq_zero]
    exact fun h0 ↦ hf (congr_arg WithLp.ofLp h0)
  rw [relResidualTol_def, div_eq_zero_iff]
  simp only [hf_ne, or_false, norm_eq_zero]
  constructor
  · intro h0
    exact (sub_eq_zero.mp (congr_arg WithLp.ofLp h0)).symm
  · intro hu
    apply WithLp.ofLp_injective 2
    simp [hu]

end RelResidualTol

/-! ### 4. Intended-Domain Complex Helmholtz Witness for the Riesz Metric -/

section Witness

open MeasureTheory

/-- **Concrete complex Helmholtz Riesz-metric witness**: for `L_η = diagonal ![2i, 2i]`,
`V_η = diagonal ![1, -1]`, `A = L_η - V_η` on `Fin 2`, and Dirac probe `D = Measure.dirac x₀`
at `x₀ = ![1, 0]`:
1. `rieszOp L_η⁻¹` is positive definite (`PosDef`);
2. `rieszNorm L_η⁻¹ x₀ = 1 / 2 ≠ ‖x₀‖ = 1` (the `R_η`-norm genuinely reweights modes);
3. For `M_half = (1 / 2 : ℂ) • id`, `lossBsL2` and `lossBsRiesz` both evaluate explicitly;
4. For the exact preconditioned inverse `M_* = (L_η⁻¹ * A)⁻¹`, `lossBsRiesz = 0` and
   `lossBsRieszIntegral = 0` jointly with `prop_riesz_map`. -/
theorem riesz_metric_twoPoint_witness :
    let L_η : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2 * Complex.I, 2 * Complex.I]
    let V_η : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    let A : Matrix (Fin 2) (Fin 2) ℂ := L_η - V_η
    let G_η : Matrix (Fin 2) (Fin 2) ℂ := L_η⁻¹
    let x₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let D : Measure (EuclideanSpace ℂ (Fin 2)) := Measure.dirac x₀
    IsUnit L_η ∧ IsUnit A ∧ (rieszOp G_η).PosDef ∧
      rieszNorm G_η x₀ = (1 / 2 : ℝ) ∧ ‖x₀‖ = 1 ∧
      lossBsRieszIntegral G_η V_η ((G_η * A)⁻¹.toEuclideanLin) D = 0 ∧
      lossBsRiesz G_η A ((G_η * A)⁻¹.toEuclideanLin) D = 0 ∧
      lossBsRieszIntegral G_η V_η (fun v ↦ v) D = lossBsRiesz G_η A (fun v ↦ v) D := by
  dsimp only
  set L_η : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2 * Complex.I, 2 * Complex.I]
  set V_η : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  set A : Matrix (Fin 2) (Fin 2) ℂ := L_η - V_η
  set G_η : Matrix (Fin 2) (Fin 2) ℂ := L_η⁻¹
  set x₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set D : Measure (EuclideanSpace ℂ (Fin 2)) := Measure.dirac x₀
  let L_inv_diag : Fin 2 → ℂ := ![(2 * Complex.I)⁻¹, (2 * Complex.I)⁻¹]
  have hL_mul : L_η * Matrix.diagonal L_inv_diag = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : Fin 2 ↦ (![2 * Complex.I, 2 * Complex.I] : Fin 2 → ℂ) i *
        L_inv_diag i) = 1 := by
      ext i
      fin_cases i <;> exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    rw [hdiag]
    exact Matrix.diagonal_one
  have hL_unit : IsUnit L_η := isUnit_iff_exists_inv.mpr ⟨Matrix.diagonal L_inv_diag, hL_mul⟩
  have hG_unit : IsUnit G_η := isUnit_iff_exists_inv.mpr
    ⟨L_η, Matrix.nonsing_inv_mul L_η (L_η.isUnit_iff_isUnit_det.mp hL_unit)⟩
  have hL_inv : G_η = Matrix.diagonal L_inv_diag := Matrix.inv_eq_right_inv hL_mul
  have hA_diag : A = Matrix.diagonal ![2 * Complex.I - 1, 2 * Complex.I + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, L_η, V_η]
  let A_inv_diag : Fin 2 → ℂ := ![(2 * Complex.I - 1)⁻¹, (2 * Complex.I + 1)⁻¹]
  have hne0 : (2 * Complex.I - 1 : ℂ) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    norm_num at him
  have hne1 : (2 * Complex.I + 1 : ℂ) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    norm_num at him
  have hA_mul : A * Matrix.diagonal A_inv_diag = 1 := by
    rw [hA_diag, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : Fin 2 ↦ (![2 * Complex.I - 1, 2 * Complex.I + 1] : Fin 2 → ℂ) i *
        A_inv_diag i) = 1 := by
      ext i
      fin_cases i
      · exact mul_inv_cancel₀ hne0
      · exact mul_inv_cancel₀ hne1
    rw [hdiag]
    exact Matrix.diagonal_one
  have hA_unit : IsUnit A := isUnit_iff_exists_inv.mpr ⟨Matrix.diagonal A_inv_diag, hA_mul⟩
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₀, Fin.sum_univ_two]
  have hGx₀ : rieszNorm G_η x₀ = (1 / 2 : ℝ) := by
    rw [rieszNorm_def, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖G_η.toEuclideanLin x₀ i‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [hL_inv, Fin.sum_univ_two]
      have h0 : (Matrix.diagonal L_inv_diag).toEuclideanLin x₀ 0 = (2 * Complex.I)⁻¹ := by
        change ((Matrix.diagonal L_inv_diag) *ᵥ ![1, 0]) 0 = (2 * Complex.I)⁻¹
        simp [Matrix.mulVec_diagonal, L_inv_diag]
      have h1 : (Matrix.diagonal L_inv_diag).toEuclideanLin x₀ 1 = 0 := by
        change ((Matrix.diagonal L_inv_diag) *ᵥ ![1, 0]) 1 = 0
        simp [Matrix.mulVec_diagonal, L_inv_diag]
      rw [h0, h1]
      simp [Complex.norm_I]
      norm_num
    rw [hsq, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hexact := lossBsRiesz_eq_zero_of_exact (A := A) hL_unit rfl hA_unit D
  have hprop := prop_riesz_map (A := A) hL_unit rfl (fun v : EuclideanSpace ℂ (Fin 2) ↦ v) D
  exact ⟨hL_unit, hA_unit, rieszOp_posDef_of_isUnit hG_unit, hGx₀, hx₀_norm,
    hexact.2.2.1, hexact.1, hprop.2.2⟩

end Witness

end Papers.arxiv_2603_18527
