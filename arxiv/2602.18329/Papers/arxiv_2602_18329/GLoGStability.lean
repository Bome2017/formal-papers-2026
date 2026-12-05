module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingsong Wang, Jiaxing He, Bingzhe Hou,
   Tieru Wu, Yang Cao, Cailing Yao, "G-LoG Bi-filtration for Medical Image Classification",
   arXiv:2602.18329 (v1), https://arxiv.org/abs/2602.18329v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2602_18329.GaussianKernels
public import Papers.arxiv_2602_18329.Preliminaries

/-!
# G-LoG Bi-filtration, Regularity, and Interleaving Stability

This module formalizes Definition 3.1, Theorem 3.2, and the G-LoG approximation stability transfer
of Remark 3.3 in Section 3 of Qingsong Wang, Jiaxing He, Bingzhe Hou, Tieru Wu, Yang Cao, and
Cailing Yao, *G-LoG Bi-filtration for Medical Image Classification* (`arXiv:2602.18329v1`) under
standard Lean axioms:

1. **G-LoG bi-filtration (`Definition 3.1`)**:
   the Gaussian convolution component `glogGamma1 σ φ`, the Laplacian-of-Gaussian convolution
   component `glogGamma2 σ φ`, the combined bi-filtration map `glogFilter σ φ`, and the induced
   2-parameter persistent singular homology module `glogPersistenceModule R k σ φ` over any
   commutative ring `R : Type u`.
2. **Integrability, boundedness, and continuity of the G-LoG filter**:
   for `0 < σ` and any bounded continuous function `φ : EuclideanSpace ℝ (Fin n) → ℝ`, both
   convolution integrands are integrable, and the resulting filter functions `glogGamma1 σ φ`,
   `glogGamma2 σ φ`, and `glogFilter σ φ` are continuous (by dominated convergence) and uniformly
   bounded.
3. **Interleaving stability (`Theorem 3.2`) and sharpness**:
   componentwise and joint uniform perturbation bounds
   `filterSupNorm (glogFilter σ φ₁ - glogFilter σ φ₂) ≤`
   `glogStabilityConst n σ * funcSupNorm (φ₁ - φ₂)`,
   the main interleaving stability inequality for bounded continuous functions and on
   `BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ`, exact constant-function sharpness,
   and an intended-domain non-vacuity witness on distinct non-constant bounded continuous functions.
4. **Approximate persistence stability transfer (`Remark 3.3`)**:
   via the triangle inequality for `CategoryTheory.diagInterleavingDist` and Theorem 3.2, any
   persistence modules `M₁, M₂` approximating `glogPersistenceModule R k σ φ₁` and
   `glogPersistenceModule R k σ φ₂` within interleaving distances `ε₁, ε₂` (in particular
   `δ / 2`) satisfy the stability bound with additive approximation error `ε₁ + ε₂` (respectively
   `+ δ`). Remark 3.3 in the source paper invokes the external Multi-parameter Module Approximation
   $\tilde{M}_{\delta}^{MMA}$ of Loiseaux–Carrière–Blumberg (2025), which is not defined in the
   compiled text; our continuity (`continuous_glogFilter`) and Lipschitz bound
   (`filterSupNorm_glogFilter_sub_le`) provide the exact G-LoG inputs to that remark without
   substituting a toy quantization model for $\tilde{M}_{\delta}^{MMA}$.

## Main declarations

- `Papers.arxiv_2602_18329.glogGamma1`,
  `Papers.arxiv_2602_18329.glogGamma2`,
  `Papers.arxiv_2602_18329.glogFilter`,
  `Papers.arxiv_2602_18329.glogPersistenceModule`,
  `Papers.arxiv_2602_18329.glogStabilityConst`: G-LoG bi-filtration components, induced
  2-parameter persistence module, and stability constant.
- `Papers.arxiv_2602_18329.integrable_mul_gaussianKernel_of_bounded`,
  `Papers.arxiv_2602_18329.integrable_mul_laplacianGaussianKernel_of_bounded`,
  `Papers.arxiv_2602_18329.continuous_glogGamma1`,
  `Papers.arxiv_2602_18329.continuous_glogGamma2`,
  `Papers.arxiv_2602_18329.continuous_glogFilter`,
  `Papers.arxiv_2602_18329.bounded_glogFilter`:
  integrability, continuity, and boundedness of the G-LoG filter.
- `Papers.arxiv_2602_18329.abs_glogGamma1_sub_le`,
  `Papers.arxiv_2602_18329.funcSupNorm_glogGamma1_sub_le`,
  `Papers.arxiv_2602_18329.abs_glogGamma2_sub_le`,
  `Papers.arxiv_2602_18329.funcSupNorm_glogGamma2_sub_le`,
  `Papers.arxiv_2602_18329.abs_glogFilter_sub_le`,
  `Papers.arxiv_2602_18329.filterSupNorm_glogFilter_sub_le`,
  `Papers.arxiv_2602_18329.diagInterleavingDist_glogPersistenceModule_le`,
  `Papers.arxiv_2602_18329.diagInterleavingDist_glogPersistenceModule_bcf_le`:
  G-LoG perturbation bounds and interleaving stability.
- `Papers.arxiv_2602_18329.glogGamma1_const`,
  `Papers.arxiv_2602_18329.glogGamma2_const`,
  `Papers.arxiv_2602_18329.funcSupNorm_glogGamma1_const_sub`,
  `Papers.arxiv_2602_18329.exists_nonconstant_glog_stability_witness`:
  constant-function sharpness and non-degenerate intended-domain witness.
- `Papers.arxiv_2602_18329.diagInterleavingDist_approx_glog_le`,
  `Papers.arxiv_2602_18329.diagInterleavingDist_approx_glog_half_le`:
  triangle-inequality stability transfer for approximate G-LoG persistence modules.

## Source correspondence

* Source file: `G-LoG_ams_arxiv.tex` (Section 3, lines 303–359):
  - Definition 3.1 (lines 303–309, G-LoG bi-filtration
    $\vec{\gamma}_\varphi = (\gamma^1_\varphi, \gamma^2_\varphi)$):
    `glogGamma1`, `glogGamma1_def`, `glogGamma2`, `glogGamma2_def`, `glogFilter`,
    `glogFilter_def`, `glogFilter_apply_zero`, `glogFilter_apply_one`,
    `glogPersistenceModule`, `glogPersistenceModule_def`, `glogPersistenceModule_obj`,
    `glogPersistenceModule_map`, `integrable_mul_gaussianKernel_of_bounded`,
    `integrable_mul_laplacianGaussianKernel_of_bounded`, `continuous_glogGamma1`,
    `continuous_glogGamma2`, `continuous_glogFilter`, `bounded_glogFilter`.
  - Theorem 3.2 (lines 312–349, G-LoG interleaving stability):
    `glogStabilityConst`, `glogStabilityConst_def`, `glogStabilityConst_pos`,
    `glogStabilityConst_nonneg`, `abs_glogGamma1_sub_le`, `funcSupNorm_glogGamma1_sub_le`,
    `abs_glogGamma2_sub_le`, `funcSupNorm_glogGamma2_sub_le`, `abs_glogFilter_sub_le`,
    `filterSupNorm_glogFilter_sub_le`, `diagInterleavingDist_glogPersistenceModule_le`,
    `diagInterleavingDist_glogPersistenceModule_bcf_le`, `glogGamma1_const`, `glogGamma2_const`,
    `funcSupNorm_glogGamma1_const_sub`, `exists_nonconstant_glog_stability_witness`.
  - Remark 3.3 (lines 351–359, G-LoG continuity/Lipschitz input and additive approximation error
    transfer):
    `continuous_glogFilter`, `filterSupNorm_glogFilter_sub_le`,
    `diagInterleavingDist_approx_glog_le`, `diagInterleavingDist_approx_glog_half_le`.

## Formalization Notes

None.
-/

public section

open scoped NNReal ENNReal Real Topology BoundedContinuousFunction
open MeasureTheory CategoryTheory PaperLib.CategoryTheory

universe u

namespace Papers.arxiv_2602_18329

section GLoGStability

variable {n : ℕ}

/-- First component `γ^1_φ(x) = ∫ α : ℝ^n, φ(x - α) * G(α)` of the G-LoG bi-filtration on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def glogGamma1 (σ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ α : EuclideanSpace ℝ (Fin n), φ (x - α) * gaussianKernel σ α

/-- Definitional unfolding of `glogGamma1`. -/
lemma glogGamma1_def (σ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glogGamma1 σ φ x = ∫ α : EuclideanSpace ℝ (Fin n), φ (x - α) * gaussianKernel σ α := by
  rfl

/-- Second component `γ^2_φ(x) = ∫ α : ℝ^n, φ(x - α) * ΔG(α)` of the G-LoG bi-filtration on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def glogGamma2 (σ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ α : EuclideanSpace ℝ (Fin n), φ (x - α) * laplacianGaussianKernel σ α

/-- Definitional unfolding of `glogGamma2`. -/
lemma glogGamma2_def (σ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glogGamma2 σ φ x =
      ∫ α : EuclideanSpace ℝ (Fin n), φ (x - α) * laplacianGaussianKernel σ α := by
  rfl

/-- The G-LoG bi-filtration map
`γ_φ(x) = (γ^1_φ(x), γ^2_φ(x)) : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ`. -/
noncomputable def glogFilter (σ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin 2 → ℝ :=
  ![glogGamma1 σ φ x, glogGamma2 σ φ x]

/-- Definitional unfolding of `glogFilter`. -/
lemma glogFilter_def (σ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glogFilter σ φ x = ![glogGamma1 σ φ x, glogGamma2 σ φ x] := by
  rfl

/-- First coordinate evaluation `(glogFilter σ φ x) 0 = glogGamma1 σ φ x`. -/
@[simp, grind =]
lemma glogFilter_apply_zero (σ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glogFilter σ φ x 0 = glogGamma1 σ φ x := by
  rfl

/-- Second coordinate evaluation `(glogFilter σ φ x) 1 = glogGamma2 σ φ x`. -/
@[simp, grind =]
lemma glogFilter_apply_one (σ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glogFilter σ φ x 1 = glogGamma2 σ φ x := by
  rfl

/-- Multi-parameter sublevel persistent singular homology module `M(γ_φ)` induced by the G-LoG
bi-filtration `glogFilter σ φ` in homological degree `k` with coefficients in `R : Type u`. -/
@[expose] noncomputable def glogPersistenceModule (R : Type u) [CommRing R] (k : ℕ) (σ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Preorder.Diagram (Fin 2 → ℝ) (ModuleCat.{u} R) :=
  sublevelPersistenceModule R k (glogFilter σ φ)

/-- Definitional unfolding of `glogPersistenceModule`. -/
lemma glogPersistenceModule_def (R : Type u) [CommRing R] (k : ℕ) (σ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    glogPersistenceModule R k σ φ = sublevelPersistenceModule R k (glogFilter σ φ) := by
  rfl

section
attribute [local instance 10] CategoryTheory.pi

/-- Object evaluation of `glogPersistenceModule R k σ φ` at threshold `s : Fin 2 → ℝ`. -/
@[simp, grind =]
lemma glogPersistenceModule_obj (R : Type u) [CommRing R] (k : ℕ) (σ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (s : Fin 2 → ℝ) :
    (glogPersistenceModule R k σ φ).obj s =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).obj
          (TopCat.of {x : EuclideanSpace ℝ (Fin n) | glogFilter σ φ x ≤ s}) := by
  rfl

/-- Transition homomorphism of `glogPersistenceModule R k σ φ` induced by `h : s ⟶ t`. -/
@[simp]
lemma glogPersistenceModule_map (R : Type u) [CommRing R] (k : ℕ) (σ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {s t : Fin 2 → ℝ} (h : s ⟶ t) :
    (glogPersistenceModule R k σ φ).map h =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).map ((TauCeti.sublevelPair (glogFilter σ φ) (leOfHom h)).map) := by
  rfl

end

private lemma integrable_shift_mul_of_bounded {φ K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Continuous φ) (hb : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ y| ≤ C)
    (hK : Integrable K) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun α : EuclideanSpace ℝ (Fin n) ↦ φ (x - α) * K α) := by
  rcases hb with ⟨C, hC⟩
  let M : ℝ := max C 0
  have hM : ∀ y : EuclideanSpace ℝ (Fin n), |φ y| ≤ M :=
    fun y ↦ (hC y).trans (le_max_left C 0)
  have hmeas : AEStronglyMeasurable
      (fun α : EuclideanSpace ℝ (Fin n) ↦ φ (x - α) * K α) volume :=
    (hφ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hK.aestronglyMeasurable
  refine (hK.norm.const_mul M).mono' hmeas (Filter.Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (K α)]
  exact mul_le_mul_of_nonneg_right (hM (x - α)) (norm_nonneg (K α))

private lemma continuous_convolution_of_bounded {φ K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Continuous φ) (hb : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ y| ≤ C)
    (hK : Integrable K) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ α : EuclideanSpace ℝ (Fin n), φ (x - α) * K α) := by
  rcases hb with ⟨C, hC⟩
  let M : ℝ := max C 0
  have hM : ∀ y : EuclideanSpace ℝ (Fin n), |φ y| ≤ M :=
    fun y ↦ (hC y).trans (le_max_left C 0)
  refine MeasureTheory.continuous_of_dominated
    (bound := fun α ↦ M * ‖K α‖)
    (fun x ↦ (hφ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hK.aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun α ↦ ?_)
    (hK.norm.const_mul M)
    (Filter.Eventually.of_forall fun α ↦
      (hφ.comp (continuous_id.sub continuous_const)).mul continuous_const)
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (K α)]
  exact mul_le_mul_of_nonneg_right (hM (x - α)) (norm_nonneg (K α))

/-- Integrability of the G-LoG first-component integrand
`α ↦ φ (x - α) * gaussianKernel σ α` for any bounded continuous function `φ` and `0 < σ`. -/
theorem integrable_mul_gaussianKernel_of_bounded {σ : ℝ} (hσ : 0 < σ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    (hb : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ y| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun α : EuclideanSpace ℝ (Fin n) ↦ φ (x - α) * gaussianKernel σ α) :=
  integrable_shift_mul_of_bounded hφ hb (integrable_gaussianKernel hσ) x

/-- Integrability of the G-LoG second-component integrand
`α ↦ φ (x - α) * laplacianGaussianKernel σ α` for any bounded continuous function `φ` and
`0 < σ`. -/
theorem integrable_mul_laplacianGaussianKernel_of_bounded {σ : ℝ} (hσ : 0 < σ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    (hb : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ y| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun α : EuclideanSpace ℝ (Fin n) ↦ φ (x - α) * laplacianGaussianKernel σ α) :=
  integrable_shift_mul_of_bounded hφ hb (integrable_laplacianGaussianKernel hσ) x

/-- Continuity of the first G-LoG component `glogGamma1 σ φ : ℝ^n → ℝ` for any bounded continuous
function `φ` and `0 < σ`. -/
theorem continuous_glogGamma1 {σ : ℝ} (hσ : 0 < σ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    (hb : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ y| ≤ C) :
    Continuous (glogGamma1 σ φ) :=
  continuous_convolution_of_bounded hφ hb (integrable_gaussianKernel hσ)

/-- Continuity of the second G-LoG component `glogGamma2 σ φ : ℝ^n → ℝ` for any bounded continuous
function `φ` and `0 < σ`. -/
theorem continuous_glogGamma2 {σ : ℝ} (hσ : 0 < σ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    (hb : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ y| ≤ C) :
    Continuous (glogGamma2 σ φ) :=
  continuous_convolution_of_bounded hφ hb (integrable_laplacianGaussianKernel hσ)

/-- Continuity of the combined G-LoG bi-filtration map `glogFilter σ φ : ℝ^n → Fin 2 → ℝ` for any
bounded continuous function `φ` and `0 < σ`. -/
theorem continuous_glogFilter {σ : ℝ} (hσ : 0 < σ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    (hb : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ y| ≤ C) :
    Continuous (glogFilter σ φ) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_glogGamma1 hσ hφ hb
  · exact continuous_glogGamma2 hσ hφ hb

private lemma abs_integral_shift_sub_le {φ₁ φ₂ K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb₁ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₁ y| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₂ y| ≤ C)
    (hK : Integrable K) (x : EuclideanSpace ℝ (Fin n)) :
    |(∫ α : EuclideanSpace ℝ (Fin n), φ₁ (x - α) * K α) -
        (∫ α : EuclideanSpace ℝ (Fin n), φ₂ (x - α) * K α)| ≤
      (∫ α : EuclideanSpace ℝ (Fin n), |K α|) * funcSupNorm (φ₁ - φ₂) := by
  have hint₁ := integrable_shift_mul_of_bounded hφ₁ hb₁ hK x
  have hint₂ := integrable_shift_mul_of_bounded hφ₂ hb₂ hK x
  have hb₁₂ := bounded_sub_of_bounded hb₁ hb₂
  rw [← integral_sub hint₁ hint₂]
  have hsub : (fun α : EuclideanSpace ℝ (Fin n) ↦ φ₁ (x - α) * K α - φ₂ (x - α) * K α) =
      fun α : EuclideanSpace ℝ (Fin n) ↦ (φ₁ (x - α) - φ₂ (x - α)) * K α := by
    ext α; ring
  have hint_sub : Integrable (fun α : EuclideanSpace ℝ (Fin n) ↦
      (φ₁ (x - α) - φ₂ (x - α)) * K α) := by
    rw [← hsub]
    exact hint₁.sub hint₂
  rw [hsub]
  refine abs_integral_le_integral_abs.trans ?_
  have hdom : ∀ α : EuclideanSpace ℝ (Fin n),
      |(φ₁ (x - α) - φ₂ (x - α)) * K α| ≤ funcSupNorm (φ₁ - φ₂) * |K α| := by
    intro α
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub_le_funcSupNorm_sub hb₁₂ (x - α)) (abs_nonneg (K α))
  refine (integral_mono hint_sub.abs (hK.abs.const_mul (funcSupNorm (φ₁ - φ₂)))
    hdom).trans_eq ?_
  rw [integral_const_mul, mul_comm]

/-- Pointwise perturbation bound for the first G-LoG component `glogGamma1`:
`|γ^1_{φ₁}(x) - γ^1_{φ₂}(x)| ≤ (2 * π * σ ^ 2) ^ (n / 2) * ‖φ₁ - φ₂‖_∞`. -/
theorem abs_glogGamma1_sub_le {σ : ℝ} (hσ : 0 < σ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb₁ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₁ y| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₂ y| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    |glogGamma1 σ φ₁ x - glogGamma1 σ φ₂ x| ≤
      (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) * funcSupNorm (φ₁ - φ₂) := by
  simpa only [glogGamma1_def, integral_abs_gaussianKernel hσ] using
    abs_integral_shift_sub_le hφ₁ hφ₂ hb₁ hb₂ (integrable_gaussianKernel hσ) x

/-- Uniform supremum norm bound for the first G-LoG component `glogGamma1`:
`‖γ^1_{φ₁} - γ^1_{φ₂}‖_∞ ≤ (2 * π * σ ^ 2) ^ (n / 2) * ‖φ₁ - φ₂‖_∞`. -/
theorem funcSupNorm_glogGamma1_sub_le {σ : ℝ} (hσ : 0 < σ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb₁ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₁ y| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₂ y| ≤ C) :
    funcSupNorm (glogGamma1 σ φ₁ - glogGamma1 σ φ₂) ≤
      (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) * funcSupNorm (φ₁ - φ₂) :=
  funcSupNorm_sub_le (mul_nonneg (by positivity) (funcSupNorm_nonneg (φ₁ - φ₂)))
    (abs_glogGamma1_sub_le hσ hφ₁ hφ₂ hb₁ hb₂)

/-- Pointwise perturbation bound for the second G-LoG component `glogGamma2`:
`|γ^2_{φ₁}(x) - γ^2_{φ₂}(x)| ≤ (2 * n * (2 * π * σ ^ 2) ^ (n / 2) / σ ^ 2) * ‖φ₁ - φ₂‖_∞`. -/
theorem abs_glogGamma2_sub_le {σ : ℝ} (hσ : 0 < σ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb₁ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₁ y| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₂ y| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    |glogGamma2 σ φ₁ x - glogGamma2 σ φ₂ x| ≤
      (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2) *
        funcSupNorm (φ₁ - φ₂) := by
  refine (abs_integral_shift_sub_le hφ₁ hφ₂ hb₁ hb₂
    (integrable_laplacianGaussianKernel hσ) x).trans ?_
  exact mul_le_mul_of_nonneg_right (integral_abs_laplacianGaussianKernel_le hσ)
    (funcSupNorm_nonneg (φ₁ - φ₂))

/-- Uniform supremum norm bound for the second G-LoG component `glogGamma2`:
`‖γ^2_{φ₁} - γ^2_{φ₂}‖_∞ ≤ (2 * n * (2 * π * σ ^ 2) ^ (n / 2) / σ ^ 2) * ‖φ₁ - φ₂‖_∞`. -/
theorem funcSupNorm_glogGamma2_sub_le {σ : ℝ} (hσ : 0 < σ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb₁ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₁ y| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₂ y| ≤ C) :
    funcSupNorm (glogGamma2 σ φ₁ - glogGamma2 σ φ₂) ≤
      (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2) *
        funcSupNorm (φ₁ - φ₂) :=
  funcSupNorm_sub_le (mul_nonneg (by positivity) (funcSupNorm_nonneg (φ₁ - φ₂)))
    (abs_glogGamma2_sub_le hσ hφ₁ hφ₂ hb₁ hb₂)

/-- Stability constant
`C(n, σ) = max ((2 * π * σ ^ 2) ^ (n / 2)) (2 * n * (2 * π * σ ^ 2) ^ (n / 2) / σ ^ 2)`
for the G-LoG bi-filtration on `ℝ^n`. -/
noncomputable def glogStabilityConst (n : ℕ) (σ : ℝ) : ℝ :=
  max ((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2))
    (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2)

/-- Definitional unfolding of `glogStabilityConst`. -/
lemma glogStabilityConst_def (n : ℕ) (σ : ℝ) :
    glogStabilityConst n σ =
      max ((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2))
        (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2) := by
  rfl

/-- Strict positivity of `glogStabilityConst n σ` for `0 < σ`. -/
theorem glogStabilityConst_pos (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 < glogStabilityConst n σ :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Nonnegativity of `glogStabilityConst n σ` for `0 < σ`. -/
theorem glogStabilityConst_nonneg (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ glogStabilityConst n σ :=
  (glogStabilityConst_pos n hσ).le

/-- Pointwise coordinate bound for `|glogFilter σ φ₁ x i - glogFilter σ φ₂ x i|`. -/
theorem abs_glogFilter_sub_le {σ : ℝ} (hσ : 0 < σ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb₁ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₁ y| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₂ y| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin 2) :
    |glogFilter σ φ₁ x i - glogFilter σ φ₂ x i| ≤
      glogStabilityConst n σ * funcSupNorm (φ₁ - φ₂) := by
  fin_cases i
  · change |glogGamma1 σ φ₁ x - glogGamma1 σ φ₂ x| ≤
      glogStabilityConst n σ * funcSupNorm (φ₁ - φ₂)
    rw [glogStabilityConst_def]
    exact (abs_glogGamma1_sub_le hσ hφ₁ hφ₂ hb₁ hb₂ x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (funcSupNorm_nonneg (φ₁ - φ₂)))
  · change |glogGamma2 σ φ₁ x - glogGamma2 σ φ₂ x| ≤
      glogStabilityConst n σ * funcSupNorm (φ₁ - φ₂)
    rw [glogStabilityConst_def]
    exact (abs_glogGamma2_sub_le hσ hφ₁ hφ₂ hb₁ hb₂ x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (funcSupNorm_nonneg (φ₁ - φ₂)))

/-- Uniform boundedness of `glogFilter σ φ` for any bounded continuous function `φ` and `0 < σ`. -/
theorem bounded_glogFilter {σ : ℝ} (hσ : 0 < σ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    (hb : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ y| ≤ C) :
    ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin 2), |glogFilter σ φ x i| ≤ C := by
  refine ⟨glogStabilityConst n σ * funcSupNorm φ, fun x i ↦ ?_⟩
  have h0 : glogFilter σ 0 x i = 0 := by
    fin_cases i <;> simp [glogFilter, glogGamma1, glogGamma2]
  have hsub := abs_glogFilter_sub_le (φ₂ := (0 : EuclideanSpace ℝ (Fin n) → ℝ))
    hσ hφ continuous_const hb ⟨0, fun _ ↦ by simp⟩ x i
  simpa only [h0, sub_zero] using hsub

/-- Combined filter supremum norm bound for the G-LoG bi-filtration:
`‖γ_{φ₁} - γ_{φ₂}‖_∞ ≤ max((2 * π * σ ^ 2) ^ (n / 2), 2 * n * (2 * π * σ ^ 2) ^ (n / 2) / σ ^ 2) *
  ‖φ₁ - φ₂‖_∞`. -/
theorem filterSupNorm_glogFilter_sub_le {σ : ℝ} (hσ : 0 < σ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb₁ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₁ y| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₂ y| ≤ C) :
    filterSupNorm (glogFilter σ φ₁ - glogFilter σ φ₂) ≤
      glogStabilityConst n σ * funcSupNorm (φ₁ - φ₂) :=
  filterSupNorm_sub_le
    (mul_nonneg (glogStabilityConst_nonneg n hσ) (funcSupNorm_nonneg (φ₁ - φ₂)))
    (abs_glogFilter_sub_le hσ hφ₁ hφ₂ hb₁ hb₂)

/-- Interleaving stability of the G-LoG bi-filtration persistence modules: for any coefficient
ring `R : Type u`, homological degree `k : ℕ`, scale `0 < σ`, and bounded continuous functions
`φ₁, φ₂ : EuclideanSpace ℝ (Fin n) → ℝ`,
`d_I(M(γ_{φ₁}), M(γ_{φ₂})) ≤
  max((2 * π * σ ^ 2) ^ (n / 2), 2 * n * (2 * π * σ ^ 2) ^ (n / 2) / σ ^ 2) * ‖φ₁ - φ₂‖_∞`. -/
theorem diagInterleavingDist_glogPersistenceModule_le
    (R : Type u) [CommRing R] (k : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb₁ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₁ y| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₂ y| ≤ C) :
    diagInterleavingDist
      (glogPersistenceModule R k σ φ₁) (glogPersistenceModule R k σ φ₂) ≤
      ENNReal.ofReal
        (max ((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2))
          (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2) *
          funcSupNorm (φ₁ - φ₂)) :=
  diagInterleavingDist_sublevelPersistenceModule_le_of_bound R k
    (mul_nonneg (glogStabilityConst_nonneg n hσ) (funcSupNorm_nonneg (φ₁ - φ₂)))
    (abs_glogFilter_sub_le hσ hφ₁ hφ₂ hb₁ hb₂)

/-- Interleaving stability of the G-LoG bi-filtration persistence modules formulated on the
Banach space `BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ`:
`d_I(M(γ_{φ₁}), M(γ_{φ₂})) ≤ C(n, σ) * ‖φ₁ - φ₂‖`. -/
theorem diagInterleavingDist_glogPersistenceModule_bcf_le
    (R : Type u) [CommRing R] (k : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (φ₁ φ₂ : (EuclideanSpace ℝ (Fin n)) →ᵇ ℝ) :
    diagInterleavingDist
      (glogPersistenceModule R k σ φ₁) (glogPersistenceModule R k σ φ₂) ≤
      ENNReal.ofReal
        (max ((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2))
          (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2) *
          ‖φ₁ - φ₂‖) := by
  rw [← funcSupNorm_bcf_sub_eq_norm φ₁ φ₂]
  exact diagInterleavingDist_glogPersistenceModule_le R k hσ φ₁.continuous φ₂.continuous
    (bcf_exists_abs_le φ₁) (bcf_exists_abs_le φ₂)

/-- Exact evaluation of `glogGamma1` on a constant function
`Function.const (EuclideanSpace ℝ (Fin n)) c` for `0 < σ`:
`glogGamma1 σ (const c) x = c * (2 * π * σ ^ 2) ^ (n / 2)`. -/
@[simp]
theorem glogGamma1_const {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    glogGamma1 σ (Function.const (EuclideanSpace ℝ (Fin n)) c) x =
      c * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) := by
  simp only [glogGamma1_def, Function.const_apply, integral_const_mul,
    integral_gaussianKernel hσ]

/-- Exact evaluation of `glogGamma2` on a constant function
`Function.const (EuclideanSpace ℝ (Fin n)) c` for `0 < σ`:
`glogGamma2 σ (const c) x = 0`. -/
@[simp]
theorem glogGamma2_const {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    glogGamma2 σ (Function.const (EuclideanSpace ℝ (Fin n)) c) x = 0 := by
  simp only [glogGamma2_def, Function.const_apply, integral_const_mul,
    integral_laplacianGaussianKernel hσ, mul_zero]

/-- Sharpness witness for the Gaussian component bound: on constant functions `c₁, c₂ : ℝ`,
`‖γ^1_{c₁} - γ^1_{c₂}‖_∞ = (2 * π * σ ^ 2) ^ (n / 2) * |c₁ - c₂|`. -/
theorem funcSupNorm_glogGamma1_const_sub {σ : ℝ} (hσ : 0 < σ) (c₁ c₂ : ℝ) :
    funcSupNorm
      (glogGamma1 σ (Function.const (EuclideanSpace ℝ (Fin n)) c₁) -
        glogGamma1 σ (Function.const (EuclideanSpace ℝ (Fin n)) c₂)) =
      (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) * |c₁ - c₂| := by
  have hfun :
      glogGamma1 σ (Function.const (EuclideanSpace ℝ (Fin n)) c₁) -
        glogGamma1 σ (Function.const (EuclideanSpace ℝ (Fin n)) c₂) =
      Function.const (EuclideanSpace ℝ (Fin n))
        ((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) * (c₁ - c₂)) := by
    ext x
    simp only [Pi.sub_apply, glogGamma1_const hσ, Function.const_apply]
    ring
  rw [hfun, funcSupNorm_const, abs_mul, abs_of_pos (by positivity)]

/-- Intended-domain non-vacuity witness for the G-LoG stability hypotheses: on `ℝ^n`, the Gaussian
bump `gaussianKernel 1` and the zero function are distinct bounded continuous functions with
`funcSupNorm (gaussianKernel 1 - 0) = 1` and continuous G-LoG filters. -/
theorem exists_nonconstant_glog_stability_witness (n : ℕ) :
    ∃ φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous φ₁ ∧ Continuous φ₂ ∧
      (∃ C : ℝ, ∀ y, |φ₁ y| ≤ C) ∧ (∃ C : ℝ, ∀ y, |φ₂ y| ≤ C) ∧
      funcSupNorm (φ₁ - φ₂) = 1 ∧
      Continuous (glogFilter 1 φ₁) := by
  refine ⟨gaussianKernel 1, 0, continuous_gaussianKernel 1, continuous_const,
    ⟨1, fun y ↦ ?_⟩, ⟨0, fun _ ↦ by simp⟩, ?_, ?_⟩
  · rw [abs_gaussianKernel]
    exact gaussianKernel_le_one 1 y
  · rw [sub_zero]
    refine le_antisymm ?_ ?_
    · exact funcSupNorm_le zero_le_one fun x ↦ by
        rw [abs_gaussianKernel]
        exact gaussianKernel_le_one 1 x
    · have h0 := abs_apply_le_funcSupNorm
        (φ := gaussianKernel (n := n) 1)
        ⟨1, fun y ↦ by rw [abs_gaussianKernel]; exact gaussianKernel_le_one 1 y⟩ 0
      simpa [gaussianKernel_zero] using h0
  · exact continuous_glogFilter zero_lt_one (continuous_gaussianKernel 1)
      ⟨1, fun y ↦ by rw [abs_gaussianKernel]; exact gaussianKernel_le_one 1 y⟩

end GLoGStability

/-! ### Approximate persistence stability transfer (Remark 3.3) -/

section ApproxStabilityTransfer

variable {n : ℕ}

/-- Triangle-inequality interleaving stability transfer for arbitrary persistence modules `M₁, M₂`
approximating the G-LoG persistence modules `glogPersistenceModule R k σ φ₁` and
`glogPersistenceModule R k σ φ₂` within interleaving errors `ε₁, ε₂ : ℝ≥0∞`:
`d_I(M₁, M₂) ≤ ENNReal.ofReal (C(n, σ) * ‖φ₁ - φ₂‖_∞) + ε₁ + ε₂`. -/
theorem diagInterleavingDist_approx_glog_le
    (R : Type u) [CommRing R] (k : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb₁ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₁ y| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₂ y| ≤ C)
    {M₁ M₂ : Preorder.Diagram (Fin 2 → ℝ) (ModuleCat.{u} R)} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : diagInterleavingDist M₁ (glogPersistenceModule R k σ φ₁) ≤ ε₁)
    (h₂ : diagInterleavingDist M₂ (glogPersistenceModule R k σ φ₂) ≤ ε₂) :
    diagInterleavingDist M₁ M₂ ≤
      ENNReal.ofReal
        (max ((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2))
          (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2) *
          funcSupNorm (φ₁ - φ₂)) + ε₁ + ε₂ := by
  have htri₁ :
      diagInterleavingDist M₁ M₂ ≤
        diagInterleavingDist M₁ (glogPersistenceModule R k σ φ₁) +
          diagInterleavingDist (glogPersistenceModule R k σ φ₁) M₂ :=
    interleavingDist_triangle (Preorder.diagShiftRay (Fin 2))
      (Preorder.monotone_diagShiftRay (Fin 2)) _ _ _
  have htri₂ :
      diagInterleavingDist (glogPersistenceModule R k σ φ₁) M₂ ≤
        diagInterleavingDist (glogPersistenceModule R k σ φ₁) (glogPersistenceModule R k σ φ₂) +
          diagInterleavingDist (glogPersistenceModule R k σ φ₂) M₂ :=
    interleavingDist_triangle (Preorder.diagShiftRay (Fin 2))
      (Preorder.monotone_diagShiftRay (Fin 2)) _ _ _
  have hsymm :
      diagInterleavingDist (glogPersistenceModule R k σ φ₂) M₂ =
        diagInterleavingDist M₂ (glogPersistenceModule R k σ φ₂) :=
    interleavingDist_comm (Preorder.diagShiftRay (Fin 2))
      (Preorder.monotone_diagShiftRay (Fin 2)) _ _
  have hmain := diagInterleavingDist_glogPersistenceModule_le R k hσ hφ₁ hφ₂ hb₁ hb₂
  calc
    diagInterleavingDist M₁ M₂ ≤
        diagInterleavingDist M₁ (glogPersistenceModule R k σ φ₁) +
          (diagInterleavingDist (glogPersistenceModule R k σ φ₁) (glogPersistenceModule R k σ φ₂) +
            diagInterleavingDist (glogPersistenceModule R k σ φ₂) M₂) :=
      htri₁.trans (add_le_add le_rfl htri₂)
    _ ≤ ε₁ + (ENNReal.ofReal
          (max ((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2))
            (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2) *
            funcSupNorm (φ₁ - φ₂)) + ε₂) := by
      rw [hsymm]
      exact add_le_add h₁ (add_le_add hmain h₂)
    _ = ENNReal.ofReal
          (max ((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2))
            (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2) *
            funcSupNorm (φ₁ - φ₂)) + ε₁ + ε₂ := by
      ac_rfl

/-- Symmetric `δ / 2`-approximation specialization: if `M₁` and `M₂` approximate the G-LoG
persistence modules `glogPersistenceModule R k σ φ₁` and `glogPersistenceModule R k σ φ₂` to
within interleaving distance `δ / 2` (`0 < δ`), then
`d_I(M₁, M₂) ≤ ENNReal.ofReal (C(n, σ) * ‖φ₁ - φ₂‖_∞ + δ)`. -/
theorem diagInterleavingDist_approx_glog_half_le
    (R : Type u) [CommRing R] (k : ℕ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hb₁ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₁ y| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), |φ₂ y| ≤ C)
    {M₁ M₂ : Preorder.Diagram (Fin 2 → ℝ) (ModuleCat.{u} R)}
    (h₁ : diagInterleavingDist M₁ (glogPersistenceModule R k σ φ₁) ≤ ENNReal.ofReal (δ / 2))
    (h₂ : diagInterleavingDist M₂ (glogPersistenceModule R k σ φ₂) ≤ ENNReal.ofReal (δ / 2)) :
    diagInterleavingDist M₁ M₂ ≤
      ENNReal.ofReal
        (max ((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2))
          (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2) *
          funcSupNorm (φ₁ - φ₂) + δ) := by
  have hC : 0 ≤
      max ((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2))
        (2 * (n : ℝ) * (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / σ ^ 2) *
        funcSupNorm (φ₁ - φ₂) :=
    mul_nonneg (glogStabilityConst_nonneg n hσ) (funcSupNorm_nonneg (φ₁ - φ₂))
  refine (diagInterleavingDist_approx_glog_le R k hσ hφ₁ hφ₂ hb₁ hb₂ h₁ h₂).trans_eq ?_
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
    ← ENNReal.ofReal_add hC hδ.le]

end ApproxStabilityTransfer

end Papers.arxiv_2602_18329
