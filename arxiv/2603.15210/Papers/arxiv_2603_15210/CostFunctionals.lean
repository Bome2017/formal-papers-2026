module

public import Papers.arxiv_2603_15210.AffineTransform
public import Papers.arxiv_2603_15210.GreenFunction
public import Papers.arxiv_2603_15210.TEzReciprocity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Norm

/-!
# Adjoint Boundary Gradient Formula, Cost Functionals, and Section 4 Benchmark Configurations

This module formalizes the master adjoint boundary gradient formula, the
six objective functionals and their corresponding adjoint sources and multipliers of Section 3.3,
and the Section 4 physical and benchmark configurations of
`Main_ArXiv.tex` (`arXiv:2603.15210v1`):

1. **Master adjoint boundary gradient formula (`\label{eq_main_res}`, line 187)**:
   `Papers.arxiv_2603_15210.adjointBoundaryGrad`,
   `Papers.arxiv_2603_15210.hasDerivAt_two_re_mul`,
   `Papers.arxiv_2603_15210.hasDerivAt_normSq_complex`, and
   `Papers.arxiv_2603_15210.hasDerivAt_cost_eq_adjointBoundaryGrad`.
2. **Dominated-convergence differentiation of the similarity functional**:
   `Papers.arxiv_2603_15210.hasDerivAt_similarityFn`.
3. **All six cost functionals and adjoint sources of Section 3.3 (lines 419–543)**:
   - Section 3.3.1: `Papers.arxiv_2603_15210.costScalarProdMagSq` and
     `Papers.arxiv_2603_15210.hasDerivAt_costScalarProdMagSq`
     ($\mathbf{J}_a = \mathbf{E}_d^*$, $\beta = M_{\mathbf{E}_d}^*$).
   - Section 3.3.2:
     `Papers.arxiv_2603_15210.costNormDiffSq`, `Papers.arxiv_2603_15210.obsNormSq_sub_eq`,
     `Papers.arxiv_2603_15210.hasDerivAt_obsNormSq`, and
     `Papers.arxiv_2603_15210.hasDerivAt_costNormDiffSq`
     ($\mathbf{J}_a = \mathbf{E}_f^* - \mathbf{E}_d^*$, $\beta = 1$).
   - Section 3.3.3: `Papers.arxiv_2603_15210.costFieldAngle`,
     `Papers.arxiv_2603_15210.hasDerivAt_costFieldAngle`, and
     `Papers.arxiv_2603_15210.hasDerivAt_costFieldAngle_single_adjoint`
     (quotient rule plus combination into a single linear adjoint source).
   - Section 3.3.4: `Papers.arxiv_2603_15210.costSqDiffSqNorms` and
     `Papers.arxiv_2603_15210.hasDerivAt_costSqDiffSqNorms`
     ($\mathbf{J}_a = (|\mathbf{E}_f|^2 - |\mathbf{E}_d|^2)\mathbf{E}_f^*$, $\beta = 2$).
   - Section 3.3.5: `Papers.arxiv_2603_15210.costIntensityOverlap` ($F$),
     `Papers.arxiv_2603_15210.costIntensityQuartic` ($G$),
     `Papers.arxiv_2603_15210.costSqNormAngle`,
     `Papers.arxiv_2603_15210.hasDerivAt_costIntensityOverlap`,
     `Papers.arxiv_2603_15210.hasDerivAt_costIntensityQuartic`,
     `Papers.arxiv_2603_15210.hasDerivAt_costSqNormAngle`, and the explicit counterexample
     `Papers.arxiv_2603_15210.line_521_norm_vs_pointwise_discrepancy`.
   - Section 3.3.6: `Papers.arxiv_2603_15210.costPointNormSq`,
     `Papers.arxiv_2603_15210.similarityFn_dirac`,
     `Papers.arxiv_2603_15210.greenRadiatedField_dirac`, and
     `Papers.arxiv_2603_15210.hasDerivAt_costPointNormSq`
     ($\mathbf{J}_a = \mathbf{E}_f^*(\mathbf{x}_0)\delta(\mathbf{x} - \mathbf{x}_0)$, $\beta = 1$).
4. **Section 4 benchmark parameters and intended-domain non-vacuity witness**:
   `Papers.arxiv_2603_15210.tio2RelPermittivity`,
   `Papers.arxiv_2603_15210.redLightWavelengthNm`,
   `Papers.arxiv_2603_15210.benchmarkAtomWidthNm`,
   `Papers.arxiv_2603_15210.benchmarkAtomHeightNm`,
   `Papers.arxiv_2603_15210.benchmarkSpacingNm`,
   `Papers.arxiv_2603_15210.benchmarkExitStartNm`, `Papers.arxiv_2603_15210.benchmarkExitEndNm`,
   and `Papers.arxiv_2603_15210.exists_adjoint_gradient_pipeline_witness`.

## Main declarations

* Master boundary gradient formula: `Papers.arxiv_2603_15210.adjointBoundaryGrad`,
  `Papers.arxiv_2603_15210.adjointBoundaryGrad_real_mul`,
  `Papers.arxiv_2603_15210.adjointBoundaryGrad_add_beta`,
  `Papers.arxiv_2603_15210.adjointBoundaryGrad_add_left`,
  `Papers.arxiv_2603_15210.hasDerivAt_two_re_mul`,
  `Papers.arxiv_2603_15210.hasDerivAt_normSq_complex`,
  `Papers.arxiv_2603_15210.hasDerivAt_cost_eq_adjointBoundaryGrad`,
  `Papers.arxiv_2603_15210.hasDerivAt_similarityFn`.
* Cost functionals 1–6 and derivatives:
  `Papers.arxiv_2603_15210.costScalarProdMagSq`,
  `Papers.arxiv_2603_15210.hasDerivAt_costScalarProdMagSq`,
  `Papers.arxiv_2603_15210.costNormDiffSq`, `Papers.arxiv_2603_15210.obsNormSq_sub_eq`,
  `Papers.arxiv_2603_15210.hasDerivAt_obsNormSq`,
  `Papers.arxiv_2603_15210.hasDerivAt_obsNormSq_of_dominated`,
  `Papers.arxiv_2603_15210.hasDerivAt_costNormDiffSq`,
  `Papers.arxiv_2603_15210.hasDerivAt_costNormDiffSq_of_dominated`,
  `Papers.arxiv_2603_15210.costFieldAngle`,
  `Papers.arxiv_2603_15210.hasDerivAt_costFieldAngle`,
  `Papers.arxiv_2603_15210.hasDerivAt_costFieldAngle_single_adjoint`,
  `Papers.arxiv_2603_15210.costSqDiffSqNorms`,
  `Papers.arxiv_2603_15210.hasDerivAt_costSqDiffSqNorms`,
  `Papers.arxiv_2603_15210.costIntensityOverlap`,
  `Papers.arxiv_2603_15210.costIntensityQuartic`,
  `Papers.arxiv_2603_15210.costSqNormAngle`,
  `Papers.arxiv_2603_15210.hasDerivAt_costIntensityOverlap`,
  `Papers.arxiv_2603_15210.hasDerivAt_costIntensityQuartic`,
  `Papers.arxiv_2603_15210.hasDerivAt_costSqNormAngle`,
  `Papers.arxiv_2603_15210.line_521_norm_vs_pointwise_discrepancy`,
  `Papers.arxiv_2603_15210.costPointNormSq`, `Papers.arxiv_2603_15210.similarityFn_dirac`,
  `Papers.arxiv_2603_15210.greenRadiatedField_dirac`,
  `Papers.arxiv_2603_15210.hasDerivAt_costPointNormSq`.
* Section 4 benchmark parameters and non-vacuity witness:
  `Papers.arxiv_2603_15210.tio2RelPermittivity`, `Papers.arxiv_2603_15210.redLightWavelengthNm`,
  `Papers.arxiv_2603_15210.benchmarkAtomWidthNm`,
  `Papers.arxiv_2603_15210.benchmarkAtomHeightNm`,
  `Papers.arxiv_2603_15210.benchmarkSpacingNm`,
  `Papers.arxiv_2603_15210.benchmarkExitStartNm`, `Papers.arxiv_2603_15210.benchmarkExitEndNm`,
  `Papers.arxiv_2603_15210.exists_adjoint_gradient_pipeline_witness`.

## Source correspondence

* `Main_ArXiv.tex` (`arXiv:2603.15210v1`):
  - Section 2 (`\label{eq_main_res}`, lines 186–194):
    `Papers.arxiv_2603_15210.adjointBoundaryGrad`,
    `Papers.arxiv_2603_15210.hasDerivAt_cost_eq_adjointBoundaryGrad`.
  - Section 3.3.1 (`\label{sec_cost_1}`, lines 419–431):
    `Papers.arxiv_2603_15210.costScalarProdMagSq`,
    `Papers.arxiv_2603_15210.hasDerivAt_costScalarProdMagSq`.
  - Section 3.3.2 (`\label{eqn_norm_diff_tot}`, lines 433–463):
    `Papers.arxiv_2603_15210.costNormDiffSq`, `Papers.arxiv_2603_15210.obsNormSq_sub_eq`,
    `Papers.arxiv_2603_15210.hasDerivAt_obsNormSq`,
    `Papers.arxiv_2603_15210.hasDerivAt_costNormDiffSq`.
  - Section 3.3.3 (lines 464–476):
    `Papers.arxiv_2603_15210.costFieldAngle`,
    `Papers.arxiv_2603_15210.hasDerivAt_costFieldAngle`,
    `Papers.arxiv_2603_15210.hasDerivAt_costFieldAngle_single_adjoint`.
  - Section 3.3.4 (`\label{eqn_cost_4_4}`, lines 478–507):
    `Papers.arxiv_2603_15210.costSqDiffSqNorms`,
    `Papers.arxiv_2603_15210.hasDerivAt_costSqDiffSqNorms`.
  - Section 3.3.5 (lines 508–522):
    `Papers.arxiv_2603_15210.costIntensityOverlap`,
    `Papers.arxiv_2603_15210.costIntensityQuartic`,
    `Papers.arxiv_2603_15210.costSqNormAngle`,
    `Papers.arxiv_2603_15210.hasDerivAt_costIntensityOverlap`,
    `Papers.arxiv_2603_15210.hasDerivAt_costIntensityQuartic`,
    `Papers.arxiv_2603_15210.hasDerivAt_costSqNormAngle`.
  - Section 3.3.6 (lines 523–543):
    `Papers.arxiv_2603_15210.costPointNormSq`, `Papers.arxiv_2603_15210.similarityFn_dirac`,
    `Papers.arxiv_2603_15210.greenRadiatedField_dirac`,
    `Papers.arxiv_2603_15210.hasDerivAt_costPointNormSq`.
  - Section 4.1, 4.3, 4.4 (`\label{sec_geo_sim}`, lines 555–560, 595–604,
    628–638):
    `Papers.arxiv_2603_15210.tio2RelPermittivity`,
    `Papers.arxiv_2603_15210.redLightWavelengthNm`,
    `Papers.arxiv_2603_15210.benchmarkAtomWidthNm`,
    `Papers.arxiv_2603_15210.benchmarkAtomHeightNm`,
    `Papers.arxiv_2603_15210.benchmarkSpacingNm`,
    `Papers.arxiv_2603_15210.benchmarkExitStartNm`,
    `Papers.arxiv_2603_15210.benchmarkExitEndNm`,
    `Papers.arxiv_2603_15210.exists_adjoint_gradient_pipeline_witness`.

## Formalization Notes

* **Pointwise squared-norm vs integrated $L^2(S)$-norm notation in Section 3.3.5 (`Main_ArXiv.tex`,
  line 521)**: in Section 3.3.4 (`\label{eqn_cost_4_2}` and `\label{eqn_cost_4_3}`, lines 491 and
  496), the variations of $\int_S |\mathbf{E}_f|^4\,dx$ and $\int_S |\mathbf{E}_d|^2
  |\mathbf{E}_f|^2\,dx$ are correctly derived using the **pointwise** squared magnitudes
  $|\mathbf{E}_f(\mathbf{x})|^2$ and $|\mathbf{E}_d(\mathbf{x})|^2$. Line 521 of Section 3.3.5
  instead writes $\mathbf{J}_a = \|\mathbf{E}_d\|^2 \mathbf{E}_f^*$ for $\nabla_{\mathbf{p}} F$
  and $\mathbf{J}_a = \|\mathbf{E}_f\|^2 \mathbf{E}_f^*$ for $\nabla_{\mathbf{p}} G$ using the
  double-bar integrated $L^2(S)$ norm $\|\cdot\|^2 = \int_S |\cdot|^2\,dx$ defined in line 414.
  We formalize the exact pointwise formulas in
  `Papers.arxiv_2603_15210.hasDerivAt_costIntensityOverlap` and
  `Papers.arxiv_2603_15210.hasDerivAt_costIntensityQuartic`, and prove in
  `Papers.arxiv_2603_15210.line_521_norm_vs_pointwise_discrepancy` that on an exit segment of
  length $2$ with unit-amplitude constant fields $\mathbf{E}_d = \mathbf{E}_f = \hat{\mathbf{i}}_y$,
  replacing $|\mathbf{E}_d(\mathbf{x})|^2 = 1$ by $\|\mathbf{E}_d\|^2 = 2$ scales the derivative
  of $F$ by a factor of $2$. (Section 4.4, line 630 also writes $\norm{\EE_D}^2$ with uppercase
  subscript $D$ for $\norm{\EE_d}^2$.)
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_15210

open Filter MeasureTheory Set
open scoped ComplexInnerProductSpace InnerProductSpace Topology

/-! ### 1. Master Adjoint Boundary Gradient Formula -/

section MasterAdjointFormula

/-- Master adjoint boundary gradient expression
$$\frac{\partial I}{\partial p_j^i} = 2\,\Re\!\left(\beta \oint_{\partial\Omega_i}
  \mathbf{E}_a(\mathbf{x}) \cdot \mathbf{E}_f(\mathbf{x})\,w(\mathbf{x})\,\mathrm{d}\mathbf{x}
  \right)$$
from `\label{eq_main_res}`, decoupling the cost-dependent multiplier $\beta$ and adjoint field
$\mathbf{E}_a$ from the geometry-dependent boundary weight $w$. -/
def adjointBoundaryGrad (β : ℂ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (E_a E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  2 * (β * ∫ x, Elasticity.planarBilinDot (E_a x) (E_f x) * (w x : ℂ)
    ∂TauCeti.PDE.surfaceMeasure Ω).re

/-- Definitional unfolding of `adjointBoundaryGrad`. -/
lemma adjointBoundaryGrad_def (β : ℂ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (E_a E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    adjointBoundaryGrad β Ω w E_a E_f =
      2 * (β * ∫ x, Elasticity.planarBilinDot (E_a x) (E_f x) * (w x : ℂ)
        ∂TauCeti.PDE.surfaceMeasure Ω).re := rfl

/-- Real scalar multiplication pulls inside the multiplier $\beta$ of `adjointBoundaryGrad`. -/
theorem adjointBoundaryGrad_real_mul (c : ℝ) (β : ℂ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (E_a E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    c * adjointBoundaryGrad β Ω w E_a E_f =
      adjointBoundaryGrad ((c : ℂ) * β) Ω w E_a E_f := by
  rw [adjointBoundaryGrad_def, adjointBoundaryGrad_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Additivity of `adjointBoundaryGrad` in the complex multiplier $\beta$. -/
theorem adjointBoundaryGrad_add_beta (β₁ β₂ : ℂ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (E_a E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    adjointBoundaryGrad (β₁ + β₂) Ω w E_a E_f =
      adjointBoundaryGrad β₁ Ω w E_a E_f + adjointBoundaryGrad β₂ Ω w E_a E_f := by
  rw [adjointBoundaryGrad_def, adjointBoundaryGrad_def, adjointBoundaryGrad_def, add_mul,
    Complex.add_re]
  ring

/-- Linearity of `adjointBoundaryGrad` with respect to superpositions of adjoint fields
$\alpha_1 \mathbf{E}_{a,1} + \alpha_2 \mathbf{E}_{a,2}$. -/
theorem adjointBoundaryGrad_linear_left (α₁ α₂ : ℂ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    {E_a₁ E_a₂ E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hInt₁ : Integrable
      (fun x ↦ Elasticity.planarBilinDot (E_a₁ x) (E_f x) * (w x : ℂ))
      (TauCeti.PDE.surfaceMeasure Ω))
    (hInt₂ : Integrable
      (fun x ↦ Elasticity.planarBilinDot (E_a₂ x) (E_f x) * (w x : ℂ))
      (TauCeti.PDE.surfaceMeasure Ω)) :
    adjointBoundaryGrad α₁ Ω w E_a₁ E_f + adjointBoundaryGrad α₂ Ω w E_a₂ E_f =
      adjointBoundaryGrad 1 Ω w (fun x ↦ α₁ • E_a₁ x + α₂ • E_a₂ x) E_f := by
  have h1 : Integrable
      (fun x ↦ α₁ * (Elasticity.planarBilinDot (E_a₁ x) (E_f x) * (w x : ℂ)))
      (TauCeti.PDE.surfaceMeasure Ω) := hInt₁.const_mul α₁
  have h2 : Integrable
      (fun x ↦ α₂ * (Elasticity.planarBilinDot (E_a₂ x) (E_f x) * (w x : ℂ)))
      (TauCeti.PDE.surfaceMeasure Ω) := hInt₂.const_mul α₂
  have hcongr :
      (fun x ↦ Elasticity.planarBilinDot (α₁ • E_a₁ x + α₂ • E_a₂ x) (E_f x) * (w x : ℂ)) =
        fun x ↦ α₁ * (Elasticity.planarBilinDot (E_a₁ x) (E_f x) * (w x : ℂ)) +
          α₂ * (Elasticity.planarBilinDot (E_a₂ x) (E_f x) * (w x : ℂ)) := by
    ext x
    rw [Elasticity.planarBilinDot_add_left, Elasticity.planarBilinDot_smul_left,
      Elasticity.planarBilinDot_smul_left]
    ring
  rw [adjointBoundaryGrad_def, adjointBoundaryGrad_def, adjointBoundaryGrad_def, one_mul,
    hcongr, integral_add h1 h2, integral_const_mul, integral_const_mul, Complex.add_re]
  ring

/-- Derivative of $t \mapsto 2\,\Re(c\,M(t))$ at $t_0$ for a complex differentiable path $M$. -/
theorem hasDerivAt_two_re_mul {M : ℝ → ℂ} {M' : ℂ} {t₀ : ℝ}
    (hM : HasDerivAt M M' t₀) (c : ℂ) :
    HasDerivAt (fun t ↦ 2 * (c * M t).re) (2 * (c * M').re) t₀ :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ (hM.const_mul c)).const_mul 2

/-- Derivative of the squared complex modulus $t \mapsto \|M(t)\|^2$ at $t_0$:
$\frac{\mathrm{d}}{\mathrm{d}t}\|M(t)\|^2 = 2\,\Re(M(t_0)^* M'(t_0))$. -/
theorem hasDerivAt_normSq_complex {M : ℝ → ℂ} {M' : ℂ} {t₀ : ℝ}
    (hM : HasDerivAt M M' t₀) :
    HasDerivAt (fun t ↦ ‖M t‖ ^ 2) (2 * (star (M t₀) * M').re) t₀ := by
  have hconj : HasDerivAt (fun t ↦ star (M t)) (star M') t₀ :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t₀ hM
  have hmul : HasDerivAt (fun t ↦ star (M t) * M t)
      (star M' * M t₀ + star (M t₀) * M') t₀ :=
    hconj.mul hM
  have hre : HasDerivAt (fun t ↦ (star (M t) * M t).re)
      (star M' * M t₀ + star (M t₀) * M').re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hmul
  have hfun : (fun t ↦ (star (M t) * M t).re) = fun t ↦ ‖M t‖ ^ 2 :=
    funext fun t ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re]
  rw [hfun] at hre
  refine hre.congr_deriv ?_
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **Master Adjoint Boundary Gradient Chain Rule**: combining
$\frac{\mathrm{d}I}{\mathrm{d}t}(t_0) = 2\,\Re(\beta_{\mathrm{cost}}\,M')$ with the boundary
shape-derivative representation
$M' = i\omega(\varepsilon_i - \varepsilon_0)\oint_{\partial\Omega}
  \mathbf{E}_a \cdot \mathbf{E}_f\,w\,\mathrm{d}\sigma$
yields $\frac{\mathrm{d}I}{\mathrm{d}t}(t_0) =
  \mathrm{adjointBoundaryGrad}(\beta_{\mathrm{cost}}\,i\omega(\varepsilon_i - \varepsilon_0),
    \Omega, w, \mathbf{E}_a, \mathbf{E}_f)$. -/
theorem hasDerivAt_cost_eq_adjointBoundaryGrad {I : ℝ → ℝ} {β_cost M' : ℂ} {t₀ ω : ℝ}
    {ε₀ ε_i : ℂ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {E_a E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hI : HasDerivAt I (2 * (β_cost * M').re) t₀)
    (hM' : M' = Complex.I * (ω : ℂ) * (ε_i - ε₀) *
      ∫ x, Elasticity.planarBilinDot (E_a x) (E_f x) * (w x : ℂ)
        ∂TauCeti.PDE.surfaceMeasure Ω) :
    HasDerivAt I
      (adjointBoundaryGrad (β_cost * (Complex.I * (ω : ℂ) * (ε_i - ε₀))) Ω w E_a E_f) t₀ := by
  refine hI.congr_deriv ?_
  rw [hM', adjointBoundaryGrad_def, ← mul_assoc]

end MasterAdjointFormula

/-! ### 2. Pointwise Derivatives and Dominated Differentiation of `similarityFn` -/

section ParametricFieldDerivatives

private lemma hasDerivAt_coord_complex {E : ℝ → EuclideanSpace ℂ (Fin 2)}
    {E' : EuclideanSpace ℂ (Fin 2)} {t : ℝ} (hE : HasDerivAt E E' t) (i : Fin 2) :
    HasDerivAt (fun s ↦ E s i) (E' i) t :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hE

private lemma hasDerivAt_planarBilinDot_right (u : EuclideanSpace ℂ (Fin 2))
    {E : ℝ → EuclideanSpace ℂ (Fin 2)} {E' : EuclideanSpace ℂ (Fin 2)} {t : ℝ}
    (hE : HasDerivAt E E' t) :
    HasDerivAt (fun s ↦ Elasticity.planarBilinDot u (E s))
      (Elasticity.planarBilinDot u E') t :=
  ((hasDerivAt_coord_complex hE 0).const_mul (u 0)).add
    ((hasDerivAt_coord_complex hE 1).const_mul (u 1))

private lemma normSq_euclideanFinTwo (v : EuclideanSpace ℂ (Fin 2)) :
    ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma norm_sub_sq_euclideanFinTwo (u v : EuclideanSpace ℂ (Fin 2)) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re := by
  rw [normSq_euclideanFinTwo, normSq_euclideanFinTwo, normSq_euclideanFinTwo,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, RCLike.inner_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma conjPlanarVec_ofReal_smul (r : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    Elasticity.conjPlanarVec ((r : ℂ) • v) = (r : ℂ) • Elasticity.conjPlanarVec v := by
  apply Elasticity.euclideanFinTwo_ext <;> simp [Elasticity.conjPlanarVec_apply]

private lemma re_planarBilinDot_conj_ofReal_smul (r : ℝ) (u v : EuclideanSpace ℂ (Fin 2)) :
    (Elasticity.planarBilinDot (Elasticity.conjPlanarVec ((r : ℂ) • u)) v).re =
      r * (Elasticity.planarBilinDot (Elasticity.conjPlanarVec u) v).re := by
  rw [conjPlanarVec_ofReal_smul, Elasticity.planarBilinDot_smul_left, Complex.re_ofReal_mul]

private lemma hasDerivAt_normSq_euclideanFinTwo {E : ℝ → EuclideanSpace ℂ (Fin 2)}
    {E' : EuclideanSpace ℂ (Fin 2)} {t : ℝ} (hE : HasDerivAt E E' t) :
    HasDerivAt (fun s ↦ ‖E s‖ ^ 2)
      (2 * (Elasticity.planarBilinDot (Elasticity.conjPlanarVec (E t)) E').re) t := by
  have h0 := hasDerivAt_normSq_complex (hasDerivAt_coord_complex hE 0)
  have h1 := hasDerivAt_normSq_complex (hasDerivAt_coord_complex hE 1)
  refine ((h0.add h1).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ normSq_euclideanFinTwo (E s))).congr_deriv ?_
  simp only [Elasticity.planarBilinDot_def, Elasticity.conjPlanarVec_apply, Complex.add_re]
  ring

private lemma hasDerivAt_normPowFour_euclideanFinTwo {E : ℝ → EuclideanSpace ℂ (Fin 2)}
    {E' : EuclideanSpace ℂ (Fin 2)} {t : ℝ} (hE : HasDerivAt E E' t) :
    HasDerivAt (fun s ↦ ‖E s‖ ^ 4)
      (4 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (((‖E t‖ ^ 2 : ℝ) : ℂ) • E t)) E').re) t := by
  have hsq := ((hasDerivAt_normSq_euclideanFinTwo hE).pow 2).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (by ring : ‖E s‖ ^ 4 = (‖E s‖ ^ 2) ^ 2))
  refine hsq.congr_deriv ?_
  rw [re_planarBilinDot_conj_ofReal_smul]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma hasDerivAt_sq_diff_normSq_euclideanFinTwo (u : EuclideanSpace ℂ (Fin 2))
    {E : ℝ → EuclideanSpace ℂ (Fin 2)} {E' : EuclideanSpace ℂ (Fin 2)} {t : ℝ}
    (hE : HasDerivAt E E' t) :
    HasDerivAt (fun s ↦ (‖u‖ ^ 2 - ‖E s‖ ^ 2) ^ 2)
      (4 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (((‖E t‖ ^ 2 - ‖u‖ ^ 2 : ℝ) : ℂ) • E t)) E').re) t := by
  have hsub : HasDerivAt (fun s ↦ ‖u‖ ^ 2 - ‖E s‖ ^ 2)
      (-(2 * (Elasticity.planarBilinDot (Elasticity.conjPlanarVec (E t)) E').re)) t :=
    (hasDerivAt_normSq_euclideanFinTwo hE).const_sub (‖u‖ ^ 2)
  refine (hsub.pow 2).congr_deriv ?_
  rw [re_planarBilinDot_conj_ofReal_smul]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Differentiation under the observation integral for the similarity functional
$M_{\mathbf{w}}(t) = \int_S \mathbf{w}^* \cdot \mathbf{E}_f(t)\,\mathrm{d}\mu_S$ via
dominated convergence (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem hasDerivAt_similarityFn
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f dE_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {t₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable
      (fun x ↦ Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f t x)) μ_S)
    (hF_int : Integrable
      (fun x ↦ Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f t₀ x)) μ_S)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (dE_f t₀ x)) μ_S)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound μ_S)
    (hbound : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      ‖Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (dE_f t x)‖ ≤ bound x)
    (hdiff : ∀ᵐ x ∂μ_S, ∀ t ∈ s, HasDerivAt (fun r ↦ E_f r x) (dE_f t x) t) :
    HasDerivAt (fun t ↦ similarityFn μ_S w (E_f t)) (similarityFn μ_S w (dE_f t₀)) t₀ := by
  have hdiff' : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      HasDerivAt
        (fun r ↦ Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (E_f r x))
        (Elasticity.planarBilinDot (Elasticity.conjPlanarVec (w x)) (dE_f t x)) t :=
    hdiff.mono fun x hx t ht ↦
      hasDerivAt_planarBilinDot_right (Elasticity.conjPlanarVec (w x)) (hx t ht)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hdiff').2

end ParametricFieldDerivatives

/-! ### 3. Cost Functionals 1–6 and Adjoint Sources (Section 3.3) -/

section CostFunctionalsSection33

/-! #### 3.3.1 Magnitude of the Scalar Product -/

/-- Cost functional 1 (Section 3.3.1): squared magnitude of the similarity
scalar product $I = |M_{\mathbf{E}_d}|^2 = |\langle \mathbf{E}_d, \mathbf{E}_f \rangle_S|^2$. -/
def costScalarProdMagSq (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ‖similarityFn μ_S E_d E_f‖ ^ 2

/-- Definitional unfolding of `costScalarProdMagSq`. -/
lemma costScalarProdMagSq_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    costScalarProdMagSq μ_S E_d E_f = ‖similarityFn μ_S E_d E_f‖ ^ 2 := rfl

/-- Derivative of `costScalarProdMagSq` (Section 3.3.1, line 428):
$\frac{\mathrm{d}}{\mathrm{d}t} |M_{\mathbf{E}_d}(t)|^2 =
  2\,\Re(M_{\mathbf{E}_d}(t_0)^* M_{\mathbf{E}_d}'(t_0))$,
corresponding to adjoint source $\mathbf{J}_a = \mathbf{E}_d^*$ and multiplier
$\beta = M_{\mathbf{E}_d}(t_0)^*$. -/
theorem hasDerivAt_costScalarProdMagSq
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {M' : ℂ} {t₀ : ℝ}
    (hM : HasDerivAt (fun t ↦ similarityFn μ_S E_d (E_f t)) M' t₀) :
    HasDerivAt (fun t ↦ costScalarProdMagSq μ_S E_d (E_f t))
      (2 * (star (similarityFn μ_S E_d (E_f t₀)) * M').re) t₀ :=
  hasDerivAt_normSq_complex hM

/-- Boundary gradient representation for `costScalarProdMagSq` with adjoint field $\mathbf{E}_a$
excited by $\mathbf{J}_a = \mathbf{E}_d^*$ and $\beta_{\mathrm{cost}} =
M_{\mathbf{E}_d}(t_0)^*$. -/
theorem hasDerivAt_costScalarProdMagSq_eq_adjointBoundaryGrad
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {M' : ℂ} {t₀ ω : ℝ} {ε₀ ε_i : ℂ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {E_a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hM : HasDerivAt (fun t ↦ similarityFn μ_S E_d (E_f t)) M' t₀)
    (hM' : M' = Complex.I * (ω : ℂ) * (ε_i - ε₀) *
      ∫ x, Elasticity.planarBilinDot (E_a x) (E_f t₀ x) * (w x : ℂ)
        ∂TauCeti.PDE.surfaceMeasure Ω) :
    HasDerivAt (fun t ↦ costScalarProdMagSq μ_S E_d (E_f t))
      (adjointBoundaryGrad
        (star (similarityFn μ_S E_d (E_f t₀)) * (Complex.I * (ω : ℂ) * (ε_i - ε₀)))
        Ω w E_a (E_f t₀)) t₀ :=
  hasDerivAt_cost_eq_adjointBoundaryGrad (hasDerivAt_costScalarProdMagSq hM) hM'

/-! #### 3.3.2 Norm of the Difference -/

/-- Cost functional 2 (Section 3.3.2, line 436): squared observation-plane $L^2(S)$ norm of the
field discrepancy $I = \|\mathbf{E}_d - \mathbf{E}_f\|_S^2$. -/
def costNormDiffSq (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  obsNormSq μ_S (fun x ↦ E_d x - E_f x)

/-- Definitional unfolding of `costNormDiffSq`. -/
lemma costNormDiffSq_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    costNormDiffSq μ_S E_d E_f = obsNormSq μ_S (fun x ↦ E_d x - E_f x) := rfl

/-- Hilbert-space polarization identity on $S$ (Section 3.3.2, line 440):
$\|\mathbf{E}_d - \mathbf{E}_f\|_S^2 =
  \|\mathbf{E}_d\|_S^2 + \|\mathbf{E}_f\|_S^2 -
  2\,\Re\langle \mathbf{E}_d, \mathbf{E}_f\rangle_S$. -/
theorem obsNormSq_sub_eq {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hInt_d : Integrable (fun x ↦ ‖E_d x‖ ^ 2) μ_S)
    (hInt_f : Integrable (fun x ↦ ‖E_f x‖ ^ 2) μ_S)
    (hInt_in : Integrable (fun x ↦ ⟪E_d x, E_f x⟫_ℂ) μ_S) :
    obsNormSq μ_S (fun x ↦ E_d x - E_f x) =
      obsNormSq μ_S E_d + obsNormSq μ_S E_f - 2 * (obsInner μ_S E_d E_f).re := by
  have hInt_re : Integrable (fun x ↦ 2 * (⟪E_d x, E_f x⟫_ℂ).re) μ_S :=
    (Complex.reCLM.integrable_comp hInt_in).const_mul 2
  have hcongr : (fun x ↦ ‖E_d x - E_f x‖ ^ 2) =
      fun x ↦ ((fun y ↦ ‖E_d y‖ ^ 2) + fun y ↦ ‖E_f y‖ ^ 2) x - 2 * (⟪E_d x, E_f x⟫_ℂ).re :=
    funext fun x ↦ norm_sub_sq_euclideanFinTwo (E_d x) (E_f x)
  have hadd :
      (∫ x, ((fun y ↦ ‖E_d y‖ ^ 2) + fun y ↦ ‖E_f y‖ ^ 2) x ∂μ_S) =
        obsNormSq μ_S E_d + obsNormSq μ_S E_f :=
    integral_add hInt_d hInt_f
  rw [obsNormSq_def, hcongr, integral_sub (hInt_d.add hInt_f) hInt_re, hadd,
    integral_const_mul, obsInner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hInt_in]
  simp only [Complex.reCLM_apply]

/-- Dominated-convergence derivative of the squared field norm $t \mapsto \|\mathbf{E}_f(t)\|_S^2$
at $t_0$:
$\frac{\mathrm{d}}{\mathrm{d}t}\|\mathbf{E}_f(t)\|_S^2 =
  2\,\Re\bigl(M_{\mathbf{E}_f(t_0)}(\partial_t \mathbf{E}_f(t_0))\bigr)$
(`\label{eqn_norm_diff}`, line 454; adjoint source $\mathbf{J}_a = \mathbf{E}_f(t_0)^*$,
$\beta = 1$). -/
theorem hasDerivAt_obsNormSq_of_dominated
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_f dE_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {t₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x ↦ ‖E_f t x‖ ^ 2) μ_S)
    (hF_int : Integrable (fun x ↦ ‖E_f t₀ x‖ ^ 2) μ_S)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ 2 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (E_f t₀ x)) (dE_f t₀ x)).re) μ_S)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound μ_S)
    (hbound : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      ‖2 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (E_f t x)) (dE_f t x)).re‖ ≤ bound x)
    (hdiff : ∀ᵐ x ∂μ_S, ∀ t ∈ s, HasDerivAt (fun r ↦ E_f r x) (dE_f t x) t)
    (hInt_sim : Integrable
      (fun x ↦ Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (E_f t₀ x)) (dE_f t₀ x)) μ_S) :
    HasDerivAt (fun t ↦ obsNormSq μ_S (E_f t))
      (2 * (1 * similarityFn μ_S (E_f t₀) (dE_f t₀)).re) t₀ := by
  have hdiff' : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      HasDerivAt (fun r ↦ ‖E_f r x‖ ^ 2)
        (2 * (Elasticity.planarBilinDot
          (Elasticity.conjPlanarVec (E_f t x)) (dE_f t x)).re) t :=
    hdiff.mono fun x hx t ht ↦ hasDerivAt_normSq_euclideanFinTwo (hx t ht)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hdiff').2
  refine hd.congr_deriv ?_
  rw [integral_const_mul, one_mul, similarityFn_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hInt_sim]
  simp only [Complex.reCLM_apply]

/-- Exact variational derivative of $t \mapsto \|\mathbf{E}_f(t)\|_S^2$ at $t_0$ in terms of
$M_{\mathbf{E}_f(t_0)}$ (`\label{eqn_norm_diff}`, lines 450–455): when
$M_{\mathbf{E}_f(t_0)}(\mathbf{E}_f(t))$ has derivative $M_{E_f}'$ and the second-order
residual $\|\mathbf{E}_f(t) - \mathbf{E}_f(t_0)\|_S^2$ has zero derivative at $t_0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\|\mathbf{E}_f(t)\|_S^2 = 2\,\Re(M_{E_f}')$
(adjoint source $\mathbf{J}_a = \mathbf{E}_f(t_0)^*$, $\beta_{\mathrm{cost}} = 1$). -/
theorem hasDerivAt_obsNormSq
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {M_Ef' : ℂ} {t₀ : ℝ}
    (hInt₀ : Integrable (fun x ↦ ‖E_f t₀ x‖ ^ 2) μ_S)
    (hInt_all : ∀ t, Integrable (fun x ↦ ‖E_f t x‖ ^ 2) μ_S)
    (hInt_in : ∀ t, Integrable (fun x ↦ ⟪E_f t₀ x, E_f t x⟫_ℂ) μ_S)
    (hM : HasDerivAt (fun t ↦ similarityFn μ_S (E_f t₀) (E_f t)) M_Ef' t₀)
    (hrem : HasDerivAt (fun t ↦ obsNormSq μ_S (fun x ↦ E_f t x - E_f t₀ x)) 0 t₀) :
    HasDerivAt (fun t ↦ obsNormSq μ_S (E_f t)) (2 * (1 * M_Ef').re) t₀ := by
  have hre : HasDerivAt
      (fun t ↦ obsNormSq μ_S (E_f t₀) +
        2 * (similarityFn μ_S (E_f t₀) (E_f t) - similarityFn μ_S (E_f t₀) (E_f t₀)).re +
        obsNormSq μ_S (fun x ↦ E_f t x - E_f t₀ x))
      (0 + 2 * (M_Ef' - 0).re + 0) t₀ := by
    have h1 : HasDerivAt
        (fun t ↦ similarityFn μ_S (E_f t₀) (E_f t) - similarityFn μ_S (E_f t₀) (E_f t₀))
        (M_Ef' - 0) t₀ :=
      hM.sub (hasDerivAt_const t₀ _)
    exact ((hasDerivAt_const t₀ _).add
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ h1).const_mul 2)).add hrem
  have hfun :
      (fun t ↦ obsNormSq μ_S (E_f t₀) +
        2 * (similarityFn μ_S (E_f t₀) (E_f t) - similarityFn μ_S (E_f t₀) (E_f t₀)).re +
        obsNormSq μ_S (fun x ↦ E_f t x - E_f t₀ x)) =
      fun t ↦ obsNormSq μ_S (E_f t) := by
    ext t
    have hpol := obsNormSq_sub_eq hInt₀ (hInt_all t) (hInt_in t)
    have hsym : obsNormSq μ_S (fun x ↦ E_f t x - E_f t₀ x) =
        obsNormSq μ_S (fun x ↦ E_f t₀ x - E_f t x) := by
      simp only [obsNormSq_def, norm_sub_rev]
    have hdiag : (similarityFn μ_S (E_f t₀) (E_f t₀)).re = obsNormSq μ_S (E_f t₀) := by
      rw [similarityFn_eq_obsInner, obsInner_def, obsNormSq_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (hInt_in t₀)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hsym, hpol, similarityFn_eq_obsInner, Complex.sub_re, hdiag]
    ring
  rw [hfun] at hre
  refine hre.congr_deriv ?_
  simp only [sub_zero, zero_add, add_zero, one_mul]

/-- Dominated-convergence derivative of `costNormDiffSq` at $t_0$:
$\frac{\mathrm{d}}{\mathrm{d}t}\|\mathbf{E}_d - \mathbf{E}_f(t)\|_S^2 =
  2\,\Re\bigl(M_{\mathbf{E}_f(t_0) - \mathbf{E}_d}(\partial_t \mathbf{E}_f(t_0))\bigr)$
(Section 3.3.2, line 460–462; adjoint source $\mathbf{J}_a = \mathbf{E}_f(t_0)^* - \mathbf{E}_d^*$,
$\beta = 1$). -/
theorem hasDerivAt_costNormDiffSq_of_dominated
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f dE_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {t₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x ↦ ‖E_f t x‖ ^ 2) μ_S)
    (hF_int : Integrable (fun x ↦ ‖E_f t₀ x‖ ^ 2) μ_S)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ 2 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (E_f t₀ x)) (dE_f t₀ x)).re) μ_S)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound μ_S)
    (hbound : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      ‖2 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (E_f t x)) (dE_f t x)).re‖ ≤ bound x)
    (hdiff : ∀ᵐ x ∂μ_S, ∀ t ∈ s, HasDerivAt (fun r ↦ E_f r x) (dE_f t x) t)
    (hInt_sim_f : Integrable
      (fun x ↦ Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (E_f t₀ x)) (dE_f t₀ x)) μ_S)
    (hInt_sim_d : Integrable
      (fun x ↦ Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (E_d x)) (dE_f t₀ x)) μ_S)
    (hMd : HasDerivAt (fun t ↦ similarityFn μ_S E_d (E_f t)) (similarityFn μ_S E_d (dE_f t₀)) t₀)
    (hInt_d : Integrable (fun x ↦ ‖E_d x‖ ^ 2) μ_S)
    (hInt_all : ∀ t, Integrable (fun x ↦ ‖E_f t x‖ ^ 2) μ_S)
    (hInt_in : ∀ t, Integrable (fun x ↦ ⟪E_d x, E_f t x⟫_ℂ) μ_S) :
    HasDerivAt (fun t ↦ costNormDiffSq μ_S E_d (E_f t))
      (2 * (1 * similarityFn μ_S (fun x ↦ E_f t₀ x - E_d x) (dE_f t₀)).re) t₀ := by
  have hnorm := hasDerivAt_obsNormSq_of_dominated hs hF_meas hF_int hF'_meas hbound_int
    hbound hdiff hInt_sim_f
  have hcomb : HasDerivAt
      (fun t ↦ obsNormSq μ_S E_d + obsNormSq μ_S (E_f t) - 2 * (similarityFn μ_S E_d (E_f t)).re)
      (0 + 2 * (1 * similarityFn μ_S (E_f t₀) (dE_f t₀)).re -
        2 * (similarityFn μ_S E_d (dE_f t₀)).re) t₀ :=
    ((hasDerivAt_const t₀ _).add hnorm).sub
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hMd).const_mul 2)
  have hfun :
      (fun t ↦ obsNormSq μ_S E_d + obsNormSq μ_S (E_f t) -
        2 * (similarityFn μ_S E_d (E_f t)).re) =
      fun t ↦ costNormDiffSq μ_S E_d (E_f t) := by
    ext t
    rw [costNormDiffSq_def, obsNormSq_sub_eq hInt_d (hInt_all t) (hInt_in t),
      similarityFn_eq_obsInner]
  rw [hfun] at hcomb
  refine hcomb.congr_deriv ?_
  have hlin : similarityFn μ_S (fun x ↦ E_f t₀ x - E_d x) (dE_f t₀) =
      similarityFn μ_S (E_f t₀) (dE_f t₀) - similarityFn μ_S E_d (dE_f t₀) := by
    rw [similarityFn_def, similarityFn_def, similarityFn_def, ← integral_sub hInt_sim_f hInt_sim_d]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hconj : Elasticity.conjPlanarVec (E_f t₀ x - E_d x) =
        Elasticity.conjPlanarVec (E_f t₀ x) - Elasticity.conjPlanarVec (E_d x) := by
      apply Elasticity.euclideanFinTwo_ext <;> simp [Elasticity.conjPlanarVec_apply]
    rw [hconj, Elasticity.planarBilinDot_sub_left]
  rw [hlin, one_mul, one_mul, Complex.sub_re]
  ring

/-- Derivative of `costNormDiffSq` in terms of $M_{\mathbf{E}_f(t_0) - \mathbf{E}_d}$
(Section 3.3.2, line 462):
$\frac{\mathrm{d}}{\mathrm{d}t}\|\mathbf{E}_d - \mathbf{E}_f(t)\|_S^2 =
  2\,\Re(M_{\mathrm{diff}}')$, corresponding to adjoint source
$\mathbf{J}_a = (\mathbf{E}_f(t_0) - \mathbf{E}_d)^*$ and $\beta_{\mathrm{cost}} = 1$. -/
theorem hasDerivAt_costNormDiffSq
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {M_Ef' M_Ed' M_diff' : ℂ} {t₀ : ℝ}
    (hInt_d : Integrable (fun x ↦ ‖E_d x‖ ^ 2) μ_S)
    (hInt_all : ∀ t, Integrable (fun x ↦ ‖E_f t x‖ ^ 2) μ_S)
    (hInt_in : ∀ t, Integrable (fun x ↦ ⟪E_d x, E_f t x⟫_ℂ) μ_S)
    (hNorm : HasDerivAt (fun t ↦ obsNormSq μ_S (E_f t)) (2 * M_Ef'.re) t₀)
    (hMd : HasDerivAt (fun t ↦ similarityFn μ_S E_d (E_f t)) M_Ed' t₀)
    (hdiff : M_diff' = M_Ef' - M_Ed') :
    HasDerivAt (fun t ↦ costNormDiffSq μ_S E_d (E_f t)) (2 * (1 * M_diff').re) t₀ := by
  have hcomb : HasDerivAt
      (fun t ↦ obsNormSq μ_S E_d + obsNormSq μ_S (E_f t) - 2 * (similarityFn μ_S E_d (E_f t)).re)
      (0 + 2 * M_Ef'.re - 2 * M_Ed'.re) t₀ :=
    ((hasDerivAt_const t₀ _).add hNorm).sub
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hMd).const_mul 2)
  have hfun :
      (fun t ↦ obsNormSq μ_S E_d + obsNormSq μ_S (E_f t) -
        2 * (similarityFn μ_S E_d (E_f t)).re) =
      fun t ↦ costNormDiffSq μ_S E_d (E_f t) := by
    ext t
    rw [costNormDiffSq_def, obsNormSq_sub_eq hInt_d (hInt_all t) (hInt_in t),
      similarityFn_eq_obsInner]
  rw [hfun] at hcomb
  refine hcomb.congr_deriv ?_
  rw [hdiff, one_mul, Complex.sub_re]
  ring

/-! #### 3.3.3 Angle Between the Target and Forward Field (lines 464–476) -/

/-- Cost functional 3 (Section 3.3.3, line 467): normalized squared projection (angle metric)
$$I = \frac{|\langle \mathbf{E}_d, \mathbf{E}_f \rangle_S|^2}
           {\|\mathbf{E}_d\|_S^2 \|\mathbf{E}_f\|_S^2}
    = \frac{|M_{\mathbf{E}_d}|^2}{\|\mathbf{E}_d\|_S^2 \|\mathbf{E}_f\|_S^2}.$$ -/
def costFieldAngle (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ‖similarityFn μ_S E_d E_f‖ ^ 2 / (obsNormSq μ_S E_d * obsNormSq μ_S E_f)

/-- Definitional unfolding of `costFieldAngle`. -/
lemma costFieldAngle_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    costFieldAngle μ_S E_d E_f =
      ‖similarityFn μ_S E_d E_f‖ ^ 2 / (obsNormSq μ_S E_d * obsNormSq μ_S E_f) := rfl

/-- Quotient-rule derivative of `costFieldAngle` (Section 3.3.3, line 471):
$$\frac{\mathrm{d}I}{\mathrm{d}t}(t_0) =
  \frac{\|\mathbf{E}_f(t_0)\|_S^2\,D_{\mathrm{num}} -
        |M_{\mathbf{E}_d}(t_0)|^2\,D_{\mathrm{den}}}
       {\|\mathbf{E}_d\|_S^2 \|\mathbf{E}_f(t_0)\|_S^4}.$$ -/
theorem hasDerivAt_costFieldAngle
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {D_num D_den t₀ : ℝ}
    (hDd : obsNormSq μ_S E_d ≠ 0)
    (hDf : obsNormSq μ_S (E_f t₀) ≠ 0)
    (hnum : HasDerivAt (fun t ↦ costScalarProdMagSq μ_S E_d (E_f t)) D_num t₀)
    (hden : HasDerivAt (fun t ↦ obsNormSq μ_S (E_f t)) D_den t₀) :
    HasDerivAt (fun t ↦ costFieldAngle μ_S E_d (E_f t))
      ((obsNormSq μ_S (E_f t₀) * D_num -
          ‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 * D_den) /
        (obsNormSq μ_S E_d * obsNormSq μ_S (E_f t₀) ^ 2)) t₀ := by
  have hprod_ne : obsNormSq μ_S E_d * obsNormSq μ_S (E_f t₀) ≠ 0 := mul_ne_zero hDd hDf
  have hquot := hnum.div (hden.const_mul (obsNormSq μ_S E_d)) hprod_ne
  refine hquot.congr_deriv ?_
  rw [costScalarProdMagSq_def]
  field_simp [hDd, hDf]

/-- Combination of the two adjoint problems of Section 3.3.3 ($\mathbf{J}_{a,1} = \mathbf{E}_d^*$
and $\mathbf{J}_{a,2} = \mathbf{E}_f(t_0)^*$) into a single linear adjoint field
$\alpha_1 \mathbf{E}_{a,1} + \alpha_2 \mathbf{E}_{a,2}$ with multiplier $\beta = 1$ in
`adjointBoundaryGrad`. -/
theorem hasDerivAt_costFieldAngle_single_adjoint
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {t₀ ω : ℝ} {ε₀ ε_i : ℂ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {E_a1 E_a2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hDd : obsNormSq μ_S E_d ≠ 0)
    (hDf : obsNormSq μ_S (E_f t₀) ≠ 0)
    (hnum : HasDerivAt (fun t ↦ costScalarProdMagSq μ_S E_d (E_f t))
      (adjointBoundaryGrad
        (star (similarityFn μ_S E_d (E_f t₀)) * (Complex.I * (ω : ℂ) * (ε_i - ε₀)))
        Ω w E_a1 (E_f t₀)) t₀)
    (hden : HasDerivAt (fun t ↦ obsNormSq μ_S (E_f t))
      (adjointBoundaryGrad (1 * (Complex.I * (ω : ℂ) * (ε_i - ε₀))) Ω w E_a2 (E_f t₀)) t₀)
    (hInt₁ : Integrable
      (fun x ↦ Elasticity.planarBilinDot (E_a1 x) (E_f t₀ x) * (w x : ℂ))
      (TauCeti.PDE.surfaceMeasure Ω))
    (hInt₂ : Integrable
      (fun x ↦ Elasticity.planarBilinDot (E_a2 x) (E_f t₀ x) * (w x : ℂ))
      (TauCeti.PDE.surfaceMeasure Ω)) :
    let denom : ℝ := obsNormSq μ_S E_d * obsNormSq μ_S (E_f t₀) ^ 2
    let α₁ : ℂ := ((obsNormSq μ_S (E_f t₀) / denom : ℝ) : ℂ) *
      star (similarityFn μ_S E_d (E_f t₀))
    let α₂ : ℂ := -((‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 / denom : ℝ) : ℂ)
    HasDerivAt (fun t ↦ costFieldAngle μ_S E_d (E_f t))
      (adjointBoundaryGrad (1 * (Complex.I * (ω : ℂ) * (ε_i - ε₀))) Ω w
        (fun x ↦ α₁ • E_a1 x + α₂ • E_a2 x) (E_f t₀)) t₀ := by
  dsimp only
  set denom : ℝ := obsNormSq μ_S E_d * obsNormSq μ_S (E_f t₀) ^ 2
  set c_geom : ℂ := Complex.I * (ω : ℂ) * (ε_i - ε₀)
  refine (hasDerivAt_costFieldAngle hDd hDf hnum hden).congr_deriv ?_
  have hsplit :
      (obsNormSq μ_S (E_f t₀) *
          adjointBoundaryGrad (star (similarityFn μ_S E_d (E_f t₀)) * c_geom) Ω w E_a1 (E_f t₀) -
        ‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 *
          adjointBoundaryGrad (1 * c_geom) Ω w E_a2 (E_f t₀)) / denom =
      (obsNormSq μ_S (E_f t₀) / denom) *
          adjointBoundaryGrad (star (similarityFn μ_S E_d (E_f t₀)) * c_geom) Ω w E_a1 (E_f t₀) +
        (-(‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 / denom)) *
          adjointBoundaryGrad (1 * c_geom) Ω w E_a2 (E_f t₀) := by ring
  rw [hsplit, adjointBoundaryGrad_real_mul, adjointBoundaryGrad_real_mul]
  have hscale :
      adjointBoundaryGrad (1 * c_geom) Ω w
        (fun x ↦ (((obsNormSq μ_S (E_f t₀) / denom : ℝ) : ℂ) *
            star (similarityFn μ_S E_d (E_f t₀))) • E_a1 x +
          (-((‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 / denom : ℝ) : ℂ)) • E_a2 x) (E_f t₀) =
      adjointBoundaryGrad
        ((((obsNormSq μ_S (E_f t₀) / denom : ℝ) : ℂ) * star (similarityFn μ_S E_d (E_f t₀))) *
          c_geom) Ω w E_a1 (E_f t₀) +
      adjointBoundaryGrad
        ((-((‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 / denom : ℝ) : ℂ)) * c_geom)
        Ω w E_a2 (E_f t₀) := by
    rw [adjointBoundaryGrad_def, adjointBoundaryGrad_def, adjointBoundaryGrad_def, one_mul]
    set I₁ : ℂ := ∫ x, Elasticity.planarBilinDot (E_a1 x) (E_f t₀ x) * (w x : ℂ)
      ∂TauCeti.PDE.surfaceMeasure Ω
    set I₂ : ℂ := ∫ x, Elasticity.planarBilinDot (E_a2 x) (E_f t₀ x) * (w x : ℂ)
      ∂TauCeti.PDE.surfaceMeasure Ω
    set Icomb : ℂ := ∫ x, Elasticity.planarBilinDot
      ((((obsNormSq μ_S (E_f t₀) / denom : ℝ) : ℂ) *
          star (similarityFn μ_S E_d (E_f t₀))) • E_a1 x +
        (-((‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 / denom : ℝ) : ℂ)) • E_a2 x)
      (E_f t₀ x) * (w x : ℂ) ∂TauCeti.PDE.surfaceMeasure Ω
    have hIcomb : Icomb =
        (((obsNormSq μ_S (E_f t₀) / denom : ℝ) : ℂ) * star (similarityFn μ_S E_d (E_f t₀))) *
          I₁ +
        (-((‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 / denom : ℝ) : ℂ)) * I₂ := by
      have hcongr :
          (fun x ↦ Elasticity.planarBilinDot
            ((((obsNormSq μ_S (E_f t₀) / denom : ℝ) : ℂ) *
                star (similarityFn μ_S E_d (E_f t₀))) • E_a1 x +
              (-((‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 / denom : ℝ) : ℂ)) • E_a2 x)
            (E_f t₀ x) * (w x : ℂ)) =
          fun x ↦
            (((obsNormSq μ_S (E_f t₀) / denom : ℝ) : ℂ) * star (similarityFn μ_S E_d (E_f t₀))) *
              (Elasticity.planarBilinDot (E_a1 x) (E_f t₀ x) * (w x : ℂ)) +
            (-((‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 / denom : ℝ) : ℂ)) *
              (Elasticity.planarBilinDot (E_a2 x) (E_f t₀ x) * (w x : ℂ)) := by
        ext x
        rw [Elasticity.planarBilinDot_add_left, Elasticity.planarBilinDot_smul_left,
          Elasticity.planarBilinDot_smul_left]
        ring
      dsimp only [Icomb, I₁, I₂]
      rw [hcongr, integral_add (hInt₁.const_mul _) (hInt₂.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hIcomb]
    have hmul_eq : c_geom *
        ((((obsNormSq μ_S (E_f t₀) / denom : ℝ) : ℂ) * star (similarityFn μ_S E_d (E_f t₀))) *
          I₁ +
        (-((‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 / denom : ℝ) : ℂ)) * I₂) =
        ((((obsNormSq μ_S (E_f t₀) / denom : ℝ) : ℂ) * star (similarityFn μ_S E_d (E_f t₀))) *
          c_geom) * I₁ +
        ((-((‖similarityFn μ_S E_d (E_f t₀)‖ ^ 2 / denom : ℝ) : ℂ)) * c_geom) * I₂ := by
      ring
    rw [hmul_eq, Complex.add_re]
    ring
  rw [hscale]
  congr 1 <;> congr 1 <;> simp [mul_assoc]

/-! #### 3.3.4 Squared Difference of the Squared Norms -/

/-- Cost functional 4 (Section 3.3.4, line 481): intensity-profile discrepancy
$$I = \int_S \bigl(|\mathbf{E}_d(\mathbf{x})|^2 - |\mathbf{E}_f(\mathbf{x})|^2\bigr)^2\,
  \mathrm{d}\mu_S(\mathbf{x}).$$ -/
def costSqDiffSqNorms (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ∫ x, (‖E_d x‖ ^ 2 - ‖E_f x‖ ^ 2) ^ 2 ∂μ_S

/-- Definitional unfolding of `costSqDiffSqNorms`. -/
lemma costSqDiffSqNorms_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    costSqDiffSqNorms μ_S E_d E_f = ∫ x, (‖E_d x‖ ^ 2 - ‖E_f x‖ ^ 2) ^ 2 ∂μ_S := rfl

/-- Dominated-convergence derivative of `costSqDiffSqNorms` at $t_0$ (`\label{eqn_cost_4_4}`,
lines 500–506):
$$\frac{\mathrm{d}}{\mathrm{d}t}\int_S \bigl(|\mathbf{E}_d|^2 - |\mathbf{E}_f(t)|^2\bigr)^2\,
  \mathrm{d}\mu_S = 2\bigl(2\,\Re(M_{\mathbf{w}}(\partial_t \mathbf{E}_f(t_0)))\bigr)
  = 4\,\Re(M_{\mathbf{w}}(\partial_t \mathbf{E}_f(t_0))),$$
with $\mathbf{w}(\mathbf{x}) = (|\mathbf{E}_f(t_0, \mathbf{x})|^2 - |\mathbf{E}_d(\mathbf{x})|^2)
\mathbf{E}_f(t_0, \mathbf{x})$, adjoint source
$\mathbf{J}_a = (|\mathbf{E}_f(t_0)|^2 - |\mathbf{E}_d|^2)\mathbf{E}_f(t_0)^*$, and
multiplier $\beta = 2$. -/
theorem hasDerivAt_costSqDiffSqNorms
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f dE_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {t₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ (‖E_d x‖ ^ 2 - ‖E_f t x‖ ^ 2) ^ 2) μ_S)
    (hF_int : Integrable (fun x ↦ (‖E_d x‖ ^ 2 - ‖E_f t₀ x‖ ^ 2) ^ 2) μ_S)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ 4 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec
          ((((‖E_f t₀ x‖ ^ 2 - ‖E_d x‖ ^ 2 : ℝ) : ℂ)) • E_f t₀ x))
        (dE_f t₀ x)).re) μ_S)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound μ_S)
    (hbound : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      ‖4 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec
          ((((‖E_f t x‖ ^ 2 - ‖E_d x‖ ^ 2 : ℝ) : ℂ)) • E_f t x))
        (dE_f t x)).re‖ ≤ bound x)
    (hdiff : ∀ᵐ x ∂μ_S, ∀ t ∈ s, HasDerivAt (fun r ↦ E_f r x) (dE_f t x) t)
    (hInt_sim : Integrable
      (fun x ↦ Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec
          ((((‖E_f t₀ x‖ ^ 2 - ‖E_d x‖ ^ 2 : ℝ) : ℂ)) • E_f t₀ x))
        (dE_f t₀ x)) μ_S) :
    let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ (((‖E_f t₀ x‖ ^ 2 - ‖E_d x‖ ^ 2 : ℝ) : ℂ)) • E_f t₀ x
    HasDerivAt (fun t ↦ costSqDiffSqNorms μ_S E_d (E_f t))
      (2 * (2 * (similarityFn μ_S w (dE_f t₀)).re)) t₀ := by
  dsimp only
  have hdiff' : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      HasDerivAt (fun r ↦ (‖E_d x‖ ^ 2 - ‖E_f r x‖ ^ 2) ^ 2)
        (4 * (Elasticity.planarBilinDot
          (Elasticity.conjPlanarVec
            ((((‖E_f t x‖ ^ 2 - ‖E_d x‖ ^ 2 : ℝ) : ℂ)) • E_f t x))
          (dE_f t x)).re) t :=
    hdiff.mono fun x hx t ht ↦ hasDerivAt_sq_diff_normSq_euclideanFinTwo (E_d x) (hx t ht)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hdiff').2
  refine hd.congr_deriv ?_
  rw [integral_const_mul, similarityFn_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hInt_sim]
  simp only [Complex.reCLM_apply]
  ring

/-! #### 3.3.5 Angle Between the Square of the Norms (lines 508–522) -/

/-- Intensity overlap numerator factor $F = \int_S |\mathbf{E}_d(\mathbf{x})|^2
|\mathbf{E}_f(\mathbf{x})|^2\,\mathrm{d}\mu_S(\mathbf{x})$ (Section 3.3.5, line 515). -/
def costIntensityOverlap (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ∫ x, ‖E_d x‖ ^ 2 * ‖E_f x‖ ^ 2 ∂μ_S

/-- Definitional unfolding of `costIntensityOverlap`. -/
lemma costIntensityOverlap_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    costIntensityOverlap μ_S E_d E_f = ∫ x, ‖E_d x‖ ^ 2 * ‖E_f x‖ ^ 2 ∂μ_S := rfl

/-- Fourth-power intensity normalization factor $G = \int_S |\mathbf{E}_f(\mathbf{x})|^4\,
\mathrm{d}\mu_S(\mathbf{x})$ (Section 3.3.5, line 515). -/
def costIntensityQuartic (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ∫ x, ‖E_f x‖ ^ 4 ∂μ_S

/-- Definitional unfolding of `costIntensityQuartic`. -/
lemma costIntensityQuartic_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    costIntensityQuartic μ_S E_f = ∫ x, ‖E_f x‖ ^ 4 ∂μ_S := rfl

/-- Cost functional 5 (Section 3.3.5, line 511): squared normalized overlap of field intensities
$$I = \frac{\left(\int_S |\mathbf{E}_d|^2 |\mathbf{E}_f|^2\,\mathrm{d}\mu_S\right)^2}
           {\int_S |\mathbf{E}_d|^4\,\mathrm{d}\mu_S \int_S |\mathbf{E}_f|^4\,\mathrm{d}\mu_S}
    = \frac{F^2}{G\,H}.$$ -/
def costSqNormAngle (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  costIntensityOverlap μ_S E_d E_f ^ 2 /
    (costIntensityQuartic μ_S E_f * costIntensityQuartic μ_S E_d)

/-- Definitional unfolding of `costSqNormAngle`. -/
lemma costSqNormAngle_def (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
    (E_d E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    costSqNormAngle μ_S E_d E_f =
      costIntensityOverlap μ_S E_d E_f ^ 2 /
        (costIntensityQuartic μ_S E_f * costIntensityQuartic μ_S E_d) := rfl

/-- Dominated-convergence derivative of $F(t) = \int_S |\mathbf{E}_d|^2 |\mathbf{E}_f(t)|^2\,
\mathrm{d}\mu_S$ at $t_0$ (`\label{eqn_cost_4_3}` and Section 3.3.5):
$\frac{\mathrm{d}F}{\mathrm{d}t}(t_0) = 2\bigl(1 \cdot \Re(M_{\mathbf{w}_F}(\partial_t
\mathbf{E}_f(t_0)))\bigr)$ with pointwise weight
$\mathbf{w}_F(\mathbf{x}) = |\mathbf{E}_d(\mathbf{x})|^2 \mathbf{E}_f(t_0, \mathbf{x})$,
adjoint source $\mathbf{J}_a(\mathbf{x}) = |\mathbf{E}_d(\mathbf{x})|^2
\mathbf{E}_f(t_0, \mathbf{x})^*$, and $\beta = 1$. -/
theorem hasDerivAt_costIntensityOverlap
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f dE_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {t₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ ‖E_d x‖ ^ 2 * ‖E_f t x‖ ^ 2) μ_S)
    (hF_int : Integrable (fun x ↦ ‖E_d x‖ ^ 2 * ‖E_f t₀ x‖ ^ 2) μ_S)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ 2 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (((‖E_d x‖ ^ 2 : ℝ) : ℂ) • E_f t₀ x))
        (dE_f t₀ x)).re) μ_S)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound μ_S)
    (hbound : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      ‖2 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (((‖E_d x‖ ^ 2 : ℝ) : ℂ) • E_f t x))
        (dE_f t x)).re‖ ≤ bound x)
    (hdiff : ∀ᵐ x ∂μ_S, ∀ t ∈ s, HasDerivAt (fun r ↦ E_f r x) (dE_f t x) t)
    (hInt_sim : Integrable
      (fun x ↦ Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (((‖E_d x‖ ^ 2 : ℝ) : ℂ) • E_f t₀ x))
        (dE_f t₀ x)) μ_S) :
    let w_F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ ((‖E_d x‖ ^ 2 : ℝ) : ℂ) • E_f t₀ x
    HasDerivAt (fun t ↦ costIntensityOverlap μ_S E_d (E_f t))
      (2 * (1 * (similarityFn μ_S w_F (dE_f t₀)).re)) t₀ := by
  dsimp only
  have hdiff' : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      HasDerivAt (fun r ↦ ‖E_d x‖ ^ 2 * ‖E_f r x‖ ^ 2)
        (2 * (Elasticity.planarBilinDot
          (Elasticity.conjPlanarVec (((‖E_d x‖ ^ 2 : ℝ) : ℂ) • E_f t x))
          (dE_f t x)).re) t :=
    hdiff.mono fun x hx t ht ↦ by
      refine ((hasDerivAt_normSq_euclideanFinTwo (hx t ht)).const_mul (‖E_d x‖ ^ 2)).congr_deriv ?_
      rw [re_planarBilinDot_conj_ofReal_smul]
      ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hdiff').2
  refine hd.congr_deriv ?_
  rw [integral_const_mul, one_mul, similarityFn_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hInt_sim]
  simp only [Complex.reCLM_apply]

/-- Dominated-convergence derivative of $G(t) = \int_S |\mathbf{E}_f(t)|^4\,\mathrm{d}\mu_S$ at
$t_0$ (`\label{eqn_cost_4_2}` and Section 3.3.5):
$\frac{\mathrm{d}G}{\mathrm{d}t}(t_0) = 2\bigl(2\,\Re(M_{\mathbf{w}_G}(\partial_t
\mathbf{E}_f(t_0)))\bigr)$ with pointwise weight
$\mathbf{w}_G(\mathbf{x}) = |\mathbf{E}_f(t_0, \mathbf{x})|^2 \mathbf{E}_f(t_0, \mathbf{x})$,
adjoint source $\mathbf{J}_a(\mathbf{x}) = |\mathbf{E}_f(t_0, \mathbf{x})|^2
\mathbf{E}_f(t_0, \mathbf{x})^*$, and $\beta = 2$. -/
theorem hasDerivAt_costIntensityQuartic
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_f dE_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {t₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x ↦ ‖E_f t x‖ ^ 4) μ_S)
    (hF_int : Integrable (fun x ↦ ‖E_f t₀ x‖ ^ 4) μ_S)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ 4 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (((‖E_f t₀ x‖ ^ 2 : ℝ) : ℂ) • E_f t₀ x))
        (dE_f t₀ x)).re) μ_S)
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ} (hbound_int : Integrable bound μ_S)
    (hbound : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      ‖4 * (Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (((‖E_f t x‖ ^ 2 : ℝ) : ℂ) • E_f t x))
        (dE_f t x)).re‖ ≤ bound x)
    (hdiff : ∀ᵐ x ∂μ_S, ∀ t ∈ s, HasDerivAt (fun r ↦ E_f r x) (dE_f t x) t)
    (hInt_sim : Integrable
      (fun x ↦ Elasticity.planarBilinDot
        (Elasticity.conjPlanarVec (((‖E_f t₀ x‖ ^ 2 : ℝ) : ℂ) • E_f t₀ x))
        (dE_f t₀ x)) μ_S) :
    let w_G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ ((‖E_f t₀ x‖ ^ 2 : ℝ) : ℂ) • E_f t₀ x
    HasDerivAt (fun t ↦ costIntensityQuartic μ_S (E_f t))
      (2 * (2 * (similarityFn μ_S w_G (dE_f t₀)).re)) t₀ := by
  dsimp only
  have hdiff' : ∀ᵐ x ∂μ_S, ∀ t ∈ s,
      HasDerivAt (fun r ↦ ‖E_f r x‖ ^ 4)
        (4 * (Elasticity.planarBilinDot
          (Elasticity.conjPlanarVec (((‖E_f t x‖ ^ 2 : ℝ) : ℂ) • E_f t x))
          (dE_f t x)).re) t :=
    hdiff.mono fun x hx t ht ↦ hasDerivAt_normPowFour_euclideanFinTwo (hx t ht)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hdiff').2
  refine hd.congr_deriv ?_
  rw [integral_const_mul, similarityFn_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hInt_sim]
  simp only [Complex.reCLM_apply]
  ring

/-- Quotient-rule derivative of `costSqNormAngle` (Section 3.3.5, line 519):
$$\frac{\mathrm{d}I}{\mathrm{d}t}(t_0) = \frac{(2 F F') G - F^2 G'}{G^2 H}.$$ -/
theorem hasDerivAt_costSqNormAngle
    {μ_S : Measure (EuclideanSpace ℝ (Fin 2))}
    {E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {F' G' t₀ : ℝ}
    (hG : costIntensityQuartic μ_S (E_f t₀) ≠ 0)
    (hH : costIntensityQuartic μ_S E_d ≠ 0)
    (hF' : HasDerivAt (fun t ↦ costIntensityOverlap μ_S E_d (E_f t)) F' t₀)
    (hG' : HasDerivAt (fun t ↦ costIntensityQuartic μ_S (E_f t)) G' t₀) :
    HasDerivAt (fun t ↦ costSqNormAngle μ_S E_d (E_f t))
      ((2 * costIntensityOverlap μ_S E_d (E_f t₀) * F' *
          costIntensityQuartic μ_S (E_f t₀) -
        costIntensityOverlap μ_S E_d (E_f t₀) ^ 2 * G') /
        (costIntensityQuartic μ_S (E_f t₀) ^ 2 * costIntensityQuartic μ_S E_d)) t₀ := by
  have hden_ne : costIntensityQuartic μ_S (E_f t₀) * costIntensityQuartic μ_S E_d ≠ 0 :=
    mul_ne_zero hG hH
  have hnum : HasDerivAt (fun t ↦ costIntensityOverlap μ_S E_d (E_f t) ^ 2)
      (2 * costIntensityOverlap μ_S E_d (E_f t₀) * F') t₀ :=
    ((hF'.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp [pow_one])
  have hquot := hnum.div (hG'.mul_const (costIntensityQuartic μ_S E_d)) hden_ne
  refine hquot.congr_deriv ?_
  field_simp [hG, hH]

/-- **Source Erratum Witness (`Main_ArXiv.tex`, line 521)**: for an exit segment `μ_S =
exitSegmentMeasure a b` of length `‖b - a‖ = 2` and unit-amplitude constant fields
$\mathbf{E}_d(\mathbf{x}) = \mathbf{E}_f(\mathbf{x}) = \hat{\mathbf{i}}_y$ perturbed along
$\partial_t \mathbf{E}_f = \hat{\mathbf{i}}_y$, replacing the pointwise squared magnitude
$|\mathbf{E}_d(\mathbf{x})|^2 = 1$ in the adjoint source for $F$ by the integrated $L^2(S)$ norm
$\|\mathbf{E}_d\|_S^2 = 2$ (as written in line 521) yields `2` times the true derivative of $F$
(and similarly `2` times the true derivative of $G$). -/
theorem line_521_norm_vs_pointwise_discrepancy
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : ‖b - a‖ = 2) :
    let μ_S : Measure (EuclideanSpace ℝ (Fin 2)) := exitSegmentMeasure a b
    let u_y : EuclideanSpace ℂ (Fin 2) := Elasticity.planarVecMk 0 1
    let E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun _ ↦ u_y
    let E_f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun _ ↦ u_y
    let dE_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun _ ↦ u_y
    let w_F_true : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun x ↦ ((‖E_d x‖ ^ 2 : ℝ) : ℂ) • E_f₀ x
    let w_F_line521 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun _ ↦ ((obsNormSq μ_S E_d : ℝ) : ℂ) • E_f₀ 0
    let dF_true : ℝ := 2 * (1 * (similarityFn μ_S w_F_true dE_f).re)
    let dF_line521 : ℝ := 2 * (1 * (similarityFn μ_S w_F_line521 dE_f).re)
    obsNormSq μ_S E_d = 2 ∧
      dF_true = 4 ∧
      dF_line521 = 8 ∧
      dF_line521 = 2 * dF_true ∧
      dF_line521 ≠ dF_true := by
  dsimp only
  set μ_S : Measure (EuclideanSpace ℝ (Fin 2)) := exitSegmentMeasure a b
  set u_y : EuclideanSpace ℂ (Fin 2) := Elasticity.planarVecMk 0 1
  have hu_norm : ‖u_y‖ ^ 2 = 1 := by
    rw [normSq_euclideanFinTwo]
    simp [u_y]
  have hdot : Elasticity.planarBilinDot (Elasticity.conjPlanarVec u_y) u_y = 1 := by
    simp [u_y, Elasticity.planarBilinDot_def, Elasticity.conjPlanarVec_apply]
  have hmeas : (volume.restrict (Set.Icc (0 : ℝ) ‖b - a‖)).real Set.univ = 2 := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, hab,
      ENNReal.toReal_ofReal (by norm_num)]
  have hobs : obsNormSq μ_S (fun _ ↦ u_y) = 2 := by
    rw [obsNormSq_def, integral_exitSegmentMeasure a b aestronglyMeasurable_const]
    simp only [hu_norm, integral_const, smul_eq_mul, mul_one, hmeas]
  have hsim_unit : (similarityFn μ_S (fun _ ↦ u_y) (fun _ ↦ u_y)).re = 2 := by
    rw [similarityFn_def, integral_exitSegmentMeasure a b aestronglyMeasurable_const]
    simp [hdot, integral_const, hmeas]
  have hw_true_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((‖(fun _ : EuclideanSpace ℝ (Fin 2) ↦ u_y) x‖ ^ 2 : ℝ) : ℂ) • u_y) = fun _ ↦ u_y := by
    ext x
    simp [hu_norm]
  have hw_521_eq : (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      ((obsNormSq μ_S (fun _ ↦ u_y) : ℝ) : ℂ) • u_y) = fun _ ↦ ((2 : ℝ) : ℂ) • u_y := by
    ext x
    rw [hobs]
  have hsim_521 : (similarityFn μ_S (fun _ ↦ ((2 : ℝ) : ℂ) • u_y) (fun _ ↦ u_y)).re = 4 := by
    rw [similarityFn_def, integral_exitSegmentMeasure a b aestronglyMeasurable_const,
      integral_const, hmeas, conjPlanarVec_ofReal_smul 2 u_y,
      Elasticity.planarBilinDot_smul_left, hdot, mul_one, Complex.real_smul, Complex.re_ofReal_mul]
    norm_num
  refine ⟨hobs, ?_, ?_, ?_, ?_⟩
  · rw [hw_true_eq, one_mul, hsim_unit]
    norm_num
  · rw [hw_521_eq, one_mul, hsim_521]
    norm_num
  · rw [hw_true_eq, hw_521_eq, one_mul, one_mul, hsim_unit, hsim_521]
    norm_num
  · rw [hw_true_eq, hw_521_eq, one_mul, one_mul, hsim_unit, hsim_521]
    norm_num

/-! #### 3.3.6 Square Norm of the Field at a Given Point (lines 523–543) -/

/-- Cost functional 6 (Section 3.3.6, line 526): focal-point electric field intensity
$I = |\mathbf{E}_f(\mathbf{x}_0)|^2$ at a prescribed point $\mathbf{x}_0 \in \mathbb{R}^2$. -/
def costPointNormSq (x₀ : EuclideanSpace ℝ (Fin 2))
    (E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ‖E_f x₀‖ ^ 2

/-- Definitional unfolding of `costPointNormSq`. -/
lemma costPointNormSq_def (x₀ : EuclideanSpace ℝ (Fin 2))
    (E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    costPointNormSq x₀ E_f = ‖E_f x₀‖ ^ 2 := rfl

/-- Evaluating `similarityFn` against the Dirac measure `Measure.dirac x₀` with weight
$\mathbf{w}(\mathbf{x}) = \mathbf{w}_0$ recovers the pointwise pairing
$\mathbf{w}_0^* \cdot \mathbf{E}_f(\mathbf{x}_0)$ (Section 3.3.6, line 538). -/
theorem similarityFn_dirac (x₀ : EuclideanSpace ℝ (Fin 2))
    (w₀ : EuclideanSpace ℂ (Fin 2))
    (E_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    similarityFn (Measure.dirac x₀) (fun _ ↦ w₀) E_f =
      Elasticity.planarBilinDot (Elasticity.conjPlanarVec w₀) (E_f x₀) := by
  rw [similarityFn_def, integral_dirac]

/-- Evaluating `greenRadiatedField` against the Dirac measure `Measure.dirac x₀` with dipole
moment $\mathbf{J}_0$ recovers the point-dipole field $\mathbf{G}(\mathbf{x}, \mathbf{x}_0)
\mathbf{J}_0$ (Section 3.3.6, line 540–542). -/
theorem greenRadiatedField_dirac
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (J₀ : EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    greenRadiatedField G (Measure.dirac x₀) (fun _ ↦ J₀) x =
      planarMatMulVec (G x x₀) J₀ := by
  rw [greenRadiatedField_def, integral_dirac]

/-- Derivative of `costPointNormSq` at $t_0$ (Section 3.3.6, line 536):
$$\frac{\mathrm{d}}{\mathrm{d}t}|\mathbf{E}_f(t, \mathbf{x}_0)|^2 =
  2\bigl(1 \cdot \Re(M_{\mathbf{w}}(\partial_t \mathbf{E}_f(t_0)))\bigr)$$
with $\mu_S = \delta_{\mathbf{x}_0}$ (`Measure.dirac x₀`),
$\mathbf{w} = \mathbf{E}_f(t_0, \mathbf{x}_0)\,\delta_{\mathbf{x}_0}$, point-dipole adjoint
source $\mathbf{J}_a = \mathbf{E}_f^*(t_0, \mathbf{x}_0)\,\delta_{\mathbf{x}_0}$, and
multiplier $\beta = 1$. -/
theorem hasDerivAt_costPointNormSq {x₀ : EuclideanSpace ℝ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {dE_f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {t₀ : ℝ}
    (hE : HasDerivAt (fun t ↦ E_f t x₀) (dE_f₀ x₀) t₀) :
    HasDerivAt (fun t ↦ costPointNormSq x₀ (E_f t))
      (2 * (1 * (similarityFn (Measure.dirac x₀) (fun _ ↦ E_f t₀ x₀) dE_f₀)).re) t₀ := by
  refine (hasDerivAt_normSq_euclideanFinTwo hE).congr_deriv ?_
  rw [similarityFn_dirac, one_mul]

/-- Boundary gradient representation for `costPointNormSq` via the point-dipole adjoint field
$\mathbf{E}_a(\mathbf{x}) = \mathbf{G}(\mathbf{x}, \mathbf{x}_0)
\mathbf{E}_f^*(t_0, \mathbf{x}_0)$ (`Measure.dirac x₀`) and $\beta_{\mathrm{cost}} = 1$. -/
theorem hasDerivAt_costPointNormSq_eq_adjointBoundaryGrad {x₀ : EuclideanSpace ℝ (Fin 2)}
    {E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {dE_f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {t₀ ω : ℝ}
    {ε₀ ε_i : ℂ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {E_a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hE : HasDerivAt (fun t ↦ E_f t x₀) (dE_f₀ x₀) t₀)
    (hM' : similarityFn (Measure.dirac x₀) (fun _ ↦ E_f t₀ x₀) dE_f₀ =
      Complex.I * (ω : ℂ) * (ε_i - ε₀) *
        ∫ x, Elasticity.planarBilinDot (E_a x) (E_f t₀ x) * (w x : ℂ)
          ∂TauCeti.PDE.surfaceMeasure Ω) :
    HasDerivAt (fun t ↦ costPointNormSq x₀ (E_f t))
      (adjointBoundaryGrad (1 * (Complex.I * (ω : ℂ) * (ε_i - ε₀))) Ω w E_a (E_f t₀)) t₀ :=
  hasDerivAt_cost_eq_adjointBoundaryGrad (hasDerivAt_costPointNormSq hE) hM'

end CostFunctionalsSection33

/-! ### 4. Section 4 Benchmark Parameters and Intended-Domain Non-Vacuity Witness -/

section BenchmarkConfigurations

/-- Relative permittivity $\varepsilon_r = 5.76$ of titanium dioxide ($\mathrm{TiO}_2$, refractive
index $n = 2.4$) used in Section 4.1 (line 557). -/
def tio2RelPermittivity : ℝ := 5.76

lemma tio2RelPermittivity_def : tio2RelPermittivity = 5.76 := rfl

/-- Consistency of $\mathrm{TiO}_2$ relative permittivity $\varepsilon_r = 5.76$ with refractive
index $n = 2.4$ ($\varepsilon_r = n^2$). -/
theorem tio2RelPermittivity_eq_sq_refractiveIndex : tio2RelPermittivity = (2.4 : ℝ) ^ 2 := by
  norm_num [tio2RelPermittivity]

/-- Free-space red-light wavelength $\lambda_0 = 660\,\mathrm{nm}$ (Section 4.1, line 559). -/
def redLightWavelengthNm : ℝ := 660

lemma redLightWavelengthNm_def : redLightWavelengthNm = 660 := rfl

/-- Benchmark meta-atom width $L_x = 660\,\mathrm{nm}$ (Section 4.1, line 555). -/
def benchmarkAtomWidthNm : ℝ := 660

lemma benchmarkAtomWidthNm_def : benchmarkAtomWidthNm = 660 := rfl

/-- Benchmark meta-atom height $L_y = 200\,\mathrm{nm}$ (Section 4.1, line 555). -/
def benchmarkAtomHeightNm : ℝ := 200

lemma benchmarkAtomHeightNm_def : benchmarkAtomHeightNm = 200 := rfl

/-- Center-to-center vertical spacing $d = 726\,\mathrm{nm}$ between adjacent meta-atoms in the
Section 4.3 three-scatterer and Section 4.4 128-scatterer arrays (lines 595, 637). -/
def benchmarkSpacingNm : ℝ := 726

lemma benchmarkSpacingNm_def : benchmarkSpacingNm = 726 := rfl

/-- Lower endpoint $(1320\,\mathrm{nm}, -1056\,\mathrm{nm})$ of the observation exit segment $S$
in Section 4.3–4.4 (line 597). -/
def benchmarkExitStartNm : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1320, -1056]

lemma benchmarkExitStartNm_def :
    benchmarkExitStartNm = WithLp.toLp 2 ![1320, -1056] := rfl
@[simp, grind =] lemma benchmarkExitStartNm_zero_coord : benchmarkExitStartNm 0 = 1320 := rfl
@[simp, grind =] lemma benchmarkExitStartNm_one_coord : benchmarkExitStartNm 1 = -1056 := rfl

/-- Upper endpoint $(1320\,\mathrm{nm}, 1056\,\mathrm{nm})$ of the observation exit segment $S$
in Section 4.3–4.4 (line 597). -/
def benchmarkExitEndNm : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1320, 1056]

lemma benchmarkExitEndNm_def :
    benchmarkExitEndNm = WithLp.toLp 2 ![1320, 1056] := rfl
@[simp, grind =] lemma benchmarkExitEndNm_zero_coord : benchmarkExitEndNm 0 = 1320 := rfl
@[simp, grind =] lemma benchmarkExitEndNm_one_coord : benchmarkExitEndNm 1 = 1056 := rfl

/-- Euclidean length $\|b - a\| = 2112\,\mathrm{nm}$ of the Section 4.3–4.4 observation exit
segment $S$. -/
theorem norm_benchmarkExitEndNm_sub_start :
    ‖benchmarkExitEndNm - benchmarkExitStartNm‖ = 2112 := by
  have hsq : ‖benchmarkExitEndNm - benchmarkExitStartNm‖ ^ 2 = 2112 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [benchmarkExitStartNm, benchmarkExitEndNm]
    norm_num
  nlinarith [norm_nonneg (benchmarkExitEndNm - benchmarkExitStartNm)]

/-- Prescribed dipole focal spot $\mathbf{x}_0 = [37\lambda_0, \lambda_0]^{\mathsf{T}}$ in
Section 4.3 (line 597). -/
def benchmarkFocalPointNm : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![37 * redLightWavelengthNm, redLightWavelengthNm]

lemma benchmarkFocalPointNm_def :
    benchmarkFocalPointNm =
      WithLp.toLp 2 ![37 * redLightWavelengthNm, redLightWavelengthNm] := rfl
@[simp, grind =] lemma benchmarkFocalPointNm_zero_coord :
    benchmarkFocalPointNm 0 = 37 * redLightWavelengthNm := rfl
@[simp, grind =] lemma benchmarkFocalPointNm_one_coord :
    benchmarkFocalPointNm 1 = redLightWavelengthNm := rfl

/-- Every point on the benchmark exit segment $S$ is strictly separated from the focal spot
$\mathbf{x}_0 = [37\lambda_0, \lambda_0]^{\mathsf{T}}$ (since $x_0 = 1320 \neq 24420 =
37\lambda_0$). -/
theorem benchmarkExitSegment_ne_focalPoint (s : ℝ) :
    benchmarkExitStartNm +
      (s / ‖benchmarkExitEndNm - benchmarkExitStartNm‖) •
        (benchmarkExitEndNm - benchmarkExitStartNm) ≠ benchmarkFocalPointNm := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp [benchmarkExitStartNm, benchmarkExitEndNm, benchmarkFocalPointNm,
    redLightWavelengthNm] at h0
  norm_num at h0

/-- **Intended-Domain Pipeline Non-Vacuity Witness**: instantiates the full adjoint boundary
gradient evaluation pipeline on genuine non-degenerate carriers—compact smooth scatterer disk
$\Omega = \overline{B}(0, R)$, exit-segment measure $\mu_S =
\mathrm{exitSegmentMeasure}(\mathrm{benchmarkExitStartNm}, \mathrm{benchmarkExitEndNm})$,
Richmond $\mathrm{TE}_z$ dyadic Green's tensor $\mathbf{G}$, $\mathrm{TE}_z$ incident plane wave
$\mathbf{E}^i$, time-reversed dipole focusing target $\mathbf{E}_d$, rotation boundary weight
$w_{\mathrm{rot}}$, and `adjointBoundaryGrad`—with nonzero permittivity contrast, positive
observation norm, and exact derivative matching. -/
theorem exists_adjoint_gradient_pipeline_witness :
    ∃ (R ω ε₀ μ₀ k₀ : ℝ) (ε_i : ℂ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (μ_S : Measure (EuclideanSpace ℝ (Fin 2)))
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
      (E_inc E_d E_a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
      (H_inc : EuclideanSpace ℝ (Fin 2) → ℂ)
      (w : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < R ∧ 0 < k₀ ∧ ω ≠ 0 ∧ ε₀ ≠ 0 ∧ μ₀ ≠ 0 ∧
      k₀ ^ 2 = ω ^ 2 * ε₀ * μ₀ ∧
      ε_i - (ε₀ : ℂ) ≠ 0 ∧
      TauCeti.PDE.IsCompactSmoothDomain Ω ∧
      IsReciprocalGreenKernel G ∧
      SatisfiesTEzMaxwell Set.univ (fun _ ↦ (ε₀ : ℂ)) μ₀ 0 ω E_inc H_inc ∧
      obsNormSq μ_S E_inc ≠ 0 ∧
      ∀ (E_f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) {M' : ℂ},
        E_f 0 = E_inc →
        HasDerivAt (fun t ↦ similarityFn μ_S E_d (E_f t)) M' 0 →
        M' = Complex.I * (ω : ℂ) * (ε_i - (ε₀ : ℂ)) *
          ∫ x, Elasticity.planarBilinDot (E_a x) (E_f 0 x) * (w x : ℂ)
            ∂TauCeti.PDE.surfaceMeasure Ω →
        HasDerivAt (fun t ↦ costScalarProdMagSq μ_S E_d (E_f t))
          (adjointBoundaryGrad
            (star (similarityFn μ_S E_d (E_f 0)) * (Complex.I * (ω : ℂ) * (ε_i - (ε₀ : ℂ))))
            Ω w E_a (E_f 0)) 0 := by
  set R : ℝ := 100
  set k₀ : ℝ := 2 * Real.pi / redLightWavelengthNm
  set ε₀ : ℝ := 1
  set μ₀ : ℝ := 1
  set ω : ℝ := k₀
  set ε_i : ℂ := (tio2RelPermittivity : ℂ)
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 R
  set μ_S : Measure (EuclideanSpace ℝ (Fin 2)) :=
    exitSegmentMeasure benchmarkExitStartNm benchmarkExitEndNm
  set G := richmondGreenTensor ω ε₀ k₀
  set E_inc := tezIncidentPlaneWave 1 k₀
  set H_inc := tezIncidentMagnetic 1 ω μ₀ k₀
  set E_d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    fun x ↦ timeReversedDipoleTarget ω ε₀ k₀ 1 x benchmarkFocalPointNm
  set E_a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    greenRadiatedField G μ_S (fun x ↦ Elasticity.conjPlanarVec (E_d x))
  set w : EuclideanSpace ℝ (Fin 2) → ℝ := rotBoundaryWeight Ω
  have hR_pos : 0 < R := by norm_num [R]
  have hk₀_pos : 0 < k₀ := by
    dsimp only [k₀, redLightWavelengthNm]
    positivity
  have hdisp : k₀ ^ 2 = ω ^ 2 * ε₀ * μ₀ := by
    dsimp only [ω, ε₀, μ₀]
    ring
  have hcontrast : ε_i - (ε₀ : ℂ) ≠ 0 := by
    dsimp only [ε_i, ε₀, tio2RelPermittivity]
    norm_num
  have hE_inc_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖E_inc x‖ ^ 2 = 1 := fun x ↦ by
    rw [normSq_euclideanFinTwo]
    simp only [E_inc, tezIncidentPlaneWave_zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, tezIncidentPlaneWave_one_apply, one_mul, zero_add]
    have hre : (-Complex.I * (k₀ : ℂ) * (x 0 : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero, one_pow]
  have hobs_ne : obsNormSq μ_S E_inc ≠ 0 := by
    have hmeas :
        (volume.restrict (Set.Icc (0 : ℝ) ‖benchmarkExitEndNm - benchmarkExitStartNm‖)).real
          Set.univ = 2112 := by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        norm_benchmarkExitEndNm_sub_start, ENNReal.toReal_ofReal (by norm_num)]
    have hval : obsNormSq μ_S E_inc = 2112 := by
      rw [obsNormSq_def, integral_exitSegmentMeasure benchmarkExitStartNm benchmarkExitEndNm
        (by simp only [hE_inc_norm]; exact aestronglyMeasurable_const)]
      simp only [hE_inc_norm, integral_const, smul_eq_mul, mul_one, hmeas]
    rw [hval]
    norm_num
  refine ⟨R, ω, ε₀, μ₀, k₀, ε_i, Ω, μ_S, G, E_inc, E_d, E_a, H_inc, w,
    hR_pos, hk₀_pos, hk₀_pos.ne', one_ne_zero, one_ne_zero, hdisp, hcontrast,
    TauCeti.PDE.isCompactSmoothDomain_closedBall 0 hR_pos,
    fun x y ↦ transpose_richmondGreenTensor_eq_swap ω ε₀ k₀ x y,
    fun x _ ↦ ⟨planarCurl_tezIncidentPlaneWave 1 k₀ hk₀_pos.ne' one_ne_zero x,
      by simpa [E_inc, H_inc, ω] using
        planarRotGrad_tezIncidentMagnetic 1 hk₀_pos.ne' one_ne_zero hdisp x⟩,
    hobs_ne, ?_⟩
  intro E_f M' _ hM hM'
  exact hasDerivAt_costScalarProdMagSq_eq_adjointBoundaryGrad hM hM'

end BenchmarkConfigurations

end Papers.arxiv_2603_15210

end
