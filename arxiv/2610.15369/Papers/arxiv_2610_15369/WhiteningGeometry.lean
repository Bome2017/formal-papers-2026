module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Whitening Reduction and Euclidean Triangle Geometry for Three-Component Gaussian Mixtures

Covariance-whitening reduction and intrinsic Euclidean triangle classification of component means
for Rintaro Okahara and Kei Kobayashi, *Three Homoscedastic Gaussian Components Have at Most Four
Modes* (`arXiv:2610.15369`, `Four_Modes_arXiv_HTMLfix.tex`):

* **Mixture density and modes**: `homoscedasticThreeMixture`, isotropic formula at $S = I_d$,
  `TauCeti.Probability.multivariateGaussianMixturePDFReal` bridge, positivity, `ContDiff ℝ ⊤`
  smoothness, and `modes` bijections under homeomorphisms, continuous linear equivalences, and
  positive scalar multiplication preserving finiteness and `Set.ncard`.
* **Whitening transformation**: `whitenedMeans`, `whiteningCLE`, exact and shifted whitening
  identities, Mahalanobis squared-distance identity, and mode/critical-point bijections.
* **Euclidean triangle classes, separable coefficients, and Gram identity**: `IsAcuteTriangle`,
  `IsRightTriangle`, `IsObtuseTriangle`, `otherIndices`, `vertexCoeff`, simplex variance identities,
  `gramCyclicSum`, coefficient-sign criteria, obtuse inverse-coefficient cap, exhaustive mutually
  exclusive four-way classification, and translation and linear-isometry invariance.

## Main declarations

* `Papers.arxiv_2610_15369.homoscedasticThreeMixture`, `Papers.arxiv_2610_15369.modes`,
  `Papers.arxiv_2610_15369.multivariateGaussianMixturePDFReal_const_eq_homoscedasticThreeMixture`,
  `Papers.arxiv_2610_15369.homoscedasticThreeMixture_one_apply`,
  `Papers.arxiv_2610_15369.homoscedasticThreeMixture_pos`,
  `Papers.arxiv_2610_15369.contDiff_homoscedasticThreeMixture`,
  `Papers.arxiv_2610_15369.differentiable_homoscedasticThreeMixture`,
  `Papers.arxiv_2610_15369.modesHomeomorphEquiv`,
  `Papers.arxiv_2610_15369.modesContinuousLinearEquiv`,
  `Papers.arxiv_2610_15369.modes_const_mul`,
  `Papers.arxiv_2610_15369.ncard_modes_comp_homeomorph`,
  `Papers.arxiv_2610_15369.ncard_modes_comp_continuousLinearEquiv`.
* `Papers.arxiv_2610_15369.whitenedMeans`, `Papers.arxiv_2610_15369.whiteningCLE`,
  `Papers.arxiv_2610_15369.sqrt_det_mul_homoscedasticThreeMixture_whitening`,
  `Papers.arxiv_2610_15369.sqrt_det_mul_homoscedasticThreeMixture_shifted_whitening`,
  `Papers.arxiv_2610_15369.norm_whitenedMeans_sub_sq`,
  `Papers.arxiv_2610_15369.modesWhiteningEquiv`,
  `Papers.arxiv_2610_15369.modesShiftedWhiteningEquiv`,
  `Papers.arxiv_2610_15369.fderiv_homoscedasticThreeMixture_eq_zero_iff`.
* `Papers.arxiv_2610_15369.IsAcuteTriangle`, `Papers.arxiv_2610_15369.IsRightTriangle`,
  `Papers.arxiv_2610_15369.IsObtuseTriangle`, `Papers.arxiv_2610_15369.otherIndices`,
  `Papers.arxiv_2610_15369.vertexCoeff`, `Papers.arxiv_2610_15369.gramCyclicSum`,
  `Papers.arxiv_2610_15369.vertexCoeff_eq_inner`,
  `Papers.arxiv_2610_15369.vertexCoeff_add_vertexCoeff`,
  `Papers.arxiv_2610_15369.sum_mul_norm_sq_sub_norm_sum_smul_sq_eq_half_sum`,
  `Papers.arxiv_2610_15369.sum_mul_norm_sq_sub_norm_sum_smul_sq_eq_vertexCoeff`,
  `Papers.arxiv_2610_15369.gramCyclicSum_vertexCoeff_eq`,
  `Papers.arxiv_2610_15369.gramCyclicSum_vertexCoeff_pos_iff`,
  `Papers.arxiv_2610_15369.isAcuteTriangle_iff_vertexCoeff`,
  `Papers.arxiv_2610_15369.isRightTriangle_iff_vertexCoeff`,
  `Papers.arxiv_2610_15369.isObtuseTriangle_iff_vertexCoeff`,
  `Papers.arxiv_2610_15369.inv_vertexCoeff_add_lt_inv_neg_vertexCoeff`,
  `Papers.arxiv_2610_15369.collinear_or_right_or_obtuse_or_acute`.

## Source correspondence

* Section 1 (lines 79–106): `Papers.arxiv_2610_15369.modes`,
  `Papers.arxiv_2610_15369.homoscedasticThreeMixture`,
  `Papers.arxiv_2610_15369.multivariateGaussianMixturePDFReal_const_eq_homoscedasticThreeMixture`.
* Section 2 `\label{sec:reduction}`, `\label{eq:whitening}` (lines 155–176), Section 6
  `\label{cor:dimension}` (lines 807–830), Appendix A `\label{app:reduction}` (lines 973–990):
  `Papers.arxiv_2610_15369.whitenedMeans`, `Papers.arxiv_2610_15369.whiteningCLE`,
  `Papers.arxiv_2610_15369.sqrt_det_mul_homoscedasticThreeMixture_whitening`,
  `Papers.arxiv_2610_15369.sqrt_det_mul_homoscedasticThreeMixture_shifted_whitening`,
  `Papers.arxiv_2610_15369.norm_whitenedMeans_sub_sq`,
  `Papers.arxiv_2610_15369.modesWhiteningEquiv`,
  `Papers.arxiv_2610_15369.modesShiftedWhiteningEquiv`,
  `Papers.arxiv_2610_15369.fderiv_homoscedasticThreeMixture_eq_zero_iff`.
* Section 2 `\label{eq:gram}` (lines 227–254), Appendix A `\label{eq:appendix-variance}` (lines
  997–1006), Appendix C (lines 1290–1299): `Papers.arxiv_2610_15369.IsAcuteTriangle`,
  `Papers.arxiv_2610_15369.IsRightTriangle`, `Papers.arxiv_2610_15369.IsObtuseTriangle`,
  `Papers.arxiv_2610_15369.otherIndices`, `Papers.arxiv_2610_15369.vertexCoeff`,
  `Papers.arxiv_2610_15369.vertexCoeff_eq_inner`,
  `Papers.arxiv_2610_15369.vertexCoeff_add_vertexCoeff`,
  `Papers.arxiv_2610_15369.sum_mul_norm_sq_sub_norm_sum_smul_sq_eq_half_sum`,
  `Papers.arxiv_2610_15369.sum_mul_norm_sq_sub_norm_sum_smul_sq_eq_vertexCoeff`,
  `Papers.arxiv_2610_15369.gramCyclicSum`,
  `Papers.arxiv_2610_15369.gramCyclicSum_vertexCoeff_eq`,
  `Papers.arxiv_2610_15369.gramCyclicSum_vertexCoeff_pos_iff`,
  `Papers.arxiv_2610_15369.isAcuteTriangle_iff_vertexCoeff`,
  `Papers.arxiv_2610_15369.isRightTriangle_iff_vertexCoeff`,
  `Papers.arxiv_2610_15369.isObtuseTriangle_iff_vertexCoeff`,
  `Papers.arxiv_2610_15369.inv_vertexCoeff_add_lt_inv_neg_vertexCoeff`,
  `Papers.arxiv_2610_15369.collinear_or_right_or_obtuse_or_acute`.

## Formalization Notes

None.
-/

@[expose] public section

open Convexity
open scoped ContDiff ENNReal MatrixOrder NNReal RealInnerProductSpace

open ProbabilityTheory

namespace Papers.arxiv_2610_15369

/-! ### Three-Component Homoscedastic Gaussian Mixture Density and Modes -/

section MixtureDensity

variable {d : ℕ}

/-- Density $f(x) = \sum_{i=0}^2 w_i \varphi_S(x - \mu_i)$ of a three-component homoscedastic
Gaussian mixture on $\mathbb{R}^d$ with common covariance $S$, means $\mu_i$, and weights $w_i$. -/
noncomputable def homoscedasticThreeMixture (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin 3, w i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) S x
theorem homoscedasticThreeMixture_def (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) :
    homoscedasticThreeMixture S μ w = fun x ↦
      ∑ i : Fin 3, w i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) S x := rfl
@[simp, grind =] theorem homoscedasticThreeMixture_apply (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    homoscedasticThreeMixture S μ w x =
      ∑ i : Fin 3, w i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) S x := rfl

private lemma multivariateGaussianPDFReal_one_apply (m x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal m (1 : Matrix (Fin d) (Fin d) ℝ) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp [Fintype.card_fin]

/-- Isotropic specialization of `homoscedasticThreeMixture` at $S = I_d$. -/
theorem homoscedasticThreeMixture_one_apply (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    homoscedasticThreeMixture (1 : Matrix (Fin d) (Fin d) ℝ) μ w x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∑ i : Fin 3, w i * Real.exp (-‖x - μ i‖ ^ 2 / 2) := by
  rw [homoscedasticThreeMixture_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [multivariateGaussianPDFReal_one_apply]; ring
/-- Simultaneous translation of means and point leaves `homoscedasticThreeMixture` unchanged. -/
theorem homoscedasticThreeMixture_add_right (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) (x v₀ : EuclideanSpace ℝ (Fin d)) :
    homoscedasticThreeMixture S (fun i ↦ μ i + v₀) w (x + v₀) =
      homoscedasticThreeMixture S μ w x := by
  simp only [homoscedasticThreeMixture_apply,
    TauCeti.Probability.multivariateGaussianPDFReal_def, add_sub_add_right_eq_sub]
/-- Subtracting $v_0$ from all means evaluates `homoscedasticThreeMixture` at $v_0 + x$. -/
theorem homoscedasticThreeMixture_sub_right (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) (v₀ x : EuclideanSpace ℝ (Fin d)) :
    homoscedasticThreeMixture S (fun i ↦ μ i - v₀) w x =
      homoscedasticThreeMixture S μ w (v₀ + x) := by
  have h : ∀ i, v₀ + x - μ i = x - (μ i - v₀) := fun i ↦ by abel
  simp only [homoscedasticThreeMixture_apply,
    TauCeti.Probability.multivariateGaussianPDFReal_def, h]
/-- Bridge from `TauCeti.Probability.multivariateGaussianMixturePDFReal` at constant $S$. -/
theorem multivariateGaussianMixturePDFReal_const_eq_homoscedasticThreeMixture
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (p : StdSimplex ℝ≥0 (Fin 3))
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianMixturePDFReal p μ (fun _ ↦ S) x =
      homoscedasticThreeMixture S μ (fun i ↦ (p.weights i : ℝ)) x := by
  rw [TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun _ _ ↦ hS),
    homoscedasticThreeMixture_apply]
/-- `homoscedasticThreeMixture` is nonnegative when all weights are nonnegative. -/
theorem homoscedasticThreeMixture_nonneg (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ homoscedasticThreeMixture S μ w x :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ i) S x)
/-- Strict positivity of `homoscedasticThreeMixture` for $S \succ 0$ and $w_i > 0$. -/
theorem homoscedasticThreeMixture_pos {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < homoscedasticThreeMixture S μ w x :=
  Finset.sum_pos (fun i _ ↦
    mul_pos (hw i) (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos (μ i) x))
    Finset.univ_nonempty

private lemma contDiff_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hlin : ContDiff ℝ n
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (x - m)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).contDiff.comp (contDiff_id.sub contDiff_const)
  have hquad : ContDiff ℝ n
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) =
      fun x ↦ ⟪x - m, Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (x - m)⟫ from
      funext fun x ↦ by rw [Matrix.toEuclideanCLM_apply]]
    exact (contDiff_id.sub contDiff_const).inner ℝ hlin
  exact contDiff_const.mul (Real.contDiff_exp.comp (hquad.neg.div_const 2))

/-- Smoothness (`ContDiff ℝ ⊤`) of `homoscedasticThreeMixture`. -/
theorem contDiff_homoscedasticThreeMixture (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) :
    ContDiff ℝ ⊤ (homoscedasticThreeMixture S μ w) := by
  rw [homoscedasticThreeMixture_def]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_multivariateGaussianPDFReal (μ i) S)
/-- Differentiability of `homoscedasticThreeMixture` on $\mathbb{R}^d$. -/
@[fun_prop] theorem differentiable_homoscedasticThreeMixture (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) :
    Differentiable ℝ (homoscedasticThreeMixture S μ w) :=
  (contDiff_homoscedasticThreeMixture S μ w).differentiable (by simp)
/-- Continuity of `homoscedasticThreeMixture` on $\mathbb{R}^d$. -/
@[fun_prop] theorem continuous_homoscedasticThreeMixture (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) :
    Continuous (homoscedasticThreeMixture S μ w) :=
  (contDiff_homoscedasticThreeMixture S μ w).continuous

end MixtureDensity

section Modes

/-- The set of **modes** (local maximum points, including degenerate local maxima) of $f$. -/
def modes {E : Type*} [TopologicalSpace E] (f : E → ℝ) : Set E := { x | IsLocalMax f x }
theorem modes_def {E : Type*} [TopologicalSpace E] (f : E → ℝ) :
    modes f = { x | IsLocalMax f x } := rfl
@[simp, grind =] theorem mem_modes_iff {E : Type*} [TopologicalSpace E] {f : E → ℝ} {x : E} :
    x ∈ modes f ↔ IsLocalMax f x := Iff.rfl

/-- Multiplying $f$ by $c > 0$ preserves local maxima pointwise. -/
theorem mem_modes_const_mul_iff {E : Type*} [TopologicalSpace E] {c : ℝ} (hc : 0 < c)
    {f : E → ℝ} {x : E} : x ∈ modes (fun y ↦ c * f y) ↔ x ∈ modes f := by
  simp only [mem_modes_iff, IsLocalMax, IsMaxFilter]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with y hy using le_of_mul_le_mul_left hy hc
  · filter_upwards [h] with y hy using mul_le_mul_of_nonneg_left hy hc.le

/-- Multiplying $f$ by $c > 0$ leaves `modes` unchanged. -/
theorem modes_const_mul {E : Type*} [TopologicalSpace E] {c : ℝ} (hc : 0 < c) (f : E → ℝ) :
    modes (fun x ↦ c * f x) = modes f := Set.ext fun _ ↦ mem_modes_const_mul_iff hc
/-- Finiteness of `modes` is invariant under positive scalar multiplication. -/
theorem modes_const_mul_finite_iff {E : Type*} [TopologicalSpace E] {c : ℝ} (hc : 0 < c)
    (f : E → ℝ) : (modes (fun x ↦ c * f x)).Finite ↔ (modes f).Finite := by rw [modes_const_mul hc]
/-- `Set.ncard` of `modes` is invariant under positive scalar multiplication. -/
theorem ncard_modes_const_mul {E : Type*} [TopologicalSpace E] {c : ℝ} (hc : 0 < c)
    (f : E → ℝ) : (modes (fun x ↦ c * f x)).ncard = (modes f).ncard := by rw [modes_const_mul hc]

section Homeomorph

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- Precomposing $f$ with a homeomorphism $e$ pulls modes back along $e$. -/
theorem mem_modes_comp_homeomorph_iff (e : E ≃ₜ F) {f : F → ℝ} {x : E} :
    x ∈ modes (fun z ↦ f (e z)) ↔ e x ∈ modes f := by
  simp only [mem_modes_iff, IsLocalMax, IsMaxFilter, ← e.map_nhds_eq x, Filter.eventually_map]
/-- The mode set of $f \circ e$ is $e^{-1}(\mathrm{modes}(f))$. -/
theorem modes_comp_homeomorph (e : E ≃ₜ F) (f : F → ℝ) :
    modes (fun x ↦ f (e x)) = e ⁻¹' modes f := Set.ext fun _ ↦ mem_modes_comp_homeomorph_iff e
/-- Bijection between `modes (fun x ↦ f (e x))` and `modes f` induced by a homeomorphism $e$. -/
def modesHomeomorphEquiv (e : E ≃ₜ F) (f : F → ℝ) : modes (fun x ↦ f (e x)) ≃ modes f where
  toFun x := ⟨e x.1, (mem_modes_comp_homeomorph_iff e).mp x.2⟩
  invFun y := ⟨e.symm y.1, (mem_modes_comp_homeomorph_iff e).mpr (by simp)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
@[simp] theorem modesHomeomorphEquiv_apply (e : E ≃ₜ F) (f : F → ℝ)
    (x : modes (fun z ↦ f (e z))) : (modesHomeomorphEquiv e f x : F) = e x.1 := rfl
@[simp] theorem modesHomeomorphEquiv_symm_apply (e : E ≃ₜ F) (f : F → ℝ) (y : modes f) :
    ((modesHomeomorphEquiv e f).symm y : E) = e.symm y.1 := rfl

private lemma modes_comp_homeomorph_eq_image_symm (e : E ≃ₜ F) (f : F → ℝ) :
    modes (fun x ↦ f (e x)) = e.symm '' modes f := by
  ext x; simp only [mem_modes_comp_homeomorph_iff, Set.mem_image]
  exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
    fun ⟨y, hy, hxy⟩ ↦ by rwa [← hxy, e.apply_symm_apply]⟩
/-- Finiteness of `modes` is preserved under precomposition by any homeomorphism. -/
theorem modes_comp_homeomorph_finite_iff (e : E ≃ₜ F) (f : F → ℝ) :
    (modes (fun x ↦ f (e x))).Finite ↔ (modes f).Finite := by
  rw [modes_comp_homeomorph_eq_image_symm, Set.finite_image_iff e.symm.injective.injOn]
/-- `Set.ncard` of `modes` is preserved under precomposition by any homeomorphism. -/
theorem ncard_modes_comp_homeomorph (e : E ≃ₜ F) (f : F → ℝ) :
    (modes (fun x ↦ f (e x))).ncard = (modes f).ncard := by
  rw [modes_comp_homeomorph_eq_image_symm, Set.ncard_image_of_injective _ e.symm.injective]
end Homeomorph

section ContinuousLinearEquiv

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Precomposing with a continuous linear equivalence $L$ pulls modes back along $L$. -/
theorem mem_modes_comp_continuousLinearEquiv_iff (L : E ≃L[ℝ] F) {f : F → ℝ} {x : E} :
    x ∈ modes (fun z ↦ f (L z)) ↔ L x ∈ modes f := mem_modes_comp_homeomorph_iff L.toHomeomorph
/-- Bijection between `modes (fun x ↦ f (L x))` and `modes f` for $L : E \simeq_L F$. -/
def modesContinuousLinearEquiv (L : E ≃L[ℝ] F) (f : F → ℝ) :
    modes (fun x ↦ f (L x)) ≃ modes f := modesHomeomorphEquiv L.toHomeomorph f
@[simp] theorem modesContinuousLinearEquiv_apply (L : E ≃L[ℝ] F) (f : F → ℝ)
    (x : modes (fun z ↦ f (L z))) : (modesContinuousLinearEquiv L f x : F) = L x.1 := rfl
@[simp] theorem modesContinuousLinearEquiv_symm_apply (L : E ≃L[ℝ] F) (f : F → ℝ) (y : modes f) :
    ((modesContinuousLinearEquiv L f).symm y : E) = L.symm y.1 := rfl
/-- Finiteness of `modes` is preserved under precomposition by any `ContinuousLinearEquiv`. -/
theorem modes_comp_continuousLinearEquiv_finite_iff (L : E ≃L[ℝ] F) (f : F → ℝ) :
    (modes (fun x ↦ f (L x))).Finite ↔ (modes f).Finite :=
  modes_comp_homeomorph_finite_iff L.toHomeomorph f
/-- `Set.ncard` of `modes` is preserved under precomposition by any `ContinuousLinearEquiv`. -/
theorem ncard_modes_comp_continuousLinearEquiv (L : E ≃L[ℝ] F) (f : F → ℝ) :
    (modes (fun x ↦ f (L x))).ncard = (modes f).ncard :=
  ncard_modes_comp_homeomorph L.toHomeomorph f

end ContinuousLinearEquiv

end Modes

/-! ### Covariance Whitening and Mahalanobis Geometry -/

section Whitening

variable {d : ℕ}

/-- The **whitened component means** $\nu_i = S^{-1/2} \mu_i$. -/
noncomputable def whitenedMeans (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (i : Fin 3) : EuclideanSpace ℝ (Fin d) :=
  ((CFC.sqrt S)⁻¹).toEuclideanLin (μ i)

theorem whitenedMeans_def (S : Matrix (Fin d) (Fin d) ℝ) (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    whitenedMeans S μ = fun i ↦ ((CFC.sqrt S)⁻¹).toEuclideanLin (μ i) := rfl
@[simp, grind =] theorem whitenedMeans_apply (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (i : Fin 3) :
    whitenedMeans S μ i = ((CFC.sqrt S)⁻¹).toEuclideanLin (μ i) := rfl

/-- Whitening at $S = I_d$ leaves the component means unchanged. -/
@[simp] theorem whitenedMeans_one (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    whitenedMeans (1 : Matrix (Fin d) (Fin d) ℝ) μ = μ := by ext i k; simp [whitenedMeans]

section PosDef

variable {S : Matrix (Fin d) (Fin d) ℝ}

private lemma norm_inv_sqrt_toEuclideanLin_sq (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin d)) :
    ‖((CFC.sqrt S)⁻¹).toEuclideanLin z‖ ^ 2 = ⟪z, S⁻¹.toEuclideanLin z⟫ := by
  have hR : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hconj : ((CFC.sqrt S)⁻¹).conjTranspose * 1 * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    rw [mul_one, hR.isHermitian.inv.eq, ← Matrix.mul_inv_rev, hRR]
  rw [← real_inner_self_eq_norm_sq, ← hconj,
    ← Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt S)⁻¹ 1 z]; simp

/-- The **whitening continuous linear equivalence** $x \mapsto S^{-1/2} x$ on $\mathbb{R}^d$ for
positive-definite $S$, with inverse $y \mapsto S^{1/2} y$. -/
noncomputable def whiteningCLE (hS : S.PosDef) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((CFC.sqrt S).toEuclideanCLE (by
    intro hdet
    have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
    have hpos : 0 < S.det := hS.det_pos
    rw [← hsq, Matrix.det_mul, hdet, mul_zero] at hpos
    exact lt_irrefl 0 hpos)).symm

@[simp, grind =] theorem whiteningCLE_apply (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    whiteningCLE hS x = ((CFC.sqrt S)⁻¹).toEuclideanLin x := Matrix.toEuclideanCLE_symm_apply _ _ x
theorem whiteningCLE_def (hS : S.PosDef) :
    ⇑(whiteningCLE hS) = fun x ↦ ((CFC.sqrt S)⁻¹).toEuclideanLin x := funext (whiteningCLE_apply hS)
@[simp, grind =] theorem whiteningCLE_symm_apply (hS : S.PosDef) (y : EuclideanSpace ℝ (Fin d)) :
    (whiteningCLE hS).symm y = (CFC.sqrt S).toEuclideanLin y := by
  rw [whiteningCLE, ContinuousLinearEquiv.symm_symm, Matrix.toEuclideanCLE_apply]

/-- Applying `whiteningCLE hS` to $\mu_i$ produces `whitenedMeans S μ i`. -/
theorem whiteningCLE_mean (hS : S.PosDef) (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (i : Fin 3) :
    whiteningCLE hS (μ i) = whitenedMeans S μ i := by rw [whiteningCLE_apply, whitenedMeans_apply]

/-- **Whitening identity**: $\sqrt{\det S}\, f(S^{1/2} y)$ equals the isotropic mixture with
covariance $I_d$ and whitened means $\nu_i = S^{-1/2} \mu_i$. -/
theorem sqrt_det_mul_homoscedasticThreeMixture_whitening (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    √S.det * homoscedasticThreeMixture S μ w ((whiteningCLE hS).symm y) =
      homoscedasticThreeMixture 1 (whitenedMeans S μ) w y := by
  have hrpow : √S.det * S.det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hS.det_pos]; norm_num
  rw [homoscedasticThreeMixture_apply, homoscedasticThreeMixture_one_apply,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hsub : y - whitenedMeans S μ i =
      ((CFC.sqrt S)⁻¹).toEuclideanLin ((whiteningCLE hS).symm y - μ i) := by
    rw [map_sub, ← whiteningCLE_apply hS, (whiteningCLE hS).apply_symm_apply, whitenedMeans_apply]
  rw [hsub, norm_inv_sqrt_toEuclideanLin_sq hS, Fintype.card_fin]
  linear_combination ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (w i *
    Real.exp (-⟪(whiteningCLE hS).symm y - μ i,
      S⁻¹.toEuclideanLin ((whiteningCLE hS).symm y - μ i)⟫ / 2))) * hrpow

/-- Inverse whitening identity expressing `homoscedasticThreeMixture S μ w x` via `whiteningCLE`. -/
theorem homoscedasticThreeMixture_eq_whitened (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    homoscedasticThreeMixture S μ w x =
      (√S.det)⁻¹ * homoscedasticThreeMixture 1 (whitenedMeans S μ) w (whiteningCLE hS x) := by
  have hsqrt : √S.det ≠ 0 := (Real.sqrt_pos.mpr hS.det_pos).ne'
  rw [← sqrt_det_mul_homoscedasticThreeMixture_whitening hS μ w (whiteningCLE hS x),
    (whiteningCLE hS).symm_apply_apply, inv_mul_cancel_left₀ hsqrt]
/-- **Mean-shifted whitening**: centering at $\mu_2$ yields shifted means $\nu_i - \nu_2$. -/
theorem sqrt_det_mul_homoscedasticThreeMixture_shifted_whitening (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    √S.det * homoscedasticThreeMixture S μ w (μ 2 + (whiteningCLE hS).symm y) =
      homoscedasticThreeMixture 1 (fun i ↦ whitenedMeans S μ i - whitenedMeans S μ 2) w y := by
  rw [show μ 2 + (whiteningCLE hS).symm y = (whiteningCLE hS).symm (whitenedMeans S μ 2 + y) by
    rw [map_add, (whiteningCLE hS).symm_apply_eq.mpr (whiteningCLE_mean hS μ 2).symm],
    sqrt_det_mul_homoscedasticThreeMixture_whitening, homoscedasticThreeMixture_sub_right]
/-- **Mahalanobis squared-distance identity**: $\|\nu_i - \nu_j\|^2 =
\langle \mu_i - \mu_j, S^{-1} (\mu_i - \mu_j) \rangle$. -/
theorem norm_whitenedMeans_sub_sq (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (i j : Fin 3) :
    ‖whitenedMeans S μ i - whitenedMeans S μ j‖ ^ 2 =
      ⟪μ i - μ j, S⁻¹.toEuclideanLin (μ i - μ j)⟫ := by
  rw [whitenedMeans_apply, whitenedMeans_apply, ← map_sub]
  exact norm_inv_sqrt_toEuclideanLin_sq hS (μ i - μ j)
/-- Pullback representation of `modes (homoscedasticThreeMixture S μ w)` along `whiteningCLE hS`. -/
theorem modes_homoscedasticThreeMixture_eq (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) :
    modes (homoscedasticThreeMixture S μ w) =
      modes (fun z ↦ homoscedasticThreeMixture 1 (whitenedMeans S μ) w (whiteningCLE hS z)) := by
  have hfun : homoscedasticThreeMixture S μ w = fun z ↦ (√S.det)⁻¹ *
      homoscedasticThreeMixture 1 (whitenedMeans S μ) w (whiteningCLE hS z) :=
    funext (homoscedasticThreeMixture_eq_whitened hS μ w)
  rw [hfun, modes_const_mul (inv_pos.mpr (Real.sqrt_pos.mpr hS.det_pos))]
/-- $x$ is a mode of `homoscedasticThreeMixture S μ w` iff `whiteningCLE hS x` is a mode of the
whitened isotropic mixture. -/
theorem mem_modes_homoscedasticThreeMixture_iff_whitened (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ modes (homoscedasticThreeMixture S μ w) ↔
      whiteningCLE hS x ∈ modes (homoscedasticThreeMixture 1 (whitenedMeans S μ) w) := by
  rw [modes_homoscedasticThreeMixture_eq hS μ w,
    mem_modes_comp_continuousLinearEquiv_iff (whiteningCLE hS)]
/-- Bijection between `modes (homoscedasticThreeMixture S μ w)` and whitened isotropic modes. -/
noncomputable def modesWhiteningEquiv (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) :
    modes (homoscedasticThreeMixture S μ w) ≃
      modes (homoscedasticThreeMixture 1 (whitenedMeans S μ) w) where
  toFun x := ⟨whiteningCLE hS x.1,
    (mem_modes_homoscedasticThreeMixture_iff_whitened hS μ w x.1).mp x.2⟩
  invFun y := ⟨(whiteningCLE hS).symm y.1,
    (mem_modes_homoscedasticThreeMixture_iff_whitened hS μ w _).mpr
      (by rw [(whiteningCLE hS).apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext ((whiteningCLE hS).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((whiteningCLE hS).apply_symm_apply y.1)
@[simp] theorem modesWhiteningEquiv_apply (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ)
    (x : modes (homoscedasticThreeMixture S μ w)) :
    (modesWhiteningEquiv hS μ w x : EuclideanSpace ℝ (Fin d)) = whiteningCLE hS x.1 := rfl
@[simp] theorem modesWhiteningEquiv_symm_apply (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ)
    (y : modes (homoscedasticThreeMixture 1 (whitenedMeans S μ) w)) :
    ((modesWhiteningEquiv hS μ w).symm y : EuclideanSpace ℝ (Fin d)) =
      (whiteningCLE hS).symm y.1 := rfl

/-- Finiteness of `modes` of `homoscedasticThreeMixture` is invariant under whitening. -/
theorem modes_homoscedasticThreeMixture_finite_iff (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) :
    (modes (homoscedasticThreeMixture S μ w)).Finite ↔
      (modes (homoscedasticThreeMixture 1 (whitenedMeans S μ) w)).Finite := by
  rw [modes_homoscedasticThreeMixture_eq hS μ w,
    modes_comp_continuousLinearEquiv_finite_iff (whiteningCLE hS)]
/-- Covariance whitening preserves the exact mode count `Set.ncard`. -/
theorem ncard_modes_homoscedasticThreeMixture (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) :
    (modes (homoscedasticThreeMixture S μ w)).ncard =
      (modes (homoscedasticThreeMixture 1 (whitenedMeans S μ) w)).ncard := by
  rw [modes_homoscedasticThreeMixture_eq hS μ w,
    ncard_modes_comp_continuousLinearEquiv (whiteningCLE hS)]
/-- Bijection between `modes (homoscedasticThreeMixture S μ w)` and the modes of the mean-shifted
whitened mixture centered at $\nu_2$. -/
noncomputable def modesShiftedWhiteningEquiv (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) :
    modes (homoscedasticThreeMixture S μ w) ≃
      modes (homoscedasticThreeMixture 1 (fun i ↦ whitenedMeans S μ i - whitenedMeans S μ 2) w) :=
  (modesWhiteningEquiv hS μ w).trans
    (funext (homoscedasticThreeMixture_sub_right 1 (whitenedMeans S μ) w (whitenedMeans S μ 2)) ▸
      (modesHomeomorphEquiv (Homeomorph.addLeft (whitenedMeans S μ 2))
        (homoscedasticThreeMixture 1 (whitenedMeans S μ) w)).symm)
/-- Mean-shifted covariance whitening preserves `Set.ncard` of `modes`. -/
theorem ncard_modes_homoscedasticThreeMixture_shifted (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) :
    (modes (homoscedasticThreeMixture S μ w)).ncard =
      (modes (homoscedasticThreeMixture 1
        (fun i ↦ whitenedMeans S μ i - whitenedMeans S μ 2) w)).ncard := by
  rw [ncard_modes_homoscedasticThreeMixture hS μ w,
    funext (homoscedasticThreeMixture_sub_right 1 (whitenedMeans S μ) w (whitenedMeans S μ 2))]
  exact (ncard_modes_comp_homeomorph (Homeomorph.addLeft (whitenedMeans S μ 2)) _).symm

/-- **Stationary-point correspondence**: $x$ is a critical point of `homoscedasticThreeMixture`
iff `whiteningCLE hS x` is a critical point of its whitened isotropic counterpart. -/
theorem fderiv_homoscedasticThreeMixture_eq_zero_iff (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (homoscedasticThreeMixture S μ w) x = 0 ↔
      fderiv ℝ (homoscedasticThreeMixture 1 (whitenedMeans S μ) w) (whiteningCLE hS x) = 0 := by
  let g := homoscedasticThreeMixture 1 (whitenedMeans S μ) w
  let L := whiteningCLE hS
  have hfun : homoscedasticThreeMixture S μ w = fun z ↦ (√S.det)⁻¹ * g (L z) :=
    funext (homoscedasticThreeMixture_eq_whitened hS μ w)
  have hdg : DifferentiableAt ℝ g (L x) :=
    (differentiable_homoscedasticThreeMixture 1 (whitenedMeans S μ) w) (L x)
  have hdcomp : DifferentiableAt ℝ (fun z ↦ g (L z)) x := hdg.comp x L.differentiableAt
  have hfderiv : fderiv ℝ (homoscedasticThreeMixture S μ w) x =
      (√S.det)⁻¹ • (fderiv ℝ g (L x)).comp (L : EuclideanSpace ℝ (Fin d) →L[ℝ] _) := by
    rw [hfun, fderiv_const_mul hdcomp]
    congr 1; change fderiv ℝ (g ∘ L) x = _
    rw [fderiv_comp x hdg L.differentiableAt, L.fderiv]
  rw [hfderiv, smul_eq_zero, or_iff_right (inv_ne_zero (Real.sqrt_pos.mpr hS.det_pos).ne')]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext v
    have hv := DFunLike.congr_fun h (L.symm v)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at hv
    exact hv
  · change (fderiv ℝ g (L x)).comp (L : EuclideanSpace ℝ (Fin d) →L[ℝ] _) = 0
    rw [h, ContinuousLinearMap.zero_comp]

end PosDef

end Whitening

/-! ### Separable Vertex Coefficients and Euclidean Triangle Geometry -/

section VertexCoeffNormed

/-- Cyclic pair of complementary indices `(j, k)` in `Fin 3` for vertex `i`. -/
def otherIndices : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (2, 0)
  | 2 => (0, 1)
@[simp, grind =] theorem otherIndices_zero : otherIndices 0 = (1, 2) := rfl
@[simp, grind =] theorem otherIndices_one : otherIndices 1 = (2, 0) := rfl
@[simp, grind =] theorem otherIndices_two : otherIndices 2 = (0, 1) := rfl
private lemma ne_otherIndices (i : Fin 3) :
    i ≠ (otherIndices i).1 ∧ i ≠ (otherIndices i).2 ∧ (otherIndices i).1 ≠ (otherIndices i).2 := by
  fin_cases i <;> decide

/-- The **cyclic Gram sum** $a_0 a_1 + a_1 a_2 + a_2 a_0$ of three vertex coefficients. -/
def gramCyclicSum (a : Fin 3 → ℝ) : ℝ := a 0 * a 1 + a 1 * a 2 + a 2 * a 0
theorem gramCyclicSum_def :
    gramCyclicSum = fun a : Fin 3 → ℝ ↦ a 0 * a 1 + a 1 * a 2 + a 2 * a 0 := rfl
@[simp, grind =] theorem gramCyclicSum_apply (a : Fin 3 → ℝ) :
    gramCyclicSum a = a 0 * a 1 + a 1 * a 2 + a 2 * a 0 := rfl
private lemma gramCyclicSum_perm {a : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    gramCyclicSum a = a i * a j + a j * a k + a k * a i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all only [ne_eq, not_true_eq_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      gramCyclicSum_apply] <;> ring

variable {V : Type*} [NormedAddCommGroup V]

/-- The **separable quadratic vertex coefficient**
$a_i = (\|\nu_i - \nu_j\|^2 + \|\nu_i - \nu_k\|^2 - \|\nu_j - \nu_k\|^2) / 2$ at vertex $i$. -/
noncomputable def vertexCoeff (ν : Fin 3 → V) (i : Fin 3) : ℝ :=
  (‖ν i - ν (otherIndices i).1‖ ^ 2 + ‖ν i - ν (otherIndices i).2‖ ^ 2 -
    ‖ν (otherIndices i).1 - ν (otherIndices i).2‖ ^ 2) / 2
theorem vertexCoeff_def (ν : Fin 3 → V) : vertexCoeff ν = fun i ↦
    (‖ν i - ν (otherIndices i).1‖ ^ 2 + ‖ν i - ν (otherIndices i).2‖ ^ 2 -
      ‖ν (otherIndices i).1 - ν (otherIndices i).2‖ ^ 2) / 2 := rfl
@[grind =] theorem vertexCoeff_apply (ν : Fin 3 → V) (i : Fin 3) : vertexCoeff ν i =
    (‖ν i - ν (otherIndices i).1‖ ^ 2 + ‖ν i - ν (otherIndices i).2‖ ^ 2 -
      ‖ν (otherIndices i).1 - ν (otherIndices i).2‖ ^ 2) / 2 := rfl

/-- For $i \ne j$, $a_i + a_j = \|\nu_i - \nu_j\|^2$. -/
theorem vertexCoeff_add_vertexCoeff (ν : Fin 3 → V) {i j : Fin 3} (hij : i ≠ j) :
    vertexCoeff ν i + vertexCoeff ν j = ‖ν i - ν j‖ ^ 2 := by
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vertexCoeff_apply, otherIndices_zero,
      otherIndices_one, otherIndices_two, norm_sub_rev (ν 1) (ν 0), norm_sub_rev (ν 2) (ν 0),
      norm_sub_rev (ν 2) (ν 1)]
    ring
/-- For weights $p$ summing to $1$, $\frac{1}{2} \sum_{i, j} p_i p_j \|\nu_i - \nu_j\|^2 =
\sum_i a_i p_i (1 - p_i)$. -/
theorem half_sum_mul_norm_sub_sq_eq_vertexCoeff (ν : Fin 3 → V) {p : Fin 3 → ℝ}
    (hp : ∑ i, p i = 1) :
    (1 / 2 : ℝ) * ∑ i, ∑ j, p i * p j * ‖ν i - ν j‖ ^ 2 =
      ∑ i, vertexCoeff ν i * p i * (1 - p i) := by
  rw [Fin.sum_univ_three] at hp; have hp2 : p 2 = 1 - p 0 - p 1 := by linarith
  simp only [Fin.sum_univ_three, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, vertexCoeff_apply,
    otherIndices_zero, otherIndices_one, otherIndices_two,
    norm_sub_rev (ν 1) (ν 0), norm_sub_rev (ν 2) (ν 0), norm_sub_rev (ν 2) (ν 1), hp2]
  ring
@[simp] theorem vertexCoeff_add_right (ν : Fin 3 → V) (v₀ : V) (i : Fin 3) :
    vertexCoeff (fun k ↦ ν k + v₀) i = vertexCoeff ν i := by
  simp only [vertexCoeff_apply, add_sub_add_right_eq_sub]
@[simp] theorem vertexCoeff_sub_right (ν : Fin 3 → V) (v₀ : V) (i : Fin 3) :
    vertexCoeff (fun k ↦ ν k - v₀) i = vertexCoeff ν i := by
  simp only [vertexCoeff_apply, sub_sub_sub_cancel_right]
@[simp] theorem vertexCoeff_linearIsometry [NormedSpace ℝ V] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (L : V →ₗᵢ[ℝ] W) (ν : Fin 3 → V) (i : Fin 3) :
    vertexCoeff (fun k ↦ L (ν k)) i = vertexCoeff ν i := by
  simp only [vertexCoeff_apply, ← map_sub, LinearIsometry.norm_map]
end VertexCoeffNormed

section TriangleGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Three points $\nu : \mathrm{Fin}\,3 \to V$ form an **acute triangle** if they are affinely
independent and every vertex angle is strictly less than $\pi / 2$. -/
def IsAcuteTriangle (ν : Fin 3 → V) : Prop :=
  AffineIndependent ℝ ν ∧
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      EuclideanGeometry.angle (ν j) (ν i) (ν k) < Real.pi / 2
theorem isAcuteTriangle_def (ν : Fin 3 → V) : IsAcuteTriangle ν = (AffineIndependent ℝ ν ∧
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      EuclideanGeometry.angle (ν j) (ν i) (ν k) < Real.pi / 2) := rfl
@[grind =] theorem isAcuteTriangle_iff {ν : Fin 3 → V} :
    IsAcuteTriangle ν ↔ AffineIndependent ℝ ν ∧
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        EuclideanGeometry.angle (ν j) (ν i) (ν k) < Real.pi / 2 := Iff.rfl

/-- Three points $\nu : \mathrm{Fin}\,3 \to V$ form a **right triangle** if they are affinely
independent and some vertex angle equals $\pi / 2$. -/
def IsRightTriangle (ν : Fin 3 → V) : Prop :=
  AffineIndependent ℝ ν ∧
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      EuclideanGeometry.angle (ν j) (ν i) (ν k) = Real.pi / 2
theorem isRightTriangle_def (ν : Fin 3 → V) : IsRightTriangle ν = (AffineIndependent ℝ ν ∧
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      EuclideanGeometry.angle (ν j) (ν i) (ν k) = Real.pi / 2) := rfl
@[grind =] theorem isRightTriangle_iff {ν : Fin 3 → V} :
    IsRightTriangle ν ↔ AffineIndependent ℝ ν ∧
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        EuclideanGeometry.angle (ν j) (ν i) (ν k) = Real.pi / 2 := Iff.rfl

/-- Three points $\nu : \mathrm{Fin}\,3 \to V$ form an **obtuse triangle** if they are affinely
independent and some vertex angle strictly exceeds $\pi / 2$. -/
def IsObtuseTriangle (ν : Fin 3 → V) : Prop :=
  AffineIndependent ℝ ν ∧
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      Real.pi / 2 < EuclideanGeometry.angle (ν j) (ν i) (ν k)
theorem isObtuseTriangle_def (ν : Fin 3 → V) : IsObtuseTriangle ν = (AffineIndependent ℝ ν ∧
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      Real.pi / 2 < EuclideanGeometry.angle (ν j) (ν i) (ν k)) := rfl
@[grind =] theorem isObtuseTriangle_iff {ν : Fin 3 → V} :
    IsObtuseTriangle ν ↔ AffineIndependent ℝ ν ∧
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        Real.pi / 2 < EuclideanGeometry.angle (ν j) (ν i) (ν k) := Iff.rfl

private lemma polarization_sub_vertex (x y z : V) :
    (‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 - ‖y - z‖ ^ 2) / 2 = ⟪y - x, z - x⟫ := by
  have hsub : y - z = (y - x) - (z - x) := by abel
  rw [norm_sub_rev x y, norm_sub_rev x z, hsub, norm_sub_pow_two_real (y - x) (z - x)]; ring

/-- For pairwise distinct $i, j, k$, $a_i = \langle \nu_j - \nu_i, \nu_k - \nu_i \rangle$. -/
theorem vertexCoeff_eq_inner (ν : Fin 3 → V) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    vertexCoeff ν i = ⟪ν j - ν i, ν k - ν i⟫ := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all only [ne_eq, not_true_eq_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      vertexCoeff_apply, otherIndices_zero, otherIndices_one, otherIndices_two,
      polarization_sub_vertex] <;> exact real_inner_comm _ _

/-- **Pairwise variance identity**: for $\sum_i p_i = 1$, the total $p$-variance
$\sum_i p_i \|\nu_i\|^2 - \|\sum_i p_i \nu_i\|^2$ equals
$\frac{1}{2} \sum_{i,j} p_i p_j \|\nu_i - \nu_j\|^2$. -/
theorem sum_mul_norm_sq_sub_norm_sum_smul_sq_eq_half_sum (ν : Fin 3 → V) {p : Fin 3 → ℝ}
    (hp : ∑ i, p i = 1) :
    ∑ i, p i * ‖ν i‖ ^ 2 - ‖∑ i, p i • ν i‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j, p i * p j * ‖ν i - ν j‖ ^ 2 := by
  have hbar : ‖∑ i, p i • ν i‖ ^ 2 = ∑ i, ∑ j, p i * p j * ⟪ν i, ν j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hpair : ∑ i, ∑ j, p i * p j * ‖ν i - ν j‖ ^ 2 =
      2 * (∑ i, p i * ‖ν i‖ ^ 2) - 2 * ∑ i, ∑ j, p i * p j * ⟪ν i, ν j⟫ := by
    have hexp : ∀ i j : Fin 3, p i * p j * ‖ν i - ν j‖ ^ 2 =
        p i * p j * ‖ν i‖ ^ 2 + p i * p j * ‖ν j‖ ^ 2 - 2 * (p i * p j * ⟪ν i, ν j⟫) := fun i j ↦ by
      rw [norm_sub_pow_two_real]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ i : Fin 3, ∑ j : Fin 3, p i * p j * ‖ν i‖ ^ 2 = ∑ i, p i * ‖ν i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_one (p i * ‖ν i‖ ^ 2), ← hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i : Fin 3, ∑ j : Fin 3, p i * p j * ‖ν j‖ ^ 2 = ∑ j, p j * ‖ν j‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← one_mul (p j * ‖ν j‖ ^ 2), ← hp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2]; ring
  rw [hbar, hpair]; ring

/-- **Separable variance identity**: for $\sum_i p_i = 1$,
$\sum_i p_i \|\nu_i\|^2 - \|\sum_i p_i \nu_i\|^2 = \sum_i a_i p_i (1 - p_i)$. -/
theorem sum_mul_norm_sq_sub_norm_sum_smul_sq_eq_vertexCoeff (ν : Fin 3 → V) {p : Fin 3 → ℝ}
    (hp : ∑ i, p i = 1) :
    ∑ i, p i * ‖ν i‖ ^ 2 - ‖∑ i, p i • ν i‖ ^ 2 =
      ∑ i, vertexCoeff ν i * p i * (1 - p i) :=
  (sum_mul_norm_sq_sub_norm_sum_smul_sq_eq_half_sum ν hp).trans
    (half_sum_mul_norm_sub_sq_eq_vertexCoeff ν hp)

private lemma inner_sub_neg_eq (u v : V) : ⟪v - u, -u⟫ = ‖u‖ ^ 2 - ⟪u, v⟫ := by
  rw [inner_sub_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
    real_inner_comm v u]; ring

/-- **Gram determinant identity**: $a_0 a_1 + a_1 a_2 + a_2 a_0 =
\|\nu_0 - \nu_2\|^2 \|\nu_1 - \nu_2\|^2 - \langle \nu_0 - \nu_2, \nu_1 - \nu_2 \rangle^2$. -/
theorem gramCyclicSum_vertexCoeff_eq (ν : Fin 3 → V) :
    gramCyclicSum (vertexCoeff ν) =
      ‖ν 0 - ν 2‖ ^ 2 * ‖ν 1 - ν 2‖ ^ 2 - ⟪ν 0 - ν 2, ν 1 - ν 2⟫ ^ 2 := by
  have ha0 : vertexCoeff ν 0 = ‖ν 0 - ν 2‖ ^ 2 - ⟪ν 0 - ν 2, ν 1 - ν 2⟫ := by
    rw [vertexCoeff_eq_inner ν (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2), show ν 1 - ν 0 = (ν 1 - ν 2) - (ν 0 - ν 2) by abel,
      show ν 2 - ν 0 = -(ν 0 - ν 2) by abel, inner_sub_neg_eq]
  have ha1 : vertexCoeff ν 1 = ‖ν 1 - ν 2‖ ^ 2 - ⟪ν 0 - ν 2, ν 1 - ν 2⟫ := by
    rw [vertexCoeff_eq_inner ν (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 2), show ν 0 - ν 1 = (ν 0 - ν 2) - (ν 1 - ν 2) by abel,
      show ν 2 - ν 1 = -(ν 1 - ν 2) by abel, inner_sub_neg_eq, real_inner_comm (ν 1 - ν 2)]
  have ha2 : vertexCoeff ν 2 = ⟪ν 0 - ν 2, ν 1 - ν 2⟫ :=
    vertexCoeff_eq_inner ν (by decide) (by decide) (by decide)
  rw [gramCyclicSum_apply, ha0, ha1, ha2]; ring

/-- The cyclic Gram sum of `vertexCoeff ν` is nonnegative. -/
theorem gramCyclicSum_vertexCoeff_nonneg (ν : Fin 3 → V) :
    0 ≤ gramCyclicSum (vertexCoeff ν) := by
  rw [gramCyclicSum_vertexCoeff_eq]
  have hcs := sq_le_sq.mpr
    (le_trans (abs_real_inner_le_norm (ν 0 - ν 2) (ν 1 - ν 2)) (le_abs_self _))
  linarith [mul_pow ‖ν 0 - ν 2‖ ‖ν 1 - ν 2‖ 2]

/-- $a_0 a_1 + a_1 a_2 + a_2 a_0 = 0$ if and only if $\nu_0, \nu_1, \nu_2$ are collinear. -/
theorem gramCyclicSum_vertexCoeff_eq_zero_iff {ν : Fin 3 → V} :
    gramCyclicSum (vertexCoeff ν) = 0 ↔ Collinear ℝ (Set.range ν) := by
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm (ν 0 - ν 2) (ν 1 - ν 2)
  have hrad : ⟪ν 0 - ν 2, ν 0 - ν 2⟫ * ⟪ν 1 - ν 2, ν 1 - ν 2⟫ -
      ⟪ν 0 - ν 2, ν 1 - ν 2⟫ * ⟪ν 0 - ν 2, ν 1 - ν 2⟫ = gramCyclicSum (vertexCoeff ν) := by
    rw [gramCyclicSum_vertexCoeff_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  rw [hrad] at hsin
  have hsqrt : gramCyclicSum (vertexCoeff ν) = 0 ↔ √(gramCyclicSum (vertexCoeff ν)) = 0 := by
    rw [Real.sqrt_eq_zero (gramCyclicSum_vertexCoeff_nonneg ν)]
  rw [hsqrt, ← hsin]
  change Real.sin (EuclideanGeometry.angle (ν 0) (ν 2) (ν 1)) *
      (‖ν 0 - ν 2‖ * ‖ν 1 - ν 2‖) = 0 ↔ Collinear ℝ (Set.range ν)
  rw [mul_eq_zero, mul_eq_zero, norm_sub_eq_zero_iff, norm_sub_eq_zero_iff]
  have hrange : Set.range ν = ({ν 0, ν 2, ν 1} : Set V) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]
  rw [hrange, EuclideanGeometry.collinear_iff_eq_or_eq_or_sin_eq_zero]; tauto

/-- **Gram positivity criterion**: $a_0 a_1 + a_1 a_2 + a_2 a_0 > 0$ iff $\nu$ is noncollinear. -/
theorem gramCyclicSum_vertexCoeff_pos_iff {ν : Fin 3 → V} :
    0 < gramCyclicSum (vertexCoeff ν) ↔ ¬ Collinear ℝ (Set.range ν) := by
  rw [← gramCyclicSum_vertexCoeff_eq_zero_iff]
  have hnn := gramCyclicSum_vertexCoeff_nonneg ν
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne hnn (Ne.symm h)⟩

private lemma vertexCoeff_pos_iff_angle_lt_pi_div_two {ν : Fin 3 → V} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < vertexCoeff ν i ↔ EuclideanGeometry.angle (ν j) (ν i) (ν k) < Real.pi / 2 := by
  rw [vertexCoeff_eq_inner ν hij hik hjk, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    ← not_le, InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle, not_le]
private lemma vertexCoeff_eq_zero_iff_angle_eq_pi_div_two {ν : Fin 3 → V} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    vertexCoeff ν i = 0 ↔ EuclideanGeometry.angle (ν j) (ν i) (ν k) = Real.pi / 2 := by
  rw [vertexCoeff_eq_inner ν hij hik hjk, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
private lemma vertexCoeff_neg_iff_pi_div_two_lt_angle {ν : Fin 3 → V} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    vertexCoeff ν i < 0 ↔ Real.pi / 2 < EuclideanGeometry.angle (ν j) (ν i) (ν k) := by
  rw [vertexCoeff_eq_inner ν hij hik hjk, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle]

/-- **Acute triangle criterion**: `IsAcuteTriangle ν` iff $a_i > 0$ for all $i$. -/
theorem isAcuteTriangle_iff_vertexCoeff {ν : Fin 3 → V} :
    IsAcuteTriangle ν ↔ ∀ i, 0 < vertexCoeff ν i := by
  constructor
  · rintro ⟨_, hang⟩ i
    obtain ⟨hij, hik, hjk⟩ := ne_otherIndices i
    exact (vertexCoeff_pos_iff_angle_lt_pi_div_two hij hik hjk).mpr
      (hang i (otherIndices i).1 (otherIndices i).2 hij hik hjk)
  · intro ha
    have hgram : 0 < gramCyclicSum (vertexCoeff ν) := by
      rw [gramCyclicSum_apply]; have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; positivity
    refine ⟨affineIndependent_iff_not_collinear.mpr (gramCyclicSum_vertexCoeff_pos_iff.mp hgram),
      fun i j k hij hik hjk ↦ (vertexCoeff_pos_iff_angle_lt_pi_div_two hij hik hjk).mp (ha i)⟩

/-- If $\nu$ is noncollinear and $a_k \le 0$, then $a_i > 0$ for all $i \ne k$. -/
theorem vertexCoeff_pos_of_not_collinear_of_le_zero {ν : Fin 3 → V}
    (hnc : ¬ Collinear ℝ (Set.range ν)) {k : Fin 3} (hk : vertexCoeff ν k ≤ 0)
    {i : Fin 3} (hik : i ≠ k) : 0 < vertexCoeff ν i := by
  have hind : AffineIndependent ℝ ν := affineIndependent_iff_not_collinear.mpr hnc
  have hpos : 0 < ‖ν i - ν k‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr (hind.injective.ne hik))
  linarith [vertexCoeff_add_vertexCoeff ν hik]
/-- **Right triangle criterion**: `IsRightTriangle ν` iff noncollinear and some $a_i = 0$. -/
theorem isRightTriangle_iff_vertexCoeff {ν : Fin 3 → V} :
    IsRightTriangle ν ↔ ¬ Collinear ℝ (Set.range ν) ∧ ∃ i, vertexCoeff ν i = 0 := by
  refine ⟨fun ⟨hind, i, j, k, hij, hik, hjk, hang⟩ ↦ ⟨affineIndependent_iff_not_collinear.mp hind,
    i, (vertexCoeff_eq_zero_iff_angle_eq_pi_div_two hij hik hjk).mpr hang⟩, fun ⟨hnc, i, hi⟩ ↦ ?_⟩
  obtain ⟨hij, hik, hjk⟩ := ne_otherIndices i
  exact ⟨affineIndependent_iff_not_collinear.mpr hnc, i, (otherIndices i).1, (otherIndices i).2,
    hij, hik, hjk, (vertexCoeff_eq_zero_iff_angle_eq_pi_div_two hij hik hjk).mp hi⟩
/-- **Obtuse triangle criterion**: `IsObtuseTriangle ν` iff noncollinear and some $a_i < 0$. -/
theorem isObtuseTriangle_iff_vertexCoeff {ν : Fin 3 → V} :
    IsObtuseTriangle ν ↔ ¬ Collinear ℝ (Set.range ν) ∧ ∃ i, vertexCoeff ν i < 0 := by
  refine ⟨fun ⟨hind, i, j, k, hij, hik, hjk, hang⟩ ↦ ⟨affineIndependent_iff_not_collinear.mp hind,
    i, (vertexCoeff_neg_iff_pi_div_two_lt_angle hij hik hjk).mpr hang⟩, fun ⟨hnc, i, hi⟩ ↦ ?_⟩
  obtain ⟨hij, hik, hjk⟩ := ne_otherIndices i
  exact ⟨affineIndependent_iff_not_collinear.mpr hnc, i, (otherIndices i).1, (otherIndices i).2,
    hij, hik, hjk, (vertexCoeff_neg_iff_pi_div_two_lt_angle hij hik hjk).mp hi⟩
/-- **Obtuse inverse-coefficient cap**: for noncollinear $\nu$ with $a_k < 0$ and distinct
$i, j, k$, $a_i^{-1} + a_j^{-1} < (-a_k)^{-1}$. -/
theorem inv_vertexCoeff_add_lt_inv_neg_vertexCoeff {ν : Fin 3 → V}
    (hnc : ¬ Collinear ℝ (Set.range ν)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk : vertexCoeff ν k < 0) :
    (vertexCoeff ν i)⁻¹ + (vertexCoeff ν j)⁻¹ < (-vertexCoeff ν k)⁻¹ := by
  have hai : 0 < vertexCoeff ν i := vertexCoeff_pos_of_not_collinear_of_le_zero hnc hk.le hik
  have haj : 0 < vertexCoeff ν j := vertexCoeff_pos_of_not_collinear_of_le_zero hnc hk.le hjk
  have hgram : 0 < gramCyclicSum (vertexCoeff ν) := gramCyclicSum_vertexCoeff_pos_iff.mpr hnc
  rw [gramCyclicSum_perm hij hik hjk] at hgram
  rw [inv_add_inv hai.ne' haj.ne', inv_eq_one_div,
    div_lt_div_iff₀ (mul_pos hai haj) (neg_pos.mpr hk)]; linarith
/-- **Four-way Euclidean classification**: every triple $\nu : \mathrm{Fin}\,3 \to V$ is collinear
or forms a right, obtuse, or acute triangle. -/
theorem collinear_or_right_or_obtuse_or_acute (ν : Fin 3 → V) :
    Collinear ℝ (Set.range ν) ∨ IsRightTriangle ν ∨ IsObtuseTriangle ν ∨ IsAcuteTriangle ν := by
  by_cases hcol : Collinear ℝ (Set.range ν)
  · exact Or.inl hcol
  · by_cases hneg : ∃ i, vertexCoeff ν i < 0
    · exact Or.inr (Or.inr (Or.inl (isObtuseTriangle_iff_vertexCoeff.mpr ⟨hcol, hneg⟩)))
    · push Not at hneg
      by_cases hzero : ∃ i, vertexCoeff ν i = 0
      · exact Or.inr (Or.inl (isRightTriangle_iff_vertexCoeff.mpr ⟨hcol, hzero⟩))
      · push Not at hzero
        exact Or.inr (Or.inr (Or.inr (isAcuteTriangle_iff_vertexCoeff.mpr fun i ↦
          (hneg i).lt_of_ne' (hzero i))))

/-- Right triangles are not collinear. -/
theorem IsRightTriangle.not_collinear {ν : Fin 3 → V} (h : IsRightTriangle ν) :
    ¬ Collinear ℝ (Set.range ν) := (isRightTriangle_iff_vertexCoeff.mp h).1
/-- Obtuse triangles are not collinear. -/
theorem IsObtuseTriangle.not_collinear {ν : Fin 3 → V} (h : IsObtuseTriangle ν) :
    ¬ Collinear ℝ (Set.range ν) := (isObtuseTriangle_iff_vertexCoeff.mp h).1
/-- Acute triangles are not collinear. -/
theorem IsAcuteTriangle.not_collinear {ν : Fin 3 → V} (h : IsAcuteTriangle ν) :
    ¬ Collinear ℝ (Set.range ν) := affineIndependent_iff_not_collinear.mp h.1

/-- Right and obtuse triangles are mutually exclusive. -/
theorem IsRightTriangle.not_isObtuseTriangle {ν : Fin 3 → V} (h : IsRightTriangle ν) :
    ¬ IsObtuseTriangle ν := by
  obtain ⟨hnc, k, hk⟩ := isRightTriangle_iff_vertexCoeff.mp h
  rw [isObtuseTriangle_iff_vertexCoeff]; rintro ⟨_, i, hi⟩
  by_cases hik : i = k
  · subst hik; linarith
  · linarith [vertexCoeff_pos_of_not_collinear_of_le_zero hnc hk.le hik]

/-- Right and acute triangles are mutually exclusive. -/
theorem IsRightTriangle.not_isAcuteTriangle {ν : Fin 3 → V} (h : IsRightTriangle ν) :
    ¬ IsAcuteTriangle ν := by
  obtain ⟨_, i, hi⟩ := isRightTriangle_iff_vertexCoeff.mp h
  rw [isAcuteTriangle_iff_vertexCoeff]; intro ha; linarith [ha i]
/-- Obtuse and acute triangles are mutually exclusive. -/
theorem IsObtuseTriangle.not_isAcuteTriangle {ν : Fin 3 → V} (h : IsObtuseTriangle ν) :
    ¬ IsAcuteTriangle ν := by
  obtain ⟨_, i, hi⟩ := isObtuseTriangle_iff_vertexCoeff.mp h
  rw [isAcuteTriangle_iff_vertexCoeff]; intro ha; linarith [ha i]

/-! ### Translation and Linear-Isometry Invariance -/

@[simp] theorem collinear_range_add_right_iff (ν : Fin 3 → V) (v₀ : V) :
    Collinear ℝ (Set.range fun i ↦ ν i + v₀) ↔ Collinear ℝ (Set.range ν) := by
  rw [← gramCyclicSum_vertexCoeff_eq_zero_iff, ← gramCyclicSum_vertexCoeff_eq_zero_iff,
    show vertexCoeff (fun i ↦ ν i + v₀) = vertexCoeff ν from funext (vertexCoeff_add_right ν v₀)]
@[simp] theorem collinear_range_sub_right_iff (ν : Fin 3 → V) (v₀ : V) :
    Collinear ℝ (Set.range fun i ↦ ν i - v₀) ↔ Collinear ℝ (Set.range ν) := by
  rw [← gramCyclicSum_vertexCoeff_eq_zero_iff, ← gramCyclicSum_vertexCoeff_eq_zero_iff,
    show vertexCoeff (fun i ↦ ν i - v₀) = vertexCoeff ν from funext (vertexCoeff_sub_right ν v₀)]
@[simp] theorem isAcuteTriangle_add_right_iff (ν : Fin 3 → V) (v₀ : V) :
    IsAcuteTriangle (fun i ↦ ν i + v₀) ↔ IsAcuteTriangle ν := by
  simp only [isAcuteTriangle_iff_vertexCoeff, vertexCoeff_add_right]
@[simp] theorem isAcuteTriangle_sub_right_iff (ν : Fin 3 → V) (v₀ : V) :
    IsAcuteTriangle (fun i ↦ ν i - v₀) ↔ IsAcuteTriangle ν := by
  simp only [isAcuteTriangle_iff_vertexCoeff, vertexCoeff_sub_right]
@[simp] theorem isRightTriangle_add_right_iff (ν : Fin 3 → V) (v₀ : V) :
    IsRightTriangle (fun i ↦ ν i + v₀) ↔ IsRightTriangle ν := by
  simp only [isRightTriangle_iff_vertexCoeff, collinear_range_add_right_iff, vertexCoeff_add_right]
@[simp] theorem isRightTriangle_sub_right_iff (ν : Fin 3 → V) (v₀ : V) :
    IsRightTriangle (fun i ↦ ν i - v₀) ↔ IsRightTriangle ν := by
  simp only [isRightTriangle_iff_vertexCoeff, collinear_range_sub_right_iff, vertexCoeff_sub_right]
@[simp] theorem isObtuseTriangle_add_right_iff (ν : Fin 3 → V) (v₀ : V) :
    IsObtuseTriangle (fun i ↦ ν i + v₀) ↔ IsObtuseTriangle ν := by
  simp only [isObtuseTriangle_iff_vertexCoeff, collinear_range_add_right_iff, vertexCoeff_add_right]
@[simp] theorem isObtuseTriangle_sub_right_iff (ν : Fin 3 → V) (v₀ : V) :
    IsObtuseTriangle (fun i ↦ ν i - v₀) ↔ IsObtuseTriangle ν := by
  simp only [isObtuseTriangle_iff_vertexCoeff, collinear_range_sub_right_iff, vertexCoeff_sub_right]

section LinearIsometry

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

@[simp] theorem collinear_range_linearIsometry_iff (L : V →ₗᵢ[ℝ] W) (ν : Fin 3 → V) :
    Collinear ℝ (Set.range fun i ↦ L (ν i)) ↔ Collinear ℝ (Set.range ν) := by
  rw [← gramCyclicSum_vertexCoeff_eq_zero_iff, ← gramCyclicSum_vertexCoeff_eq_zero_iff,
    show vertexCoeff (fun i ↦ L (ν i)) = vertexCoeff ν from funext (vertexCoeff_linearIsometry L ν)]
@[simp] theorem isAcuteTriangle_linearIsometry_iff (L : V →ₗᵢ[ℝ] W) (ν : Fin 3 → V) :
    IsAcuteTriangle (fun i ↦ L (ν i)) ↔ IsAcuteTriangle ν := by
  simp only [isAcuteTriangle_iff_vertexCoeff, vertexCoeff_linearIsometry]
@[simp] theorem isRightTriangle_linearIsometry_iff (L : V →ₗᵢ[ℝ] W) (ν : Fin 3 → V) :
    IsRightTriangle (fun i ↦ L (ν i)) ↔ IsRightTriangle ν := by
  simp only [isRightTriangle_iff_vertexCoeff, collinear_range_linearIsometry_iff,
    vertexCoeff_linearIsometry]
@[simp] theorem isObtuseTriangle_linearIsometry_iff (L : V →ₗᵢ[ℝ] W) (ν : Fin 3 → V) :
    IsObtuseTriangle (fun i ↦ L (ν i)) ↔ IsObtuseTriangle ν := by
  simp only [isObtuseTriangle_iff_vertexCoeff, collinear_range_linearIsometry_iff,
    vertexCoeff_linearIsometry]

end LinearIsometry

end TriangleGeometry

end Papers.arxiv_2610_15369
