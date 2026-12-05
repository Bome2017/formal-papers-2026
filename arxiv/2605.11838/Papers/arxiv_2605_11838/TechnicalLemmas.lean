module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Yukhimchuk, Mladen Kolar, Martin
   Takáč, Sayantan Choudhury, "Gradient Clipping Beyond Vector Norms: A Spectral Approach for
   Matrix-Valued Parameters", arXiv:2605.11838 (v1), https://arxiv.org/abs/2605.11838v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2605_11838.AppendixInequalities
public import Papers.arxiv_2605_11838.SpectralClipping
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.FirstOrder.PolyakStepsize
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Calculus.Gradient

/-!
# Optimization Assumptions, Matrix Gradient Bridges, and Clipped-SGD Integrability

This module formalizes the optimization assumptions of Section 3 (`IsLSmooth` for Assumption 1,
`AssumptionBV` for Assumption 2), Euclidean/matrix gradient bridges (`measurable_grad_matrix`,
`IsLSmooth.of_hasGradientAt`, `IsLSmooth.of_hasLipschitzGrad`, `IsLSmooth.of_isLipschitzGrad`),
the spectrally clipped SGD recurrence `IsSpectralClippedSGD`, automatic uniform-boundedness and
integrability consequences for iterates and gradients, and Frobenius conditional bilinear pull-out.

## Main declarations

* Section 3 (`assume:smooth`, `assume:BV`, `eq:SGD_sclipped`): `IsLSmooth`, `isLSmooth_iff`,
  `IsLSmooth.of_hasGradientAt`, `IsLSmooth.of_hasLipschitzGrad`, `IsLSmooth.of_isLipschitzGrad`,
  `IsLSmooth.norm_gradient_sq_le`, `AssumptionBV`, `IsSpectralClippedSGD`,
  `norm_sub_init_le_of_clippedSGD`.
* Measurability, integrability & conditional pull-out: `measurable_grad_matrix`,
  `stronglyMeasurable_of_measurable_matrix`, `aestronglyMeasurable_of_measurable_matrix`,
  `exists_bound_f_of_clippedSGD`, `integrable_f_of_clippedSGD`,
  `exists_bound_grad_of_clippedSGD`, `integrable_grad_of_clippedSGD`, `integrable_spectralClip`,
  `condExp_inner_of_measurable_left`.

## Source correspondence

Read against `neurips26_submission.tex` (`arXiv:2605.11838v1`):

* `\label{assume:smooth}`: `IsLSmooth`, `isLSmooth_iff`, `IsLSmooth.of_hasGradientAt`,
  `IsLSmooth.of_hasLipschitzGrad`, `IsLSmooth.of_isLipschitzGrad`.
* `\label{assume:BV}`: `AssumptionBV`.
* `\label{eq:SGD_sclipped}`: `IsSpectralClippedSGD`, `norm_sub_init_le_of_clippedSGD`.

## Formalization Notes

None in this module; all Section 3 assumptions and integrability consequences hold as stated.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11838

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal Gradient Topology

/-! ### 1. Optimization Assumptions (`assume:smooth`, `assume:BV`) and Clipped SGD -/

section AssumptionsAndSGD

/-- **Assumption 1 (`assume:smooth`)**: `f : Matrix (Fin m) (Fin n) ℝ → ℝ` is `L`-smooth, i.e.,
`0 ≤ L`, `f` is Fréchet differentiable everywhere, and `f X ≤ f Y + ⟪∇ f Y, X - Y⟫ + (L/2)‖X - Y‖^2`
for all `X, Y`. -/
def IsLSmooth {m n : ℕ} (L : ℝ) (f : Matrix (Fin m) (Fin n) ℝ → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ f ∧
    ∀ X Y : Matrix (Fin m) (Fin n) ℝ,
      f X ≤ f Y + ⟪∇ f Y, X - Y⟫_ℝ + (L / 2) * ‖X - Y‖ ^ 2

/-- Definitional expansion of `IsLSmooth`. -/
theorem isLSmooth_def {m n : ℕ} (L : ℝ) (f : Matrix (Fin m) (Fin n) ℝ → ℝ) :
    IsLSmooth L f = (0 ≤ L ∧ Differentiable ℝ f ∧
      ∀ X Y : Matrix (Fin m) (Fin n) ℝ,
        f X ≤ f Y + ⟪∇ f Y, X - Y⟫_ℝ + (L / 2) * ‖X - Y‖ ^ 2) := by rfl

/-- Characterization of `IsLSmooth`. -/
@[simp, grind =]
theorem isLSmooth_iff {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ} :
    IsLSmooth L f ↔ 0 ≤ L ∧ Differentiable ℝ f ∧
      ∀ X Y : Matrix (Fin m) (Fin n) ℝ,
        f X ≤ f Y + ⟪∇ f Y, X - Y⟫_ℝ + (L / 2) * ‖X - Y‖ ^ 2 := Iff.rfl

/-- Nonnegativity of the smoothness constant `L`. -/
theorem IsLSmooth.nonneg {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hf : IsLSmooth L f) : 0 ≤ L := hf.1

/-- Everywhere differentiability of an `L`-smooth function `f`. -/
theorem IsLSmooth.differentiable {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hf : IsLSmooth L f) : Differentiable ℝ f := hf.2.1

/-- Quadratic upper bound of an `L`-smooth function `f`. -/
theorem IsLSmooth.quad_upper {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hf : IsLSmooth L f) (X Y : Matrix (Fin m) (Fin n) ℝ) :
    f X ≤ f Y + ⟪∇ f Y, X - Y⟫_ℝ + (L / 2) * ‖X - Y‖ ^ 2 := hf.2.2 X Y

/-- Continuity of an `L`-smooth function `f`. -/
theorem IsLSmooth.continuous {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hf : IsLSmooth L f) : Continuous f := hf.differentiable.continuous

private def matOfVec {m n : ℕ} (v : EuclideanSpace ℝ (Fin m × Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (i, j)

private def vecOfMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 fun p ↦ A p.1 p.2

private lemma matOfVec_vecOfMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matOfVec (vecOfMat A) = A := by
  ext i j; rfl

private lemma norm_matOfVec_sub {m n : ℕ} (u v : EuclideanSpace ℝ (Fin m × Fin n)) :
    ‖matOfVec u - matOfVec v‖ = ‖u - v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq_entries, EuclideanSpace.norm_sq_eq, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [matOfVec, Real.norm_eq_abs, sq_abs]

private lemma inner_matOfVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m × Fin n)) :
    ⟪A, matOfVec u⟫_ℝ = ⟪vecOfMat A, u⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [matOfVec, vecOfMat, mul_comm]

private lemma hasGradientAt_comp_euclidean {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin m × Fin n)} (h : HasGradientAt f G (matOfVec v)) :
    HasGradientAt (fun w ↦ f (matOfVec w)) (vecOfMat G) v := by
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  have ho := @HasFDerivAt.isLittleO ℝ _ (Matrix (Fin m) (Fin n) ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ _ _ h
  have htend : Tendsto matOfVec (𝓝 v)
      (@nhds _ Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
        (matOfVec v)) :=
    Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun {w} hw ↦ by
      simpa only [dist_eq_norm, norm_matOfVec_sub] using hw⟩
  have ho' := ho.comp_tendsto htend
  refine HasFDerivAt.of_isLittleO ?_
  rw [← Asymptotics.isLittleO_norm_right] at ho'
  simp only [Function.comp_def, norm_matOfVec_sub] at ho'
  rw [Asymptotics.isLittleO_norm_right] at ho'
  refine ho'.congr_left fun w ↦ ?_
  simp only [InnerProductSpace.toDual_apply_apply]
  have hsub : matOfVec w - matOfVec v = matOfVec (w - v) := by
    ext i j
    simp [matOfVec]
  rw [hsub, inner_matOfVec]

private lemma hasGradientAt_of_comp_euclidean {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {u : EuclideanSpace ℝ (Fin m × Fin n)}
    {X : Matrix (Fin m) (Fin n) ℝ}
    (h : HasGradientAt (fun w ↦ f (matOfVec w)) u (vecOfMat X)) :
    HasGradientAt f (matOfVec u) X := by
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  have ho := h.isLittleO
  have htend : Tendsto vecOfMat
      (@nhds _ Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace X)
      (𝓝 (vecOfMat X)) :=
    Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun {Y} hY ↦ by
      rw [dist_eq_norm] at hY ⊢
      have hnorm : ‖vecOfMat Y - vecOfMat X‖ = ‖Y - X‖ := by
        have h1 : matOfVec (vecOfMat Y) - matOfVec (vecOfMat X) = Y - X := by
          rw [matOfVec_vecOfMat, matOfVec_vecOfMat]
        rw [← h1, norm_matOfVec_sub]
      simpa only [hnorm] using hY⟩
  have ho' := ho.comp_tendsto htend
  refine @HasFDerivAt.of_isLittleO ℝ _ (Matrix (Fin m) (Fin n) ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _
    f (InnerProductSpace.toDual ℝ (Matrix (Fin m) (Fin n) ℝ) (matOfVec u)) X ?_
  rw [← Asymptotics.isLittleO_norm_right] at ho'
  have hnorm_fun : (fun x ↦ ‖((fun x' ↦ x' - vecOfMat X) ∘ vecOfMat) x‖) =
      fun Y ↦ ‖Y - X‖ := funext fun Y ↦ by
    change ‖vecOfMat Y - vecOfMat X‖ = ‖Y - X‖
    have h1 : matOfVec (vecOfMat Y) - matOfVec (vecOfMat X) = Y - X := by
      rw [matOfVec_vecOfMat, matOfVec_vecOfMat]
    rw [← h1, norm_matOfVec_sub]
  rw [hnorm_fun, Asymptotics.isLittleO_norm_right] at ho'
  refine ho'.congr_left fun Y ↦ ?_
  simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply, matOfVec_vecOfMat]
  have hinner : ⟪matOfVec u, Y - X⟫_ℝ = ⟪u, vecOfMat Y - vecOfMat X⟫_ℝ := by
    have h1 : matOfVec (vecOfMat Y - vecOfMat X) = Y - X := by
      ext i j
      simp [matOfVec, vecOfMat]
    rw [← h1, inner_matOfVec]
    rfl
  rw [hinner]

private def euclideanToMatrixCLE (m n : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin n) ≃L[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun := matOfVec
  invFun := vecOfMat
  left_inv v := by ext ⟨i, j⟩; rfl
  right_inv A := by ext i j; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    PiLp.continuous_apply 2 (fun _ : Fin m × Fin n ↦ ℝ) (i, j)
  continuous_invFun := by
    change Continuous ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m × Fin n ↦ ℝ)).symm ∘
      fun A : Matrix (Fin m) (Fin n) ℝ ↦ fun p : Fin m × Fin n ↦ A p.1 p.2)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m × Fin n ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))

private lemma differentiable_matrix_of_comp_euclidean {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (h : Differentiable ℝ (fun v : EuclideanSpace ℝ (Fin m × Fin n) ↦ f (matOfVec v))) :
    Differentiable ℝ f := by
  have heq : f = (fun v : EuclideanSpace ℝ (Fin m × Fin n) ↦ f (matOfVec v)) ∘
      (euclideanToMatrixCLE m n).symm := by
    funext X
    exact congrArg f (matOfVec_vecOfMat X).symm
  rw [heq]
  exact h.comp (euclideanToMatrixCLE m n).symm.differentiable

/-- Borel measurability of the matrix gradient `∇ f` for any `f : Matrix (Fin m) (Fin n) ℝ → ℝ`.
-/
theorem measurable_grad_matrix {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ) :
    Measurable (∇ f) := by
  have he_meas : Measurable (fun v : EuclideanSpace ℝ (Fin m × Fin n) ↦ matOfVec v) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    exact (measurable_pi_apply (i, j)).comp (WithLp.measurable_ofLp 2 _)
  have he_symm_meas : Measurable (fun X : Matrix (Fin m) (Fin n) ℝ ↦ vecOfMat X) :=
    (WithLp.measurable_toLp 2 _).comp
      ((measurable_pi_iff (g := fun (X : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n) ↦
        X p.1 p.2)).mpr fun _ ↦ Matrix.measurable_apply)
  have hgrad_eq : ∇ f = fun X ↦ matOfVec (∇ (fun w ↦ f (matOfVec w)) (vecOfMat X)) := by
    funext X
    by_cases hd : DifferentiableAt ℝ (fun w ↦ f (matOfVec w)) (vecOfMat X)
    · have hg : HasGradientAt f (matOfVec (∇ (fun w ↦ f (matOfVec w)) (vecOfMat X))) X :=
        hasGradientAt_of_comp_euclidean hd.hasGradientAt
      exact hg.gradient
    · have h0 : ∇ (fun w ↦ f (matOfVec w)) (vecOfMat X) = 0 :=
        gradient_eq_zero_of_not_differentiableAt hd
      have hne : ¬ ∃ G : Matrix (Fin m) (Fin n) ℝ, HasGradientAt f G X := by
        rintro ⟨G, hG⟩
        exact hd (hasGradientAt_comp_euclidean
          (by simpa only [matOfVec_vecOfMat] using hG)).differentiableAt
      have hf0 : ∇ f X = 0 :=
        gradient_eq_zero_of_not_differentiableAt (fun hdiff ↦ hne ⟨∇ f X, hdiff.hasGradientAt⟩)
      rw [h0, hf0]
      ext i j; simp [matOfVec]
  rw [hgrad_eq]
  exact he_meas.comp ((TauCeti.measurable_gradient (fun w ↦ f (matOfVec w))).comp he_symm_meas)

/-- Bridge from `HasGradientAt` on `Matrix (Fin m) (Fin n) ℝ` to `IsLSmooth`. -/
theorem IsLSmooth.of_hasGradientAt {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ X, HasGradientAt f (g X) X)
    (hquad : ∀ X Y, f X ≤ f Y + ⟪g Y, X - Y⟫_ℝ + (L / 2) * ‖X - Y‖ ^ 2) :
    IsLSmooth L f := by
  have hdiff_euc : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin m × Fin n) ↦
      f (matOfVec w)) := fun v ↦
    (hasGradientAt_comp_euclidean (hgrad (matOfVec v))).differentiableAt
  refine ⟨hL, differentiable_matrix_of_comp_euclidean hdiff_euc, fun X Y ↦ ?_⟩
  simpa only [← (hgrad Y).gradient] using hquad X Y

/-- Bridge from `TauCeti.HasLipschitzGrad` to `IsLSmooth`. -/
theorem IsLSmooth.of_hasLipschitzGrad {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (h : TauCeti.HasLipschitzGrad L f g) : IsLSmooth L f := by
  have hgrad_euc : ∀ v : EuclideanSpace ℝ (Fin m × Fin n),
      HasGradientAt (fun w ↦ f (matOfVec w)) (vecOfMat (g (matOfVec v))) v := by
    intro v
    rw [hasGradientAt_iff_hasFDerivAt]
    have ho := @HasFDerivAt.isLittleO ℝ _ (Matrix (Fin m) (Fin n) ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ _ _ (h.hasFDerivAt (matOfVec v))
    have htend : Tendsto matOfVec (𝓝 v)
        (@nhds _ Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
          (matOfVec v)) :=
      Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun {w} hw ↦ by
        simpa only [dist_eq_norm, norm_matOfVec_sub] using hw⟩
    have ho' := ho.comp_tendsto htend
    refine HasFDerivAt.of_isLittleO ?_
    rw [← Asymptotics.isLittleO_norm_right] at ho'
    simp only [Function.comp_def, norm_matOfVec_sub] at ho'
    rw [Asymptotics.isLittleO_norm_right] at ho'
    refine ho'.congr_left fun w ↦ ?_
    simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    have hsub : matOfVec w - matOfVec v = matOfVec (w - v) := by
      ext i j
      simp [matOfVec]
    rw [hsub, inner_matOfVec]
  have hgrad : ∀ X, HasGradientAt f (g X) X := fun X ↦ by
    simpa only [matOfVec_vecOfMat] using
      hasGradientAt_of_comp_euclidean (hgrad_euc (vecOfMat X))
  exact IsLSmooth.of_hasGradientAt h.nonneg hgrad fun X Y ↦
    h.apply_le_add_inner_add_div_norm_sq Y X

/-- Bridge from `Optimization.IsLipschitzGrad` to `IsLSmooth`. -/
theorem IsLSmooth.of_isLipschitzGrad {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (h : Optimization.IsLipschitzGrad L f) : IsLSmooth L f :=
  IsLSmooth.of_hasLipschitzGrad h.hasLipschitzGrad

/-- Self-bounding gradient bound for `L`-smooth lower-bounded functions (`‖∇f(X)‖^2 ≤ 2L(f(X)-f*)`).
-/
theorem IsLSmooth.norm_gradient_sq_le {m n : ℕ} {L fStar : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hf : IsLSmooth L f) (hL : 0 < L)
    (hlow : ∀ X, fStar ≤ f X) (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖∇ f X‖ ^ 2 ≤ 2 * L * (f X - fStar) :=
  TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hL (fun Y ↦ hf.quad_upper Y X) hlow

/-- **Assumption 2 (`assume:BV`)**: `G_k` is an unbiased stochastic gradient conditioned on `X_k`
with bounded `α`-th central moment `𝔼[‖G_k - ∇f(X_k)‖_F^α | X_k] ≤ σ^α` for `α ∈ (1, 2]` and
`σ > 0`. Measurability and `L^1` / `L^α` integrability guarantee well-definedness without Mathlib
default-zero degeneracies. -/
structure AssumptionBV {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (α σ : ℝ) : Prop where
  /-- Moment exponent satisfies `1 < α`. -/
  alpha_gt_one : 1 < α
  /-- Moment exponent satisfies `α ≤ 2`. -/
  alpha_le_two : α ≤ 2
  /-- Scale parameter satisfies `0 < σ`. -/
  sigma_pos : 0 < σ
  /-- Iterates `X k` are measurable. -/
  X_measurable : ∀ k, Measurable (X k)
  /-- Stochastic gradients `G k` are measurable. -/
  G_measurable : ∀ k, Measurable (G k)
  /-- Stochastic gradients `G k` are integrable. -/
  G_integrable : ∀ k, Integrable (G k) μ
  /-- Gradient noise `‖G_k - ∇f(X_k)‖^α` is integrable. -/
  noise_integrable : ∀ k, Integrable (fun ω ↦ ‖G k ω - ∇ f (X k ω)‖ ^ α) μ
  /-- Conditional unbiasedness `𝔼[G_k | X_k] = ∇f(X_k)`. -/
  unbiased : ∀ k,
    μ[G k | MeasurableSpace.comap (X k) inferInstance] =ᵐ[μ] fun ω ↦ ∇ f (X k ω)
  /-- Conditional bounded `α`-moment `𝔼[‖G_k - ∇f(X_k)‖^α | X_k] ≤ σ^α`. -/
  alpha_moment_le : ∀ k,
    μ[fun ω ↦ ‖G k ω - ∇ f (X k ω)‖ ^ α | MeasurableSpace.comap (X k) inferInstance] ≤ᵐ[μ]
      fun _ ↦ σ ^ α

/-- **Spectrally Clipped SGD Update** (`eq:SGD_sclipped`):
`X_{k+1} = X_k - η_k • C_{τ_k}(G_k)`. -/
def IsSpectralClippedSGD {Ω : Type*} {m n : ℕ}
    (X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (η τ : ℕ → ℝ) : Prop :=
  ∀ k ω, X (k + 1) ω = X k ω - η k • spectralClip (τ k) (G k ω)

/-- Definitional expansion of `IsSpectralClippedSGD`. -/
theorem isSpectralClippedSGD_def {Ω : Type*} {m n : ℕ}
    (X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (η τ : ℕ → ℝ) :
    IsSpectralClippedSGD X G η τ =
      (∀ k ω, X (k + 1) ω = X k ω - η k • spectralClip (τ k) (G k ω)) := by rfl

/-- Uniform pointwise distance bound from `X₀` after `k` steps of spectrally clipped SGD. -/
theorem norm_sub_init_le_of_clippedSGD {Ω : Type*} {m n : ℕ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {η τ : ℕ → ℝ}
    (hsgd : IsSpectralClippedSGD X G η τ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hη : ∀ k, 0 ≤ η k) (hτ : ∀ k, 0 ≤ τ k) (k : ℕ) (ω : Ω) :
    ‖X k ω - X₀‖ ≤ (∑ j ∈ Finset.range k, η j * τ j) * Real.sqrt (min m n : ℝ) := by
  induction k with
  | zero => simp [hX₀]
  | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, hsgd k ω]
      have htri : ‖(X k ω - η k • spectralClip (τ k) (G k ω)) - X₀‖ ≤
          ‖X k ω - X₀‖ + ‖η k • spectralClip (τ k) (G k ω)‖ := by
        rw [show X k ω - η k • spectralClip (τ k) (G k ω) - X₀ =
          (X k ω - X₀) - η k • spectralClip (τ k) (G k ω) by abel]
        exact norm_sub_le _ _
      have hstep : ‖η k • spectralClip (τ k) (G k ω)‖ ≤
          η k * τ k * Real.sqrt (min m n : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg (hη k)]
        calc η k * ‖spectralClip (τ k) (G k ω)‖
            ≤ η k * (Real.sqrt (min m n : ℝ) * τ k) :=
              mul_le_mul_of_nonneg_left
                (frobenius_norm_spectralClip_le_sqrt_min_mul (hτ k) (G k ω)) (hη k)
          _ = η k * τ k * Real.sqrt (min m n : ℝ) := by ring
      linarith

/-- Uniform pointwise bound on `|f (X k ω)|` along spectrally clipped SGD from deterministic
initial matrix `X₀`. -/
theorem exists_bound_f_of_clippedSGD {Ω : Type*} {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hf : IsLSmooth L f)
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {η τ : ℕ → ℝ}
    (hsgd : IsSpectralClippedSGD X G η τ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hη : ∀ k, 0 ≤ η k) (hτ : ∀ k, 0 ≤ τ k)
    (fStar : ℝ) (hlow : ∀ Z, fStar ≤ f Z) (k : ℕ) :
    ∃ B : ℝ, ∀ ω, |f (X k ω)| ≤ B := by
  let R := (∑ j ∈ Finset.range k, η j * τ j) * Real.sqrt (min m n : ℝ)
  let M := f X₀ + ‖∇ f X₀‖ * R + (L / 2) * R ^ 2
  refine ⟨max |fStar| |M|, fun ω ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · calc -(max |fStar| |M|) ≤ -|fStar| := neg_le_neg (le_max_left _ _)
      _ ≤ fStar := neg_abs_le fStar
      _ ≤ f (X k ω) := hlow (X k ω)
  · have hR : ‖X k ω - X₀‖ ≤ R := norm_sub_init_le_of_clippedSGD hsgd hX₀ hη hτ k ω
    have hupper := hf.quad_upper (X k ω) X₀
    have hcs : ⟪∇ f X₀, X k ω - X₀⟫_ℝ ≤ ‖∇ f X₀‖ * R :=
      (inner_le_norm_mul_norm _ _).trans
        (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
    have hq : (L / 2) * ‖X k ω - X₀‖ ^ 2 ≤ (L / 2) * R ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hR 2) (div_nonneg hf.nonneg zero_le_two)
    calc f (X k ω) ≤ M := by dsimp only [M]; linarith
      _ ≤ |M| := le_abs_self M
      _ ≤ max |fStar| |M| := le_max_right _ _

/-- Automatic integrability of `ω ↦ f (X k ω)` along spectrally clipped SGD. -/
theorem integrable_f_of_clippedSGD {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hf : IsLSmooth L f) {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {η τ : ℕ → ℝ}
    (hsgd : IsSpectralClippedSGD X G η τ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hX_meas : ∀ k, Measurable (X k))
    (hη : ∀ k, 0 ≤ η k) (hτ : ∀ k, 0 ≤ τ k) (fStar : ℝ) (hlow : ∀ Z, fStar ≤ f Z) (k : ℕ) :
    Integrable (fun ω ↦ f (X k ω)) μ := by
  obtain ⟨B, hB⟩ := exists_bound_f_of_clippedSGD hf hsgd hX₀ hη hτ fStar hlow k
  exact (integrable_const B).mono'
    (hf.continuous.measurable.comp (hX_meas k)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB ω)

/-- Automatic uniform boundedness of `‖∇f(X k ω)‖` along spectrally clipped SGD. -/
theorem exists_bound_grad_of_clippedSGD {Ω : Type*} {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hf : IsLSmooth L f) (hL : 0 < L)
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {η τ : ℕ → ℝ}
    (hsgd : IsSpectralClippedSGD X G η τ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hη : ∀ k, 0 ≤ η k) (hτ : ∀ k, 0 ≤ τ k)
    (fStar : ℝ) (hlow : ∀ Z, fStar ≤ f Z) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω, ‖∇ f (X k ω)‖ ≤ B := by
  obtain ⟨Bf, hBf⟩ := exists_bound_f_of_clippedSGD hf hsgd hX₀ hη hτ fStar hlow k
  refine ⟨Real.sqrt (2 * L * (Bf + |fStar|)), Real.sqrt_nonneg _, fun ω ↦ ?_⟩
  have hsq := hf.norm_gradient_sq_le hL hlow (X k ω)
  have hf_le : f (X k ω) - fStar ≤ Bf + |fStar| := by
    linarith [(abs_le.mp (hBf ω)).2, neg_abs_le fStar]
  have hle : ‖∇ f (X k ω)‖ ^ 2 ≤ 2 * L * (Bf + |fStar|) :=
    hsq.trans (mul_le_mul_of_nonneg_left hf_le (by positivity))
  exact Real.le_sqrt_of_sq_le hle

/-- Any `m₀`-measurable map into `Matrix (Fin m) (Fin n) ℝ` is strongly `m₀`-measurable under the
Frobenius topology without needing `PseudoMetrizableSpace` synthesis across `Matrix` instances. -/
theorem stronglyMeasurable_of_measurable_matrix {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : @Measurable Ω _ m₀ _ M) :
    StronglyMeasurable[m₀] M := by
  let E : Fin m → Fin n → Matrix (Fin m) (Fin n) ℝ :=
    fun i j ↦ Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0
  have heq : M = fun ω ↦ ∑ i : Fin m, ∑ j : Fin n, M ω i j • E i j := by
    funext ω
    refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.sum_apply, Finset.sum_eq_single a
      (fun i _ hi ↦ by simp [Matrix.sum_apply, E, hi.symm])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    rw [Matrix.sum_apply, Finset.sum_eq_single b
      (fun j _ hj ↦ by simp [Matrix.smul_apply, E, hj.symm])
      (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp [E]
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  have hij : @Measurable Ω ℝ m₀ _ (fun ω ↦ M ω i j) := hM.eval_matrix
  exact hij.stronglyMeasurable.smul_const (E i j)

/-- Any measurable map into `Matrix (Fin m) (Fin n) ℝ` is a.e.-strongly measurable under the
Frobenius norm. -/
theorem aestronglyMeasurable_of_measurable_matrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M) :
    AEStronglyMeasurable M μ :=
  (stronglyMeasurable_of_measurable_matrix hM).aestronglyMeasurable

private lemma aestronglyMeasurable_norm_sq_of_measurable_matrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M) :
    AEStronglyMeasurable (fun ω ↦ ‖M ω‖ ^ 2) μ := by
  have hm_sum : Measurable (fun ω ↦ ∑ i : Fin m, ∑ j : Fin n, M ω i j ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ (hM.eval_matrix).pow_const 2
  have heq : (fun ω ↦ ∑ i : Fin m, ∑ j : Fin n, M ω i j ^ 2) = fun ω ↦ ‖M ω‖ ^ 2 := by
    ext ω
    exact (frobenius_norm_sq_eq_sum_sq_entries (M ω)).symm
  exact hm_sum.aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦ congrFun heq ω)

/-- Automatic integrability of `ω ↦ ∇f(X k ω)` and `ω ↦ ‖∇f(X k ω)‖ ^ 2`. -/
theorem integrable_grad_of_clippedSGD {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hf : IsLSmooth L f) (hL : 0 < L) {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {η τ : ℕ → ℝ}
    (hsgd : IsSpectralClippedSGD X G η τ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hX_meas : ∀ k, Measurable (X k))
    (hη : ∀ k, 0 ≤ η k) (hτ : ∀ k, 0 ≤ τ k) (fStar : ℝ) (hlow : ∀ Z, fStar ≤ f Z) (k : ℕ) :
    Integrable (fun ω ↦ ∇ f (X k ω)) μ ∧ Integrable (fun ω ↦ ‖∇ f (X k ω)‖ ^ 2) μ := by
  obtain ⟨B, _, hB⟩ := exists_bound_grad_of_clippedSGD hf hL hsgd hX₀ hη hτ fStar hlow k
  have hm : Measurable (fun ω ↦ ∇ f (X k ω)) := (measurable_grad_matrix f).comp (hX_meas k)
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_measurable_matrix hm) B
    (Eventually.of_forall hB), ?_⟩
  exact Integrable.of_bound (aestronglyMeasurable_norm_sq_of_measurable_matrix hm) (B ^ 2)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2)

/-- Automatic integrability of `ω ↦ spectralClip (τ k) (G k ω)` and its squared Frobenius norm. -/
theorem integrable_spectralClip {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} (hGm : Measurable G) :
    Integrable (fun ω ↦ spectralClip τ (G ω)) μ ∧
      Integrable (fun ω ↦ ‖spectralClip τ (G ω)‖ ^ 2) μ := by
  let B := Real.sqrt (min m n : ℝ) * τ
  have hm : Measurable (fun ω ↦ spectralClip τ (G ω)) := (measurable_spectralClip hτ).comp hGm
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_measurable_matrix hm) B
    (Eventually.of_forall fun ω ↦ frobenius_norm_spectralClip_le_sqrt_min_mul hτ (G ω)), ?_⟩
  exact Integrable.of_bound (aestronglyMeasurable_norm_sq_of_measurable_matrix hm) (B ^ 2)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (frobenius_norm_spectralClip_le_sqrt_min_mul hτ (G ω)) 2)

section FrobeniusBilin

private local instance (priority := 2000) frobeniusTopBilin {m n : ℕ} :
    TopologicalSpace (Matrix (Fin m) (Fin n) ℝ) :=
  Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace

private def frobeniusInnerRight (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ ⟪A, B⟫_ℝ
      map_add' := fun B C ↦ inner_add_right A B C
      map_smul' := fun r B ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Matrix.frobenius_real_inner_eq_sum_mul,
          Matrix.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
    ‖A‖
    fun B ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
        abs_real_inner_le_norm A B

private def frobeniusInnerBilin (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := frobeniusInnerRight m n
      map_add' := fun A C ↦ ContinuousLinearMap.ext fun B ↦ inner_add_left A C B
      map_smul' := fun r A ↦ ContinuousLinearMap.ext fun B ↦ by
        simp only [frobeniusInnerRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
    1
    fun A ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun B ↦ by
        simpa only [frobeniusInnerRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Real.norm_eq_abs] using abs_real_inner_le_norm A B

end FrobeniusBilin

/-- Pulling out a `MeasurableSpace.comap (X k)`-measurable left factor `H` from a conditional
Frobenius inner product `μ[fun ω ↦ ⟪H ω, Y ω⟫_ℝ | comap X_k]`. -/
theorem condExp_inner_of_measurable_left {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} {m n : ℕ} {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    {H Y : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hH : StronglyMeasurable[MeasurableSpace.comap X inferInstance] H)
    (hHY : Integrable (fun ω ↦ ⟪H ω, Y ω⟫_ℝ) μ) (hY : Integrable Y μ) :
    μ[fun ω ↦ ⟪H ω, Y ω⟫_ℝ | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ ⟪H ω, (μ[Y | MeasurableSpace.comap X inferInstance]) ω⟫_ℝ :=
  condExp_bilin_of_stronglyMeasurable_left (frobeniusInnerBilin m n) hH hHY hY

end AssumptionsAndSGD

end Papers.arxiv_2605_11838

end
