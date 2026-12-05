module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Smooth Surface Geometry and Pointwise Normal Variations

Formalization of the pointwise differential geometry and first normal variation formulas in
Section 2.1.1–2.1.2 of Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a
Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **Fundamental geometric identities**: `immersionMetric_symm`, `areaDensity_sq_eq_det`,
  `areaDensity_eq_sqrt_det`, `det_immersionMetric_pos_iff`, `unitNormal_norm_eq_one`,
  `unitNormal_inner_self`, `unitNormal_inner_partial_eq_zero`, `secondFundMatrix_symm`,
  `secondFundNormSq_eq`, `eulerLagrangeCH_algebra`.
- **Pointwise normal variations (`\eqref{eq:metricvar}`, `\eqref{eq:Hvar}`)**:
  `additiveVariation`, `normalVariation`, `christoffelSymbol`, `covariantHessian`,
  `hasDerivAt_immersionMetric_normalVariation`, `hasDerivAt_immersionMetricInv_normalVariation`,
  `hasDerivAt_areaDensity_normalVariation`, `hasDerivAt_secondFundMatrix_normalVariation`,
  `immersionLaplaceBeltrami_eq_trace_covariantHessian`,
  `hasDerivAt_twoMeanCurvature_normalVariation`.

## Source correspondence

- Section 2.1.1 (`\label{sec:variation}`, lines 90–103): metric, unit normal, second
  fundamental form, mean/Gaussian curvature, and `|A|² = 4H² - 2K`.
- Section 2.1.2 (lines 115–143): normal variation `\eqref{eq:metricvar}`--`\eqref{eq:Hvar}` and
  algebraic identity `eulerLagrangeCH_algebra`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set
open scoped Topology Matrix

/-! ### Variation and covariant Hessian definitions -/

/-- Additive parameter-domain variation `X_t(x) = X(x) + t • V(x)`. -/
noncomputable def additiveVariation (X V : Plane2 → Space3) (t : ℝ) (x : Plane2) : Space3 :=
  X x + t • V x

/-- Defining equation for `additiveVariation`. -/
theorem additiveVariation_def (X V : Plane2 → Space3) (t : ℝ) (x : Plane2) :
    additiveVariation X V t x = X x + t • V x := by rfl

@[simp]
theorem additiveVariation_zero (X V : Plane2 → Space3) :
    additiveVariation X V 0 = X := by
  ext x i
  simp [additiveVariation_def]

/-- Normal variation `X_t(x) = X(x) + t • (η(x) • n(x))`. -/
noncomputable def normalVariation (X : Plane2 → Space3) (η : Plane2 → ℝ) (t : ℝ) (x : Plane2) :
    Space3 :=
  additiveVariation X (fun y ↦ η y • unitNormal X y) t x

/-- Defining equation for `normalVariation`. -/
theorem normalVariation_def (X : Plane2 → Space3) (η : Plane2 → ℝ) (t : ℝ) (x : Plane2) :
    normalVariation X η t x = X x + t • (η x • unitNormal X x) := by rfl

@[simp]
theorem normalVariation_zero (X : Plane2 → Space3) (η : Plane2 → ℝ) :
    normalVariation X η 0 = X := by
  ext x i
  simp [normalVariation_def]

/-- Christoffel symbol `Γ_{ij}^k = ∑_l g^{kl} ⟨∂_l X, ∂_i ∂_j X⟩` of `X` at `x`. -/
noncomputable def christoffelSymbol (X : Plane2 → Space3) (x : Plane2) (i j k : Fin 2) : ℝ :=
  ∑ l : Fin 2,
    (immersionMetric X x)⁻¹ k l *
      inner ℝ (fderiv ℝ X x (planeBasisVec l))
        (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i))

/-- Defining equation for `christoffelSymbol`. -/
theorem christoffelSymbol_def (X : Plane2 → Space3) (x : Plane2) (i j k : Fin 2) :
    christoffelSymbol X x i j k =
      ∑ l : Fin 2,
        (immersionMetric X x)⁻¹ k l *
          inner ℝ (fderiv ℝ X x (planeBasisVec l))
            (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i)) := by rfl

/-- Covariant Hessian `(∇_i ∇_j η)(x) = ∂_i ∂_j η(x) - ∑_k Γ_{ij}^k(x) ∂_k η(x)`. -/
noncomputable def covariantHessian (X : Plane2 → Space3) (η : Plane2 → ℝ) (x : Plane2)
    (i j : Fin 2) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ η y (planeBasisVec j)) x (planeBasisVec i) -
    ∑ k : Fin 2, christoffelSymbol X x i j k * fderiv ℝ η x (planeBasisVec k)

/-- Defining equation for `covariantHessian`. -/
theorem covariantHessian_def (X : Plane2 → Space3) (η : Plane2 → ℝ) (x : Plane2)
    (i j : Fin 2) :
    covariantHessian X η x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ η y (planeBasisVec j)) x (planeBasisVec i) -
        ∑ k : Fin 2, christoffelSymbol X x i j k * fderiv ℝ η x (planeBasisVec k) := by rfl

/-! ### Core 2D differential-geometric and algebraic identities -/

private lemma space3_inner_eq (u v : Space3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma space3_norm_sq (u : Space3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, space3_inner_eq]
  ring

private lemma space3Cross_inner_left (u v : Space3) :
    inner ℝ (space3Cross u v) u = 0 := by
  rw [space3_inner_eq]
  simp only [space3Cross_apply_zero, space3Cross_apply_one, space3Cross_apply_two]
  ring

private lemma space3Cross_inner_right (u v : Space3) :
    inner ℝ (space3Cross u v) v = 0 := by
  rw [space3_inner_eq]
  simp only [space3Cross_apply_zero, space3Cross_apply_one, space3Cross_apply_two]
  ring

private lemma space3Cross_norm_sq (u v : Space3) :
    ‖space3Cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  simp only [space3_norm_sq, space3_inner_eq, space3Cross_apply_zero, space3Cross_apply_one,
    space3Cross_apply_two]
  ring

private lemma space3_bac_cab (a b c : Space3) :
    space3Cross a (space3Cross b c) = inner ℝ a c • b - inner ℝ a b • c := by
  ext i
  fin_cases i <;>
    simp [space3_inner_eq, space3Cross_def] <;>
    ring

private lemma space3Cross_add_left (u₁ u₂ v : Space3) :
    space3Cross (u₁ + u₂) v = space3Cross u₁ v + space3Cross u₂ v := by
  ext i; fin_cases i <;> simp [space3Cross_def] <;> ring

private lemma space3Cross_add_right (u v₁ v₂ : Space3) :
    space3Cross u (v₁ + v₂) = space3Cross u v₁ + space3Cross u v₂ := by
  ext i; fin_cases i <;> simp [space3Cross_def] <;> ring

private lemma space3Cross_smul_left (c : ℝ) (u v : Space3) :
    space3Cross (c • u) v = c • space3Cross u v := by
  ext i; fin_cases i <;> simp [space3Cross_def] <;> ring

private lemma space3Cross_smul_right (c : ℝ) (u v : Space3) :
    space3Cross u (c • v) = c • space3Cross u v := by
  ext i; fin_cases i <;> simp [space3Cross_def] <;> ring

/-- Symmetry of `immersionMetric X x`. -/
theorem immersionMetric_symm (X : Plane2 → Space3) (x : Plane2) :
    (immersionMetric X x).IsSymm := by
  ext i j
  simp [immersionMetric_apply, real_inner_comm]

/-- Lagrange identity: `areaDensity X x ^ 2 = (immersionMetric X x).det`. -/
theorem areaDensity_sq_eq_det (X : Plane2 → Space3) (x : Plane2) :
    areaDensity X x ^ 2 = (immersionMetric X x).det := by
  rw [areaDensity_def, space3Cross_norm_sq, Matrix.det_fin_two]
  simp only [immersionMetric_apply, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (fderiv ℝ X x (planeBasisVec 1)) (fderiv ℝ X x (planeBasisVec 0))]
  ring

/-- `areaDensity X x` equals `√(immersionMetric X x).det`. -/
theorem areaDensity_eq_sqrt_det (X : Plane2 → Space3) (x : Plane2) :
    areaDensity X x = Real.sqrt (immersionMetric X x).det := by
  rw [← areaDensity_sq_eq_det, Real.sqrt_sq]
  rw [areaDensity_def]
  exact norm_nonneg _

/-- Positivity of `det g` is equivalent to `areaDensity ≠ 0`. -/
theorem det_immersionMetric_pos_iff (X : Plane2 → Space3) (x : Plane2) :
    0 < (immersionMetric X x).det ↔ areaDensity X x ≠ 0 := by
  rw [← areaDensity_sq_eq_det]
  constructor
  · intro h h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at h
    exact lt_irrefl 0 h
  · intro hne
    exact sq_pos_of_ne_zero hne

/-- The unit normal `unitNormal X x` has Euclidean norm `1` when `areaDensity X x ≠ 0`. -/
theorem unitNormal_norm_eq_one {X : Plane2 → Space3} {x : Plane2} (hx : areaDensity X x ≠ 0) :
    ‖unitNormal X x‖ = 1 := by
  rw [unitNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, ← areaDensity_def,
    abs_of_nonneg (by rw [areaDensity_def]; exact norm_nonneg _), inv_mul_cancel₀ hx]

/-- `⟨unitNormal X x, unitNormal X x⟩ = 1` when `areaDensity X x ≠ 0`. -/
theorem unitNormal_inner_self {X : Plane2 → Space3} {x : Plane2} (hx : areaDensity X x ≠ 0) :
    inner ℝ (unitNormal X x) (unitNormal X x) = 1 := by
  rw [real_inner_self_eq_norm_sq, unitNormal_norm_eq_one hx, one_pow]

/-- Orthogonality `⟨unitNormal X x, ∂_i X(x)⟩ = 0`. -/
theorem unitNormal_inner_partial_eq_zero (X : Plane2 → Space3) (x : Plane2) (i : Fin 2) :
    inner ℝ (unitNormal X x) (fderiv ℝ X x (planeBasisVec i)) = 0 := by
  rw [unitNormal_def, real_inner_smul_left]
  have hzero :
      inner ℝ (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)))
        (fderiv ℝ X x (planeBasisVec i)) = 0 := by
    fin_cases i
    · exact space3Cross_inner_left _ _
    · exact space3Cross_inner_right _ _
  simp [hzero]

private lemma contDiffAt_two_of_three {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 3 f x) : ContDiffAt ℝ 2 f x :=
  hf.of_le (by norm_num)

private lemma contDiffAt_one_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
  hf.fderiv_right (by norm_num)

private lemma differentiableAt_partial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane2 → F} {x : Plane2} (hf : ContDiffAt ℝ 2 f x) (j : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (planeBasisVec j)) x :=
  ((contDiffAt_one_fderiv hf).differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)

private lemma fderiv_apply_symm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x u = fderiv ℝ (fun y ↦ fderiv ℝ f y u) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (contDiffAt_one_fderiv hf).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ f y v) x =
      (ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ f y u) x =
      (ContinuousLinearMap.apply ℝ F u).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq u v

/-- Symmetry of the second fundamental form matrix `h_{ij}` for `C²` maps. -/
theorem secondFundMatrix_symm {X : Plane2 → Space3} {x : Plane2} (hX : ContDiffAt ℝ 2 X x) :
    (secondFundMatrix X x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, secondFundMatrix_apply]
  rw [fderiv_apply_symm hX]

/-- Cayley--Hamilton trace-square identity for `2×2` matrices:
`secondFundNormSq X x = 4 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x`. -/
theorem secondFundNormSq_eq (X : Plane2 → Space3) (x : Plane2) :
    secondFundNormSq X x = 4 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x := by
  rw [secondFundNormSq_def, meanCurvature_def, twoMeanCurvature_def, gaussCurvature_def]
  set S : Matrix (Fin 2) (Fin 2) ℝ := shapeMatrix X x
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Algebraic rewrite in Section 2.1.2 (line 142):
`(2H - c₀) |A|² - H (2H - c₀)² = (2H - c₀)(2H² - 2K + c₀ H)`. -/
theorem eulerLagrangeCH_algebra (H K c₀ : ℝ) :
    (2 * H - c₀) * (4 * H ^ 2 - 2 * K) - H * (2 * H - c₀) ^ 2 =
      (2 * H - c₀) * (2 * H ^ 2 - 2 * K + c₀ * H) := by
  ring

/-! ### Matrix calculus and smooth additive/normal variation helpers -/

private lemma matrix_fin_two_inv_entry (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A⁻¹ = A.det⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]

private lemma hasDerivAt_matrix_fin_two_det {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' : Matrix (Fin 2) (Fin 2) ℝ} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    HasDerivAt (fun t ↦ (A t).det)
      (A' 0 0 * A t₀ 1 1 + A t₀ 0 0 * A' 1 1 -
        (A' 0 1 * A t₀ 1 0 + A t₀ 0 1 * A' 1 0)) t₀ := by
  have hfun : (fun t ↦ (A t).det) =
      fun t ↦ A t 0 0 * A t 1 1 - A t 0 1 * A t 1 0 :=
    funext fun t ↦ Matrix.det_fin_two (A t)
  rw [hfun]
  exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

private lemma matrix_fin_two_det_deriv_eq_det_mul_trace {A A' : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det ≠ 0) :
    A' 0 0 * A 1 1 + A 0 0 * A' 1 1 - (A' 0 1 * A 1 0 + A 0 1 * A' 1 0) =
      A.det * Matrix.trace (A⁻¹ * A') := by
  rw [matrix_fin_two_inv_entry A]
  rw [Matrix.det_fin_two] at hdet ⊢
  have hdet' : A 1 1 * A 0 0 - A 1 0 * A 0 1 ≠ 0 := by convert hdet using 1; ring
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hdet']
  ring

private lemma hasDerivAt_matrix_fin_two_inv {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' : Matrix (Fin 2) (Fin 2) ℝ} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) (hdet : (A t₀).det ≠ 0)
    (i j : Fin 2) :
    HasDerivAt (fun t ↦ (A t)⁻¹ i j) (-((A t₀)⁻¹ * A' * (A t₀)⁻¹) i j) t₀ := by
  have hdet_deriv := hasDerivAt_matrix_fin_two_det hA
  have hdet_ev : ∀ᶠ t in 𝓝 t₀, (A t).det ≠ 0 :=
    hdet_deriv.continuousAt.eventually_ne hdet
  have hinv_entry : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      (M⁻¹ 0 0 = M.det⁻¹ * M 1 1 ∧ M⁻¹ 0 1 = M.det⁻¹ * (-M 0 1)) ∧
      (M⁻¹ 1 0 = M.det⁻¹ * (-M 1 0) ∧ M⁻¹ 1 1 = M.det⁻¹ * M 0 0) := by
    intro M
    have hm := matrix_fin_two_inv_entry M
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 0) hm; simpa using this
    · have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) hm; simpa using this
    · have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 1 0) hm; simpa using this
    · have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 1 1) hm; simpa using this
  have hd_inv := HasDerivAt.inv hdet_deriv hdet
  have h00 := (hinv_entry (A t₀)).1.1
  have h01 := (hinv_entry (A t₀)).1.2
  have h10 := (hinv_entry (A t₀)).2.1
  have h11 := (hinv_entry (A t₀)).2.2
  rw [Matrix.det_fin_two] at hdet h00 h01 h10 h11
  have hdet' : A t₀ 1 1 * A t₀ 0 0 - A t₀ 1 0 * A t₀ 0 1 ≠ 0 := by convert hdet using 1; ring
  have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
  · refine ((hd_inv.mul (hA 1 1)).congr_of_eventuallyEq
      (hdet_ev.mono fun t _ ↦ (hinv_entry (A t)).1.1)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.inv_apply, Matrix.det_fin_two]
    simp_rw [h00, h01, h10]
    field_simp [hdet']; ring
  · refine ((hd_inv.mul (hA 0 1).neg).congr_of_eventuallyEq
      (hdet_ev.mono fun t _ ↦ (hinv_entry (A t)).1.2)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.inv_apply, Pi.neg_apply, Matrix.det_fin_two]
    simp_rw [h00, h01, h11]
    field_simp [hdet']; ring
  · refine ((hd_inv.mul (hA 1 0).neg).congr_of_eventuallyEq
      (hdet_ev.mono fun t _ ↦ (hinv_entry (A t)).2.1)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.inv_apply, Pi.neg_apply, Matrix.det_fin_two]
    simp_rw [h00, h10, h11]
    field_simp [hdet']; ring
  · refine ((hd_inv.mul (hA 0 0)).congr_of_eventuallyEq
      (hdet_ev.mono fun t _ ↦ (hinv_entry (A t)).2.2)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.inv_apply, Matrix.det_fin_two]
    simp_rw [h01, h10, h11]
    field_simp [hdet']; ring

private lemma fderiv_additiveVariation {X V : Plane2 → Space3} {x : Plane2}
    (hX : DifferentiableAt ℝ X x) (hV : DifferentiableAt ℝ V x) (t : ℝ) :
    fderiv ℝ (additiveVariation X V t) x = fderiv ℝ X x + t • fderiv ℝ V x := by
  have hfun : additiveVariation X V t = fun y ↦ X y + t • V y :=
    funext (additiveVariation_def X V t)
  rw [hfun]
  exact (hX.hasFDerivAt.add (hV.hasFDerivAt.const_smul t)).fderiv

private lemma partial_additiveVariation {X V : Plane2 → Space3} {x : Plane2}
    (hX : DifferentiableAt ℝ X x) (hV : DifferentiableAt ℝ V x) (t : ℝ) (i : Fin 2) :
    fderiv ℝ (additiveVariation X V t) x (planeBasisVec i) =
      fderiv ℝ X x (planeBasisVec i) + t • fderiv ℝ V x (planeBasisVec i) := by
  rw [fderiv_additiveVariation hX hV t]
  rfl

private lemma secondPartial_additiveVariation {X V : Plane2 → Space3} {x : Plane2}
    (hX : ContDiffAt ℝ 2 X x) (hV : ContDiffAt ℝ 2 V x) (t : ℝ) (i j : Fin 2) :
    fderiv ℝ (fun y ↦ fderiv ℝ (additiveVariation X V t) y (planeBasisVec j)) x
        (planeBasisVec i) =
      fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i) +
        t • fderiv ℝ (fun y ↦ fderiv ℝ V y (planeBasisVec j)) x (planeBasisVec i) := by
  have hXev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y :=
    (hX.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hVev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y :=
    (hV.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have heq : (fun y ↦ fderiv ℝ (additiveVariation X V t) y (planeBasisVec j)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ X y (planeBasisVec j) + t • fderiv ℝ V y (planeBasisVec j) := by
    filter_upwards [hXev, hVev] with y hXy hVy
    exact partial_additiveVariation hXy hVy t j
  have hdX := differentiableAt_partial hX j
  have hdV := differentiableAt_partial hV j
  have hfd := (hdX.hasFDerivAt.add (hdV.hasFDerivAt.const_smul t)).fderiv
  have hpi : (fun y ↦ fderiv ℝ X y (planeBasisVec j) + t • fderiv ℝ V y (planeBasisVec j)) =
      (fun y ↦ fderiv ℝ X y (planeBasisVec j)) + t • fun y ↦ fderiv ℝ V y (planeBasisVec j) :=
    rfl
  rw [heq.fderiv_eq, hpi, hfd]
  rfl

private lemma contDiffAt_areaDensity {X : Plane2 → Space3} {x : Plane2}
    {n : WithTop ℕ∞} (hX : ContDiffAt ℝ (n + 1) X x) (hx : areaDensity X x ≠ 0) :
    ContDiffAt ℝ n (areaDensity X) x := by
  have hfun : areaDensity X = fun y ↦ Real.sqrt ((immersionMetric X y).det) :=
    funext (areaDensity_eq_sqrt_det X)
  rw [hfun]
  have hf : ContDiffAt ℝ n (fderiv ℝ X) x := hX.fderiv_right (by simp)
  have hg : ∀ i j : Fin 2, ContDiffAt ℝ n (fun y ↦ immersionMetric X y i j) x := by
    intro i j
    have hmi : (fun y ↦ immersionMetric X y i j) =
        fun y ↦ inner ℝ (fderiv ℝ X y (planeBasisVec i)) (fderiv ℝ X y (planeBasisVec j)) :=
      funext fun y ↦ immersionMetric_apply X y i j
    rw [hmi]
    exact (hf.clm_apply contDiffAt_const).inner ℝ (hf.clm_apply contDiffAt_const)
  have hd : (fun y ↦ (immersionMetric X y).det) =
      fun y ↦ immersionMetric X y 0 0 * immersionMetric X y 1 1 -
        immersionMetric X y 0 1 * immersionMetric X y 1 0 :=
    funext fun y ↦ Matrix.det_fin_two (immersionMetric X y)
  have hdet : ContDiffAt ℝ n (fun y ↦ (immersionMetric X y).det) x := by
    rw [hd]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  exact hdet.sqrt ((det_immersionMetric_pos_iff X x).mpr hx).ne'

private lemma contDiffAt_space3Cross {u v : Plane2 → Space3} {x : Plane2} {n : WithTop ℕ∞}
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y ↦ space3Cross (u y) (v y)) x := by
  have hcomp : ∀ (f : Plane2 → Space3) (hf : ContDiffAt ℝ n f x) (c : Fin 3),
      ContDiffAt ℝ n (fun y ↦ f y c) x := by
    intro f hf c
    let hproj : Space3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    have hfun : (fun y ↦ f y c) = fun y ↦ hproj (f y) := by rfl
    rw [hfun]
    exact hproj.contDiff.contDiffAt.comp x hf
  have hc : (fun y ↦ space3Cross (u y) (v y)) = fun y ↦
      ((u y 1 * v y 2 - u y 2 * v y 1) • space3Vec 1 0 0 +
        (u y 2 * v y 0 - u y 0 * v y 2) • space3Vec 0 1 0) +
        (u y 0 * v y 1 - u y 1 * v y 0) • space3Vec 0 0 1 := by
    ext y i
    fin_cases i <;> simp [space3Cross_def]
  rw [hc]
  exact (((((hcomp u hu 1).mul (hcomp v hv 2)).sub ((hcomp u hu 2).mul (hcomp v hv 1))).smul
      contDiffAt_const).add
    ((((hcomp u hu 2).mul (hcomp v hv 0)).sub ((hcomp u hu 0).mul (hcomp v hv 2))).smul
      contDiffAt_const)).add
    ((((hcomp u hu 0).mul (hcomp v hv 1)).sub ((hcomp u hu 1).mul (hcomp v hv 0))).smul
      contDiffAt_const)

private lemma contDiffAt_unitNormal {X : Plane2 → Space3} {x : Plane2}
    {n : WithTop ℕ∞} (hX : ContDiffAt ℝ (n + 1) X x) (hx : areaDensity X x ≠ 0) :
    ContDiffAt ℝ n (unitNormal X) x := by
  have hfun : unitNormal X = fun y ↦ (areaDensity X y)⁻¹ •
      space3Cross (fderiv ℝ X y (planeBasisVec 0)) (fderiv ℝ X y (planeBasisVec 1)) :=
    funext (unitNormal_def X)
  rw [hfun]
  have hf : ContDiffAt ℝ n (fderiv ℝ X) x := hX.fderiv_right (by simp)
  exact ((contDiffAt_areaDensity hX hx).inv hx).smul
    (contDiffAt_space3Cross (hf.clm_apply contDiffAt_const) (hf.clm_apply contDiffAt_const))

private lemma hasDerivAt_inner_line_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Space3} {x v : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hconst : (fun s : ℝ ↦ inner ℝ (f (x + s • v)) (g (x + s • v))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ inner ℝ (f x) (g x)) :
    inner ℝ (fderiv ℝ f x v) (g x) + inner ℝ (f x) (fderiv ℝ g x v) = 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  have hfn : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f x v) 0 :=
    hf'.comp_hasDerivAt 0 hline
  have hgn : HasDerivAt (fun s : ℝ ↦ g (x + s • v)) (fderiv ℝ g x v) 0 :=
    hg'.comp_hasDerivAt 0 hline
  have hzero : HasDerivAt (fun s : ℝ ↦ inner ℝ (f (x + s • v)) (g (x + s • v))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (inner ℝ (f x) (g x))).congr_of_eventuallyEq hconst
  have hsum := (hfn.inner ℝ hgn).unique hzero
  simp only [zero_smul, add_zero] at hsum
  rw [add_comm] at hsum
  exact hsum

private lemma fderiv_unitNormal_inner_partial {X : Plane2 → Space3} {x : Plane2}
    (hX : ContDiffAt ℝ 2 X x) (hx : areaDensity X x ≠ 0) (i j : Fin 2) :
    inner ℝ (fderiv ℝ (unitNormal X) x (planeBasisVec i)) (fderiv ℝ X x (planeBasisVec j)) =
      -secondFundMatrix X x i j := by
  have hn_diff : DifferentiableAt ℝ (unitNormal X) x :=
    (contDiffAt_unitNormal (n := 1) hX hx).differentiableAt one_ne_zero
  have hdX_diff := differentiableAt_partial hX j
  have hconst : (fun s : ℝ ↦ inner ℝ (unitNormal X (x + s • planeBasisVec i))
      (fderiv ℝ X (x + s • planeBasisVec i) (planeBasisVec j))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ inner ℝ (unitNormal X x) (fderiv ℝ X x (planeBasisVec j)) := by
    refine Eventually.of_forall fun s ↦ ?_
    dsimp only
    rw [unitNormal_inner_partial_eq_zero, unitNormal_inner_partial_eq_zero]
  have hsum := hasDerivAt_inner_line_zero hn_diff hdX_diff hconst
  rw [secondFundMatrix_apply]
  linarith

private lemma fderiv_unitNormal_inner_self {X : Plane2 → Space3} {x : Plane2}
    (hX : ContDiffAt ℝ 2 X x) (hx : areaDensity X x ≠ 0) (i : Fin 2) :
    inner ℝ (fderiv ℝ (unitNormal X) x (planeBasisVec i)) (unitNormal X x) = 0 := by
  have hn_diff : DifferentiableAt ℝ (unitNormal X) x :=
    (contDiffAt_unitNormal (n := 1) hX hx).differentiableAt one_ne_zero
  have hcont : ContinuousAt (areaDensity X) x :=
    (contDiffAt_areaDensity (n := 0) (hX.of_le (by norm_num)) hx).continuousAt
  have hn_ev : ∀ᶠ y in 𝓝 x, areaDensity X y ≠ 0 := hcont.eventually_ne hx
  have hline_tend : Tendsto (fun s : ℝ ↦ x + s • planeBasisVec i) (𝓝 0) (𝓝 x) := by
    have hc : ContinuousAt (fun s : ℝ ↦ x + s • planeBasisVec i) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa using hc.tendsto
  have hconst : (fun s : ℝ ↦ inner ℝ (unitNormal X (x + s • planeBasisVec i))
      (unitNormal X (x + s • planeBasisVec i))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ inner ℝ (unitNormal X x) (unitNormal X x) := by
    filter_upwards [hline_tend.eventually hn_ev] with s hs
    rw [unitNormal_inner_self hs, unitNormal_inner_self hx]
  have hsum := hasDerivAt_inner_line_zero hn_diff hn_diff hconst
  have hc := real_inner_comm (fderiv ℝ (unitNormal X) x (planeBasisVec i)) (unitNormal X x)
  linarith

private lemma tangent_expansion_from_inner {X : Plane2 → Space3} {x : Plane2}
    (hx : areaDensity X x ≠ 0) (w : Space3) (hw_n : inner ℝ w (unitNormal X x) = 0) :
    w = ∑ k : Fin 2, (∑ l : Fin 2, (immersionMetric X x)⁻¹ k l *
      inner ℝ w (fderiv ℝ X x (planeBasisVec l))) • fderiv ℝ X x (planeBasisVec k) := by
  have hdet : (immersionMetric X x).det ≠ 0 := ((det_immersionMetric_pos_iff X x).mpr hx).ne'
  set u₀ := fderiv ℝ X x (planeBasisVec 0)
  set u₁ := fderiv ℝ X x (planeBasisVec 1)
  set rhs := ∑ k : Fin 2, (∑ l : Fin 2, (immersionMetric X x)⁻¹ k l *
    inner ℝ w (fderiv ℝ X x (planeBasisVec l))) • fderiv ℝ X x (planeBasisVec k)
  set d := w - rhs
  have hginv : (immersionMetric X x)⁻¹ * immersionMetric X x = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hd_u : ∀ i : Fin 2, inner ℝ d (fderiv ℝ X x (planeBasisVec i)) = 0 := by
    intro i
    dsimp [d, rhs]
    rw [inner_sub_left, sum_inner]
    simp_rw [real_inner_smul_left, ← immersionMetric_apply]
    have hmul : ∑ k : Fin 2, (∑ l : Fin 2, (immersionMetric X x)⁻¹ k l *
        inner ℝ w (fderiv ℝ X x (planeBasisVec l))) * immersionMetric X x k i =
        inner ℝ w (fderiv ℝ X x (planeBasisVec i)) := by
      have hinv_sym : ((immersionMetric X x)⁻¹).IsSymm := (immersionMetric_symm X x).inv
      have hinv01 : (immersionMetric X x)⁻¹ 1 0 = (immersionMetric X x)⁻¹ 0 1 :=
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hinv_sym.eq
      have hsum_swap :
          ∑ k : Fin 2, (∑ l : Fin 2, (immersionMetric X x)⁻¹ k l *
              inner ℝ w (fderiv ℝ X x (planeBasisVec l))) * immersionMetric X x k i =
            ∑ l : Fin 2, (∑ k : Fin 2, (immersionMetric X x)⁻¹ l k * immersionMetric X x k i) *
              inner ℝ w (fderiv ℝ X x (planeBasisVec l)) := by
        fin_cases i <;> simp only [Fin.sum_univ_two] <;> rw [hinv01] <;> ring
      rw [hsum_swap]
      have hid : ∀ l : Fin 2,
          (∑ k : Fin 2, (immersionMetric X x)⁻¹ l k * immersionMetric X x k i) =
            if l = i then 1 else 0 := fun l ↦ by
        have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M l i) hginv
        simpa [Matrix.mul_apply, Matrix.one_apply] using hm
      simp only [hid, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hd_n : inner ℝ d (unitNormal X x) = 0 := by
    dsimp [d, rhs]
    rw [inner_sub_left, hw_n, zero_sub, sum_inner]
    simp only [real_inner_smul_left, neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [real_inner_comm, unitNormal_inner_partial_eq_zero, mul_zero]
  have hcross_d : space3Cross d (space3Cross u₀ u₁) = 0 := by
    rw [space3_bac_cab, hd_u 0, hd_u 1, zero_smul, zero_smul, sub_zero]
  have hsq : ‖space3Cross d (unitNormal X x)‖ ^ 2 = 0 := by
    rw [unitNormal_def, space3Cross_smul_right, hcross_d, smul_zero, norm_zero,
      zero_pow (by decide)]
  rw [space3Cross_norm_sq, unitNormal_norm_eq_one hx, one_pow, mul_one, hd_n, zero_pow (by decide),
    sub_zero, sq_eq_zero_iff, norm_eq_zero] at hsq
  exact sub_eq_zero.mp hsq

private lemma partial_unitNormal_eq {X : Plane2 → Space3} {x : Plane2}
    (hX : ContDiffAt ℝ 2 X x) (hx : areaDensity X x ≠ 0) (i : Fin 2) :
    fderiv ℝ (unitNormal X) x (planeBasisVec i) =
      -∑ k : Fin 2, shapeMatrix X x k i • fderiv ℝ X x (planeBasisVec k) := by
  have hexp := tangent_expansion_from_inner hx (fderiv ℝ (unitNormal X) x (planeBasisVec i))
    (fderiv_unitNormal_inner_self hX hx i)
  have hsym := secondFundMatrix_symm hX
  rw [hexp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← neg_smul]
  congr 1
  simp only [fderiv_unitNormal_inner_partial hX hx i, mul_neg, Finset.sum_neg_distrib, neg_inj,
    shapeMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hli := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M l i) hsym.eq
  change secondFundMatrix X x i l = secondFundMatrix X x l i at hli
  rw [hli]

/-! ### Pointwise normal variations (`\eqref{eq:metricvar}`, `\eqref{eq:Hvar}`) -/

/-- First variation of the metric tensor along normal variation (`\eqref{eq:metricvar}` left):
`δ g_{ij} = -2 η h_{ij}`. -/
theorem hasDerivAt_immersionMetric_normalVariation {X : Plane2 → Space3} {η : Plane2 → ℝ}
    {x : Plane2} (hX : ContDiffAt ℝ 2 X x) (hη : DifferentiableAt ℝ η x)
    (hx : areaDensity X x ≠ 0) (i j : Fin 2) :
    HasDerivAt (fun t ↦ immersionMetric (normalVariation X η t) x i j)
      (-2 * η x * secondFundMatrix X x i j) 0 := by
  let V : Plane2 → Space3 := fun y ↦ η y • unitNormal X y
  have hV_diff : DifferentiableAt ℝ V x :=
    hη.smul ((contDiffAt_unitNormal (n := 1) hX hx).differentiableAt one_ne_zero)
  have hX_diff : DifferentiableAt ℝ X x := hX.differentiableAt (by norm_num)
  let c1 : ℝ := inner ℝ (fderiv ℝ V x (planeBasisVec i)) (fderiv ℝ X x (planeBasisVec j)) +
    inner ℝ (fderiv ℝ X x (planeBasisVec i)) (fderiv ℝ V x (planeBasisVec j))
  let c2 : ℝ := inner ℝ (fderiv ℝ V x (planeBasisVec i)) (fderiv ℝ V x (planeBasisVec j))
  have hlin : ∀ t : ℝ, immersionMetric (normalVariation X η t) x i j =
      immersionMetric X x i j + t * c1 + t ^ 2 * c2 := by
    intro t
    change immersionMetric (additiveVariation X V t) x i j = _
    rw [immersionMetric_apply, partial_additiveVariation hX_diff hV_diff t i,
      partial_additiveVariation hX_diff hV_diff t j, immersionMetric_apply]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    dsimp [c1, c2]
    ring
  have hpoly : HasDerivAt (fun t : ℝ ↦ immersionMetric X x i j + t * c1 + t ^ 2 * c2) c1 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ immersionMetric X x i j + t * c1) c1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c1).const_add (immersionMetric X x i j)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c2)
    convert h1.add h2 using 1
    ring
  have hfV : ∀ k : Fin 2, fderiv ℝ V x (planeBasisVec k) =
      fderiv ℝ η x (planeBasisVec k) • unitNormal X x +
        η x • fderiv ℝ (unitNormal X) x (planeBasisVec k) := by
    intro k
    have hn_diff : DifferentiableAt ℝ (unitNormal X) x :=
      (contDiffAt_unitNormal (n := 1) hX hx).differentiableAt one_ne_zero
    have hfd := (hη.hasFDerivAt.smul hn_diff.hasFDerivAt).fderiv
    have hpi : (fun y ↦ η y • unitNormal X y) = η • unitNormal X := rfl
    have happ := congrArg (fun L : Plane2 →L[ℝ] Space3 ↦ L (planeBasisVec k)) hfd
    dsimp only [V]
    rw [hpi, happ]
    simp [add_comm]
  have hval : c1 = -2 * η x * secondFundMatrix X x i j := by
    dsimp [c1]
    rw [hfV i, hfV j, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    have hi0 := unitNormal_inner_partial_eq_zero X x i
    have hj0 := unitNormal_inner_partial_eq_zero X x j
    have hci := real_inner_comm (fderiv ℝ X x (planeBasisVec i)) (unitNormal X x)
    have h1 := fderiv_unitNormal_inner_partial hX hx i j
    have h2 := fderiv_unitNormal_inner_partial hX hx j i
    have hcn := real_inner_comm (fderiv ℝ X x (planeBasisVec i))
      (fderiv ℝ (unitNormal X) x (planeBasisVec j))
    have hi0' : inner ℝ (fderiv ℝ X x (planeBasisVec i)) (unitNormal X x) = 0 := by
      rw [← hci, hi0]
    have hsym : secondFundMatrix X x i j = secondFundMatrix X x j i := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M j i) (secondFundMatrix_symm hX).eq
    rw [hj0, hi0', h1, ← hcn, h2, ← hsym]
    ring
  rw [← hval]
  refine hpoly.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hlin t)

/-- First variation of the inverse metric tensor along normal variation (`\eqref{eq:metricvar}`
right): `δ g^{ij} = 2 η h^{ij}`. -/
theorem hasDerivAt_immersionMetricInv_normalVariation {X : Plane2 → Space3} {η : Plane2 → ℝ}
    {x : Plane2} (hX : ContDiffAt ℝ 2 X x) (hη : DifferentiableAt ℝ η x)
    (hx : areaDensity X x ≠ 0) (i j : Fin 2) :
    HasDerivAt (fun t ↦ (immersionMetric (normalVariation X η t) x)⁻¹ i j)
      (2 * η x * ((immersionMetric X x)⁻¹ * secondFundMatrix X x * (immersionMetric X x)⁻¹) i j)
      0 := by
  have hdet : (immersionMetric (normalVariation X η 0) x).det ≠ 0 := by
    rw [normalVariation_zero]
    exact ((det_immersionMetric_pos_iff X x).mpr hx).ne'
  have hA := fun a b ↦ hasDerivAt_immersionMetric_normalVariation hX hη hx a b
  have hinv := hasDerivAt_matrix_fin_two_inv
    (A := fun t ↦ immersionMetric (normalVariation X η t) x)
    (A' := (-2 * η x) • secondFundMatrix X x) (fun a b ↦ by
      simpa [Matrix.smul_apply, smul_eq_mul, mul_assoc] using hA a b) hdet i j
  refine hinv.congr_deriv ?_
  rw [normalVariation_zero, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- First variation of the area density along normal variation (`\eqref{eq:Hvar}` left):
`δ(√det g) = -2 H η √det g`. -/
theorem hasDerivAt_areaDensity_normalVariation {X : Plane2 → Space3} {η : Plane2 → ℝ}
    {x : Plane2} (hX : ContDiffAt ℝ 2 X x) (hη : DifferentiableAt ℝ η x)
    (hx : areaDensity X x ≠ 0) :
    HasDerivAt (fun t ↦ areaDensity (normalVariation X η t) x)
      (-twoMeanCurvature X x * η x * areaDensity X x) 0 := by
  have hfun : (fun t ↦ areaDensity (normalVariation X η t) x) =
      fun t ↦ Real.sqrt (immersionMetric (normalVariation X η t) x).det :=
    funext fun t ↦ areaDensity_eq_sqrt_det _ x
  rw [hfun]
  have hA := hasDerivAt_immersionMetric_normalVariation hX hη hx
  have hdet0 : (immersionMetric X x).det > 0 := (det_immersionMetric_pos_iff X x).mpr hx
  have hdet0_t : (immersionMetric (normalVariation X η 0) x).det ≠ 0 := by
    rw [normalVariation_zero]
    exact hdet0.ne'
  have hdet_deriv := hasDerivAt_matrix_fin_two_det
    (A := fun t ↦ immersionMetric (normalVariation X η t) x)
    (A' := (-2 * η x) • secondFundMatrix X x) (t₀ := 0)
    (fun a b ↦ by simpa [Matrix.smul_apply, smul_eq_mul, mul_assoc] using hA a b)
  refine (hdet_deriv.sqrt hdet0_t).congr_deriv ?_
  simp only [normalVariation_zero, Matrix.smul_apply, smul_eq_mul]
  rw [← areaDensity_eq_sqrt_det X x]
  have htr := matrix_fin_two_det_deriv_eq_det_mul_trace (A := immersionMetric X x)
    (A' := (-2 * η x) • secondFundMatrix X x) hdet0.ne'
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← shapeMatrix_def,
    ← twoMeanCurvature_def] at htr
  simp only [Matrix.smul_apply, smul_eq_mul] at htr
  rw [htr, ← areaDensity_sq_eq_det X x]
  field_simp [hx]

private lemma hasDerivAt_unitNormal_normalVariation {X : Plane2 → Space3} {η : Plane2 → ℝ}
    {x : Plane2} (hX : ContDiffAt ℝ 2 X x) (hη : DifferentiableAt ℝ η x)
    (hx : areaDensity X x ≠ 0) :
    HasDerivAt (fun t ↦ unitNormal (normalVariation X η t) x)
      (-∑ k : Fin 2, (∑ l : Fin 2, (immersionMetric X x)⁻¹ k l *
        fderiv ℝ η x (planeBasisVec l)) • fderiv ℝ X x (planeBasisVec k)) 0 := by
  let V : Plane2 → Space3 := fun y ↦ η y • unitNormal X y
  have hV_diff : DifferentiableAt ℝ V x :=
    hη.smul ((contDiffAt_unitNormal (n := 1) hX hx).differentiableAt one_ne_zero)
  have hX_diff : DifferentiableAt ℝ X x := hX.differentiableAt (by norm_num)
  have hρ := hasDerivAt_areaDensity_normalVariation hX hη hx
  let c0 : Space3 := space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))
  let c1 : Space3 := space3Cross (fderiv ℝ V x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)) +
    space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ V x (planeBasisVec 1))
  let c2 : Space3 := space3Cross (fderiv ℝ V x (planeBasisVec 0)) (fderiv ℝ V x (planeBasisVec 1))
  have hcross_eq : ∀ t : ℝ,
      space3Cross (fderiv ℝ (normalVariation X η t) x (planeBasisVec 0))
        (fderiv ℝ (normalVariation X η t) x (planeBasisVec 1)) =
        c0 + t • c1 + t ^ 2 • c2 := by
    intro t
    change space3Cross (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
        (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1)) = _
    rw [partial_additiveVariation hX_diff hV_diff t 0,
      partial_additiveVariation hX_diff hV_diff t 1,
      space3Cross_add_left, space3Cross_add_right, space3Cross_add_right,
      space3Cross_smul_left, space3Cross_smul_right, space3Cross_smul_left,
      space3Cross_smul_right, smul_smul, pow_two]
    dsimp [c0, c1, c2]
    rw [smul_add]
    module
  have hc_deriv : HasDerivAt (fun t : ℝ ↦ c0 + t • c1 + t ^ 2 • c2) c1 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ c0 + t • c1) c1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c1).const_add c0
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 • c2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).smul_const c2
    convert h1.add h2 using 1
    simp
  have hn_fun : (fun t ↦ unitNormal (normalVariation X η t) x) =
      fun t ↦ (areaDensity (normalVariation X η t) x)⁻¹ • (c0 + t • c1 + t ^ 2 • c2) := by
    ext t
    rw [unitNormal_def, hcross_eq t]
  have hn_deriv := (HasDerivAt.inv hρ (by simpa using hx)).smul hc_deriv
  have hn_deriv' : HasDerivAt (fun t ↦ unitNormal (normalVariation X η t) x)
      ((-( -twoMeanCurvature X x * η x * areaDensity X x) / areaDensity X x ^ 2) • c0 +
        (areaDensity X x)⁻¹ • c1) 0 := by
    rw [hn_fun]
    refine hn_deriv.congr_deriv ?_
    simp only [Pi.inv_apply, normalVariation_zero, zero_smul, zero_pow (by decide : 2 ≠ 0),
      add_zero]
    rw [add_comm]
  have hδn_n : inner ℝ
      ((-( -twoMeanCurvature X x * η x * areaDensity X x) / areaDensity X x ^ 2) • c0 +
        (areaDensity X x)⁻¹ • c1) (unitNormal X x) = 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), areaDensity (normalVariation X η t) x ≠ 0 :=
      hρ.continuousAt.eventually_ne (by simpa using hx)
    have hid : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦
        inner ℝ (unitNormal (normalVariation X η t) x) (unitNormal (normalVariation X η t) x) :=
      EventuallyEq.symm (hev.mono fun t ht ↦ unitNormal_inner_self ht)
    have hd_norm := hn_deriv'.inner ℝ hn_deriv'
    have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
    have heq0 := (hd_norm.congr_of_eventuallyEq hid).unique hconst
    have hcomm := real_inner_comm
      ((-( -twoMeanCurvature X x * η x * areaDensity X x) / areaDensity X x ^ 2) • c0 +
        (areaDensity X x)⁻¹ • c1) (unitNormal X x)
    rw [normalVariation_zero] at heq0
    linarith
  have hδn_u : ∀ j : Fin 2, inner ℝ ((-( -twoMeanCurvature X x * η x * areaDensity X x) /
      areaDensity X x ^ 2) • c0 + (areaDensity X x)⁻¹ • c1)
      (fderiv ℝ X x (planeBasisVec j)) = -fderiv ℝ η x (planeBasisVec j) := by
    intro j
    have hd_u : HasDerivAt (fun t ↦ fderiv ℝ (normalVariation X η t) x (planeBasisVec j))
        (fderiv ℝ V x (planeBasisVec j)) 0 := by
      have hfun_u : (fun t ↦ fderiv ℝ (normalVariation X η t) x (planeBasisVec j)) =
          fun t ↦ fderiv ℝ X x (planeBasisVec j) + t • fderiv ℝ V x (planeBasisVec j) :=
        funext fun t ↦ partial_additiveVariation hX_diff hV_diff t j
      rw [hfun_u]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ V x (planeBasisVec j))).const_add
        (fderiv ℝ X x (planeBasisVec j))
    have hzero : (fun t ↦ inner ℝ (unitNormal (normalVariation X η t) x)
        (fderiv ℝ (normalVariation X η t) x (planeBasisVec j))) = fun _ ↦ (0 : ℝ) := by
      ext t; exact unitNormal_inner_partial_eq_zero _ x j
    have heq0 := (hn_deriv'.inner ℝ hd_u).unique (by
      rw [hzero]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [normalVariation_zero] at heq0
    have hV_j : fderiv ℝ V x (planeBasisVec j) =
        fderiv ℝ η x (planeBasisVec j) • unitNormal X x +
          η x • fderiv ℝ (unitNormal X) x (planeBasisVec j) := by
      have hn_diff : DifferentiableAt ℝ (unitNormal X) x :=
        (contDiffAt_unitNormal (n := 1) hX hx).differentiableAt one_ne_zero
      have hfd := (hη.hasFDerivAt.smul hn_diff.hasFDerivAt).fderiv
      have happ := congrArg (fun L : Plane2 →L[ℝ] Space3 ↦ L (planeBasisVec j)) hfd
      have hpi : V = η • unitNormal X := rfl
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at happ
      rw [hpi, happ, add_comm]
    have hnin : inner ℝ (unitNormal X x) (fderiv ℝ V x (planeBasisVec j)) =
        fderiv ℝ η x (planeBasisVec j) := by
      rw [hV_j, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        unitNormal_inner_self hx]
      have hcomm := real_inner_comm (unitNormal X x) (fderiv ℝ (unitNormal X) x (planeBasisVec j))
      have h0 := fderiv_unitNormal_inner_self hX hx j
      rw [← hcomm, h0]
      ring
    linarith
  have hexp := tangent_expansion_from_inner hx _ hδn_n
  refine hn_deriv'.congr_deriv ?_
  rw [hexp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← neg_smul]
  congr 1
  simp only [hδn_u, mul_neg, Finset.sum_neg_distrib]

/-- First variation of the second fundamental form along normal variation:
`δ h_{ij} = ∇_i ∇_j η - η (h * g⁻¹ * h)_{ij}` (line 121). -/
theorem hasDerivAt_secondFundMatrix_normalVariation {X : Plane2 → Space3} {η : Plane2 → ℝ}
    {x : Plane2} (hX : ContDiffAt ℝ 3 X x) (hη : ContDiffAt ℝ 2 η x)
    (hx : areaDensity X x ≠ 0) (i j : Fin 2) :
    HasDerivAt (fun t ↦ secondFundMatrix (normalVariation X η t) x i j)
      (covariantHessian X η x i j -
        η x * (secondFundMatrix X x * shapeMatrix X x) i j) 0 := by
  let V : Plane2 → Space3 := fun y ↦ η y • unitNormal X y
  have hX2 : ContDiffAt ℝ 2 X x := contDiffAt_two_of_three hX
  have hV_cd : ContDiffAt ℝ 2 V x := hη.smul (contDiffAt_unitNormal hX hx)
  have hd2 : HasDerivAt
      (fun t ↦ fderiv ℝ (fun y ↦ fderiv ℝ (normalVariation X η t) y (planeBasisVec j)) x
        (planeBasisVec i))
      (fderiv ℝ (fun y ↦ fderiv ℝ V y (planeBasisVec j)) x (planeBasisVec i)) 0 := by
    have hfun : (fun t ↦ fderiv ℝ (fun y ↦ fderiv ℝ (normalVariation X η t) y (planeBasisVec j)) x
        (planeBasisVec i)) =
        fun t ↦ fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i) +
          t • fderiv ℝ (fun y ↦ fderiv ℝ V y (planeBasisVec j)) x (planeBasisVec i) :=
      funext fun t ↦ secondPartial_additiveVariation hX2 hV_cd t i j
    rw [hfun]
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const
      (fderiv ℝ (fun y ↦ fderiv ℝ V y (planeBasisVec j)) x (planeBasisVec i))).const_add
      (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i))
    simpa only [id_eq, one_smul] using h1
  have hn_deriv := hasDerivAt_unitNormal_normalVariation hX2 (hη.differentiableAt (by norm_num)) hx
  have hh_fun : (fun t ↦ secondFundMatrix (normalVariation X η t) x i j) =
      fun t ↦ inner ℝ (unitNormal (normalVariation X η t) x)
        (fderiv ℝ (fun y ↦ fderiv ℝ (normalVariation X η t) y (planeBasisVec j)) x
          (planeBasisVec i)) :=
    funext fun t ↦ secondFundMatrix_apply _ x i j
  rw [hh_fun]
  refine (hn_deriv.inner ℝ hd2).congr_deriv ?_
  rw [normalVariation_zero]
  have hn_cd2 : ContDiffAt ℝ 2 (unitNormal X) x := contDiffAt_unitNormal hX hx
  have h_nV : inner ℝ (unitNormal X x)
      (fderiv ℝ (fun y ↦ fderiv ℝ V y (planeBasisVec j)) x (planeBasisVec i)) =
      fderiv ℝ (fun y ↦ fderiv ℝ η y (planeBasisVec j)) x (planeBasisVec i) -
        η x * (secondFundMatrix X x * shapeMatrix X x) i j := by
    have hV_fderiv : (fun y ↦ fderiv ℝ V y (planeBasisVec j)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ η y (planeBasisVec j) • unitNormal X y +
          η y • fderiv ℝ (unitNormal X) y (planeBasisVec j) := by
      have hη_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ η y :=
        (hη.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
      have hn_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (unitNormal X) y :=
        (hn_cd2.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
      filter_upwards [hη_ev, hn_ev] with y hηy hny
      have hfd := (hηy.hasFDerivAt.smul hny.hasFDerivAt).fderiv
      have hpi : (fun z ↦ η z • unitNormal X z) = η • unitNormal X := rfl
      have happ := congrArg (fun L : Plane2 →L[ℝ] Space3 ↦ L (planeBasisVec j)) hfd
      dsimp only [V]
      rw [hpi, happ]
      simp [add_comm]
    have hd_dη := differentiableAt_partial hη j
    have hn_diff1 : DifferentiableAt ℝ (unitNormal X) x := hn_cd2.differentiableAt (by norm_num)
    have hη_diff1 : DifferentiableAt ℝ η x := hη.differentiableAt (by norm_num)
    have hd_dn := differentiableAt_partial hn_cd2 j
    have hfd_sum := ((hd_dη.hasFDerivAt.smul hn_diff1.hasFDerivAt).add
      (hη_diff1.hasFDerivAt.smul hd_dn.hasFDerivAt)).fderiv
    have hsum_pi : (fun y ↦ fderiv ℝ η y (planeBasisVec j) • unitNormal X y +
        η y • fderiv ℝ (unitNormal X) y (planeBasisVec j)) =
        (fun y ↦ fderiv ℝ η y (planeBasisVec j)) • unitNormal X +
          η • fun y ↦ fderiv ℝ (unitNormal X) y (planeBasisVec j) := rfl
    rw [hV_fderiv.fderiv_eq, hsum_pi, hfd_sum]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
      real_inner_smul_right]
    have hi0 := fderiv_unitNormal_inner_self hX2 hx i
    have hj0 := fderiv_unitNormal_inner_self hX2 hx j
    have hci := real_inner_comm (unitNormal X x) (fderiv ℝ (unitNormal X) x (planeBasisVec i))
    have hcj := real_inner_comm (unitNormal X x) (fderiv ℝ (unitNormal X) x (planeBasisVec j))
    rw [unitNormal_inner_self hx, ← hci, ← hcj, hi0, hj0]
    simp only [mul_one, mul_zero, zero_add, add_zero]
    have hndn : inner ℝ (unitNormal X x)
        (fderiv ℝ (fun y ↦ fderiv ℝ (unitNormal X) y (planeBasisVec j)) x (planeBasisVec i)) =
        -(secondFundMatrix X x * shapeMatrix X x) i j := by
      have hx_ev :=
        ((contDiffAt_areaDensity (n := 0) (hX2.of_le (by norm_num)) hx).continuousAt).eventually_ne
          hx
      have hX_ev := hX2.eventually (by norm_num)
      have hline_tend : Tendsto (fun s : ℝ ↦ x + s • planeBasisVec i) (𝓝 0) (𝓝 x) := by
        have hc : ContinuousAt (fun s : ℝ ↦ x + s • planeBasisVec i) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        simpa using hc.tendsto
      have hconst : (fun s : ℝ ↦ inner ℝ (unitNormal X (x + s • planeBasisVec i))
          (fderiv ℝ (unitNormal X) (x + s • planeBasisVec i) (planeBasisVec j))) =ᶠ[𝓝 (0 : ℝ)]
          fun _ ↦ inner ℝ (unitNormal X x) (fderiv ℝ (unitNormal X) x (planeBasisVec j)) := by
        filter_upwards [hline_tend.eventually hx_ev, hline_tend.eventually hX_ev] with s hsy hXy
        have h1 := real_inner_comm (unitNormal X (x + s • planeBasisVec i))
          (fderiv ℝ (unitNormal X) (x + s • planeBasisVec i) (planeBasisVec j))
        have h2 := real_inner_comm (unitNormal X x) (fderiv ℝ (unitNormal X) x (planeBasisVec j))
        rw [← h1, fderiv_unitNormal_inner_self hXy hsy j, ← h2,
          fderiv_unitNormal_inner_self hX2 hx j]
      have hsum := hasDerivAt_inner_line_zero hn_diff1 hd_dn hconst
      have hinner_dn : inner ℝ (fderiv ℝ (unitNormal X) x (planeBasisVec i))
          (fderiv ℝ (unitNormal X) x (planeBasisVec j)) =
          (secondFundMatrix X x * shapeMatrix X x) i j := by
        rw [partial_unitNormal_eq hX2 hx i, inner_neg_left, sum_inner]
        have hk : ∀ k : Fin 2,
            inner ℝ (fderiv ℝ X x (planeBasisVec k))
              (fderiv ℝ (unitNormal X) x (planeBasisVec j)) =
              -secondFundMatrix X x j k := fun k ↦ by
          have hc := real_inner_comm (fderiv ℝ X x (planeBasisVec k))
            (fderiv ℝ (unitNormal X) x (planeBasisVec j))
          rw [← hc, fderiv_unitNormal_inner_partial hX2 hx j k]
        simp only [real_inner_smul_left, hk, shapeMatrix_def, Matrix.mul_apply,
          Fin.sum_univ_two]
        have hsym01 : secondFundMatrix X x 1 0 = secondFundMatrix X x 0 1 := by
          simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
            (secondFundMatrix_symm hX2).eq
        have hinv01 : (immersionMetric X x)⁻¹ 1 0 = (immersionMetric X x)⁻¹ 0 1 := by
          simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
            (immersionMetric_symm X x).inv.eq
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, hsym01, hinv01] <;> ring
      linarith
    rw [hndn]
    ring
  rw [h_nV, covariantHessian_def]
  simp only [inner_neg_left, sum_inner, real_inner_smul_left, christoffelSymbol_def,
    Finset.sum_mul]
  have hsum_eq :
      ∑ k : Fin 2, ∑ l : Fin 2,
        (immersionMetric X x)⁻¹ k l * fderiv ℝ η x (planeBasisVec l) *
          inner ℝ (fderiv ℝ X x (planeBasisVec k))
            (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i)) =
      ∑ l : Fin 2, ∑ k : Fin 2,
        (immersionMetric X x)⁻¹ l k *
          inner ℝ (fderiv ℝ X x (planeBasisVec k))
            (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec j)) x (planeBasisVec i)) *
          fderiv ℝ η x (planeBasisVec l) := by
    have hinv_sym : ((immersionMetric X x)⁻¹).IsSymm := (immersionMetric_symm X x).inv
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hkl := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M k l) hinv_sym.eq
    change (immersionMetric X x)⁻¹ l k = (immersionMetric X x)⁻¹ k l at hkl
    rw [hkl]
    ring
  rw [hsum_eq]
  ring

/-- Coordinate identity between the divergence-form Laplace--Beltrami operator and the trace of the
covariant Hessian: `Δ_g η = g^{ij} ∇_i ∇_j η`. -/
theorem immersionLaplaceBeltrami_eq_trace_covariantHessian {X : Plane2 → Space3} {η : Plane2 → ℝ}
    {x : Plane2} (hX : ContDiffAt ℝ 2 X x) (hη : ContDiffAt ℝ 2 η x)
    (hx : areaDensity X x ≠ 0) :
    immersionLaplaceBeltrami X η x =
      ∑ i : Fin 2, ∑ j : Fin 2, (immersionMetric X x)⁻¹ i j * covariantHessian X η x i j := by
  have hdet0 : (immersionMetric X x).det ≠ 0 := ((det_immersionMetric_pos_iff X x).mpr hx).ne'
  have hfX := contDiffAt_one_fderiv hX
  have hfη := contDiffAt_one_fderiv hη
  have hρ_cd : ContDiffAt ℝ 1 (areaDensity X) x := contDiffAt_areaDensity hX hx
  have hg_cd : ∀ a b : Fin 2, ContDiffAt ℝ 1 (fun y ↦ immersionMetric X y a b) x := fun a b ↦ by
    have hmi : (fun y ↦ immersionMetric X y a b) =
        fun y ↦ inner ℝ (fderiv ℝ X y (planeBasisVec a)) (fderiv ℝ X y (planeBasisVec b)) :=
      funext fun y ↦ immersionMetric_apply X y a b
    rw [hmi]
    exact (hfX.clm_apply contDiffAt_const).inner ℝ (hfX.clm_apply contDiffAt_const)
  have hg_line : ∀ i a b : Fin 2,
      HasDerivAt (fun s : ℝ ↦ immersionMetric X (x + s • planeBasisVec i) a b)
        (inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec a)) x (planeBasisVec i))
            (fderiv ℝ X x (planeBasisVec b)) +
          inner ℝ (fderiv ℝ X x (planeBasisVec a))
            (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec b)) x (planeBasisVec i))) 0 := by
    intro i a b
    have hda := differentiableAt_partial hX a
    have hdb := differentiableAt_partial hX b
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • planeBasisVec i) (planeBasisVec i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (planeBasisVec i)).const_add x
    have hda' : HasFDerivAt (fun y ↦ fderiv ℝ X y (planeBasisVec a))
        (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec a)) x) (x + (0 : ℝ) • planeBasisVec i) := by
      simpa using hda.hasFDerivAt
    have hdb' : HasFDerivAt (fun y ↦ fderiv ℝ X y (planeBasisVec b))
        (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec b)) x) (x + (0 : ℝ) • planeBasisVec i) := by
      simpa using hdb.hasFDerivAt
    have h1 := (hda'.comp_hasDerivAt 0 hline).inner ℝ (hdb'.comp_hasDerivAt 0 hline)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [immersionMetric_apply]
    · simp only [Function.comp_apply, zero_smul, add_zero]
      rw [real_inner_comm (fderiv ℝ X x (planeBasisVec b))]
      ring
  have hρ_line : ∀ i : Fin 2,
      HasDerivAt (fun s : ℝ ↦ areaDensity X (x + s • planeBasisVec i))
        (areaDensity X x * ∑ a : Fin 2, ∑ b : Fin 2, (immersionMetric X x)⁻¹ a b *
          inner ℝ (fderiv ℝ X x (planeBasisVec a))
            (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec b)) x (planeBasisVec i))) 0 := by
    intro i
    let G' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦
      inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec a)) x (planeBasisVec i))
          (fderiv ℝ X x (planeBasisVec b)) +
        inner ℝ (fderiv ℝ X x (planeBasisVec a))
          (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec b)) x (planeBasisVec i))
    have hdet_line := hasDerivAt_matrix_fin_two_det
      (A := fun s : ℝ ↦ immersionMetric X (x + s • planeBasisVec i)) (A' := G') (t₀ := 0)
      (fun a b ↦ hg_line i a b)
    have hfun : (fun s : ℝ ↦ areaDensity X (x + s • planeBasisVec i)) =
        fun s : ℝ ↦ Real.sqrt (immersionMetric X (x + s • planeBasisVec i)).det :=
      funext fun s ↦ areaDensity_eq_sqrt_det _ _
    rw [hfun]
    have hpos : (immersionMetric X (x + (0 : ℝ) • planeBasisVec i)).det > 0 := by
      simpa using (det_immersionMetric_pos_iff X x).mpr hx
    refine (hdet_line.sqrt hpos.ne').congr_deriv ?_
    simp only [zero_smul, add_zero]
    have htr :=
      matrix_fin_two_det_deriv_eq_det_mul_trace (A := immersionMetric X x) (A' := G') hdet0
    have htr_val : (immersionMetric X x).det * Matrix.trace ((immersionMetric X x)⁻¹ * G') =
        (immersionMetric X x).det * (2 * ∑ a : Fin 2, ∑ b : Fin 2, (immersionMetric X x)⁻¹ a b *
          inner ℝ (fderiv ℝ X x (planeBasisVec a))
            (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec b)) x (planeBasisVec i))) := by
      congr 1
      rw [Matrix.trace_fin_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, G', Matrix.of_apply]
      have hinv_sym := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
        (immersionMetric_symm X x).inv.eq
      change (immersionMetric X x)⁻¹ 1 0 = (immersionMetric X x)⁻¹ 0 1 at hinv_sym
      simp only [real_inner_comm (fderiv ℝ (fun y ↦ fderiv ℝ X y _) x _)]
      rw [hinv_sym]
      ring
    rw [htr, htr_val, ← areaDensity_eq_sqrt_det X x, ← areaDensity_sq_eq_det X x]
    field_simp [hx]
  have hginv_line : ∀ i a b : Fin 2,
      HasDerivAt (fun s : ℝ ↦ (immersionMetric X (x + s • planeBasisVec i))⁻¹ a b)
        (-∑ c : Fin 2, ∑ d : Fin 2, (immersionMetric X x)⁻¹ a c *
          (inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec c)) x (planeBasisVec i))
              (fderiv ℝ X x (planeBasisVec d)) +
            inner ℝ (fderiv ℝ X x (planeBasisVec c))
              (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec d)) x (planeBasisVec i))) *
            (immersionMetric X x)⁻¹ d b) 0 := by
    intro i a b
    let G' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun c d ↦
      inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec c)) x (planeBasisVec i))
          (fderiv ℝ X x (planeBasisVec d)) +
        inner ℝ (fderiv ℝ X x (planeBasisVec c))
          (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec d)) x (planeBasisVec i))
    have hinv := hasDerivAt_matrix_fin_two_inv
      (A := fun s : ℝ ↦ immersionMetric X (x + s • planeBasisVec i)) (A' := G')
      (t₀ := 0) (fun c d ↦ hg_line i c d) (by simpa using hdet0) a b
    refine hinv.congr_deriv ?_
    simp only [zero_smul, add_zero, Matrix.mul_apply, Fin.sum_univ_two, G', Matrix.of_apply]
    ring
  have hterm : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ areaDensity X y *
          ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ η y (planeBasisVec j)) x
        (planeBasisVec i) =
      areaDensity X x *
        ((∑ a : Fin 2, ∑ b : Fin 2, (immersionMetric X x)⁻¹ a b *
          inner ℝ (fderiv ℝ X x (planeBasisVec a))
            (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec b)) x (planeBasisVec i))) *
          (∑ j : Fin 2, (immersionMetric X x)⁻¹ i j * fderiv ℝ η x (planeBasisVec j)) +
        ∑ j : Fin 2, (-∑ c : Fin 2, ∑ d : Fin 2, (immersionMetric X x)⁻¹ i c *
          (inner ℝ (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec c)) x (planeBasisVec i))
              (fderiv ℝ X x (planeBasisVec d)) +
            inner ℝ (fderiv ℝ X x (planeBasisVec c))
              (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec d)) x (planeBasisVec i))) *
            (immersionMetric X x)⁻¹ d j) * fderiv ℝ η x (planeBasisVec j) +
        ∑ j : Fin 2, (immersionMetric X x)⁻¹ i j *
          fderiv ℝ (fun y ↦ fderiv ℝ η y (planeBasisVec j)) x (planeBasisVec i)) := by
    intro i
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • planeBasisVec i) (planeBasisVec i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (planeBasisVec i)).const_add x
    have hdη_line : ∀ j : Fin 2,
        HasDerivAt (fun s : ℝ ↦ fderiv ℝ η (x + s • planeBasisVec i) (planeBasisVec j))
          (fderiv ℝ (fun y ↦ fderiv ℝ η y (planeBasisVec j)) x (planeBasisVec i)) 0 := by
      intro j
      have hd := differentiableAt_partial hη j
      have hd' : HasFDerivAt (fun y ↦ fderiv ℝ η y (planeBasisVec j))
          (fderiv ℝ (fun y ↦ fderiv ℝ η y (planeBasisVec j)) x)
          (x + (0 : ℝ) • planeBasisVec i) := by
        simpa using hd.hasFDerivAt
      exact hd'.comp_hasDerivAt 0 hline
    have hsum_line := HasDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦
      (hginv_line i i j).mul (hdη_line j)
    have hprod := (hρ_line i).mul hsum_line
    have hd_all : DifferentiableAt ℝ (fun y ↦ areaDensity X y *
        ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ η y (planeBasisVec j)) x := by
      have hg_inv_diff :
          ∀ a b : Fin 2, DifferentiableAt ℝ (fun y ↦ (immersionMetric X y)⁻¹ a b) x := by
        intro a b
        have hdet_diff : DifferentiableAt ℝ (fun y ↦ (immersionMetric X y).det) x := by
          have hd : (fun y ↦ (immersionMetric X y).det) =
              fun y ↦ immersionMetric X y 0 0 * immersionMetric X y 1 1 -
                immersionMetric X y 0 1 * immersionMetric X y 1 0 :=
            funext fun y ↦ Matrix.det_fin_two (immersionMetric X y)
          rw [hd]
          exact (((hg_cd 0 0).differentiableAt one_ne_zero).mul
            ((hg_cd 1 1).differentiableAt one_ne_zero)).sub
            (((hg_cd 0 1).differentiableAt one_ne_zero).mul
              ((hg_cd 1 0).differentiableAt one_ne_zero))
        have hdet_ev : ∀ᶠ y in 𝓝 x, (immersionMetric X y).det ≠ 0 :=
          hdet_diff.continuousAt.eventually_ne hdet0
        have hev : (fun y ↦ (immersionMetric X y)⁻¹ a b) =ᶠ[𝓝 x]
            fun y ↦ (immersionMetric X y).det⁻¹ *
              (!![immersionMetric X y 1 1, -immersionMetric X y 0 1;
                -immersionMetric X y 1 0, immersionMetric X y 0 0] a b) := by
          filter_upwards [hdet_ev] with y _
          rw [matrix_fin_two_inv_entry (immersionMetric X y), Matrix.smul_apply, smul_eq_mul]
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        refine (hdet_diff.inv hdet0).mul ?_
        fin_cases a <;> fin_cases b
        · exact (hg_cd 1 1).differentiableAt one_ne_zero
        · exact ((hg_cd 0 1).differentiableAt one_ne_zero).neg
        · exact ((hg_cd 1 0).differentiableAt one_ne_zero).neg
        · exact (hg_cd 0 0).differentiableAt one_ne_zero
      have hsum_diff : DifferentiableAt ℝ
          (fun y ↦ ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ η y (planeBasisVec j))
          x := by
        have h01 : (fun y ↦ ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
            fderiv ℝ η y (planeBasisVec j)) =
            ((fun y ↦ (immersionMetric X y)⁻¹ i 0) * (fun y ↦ fderiv ℝ η y (planeBasisVec 0))) +
            ((fun y ↦ (immersionMetric X y)⁻¹ i 1) * (fun y ↦ fderiv ℝ η y (planeBasisVec 1))) := by
          ext y; simp [Fin.sum_univ_two]
        rw [h01]
        exact ((hg_inv_diff i 0).mul (differentiableAt_partial hη 0)).add
          ((hg_inv_diff i 1).mul (differentiableAt_partial hη 1))
      exact (hρ_cd.differentiableAt one_ne_zero).mul hsum_diff
    have hcomp_deriv :
        HasDerivAt
          (fun s : ℝ ↦ areaDensity X (x + s • planeBasisVec i) *
            ∑ j : Fin 2, (immersionMetric X (x + s • planeBasisVec i))⁻¹ i j *
              fderiv ℝ η (x + s • planeBasisVec i) (planeBasisVec j))
          (fderiv ℝ (fun y ↦ areaDensity X y *
            ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ η y (planeBasisVec j))
            x (planeBasisVec i)) 0 := by
      have hd_all' : HasFDerivAt (fun y ↦ areaDensity X y *
            ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ η y (planeBasisVec j))
          (fderiv ℝ (fun y ↦ areaDensity X y *
            ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ η y (planeBasisVec j)) x)
          (x + (0 : ℝ) • planeBasisVec i) := by
        simpa using hd_all.hasFDerivAt
      exact hd_all'.comp_hasDerivAt 0 hline
    have heq := hcomp_deriv.unique hprod
    simp only [Finset.sum_apply, Pi.mul_apply, zero_smul, add_zero] at heq
    rw [heq]
    simp only [Fin.sum_univ_two]
    ring
  rw [immersionLaplaceBeltrami_def]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  simp only [covariantHessian_def, christoffelSymbol_def, mul_sub, Finset.sum_sub_distrib]
  have hsym_X : fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec 1)) x (planeBasisVec 0) =
      fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec 0)) x (planeBasisVec 1) :=
    fderiv_apply_symm hX (planeBasisVec 0) (planeBasisVec 1)
  have hinv_sym := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
    (immersionMetric_symm X x).inv.eq
  change (immersionMetric X x)⁻¹ 1 0 = (immersionMetric X x)⁻¹ 0 1 at hinv_sym
  simp only [Finset.sum_add_distrib, Fin.sum_univ_two, real_inner_comm (fderiv ℝ X x _)]
  simp only [hsym_X, hinv_sym]
  ring

/-- First variation of `2H` along normal variation (`\eqref{eq:Hvar}` right):
`δ(2H) = Δ_g η + |A|² η`. -/
theorem hasDerivAt_twoMeanCurvature_normalVariation {X : Plane2 → Space3} {η : Plane2 → ℝ}
    {x : Plane2} (hX : ContDiffAt ℝ 3 X x) (hη : ContDiffAt ℝ 2 η x)
    (hx : areaDensity X x ≠ 0) :
    HasDerivAt (fun t ↦ twoMeanCurvature (normalVariation X η t) x)
      (immersionLaplaceBeltrami X η x + secondFundNormSq X x * η x) 0 := by
  have hX2 : ContDiffAt ℝ 2 X x := contDiffAt_two_of_three hX
  have hη1 : DifferentiableAt ℝ η x := hη.differentiableAt (by norm_num)
  have hginv := hasDerivAt_immersionMetricInv_normalVariation hX2 hη1 hx
  have hh := hasDerivAt_secondFundMatrix_normalVariation hX hη hx
  have hfun : (fun t ↦ twoMeanCurvature (normalVariation X η t) x) =
      fun t ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        (immersionMetric (normalVariation X η t) x)⁻¹ i j *
          secondFundMatrix (normalVariation X η t) x j i := by
    ext t
    simp only [twoMeanCurvature_def, shapeMatrix_def, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
  rw [hfun]
  have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦
    HasDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ (hginv i j).mul (hh j i)
  refine hsum.congr_deriv ?_
  simp only [normalVariation_zero]
  rw [immersionLaplaceBeltrami_eq_trace_covariantHessian hX2 hη hx, secondFundNormSq_def]
  have hsym_h := secondFundMatrix_symm hX2
  have hinv_sym := (immersionMetric_symm X x).inv
  simp only [shapeMatrix_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_assoc]
  have hcov_sym : covariantHessian X η x 0 1 = covariantHessian X η x 1 0 := by
    simp only [covariantHessian_def, christoffelSymbol_def]
    rw [fderiv_apply_symm hη (planeBasisVec 0) (planeBasisVec 1),
      fderiv_apply_symm hX2 (planeBasisVec 0) (planeBasisVec 1)]
  have hh01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hsym_h.eq
  have hg01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hinv_sym.eq
  change secondFundMatrix X x 1 0 = secondFundMatrix X x 0 1 at hh01
  change (immersionMetric X x)⁻¹ 1 0 = (immersionMetric X x)⁻¹ 0 1 at hg01
  simp only [Fin.sum_univ_two, hcov_sym, hh01, hg01]
  ring

end Papers.arxiv_2609_28278
