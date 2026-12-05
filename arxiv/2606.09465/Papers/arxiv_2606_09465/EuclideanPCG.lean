module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Püschel, "Metric-Free Riemannian
   Optimization", arXiv:2606.09465v2, https://arxiv.org/abs/2606.09465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Euclidean Preconditioned Conjugate Gradient via Metric Change

Formalization of Section 3 of Jonas Püschel, *Metric-Free Riemannian Optimization*
(`arXiv:2606.09465v2`), establishing the equivalence between conjugate gradient in an `M`-induced
inner product and classical preconditioned conjugate gradient (PCG) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_09465.energy`, `Papers.arxiv_2606_09465.mInner`,
  `Papers.arxiv_2606_09465.eucResidual`, `Papers.arxiv_2606_09465.mGradient`: quadratic
  energy functional, `M`-induced inner product, Euclidean residual, and `M`-gradient.
* `Papers.arxiv_2606_09465.hasFDerivAt_energy`,
  `Papers.arxiv_2606_09465.fderiv_energy_eq_mInner`,
  `Papers.arxiv_2606_09465.inner_eucResidual_eq_mInner_mGradient`,
  `Papers.arxiv_2606_09465.eq_mGradient_iff`: Fréchet derivative of `energy`, `M`-gradient
  representation, metric-change pairing identity, and uniqueness.
* `Papers.arxiv_2606_09465.hasFDerivAt_fderiv_energy`,
  `Papers.arxiv_2606_09465.fderiv_fderiv_energy_eq_mInner`,
  `Papers.arxiv_2606_09465.eq_mHessian_iff`: second Fréchet derivative and `M`-Hessian `M⁻¹ * A`.
* `Papers.arxiv_2606_09465.mCGIter_eq_pcgIter`,
  `Papers.arxiv_2606_09465.mCGIterStd_eq_pcgIterStd`,
  `Papers.arxiv_2606_09465.pcgIterStd_first_conjugate`: full iterate equivalence between
  `⟨·,·⟩_M`-CG and classical PCG, plus one-step `A`-conjugacy under Fletcher–Reeves.

## Source correspondence

Source: `arXiv:2606.09465v2`, Section 3.
* Quadratic energy (Equation (11)) and inner product (Equation (12)): `energy`, `mInner`.
* Lemma 3.1 and Equation (13): `hasFDerivAt_energy`, `fderiv_energy_eq_mInner`,
  `fderiv_energy_eq_mInner_left`, `inner_eucResidual_eq_mInner_mGradient`, `eq_mGradient_iff`.
* Lemma 3.2: `hasFDerivAt_fderiv_energy`, `fderiv_fderiv_energy_eq_mInner`,
  `mInner_mHessian_selfAdjoint`, `eq_mHessian_iff`, `matrix_eq_mHessian_iff`.
* Algorithms 1 and 2: `CGState`, `cgInit`, `mStepSize`, `pcgStepSize`,
  `mInner_stepSize_eq_pcg_stepSize`, `mCGIter`, `pcgIter`, `mCGIterStd`, `pcgIterStd`,
  `mCGIter_eq_pcgIter`, `mCGIterStd_eq_pcgIterStd`. Line 9 of Algorithms 1 and 2 prints an
  inverted Fletcher–Reeves ratio
  `β_k = ⟨g_k, g_k⟩_M / ⟨g_{k+1}, g_{k+1}⟩_M = (r_k^T g_k) / (r_{k+1}^T g_{k+1})`. Both printed
  algorithms remain equivalent (`mCGIter_eq_pcgIter`), while `printed_cg_ratio_not_conjugate`
  shows on an explicit `Fin 2` positive definite system that the inverted ratio violates
  `A`-conjugacy (`⟨d₁, A d₀⟩ = 6545 / 36 ≠ 0`); using the standard Fletcher–Reeves ratio
  (`mCGIterStd`, `pcgIterStd`) preserves iterate equivalence (`mCGIterStd_eq_pcgIterStd`) and
  restores `A`-conjugacy and exact convergence (`pcgIterStd_first_conjugate`,
  `std_fr_cg_conjugate_and_converges`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_09465

open Matrix
open scoped RealInnerProductSpace

section Setup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic energy functional $\mathcal{E}(x) = \frac{1}{2} x^T A x - x^T b$ on
`EuclideanSpace ℝ ι`. -/
def energy (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫ - ⟪x, b⟫

/-- Definitional expansion of `energy`. -/
theorem energy_def (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    energy A b = fun x ↦ (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫ - ⟪x, b⟫ := by
  rfl

/-- Evaluation of `energy` at a point `x`. -/
@[simp, grind =]
theorem energy_apply (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    energy A b x = (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫ - ⟪x, b⟫ := by
  rfl

/-- The `M`-induced bilinear form $\langle v, w \rangle_M = v^T M w$ on
`EuclideanSpace ℝ ι`. -/
def mInner (M : Matrix ι ι ℝ) (v w : EuclideanSpace ℝ ι) : ℝ :=
  ⟪v, M.toEuclideanLin w⟫

/-- Definitional expansion of `mInner`. -/
theorem mInner_def (M : Matrix ι ι ℝ) :
    mInner M = fun v w ↦ ⟪v, M.toEuclideanLin w⟫ := by
  rfl

/-- Evaluation of `mInner` on two vectors. -/
@[simp, grind =]
theorem mInner_apply (M : Matrix ι ι ℝ) (v w : EuclideanSpace ℝ ι) :
    mInner M v w = ⟪v, M.toEuclideanLin w⟫ := by
  rfl

/-- Left additivity of `mInner`. -/
theorem mInner_add_left (M : Matrix ι ι ℝ) (u v w : EuclideanSpace ℝ ι) :
    mInner M (u + v) w = mInner M u w + mInner M v w := by
  simp [inner_add_left]

/-- Right additivity of `mInner`. -/
theorem mInner_add_right (M : Matrix ι ι ℝ) (u v w : EuclideanSpace ℝ ι) :
    mInner M u (v + w) = mInner M u v + mInner M u w := by
  simp [map_add, inner_add_right]

/-- Left homogeneity of `mInner`. -/
theorem mInner_smul_left (M : Matrix ι ι ℝ) (c : ℝ) (v w : EuclideanSpace ℝ ι) :
    mInner M (c • v) w = c * mInner M v w := by
  simp [inner_smul_left]

/-- Right homogeneity of `mInner`. -/
theorem mInner_smul_right (M : Matrix ι ι ℝ) (c : ℝ) (v w : EuclideanSpace ℝ ι) :
    mInner M v (c • w) = c * mInner M v w := by
  simp [map_smul, inner_smul_right]

/-- Symmetry of `mInner` when `M` is symmetric. -/
theorem mInner_symm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (v w : EuclideanSpace ℝ ι) :
    mInner M v w = mInner M w v := by
  have hsym : M.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hM)
  rw [mInner_apply, mInner_apply, real_inner_comm]
  exact hsym w v

/-- Nonnegativity of `mInner` when `M` is positive semidefinite. -/
theorem mInner_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ mInner M v v := by
  rw [mInner_apply]
  change 0 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫
  rw [Matrix.inner_toEuclideanCLM]
  simpa using hM.re_dotProduct_nonneg v.ofLp

/-- Strict positivity of `mInner M v v` for `v ≠ 0` when `M` is positive definite. -/
theorem mInner_pos {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < mInner M v v := by
  have hof : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective _ (by simpa using h))
  rw [mInner_apply]
  change 0 < ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫
  rw [Matrix.inner_toEuclideanCLM]
  simpa using hM.re_dotProduct_pos hof

/-- Definiteness of `mInner` when `M` is positive definite. -/
theorem mInner_self_eq_zero_iff {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : EuclideanSpace ℝ ι} :
    mInner M v v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv
  exact (mInner_pos hM hv).ne' h

/-- Nondegeneracy of `mInner` when `M` is positive definite. -/
theorem eq_of_forall_mInner_eq {M : Matrix ι ι ℝ} (hM : M.PosDef) {u v : EuclideanSpace ℝ ι}
    (h : ∀ w, mInner M u w = mInner M v w) : u = v := by
  have hsub : mInner M (u - v) (u - v) = 0 := by
    rw [mInner_apply, inner_sub_left, sub_eq_zero]
    exact h (u - v)
  exact sub_eq_zero.mp ((mInner_self_eq_zero_iff hM).mp hsub)

/-- Euclidean residual (Euclidean gradient of `energy A b`) $r = A x - b$. -/
def eucResidual (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  A.toEuclideanLin x - b

/-- Definitional expansion of `eucResidual`. -/
theorem eucResidual_def (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    eucResidual A b = fun x ↦ A.toEuclideanLin x - b := by
  rfl

/-- Evaluation of `eucResidual` at `x`. -/
@[simp, grind =]
theorem eucResidual_apply (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    eucResidual A b x = A.toEuclideanLin x - b := by
  rfl

/-- The `M`-gradient $\nabla_M \mathcal{E}(x) = M^{-1}(Ax - b)$. -/
def mGradient (M A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  M⁻¹.toEuclideanLin (A.toEuclideanLin x - b)

/-- Definitional expansion of `mGradient`. -/
theorem mGradient_def (M A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    mGradient M A b = fun x ↦ M⁻¹.toEuclideanLin (A.toEuclideanLin x - b) := by
  rfl

/-- Evaluation of `mGradient` at `x`. -/
@[simp, grind =]
theorem mGradient_apply (M A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    mGradient M A b x = M⁻¹.toEuclideanLin (A.toEuclideanLin x - b) := by
  rfl

end Setup

section Calculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma m_mul_inv_toEuclideanLin {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (v : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  let _ := hM.isUnit.invertible
  change (M.toEuclideanLin ∘ₗ M⁻¹.toEuclideanLin) v = v
  rw [← Matrix.toLpLin_mul_same 2 M M⁻¹, Matrix.mul_inv_of_invertible M, Matrix.toLpLin_one,
    LinearMap.id_apply]

private lemma m_mul_inv_mul_toEuclideanLin {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    M.toEuclideanLin ((M⁻¹ * A).toEuclideanLin v) = A.toEuclideanLin v := by
  let _ := hM.isUnit.invertible
  change (M.toEuclideanLin ∘ₗ (M⁻¹ * A).toEuclideanLin) v = A.toEuclideanLin v
  rw [← Matrix.toLpLin_mul_same 2 M (M⁻¹ * A), ← Matrix.mul_assoc,
    Matrix.mul_inv_of_invertible M, Matrix.one_mul]

/-- Continuous linear map $v \mapsto \langle A v, \cdot \rangle$ representing the second
Fréchet derivative of `energy A b`. -/
def eucHessianDualCLM (A : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  { toLinearMap :=
      { toFun := fun v ↦ innerSL ℝ (A.toEuclideanLin v)
        map_add' := fun u v ↦ by ext w; simp
        map_smul' := fun c v ↦ by ext w; simp }
    cont := (innerSL ℝ).continuous.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous }

/-- Evaluation of `eucHessianDualCLM A` on `(v, w)`. -/
@[simp, grind =]
theorem eucHessianDualCLM_apply (A : Matrix ι ι ℝ) (v w : EuclideanSpace ℝ ι) :
    eucHessianDualCLM A v w = ⟪A.toEuclideanLin v, w⟫ := by
  rfl

/-- For symmetric `A`, the Fréchet derivative of `energy A b` at `x` is
`innerSL ℝ (eucResidual A b x)`. -/
theorem hasFDerivAt_energy {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ ι) :
    HasFDerivAt (energy A b) (innerSL ℝ (eucResidual A b x)) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hSym : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  have hQuad : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y, A.toEuclideanLin y⟫)
      ((fderivInnerCLM ℝ (x, A.toEuclideanLin x)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod L)) x :=
    (hasFDerivAt_id x).inner ℝ L.hasFDerivAt
  have hLinEq : (fun y : EuclideanSpace ℝ ι ↦ ⟪y, b⟫) = ⇑(innerSL ℝ b) :=
    funext fun y ↦ real_inner_comm b y
  have hLin : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y, b⟫) (innerSL ℝ b) x := by
    rw [hLinEq]
    exact (innerSL ℝ b).hasFDerivAt
  have hDiff := (hQuad.const_mul (1 / 2 : ℝ)).sub hLin
  have hDerivEq : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, A.toEuclideanLin x)).comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod L)) - innerSL ℝ b =
      innerSL ℝ (eucResidual A b x) := by
    ext v
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply,
      smul_eq_mul, innerSL_apply_apply, eucResidual_apply, inner_sub_left]
    change (1 / 2 : ℝ) * (⟪x, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin x⟫) - ⟪b, v⟫ =
      ⟪A.toEuclideanLin x, v⟫ - ⟪b, v⟫
    rw [← hSym x v, real_inner_comm v (A.toEuclideanLin x)]
    ring
  rw [hDerivEq] at hDiff
  exact hDiff

/-- Differentiability of `energy A b` at every point when `A` is symmetric. -/
theorem differentiableAt_energy {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ ι) :
    DifferentiableAt ℝ (energy A b) x :=
  (hasFDerivAt_energy hA b x).differentiableAt

/-- Global differentiability of `energy A b` when `A` is symmetric. -/
theorem differentiable_energy {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ ι) :
    Differentiable ℝ (energy A b) :=
  fun x ↦ differentiableAt_energy hA b x

/-- Exact formula for `fderiv ℝ (energy A b) x`. -/
theorem fderiv_energy {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ ι) :
    fderiv ℝ (energy A b) x = innerSL ℝ (eucResidual A b x) :=
  (hasFDerivAt_energy hA b x).fderiv

/-- Directional derivative $\mathrm{D}\mathcal{E}(x)[v] = \langle A x - b, v \rangle$. -/
theorem fderiv_energy_apply {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (energy A b) x v = ⟪eucResidual A b x, v⟫ := by
  rw [fderiv_energy hA b x, innerSL_apply_apply]

/-- Euclidean gradient witness `HasGradientAt (energy A b) (eucResidual A b x) x`. -/
theorem hasGradientAt_energy {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ ι) :
    HasGradientAt (energy A b) (eucResidual A b x) x := by
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (eucResidual A b x) =
      innerSL ℝ (eucResidual A b x) := by
    ext w
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  exact hasFDerivAt_energy hA b x

/-- Euclidean gradient `gradient (energy A b) x = eucResidual A b x`. -/
theorem gradient_energy {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ ι) :
    gradient (energy A b) x = eucResidual A b x :=
  (hasGradientAt_energy hA b x).gradient

/-- Right `M`-gradient representation of the directional derivative: for symmetric `A` and positive
definite `M`, $\mathrm{D}\mathcal{E}(x)[v] = \langle v, \nabla_M \mathcal{E}(x) \rangle_M$. -/
theorem fderiv_energy_eq_mInner {A M : Matrix ι ι ℝ} (hA : A.IsSymm) (hM : M.PosDef)
    (b x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (energy A b) x v = mInner M v (mGradient M A b x) := by
  rw [fderiv_energy_apply hA b x v, real_inner_comm, mInner_apply, mGradient_apply,
    m_mul_inv_toEuclideanLin hM, eucResidual_apply]

/-- Left `M`-gradient representation of the directional derivative: for symmetric `A` and positive
definite `M`, $\mathrm{D}\mathcal{E}(x)[v] = \langle \nabla_M \mathcal{E}(x), v \rangle_M$. -/
theorem fderiv_energy_eq_mInner_left {A M : Matrix ι ι ℝ} (hA : A.IsSymm) (hM : M.PosDef)
    (b x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (energy A b) x v = mInner M (mGradient M A b x) v := by
  rw [fderiv_energy_eq_mInner hA hM b x v, mInner_symm hM.isHermitian.isSymm]

/-- Metric pairing identity between Euclidean residual and `M`-gradient:
$\langle r, v \rangle = \langle g, v \rangle_M$ for $r = A x - b$ and $g = M^{-1} r$. -/
theorem inner_eucResidual_eq_mInner_mGradient {A M : Matrix ι ι ℝ} (hM : M.PosDef)
    (b x v : EuclideanSpace ℝ ι) :
    ⟪eucResidual A b x, v⟫ = mInner M (mGradient M A b x) v := by
  rw [mInner_symm hM.isHermitian.isSymm, mInner_apply, mGradient_apply,
    m_mul_inv_toEuclideanLin hM, eucResidual_apply, real_inner_comm]

/-- Uniqueness characterization of the `M`-gradient $\nabla_M \mathcal{E}(x)$. -/
theorem eq_mGradient_iff {A M : Matrix ι ι ℝ} (hA : A.IsSymm) (hM : M.PosDef)
    (b x g : EuclideanSpace ℝ ι) :
    (∀ v, mInner M g v = fderiv ℝ (energy A b) x v) ↔ g = mGradient M A b x := by
  refine ⟨fun h ↦ eq_of_forall_mInner_eq hM fun v ↦ ?_, fun h v ↦ ?_⟩
  · rw [h v, fderiv_energy_eq_mInner_left hA hM b x v]
  · rw [h, fderiv_energy_eq_mInner_left hA hM b x v]

/-- Right-argument uniqueness characterization of the `M`-gradient $\nabla_M \mathcal{E}(x)$. -/
theorem eq_mGradient_iff_right {A M : Matrix ι ι ℝ} (hA : A.IsSymm) (hM : M.PosDef)
    (b x g : EuclideanSpace ℝ ι) :
    (∀ v, mInner M v g = fderiv ℝ (energy A b) x v) ↔ g = mGradient M A b x := by
  simp_rw [mInner_symm hM.isHermitian.isSymm _ g]
  exact eq_mGradient_iff hA hM b x g

/-- Second Fréchet derivative of `energy A b`: for symmetric `A`,
`HasFDerivAt (fderiv ℝ (energy A b)) (eucHessianDualCLM A) x`. -/
theorem hasFDerivAt_fderiv_energy {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fderiv ℝ (energy A b)) (eucHessianDualCLM A) x := by
  have hfun : fderiv ℝ (energy A b) = fun y ↦ eucHessianDualCLM A y - innerSL ℝ b := by
    ext y w
    rw [fderiv_energy_apply hA b y w]
    simp [eucResidual_apply, inner_sub_left]
  rw [hfun]
  exact (eucHessianDualCLM A).hasFDerivAt.sub_const (innerSL ℝ b)

/-- Second directional derivative $\mathrm{D}^2 \mathcal{E}(x)[v, w] = \langle v, A w \rangle$
for symmetric `A`. -/
theorem fderiv_fderiv_energy_apply {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b x v w : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (energy A b)) x v w = ⟪v, A.toEuclideanLin w⟫ := by
  have hSym : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  rw [(hasFDerivAt_fderiv_energy hA b x).fderiv, eucHessianDualCLM_apply, hSym v w]

/-- `M`-Hessian representation of the second directional derivative: for symmetric `A` and positive
definite `M`, $\mathrm{D}^2 \mathcal{E}(x)[v, w] = \langle v, M^{-1} A w \rangle_M$. -/
theorem fderiv_fderiv_energy_eq_mInner {A M : Matrix ι ι ℝ} (hA : A.IsSymm) (hM : M.PosDef)
    (b x v w : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (energy A b)) x v w = mInner M v ((M⁻¹ * A).toEuclideanLin w) := by
  rw [fderiv_fderiv_energy_apply hA b x v w, mInner_apply, m_mul_inv_mul_toEuclideanLin hM]

/-- `M⁻¹ * A` is symmetric with respect to `mInner M` whenever `A` is symmetric and `M` is
positive definite. -/
theorem mInner_mHessian_selfAdjoint {A M : Matrix ι ι ℝ} (hA : A.IsSymm) (hM : M.PosDef)
    (v w : EuclideanSpace ℝ ι) :
    mInner M ((M⁻¹ * A).toEuclideanLin v) w = mInner M v ((M⁻¹ * A).toEuclideanLin w) := by
  have hSym : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  rw [mInner_symm hM.isHermitian.isSymm ((M⁻¹ * A).toEuclideanLin v) w, mInner_apply,
    m_mul_inv_mul_toEuclideanLin hM, mInner_apply, m_mul_inv_mul_toEuclideanLin hM,
    ← hSym w v, real_inner_comm]

/-- Uniqueness characterization of the `M`-Hessian operator $\nabla_M^2 \mathcal{E}(x) = M^{-1} A$
among linear maps on `EuclideanSpace ℝ ι`. -/
theorem eq_mHessian_iff {A M : Matrix ι ι ℝ} (hA : A.IsSymm) (hM : M.PosDef)
    (b x : EuclideanSpace ℝ ι) (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :
    (∀ v w, mInner M v (H w) = fderiv ℝ (fderiv ℝ (energy A b)) x v w) ↔
      H = (M⁻¹ * A).toEuclideanLin := by
  refine ⟨fun h ↦ LinearMap.ext fun w ↦ eq_of_forall_mInner_eq hM fun v ↦ ?_, fun h v w ↦ ?_⟩
  · rw [mInner_symm hM.isHermitian.isSymm (H w) v, h v w,
      fderiv_fderiv_energy_eq_mInner hA hM b x v w,
      mInner_symm hM.isHermitian.isSymm v ((M⁻¹ * A).toEuclideanLin w)]
  · rw [h, fderiv_fderiv_energy_eq_mInner hA hM b x v w]

/-- Matrix uniqueness characterization of `M⁻¹ * A` as the `M`-Hessian of `energy A b`. -/
theorem matrix_eq_mHessian_iff {A M B : Matrix ι ι ℝ} (hA : A.IsSymm) (hM : M.PosDef)
    (b x : EuclideanSpace ℝ ι) :
    (∀ v w, mInner M v (B.toEuclideanLin w) = fderiv ℝ (fderiv ℝ (energy A b)) x v w) ↔
      B = M⁻¹ * A := by
  rw [eq_mHessian_iff hA hM b x B.toEuclideanLin]
  exact Matrix.toEuclideanLin.injective.eq_iff

end Calculus

section Algorithms

/-- State `(x, r, g, d)` of one iteration of Euclidean CG / PCG. -/
@[ext]
structure CGState (ι : Type*) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ ι
  /-- Current Euclidean residual `r_k = A x_k - b`. -/
  r : EuclideanSpace ℝ ι
  /-- Current `M`-gradient `g_k = M⁻¹ r_k`. -/
  g : EuclideanSpace ℝ ι
  /-- Current search direction `d_k`. -/
  d : EuclideanSpace ℝ ι

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Initial state `(x₀, A x₀ - b, M⁻¹ r₀, -g₀)` shared by `⟨·,·⟩_M`-CG and classical PCG. -/
def cgInit (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) : CGState ι where
  x := x₀
  r := A.toEuclideanLin x₀ - b
  g := M⁻¹.toEuclideanLin (A.toEuclideanLin x₀ - b)
  d := -(M⁻¹.toEuclideanLin (A.toEuclideanLin x₀ - b))

/-- Definitional expansion of `cgInit`. -/
theorem cgInit_def (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    cgInit A M b x₀ =
      { x := x₀
        r := A.toEuclideanLin x₀ - b
        g := M⁻¹.toEuclideanLin (A.toEuclideanLin x₀ - b)
        d := -(M⁻¹.toEuclideanLin (A.toEuclideanLin x₀ - b)) } := by
  rfl

/-- `x`-coordinate of `cgInit`. -/
@[simp, grind =]
theorem cgInit_x (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    (cgInit A M b x₀).x = x₀ := by
  rfl

/-- `r`-coordinate of `cgInit`. -/
@[simp, grind =]
theorem cgInit_r (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    (cgInit A M b x₀).r = A.toEuclideanLin x₀ - b := by
  rfl

/-- `g`-coordinate of `cgInit`. -/
@[simp, grind =]
theorem cgInit_g (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    (cgInit A M b x₀).g = M⁻¹.toEuclideanLin (A.toEuclideanLin x₀ - b) := by
  rfl

/-- `d`-coordinate of `cgInit`. -/
@[simp, grind =]
theorem cgInit_d (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    (cgInit A M b x₀).d = -(M⁻¹.toEuclideanLin (A.toEuclideanLin x₀ - b)) := by
  rfl

/-- Metric-induced `⟨·,·⟩_M`-CG Hessian step size
$\alpha = -\frac{\langle g, d \rangle_M}{\langle d, M^{-1} A d \rangle_M}$. -/
def mStepSize (A M : Matrix ι ι ℝ) (g d : EuclideanSpace ℝ ι) : ℝ :=
  -(mInner M g d) / mInner M d ((M⁻¹ * A).toEuclideanLin d)

/-- Definitional expansion of `mStepSize`. -/
theorem mStepSize_def (A M : Matrix ι ι ℝ) :
    mStepSize A M = fun g d ↦ -(mInner M g d) / mInner M d ((M⁻¹ * A).toEuclideanLin d) := by
  rfl

/-- Evaluation of `mStepSize`. -/
@[simp, grind =]
theorem mStepSize_apply (A M : Matrix ι ι ℝ) (g d : EuclideanSpace ℝ ι) :
    mStepSize A M g d = -(mInner M g d) / mInner M d ((M⁻¹ * A).toEuclideanLin d) := by
  rfl

/-- Classical PCG Euclidean step size $\alpha = -\frac{r^T d}{d^T A d}$. -/
def pcgStepSize (A : Matrix ι ι ℝ) (r d : EuclideanSpace ℝ ι) : ℝ :=
  -(⟪r, d⟫) / ⟪d, A.toEuclideanLin d⟫

/-- Definitional expansion of `pcgStepSize`. -/
theorem pcgStepSize_def (A : Matrix ι ι ℝ) :
    pcgStepSize A = fun r d ↦ -(⟪r, d⟫) / ⟪d, A.toEuclideanLin d⟫ := by
  rfl

/-- Evaluation of `pcgStepSize`. -/
@[simp, grind =]
theorem pcgStepSize_apply (A : Matrix ι ι ℝ) (r d : EuclideanSpace ℝ ι) :
    pcgStepSize A r d = -(⟪r, d⟫) / ⟪d, A.toEuclideanLin d⟫ := by
  rfl

/-- Step-size equivalence between `⟨·,·⟩_M`-CG (`mStepSize`) and classical PCG (`pcgStepSize`):
when `M` is positive definite and `g = M⁻¹ r`, `mStepSize A M g d = pcgStepSize A r d`. -/
theorem mInner_stepSize_eq_pcg_stepSize {A M : Matrix ι ι ℝ} (hM : M.PosDef)
    {r g d : EuclideanSpace ℝ ι} (hg : g = M⁻¹.toEuclideanLin r) :
    mStepSize A M g d = pcgStepSize A r d := by
  have hnum : mInner M g d = ⟪r, d⟫ := by
    rw [mInner_symm hM.isHermitian.isSymm g d, mInner_apply, hg,
      m_mul_inv_toEuclideanLin hM, real_inner_comm]
  have hden : mInner M d ((M⁻¹ * A).toEuclideanLin d) = ⟪d, A.toEuclideanLin d⟫ := by
    rw [mInner_apply, m_mul_inv_mul_toEuclideanLin hM]
  rw [mStepSize_apply, pcgStepSize_apply, hnum, hden]

/-- Metric identity for the squared gradient norm:
when `M` is positive definite and `g = M⁻¹ r`, `mInner M g g = ⟪r, g⟫`. -/
theorem mInner_self_eq_inner_of_eq_inv {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {r g : EuclideanSpace ℝ ι} (hg : g = M⁻¹.toEuclideanLin r) :
    mInner M g g = ⟪r, g⟫ := by
  rw [mInner_apply, hg, m_mul_inv_toEuclideanLin hM, ← hg, real_inner_comm]

/-- Parameterized `⟨·,·⟩_M`-CG single step with update rule `betaRule` applied to
`(mInner M s.g s.g, mInner M g' g')`. -/
def mCGStepWith (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ) (s : CGState ι) : CGState ι :=
  let α := mStepSize A M s.g s.d
  let x' := s.x + α • s.d
  let r' := s.r + α • A.toEuclideanLin s.d
  let g' := M⁻¹.toEuclideanLin r'
  let β := betaRule (mInner M s.g s.g) (mInner M g' g')
  let d' := -g' + β • s.d
  { x := x', r := r', g := g', d := d' }

/-- Definitional expansion of `mCGStepWith`. -/
theorem mCGStepWith_def (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ) (s : CGState ι) :
    mCGStepWith betaRule A M s =
      let α := mStepSize A M s.g s.d
      let g' := M⁻¹.toEuclideanLin (s.r + α • A.toEuclideanLin s.d)
      { x := s.x + α • s.d
        r := s.r + α • A.toEuclideanLin s.d
        g := g'
        d := -g' + betaRule (mInner M s.g s.g) (mInner M g' g') • s.d } := by
  rfl

/-- Parameterized classical PCG single step with update rule `betaRule` applied to
`(⟪s.r, s.g⟫, ⟪r', g'⟫)`. -/
def pcgStepWith (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ) (s : CGState ι) : CGState ι :=
  let α := pcgStepSize A s.r s.d
  let x' := s.x + α • s.d
  let r' := s.r + α • A.toEuclideanLin s.d
  let g' := M⁻¹.toEuclideanLin r'
  let β := betaRule ⟪s.r, s.g⟫ ⟪r', g'⟫
  let d' := -g' + β • s.d
  { x := x', r := r', g := g', d := d' }

/-- Definitional expansion of `pcgStepWith`. -/
theorem pcgStepWith_def (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ) (s : CGState ι) :
    pcgStepWith betaRule A M s =
      let α := pcgStepSize A s.r s.d
      let r' := s.r + α • A.toEuclideanLin s.d
      let g' := M⁻¹.toEuclideanLin r'
      { x := s.x + α • s.d
        r := r'
        g := g'
        d := -g' + betaRule ⟪s.r, s.g⟫ ⟪r', g'⟫ • s.d } := by
  rfl

/-- `x`-coordinate of `pcgStepWith`. -/
@[simp, grind =]
theorem pcgStepWith_x (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ) (s : CGState ι) :
    (pcgStepWith betaRule A M s).x = s.x + pcgStepSize A s.r s.d • s.d := by
  rfl

/-- `r`-coordinate of `pcgStepWith`. -/
@[simp, grind =]
theorem pcgStepWith_r (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ) (s : CGState ι) :
    (pcgStepWith betaRule A M s).r = s.r + pcgStepSize A s.r s.d • A.toEuclideanLin s.d := by
  rfl

/-- `g`-coordinate of `pcgStepWith`. -/
@[simp, grind =]
theorem pcgStepWith_g (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ) (s : CGState ι) :
    (pcgStepWith betaRule A M s).g = M⁻¹.toEuclideanLin (pcgStepWith betaRule A M s).r := by
  rfl

/-- `d`-coordinate of `pcgStepWith`. -/
@[simp, grind =]
theorem pcgStepWith_d (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ) (s : CGState ι) :
    (pcgStepWith betaRule A M s).d =
      -(pcgStepWith betaRule A M s).g +
        betaRule ⟪s.r, s.g⟫ ⟪(pcgStepWith betaRule A M s).r,
          (pcgStepWith betaRule A M s).g⟫ • s.d := by
  rfl

/-- `⟨·,·⟩_M`-CG single step using the printed ratio
`β_k = ⟨g_k, g_k⟩_M / ⟨g_{k+1}, g_{k+1}⟩_M`. -/
def mCGStep (A M : Matrix ι ι ℝ) (s : CGState ι) : CGState ι :=
  mCGStepWith (· / ·) A M s

/-- Definitional expansion of `mCGStep`. -/
theorem mCGStep_def (A M : Matrix ι ι ℝ) :
    mCGStep A M = mCGStepWith (· / ·) A M := by
  rfl

/-- Evaluation of `mCGStep`. -/
@[simp, grind =]
theorem mCGStep_apply (A M : Matrix ι ι ℝ) (s : CGState ι) :
    mCGStep A M s = mCGStepWith (· / ·) A M s := by
  rfl

/-- Classical PCG single step using the printed ratio
`β_k = (r_k^T g_k) / (r_{k+1}^T g_{k+1})`. -/
def pcgStep (A M : Matrix ι ι ℝ) (s : CGState ι) : CGState ι :=
  pcgStepWith (· / ·) A M s

/-- Definitional expansion of `pcgStep`. -/
theorem pcgStep_def (A M : Matrix ι ι ℝ) :
    pcgStep A M = pcgStepWith (· / ·) A M := by
  rfl

/-- Evaluation of `pcgStep`. -/
@[simp, grind =]
theorem pcgStep_apply (A M : Matrix ι ι ℝ) (s : CGState ι) :
    pcgStep A M s = pcgStepWith (· / ·) A M s := by
  rfl

/-- `⟨·,·⟩_M`-CG single step using the standard Fletcher–Reeves ratio
`β_k = ⟨g_{k+1}, g_{k+1}⟩_M / ⟨g_k, g_k⟩_M`. -/
def mCGStepStd (A M : Matrix ι ι ℝ) (s : CGState ι) : CGState ι :=
  mCGStepWith (fun a b ↦ b / a) A M s

/-- Definitional expansion of `mCGStepStd`. -/
theorem mCGStepStd_def (A M : Matrix ι ι ℝ) :
    mCGStepStd A M = mCGStepWith (fun a b ↦ b / a) A M := by
  rfl

/-- Evaluation of `mCGStepStd`. -/
@[simp, grind =]
theorem mCGStepStd_apply (A M : Matrix ι ι ℝ) (s : CGState ι) :
    mCGStepStd A M s = mCGStepWith (fun a b ↦ b / a) A M s := by
  rfl

/-- Classical PCG single step using the standard Fletcher–Reeves ratio
`β_k = (r_{k+1}^T g_{k+1}) / (r_k^T g_k)`. -/
def pcgStepStd (A M : Matrix ι ι ℝ) (s : CGState ι) : CGState ι :=
  pcgStepWith (fun a b ↦ b / a) A M s

/-- Definitional expansion of `pcgStepStd`. -/
theorem pcgStepStd_def (A M : Matrix ι ι ℝ) :
    pcgStepStd A M = pcgStepWith (fun a b ↦ b / a) A M := by
  rfl

/-- Evaluation of `pcgStepStd`. -/
@[simp, grind =]
theorem pcgStepStd_apply (A M : Matrix ι ι ℝ) (s : CGState ι) :
    pcgStepStd A M s = pcgStepWith (fun a b ↦ b / a) A M s := by
  rfl

/-- `k`-th state of parameterized `⟨·,·⟩_M`-CG (`mCGStepWith`). -/
def mCGIterWith (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    ℕ → CGState ι
  | 0 => cgInit A M b x₀
  | k + 1 => mCGStepWith betaRule A M (mCGIterWith betaRule A M b x₀ k)

/-- Zero-th iterate of `mCGIterWith`. -/
@[simp, grind =]
theorem mCGIterWith_zero (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ)
    (b x₀ : EuclideanSpace ℝ ι) :
    mCGIterWith betaRule A M b x₀ 0 = cgInit A M b x₀ := by
  rfl

/-- Successor iterate of `mCGIterWith`. -/
@[simp, grind =]
theorem mCGIterWith_succ (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mCGIterWith betaRule A M b x₀ (k + 1) =
      mCGStepWith betaRule A M (mCGIterWith betaRule A M b x₀ k) := by
  rfl

/-- `k`-th state of parameterized classical PCG (`pcgStepWith`). -/
def pcgIterWith (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    ℕ → CGState ι
  | 0 => cgInit A M b x₀
  | k + 1 => pcgStepWith betaRule A M (pcgIterWith betaRule A M b x₀ k)

/-- Zero-th iterate of `pcgIterWith`. -/
@[simp, grind =]
theorem pcgIterWith_zero (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ)
    (b x₀ : EuclideanSpace ℝ ι) :
    pcgIterWith betaRule A M b x₀ 0 = cgInit A M b x₀ := by
  rfl

/-- Successor iterate of `pcgIterWith`. -/
@[simp, grind =]
theorem pcgIterWith_succ (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    pcgIterWith betaRule A M b x₀ (k + 1) =
      pcgStepWith betaRule A M (pcgIterWith betaRule A M b x₀ k) := by
  rfl

/-- `k`-th state of `⟨·,·⟩_M`-CG with the printed ratio. -/
def mCGIter (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) : CGState ι :=
  mCGIterWith (· / ·) A M b x₀ k

/-- Definitional expansion of `mCGIter`. -/
theorem mCGIter_def (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    mCGIter A M b x₀ = mCGIterWith (· / ·) A M b x₀ := by
  rfl

/-- Evaluation of `mCGIter`. -/
@[simp, grind =]
theorem mCGIter_apply (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mCGIter A M b x₀ k = mCGIterWith (· / ·) A M b x₀ k := by
  rfl

/-- `k`-th state of classical PCG with the printed ratio. -/
def pcgIter (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) : CGState ι :=
  pcgIterWith (· / ·) A M b x₀ k

/-- Definitional expansion of `pcgIter`. -/
theorem pcgIter_def (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    pcgIter A M b x₀ = pcgIterWith (· / ·) A M b x₀ := by
  rfl

/-- Evaluation of `pcgIter`. -/
@[simp, grind =]
theorem pcgIter_apply (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    pcgIter A M b x₀ k = pcgIterWith (· / ·) A M b x₀ k := by
  rfl

/-- `k`-th state of `⟨·,·⟩_M`-CG with the standard Fletcher–Reeves ratio. -/
def mCGIterStd (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) : CGState ι :=
  mCGIterWith (fun a b ↦ b / a) A M b x₀ k

/-- Definitional expansion of `mCGIterStd`. -/
theorem mCGIterStd_def (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    mCGIterStd A M b x₀ = mCGIterWith (fun a b ↦ b / a) A M b x₀ := by
  rfl

/-- Evaluation of `mCGIterStd`. -/
@[simp, grind =]
theorem mCGIterStd_apply (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mCGIterStd A M b x₀ k = mCGIterWith (fun a b ↦ b / a) A M b x₀ k := by
  rfl

/-- `k`-th state of classical PCG with the standard Fletcher–Reeves ratio. -/
def pcgIterStd (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) : CGState ι :=
  pcgIterWith (fun a b ↦ b / a) A M b x₀ k

/-- Definitional expansion of `pcgIterStd`. -/
theorem pcgIterStd_def (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) :
    pcgIterStd A M b x₀ = pcgIterWith (fun a b ↦ b / a) A M b x₀ := by
  rfl

/-- Evaluation of `pcgIterStd`. -/
@[simp, grind =]
theorem pcgIterStd_apply (A M : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    pcgIterStd A M b x₀ k = pcgIterWith (fun a b ↦ b / a) A M b x₀ k := by
  rfl

/-- One-step equivalence of `mCGStepWith` and `pcgStepWith` when `M` is positive definite and
`s.g = M⁻¹ s.r`. -/
theorem mCGStepWith_eq_pcgStepWith (betaRule : ℝ → ℝ → ℝ) {A M : Matrix ι ι ℝ} (hM : M.PosDef)
    {s : CGState ι} (hs : s.g = M⁻¹.toEuclideanLin s.r) :
    mCGStepWith betaRule A M s = pcgStepWith betaRule A M s := by
  have hα : mStepSize A M s.g s.d = pcgStepSize A s.r s.d :=
    mInner_stepSize_eq_pcg_stepSize hM hs
  have hOld : mInner M s.g s.g = ⟪s.r, s.g⟫ :=
    mInner_self_eq_inner_of_eq_inv hM hs
  have hNew : mInner M (M⁻¹.toEuclideanLin (s.r + pcgStepSize A s.r s.d • A.toEuclideanLin s.d))
      (M⁻¹.toEuclideanLin (s.r + pcgStepSize A s.r s.d • A.toEuclideanLin s.d)) =
      ⟪s.r + pcgStepSize A s.r s.d • A.toEuclideanLin s.d,
        M⁻¹.toEuclideanLin (s.r + pcgStepSize A s.r s.d • A.toEuclideanLin s.d)⟫ :=
    mInner_self_eq_inner_of_eq_inv hM rfl
  rw [mCGStepWith_def, pcgStepWith_def]
  dsimp only
  rw [hα, hOld, hNew]

/-- Single-step equivalence of `mCGStep` and `pcgStep` (printed ratio). -/
theorem mCGStep_eq_pcgStep {A M : Matrix ι ι ℝ} (hM : M.PosDef)
    {s : CGState ι} (hs : s.g = M⁻¹.toEuclideanLin s.r) :
    mCGStep A M s = pcgStep A M s :=
  mCGStepWith_eq_pcgStepWith (· / ·) hM hs

/-- Single-step equivalence of `mCGStepStd` and `pcgStepStd` (standard Fletcher–Reeves ratio). -/
theorem mCGStepStd_eq_pcgStepStd {A M : Matrix ι ι ℝ} (hM : M.PosDef)
    {s : CGState ι} (hs : s.g = M⁻¹.toEuclideanLin s.r) :
    mCGStepStd A M s = pcgStepStd A M s :=
  mCGStepWith_eq_pcgStepWith (fun a b ↦ b / a) hM hs

/-- Loop invariants of `pcgIterWith`: `g_k = M⁻¹ r_k` and `r_k = A x_k - b` at every step `k`. -/
theorem pcgIterWith_invariants (betaRule : ℝ → ℝ → ℝ) (A M : Matrix ι ι ℝ)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (pcgIterWith betaRule A M b x₀ k).g =
        M⁻¹.toEuclideanLin (pcgIterWith betaRule A M b x₀ k).r ∧
      (pcgIterWith betaRule A M b x₀ k).r =
        eucResidual A b (pcgIterWith betaRule A M b x₀ k).x := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨by simp, ?_⟩
    simp only [pcgIterWith_succ, pcgStepWith_r, pcgStepWith_x, eucResidual_apply, map_add,
      map_smul, ih.2]
    abel

/-- General iterate equivalence between parameterized `⟨·,·⟩_M`-CG and classical PCG for any
CG-parameter rule `betaRule`. -/
theorem mCGIterWith_eq_pcgIterWith (betaRule : ℝ → ℝ → ℝ) {A M : Matrix ι ι ℝ} (hM : M.PosDef)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mCGIterWith betaRule A M b x₀ k = pcgIterWith betaRule A M b x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mCGIterWith_succ, pcgIterWith_succ, ih]
    exact mCGStepWith_eq_pcgStepWith betaRule hM (pcgIterWith_invariants betaRule A M b x₀ k).1

/-- Iterate equivalence between `⟨·,·⟩_M`-CG and classical PCG with the printed ratio:
for positive definite `M`, every iterate of `mCGIter` equals the corresponding iterate of
`pcgIter`. -/
theorem mCGIter_eq_pcgIter {A M : Matrix ι ι ℝ} (hM : M.PosDef)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mCGIter A M b x₀ k = pcgIter A M b x₀ k :=
  mCGIterWith_eq_pcgIterWith (· / ·) hM b x₀ k

/-- Iterate equivalence between `⟨·,·⟩_M`-CG and classical PCG with the standard Fletcher–Reeves
ratio: for positive definite `M`, every iterate of `mCGIterStd` equals the corresponding iterate of
`pcgIterStd`. -/
theorem mCGIterStd_eq_pcgIterStd {A M : Matrix ι ι ℝ} (hM : M.PosDef)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mCGIterStd A M b x₀ k = pcgIterStd A M b x₀ k :=
  mCGIterWith_eq_pcgIterWith (fun a b ↦ b / a) hM b x₀ k

/-- Under positive definiteness of `A` and `M` and nonzero initial residual, the first two search
directions produced by standard Fletcher–Reeves PCG (`pcgIterStd`) are `A`-conjugate. -/
theorem pcgIterStd_first_conjugate {A M : Matrix ι ι ℝ} (hA : A.PosDef) (hM : M.PosDef)
    {b x₀ : EuclideanSpace ℝ ι} (hr₀ : (cgInit A M b x₀).r ≠ 0) :
    ⟪(pcgIterStd A M b x₀ 1).d, A.toEuclideanLin (pcgIterStd A M b x₀ 0).d⟫ = 0 := by
  set s₀ := cgInit A M b x₀
  set α₀ := pcgStepSize A s₀.r s₀.d
  set r₁ := s₀.r + α₀ • A.toEuclideanLin s₀.d
  set g₁ := M⁻¹.toEuclideanLin r₁
  have hg₀ : s₀.g ≠ 0 := by
    intro hg
    apply hr₀
    rw [← m_mul_inv_toEuclideanLin hM s₀.r]
    change M.toEuclideanLin s₀.g = 0
    rw [hg, map_zero]
  have hd₀ : s₀.d ≠ 0 := by
    change -s₀.g ≠ 0
    exact neg_ne_zero.mpr hg₀
  have hrg₀_pos : 0 < ⟪s₀.r, s₀.g⟫ := by
    have hg₀_eq : s₀.g = M⁻¹.toEuclideanLin s₀.r := rfl
    rw [← mInner_self_eq_inner_of_eq_inv hM hg₀_eq]
    exact mInner_pos hM hg₀
  have hrg₀_ne : ⟪s₀.r, s₀.g⟫ ≠ 0 := hrg₀_pos.ne'
  have hdAd_pos : 0 < ⟪s₀.d, A.toEuclideanLin s₀.d⟫ := mInner_pos hA hd₀
  have hdAd_ne : ⟪s₀.d, A.toEuclideanLin s₀.d⟫ ≠ 0 := hdAd_pos.ne'
  have hα₀_eq : α₀ = ⟪s₀.r, s₀.g⟫ / ⟪s₀.d, A.toEuclideanLin s₀.d⟫ := by
    have hsd : s₀.d = -s₀.g := rfl
    rw [show α₀ = pcgStepSize A s₀.r s₀.d from rfl, pcgStepSize_apply, hsd, inner_neg_right,
      neg_neg]
  have hα₀_ne : α₀ ≠ 0 := by
    rw [hα₀_eq]
    exact div_ne_zero hrg₀_ne hdAd_ne
  have hr₁d₀ : ⟪r₁, s₀.d⟫ = 0 := by
    have : r₁ = s₀.r + α₀ • A.toEuclideanLin s₀.d := rfl
    rw [this, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm s₀.d (A.toEuclideanLin s₀.d),
      show α₀ = -(⟪s₀.r, s₀.d⟫) / ⟪s₀.d, A.toEuclideanLin s₀.d⟫ from rfl]
    field_simp [hdAd_ne]
    ring
  have hr₁g₀ : ⟪r₁, s₀.g⟫ = 0 := by
    have hsd : s₀.d = -s₀.g := rfl
    have hneg := hr₁d₀
    rw [hsd, inner_neg_right, neg_eq_zero] at hneg
    exact hneg
  have hg₁r₀ : ⟪g₁, s₀.r⟫ = 0 := by
    have hMinvSym : M⁻¹.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.inv.isHermitian
    have hg₁ : g₁ = M⁻¹.toEuclideanLin r₁ := rfl
    have hg₀_eq : s₀.g = M⁻¹.toEuclideanLin s₀.r := rfl
    rw [hg₁, hMinvSym r₁ s₀.r, ← hg₀_eq, hr₁g₀]
  have hg₁Ad₀ : ⟪g₁, A.toEuclideanLin s₀.d⟫ = ⟪r₁, g₁⟫ / α₀ := by
    have hr₁Ad₀ : A.toEuclideanLin s₀.d = α₀⁻¹ • (r₁ - s₀.r) := by
      have : r₁ = s₀.r + α₀ • A.toEuclideanLin s₀.d := rfl
      rw [this, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hα₀_ne, one_smul]
    rw [hr₁Ad₀, inner_smul_right, inner_sub_right, hg₁r₀, sub_zero, real_inner_comm g₁ r₁,
      div_eq_inv_mul]
  have hd₁_eq : (pcgIterStd A M b x₀ 1).d = -g₁ + (⟪r₁, g₁⟫ / ⟪s₀.r, s₀.g⟫) • s₀.d := rfl
  have hd₀_eq : (pcgIterStd A M b x₀ 0).d = s₀.d := rfl
  rw [hd₁_eq, hd₀_eq, inner_add_left, inner_neg_left, inner_smul_left, starRingEnd_apply,
    star_trivial, hg₁Ad₀, hα₀_eq]
  field_simp [hrg₀_ne, hdAd_ne]
  ring

end Algorithms

section ErratumCounterexample

private lemma fin_two_inner_toLp (a₀ a₁ b₀ b₁ : ℝ) :
    ⟪WithLp.toLp 2 ![a₀, a₁], WithLp.toLp 2 ![b₀, b₁]⟫ = a₀ * b₀ + a₁ * b₁ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma fin_two_diag_toEuclideanLin (d₀ d₁ a₀ a₁ : ℝ) :
    (Matrix.diagonal ![d₀, d₁]).toEuclideanLin (WithLp.toLp 2 ![a₀, a₁]) =
      WithLp.toLp 2 ![d₀ * a₀, d₁ * a₁] := by
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma fin_two_posDef_diag (d₀ d₁ : ℝ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    (Matrix.diagonal ![d₀, d₁]).PosDef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> assumption

/-- On the symmetric positive definite system $A = \mathrm{diag}(1, 2)$, $M = I_2$, $b = 0$,
$x_0 = (1, 1)^T$, the inverted ratio
$\beta_0 = \langle g_0, g_0 \rangle_M / \langle g_1, g_1 \rangle_M = (r_0^T g_0) / (r_1^T g_1)$
gives $\langle d_1, A d_0 \rangle = 6545 / 36 \ne 0$ for both `mCGIter` and `pcgIter`, violating
`A`-conjugacy. -/
theorem printed_cg_ratio_not_conjugate :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    A.PosDef ∧ M.PosDef ∧
      ⟪(mCGIter A M b x₀ 1).d, A.toEuclideanLin (mCGIter A M b x₀ 0).d⟫ = 6545 / 36 ∧
      ⟪(mCGIter A M b x₀ 1).d, A.toEuclideanLin (mCGIter A M b x₀ 0).d⟫ ≠ 0 ∧
      ⟪(pcgIter A M b x₀ 1).d, A.toEuclideanLin (pcgIter A M b x₀ 0).d⟫ ≠ 0 := by
  intro A M b x₀
  have hA : A.PosDef := fin_two_posDef_diag 1 2 zero_lt_one zero_lt_two
  have hM : M.PosDef := by
    have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    exact Matrix.PosDef.one
  have hInit : pcgIter A M b x₀ 0 =
      { x := WithLp.toLp 2 ![1, 1]
        r := WithLp.toLp 2 ![1, 2]
        g := WithLp.toLp 2 ![1, 2]
        d := WithLp.toLp 2 ![-1, -2] } := by
    rw [pcgIter_apply, pcgIterWith_zero]
    ext i <;> fin_cases i <;>
      simp [cgInit_def, A, M, b, x₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hAd₀ : A.toEuclideanLin (pcgIter A M b x₀ 0).d = WithLp.toLp 2 ![-1, -4] := by
    rw [hInit]
    simp only [A, fin_two_diag_toEuclideanLin]
    ext i
    fin_cases i <;> norm_num
  have hα : pcgStepSize A (pcgIter A M b x₀ 0).r (pcgIter A M b x₀ 0).d = 5 / 9 := by
    rw [pcgStepSize_apply, hAd₀, hInit, fin_two_inner_toLp, fin_two_inner_toLp]
    norm_num
  have hStep1 : pcgIter A M b x₀ 1 =
      { x := WithLp.toLp 2 ![4 / 9, -1 / 9]
        r := WithLp.toLp 2 ![4 / 9, -2 / 9]
        g := WithLp.toLp 2 ![4 / 9, -2 / 9]
        d := WithLp.toLp 2 ![-745 / 36, -725 / 18] } := by
    have h1 : pcgIter A M b x₀ 1 = pcgStepWith (· / ·) A M (pcgIter A M b x₀ 0) := by rfl
    rw [h1]
    have hx1 : (pcgStepWith (· / ·) A M (pcgIter A M b x₀ 0)).x =
        WithLp.toLp 2 ![4 / 9, -1 / 9] := by
      rw [pcgStepWith_x, hα, hInit]
      ext i; fin_cases i <;> simp <;> norm_num
    have hr1 : (pcgStepWith (· / ·) A M (pcgIter A M b x₀ 0)).r =
        WithLp.toLp 2 ![4 / 9, -2 / 9] := by
      rw [pcgStepWith_r, hα, hAd₀, hInit]
      ext i; fin_cases i <;> simp <;> norm_num
    have hg1 : (pcgStepWith (· / ·) A M (pcgIter A M b x₀ 0)).g =
        WithLp.toLp 2 ![4 / 9, -2 / 9] := by
      rw [pcgStepWith_g, hr1]
      simp [M]
    have hd1 : (pcgStepWith (· / ·) A M (pcgIter A M b x₀ 0)).d =
        WithLp.toLp 2 ![-745 / 36, -725 / 18] := by
      rw [pcgStepWith_d, hr1, hg1, hInit, fin_two_inner_toLp, fin_two_inner_toLp]
      ext i; fin_cases i <;> simp <;> norm_num
    ext : 1 <;> [exact hx1; exact hr1; exact hg1; exact hd1]
  have hConjVal : ⟪(pcgIter A M b x₀ 1).d, A.toEuclideanLin (pcgIter A M b x₀ 0).d⟫ =
      6545 / 36 := by
    rw [hAd₀, hStep1, fin_two_inner_toLp]
    norm_num
  have hConjNe : ⟪(pcgIter A M b x₀ 1).d, A.toEuclideanLin (pcgIter A M b x₀ 0).d⟫ ≠ 0 := by
    rw [hConjVal]
    norm_num
  refine ⟨hA, hM, ?_, ?_, hConjNe⟩
  · rw [mCGIter_eq_pcgIter hM]
    exact hConjVal
  · rw [mCGIter_eq_pcgIter hM]
    exact hConjNe

/-- On the symmetric positive definite system $A = \mathrm{diag}(1, 2)$, $M = I_2$, $b = 0$,
$x_0 = (1, 1)^T$, using the standard Fletcher–Reeves ratio restores `A`-conjugacy
$\langle d_1, A d_0 \rangle = 0$ and converges to the exact solution $x_2 = 0$, $r_2 = 0$ in two
steps for both `mCGIterStd` and `pcgIterStd`. -/
theorem std_fr_cg_conjugate_and_converges :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    A.PosDef ∧ M.PosDef ∧
      ⟪(mCGIterStd A M b x₀ 1).d, A.toEuclideanLin (mCGIterStd A M b x₀ 0).d⟫ = 0 ∧
      ⟪(pcgIterStd A M b x₀ 1).d, A.toEuclideanLin (pcgIterStd A M b x₀ 0).d⟫ = 0 ∧
      (mCGIterStd A M b x₀ 2).r = 0 ∧
      (pcgIterStd A M b x₀ 2).r = 0 ∧
      (mCGIterStd A M b x₀ 2).x = 0 ∧
      (pcgIterStd A M b x₀ 2).x = 0 := by
  intro A M b x₀
  have hA : A.PosDef := fin_two_posDef_diag 1 2 zero_lt_one zero_lt_two
  have hM : M.PosDef := by
    have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    exact Matrix.PosDef.one
  have hInit : pcgIterStd A M b x₀ 0 =
      { x := WithLp.toLp 2 ![1, 1]
        r := WithLp.toLp 2 ![1, 2]
        g := WithLp.toLp 2 ![1, 2]
        d := WithLp.toLp 2 ![-1, -2] } := by
    rw [pcgIterStd_apply, pcgIterWith_zero]
    ext i <;> fin_cases i <;>
      simp [cgInit_def, A, M, b, x₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hAd₀ : A.toEuclideanLin (pcgIterStd A M b x₀ 0).d = WithLp.toLp 2 ![-1, -4] := by
    rw [hInit]
    simp only [A, fin_two_diag_toEuclideanLin]
    ext i
    fin_cases i <;> norm_num
  have hα : pcgStepSize A (pcgIterStd A M b x₀ 0).r (pcgIterStd A M b x₀ 0).d = 5 / 9 := by
    rw [pcgStepSize_apply, hAd₀, hInit, fin_two_inner_toLp, fin_two_inner_toLp]
    norm_num
  have hStep1 : pcgIterStd A M b x₀ 1 =
      { x := WithLp.toLp 2 ![4 / 9, -1 / 9]
        r := WithLp.toLp 2 ![4 / 9, -2 / 9]
        g := WithLp.toLp 2 ![4 / 9, -2 / 9]
        d := WithLp.toLp 2 ![-40 / 81, 10 / 81] } := by
    have h1 : pcgIterStd A M b x₀ 1 =
        pcgStepWith (fun a b ↦ b / a) A M (pcgIterStd A M b x₀ 0) := by
      rfl
    rw [h1]
    have hx1 : (pcgStepWith (fun a b ↦ b / a) A M (pcgIterStd A M b x₀ 0)).x =
        WithLp.toLp 2 ![4 / 9, -1 / 9] := by
      rw [pcgStepWith_x, hα, hInit]
      ext i; fin_cases i <;> simp <;> norm_num
    have hr1 : (pcgStepWith (fun a b ↦ b / a) A M (pcgIterStd A M b x₀ 0)).r =
        WithLp.toLp 2 ![4 / 9, -2 / 9] := by
      rw [pcgStepWith_r, hα, hAd₀, hInit]
      ext i; fin_cases i <;> simp <;> norm_num
    have hg1 : (pcgStepWith (fun a b ↦ b / a) A M (pcgIterStd A M b x₀ 0)).g =
        WithLp.toLp 2 ![4 / 9, -2 / 9] := by
      rw [pcgStepWith_g, hr1]
      simp [M]
    have hd1 : (pcgStepWith (fun a b ↦ b / a) A M (pcgIterStd A M b x₀ 0)).d =
        WithLp.toLp 2 ![-40 / 81, 10 / 81] := by
      rw [pcgStepWith_d, hr1, hg1, hInit, fin_two_inner_toLp, fin_two_inner_toLp]
      ext i; fin_cases i <;> simp <;> norm_num
    ext : 1 <;> [exact hx1; exact hr1; exact hg1; exact hd1]
  have hConjPcg : ⟪(pcgIterStd A M b x₀ 1).d, A.toEuclideanLin (pcgIterStd A M b x₀ 0).d⟫ = 0 := by
    rw [hAd₀, hStep1, fin_two_inner_toLp]
    norm_num
  have hAd₁ : A.toEuclideanLin (pcgIterStd A M b x₀ 1).d = WithLp.toLp 2 ![-40 / 81, 20 / 81] := by
    rw [hStep1]
    simp only [A, fin_two_diag_toEuclideanLin]
    ext i; fin_cases i <;> norm_num
  have hα₁ : pcgStepSize A (pcgIterStd A M b x₀ 1).r (pcgIterStd A M b x₀ 1).d = 9 / 10 := by
    rw [pcgStepSize_apply, hAd₁, hStep1, fin_two_inner_toLp, fin_two_inner_toLp]
    norm_num
  have h2 : pcgIterStd A M b x₀ 2 =
      pcgStepWith (fun a b ↦ b / a) A M (pcgIterStd A M b x₀ 1) := by
    rfl
  have hStep2x : (pcgIterStd A M b x₀ 2).x = 0 := by
    rw [h2, pcgStepWith_x, hα₁, hStep1]
    ext i; fin_cases i <;> simp <;> norm_num
  have hStep2r : (pcgIterStd A M b x₀ 2).r = 0 := by
    rw [h2, pcgStepWith_r, hα₁, hAd₁, hStep1]
    ext i; fin_cases i <;> simp <;> norm_num
  refine ⟨hA, hM, ?_, hConjPcg, ?_, hStep2r, ?_, hStep2x⟩
  · rw [mCGIterStd_eq_pcgIterStd hM]
    exact hConjPcg
  · rw [mCGIterStd_eq_pcgIterStd hM]
    exact hStep2r
  · rw [mCGIterStd_eq_pcgIterStd hM]
    exact hStep2x

end ErratumCounterexample

end Papers.arxiv_2606_09465
