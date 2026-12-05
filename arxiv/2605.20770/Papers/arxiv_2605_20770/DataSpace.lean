module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Data-informed posterior
   approximation for Bayesian linear inverse problems", arXiv:2605.20770,
   https://arxiv.org/abs/2605.20770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import Papers.arxiv_2605_20770.Posterior

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.MetricEquivalence
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Data Space Quotient Geometry, Isometric Embedding, and Forward Operator Adjoint

For the Bayesian linear inverse model `y = Gx + η` with prior covariance `λ⁻¹ S` and noise
covariance `Γ`, this module constructs the weighted parameter and noise inner-product spaces
`(ℝ^d, ⟨·, ·⟩_B)` (`WeightedSpace`), the quotient data Hilbert space
`(ℝ^m / ker(M), ⟨·, ·⟩_M)` (`DataQuotientSpace`), the isometric embedding `ι : [u] ↦ S Gᵀ u`
from the data space into the parameter space `(ℝ^n, ⟨·, ·⟩_{S⁻¹})`, the orthogonal decomposition
`(ℝ^n, ⟨·, ·⟩_{S⁻¹}) = Im(ι) ⊕ ker(G)`, the spectral correspondence between nonzero generalized
eigenpairs of `(M, Γ)` and `(H, S⁻¹)` together with rank-reduced `H` representation, and the
data-space forward operator `𝒯 : [u] ↦ M u` with its exact adjoint `𝒯^* p = [Γ⁻¹ p]`.

## Main declarations

* `Papers.arxiv_2605_20770.WeightedSpace`: finite-dimensional real Hilbert space
  `(ℝ^d, ⟨·, ·⟩_B)` for a positive-definite weight matrix `B`.
* `Papers.arxiv_2605_20770.DataQuotientSpace`,
  `Papers.arxiv_2605_20770.DataQuotientSpace.mkQuot`,
  `Papers.arxiv_2605_20770.finrank_dataQuotientSpace`: quotient data Hilbert space
  `(ℝ^m / ker(M), ⟨·, ·⟩_M)` of dimension `rank(G)`.
* `Papers.arxiv_2605_20770.paramEmbed`, `Papers.arxiv_2605_20770.inner_paramEmbed`,
  `Papers.arxiv_2605_20770.paramEmbed_injective`, `Papers.arxiv_2605_20770.range_paramEmbed_eq`,
  `Papers.arxiv_2605_20770.orthogonal_range_paramEmbed`,
  `Papers.arxiv_2605_20770.isCompl_range_paramEmbed_ker`,
  `Papers.arxiv_2605_20770.posteriorMean_mem_range_paramEmbed`: isometric embedding of the data
  space into `(ℝ^n, ⟨·, ·⟩_{S⁻¹})`, orthogonal complement decomposition, and data-informed
  localization of the posterior mean.
* `Papers.arxiv_2605_20770.card_pos_isPencilEigenbasis_dataGram`,
  `Papers.arxiv_2605_20770.card_pos_isPencilEigenbasis_hessianMatrix`,
  `Papers.arxiv_2605_20770.pencilEigenpairEquiv`,
  `Papers.arxiv_2605_20770.exists_dataGram_orthonormal_eigenpairs`,
  `Papers.arxiv_2605_20770.hessianMatrix_eq_sum_of_dataGram_orthonormal_eigenpairs`: spectral
  correspondence between `(M, Γ)` and `(H, S⁻¹)` and modal reconstruction of `H`.
* `Papers.arxiv_2605_20770.lisParamHessian`, `Papers.arxiv_2605_20770.lisDataHessian`,
  `Papers.arxiv_2605_20770.lisPosteriorCov`,
  `Papers.arxiv_2605_20770.lisParamHessian_eq_lisDataHessian`,
  `Papers.arxiv_2605_20770.lisPosteriorCov_eq_sub_sum`: likelihood-informed subspace (LIS)
  low-rank Hessian and posterior covariance approximation.
* `Papers.arxiv_2605_20770.dataForward`, `Papers.arxiv_2605_20770.adjoint_dataForward`,
  `Papers.arxiv_2605_20770.adjoint_dataForward_comp_dataForward_mkQuot`,
  `Papers.arxiv_2605_20770.dataForward_tikhonov_eq`: quotient-space forward operator
  `𝒯 : [u] ↦ M u`, its exact adjoint `𝒯^* p = [Γ⁻¹ p]`, and the normal equation for `[z_λ]`.

## Source correspondence

Corresponds to `arXiv:2605.20770v1`, Sections 2--3.1:
* Section 2 quotient data inner-product space: `Papers.arxiv_2605_20770.DataQuotientSpace`,
  `Papers.arxiv_2605_20770.finrank_dataQuotientSpace`.
* Theorem 2.1:
  * Part (a): `Papers.arxiv_2605_20770.paramEmbed`, `Papers.arxiv_2605_20770.inner_paramEmbed`,
    `Papers.arxiv_2605_20770.paramEmbed_injective`.
  * Part (b): `Papers.arxiv_2605_20770.range_paramEmbed_eq`,
    `Papers.arxiv_2605_20770.orthogonal_range_paramEmbed`,
    `Papers.arxiv_2605_20770.isCompl_range_paramEmbed_ker`,
    `Papers.arxiv_2605_20770.posteriorMean_mem_range_paramEmbed`.
  * Part (c): `Papers.arxiv_2605_20770.card_pos_isPencilEigenbasis_dataGram`,
    `Papers.arxiv_2605_20770.card_pos_isPencilEigenbasis_hessianMatrix`,
    `Papers.arxiv_2605_20770.pencilEigenpairEquiv`,
    `Papers.arxiv_2605_20770.paramEmbed_isPencilEigenpair`,
    `Papers.arxiv_2605_20770.exists_dataGram_orthonormal_eigenpairs`.
* Section 2 LIS Hessian and posterior covariance representations:
  `Papers.arxiv_2605_20770.lisParamHessian`, `Papers.arxiv_2605_20770.lisDataHessian`,
  `Papers.arxiv_2605_20770.lisPosteriorCov`,
  `Papers.arxiv_2605_20770.lisParamHessian_eq_lisDataHessian`,
  `Papers.arxiv_2605_20770.lisPosteriorCov_eq_sub_sum`,
  `Papers.arxiv_2605_20770.hessianMatrix_eq_sum_of_dataGram_orthonormal_eigenpairs`.
* Section 3.1 forward operator and Lemma 3.1: `Papers.arxiv_2605_20770.dataForward`,
  `Papers.arxiv_2605_20770.adjoint_dataForward`,
  `Papers.arxiv_2605_20770.dataForward_tikhonov_eq`.
-/

@[expose] public section

open scoped ComplexOrder Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_20770

section WeightedSpaceSection

/-- Weighted finite-dimensional real Hilbert space `(ℝ^d, ⟨·, ·⟩_B)` induced by a positive-definite
matrix `B : Matrix (Fin d) (Fin d) ℝ`. -/
@[ext, nolint unusedArguments]
structure WeightedSpace {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef) where
  /-- Underlying vector representative in `EuclideanSpace ℝ (Fin d)`. -/
  toEuclidean : EuclideanSpace ℝ (Fin d)

namespace WeightedSpace

variable {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef}

/-- Zero vector on `WeightedSpace B hB`. -/
noncomputable instance instZero : Zero (WeightedSpace B hB) := ⟨⟨0⟩⟩

/-- Addition on `WeightedSpace B hB`. -/
noncomputable instance instAdd : Add (WeightedSpace B hB) :=
  ⟨fun x y ↦ ⟨x.toEuclidean + y.toEuclidean⟩⟩

/-- Negation on `WeightedSpace B hB`. -/
noncomputable instance instNeg : Neg (WeightedSpace B hB) :=
  ⟨fun x ↦ ⟨-x.toEuclidean⟩⟩

/-- Subtraction on `WeightedSpace B hB`. -/
noncomputable instance instSub : Sub (WeightedSpace B hB) :=
  ⟨fun x y ↦ ⟨x.toEuclidean - y.toEuclidean⟩⟩

/-- Real scalar multiplication on `WeightedSpace B hB`. -/
noncomputable instance instSMul : SMul ℝ (WeightedSpace B hB) :=
  ⟨fun c x ↦ ⟨c • x.toEuclidean⟩⟩

@[simp, grind =]
theorem toEuclidean_zero : (0 : WeightedSpace B hB).toEuclidean = 0 := rfl

@[simp, grind =]
theorem toEuclidean_add (x y : WeightedSpace B hB) :
    (x + y).toEuclidean = x.toEuclidean + y.toEuclidean := rfl

@[simp, grind =]
theorem toEuclidean_neg (x : WeightedSpace B hB) : (-x).toEuclidean = -x.toEuclidean := rfl

@[simp, grind =]
theorem toEuclidean_sub (x y : WeightedSpace B hB) :
    (x - y).toEuclidean = x.toEuclidean - y.toEuclidean := rfl

@[simp, grind =]
theorem toEuclidean_smul (c : ℝ) (x : WeightedSpace B hB) :
    (c • x).toEuclidean = c • x.toEuclidean := rfl

/-- Additive commutative group structure on `WeightedSpace B hB`. -/
noncomputable instance instAddCommGroup : AddCommGroup (WeightedSpace B hB) where
  add_assoc _ _ _ := WeightedSpace.ext (add_assoc _ _ _)
  zero_add _ := WeightedSpace.ext (zero_add _)
  add_zero _ := WeightedSpace.ext (add_zero _)
  nsmul := nsmulRec
  sub_eq_add_neg _ _ := WeightedSpace.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := WeightedSpace.ext (neg_add_cancel _)
  zsmul := zsmulRec
  add_comm _ _ := WeightedSpace.ext (add_comm _ _)

/-- Real scalar module structure on `WeightedSpace B hB`. -/
noncomputable instance instModule : Module ℝ (WeightedSpace B hB) where
  one_smul _ := WeightedSpace.ext (one_smul ℝ _)
  mul_smul _ _ _ := WeightedSpace.ext (mul_smul _ _ _)
  smul_zero _ := WeightedSpace.ext (smul_zero _)
  smul_add _ _ _ := WeightedSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := WeightedSpace.ext (add_smul _ _ _)
  zero_smul _ := WeightedSpace.ext (zero_smul ℝ _)

/-- Weighted inner-product space core `⟨x, y⟩_B = xᵀ B y` on `WeightedSpace B hB`. -/
noncomputable instance instInnerProductSpaceCore :
    InnerProductSpace.Core ℝ (WeightedSpace B hB) where
  inner x y := ⟪x.toEuclidean, B.toEuclideanLin y.toEuclidean⟫_ℝ
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    rw [Matrix.inner_toEuclideanLin_comm hB.isHermitian y.toEuclidean x.toEuclidean,
      real_inner_comm]
  re_inner_nonneg x := by
    rw [RCLike.re_to_real, ← Matrix.weightedNorm_sq_of_posSemidef hB.posSemidef]
    exact sq_nonneg _
  definite x hx := by
    change ⟪x.toEuclidean, B.toEuclideanLin x.toEuclidean⟫_ℝ = 0 at hx
    by_contra hx0
    have hv : x.toEuclidean ≠ 0 := fun h0 ↦ hx0 (WeightedSpace.ext h0)
    have hdot : 0 < x.toEuclidean.ofLp ⬝ᵥ B *ᵥ x.toEuclidean.ofLp := by
      simpa only [star_trivial] using
        hB.dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))
    have hpos : 0 < ⟪x.toEuclidean, B.toEuclideanLin x.toEuclidean⟫_ℝ := by
      simpa only [Matrix.toEuclideanCLM_apply] using
        (Matrix.inner_toEuclideanCLM B x.toEuclidean x.toEuclidean).symm ▸ hdot
    linarith
  add_left x y z := by
    change ⟪x.toEuclidean + y.toEuclidean, B.toEuclideanLin z.toEuclidean⟫_ℝ = _
    exact inner_add_left _ _ _
  smul_left x y r := by
    change ⟪r • x.toEuclidean, B.toEuclideanLin y.toEuclidean⟫_ℝ = _
    simp only [inner_smul_left, starRingEnd_apply, star_trivial]

/-- Normed additive commutative group structure on `WeightedSpace B hB`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedSpace B hB) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner product space structure on `WeightedSpace B hB`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (WeightedSpace B hB) :=
  InnerProductSpace.ofCore _

/-- Characterization of the inner product on `WeightedSpace B hB`. -/
theorem inner_def (x y : WeightedSpace B hB) :
    ⟪x, y⟫_ℝ = ⟪x.toEuclidean, B.toEuclideanLin y.toEuclidean⟫_ℝ := rfl

/-- Squared norm identity `‖x‖² = ⟨x, B x⟩` on `WeightedSpace B hB`. -/
theorem norm_sq_eq (x : WeightedSpace B hB) :
    ‖x‖ ^ 2 = ⟪x.toEuclidean, B.toEuclideanLin x.toEuclidean⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_def]

variable (B hB) in
/-- Underlying linear equivalence `WeightedSpace B hB ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
noncomputable def toEuclideanLinearEquiv :
    WeightedSpace B hB ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := WeightedSpace.toEuclidean
  invFun := WeightedSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `WeightedSpace.toEuclideanLinearEquiv`. -/
theorem toEuclideanLinearEquiv_def (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef) :
    toEuclideanLinearEquiv B hB =
      { toFun := WeightedSpace.toEuclidean
        invFun := WeightedSpace.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem toEuclideanLinearEquiv_apply (x : WeightedSpace B hB) :
    toEuclideanLinearEquiv B hB x = x.toEuclidean := rfl

@[simp, grind =]
theorem toEuclideanLinearEquiv_symm_apply (u : EuclideanSpace ℝ (Fin d)) :
    (toEuclideanLinearEquiv B hB).symm u = ⟨u⟩ := rfl

/-- Finite dimensionality of `WeightedSpace B hB`. -/
noncomputable instance instFiniteDimensional : FiniteDimensional ℝ (WeightedSpace B hB) :=
  (toEuclideanLinearEquiv B hB).symm.finiteDimensional

/-- Completeness of `WeightedSpace B hB`. -/
noncomputable instance instCompleteSpace : CompleteSpace (WeightedSpace B hB) :=
  FiniteDimensional.completeSpace ℝ (WeightedSpace B hB)

variable (B hB) in
/-- Pull a Euclidean submodule `U ⊆ EuclideanSpace ℝ (Fin d)` into `WeightedSpace B hB`. -/
noncomputable def liftSubmodule (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (WeightedSpace B hB) :=
  U.comap (toEuclideanLinearEquiv B hB).toLinearMap

/-- Definitional equation for `WeightedSpace.liftSubmodule`. -/
theorem liftSubmodule_def (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    liftSubmodule B hB U = U.comap (toEuclideanLinearEquiv B hB).toLinearMap := rfl

@[simp, grind =]
theorem mem_liftSubmodule (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (x : WeightedSpace B hB) :
    x ∈ liftSubmodule B hB U ↔ x.toEuclidean ∈ U := Iff.rfl

end WeightedSpace

end WeightedSpaceSection

section DataQuotientSpaceSection

/-- Data space quotient Hilbert space `(ℝ^m / ker(M), ⟨·, ·⟩_M)` associated with `M = G S Gᵀ` for a
positive-semidefinite prior covariance `S`. -/
@[ext, nolint unusedArguments]
structure DataQuotientSpace {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) where
  /-- Underlying equivalence class in `EuclideanSpace ℝ (Fin m) ⧸ dataNullspace G S`. -/
  toQuot : EuclideanSpace ℝ (Fin m) ⧸ dataNullspace G S

namespace DataQuotientSpace

variable {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
  {hS : S.PosSemidef}

/-- Zero element on `DataQuotientSpace G S hS`. -/
noncomputable instance instZero : Zero (DataQuotientSpace G S hS) := ⟨⟨0⟩⟩

/-- Addition on `DataQuotientSpace G S hS`. -/
noncomputable instance instAdd : Add (DataQuotientSpace G S hS) :=
  ⟨fun x y ↦ ⟨x.toQuot + y.toQuot⟩⟩

/-- Negation on `DataQuotientSpace G S hS`. -/
noncomputable instance instNeg : Neg (DataQuotientSpace G S hS) :=
  ⟨fun x ↦ ⟨-x.toQuot⟩⟩

/-- Subtraction on `DataQuotientSpace G S hS`. -/
noncomputable instance instSub : Sub (DataQuotientSpace G S hS) :=
  ⟨fun x y ↦ ⟨x.toQuot - y.toQuot⟩⟩

/-- Real scalar multiplication on `DataQuotientSpace G S hS`. -/
noncomputable instance instSMul : SMul ℝ (DataQuotientSpace G S hS) :=
  ⟨fun c x ↦ ⟨c • x.toQuot⟩⟩

@[simp, grind =]
theorem toQuot_zero : (0 : DataQuotientSpace G S hS).toQuot = 0 := rfl

@[simp, grind =]
theorem toQuot_add (x y : DataQuotientSpace G S hS) :
    (x + y).toQuot = x.toQuot + y.toQuot := rfl

@[simp, grind =]
theorem toQuot_neg (x : DataQuotientSpace G S hS) : (-x).toQuot = -x.toQuot := rfl

@[simp, grind =]
theorem toQuot_sub (x y : DataQuotientSpace G S hS) :
    (x - y).toQuot = x.toQuot - y.toQuot := rfl

@[simp, grind =]
theorem toQuot_smul (c : ℝ) (x : DataQuotientSpace G S hS) :
    (c • x).toQuot = c • x.toQuot := rfl

/-- Additive commutative group structure on `DataQuotientSpace G S hS`. -/
noncomputable instance instAddCommGroup : AddCommGroup (DataQuotientSpace G S hS) where
  add_assoc _ _ _ := DataQuotientSpace.ext (add_assoc _ _ _)
  zero_add _ := DataQuotientSpace.ext (zero_add _)
  add_zero _ := DataQuotientSpace.ext (add_zero _)
  nsmul := nsmulRec
  sub_eq_add_neg _ _ := DataQuotientSpace.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := DataQuotientSpace.ext (neg_add_cancel _)
  zsmul := zsmulRec
  add_comm _ _ := DataQuotientSpace.ext (add_comm _ _)

/-- Real scalar module structure on `DataQuotientSpace G S hS`. -/
noncomputable instance instModule : Module ℝ (DataQuotientSpace G S hS) where
  one_smul _ := DataQuotientSpace.ext (one_smul ℝ _)
  mul_smul _ _ _ := DataQuotientSpace.ext (mul_smul _ _ _)
  smul_zero _ := DataQuotientSpace.ext (smul_zero _)
  smul_add _ _ _ := DataQuotientSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := DataQuotientSpace.ext (add_smul _ _ _)
  zero_smul _ := DataQuotientSpace.ext (zero_smul ℝ _)

/-- Quotient inner product space core `⟨[u], [v]⟩_M = uᵀ M v` on `DataQuotientSpace G S hS`. -/
noncomputable instance instInnerProductSpaceCore :
    InnerProductSpace.Core ℝ (DataQuotientSpace G S hS) where
  inner x y :=
    Quotient.lift₂ (fun u v ↦ ⟪u, (dataGram G S).toEuclideanLin v⟫_ℝ) (fun u₁ v₁ u₂ v₂ hu hv ↦ by
      have hu' : (dataGram G S).toEuclideanLin (u₁ - u₂) = 0 :=
        (mem_dataNullspace_iff G S _).mp ((Submodule.quotientRel_def (dataNullspace G S)).mp hu)
      have hv' : (dataGram G S).toEuclideanLin (v₁ - v₂) = 0 :=
        (mem_dataNullspace_iff G S _).mp ((Submodule.quotientRel_def (dataNullspace G S)).mp hv)
      have hsym : (dataGram G S).IsHermitian := (posSemidef_dataGram G hS).isHermitian
      have h1 : ⟪u₁ - u₂, (dataGram G S).toEuclideanLin v₁⟫_ℝ = 0 := by
        rw [Matrix.inner_toEuclideanLin_comm hsym, hu', inner_zero_left]
      have h2 : ⟪u₂, (dataGram G S).toEuclideanLin (v₁ - v₂)⟫_ℝ = 0 := by
        rw [hv', inner_zero_right]
      have hsplit :
          ⟪u₁, (dataGram G S).toEuclideanLin v₁⟫_ℝ - ⟪u₂, (dataGram G S).toEuclideanLin v₂⟫_ℝ =
            ⟪u₁ - u₂, (dataGram G S).toEuclideanLin v₁⟫_ℝ +
              ⟪u₂, (dataGram G S).toEuclideanLin (v₁ - v₂)⟫_ℝ := by
        rw [inner_sub_left, map_sub, inner_sub_right]
        ring
      linarith) x.toQuot y.toQuot
  conj_inner_symm x y := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    refine Submodule.Quotient.induction_on (dataNullspace G S) qx fun u ↦ ?_
    refine Submodule.Quotient.induction_on (dataNullspace G S) qy fun v ↦ ?_
    simp only [starRingEnd_apply, star_trivial]
    change ⟪v, (dataGram G S).toEuclideanLin u⟫_ℝ = ⟪u, (dataGram G S).toEuclideanLin v⟫_ℝ
    rw [Matrix.inner_toEuclideanLin_comm (posSemidef_dataGram G hS).isHermitian v u,
      real_inner_comm]
  re_inner_nonneg x := by
    rcases x with ⟨qx⟩
    refine Submodule.Quotient.induction_on (dataNullspace G S) qx fun u ↦ ?_
    change 0 ≤ ⟪u, (dataGram G S).toEuclideanLin u⟫_ℝ
    rw [← Matrix.weightedNorm_sq_of_posSemidef (posSemidef_dataGram G hS)]
    exact sq_nonneg _
  definite x hx := by
    rcases x with ⟨qx⟩
    refine Submodule.Quotient.induction_on (dataNullspace G S) qx (fun u hu ↦ ?_) hx
    change ⟪u, (dataGram G S).toEuclideanLin u⟫_ℝ = 0 at hu
    have hnull : u ∈ dataNullspace G S := (mem_dataNullspace_iff_inner_eq_zero G hS u).mpr hu
    ext
    exact (Submodule.Quotient.mk_eq_zero (dataNullspace G S)).mpr hnull
  add_left x y z := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    rcases z with ⟨qz⟩
    refine Submodule.Quotient.induction_on (dataNullspace G S) qx fun u ↦ ?_
    refine Submodule.Quotient.induction_on (dataNullspace G S) qy fun v ↦ ?_
    refine Submodule.Quotient.induction_on (dataNullspace G S) qz fun w ↦ ?_
    exact inner_add_left u v ((dataGram G S).toEuclideanLin w)
  smul_left x y r := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    refine Submodule.Quotient.induction_on (dataNullspace G S) qx fun u ↦ ?_
    refine Submodule.Quotient.induction_on (dataNullspace G S) qy fun v ↦ ?_
    simp only [starRingEnd_apply, star_trivial]
    exact real_inner_smul_left u ((dataGram G S).toEuclideanLin v) r

/-- Normed additive commutative group structure on `DataQuotientSpace G S hS`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (DataQuotientSpace G S hS) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner product space structure on `DataQuotientSpace G S hS`. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (DataQuotientSpace G S hS) :=
  InnerProductSpace.ofCore _

variable (G S hS) in
/-- Linear equivalence between `DataQuotientSpace G S hS` and
`EuclideanSpace ℝ (Fin m) ⧸ dataNullspace G S`. -/
noncomputable def toQuotLinearEquiv :
    DataQuotientSpace G S hS ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) ⧸ dataNullspace G S where
  toFun := DataQuotientSpace.toQuot
  invFun := DataQuotientSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `DataQuotientSpace.toQuotLinearEquiv`. -/
theorem toQuotLinearEquiv_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) :
    toQuotLinearEquiv G S hS =
      { toFun := DataQuotientSpace.toQuot
        invFun := DataQuotientSpace.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem toQuotLinearEquiv_apply (x : DataQuotientSpace G S hS) :
    toQuotLinearEquiv G S hS x = x.toQuot := rfl

@[simp, grind =]
theorem toQuotLinearEquiv_symm_apply (q : EuclideanSpace ℝ (Fin m) ⧸ dataNullspace G S) :
    (toQuotLinearEquiv G S hS).symm q = ⟨q⟩ := rfl

/-- Finite dimensionality of `DataQuotientSpace G S hS`. -/
noncomputable instance instFiniteDimensional : FiniteDimensional ℝ (DataQuotientSpace G S hS) :=
  (toQuotLinearEquiv G S hS).symm.finiteDimensional

/-- Completeness of `DataQuotientSpace G S hS`. -/
noncomputable instance instCompleteSpace : CompleteSpace (DataQuotientSpace G S hS) :=
  FiniteDimensional.completeSpace ℝ (DataQuotientSpace G S hS)

variable (G S hS) in
/-- Canonical quotient projection
`[·] : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] DataQuotientSpace G S hS`. -/
noncomputable def mkQuot : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] DataQuotientSpace G S hS :=
  (toQuotLinearEquiv G S hS).symm.toLinearMap.comp (dataNullspace G S).mkQ

/-- Definitional equation for `DataQuotientSpace.mkQuot`. -/
theorem mkQuot_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) :
    mkQuot G S hS =
      (toQuotLinearEquiv G S hS).symm.toLinearMap.comp (dataNullspace G S).mkQ := rfl

/-- Surjectivity of the quotient projection `DataQuotientSpace.mkQuot G S hS`. -/
theorem mkQuot_surjective : Function.Surjective (mkQuot G S hS) := fun ⟨q⟩ ↦
  Submodule.Quotient.induction_on (dataNullspace G S) q fun u ↦ ⟨u, by
    ext
    simp only [mkQuot_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      toQuotLinearEquiv_symm_apply, Submodule.mkQ_apply]⟩

/-- Equality criterion in `DataQuotientSpace G S hS`: `[u] = [v]` iff `u - v ∈ ker(M)`. -/
theorem mkQuot_eq_iff (u v : EuclideanSpace ℝ (Fin m)) :
    mkQuot G S hS u = mkQuot G S hS v ↔ u - v ∈ dataNullspace G S := by
  simp only [mkQuot_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    toQuotLinearEquiv_symm_apply, Submodule.mkQ_apply, DataQuotientSpace.mk.injEq]
  exact Submodule.Quotient.eq (dataNullspace G S)

@[simp, grind =]
theorem mkQuot_eq_zero_iff (u : EuclideanSpace ℝ (Fin m)) :
    mkQuot G S hS u = 0 ↔ u ∈ dataNullspace G S := by
  have h := mkQuot_eq_iff (G := G) (hS := hS) u 0
  rw [map_zero, sub_zero] at h
  exact h

@[simp, grind =]
theorem inner_mkQuot (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪mkQuot G S hS u, mkQuot G S hS v⟫_ℝ = ⟪u, (dataGram G S).toEuclideanLin v⟫_ℝ := rfl

/-- Squared norm formula `‖[u]‖² = ⟨u, M u⟩` on `DataQuotientSpace G S hS`. -/
theorem norm_mkQuot_sq (u : EuclideanSpace ℝ (Fin m)) :
    ‖mkQuot G S hS u‖ ^ 2 = ⟪u, (dataGram G S).toEuclideanLin u⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_mkQuot]

end DataQuotientSpace

variable {m n : ℕ}

/-- Dimension identity `dim(ℝ^m / ker(M)) = rank(M)` for any positive-semidefinite `S`. -/
theorem finrank_dataQuotientSpace_eq_rank_dataGram (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    Module.finrank ℝ (DataQuotientSpace G S hS) = (dataGram G S).rank := by
  rw [(DataQuotientSpace.toQuotLinearEquiv G S hS).finrank_eq,
    Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hq := (dataNullspace G S).finrank_quotient_add_finrank
  have hr := (dataGram G S).toEuclideanLin.finrank_range_add_finrank_ker
  rw [← dataNullspace_def] at hr
  linarith

/-- Dimension identity `dim(ℝ^m / ker(M)) = rank(G)` when `S` is positive definite. -/
theorem finrank_dataQuotientSpace (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Module.finrank ℝ (DataQuotientSpace G S hS.posSemidef) = G.rank := by
  rw [finrank_dataQuotientSpace_eq_rank_dataGram G hS.posSemidef, rank_dataGram_eq_rank G hS]

end DataQuotientSpaceSection

section IsometricCorrespondence

variable {m n : ℕ}

/-- Isometric embedding `ι : (ℝ^m / ker(M), ⟨·, ·⟩_M) →ₗᵢ[ℝ] (ℝ^n, ⟨·, ·⟩_{S⁻¹})` given by
`[u] ↦ S Gᵀ u`. -/
noncomputable def paramEmbed (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    DataQuotientSpace G S hS.posSemidef →ₗᵢ[ℝ] WeightedSpace S⁻¹ hS.inv where
  toLinearMap :=
    let raw : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] WeightedSpace S⁻¹ hS.inv :=
      (WeightedSpace.toEuclideanLinearEquiv S⁻¹ hS.inv).symm.toLinearMap.comp
        (S * Gᵀ).toEuclideanLin
    have hker : dataNullspace G S ≤ LinearMap.ker raw := fun u hu ↦ by
      rw [LinearMap.mem_ker]
      have hGt : Gᵀ.toEuclideanLin u = 0 := (mem_dataNullspace_iff_transpose G hS u).mp hu
      change (⟨(S * Gᵀ).toEuclideanLin u⟩ : WeightedSpace S⁻¹ hS.inv) = 0
      rw [Matrix.mul_toEuclideanLin_apply, hGt, map_zero]
      rfl
    (Submodule.liftQ (dataNullspace G S) raw hker).comp
      (DataQuotientSpace.toQuotLinearEquiv G S hS.posSemidef).toLinearMap
  norm_map' x := by
    obtain ⟨u, rfl⟩ := DataQuotientSpace.mkQuot_surjective x
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    have hcancel : S⁻¹ * (S * Gᵀ) = Gᵀ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSdet, Matrix.one_mul]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [DataQuotientSpace.norm_mkQuot_sq]
    conv_lhs =>
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [DataQuotientSpace.mkQuot_def]
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        DataQuotientSpace.toQuotLinearEquiv_symm_apply,
        DataQuotientSpace.toQuotLinearEquiv_apply, Submodule.mkQ_apply]
      rw [Submodule.liftQ_apply]
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        WeightedSpace.toEuclideanLinearEquiv_symm_apply]
      rw [WeightedSpace.norm_sq_eq]
    dsimp only
    rw [← Matrix.mul_toEuclideanLin_apply, hcancel, Matrix.mul_toEuclideanLin_apply,
      real_inner_comm]
    have hid := Matrix.inner_toEuclideanLin_toEuclideanLin Gᵀ S u
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      ← dataGram_def] at hid
    exact hid

@[simp, grind =]
theorem paramEmbed_mkQuot (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (u : EuclideanSpace ℝ (Fin m)) :
    paramEmbed G hS (DataQuotientSpace.mkQuot G S hS.posSemidef u) =
      ⟨(S * Gᵀ).toEuclideanLin u⟩ := by
  change ((Submodule.liftQ (dataNullspace G S) _ _).comp
    (DataQuotientSpace.toQuotLinearEquiv G S hS.posSemidef).toLinearMap)
      (DataQuotientSpace.mkQuot G S hS.posSemidef u) = _
  simp [DataQuotientSpace.mkQuot_def]

/-- Definitional equation for `Papers.arxiv_2605_20770.paramEmbed`. -/
theorem paramEmbed_def (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (x : DataQuotientSpace G S hS.posSemidef) :
    paramEmbed G hS x = ⟨(S * Gᵀ).toEuclideanLin (Quotient.out x.toQuot)⟩ := by
  have hx : DataQuotientSpace.mkQuot G S hS.posSemidef (Quotient.out x.toQuot) = x := by
    ext
    simp [DataQuotientSpace.mkQuot_def, Submodule.Quotient.mk_out]
  conv_lhs => rw [← hx]
  exact paramEmbed_mkQuot G hS (Quotient.out x.toQuot)

/-- **Isometric embedding property**: `⟨ι([u]), ι([v])⟩_{S⁻¹} = ⟨[u], [v]⟩_M`. -/
theorem inner_paramEmbed (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (x y : DataQuotientSpace G S hS.posSemidef) :
    ⟪paramEmbed G hS x, paramEmbed G hS y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (paramEmbed G hS).inner_map_map x y

/-- **Injectivity**: `ι : ℝ^m / ker(M) → ℝ^n` is injective. -/
theorem paramEmbed_injective (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : Function.Injective (paramEmbed G hS) :=
  (paramEmbed G hS).injective

/-- Image characterization `Im(ι) = range(S Gᵀ)` inside `(ℝ^n, ⟨·, ·⟩_{S⁻¹})`. -/
theorem range_paramEmbed_eq (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    LinearMap.range (paramEmbed G hS).toLinearMap =
      WeightedSpace.liftSubmodule S⁻¹ hS.inv (LinearMap.range (S * Gᵀ).toEuclideanLin) := by
  ext v
  simp only [LinearMap.mem_range, WeightedSpace.mem_liftSubmodule]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := DataQuotientSpace.mkQuot_surjective x
    change paramEmbed G hS (DataQuotientSpace.mkQuot G S hS.posSemidef u) = v at hx
    rw [paramEmbed_mkQuot] at hx
    exact ⟨u, congrArg WeightedSpace.toEuclidean hx⟩
  · refine ⟨DataQuotientSpace.mkQuot G S hS.posSemidef u, ?_⟩
    change paramEmbed G hS (DataQuotientSpace.mkQuot G S hS.posSemidef u) = v
    rw [paramEmbed_mkQuot]
    rcases v with ⟨v⟩
    exact congrArg WeightedSpace.mk hu

/-- **Parameter-space orthogonal complement**: `Im(ι)ᗮ = ker(G)` inside `(ℝ^n, ⟨·, ·⟩_{S⁻¹})`. -/
theorem orthogonal_range_paramEmbed (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (LinearMap.range (paramEmbed G hS).toLinearMap)ᗮ =
      WeightedSpace.liftSubmodule S⁻¹ hS.inv (LinearMap.ker G.toEuclideanLin) := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hcancel : S⁻¹ * (S * Gᵀ) = Gᵀ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSdet, Matrix.one_mul]
  ext v
  simp only [WeightedSpace.mem_liftSubmodule, LinearMap.mem_ker]
  refine ⟨fun hperp ↦ ?_, fun hv x hx ↦ ?_⟩
  · refine ext_inner_right ℝ fun u ↦ ?_
    have h0 := hperp _ ⟨DataQuotientSpace.mkQuot G S hS.posSemidef u, rfl⟩
    change ⟪paramEmbed G hS (DataQuotientSpace.mkQuot G S hS.posSemidef u), v⟫_ℝ = 0 at h0
    rw [paramEmbed_mkQuot, WeightedSpace.inner_def] at h0
    dsimp only at h0
    rw [Matrix.inner_toEuclideanLin_comm hS.inv.isHermitian,
      ← Matrix.mul_toEuclideanLin_apply, hcancel,
      ← Matrix.inner_toEuclideanLin_eq_inner_transpose, real_inner_comm] at h0
    simpa only [inner_zero_left] using h0
  · obtain ⟨y, hy⟩ := hx
    obtain ⟨u, rfl⟩ := DataQuotientSpace.mkQuot_surjective y
    change paramEmbed G hS (DataQuotientSpace.mkQuot G S hS.posSemidef u) = x at hy
    rw [← hy, paramEmbed_mkQuot, WeightedSpace.inner_def]
    dsimp only
    rw [Matrix.inner_toEuclideanLin_comm hS.inv.isHermitian,
      ← Matrix.mul_toEuclideanLin_apply, hcancel,
      ← Matrix.inner_toEuclideanLin_eq_inner_transpose, hv, inner_zero_right]

/-- **Parameter-space orthogonal decomposition**:
`(ℝ^n, ⟨·, ·⟩_{S⁻¹}) = Im(ι) ⊕ ker(G)`. -/
theorem isCompl_range_paramEmbed_ker (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    IsCompl (LinearMap.range (paramEmbed G hS).toLinearMap)
      (WeightedSpace.liftSubmodule S⁻¹ hS.inv (LinearMap.ker G.toEuclideanLin)) := by
  rw [← orthogonal_range_paramEmbed G hS]
  exact (LinearMap.range (paramEmbed G hS).toLinearMap).isCompl_orthogonal

/-- The exact posterior mean `x_λ` lies in the data-informed subspace `Im(ι)`. -/
theorem posteriorMean_mem_range_paramEmbed (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) :
    (⟨posteriorMean G S Γ l y⟩ : WeightedSpace S⁻¹ hS.inv) ∈
      LinearMap.range (paramEmbed G hS).toLinearMap := by
  refine ⟨DataQuotientSpace.mkQuot G S hS.posSemidef (dataVar G S Γ l y), ?_⟩
  change paramEmbed G hS (DataQuotientSpace.mkQuot G S hS.posSemidef (dataVar G S Γ l y)) = _
  rw [paramEmbed_mkQuot, ← posteriorMean_eq_dataVar G hS hΓ hl y]

private lemma nonneg_eigenvalues_of_isPencilEigenbasis_dataGram (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ V : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hV : Matrix.IsPencilEigenbasis (dataGram G S) Γ V d) (i : Fin m) :
    0 ≤ d i := by
  have hdi : d i = (fun r ↦ V r i) ⬝ᵥ (dataGram G S) *ᵥ (fun r ↦ V r i) := by
    have hentry := congr_fun₂ ((Matrix.isPencilEigenbasis_iff.mp hV).2) i i
    rw [Matrix.diagonal_apply_eq, Matrix.mul_assoc] at hentry
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct] using
      hentry.symm
  rw [hdi]
  simpa only [star_trivial] using (posSemidef_dataGram G hS).dotProduct_mulVec_nonneg _

private lemma nonneg_eigenvalues_of_isPencilEigenbasis_hessianMatrix (G : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) {Sinv V : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hV : Matrix.IsPencilEigenbasis (hessianMatrix G Γ) Sinv V d) (i : Fin n) :
    0 ≤ d i := by
  have hdi : d i = (fun r ↦ V r i) ⬝ᵥ (hessianMatrix G Γ) *ᵥ (fun r ↦ V r i) := by
    have hentry := congr_fun₂ ((Matrix.isPencilEigenbasis_iff.mp hV).2) i i
    rw [Matrix.diagonal_apply_eq, Matrix.mul_assoc] at hentry
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct] using
      hentry.symm
  rw [hdi]
  simpa only [star_trivial] using (posSemidef_hessianMatrix G hΓ).dotProduct_mulVec_nonneg _

/-- Any `Γ`-orthonormal generalized eigenbasis of `(M, Γ)` has exactly `rank(G)` positive
generalized eigenvalues. -/
theorem card_pos_isPencilEigenbasis_dataGram (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ V : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ}
    (hS : S.PosDef) (hV : Matrix.IsPencilEigenbasis (dataGram G S) Γ V d) :
    Fintype.card {i : Fin m // 0 < d i} = G.rank := by
  classical
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
  have hVtdet : IsUnit Vᵀ.det := by simpa only [Matrix.det_transpose] using hVdet
  have hrank_diag : (Matrix.diagonal d).rank = (dataGram G S).rank := by
    rw [← (Matrix.isPencilEigenbasis_iff.mp hV).2,
      Matrix.rank_mul_eq_left_of_isUnit_det V _ hVdet,
      Matrix.rank_mul_eq_right_of_isUnit_det Vᵀ _ hVtdet]
  rw [Matrix.rank_diagonal, rank_dataGram_eq_rank G hS] at hrank_diag
  rw [← hrank_diag]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  exact ⟨fun hpos ↦ hpos.ne', fun hne ↦
    lt_of_le_of_ne (nonneg_eigenvalues_of_isPencilEigenbasis_dataGram G hS.posSemidef hV i)
      hne.symm⟩

/-- Any `S⁻¹`-orthonormal generalized eigenbasis of `(H, S⁻¹)` has exactly `rank(G)` positive
generalized eigenvalues. -/
theorem card_pos_isPencilEigenbasis_hessianMatrix (G : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} {Sinv V : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hΓ : Γ.PosDef) (hV : Matrix.IsPencilEigenbasis (hessianMatrix G Γ) Sinv V d) :
    Fintype.card {i : Fin n // 0 < d i} = G.rank := by
  classical
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
  have hVtdet : IsUnit Vᵀ.det := by simpa only [Matrix.det_transpose] using hVdet
  have hrank_diag : (Matrix.diagonal d).rank = (hessianMatrix G Γ).rank := by
    rw [← (Matrix.isPencilEigenbasis_iff.mp hV).2,
      Matrix.rank_mul_eq_left_of_isUnit_det V _ hVdet,
      Matrix.rank_mul_eq_right_of_isUnit_det Vᵀ _ hVtdet]
  rw [Matrix.rank_diagonal, rank_hessianMatrix_eq_rank G hΓ] at hrank_diag
  rw [← hrank_diag]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  exact ⟨fun hpos ↦ hpos.ne', fun hne ↦
    lt_of_le_of_ne (nonneg_eigenvalues_of_isPencilEigenbasis_hessianMatrix G hΓ hV i) hne.symm⟩

/-- Transport of a nonzero generalized eigenpair of `(M, Γ)` along `ι([w]) = S Gᵀ w` to a
nonzero generalized eigenpair of `(H, S⁻¹)` with the same generalized eigenvalue `μ`. -/
theorem paramEmbed_isPencilEigenpair (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) {μ : ℝ} (hμ : μ ≠ 0) {w : Fin m → ℝ}
    (hw : Matrix.IsPencilEigenpair (dataGram G S) Γ μ w) :
    Matrix.IsPencilEigenpair (hessianMatrix G Γ) S⁻¹ μ ((S * Gᵀ) *ᵥ w) := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hΓdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  refine (Matrix.isPencilEigenpair_iff).mpr ⟨?_, ?_⟩
  · intro hv0
    have hMw : (dataGram G S) *ᵥ w = 0 := by
      rw [dataGram_def, Matrix.mul_assoc G S Gᵀ, ← Matrix.mulVec_mulVec w G (S * Gᵀ), hv0,
        Matrix.mulVec_zero]
    rw [hw.mulVec_eq] at hMw
    have hΓw : Γ *ᵥ w = 0 := smul_eq_zero.mp hMw |>.resolve_left hμ
    have hw0 : w = 0 := by
      have h1 := congrArg (Γ⁻¹ *ᵥ ·) hΓw
      rw [Matrix.mulVec_mulVec w Γ⁻¹ Γ, Matrix.nonsing_inv_mul Γ hΓdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    exact hw.ne_zero hw0
  · calc hessianMatrix G Γ *ᵥ ((S * Gᵀ) *ᵥ w)
        = Gᵀ *ᵥ (Γ⁻¹ *ᵥ ((dataGram G S) *ᵥ w)) := by
            rw [hessianMatrix_def, dataGram_def,
              ← Matrix.mulVec_mulVec ((S * Gᵀ) *ᵥ w) (Gᵀ * Γ⁻¹) G,
              Matrix.mulVec_mulVec w G (S * Gᵀ), ← Matrix.mul_assoc G S Gᵀ,
              ← Matrix.mulVec_mulVec ((G * S * Gᵀ) *ᵥ w) Gᵀ Γ⁻¹]
      _ = Gᵀ *ᵥ (Γ⁻¹ *ᵥ (μ • (Γ *ᵥ w))) := by rw [hw.mulVec_eq]
      _ = μ • (Gᵀ *ᵥ w) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec w Γ⁻¹ Γ,
              Matrix.nonsing_inv_mul Γ hΓdet, Matrix.one_mulVec]
      _ = μ • (S⁻¹ *ᵥ ((S * Gᵀ) *ᵥ w)) := by
            rw [Matrix.mulVec_mulVec w S⁻¹ (S * Gᵀ), ← Matrix.mul_assoc S⁻¹ S Gᵀ,
              Matrix.nonsing_inv_mul S hSdet, Matrix.one_mul]

/-- Inverse transport of a nonzero generalized eigenpair of `(H, S⁻¹)` to `(M, Γ)`. -/
theorem inv_paramEmbed_isPencilEigenpair (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) {μ : ℝ} (hμ : μ ≠ 0) {v : Fin n → ℝ}
    (hv : Matrix.IsPencilEigenpair (hessianMatrix G Γ) S⁻¹ μ v) :
    Matrix.IsPencilEigenpair (dataGram G S) Γ μ (μ⁻¹ • (Γ⁻¹ *ᵥ (G *ᵥ v))) := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hΓdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  refine (Matrix.isPencilEigenpair_iff).mpr ⟨?_, ?_⟩
  · intro hw0
    have hΓw : Γ⁻¹ *ᵥ (G *ᵥ v) = 0 := smul_eq_zero.mp hw0 |>.resolve_left (inv_ne_zero hμ)
    have hGv : G *ᵥ v = 0 := by
      have h1 := congrArg (Γ *ᵥ ·) hΓw
      rw [Matrix.mulVec_mulVec (G *ᵥ v) Γ Γ⁻¹, Matrix.mul_nonsing_inv Γ hΓdet,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have hHv : hessianMatrix G Γ *ᵥ v = 0 := by
      rw [hessianMatrix_def, ← Matrix.mulVec_mulVec v (Gᵀ * Γ⁻¹) G, hGv, Matrix.mulVec_zero]
    rw [hv.mulVec_eq] at hHv
    have hSv : S⁻¹ *ᵥ v = 0 := smul_eq_zero.mp hHv |>.resolve_left hμ
    have hv0 : v = 0 := by
      have h1 := congrArg (S *ᵥ ·) hSv
      rw [Matrix.mulVec_mulVec v S S⁻¹, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    exact hv.ne_zero hv0
  · have hstep : dataGram G S *ᵥ (Γ⁻¹ *ᵥ (G *ᵥ v)) = μ • (G *ᵥ v) := by
      calc dataGram G S *ᵥ (Γ⁻¹ *ᵥ (G *ᵥ v))
          = (G * S) *ᵥ (Gᵀ *ᵥ (Γ⁻¹ *ᵥ (G *ᵥ v))) := by
              rw [dataGram_def, ← Matrix.mulVec_mulVec (Γ⁻¹ *ᵥ (G *ᵥ v)) (G * S) Gᵀ]
        _ = (G * S) *ᵥ (hessianMatrix G Γ *ᵥ v) := by
              rw [hessianMatrix_def, Matrix.mulVec_mulVec (G *ᵥ v) Gᵀ Γ⁻¹,
                Matrix.mulVec_mulVec v (Gᵀ * Γ⁻¹) G]
        _ = (G * S) *ᵥ (μ • (S⁻¹ *ᵥ v)) := by rw [hv.mulVec_eq]
        _ = μ • ((G * (S * S⁻¹)) *ᵥ v) := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec v (G * S) S⁻¹, Matrix.mul_assoc G S S⁻¹]
        _ = μ • (G *ᵥ v) := by rw [Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one]
    calc dataGram G S *ᵥ (μ⁻¹ • (Γ⁻¹ *ᵥ (G *ᵥ v)))
        = μ⁻¹ • (dataGram G S *ᵥ (Γ⁻¹ *ᵥ (G *ᵥ v))) := Matrix.mulVec_smul _ _ _
      _ = μ⁻¹ • (μ • (G *ᵥ v)) := by rw [hstep]
      _ = G *ᵥ v := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ • (Γ *ᵥ (μ⁻¹ • (Γ⁻¹ *ᵥ (G *ᵥ v)))) := by
            rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul,
              Matrix.mulVec_mulVec (G *ᵥ v) Γ Γ⁻¹, Matrix.mul_nonsing_inv Γ hΓdet,
              Matrix.one_mulVec]

/-- **One-to-one spectral correspondence** between nonzero generalized eigenpairs of `(M, Γ)`
and `(H, S⁻¹)` for any nonzero eigenvalue `μ ≠ 0`. -/
noncomputable def pencilEigenpairEquiv (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) {μ : ℝ} (hμ : μ ≠ 0) :
    {w : Fin m → ℝ // Matrix.IsPencilEigenpair (dataGram G S) Γ μ w} ≃
      {v : Fin n → ℝ // Matrix.IsPencilEigenpair (hessianMatrix G Γ) S⁻¹ μ v} where
  toFun w := ⟨(S * Gᵀ) *ᵥ w.1, paramEmbed_isPencilEigenpair G hS hΓ hμ w.2⟩
  invFun v := ⟨μ⁻¹ • (Γ⁻¹ *ᵥ (G *ᵥ v.1)), inv_paramEmbed_isPencilEigenpair G hS hΓ hμ v.2⟩
  left_inv w := by
    have hΓdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
    refine Subtype.ext ?_
    dsimp only
    calc μ⁻¹ • (Γ⁻¹ *ᵥ (G *ᵥ ((S * Gᵀ) *ᵥ w.1)))
        = μ⁻¹ • (Γ⁻¹ *ᵥ ((dataGram G S) *ᵥ w.1)) := by
            rw [Matrix.mulVec_mulVec w.1 G (S * Gᵀ), ← Matrix.mul_assoc G S Gᵀ, ← dataGram_def]
      _ = μ⁻¹ • (Γ⁻¹ *ᵥ (μ • (Γ *ᵥ w.1))) := by rw [w.2.mulVec_eq]
      _ = w.1 := by
            rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
              Matrix.mulVec_mulVec w.1 Γ⁻¹ Γ, Matrix.nonsing_inv_mul Γ hΓdet, Matrix.one_mulVec]
  right_inv v := by
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    refine Subtype.ext ?_
    dsimp only
    calc (S * Gᵀ) *ᵥ (μ⁻¹ • (Γ⁻¹ *ᵥ (G *ᵥ v.1)))
        = μ⁻¹ • ((S * (Gᵀ * Γ⁻¹ * G)) *ᵥ v.1) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec (G *ᵥ v.1) (S * Gᵀ) Γ⁻¹,
              Matrix.mulVec_mulVec v.1 ((S * Gᵀ) * Γ⁻¹) G, Matrix.mul_assoc S Gᵀ Γ⁻¹,
              Matrix.mul_assoc S (Gᵀ * Γ⁻¹) G]
      _ = μ⁻¹ • (S *ᵥ (hessianMatrix G Γ *ᵥ v.1)) := by
            rw [← hessianMatrix_def, ← Matrix.mulVec_mulVec v.1 S (hessianMatrix G Γ)]
      _ = μ⁻¹ • (S *ᵥ (μ • (S⁻¹ *ᵥ v.1))) := by rw [v.2.mulVec_eq]
      _ = v.1 := by
            rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
              Matrix.mulVec_mulVec v.1 S S⁻¹, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mulVec]

/-- Definitional equation for `Papers.arxiv_2605_20770.pencilEigenpairEquiv`. -/
theorem pencilEigenpairEquiv_def (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) {μ : ℝ} (hμ : μ ≠ 0) :
    pencilEigenpairEquiv G hS hΓ hμ =
      { toFun := fun w ↦ ⟨(S * Gᵀ) *ᵥ w.1, paramEmbed_isPencilEigenpair G hS hΓ hμ w.2⟩
        invFun := fun v ↦
          ⟨μ⁻¹ • (Γ⁻¹ *ᵥ (G *ᵥ v.1)), inv_paramEmbed_isPencilEigenpair G hS hΓ hμ v.2⟩
        left_inv := fun w ↦ (pencilEigenpairEquiv G hS hΓ hμ).left_inv w
        right_inv := fun v ↦ (pencilEigenpairEquiv G hS hΓ hμ).right_inv v } := rfl

@[simp, grind =]
theorem pencilEigenpairEquiv_apply (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) {μ : ℝ} (hμ : μ ≠ 0)
    (w : {w : Fin m → ℝ // Matrix.IsPencilEigenpair (dataGram G S) Γ μ w}) :
    (pencilEigenpairEquiv G hS hΓ hμ w).1 = (S * Gᵀ) *ᵥ w.1 := rfl

@[simp, grind =]
theorem pencilEigenpairEquiv_symm_apply (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) {μ : ℝ} (hμ : μ ≠ 0)
    (v : {v : Fin n → ℝ // Matrix.IsPencilEigenpair (hessianMatrix G Γ) S⁻¹ μ v}) :
    ((pencilEigenpairEquiv G hS hΓ hμ).symm v).1 = μ⁻¹ • (Γ⁻¹ *ᵥ (G *ᵥ v.1)) := rfl

/-- `ι` preserves inner products and hence sends any `M`-orthonormal family of generalized
eigenvectors of `(M, Γ)` to an `S⁻¹`-orthonormal family of generalized eigenvectors of `(H, S⁻¹)`.
-/
theorem paramEmbed_orthonormal_of_dataGram_orthonormal {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {w : ι → Fin m → ℝ}
    (hortho : ∀ i j, w i ⬝ᵥ (dataGram G S) *ᵥ w j = if i = j then 1 else 0) :
    Orthonormal ℝ (fun i ↦ paramEmbed G hS (DataQuotientSpace.mkQuot G S hS.posSemidef
      (WithLp.toLp 2 (w i)))) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  rw [inner_paramEmbed, DataQuotientSpace.inner_mkQuot]
  simpa only [Matrix.toEuclideanCLM_apply] using
    (Matrix.inner_toEuclideanCLM (dataGram G S) (WithLp.toLp 2 (w i))
      (WithLp.toLp 2 (w j))).trans (hortho i j)

/-- Existence of a `rank(G)`-element family of nonzero `M`-orthonormal generalized eigenpairs
`{(μ_k, w_k)}` of `(M, Γ)` with `μ_k > 0`. -/
theorem exists_dataGram_orthonormal_eigenpairs (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) :
    ∃ (μ : Fin G.rank → ℝ) (w : Fin G.rank → Fin m → ℝ),
      (∀ k, 0 < μ k) ∧
      (∀ k, Matrix.IsPencilEigenpair (dataGram G S) Γ (μ k) (w k)) ∧
      (∀ k l, w k ⬝ᵥ (dataGram G S) *ᵥ w l = if k = l then 1 else 0) := by
  classical
  have hMsym : (dataGram G S).IsSymm := by
    have hH := (posSemidef_dataGram G hS.posSemidef).isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  obtain ⟨V, d, hVd, -⟩ := Matrix.PosDef.exists_isPencilEigenbasis hΓ hMsym
  have hcard : Fintype.card {i : Fin m // 0 < d i} = G.rank :=
    card_pos_isPencilEigenbasis_dataGram G hS hVd
  let e : Fin G.rank ≃ {i : Fin m // 0 < d i} := (Fintype.equivFinOfCardEq hcard).symm
  let μ : Fin G.rank → ℝ := fun k ↦ d (e k).1
  let w : Fin G.rank → Fin m → ℝ := fun k ↦ (Real.sqrt (d (e k).1))⁻¹ • fun r ↦ V r (e k).1
  refine ⟨μ, w, fun k ↦ (e k).2, fun k ↦ ?_, fun k l ↦ ?_⟩
  · have hpos : 0 < d (e k).1 := (e k).2
    have hsne : (Real.sqrt (d (e k).1))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
    have hcol := hVd.isPencilEigenpair (e k).1
    refine (Matrix.isPencilEigenpair_iff).mpr ⟨smul_ne_zero hsne hcol.ne_zero, ?_⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm, hcol.mulVec_eq]
  · have hpk : 0 < d (e k).1 := (e k).2
    have hcol_eig := (hVd.isPencilEigenpair (e l).1).mulVec_eq
    have hcol_ortho := hVd.col_dotProduct_mulVec_col (e k).1 (e l).1
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hcol_eig, dotProduct_smul, hcol_ortho,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, mul_one]
      calc (Real.sqrt (d (e k).1))⁻¹ * ((Real.sqrt (d (e k).1))⁻¹ * d (e k).1)
          = ((Real.sqrt (d (e k).1)) ^ 2)⁻¹ * d (e k).1 := by ring
        _ = (d (e k).1)⁻¹ * d (e k).1 := by rw [Real.sq_sqrt hpk.le]
        _ = 1 := inv_mul_cancel₀ hpk.ne'
    · have hene : (e k).1 ≠ (e l).1 := fun h ↦ hkl (e.injective (Subtype.ext h))
      simp [hkl, hene]

/-- **Spectral modal reconstruction of `H`**: for any `rank(G)`-element `M`-orthonormal family
`{(μ_k, w_k)}` of positive generalized eigenpairs of `(M, Γ)`, the full Gauss--Newton Hessian
equals `Gᵀ (∑ k, μ_k w_k w_kᵀ) G`. -/
theorem hessianMatrix_eq_sum_of_dataGram_orthonormal_eigenpairs (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) {μ : Fin G.rank → ℝ} {w : Fin G.rank → Fin m → ℝ}
    (hμ : ∀ k, 0 < μ k) (heig : ∀ k, Matrix.IsPencilEigenpair (dataGram G S) Γ (μ k) (w k))
    (hortho : ∀ k l, w k ⬝ᵥ (dataGram G S) *ᵥ w l = if k = l then 1 else 0) :
    hessianMatrix G Γ =
      Gᵀ * (∑ k : Fin G.rank, μ k • Matrix.vecMulVec (w k) (w k)) * G := by
  classical
  let q : Fin G.rank → WeightedSpace S⁻¹ hS.inv :=
    fun k ↦ paramEmbed G hS (DataQuotientSpace.mkQuot G S hS.posSemidef (WithLp.toLp 2 (w k)))
  have hq_ortho : Orthonormal ℝ q := paramEmbed_orthonormal_of_dataGram_orthonormal G hS hortho
  have hq_range : ∀ k, q k ∈ LinearMap.range (paramEmbed G hS).toLinearMap :=
    fun k ↦ ⟨_, rfl⟩
  have hspan_le : Submodule.span ℝ (Set.range q) ≤
      LinearMap.range (paramEmbed G hS).toLinearMap :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hq_range)
  have hfin_range :
      Module.finrank ℝ (LinearMap.range (paramEmbed G hS).toLinearMap) = G.rank := by
    rw [LinearMap.finrank_range_of_inj (paramEmbed_injective G hS),
      finrank_dataQuotientSpace G hS]
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range q)) = G.rank := by
    rw [finrank_span_eq_card hq_ortho.linearIndependent, Fintype.card_fin]
  have hspan_eq :
      Submodule.span ℝ (Set.range q) = LinearMap.range (paramEmbed G hS).toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfin_span, hfin_range])
  let target : Matrix (Fin n) (Fin n) ℝ :=
    Gᵀ * (∑ k : Fin G.rank, μ k • Matrix.vecMulVec (w k) (w k)) * G
  have hlin_eq : (hessianMatrix G Γ).toEuclideanLin = target.toEuclideanLin := by
    ext1 x
    have hsplit := Submodule.codisjoint_iff_exists_add_eq.mp
      (isCompl_range_paramEmbed_ker G hS).codisjoint (⟨x⟩ : WeightedSpace S⁻¹ hS.inv)
    obtain ⟨x₁, x₂, hx₁, hx₂, hxsum⟩ := hsplit
    have hx_split : x = x₁.toEuclidean + x₂.toEuclidean := by
      have := congrArg WeightedSpace.toEuclidean hxsum
      simpa only [WeightedSpace.toEuclidean_add] using this.symm
    have hker_zero :
        (hessianMatrix G Γ).toEuclideanLin x₂.toEuclidean =
          target.toEuclideanLin x₂.toEuclidean := by
      have hx₂_ker : G.toEuclideanLin x₂.toEuclidean = 0 := by
        rwa [WeightedSpace.mem_liftSubmodule, LinearMap.mem_ker] at hx₂
      rw [hessianMatrix_def, Matrix.mul_toEuclideanLin_apply, Matrix.mul_toEuclideanLin_apply,
        hx₂_ker, map_zero, map_zero]
      dsimp only [target]
      rw [Matrix.mul_toEuclideanLin_apply, hx₂_ker, map_zero]
    have hgen_eq : ∀ k : Fin G.rank,
        (hessianMatrix G Γ).toEuclideanLin (q k).toEuclidean =
          target.toEuclideanLin (q k).toEuclidean := by
      intro k
      apply WithLp.ofLp_injective 2
      change (hessianMatrix G Γ) *ᵥ (q k).toEuclidean.ofLp =
        target *ᵥ (q k).toEuclidean.ofLp
      have hqk_vec : (q k).toEuclidean.ofLp = (S * Gᵀ) *ᵥ w k := by
        dsimp only [q]
        rw [paramEmbed_mkQuot]
        rfl
      have heig_v := (paramEmbed_isPencilEigenpair G hS hΓ (hμ k).ne' (heig k)).mulVec_eq
      rw [← hqk_vec] at heig_v
      have hGq : G *ᵥ (q k).toEuclidean.ofLp = (dataGram G S) *ᵥ w k := by
        rw [hqk_vec, Matrix.mulVec_mulVec (w k) G (S * Gᵀ), ← Matrix.mul_assoc G S Gᵀ,
          ← dataGram_def]
      have hsum_apply :
          (∑ j : Fin G.rank, μ j • Matrix.vecMulVec (w j) (w j)) *ᵥ ((dataGram G S) *ᵥ w k) =
            μ k • w k := by
        rw [Matrix.sum_mulVec]
        have hterm : ∀ j : Fin G.rank,
            (μ j • Matrix.vecMulVec (w j) (w j)) *ᵥ ((dataGram G S) *ᵥ w k) =
              if j = k then μ k • w k else 0 := fun j ↦ by
          rw [Matrix.smul_mulVec]
          have hv : Matrix.vecMulVec (w j) (w j) *ᵥ ((dataGram G S) *ᵥ w k) =
              (w j ⬝ᵥ (dataGram G S) *ᵥ w k) • w j := by
            ext p
            change (∑ i, Matrix.vecMulVec (w j) (w j) p i * ((dataGram G S) *ᵥ w k) i) =
              (w j ⬝ᵥ (dataGram G S) *ᵥ w k) * w j p
            rw [dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.vecMulVec_apply]
            ring
          rw [hv, hortho j k]
          split_ifs with hjk
          · subst hjk; simp
          · simp
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
      have hSinv_q : S⁻¹ *ᵥ (q k).toEuclidean.ofLp = Gᵀ *ᵥ w k := by
        rw [hqk_vec, Matrix.mulVec_mulVec (w k) S⁻¹ (S * Gᵀ), ← Matrix.mul_assoc S⁻¹ S Gᵀ,
          Matrix.nonsing_inv_mul S hSdet, Matrix.one_mul]
      calc (hessianMatrix G Γ) *ᵥ (q k).toEuclidean.ofLp
          = μ k • (S⁻¹ *ᵥ (q k).toEuclidean.ofLp) := heig_v
        _ = μ k • (Gᵀ *ᵥ w k) := by rw [hSinv_q]
        _ = Gᵀ *ᵥ (μ k • w k) := (Matrix.mulVec_smul Gᵀ (μ k) (w k)).symm
        _ = target *ᵥ (q k).toEuclidean.ofLp := by
              dsimp only [target]
              rw [← Matrix.mulVec_mulVec (q k).toEuclidean.ofLp (Gᵀ * _) G,
                ← Matrix.mulVec_mulVec (G *ᵥ (q k).toEuclidean.ofLp) Gᵀ _,
                hGq, hsum_apply]
    have hspan_eq_fn : ∀ z ∈ Submodule.span ℝ (Set.range q),
        (hessianMatrix G Γ).toEuclideanLin z.toEuclidean =
          target.toEuclideanLin z.toEuclidean := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ hy =>
          rcases hy with ⟨k, rfl⟩
          exact hgen_eq k
      | zero => simp
      | add y w _ _ hy hw =>
          change (hessianMatrix G Γ).toEuclideanLin (y.toEuclidean + w.toEuclidean) =
            target.toEuclideanLin (y.toEuclidean + w.toEuclidean)
          rw [map_add, map_add, hy, hw]
      | smul c y _ hy =>
          change (hessianMatrix G Γ).toEuclideanLin (c • y.toEuclidean) =
            target.toEuclideanLin (c • y.toEuclidean)
          rw [map_smul, map_smul, hy]
    have hx₁_eq := hspan_eq_fn x₁ (hspan_eq.symm ▸ hx₁)
    rw [hx_split, map_add, map_add, hx₁_eq, hker_zero]
  exact Matrix.toEuclideanLin.injective hlin_eq

end IsometricCorrespondence

section DataForwardOperator

variable {m n : ℕ}

/-- Data-space forward operator `𝒯 : (ℝ^m / ker(M), ⟨·, ·⟩_M) →ₗ[ℝ] (ℝ^m, ⟨·, ·⟩_{Γ⁻¹})` defined
by `𝒯([u]) = M u`. -/
noncomputable def dataForward (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) :
    DataQuotientSpace G S hS →ₗ[ℝ] WeightedSpace Γ⁻¹ hΓ.inv :=
  let raw : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] WeightedSpace Γ⁻¹ hΓ.inv :=
    (WeightedSpace.toEuclideanLinearEquiv Γ⁻¹ hΓ.inv).symm.toLinearMap.comp
      (dataGram G S).toEuclideanLin
  have hker : dataNullspace G S ≤ LinearMap.ker raw := fun u hu ↦ by
    rw [LinearMap.mem_ker]
    change (⟨(dataGram G S).toEuclideanLin u⟩ : WeightedSpace Γ⁻¹ hΓ.inv) = 0
    rw [(mem_dataNullspace_iff G S u).mp hu]
    rfl
  (Submodule.liftQ (dataNullspace G S) raw hker).comp
    (DataQuotientSpace.toQuotLinearEquiv G S hS).toLinearMap

@[simp, grind =]
theorem dataForward_mkQuot (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (u : EuclideanSpace ℝ (Fin m)) :
    dataForward G hS hΓ (DataQuotientSpace.mkQuot G S hS u) =
      ⟨(dataGram G S).toEuclideanLin u⟩ := by
  change ((Submodule.liftQ (dataNullspace G S) _ _).comp
    (DataQuotientSpace.toQuotLinearEquiv G S hS).toLinearMap)
      (DataQuotientSpace.mkQuot G S hS u) = _
  simp [DataQuotientSpace.mkQuot_def]

/-- Definitional equation for `Papers.arxiv_2605_20770.dataForward`. -/
theorem dataForward_def (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (x : DataQuotientSpace G S hS) :
    dataForward G hS hΓ x = ⟨(dataGram G S).toEuclideanLin (Quotient.out x.toQuot)⟩ := by
  have hx : DataQuotientSpace.mkQuot G S hS (Quotient.out x.toQuot) = x := by
    ext
    simp [DataQuotientSpace.mkQuot_def, Submodule.Quotient.mk_out]
  conv_lhs => rw [← hx]
  exact dataForward_mkQuot G hS hΓ (Quotient.out x.toQuot)

/-- **Explicit adjoint formula**: `𝒯^* p = [Γ⁻¹ p]` for all `p : WeightedSpace Γ⁻¹ hΓ.inv`. -/
theorem adjoint_dataForward (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (p : WeightedSpace Γ⁻¹ hΓ.inv) :
    LinearMap.adjoint (dataForward G hS hΓ) p =
      DataQuotientSpace.mkQuot G S hS (Γ⁻¹.toEuclideanLin p.toEuclidean) := by
  refine ext_inner_right ℝ fun x ↦ ?_
  obtain ⟨u, rfl⟩ := DataQuotientSpace.mkQuot_surjective x
  rw [LinearMap.adjoint_inner_left, dataForward_mkQuot, DataQuotientSpace.inner_mkQuot,
    WeightedSpace.inner_def]
  dsimp only
  rw [Matrix.inner_toEuclideanLin_comm hΓ.inv.isHermitian,
    Matrix.inner_toEuclideanLin_comm (posSemidef_dataGram G hS).isHermitian]

/-- Action of `𝒯^* ∘ₗ 𝒯` on `[u]`: `𝒯^*(𝒯([u])) = [Γ⁻¹ M u]`. -/
theorem adjoint_dataForward_comp_dataForward_mkQuot (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (u : EuclideanSpace ℝ (Fin m)) :
    (LinearMap.adjoint (dataForward G hS hΓ) ∘ₗ dataForward G hS hΓ)
        (DataQuotientSpace.mkQuot G S hS u) =
      DataQuotientSpace.mkQuot G S hS ((Γ⁻¹ * dataGram G S).toEuclideanLin u) := by
  rw [LinearMap.comp_apply, dataForward_mkQuot, adjoint_dataForward,
    Matrix.mul_toEuclideanLin_apply]

/-- Action of `𝒯 ∘ₗ 𝒯^*` on `p`: `𝒯(𝒯^*(p)) = M Γ⁻¹ p`. -/
theorem dataForward_comp_adjoint_dataForward_apply (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (p : WeightedSpace Γ⁻¹ hΓ.inv) :
    (dataForward G hS hΓ ∘ₗ LinearMap.adjoint (dataForward G hS hΓ)) p =
      ⟨(dataGram G S * Γ⁻¹).toEuclideanLin p.toEuclidean⟩ := by
  rw [LinearMap.comp_apply, adjoint_dataForward, dataForward_mkQuot,
    Matrix.mul_toEuclideanLin_apply]

/-- Normal equation characterization of `[z_λ]` via `𝒯`:
`(𝒯^* ∘ₗ 𝒯 + l • id) [z_λ] = 𝒯^* ⟨y⟩`. -/
theorem dataForward_tikhonov_eq (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) {l : ℝ} (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) :
    (LinearMap.adjoint (dataForward G hS hΓ) ∘ₗ dataForward G hS hΓ +
        l • (LinearMap.id : DataQuotientSpace G S hS →ₗ[ℝ] _))
        (DataQuotientSpace.mkQuot G S hS (dataVar G S Γ l y)) =
      LinearMap.adjoint (dataForward G hS hΓ) ⟨y⟩ := by
  have hA : (dataGram G S + l • Γ).PosDef := posDef_dataGram_add_smul G hS hΓ hl
  have hAdet : IsUnit (dataGram G S + l • Γ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hid :
      (dataGram G S + l • Γ).toEuclideanLin (dataVar G S Γ l y) = y := by
    rw [dataVar_def, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hAdet]
    simp [Matrix.toEuclideanLin]
  have hΓdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    adjoint_dataForward_comp_dataForward_mkQuot, adjoint_dataForward, ← map_smul, ← map_add]
  dsimp only
  congr 1
  calc (Γ⁻¹ * dataGram G S).toEuclideanLin (dataVar G S Γ l y) + l • dataVar G S Γ l y
      = Γ⁻¹.toEuclideanLin ((dataGram G S).toEuclideanLin (dataVar G S Γ l y)) +
          (Γ⁻¹ * (l • Γ)).toEuclideanLin (dataVar G S Γ l y) := by
            rw [Matrix.mul_toEuclideanLin_apply, Matrix.mul_smul, Matrix.nonsing_inv_mul Γ hΓdet,
              map_smul, LinearMap.smul_apply,
              show (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin = LinearMap.id by
                simp [Matrix.toEuclideanLin],
              LinearMap.id_apply]
    _ = Γ⁻¹.toEuclideanLin ((dataGram G S + l • Γ).toEuclideanLin (dataVar G S Γ l y)) := by
            rw [Matrix.mul_toEuclideanLin_apply, map_add, LinearMap.add_apply, map_add]
    _ = Γ⁻¹.toEuclideanLin y := by rw [hid]

end DataForwardOperator

section LISApproximation

variable {m n r : ℕ}

private lemma vecMulVec_mulVec_sq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) :
    Matrix.vecMulVec (A *ᵥ v) (A *ᵥ v) = A * Matrix.vecMulVec v v * Aᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct]
  rw [Finset.sum_mul]
  conv_lhs => arg 2; ext a; rw [Finset.mul_sum]
  conv_rhs => arg 2; ext b; rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma vecMulVec_mul_matrix_mul_vecMulVec {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (u v : Fin p → ℝ) :
    Matrix.vecMulVec u u * B * Matrix.vecMulVec v v =
      (u ⬝ᵥ B *ᵥ v) • Matrix.vecMulVec u v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Rank-`r` LIS approximation of `H` in parameter-space coordinates:
`H_r = S⁻¹ (∑ i, μ_i w_i w_iᵀ) S⁻¹`. -/
noncomputable def lisParamHessian (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin r → ℝ)
    (w : Fin r → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S⁻¹ * (∑ i : Fin r, μ i • Matrix.vecMulVec (w i) (w i)) * S⁻¹

/-- Definitional equation for `Papers.arxiv_2605_20770.lisParamHessian`. -/
theorem lisParamHessian_def (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin r → ℝ)
    (w : Fin r → Fin n → ℝ) :
    lisParamHessian S μ w = S⁻¹ * (∑ i : Fin r, μ i • Matrix.vecMulVec (w i) (w i)) * S⁻¹ :=
  rfl

/-- Rank-`r` data-space approximation of `H`:
`H_r = Gᵀ (∑ i, μ_i \hat{w}_i \hat{w}_iᵀ) G`. -/
noncomputable def lisDataHessian (G : Matrix (Fin m) (Fin n) ℝ) (μ : Fin r → ℝ)
    (wHat : Fin r → Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Gᵀ * (∑ i : Fin r, μ i • Matrix.vecMulVec (wHat i) (wHat i)) * G

/-- Definitional equation for `Papers.arxiv_2605_20770.lisDataHessian`. -/
theorem lisDataHessian_def (G : Matrix (Fin m) (Fin n) ℝ) (μ : Fin r → ℝ)
    (wHat : Fin r → Fin m → ℝ) :
    lisDataHessian G μ wHat = Gᵀ * (∑ i : Fin r, μ i • Matrix.vecMulVec (wHat i) (wHat i)) * G :=
  rfl

/-- LIS-based low-rank approximate posterior covariance `C_λ^{(r)} = (H_r + λ S⁻¹)⁻¹`. -/
noncomputable def lisPosteriorCov (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin r → ℝ)
    (w : Fin r → Fin n → ℝ) (l : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (lisParamHessian S μ w + l • S⁻¹)⁻¹

/-- Definitional equation for `Papers.arxiv_2605_20770.lisPosteriorCov`. -/
theorem lisPosteriorCov_def (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin r → ℝ)
    (w : Fin r → Fin n → ℝ) (l : ℝ) :
    lisPosteriorCov S μ w l = (lisParamHessian S μ w + l • S⁻¹)⁻¹ := rfl

private lemma posSemidef_sum_smul_vecMulVec {p k : ℕ} {μ : Fin k → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (v : Fin k → Fin p → ℝ) :
    (∑ i : Fin k, μ i • Matrix.vecMulVec (v i) (v i)).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  have hvv : Matrix.vecMulVec (v i) (v i) =
      Matrix.of (fun a (_ : Fin 1) ↦ v i a) *
        (Matrix.of (fun a (_ : Fin 1) ↦ v i a))ᴴ := by
    ext a b
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [hvv]
  simpa only [Matrix.mul_one] using
    ((Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef).mul_mul_conjTranspose_same
      (Matrix.of fun a (_ : Fin 1) ↦ v i a)).smul (hμ i)

/-- The LIS parameter-space Hessian `H_r` is positive semidefinite for `S ≻ 0` and `μ_i ≥ 0`. -/
theorem posSemidef_lisParamHessian {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {μ : Fin r → ℝ} (hμ : ∀ i, 0 ≤ μ i) (w : Fin r → Fin n → ℝ) :
    (lisParamHessian S μ w).PosSemidef := by
  rw [lisParamHessian_def]
  have hSinv_sym : S⁻¹ᴴ = S⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian).eq
  have hmat :
      S⁻¹ * (∑ i : Fin r, μ i • Matrix.vecMulVec (w i) (w i)) * S⁻¹ =
        S⁻¹ * (∑ i : Fin r, μ i • Matrix.vecMulVec (w i) (w i)) * S⁻¹ᴴ := by
    rw [hSinv_sym]
  rw [hmat]
  exact (posSemidef_sum_smul_vecMulVec hμ w).mul_mul_conjTranspose_same S⁻¹

/-- The data-space Hessian approximation is positive semidefinite for `μ_i ≥ 0`. -/
theorem posSemidef_lisDataHessian (G : Matrix (Fin m) (Fin n) ℝ) {μ : Fin r → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (wHat : Fin r → Fin m → ℝ) :
    (lisDataHessian G μ wHat).PosSemidef := by
  rw [lisDataHessian_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_sum_smul_vecMulVec hμ wHat).conjTranspose_mul_mul_same G

/-- The LIS approximate posterior covariance `C_λ^{(r)}` is positive definite for `S ≻ 0`,
`μ_i ≥ 0`, and `l > 0`. -/
theorem posDef_lisPosteriorCov {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {μ : Fin r → ℝ} (hμ : ∀ i, 0 ≤ μ i) (w : Fin r → Fin n → ℝ) {l : ℝ} (hl : 0 < l) :
    (lisPosteriorCov S μ w l).PosDef := by
  rw [lisPosteriorCov_def, add_comm]
  exact (hS.inv.smul hl).add_posSemidef (posSemidef_lisParamHessian hS hμ w) |>.inv

/-- Equivalence between parameter-space and data-space representations of `H_r` when
`w_i = S Gᵀ \hat{w}_i`. -/
theorem lisParamHessian_eq_lisDataHessian (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (μ : Fin r → ℝ) (wHat : Fin r → Fin m → ℝ) :
    lisParamHessian S μ (fun i ↦ (S * Gᵀ) *ᵥ wHat i) = lisDataHessian G μ wHat := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSsym : Sᵀ = S := (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq
  have hSG_t : (S * Gᵀ)ᵀ = G * S := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hSsym]
  have hsum :
      ∑ i : Fin r, μ i • Matrix.vecMulVec ((S * Gᵀ) *ᵥ wHat i) ((S * Gᵀ) *ᵥ wHat i) =
        (S * Gᵀ) * (∑ i : Fin r, μ i • Matrix.vecMulVec (wHat i) (wHat i)) * (G * S) := by
    simp_rw [vecMulVec_mulVec_sq (S * Gᵀ), hSG_t, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [lisParamHessian_def, lisDataHessian_def, hsum]
  calc S⁻¹ * ((S * Gᵀ) * (∑ i : Fin r, μ i • Matrix.vecMulVec (wHat i) (wHat i)) * (G * S)) *
          S⁻¹
      = (S⁻¹ * S * Gᵀ) * (∑ i : Fin r, μ i • Matrix.vecMulVec (wHat i) (wHat i)) *
          (G * (S * S⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = Gᵀ * (∑ i : Fin r, μ i • Matrix.vecMulVec (wHat i) (wHat i)) * G := by
          rw [Matrix.nonsing_inv_mul S hSdet, Matrix.one_mul, Matrix.mul_nonsing_inv S hSdet,
            Matrix.mul_one]

/-- Optimal rank-`r` update representation of the LIS posterior covariance:
`C_λ^{(r)} = λ⁻¹ S - ∑ i, (μ_i / (λ (λ + μ_i))) w_i w_iᵀ` for `S⁻¹`-orthonormal `{w_i}`. -/
theorem lisPosteriorCov_eq_sub_sum {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {l : ℝ}
    (hl : 0 < l) {μ : Fin r → ℝ} (hμ : ∀ i, 0 ≤ μ i) {w : Fin r → Fin n → ℝ}
    (hortho : ∀ i j, w i ⬝ᵥ S⁻¹ *ᵥ w j = if i = j then 1 else 0) :
    lisPosteriorCov S μ w l =
      l⁻¹ • S - ∑ i : Fin r, (μ i / (l * (l + μ i))) • Matrix.vecMulVec (w i) (w i) := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  let Hr := lisParamHessian S μ w
  let C := l⁻¹ • S - ∑ i : Fin r, (μ i / (l * (l + μ i))) • Matrix.vecMulVec (w i) (w i)
  have hprod : (Hr + l • S⁻¹) * C = 1 := by
    have hLS : (l • S⁻¹) * (l⁻¹ • S) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hl.ne', one_smul,
        Matrix.nonsing_inv_mul S hSdet]
    have hHrS : Hr * (l⁻¹ • S) =
        S⁻¹ * (∑ i : Fin r, (l⁻¹ * μ i) • Matrix.vecMulVec (w i) (w i)) := by
      dsimp only [Hr]
      rw [Matrix.mul_smul, lisParamHessian_def, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one, ← Matrix.mul_smul, Finset.smul_sum]
      refine congrArg (S⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [smul_smul]
    have hLSsum : (l • S⁻¹) *
        (∑ i : Fin r, (μ i / (l * (l + μ i))) • Matrix.vecMulVec (w i) (w i)) =
        S⁻¹ * (∑ i : Fin r, (l * (μ i / (l * (l + μ i)))) • Matrix.vecMulVec (w i) (w i)) := by
      rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
      conv_rhs => rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.mul_smul, smul_smul]
    have hHrsum : Hr *
        (∑ j : Fin r, (μ j / (l * (l + μ j))) • Matrix.vecMulVec (w j) (w j)) =
        S⁻¹ * (∑ i : Fin r,
          (μ i * (μ i / (l * (l + μ i)))) • Matrix.vecMulVec (w i) (w i)) := by
      dsimp only [Hr]
      rw [lisParamHessian_def, Matrix.mul_assoc _ S⁻¹ _, Matrix.mul_assoc S⁻¹]
      refine congrArg (S⁻¹ * ·) ?_
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mul, ← Matrix.mul_assoc (Matrix.vecMulVec (w i) (w i)), Matrix.mul_sum]
      have hinner : ∀ j : Fin r,
          Matrix.vecMulVec (w i) (w i) * S⁻¹ *
              ((μ j / (l * (l + μ j))) • Matrix.vecMulVec (w j) (w j)) =
            if j = i then (μ i / (l * (l + μ i))) • Matrix.vecMulVec (w i) (w i) else 0 := by
        intro j
        rw [Matrix.mul_smul, vecMulVec_mul_matrix_mul_vecMulVec S⁻¹ (w i) (w j), hortho i j]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]
    have hcoeff : ∀ i : Fin r,
        l⁻¹ * μ i - l * (μ i / (l * (l + μ i))) - μ i * (μ i / (l * (l + μ i))) = 0 := by
      intro i
      have hpos : l + μ i ≠ 0 := (add_pos_of_pos_of_nonneg hl (hμ i)).ne'
      field_simp [hl.ne', hpos]
      ring
    have hcancel :
        Hr * (l⁻¹ • S) -
            (l • S⁻¹) * (∑ i : Fin r, (μ i / (l * (l + μ i))) • Matrix.vecMulVec (w i) (w i)) -
            Hr * (∑ j : Fin r, (μ j / (l * (l + μ j))) • Matrix.vecMulVec (w j) (w j)) = 0 := by
      rw [hHrS, hLSsum, hHrsum, ← Matrix.mul_sub, ← Matrix.mul_sub, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      have hzero :
          ∑ i : Fin r,
              ((l⁻¹ * μ i) • Matrix.vecMulVec (w i) (w i) -
                (l * (μ i / (l * (l + μ i)))) • Matrix.vecMulVec (w i) (w i) -
                (μ i * (μ i / (l * (l + μ i)))) • Matrix.vecMulVec (w i) (w i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← sub_smul, ← sub_smul, hcoeff i, zero_smul]
      rw [hzero, Matrix.mul_zero]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hLS]
    calc Hr * (l⁻¹ • S) -
            Hr * (∑ j : Fin r, (μ j / (l * (l + μ j))) • Matrix.vecMulVec (w j) (w j)) +
          (1 - (l • S⁻¹) *
            (∑ i : Fin r, (μ i / (l * (l + μ i))) • Matrix.vecMulVec (w i) (w i)))
        = 1 + (Hr * (l⁻¹ • S) -
            (l • S⁻¹) *
              (∑ i : Fin r, (μ i / (l * (l + μ i))) • Matrix.vecMulVec (w i) (w i)) -
            Hr * (∑ j : Fin r, (μ j / (l * (l + μ j))) • Matrix.vecMulVec (w j) (w j))) := by abel
      _ = 1 := by rw [hcancel, add_zero]
  rw [lisPosteriorCov_def]
  exact Matrix.inv_eq_right_inv hprod

end LISApproximation

end Papers.arxiv_2605_20770
