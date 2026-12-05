module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyadip Sarkar, "Structured Proper Loss
   Geometries for Multiclass Classification: Theory and Controlled Empirical Evaluation",
   arXiv:2606.29471 (v1), https://arxiv.org/abs/2606.29471v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29471.Preliminaries
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Structured Proper Loss Geometries: Class-Aware Proper Mahalanobis Loss (CAPM)

This module formalizes the Class-Aware Proper Mahalanobis (CAPM) structured matrix, quadratic
Bregman generator and loss, spectral Rayleigh-quotient bounds, Proposition 1, and a concrete
three-class witness from `arXiv:2606.29471v1` ("Structured Proper Loss Geometries for Multiclass
Classification: Theory and Controlled Empirical Evaluation", Section 3.2 and Appendix A.3).

## Main declarations

- `Papers.arxiv_2606_29471.capmMatrix`,
  `Papers.arxiv_2606_29471.isHermitian_capmMatrix`,
  `Papers.arxiv_2606_29471.posDef_capmMatrix`: structured symmetric positive-definite matrix
  `A = λ I + B Bᵀ + γ L_G + δ D_tail`.
- `Papers.arxiv_2606_29471.capmGenerator`,
  `Papers.arxiv_2606_29471.capmLoss`,
  `Papers.arxiv_2606_29471.bregmanScore_capmGenerator_eq`: quadratic generator
  `F_C(p) = (1 / 2) ⟨p - u, A (p - u)⟩` and induced Mahalanobis score
  `ℓ_C(p, y) = (1 / 2) ⟨e_y - p, A (e_y - p)⟩`.
- `Papers.arxiv_2606_29471.hasGradientAt_capmGenerator`,
  `Papers.arxiv_2606_29471.hasFDerivAt_gradient_capmGenerator`,
  `Papers.arxiv_2606_29471.contDiff_capmGenerator`: exact gradient `A (p - u)`, constant
  Hessian `A`, and `C^∞` smoothness.
- `Papers.arxiv_2606_29471.capmMinEig`, `Papers.arxiv_2606_29471.capmMaxEig`,
  `Papers.arxiv_2606_29471.capmMinEig_pos_of_posDef`,
  `Papers.arxiv_2606_29471.lam_le_capmMinEig`,
  `Papers.arxiv_2606_29471.capmMinEig_mul_norm_sq_le_inner`,
  `Papers.arxiv_2606_29471.inner_le_capmMaxEig_mul_norm_sq`: extremal eigenvalues and
  two-sided Rayleigh-quotient bounds.
- `Papers.arxiv_2606_29471.capm_properties`,
  `Papers.arxiv_2606_29471.capm_structured_properties`: strict propriety, conditional regret
  identity, quadratic Bregman divergence sandwich, loss range bound `0 ≤ ℓ_C(p, y) ≤ M`, and
  temperature-scaled softmax logit gradient bound `‖∇_z ℓ_C(softmax(z / T), y)‖ ≤ M / (√2 T)`.
- `Papers.arxiv_2606_29471.capmWitnessMatrix`,
  `Papers.arxiv_2606_29471.posDef_capmWitnessMatrix`,
  `Papers.arxiv_2606_29471.capmWitness_properties`: concrete `K = 3` witness with `λ = 1`,
  nonzero `3 × 2` factor `B`, complete graph `K_3`, and tail vector `![1, 2, 4]`.

## Source correspondence

- `manuscript_body.tex` (Section 3.2):
  - `\label{eq:capm-generator}`: `capmGenerator`.
  - `\label{eq:capm-matrix}`: `capmMatrix`, `isHermitian_capmMatrix`, `posDef_capmMatrix`.
  - `\label{eq:capm-loss}`: `capmLoss`, `bregmanScore_capmGenerator_eq`.
  - `\label{prop:capm}`: `capm_properties`, `capm_structured_properties`.
- `appendix.tex` (Appendix A.3):
  - Proof of Proposition 1 via constant Hessian `A`, Rayleigh-quotient bounds, simplex diameter,
    and softmax Jacobian bound.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2606_29471

/-! ### CAPM structured matrix, generator, and loss -/

/-- The Class-Aware Proper Mahalanobis (CAPM) structured matrix
`A = λ I + B Bᵀ + γ L_G + δ D_tail` on `Fin K`. -/
noncomputable def capmMatrix {K r : ℕ} (lam : ℝ) (B : Matrix (Fin K) (Fin r) ℝ)
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (gamma delta : ℝ)
    (d : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  lam • (1 : Matrix (Fin K) (Fin K) ℝ) + B * Bᵀ + gamma • G.lapMatrix ℝ +
    delta • Matrix.diagonal d

/-- Definitional unfolding of `capmMatrix`. -/
theorem capmMatrix_def {K r : ℕ} (lam : ℝ) (B : Matrix (Fin K) (Fin r) ℝ)
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (gamma delta : ℝ)
    (d : Fin K → ℝ) :
    capmMatrix lam B G gamma delta d =
      lam • (1 : Matrix (Fin K) (Fin K) ℝ) + B * Bᵀ + gamma • G.lapMatrix ℝ +
        delta • Matrix.diagonal d :=
  rfl

/-- The quadratic Bregman generator `F_C(p) = (1 / 2) ⟨p - u, A (p - u)⟩` centered at the
uniform distribution `u = uniformDist K`. -/
noncomputable def capmGenerator {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (p : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (1 / 2 : ℝ) * ⟪p - uniformDist K, A.toEuclideanLin (p - uniformDist K)⟫_ℝ

/-- Definitional unfolding of `capmGenerator`. -/
theorem capmGenerator_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (p : EuclideanSpace ℝ (Fin K)) :
    capmGenerator A p =
      (1 / 2 : ℝ) * ⟪p - uniformDist K, A.toEuclideanLin (p - uniformDist K)⟫_ℝ :=
  rfl

/-- Value of `capmGenerator A` at `uniformDist K`. -/
@[simp]
theorem capmGenerator_uniformDist {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    capmGenerator A (uniformDist K) = 0 := by
  simp [capmGenerator_def]

/-- The Class-Aware Proper Mahalanobis loss
`ℓ_C(p, y) = (1 / 2) ⟨e_y - p, A (e_y - p)⟩`. -/
noncomputable def capmLoss {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) : ℝ :=
  (1 / 2 : ℝ) *
    ⟪EuclideanSpace.single y (1 : ℝ) - p,
      A.toEuclideanLin (EuclideanSpace.single y (1 : ℝ) - p)⟫_ℝ

/-- Definitional unfolding of `capmLoss`. -/
theorem capmLoss_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    capmLoss A p y =
      (1 / 2 : ℝ) *
        ⟪EuclideanSpace.single y (1 : ℝ) - p,
          A.toEuclideanLin (EuclideanSpace.single y (1 : ℝ) - p)⟫_ℝ :=
  rfl

/-- `capmLoss A` vanishes on truthful vertex predictions `p = e_y`. -/
@[simp]
theorem capmLoss_self {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (y : Fin K) :
    capmLoss A (EuclideanSpace.single y (1 : ℝ)) y = 0 := by
  simp [capmLoss_def]

/-- `capmMatrix` is Hermitian (symmetric) for all real parameters. -/
theorem isHermitian_capmMatrix {K r : ℕ} (lam : ℝ) (B : Matrix (Fin K) (Fin r) ℝ)
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (gamma delta : ℝ)
    (d : Fin K → ℝ) :
    (capmMatrix lam B G gamma delta d).IsHermitian := by
  rw [capmMatrix_def]
  have h1 : (lam • (1 : Matrix (Fin K) (Fin K) ℝ)).IsHermitian := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  have h2 : (B * Bᵀ).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_mul_conjTranspose_self B
  have h3 : (gamma • G.lapMatrix ℝ).IsHermitian := by
    ext i j
    simp [Matrix.smul_apply, (G.isSymm_lapMatrix ℝ).apply i j]
  have h4 : (delta • Matrix.diagonal d).IsHermitian := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, hij, hij.symm]
  exact ((h1.add h2).add h3).add h4

/-- `capmMatrix` is symmetric for all real parameters. -/
@[simp]
theorem isSymm_capmMatrix {K r : ℕ} (lam : ℝ) (B : Matrix (Fin K) (Fin r) ℝ)
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (gamma delta : ℝ)
    (d : Fin K → ℝ) :
    (capmMatrix lam B G gamma delta d).IsSymm :=
  isHermitian_iff_isSymm.mp (isHermitian_capmMatrix lam B G gamma delta d)

private lemma posSemidef_capmMatrix_tail {K r : ℕ} (B : Matrix (Fin K) (Fin r) ℝ)
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] {gamma delta : ℝ}
    (hgamma : 0 ≤ gamma) (hdelta : 0 ≤ delta) {d : Fin K → ℝ} (hd : ∀ i : Fin K, 0 ≤ d i) :
    (B * Bᵀ + gamma • G.lapMatrix ℝ + delta • Matrix.diagonal d).PosSemidef := by
  have hB : (B * Bᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose B
  have hG : (gamma • G.lapMatrix ℝ).PosSemidef :=
    (SimpleGraph.posSemidef_lapMatrix ℝ G).smul hgamma
  have hd_mat : (delta • Matrix.diagonal d).PosSemidef :=
    (Matrix.PosSemidef.diagonal hd).smul hdelta
  exact (hB.add hG).add hd_mat

/-- Under `λ > 0`, `γ ≥ 0`, `δ ≥ 0`, and `d_i ≥ 0` for all `i`, `capmMatrix` is positive
definite. -/
theorem posDef_capmMatrix {K r : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (B : Matrix (Fin K) (Fin r) ℝ) (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {gamma delta : ℝ} (hgamma : 0 ≤ gamma) (hdelta : 0 ≤ delta)
    {d : Fin K → ℝ} (hd : ∀ i : Fin K, 0 ≤ d i) :
    (capmMatrix lam B G gamma delta d).PosDef := by
  have hsplit : capmMatrix lam B G gamma delta d =
      lam • (1 : Matrix (Fin K) (Fin K) ℝ) +
        (B * Bᵀ + gamma • G.lapMatrix ℝ + delta • Matrix.diagonal d) := by
    rw [capmMatrix_def]
    abel
  rw [hsplit]
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef
    (posSemidef_capmMatrix_tail B G hgamma hdelta hd)

private lemma quadForm_sub_quadForm_sub_inner {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (a b : EuclideanSpace ℝ (Fin K)) :
    (1 / 2 : ℝ) * ⟪a, A.toEuclideanLin a⟫_ℝ -
        (1 / 2 : ℝ) * ⟪b, A.toEuclideanLin b⟫_ℝ -
        ⟪A.toEuclideanLin b, a - b⟫_ℝ =
      (1 / 2 : ℝ) * ⟪a - b, A.toEuclideanLin (a - b)⟫_ℝ := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hab : ⟪A.toEuclideanLin b, a⟫_ℝ = ⟪a, A.toEuclideanLin b⟫_ℝ :=
    real_inner_comm _ _
  have hba : ⟪b, A.toEuclideanLin a⟫_ℝ = ⟪a, A.toEuclideanLin b⟫_ℝ := by
    rw [← hsym b a, real_inner_comm]
  have hbb : ⟪A.toEuclideanLin b, b⟫_ℝ = ⟪b, A.toEuclideanLin b⟫_ℝ :=
    real_inner_comm _ _
  simp only [map_sub, inner_sub_left, inner_sub_right]
  rw [hab, hba, hbb]
  ring

/-- **Gradient of the CAPM generator**: for any Hermitian matrix `A`, `capmGenerator A` is
differentiable everywhere with gradient `∇ F_C(p) = A (p - u)`. -/
theorem hasGradientAt_capmGenerator {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (p : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt (capmGenerator A) (A.toEuclideanLin (p - uniformDist K)) p := by
  set T : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hsym : ∀ x y : EuclideanSpace ℝ (Fin K), ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hshift : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin K) ↦ q - uniformDist K)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))) p :=
    (hasFDerivAt_id p).sub_const (uniformDist K)
  have hquad : ∀ v : EuclideanSpace ℝ (Fin K),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin K) ↦ (1 / 2 : ℝ) * ⟪w, T w⟫_ℝ)
        (innerSL ℝ (T v)) v := by
    intro v
    have hinner := (hasFDerivAt_id v).inner ℝ T.hasFDerivAt
    have hmul := hinner.const_mul (1 / 2 : ℝ)
    refine hmul.congr_fderiv ?_
    ext h
    have hvh : ⟪v, T h⟫_ℝ = ⟪T v, h⟫_ℝ := by
      rw [real_inner_comm, hsym h v, real_inner_comm]
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, id_eq]
    rw [hvh, real_inner_comm h (T v)]
    ring
  have hcomp := (hquad (p - uniformDist K)).comp p hshift
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext h
  simp [T]

/-- Exact formula for `gradient (capmGenerator A) p` when `A` is Hermitian. -/
theorem gradient_capmGenerator {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (p : EuclideanSpace ℝ (Fin K)) :
    gradient (capmGenerator A) p = A.toEuclideanLin (p - uniformDist K) :=
  (hasGradientAt_capmGenerator hA p).gradient

/-- **Bregman score identity for CAPM**: when `A` is Hermitian, the categorical Bregman score
induced by `capmGenerator A` coincides identically with `capmLoss A`. -/
theorem bregmanScore_capmGenerator_eq {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    bregmanScore (capmGenerator A) p y = capmLoss A p y := by
  have hdiff := (hasGradientAt_capmGenerator hA p).differentiableAt
  rw [bregmanScore_eq_sub_inner_gradient hdiff y, gradient_capmGenerator hA p,
    capmGenerator_def, capmGenerator_def, capmLoss_def]
  have hsub : (EuclideanSpace.single y (1 : ℝ) - uniformDist K) - (p - uniformDist K) =
      EuclideanSpace.single y (1 : ℝ) - p := by
    abel
  have hid := quadForm_sub_quadForm_sub_inner hA
    (EuclideanSpace.single y (1 : ℝ) - uniformDist K) (p - uniformDist K)
  rwa [hsub] at hid

/-- **Bregman divergence identity for CAPM**: for any Hermitian matrix `A` and any vectors
`η, p : EuclideanSpace ℝ (Fin K)`,
`D_{F_C}(η, p) = (1 / 2) ⟨η - p, A (η - p)⟩`. -/
theorem bregmanDivergence_capmGenerator_eq {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (η p : EuclideanSpace ℝ (Fin K)) :
    bregmanDivergence (capmGenerator A) η p =
      (1 / 2 : ℝ) * ⟪η - p, A.toEuclideanLin (η - p)⟫_ℝ := by
  have hdiff := (hasGradientAt_capmGenerator hA p).differentiableAt
  rw [hdiff.hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
    InnerProductSpace.toDual_apply_apply, gradient_capmGenerator hA p,
    capmGenerator_def, capmGenerator_def]
  have hsub : (η - uniformDist K) - (p - uniformDist K) = η - p := by
    abel
  have hid := quadForm_sub_quadForm_sub_inner hA (η - uniformDist K) (p - uniformDist K)
  rwa [hsub] at hid

/-! ### Constant Hessian, `C^∞` smoothness, and spectral Rayleigh-quotient bounds -/

/-- **Constant Hessian of the CAPM generator**: for any Hermitian matrix `A`, the Fréchet
derivative of `gradient (capmGenerator A)` at every `p` is `A.toEuclideanLin`. -/
theorem hasFDerivAt_gradient_capmGenerator {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (p : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (gradient (capmGenerator A)) A.toEuclideanLin.toContinuousLinearMap p := by
  set T : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hderiv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin K) ↦ T q - T (uniformDist K)) T p :=
    T.hasFDerivAt.sub_const (T (uniformDist K))
  refine hderiv.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  rw [gradient_capmGenerator hA q, map_sub]
  rfl

/-- Exact formula for `fderiv ℝ (gradient (capmGenerator A)) p` when `A` is Hermitian. -/
theorem fderiv_gradient_capmGenerator {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (p : EuclideanSpace ℝ (Fin K)) :
    fderiv ℝ (gradient (capmGenerator A)) p = A.toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_gradient_capmGenerator hA p).fderiv

/-- The quadratic generator `capmGenerator A` is `C^∞` smooth on `EuclideanSpace ℝ (Fin K)`. -/
theorem contDiff_capmGenerator {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    ContDiff ℝ ⊤ (capmGenerator A) := by
  have hshift : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin K) ↦ p - uniformDist K) :=
    contDiff_id.sub contDiff_const
  have hlin : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin K) ↦
      A.toEuclideanLin.toContinuousLinearMap (p - uniformDist K)) :=
    A.toEuclideanLin.toContinuousLinearMap.contDiff.comp hshift
  exact contDiff_const.mul (hshift.inner ℝ hlin)

/-- Minimum eigenvalue `λ_min(A)` of a Hermitian matrix `A : Matrix (Fin K) (Fin K) ℝ` for
`K ≥ 1` (`[NeZero K]`). -/
noncomputable def capmMinEig {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

/-- Maximum eigenvalue `λ_max(A)` of a Hermitian matrix `A : Matrix (Fin K) (Fin K) ℝ` for
`K ≥ 1` (`[NeZero K]`). -/
noncomputable def capmMaxEig {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

/-- Every eigenvalue of `A` is at least `capmMinEig hA`. -/
theorem capmMinEig_le_eigenvalues {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (i : Fin K) :
    capmMinEig hA ≤ hA.eigenvalues i :=
  Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)

/-- Every eigenvalue of `A` is at most `capmMaxEig hA`. -/
theorem eigenvalues_le_capmMaxEig {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (i : Fin K) :
    hA.eigenvalues i ≤ capmMaxEig hA :=
  Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)

/-- `capmMinEig hA ≤ capmMaxEig hA` for `K ≥ 1` (`[NeZero K]`). -/
theorem capmMinEig_le_capmMaxEig {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) :
    capmMinEig hA ≤ capmMaxEig hA :=
  (capmMinEig_le_eigenvalues hA 0).trans (eigenvalues_le_capmMaxEig hA 0)

/-- For a positive-definite Hermitian matrix `A`, `0 < capmMinEig hA`. -/
theorem capmMinEig_pos_of_posDef {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (hA_pos : A.PosDef) :
    0 < capmMinEig hA :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hA_pos.eigenvalues_pos i

/-- Spectral lower bound for `capmMatrix`: `λ ≤ λ_min(capmMatrix lam B G gamma delta d)` when
`γ ≥ 0`, `δ ≥ 0`, and `d_i ≥ 0` for all `i`. -/
theorem lam_le_capmMinEig {K r : ℕ} [NeZero K] (lam : ℝ) (B : Matrix (Fin K) (Fin r) ℝ)
    (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] {gamma delta : ℝ}
    (hgamma : 0 ≤ gamma) (hdelta : 0 ≤ delta) {d : Fin K → ℝ} (hd : ∀ i : Fin K, 0 ≤ d i) :
    lam ≤ capmMinEig (isHermitian_capmMatrix lam B G gamma delta d) := by
  set A := capmMatrix lam B G gamma delta d
  set hA := isHermitian_capmMatrix lam B G gamma delta d
  set P := B * Bᵀ + gamma • G.lapMatrix ℝ + delta • Matrix.diagonal d
  have hP : P.PosSemidef := posSemidef_capmMatrix_tail B G hgamma hdelta hd
  have hA_eq : A = lam • (1 : Matrix (Fin K) (Fin K) ℝ) + P := by
    dsimp only [A, P]
    rw [capmMatrix_def]
    abel
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  set v : Fin K → ℝ := ⇑(hA.eigenvectorBasis i)
  have heig : hA.eigenvalues i = star v ⬝ᵥ (A *ᵥ v) := by
    simpa [v] using hA.eigenvalues_eq i
  have hnorm_v : star v ⬝ᵥ v = 1 := by
    have hv_norm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hinner : ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    exact hinner
  have hP_nn : 0 ≤ star v ⬝ᵥ (P *ᵥ v) := hP.dotProduct_mulVec_nonneg v
  have hquad : star v ⬝ᵥ (A *ᵥ v) = lam * (star v ⬝ᵥ v) + star v ⬝ᵥ (P *ᵥ v) := by
    rw [hA_eq, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [heig, hquad, hnorm_v, mul_one]
  linarith

private lemma inner_toEuclideanLin_eq_sum_eigenvalues {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin K)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ =
      ∑ j : Fin K, hA.eigenvalues j * (hA.eigenvectorBasis.repr v j) ^ 2 := by
  set b := hA.eigenvectorBasis
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hlin_eig : ∀ j : Fin K, A.toEuclideanLin (b j) = hA.eigenvalues j • b j := by
    intro j
    ext i
    have hj := congr_fun (hA.mulVec_eigenvectorBasis j) i
    simpa [b, Matrix.toLpLin_apply] using hj
  rw [← b.repr.inner_map_map v (A.toEuclideanLin v), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrepr : b.repr (A.toEuclideanLin v) j = hA.eigenvalues j * b.repr v j := by
    rw [b.repr_apply_apply, ← hsym (b j) v, hlin_eig j, inner_smul_left,
      RCLike.conj_to_real, ← b.repr_apply_apply]
  rw [hrepr, RCLike.inner_apply, RCLike.conj_to_real]
  ring

private lemma norm_sq_eq_sum_repr_sq {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin K)) :
    ‖v‖ ^ 2 = ∑ j : Fin K, (hA.eigenvectorBasis.repr v j) ^ 2 := by
  rw [← hA.eigenvectorBasis.repr.norm_map v, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- **Lower Rayleigh-quotient bound**: for any Hermitian matrix `A` on `Fin K` (`[NeZero K]`)
and any vector `v : EuclideanSpace ℝ (Fin K)`,
`capmMinEig hA * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ`. -/
theorem capmMinEig_mul_norm_sq_le_inner {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin K)) :
    capmMinEig hA * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_sum_eigenvalues hA v, norm_sq_eq_sum_repr_sq hA v, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (capmMinEig_le_eigenvalues hA j) (sq_nonneg _)

/-- **Upper Rayleigh-quotient bound**: for any Hermitian matrix `A` on `Fin K` (`[NeZero K]`)
and any vector `v : EuclideanSpace ℝ (Fin K)`,
`⟪v, A.toEuclideanLin v⟫_ℝ ≤ capmMaxEig hA * ‖v‖ ^ 2`. -/
theorem inner_le_capmMaxEig_mul_norm_sq {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin K)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ ≤ capmMaxEig hA * ‖v‖ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum_eigenvalues hA v, norm_sq_eq_sum_repr_sq hA v, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_capmMaxEig hA j) (sq_nonneg _)

/-! ### Proposition 1: Strict propriety, regret, curvature, range, and logit gradient -/

private lemma quadForm_convex_comb {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) {a b : ℝ} (hab : a + b = 1) (x y : EuclideanSpace ℝ (Fin K)) :
    a * ((1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ) +
        b * ((1 / 2 : ℝ) * ⟪y, A.toEuclideanLin y⟫_ℝ) -
        (1 / 2 : ℝ) * ⟪a • x + b • y, A.toEuclideanLin (a • x + b • y)⟫_ℝ =
      (a * b / 2) * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ := by
  have hsym : (A.toEuclideanLin : EuclideanSpace ℝ (Fin K) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin K)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hxy : ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
    rw [← hsym y x, real_inner_comm]
  have ha2 : a - a ^ 2 = a * b := by
    calc
      a - a ^ 2 = a * (1 - a) := by ring
      _ = a * b := by rw [← hab]; ring
  have hb2 : b - b ^ 2 = a * b := by
    calc
      b - b ^ 2 = b * (1 - b) := by ring
      _ = a * b := by rw [← hab]; ring
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [hxy]
  calc
    a * (1 / 2 * ⟪x, A.toEuclideanLin x⟫_ℝ) + b * (1 / 2 * ⟪y, A.toEuclideanLin y⟫_ℝ) -
        1 / 2 * (a * (a * ⟪x, A.toEuclideanLin x⟫_ℝ + b * ⟪x, A.toEuclideanLin y⟫_ℝ) +
          b * (a * ⟪x, A.toEuclideanLin y⟫_ℝ + b * ⟪y, A.toEuclideanLin y⟫_ℝ))
      = ((a - a ^ 2) / 2) * ⟪x, A.toEuclideanLin x⟫_ℝ -
          (a * b) * ⟪x, A.toEuclideanLin y⟫_ℝ +
          ((b - b ^ 2) / 2) * ⟪y, A.toEuclideanLin y⟫_ℝ := by ring
    _ = (a * b / 2) * (⟪x, A.toEuclideanLin x⟫_ℝ - ⟪x, A.toEuclideanLin y⟫_ℝ -
          (⟪x, A.toEuclideanLin y⟫_ℝ - ⟪y, A.toEuclideanLin y⟫_ℝ)) := by
        rw [ha2, hb2]
        ring

/-- For any positive-definite Hermitian matrix `A`, `capmGenerator A` is strictly convex on
`EuclideanSpace ℝ (Fin K)`. -/
theorem strictConvexOn_capmGenerator {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (hA_pos : A.PosDef) :
    StrictConvexOn ℝ Set.univ (capmGenerator A) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hshift : (a • x + b • y) - uniformDist K =
      a • (x - uniformDist K) + b • (y - uniformDist K) := by
    calc
      (a • x + b • y) - uniformDist K = (a • x + b • y) - (a + b) • uniformDist K := by
        rw [hab, one_smul]
      _ = a • (x - uniformDist K) + b • (y - uniformDist K) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  have hdiff_sub : (x - uniformDist K) - (y - uniformDist K) = x - y := by abel
  have hid := quadForm_convex_comb hA hab (x - uniformDist K) (y - uniformDist K)
  rw [← hshift, hdiff_sub] at hid
  have hm_pos : 0 < capmMinEig hA := capmMinEig_pos_of_posDef hA hA_pos
  have hnorm_pos : 0 < ‖x - y‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  have hinner_pos : 0 < ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ :=
    lt_of_lt_of_le (mul_pos hm_pos hnorm_pos) (capmMinEig_mul_norm_sq_le_inner hA (x - y))
  have hterm_pos : 0 < (a * b / 2) * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ :=
    mul_pos (by positivity) hinner_pos
  simp only [capmGenerator_def, smul_eq_mul]
  linarith

/-- For any positive-definite Hermitian matrix `A`, `capmGenerator A` is convex on
`EuclideanSpace ℝ (Fin K)`. -/
theorem convexOn_capmGenerator {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (hA_pos : A.PosDef) :
    ConvexOn ℝ Set.univ (capmGenerator A) :=
  (strictConvexOn_capmGenerator hA hA_pos).convexOn

/-- For any positive-definite Hermitian matrix `A`, the Bregman score
`bregmanScore (capmGenerator A)` is strictly proper on `probSimplex K`. -/
theorem isStrictlyProperScore_bregmanScore_capmGenerator {K : ℕ} [NeZero K]
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsHermitian) (hA_pos : A.PosDef) :
    IsStrictlyProperScore K (bregmanScore (capmGenerator A)) :=
  isStrictlyProperScore_of_strictConvexOn (Set.subset_univ _)
    (strictConvexOn_capmGenerator hA hA_pos)
    fun x _ ↦ (hasGradientAt_capmGenerator hA x).differentiableAt

/-- For any positive-definite Hermitian matrix `A`, `capmLoss A` is a strictly proper scoring
rule on `probSimplex K`. -/
theorem isStrictlyProperScore_capmLoss {K : ℕ} [NeZero K]
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsHermitian) (hA_pos : A.PosDef) :
    IsStrictlyProperScore K (capmLoss A) := by
  have hstrict := isStrictlyProperScore_bregmanScore_capmGenerator hA hA_pos
  intro η hη p hp hpe
  simpa only [bregmanScore_capmGenerator_eq hA] using hstrict hη hp hpe

/-- **Conditional regret identity for `capmGenerator A`**: for `η ∈ probSimplex K` and any
`p : EuclideanSpace ℝ (Fin K)`,
`R_{F_C}(η, p) - R_{F_C}(η, η) = (1 / 2) ⟨η - p, A (η - p)⟩`. -/
theorem conditionalRisk_sub_self_capmGenerator {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) {η : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K)
    (p : EuclideanSpace ℝ (Fin K)) :
    conditionalRisk (capmGenerator A) η p - conditionalRisk (capmGenerator A) η η =
      (1 / 2 : ℝ) * ⟪η - p, A.toEuclideanLin (η - p)⟫_ℝ := by
  rw [conditionalRisk_sub_self_eq_bregmanDivergence hη
    (hasGradientAt_capmGenerator hA p).differentiableAt
    (hasGradientAt_capmGenerator hA η).differentiableAt,
    bregmanDivergence_capmGenerator_eq hA]

/-- **Conditional regret identity for `capmLoss A`**: for `η ∈ probSimplex K` and any
`p : EuclideanSpace ℝ (Fin K)`,
`∑ y, η y * ℓ_C(p, y) - ∑ y, η y * ℓ_C(η, y) = (1 / 2) ⟨η - p, A (η - p)⟩`. -/
theorem conditionalRisk_sub_self_capmLoss {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) {η : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K)
    (p : EuclideanSpace ℝ (Fin K)) :
    (∑ y : Fin K, η y * capmLoss A p y) - (∑ y : Fin K, η y * capmLoss A η y) =
      (1 / 2 : ℝ) * ⟪η - p, A.toEuclideanLin (η - p)⟫_ℝ := by
  simpa only [conditionalRisk_def, bregmanScore_capmGenerator_eq hA] using
    conditionalRisk_sub_self_capmGenerator hA hη p

/-- **Two-sided quadratic Bregman divergence sandwich for CAPM**: for `K ≥ 1` (`[NeZero K]`),
any Hermitian matrix `A`, and any `η, p : EuclideanSpace ℝ (Fin K)`,
`(λ_min(A) / 2) ‖η - p‖² ≤ D_{F_C}(η, p) ≤ (λ_max(A) / 2) ‖η - p‖²`. -/
theorem bregmanDivergence_sandwich_capmGenerator {K : ℕ} [NeZero K]
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsHermitian)
    (η p : EuclideanSpace ℝ (Fin K)) :
    capmMinEig hA / 2 * ‖η - p‖ ^ 2 ≤ bregmanDivergence (capmGenerator A) η p ∧
      bregmanDivergence (capmGenerator A) η p ≤ capmMaxEig hA / 2 * ‖η - p‖ ^ 2 := by
  rw [bregmanDivergence_capmGenerator_eq hA]
  refine ⟨?_, ?_⟩
  · have hlow := capmMinEig_mul_norm_sq_le_inner hA (η - p)
    linarith
  · have hupp := inner_le_capmMaxEig_mul_norm_sq hA (η - p)
    linarith

/-- Nonnegativity of `capmLoss A p y` for positive-definite Hermitian `A`. -/
theorem capmLoss_nonneg {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (hA_pos : A.PosDef) (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    0 ≤ capmLoss A p y := by
  rw [capmLoss_def]
  have hm_nn : 0 ≤ capmMinEig hA := (capmMinEig_pos_of_posDef hA hA_pos).le
  have hlow := capmMinEig_mul_norm_sq_le_inner hA (EuclideanSpace.single y (1 : ℝ) - p)
  have hprod : 0 ≤ capmMinEig hA * ‖EuclideanSpace.single y (1 : ℝ) - p‖ ^ 2 :=
    mul_nonneg hm_nn (sq_nonneg _)
  linarith

/-- Upper bound `capmLoss A p y ≤ capmMaxEig hA` on the probability simplex `probSimplex K`. -/
theorem capmLoss_le_capmMaxEig {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (hA_pos : A.PosDef) {p : EuclideanSpace ℝ (Fin K)}
    (hp : p ∈ probSimplex K) (y : Fin K) :
    capmLoss A p y ≤ capmMaxEig hA := by
  rw [capmLoss_def]
  have hM_nn : 0 ≤ capmMaxEig hA :=
    (capmMinEig_pos_of_posDef hA hA_pos).le.trans (capmMinEig_le_capmMaxEig hA)
  have hupp := inner_le_capmMaxEig_mul_norm_sq hA (EuclideanSpace.single y (1 : ℝ) - p)
  have hchord : ‖EuclideanSpace.single y (1 : ℝ) - p‖ ^ 2 ≤ 2 :=
    norm_sub_sq_le_two_of_mem_probSimplex (single_mem_probSimplex y) hp
  have hmul : capmMaxEig hA * ‖EuclideanSpace.single y (1 : ℝ) - p‖ ^ 2 ≤ capmMaxEig hA * 2 :=
    mul_le_mul_of_nonneg_left hchord hM_nn
  linarith

/-- **Temperature-scaled logit gradient norm bound for CAPM**: for `K ≥ 1` (`[NeZero K]`),
positive-definite Hermitian `A`, temperature `0 < T`, logit vector `z`, and label `y`,
`‖∇_z ℓ_C(softmax(z / T), y)‖ ≤ λ_max(A) / (√2 * T)`. -/
theorem norm_gradient_capmLoss_softmax_div_le {K : ℕ} [NeZero K]
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsHermitian) (hA_pos : A.PosDef)
    {T : ℝ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    ‖gradient (fun w ↦ capmLoss A (softmaxVec (T⁻¹ • w)) y) z‖ ≤
      capmMaxEig hA / (Real.sqrt 2 * T) := by
  have hfun : (fun w ↦ capmLoss A (softmaxVec (T⁻¹ • w)) y) =
      fun w ↦ bregmanScore (capmGenerator A) (softmaxVec (T⁻¹ • w)) y := by
    ext w
    exact (bregmanScore_capmGenerator_eq hA _ y).symm
  rw [hfun]
  have hM_nn : 0 ≤ capmMaxEig hA :=
    (capmMinEig_pos_of_posDef hA hA_pos).le.trans (capmMinEig_le_capmMaxEig hA)
  refine norm_gradient_bregmanScore_softmax_div_le hT z isOpen_univ (Set.mem_univ _)
    (convexOn_capmGenerator hA hA_pos)
    ((contDiff_capmGenerator A).contDiffAt.of_le (by decide)) hM_nn (fun v ↦ ?_) y
  rw [fderiv_gradient_capmGenerator hA]
  exact inner_le_capmMaxEig_mul_norm_sq hA v

/-- **CAPM properties (general positive-definite Hermitian matrix)**: for `K ≥ 1` (`[NeZero K]`)
and any positive-definite Hermitian matrix `A`, `capmMinEig hA > 0`, `capmLoss A` and
`bregmanScore (capmGenerator A)` are strictly proper, the quadratic conditional regret identity and
two-sided Bregman divergence sandwich hold on `probSimplex K`, `0 ≤ capmLoss A p y ≤ capmMaxEig hA`
on `probSimplex K`, and `‖∇_z ℓ_C(softmax(z / T), y)‖ ≤ capmMaxEig hA / (√2 * T)` for all
`T > 0`. -/
theorem capm_properties {K : ℕ} [NeZero K] {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (hA_pos : A.PosDef) :
    0 < capmMinEig hA ∧
      (IsStrictlyProperScore K (capmLoss A) ∧
        IsStrictlyProperScore K (bregmanScore (capmGenerator A))) ∧
      (∀ ⦃η p : EuclideanSpace ℝ (Fin K)⦄, η ∈ probSimplex K → p ∈ probSimplex K →
        conditionalRisk (capmGenerator A) η p - conditionalRisk (capmGenerator A) η η =
          (1 / 2 : ℝ) * ⟪η - p, A.toEuclideanLin (η - p)⟫_ℝ ∧
        (∑ y : Fin K, η y * capmLoss A p y) - (∑ y : Fin K, η y * capmLoss A η y) =
          (1 / 2 : ℝ) * ⟪η - p, A.toEuclideanLin (η - p)⟫_ℝ) ∧
      (∀ ⦃η p : EuclideanSpace ℝ (Fin K)⦄, η ∈ probSimplex K → p ∈ probSimplex K →
        capmMinEig hA / 2 * ‖η - p‖ ^ 2 ≤ bregmanDivergence (capmGenerator A) η p ∧
          bregmanDivergence (capmGenerator A) η p ≤ capmMaxEig hA / 2 * ‖η - p‖ ^ 2) ∧
      (∀ ⦃p : EuclideanSpace ℝ (Fin K)⦄, p ∈ probSimplex K → ∀ y : Fin K,
        0 ≤ capmLoss A p y ∧ capmLoss A p y ≤ capmMaxEig hA) ∧
      (∀ ⦃T : ℝ⦄, 0 < T → ∀ (z : EuclideanSpace ℝ (Fin K)) (y : Fin K),
        ‖gradient (fun w ↦ capmLoss A (softmaxVec (T⁻¹ • w)) y) z‖ ≤
          capmMaxEig hA / (Real.sqrt 2 * T)) := by
  refine ⟨capmMinEig_pos_of_posDef hA hA_pos,
    ⟨isStrictlyProperScore_capmLoss hA hA_pos,
      isStrictlyProperScore_bregmanScore_capmGenerator hA hA_pos⟩,
    ?_, ?_, ?_, ?_⟩
  · intro η p hη _
    exact ⟨conditionalRisk_sub_self_capmGenerator hA hη p,
      conditionalRisk_sub_self_capmLoss hA hη p⟩
  · intro η p _ _
    exact bregmanDivergence_sandwich_capmGenerator hA η p
  · intro p hp y
    exact ⟨capmLoss_nonneg hA hA_pos p y, capmLoss_le_capmMaxEig hA hA_pos hp y⟩
  · intro T hT z y
    exact norm_gradient_capmLoss_softmax_div_le hA hA_pos hT z y

/-- **CAPM structured properties**: specialized form of `capm_properties` for
`A = capmMatrix lam B G gamma delta d` under `0 < lam`, `0 ≤ gamma`, `0 ≤ delta`, and
`∀ i, 0 ≤ d i`, including positive definiteness of `A` and the spectral lower bound
`lam ≤ capmMinEig hA`. -/
theorem capm_structured_properties {K r : ℕ} [NeZero K] {lam : ℝ} (hlam : 0 < lam)
    (B : Matrix (Fin K) (Fin r) ℝ) (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {gamma delta : ℝ} (hgamma : 0 ≤ gamma) (hdelta : 0 ≤ delta)
    {d : Fin K → ℝ} (hd : ∀ i : Fin K, 0 ≤ d i) :
    (capmMatrix lam B G gamma delta d).PosDef ∧
      lam ≤ capmMinEig (isHermitian_capmMatrix lam B G gamma delta d) ∧
      0 < capmMinEig (isHermitian_capmMatrix lam B G gamma delta d) ∧
      (IsStrictlyProperScore K (capmLoss (capmMatrix lam B G gamma delta d)) ∧
        IsStrictlyProperScore K
          (bregmanScore (capmGenerator (capmMatrix lam B G gamma delta d)))) ∧
      (∀ ⦃η p : EuclideanSpace ℝ (Fin K)⦄, η ∈ probSimplex K → p ∈ probSimplex K →
        conditionalRisk (capmGenerator (capmMatrix lam B G gamma delta d)) η p -
            conditionalRisk (capmGenerator (capmMatrix lam B G gamma delta d)) η η =
          (1 / 2 : ℝ) *
            ⟪η - p, (capmMatrix lam B G gamma delta d).toEuclideanLin (η - p)⟫_ℝ ∧
        (∑ y : Fin K, η y * capmLoss (capmMatrix lam B G gamma delta d) p y) -
            (∑ y : Fin K, η y * capmLoss (capmMatrix lam B G gamma delta d) η y) =
          (1 / 2 : ℝ) *
            ⟪η - p, (capmMatrix lam B G gamma delta d).toEuclideanLin (η - p)⟫_ℝ) ∧
      (∀ ⦃η p : EuclideanSpace ℝ (Fin K)⦄, η ∈ probSimplex K → p ∈ probSimplex K →
        capmMinEig (isHermitian_capmMatrix lam B G gamma delta d) / 2 * ‖η - p‖ ^ 2 ≤
            bregmanDivergence (capmGenerator (capmMatrix lam B G gamma delta d)) η p ∧
          bregmanDivergence (capmGenerator (capmMatrix lam B G gamma delta d)) η p ≤
            capmMaxEig (isHermitian_capmMatrix lam B G gamma delta d) / 2 * ‖η - p‖ ^ 2) ∧
      (∀ ⦃p : EuclideanSpace ℝ (Fin K)⦄, p ∈ probSimplex K → ∀ y : Fin K,
        0 ≤ capmLoss (capmMatrix lam B G gamma delta d) p y ∧
          capmLoss (capmMatrix lam B G gamma delta d) p y ≤
            capmMaxEig (isHermitian_capmMatrix lam B G gamma delta d)) ∧
      (∀ ⦃T : ℝ⦄, 0 < T → ∀ (z : EuclideanSpace ℝ (Fin K)) (y : Fin K),
        ‖gradient (fun w ↦
            capmLoss (capmMatrix lam B G gamma delta d) (softmaxVec (T⁻¹ • w)) y) z‖ ≤
          capmMaxEig (isHermitian_capmMatrix lam B G gamma delta d) / (Real.sqrt 2 * T)) := by
  have hA := isHermitian_capmMatrix lam B G gamma delta d
  have hA_pos := posDef_capmMatrix hlam B G hgamma hdelta hd
  refine ⟨hA_pos, lam_le_capmMinEig lam B G hgamma hdelta hd, capm_properties hA hA_pos⟩

/-! ### Concrete `K = 3` nontrivial witness -/

/-- Nontrivial `3 × 2` class-embedding factor matrix `B` for the `K = 3` CAPM witness. -/
noncomputable def capmWitnessB : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 1, 1; 0, 1]

/-- `capmWitnessB` is nonzero. -/
theorem capmWitnessB_ne_zero : capmWitnessB ≠ 0 := by
  intro h
  have h00 : capmWitnessB 0 0 = (0 : Matrix (Fin 3) (Fin 2) ℝ) 0 0 :=
    congr_fun (congr_fun h 0) 0
  simp [capmWitnessB] at h00

/-- Nontrivial class-similarity graph `K_3` on `Fin 3` for the `K = 3` CAPM witness. -/
abbrev capmWitnessGraph : SimpleGraph (Fin 3) := ⊤

/-- `capmWitnessGraph` is nontrivial (`capmWitnessGraph ≠ ⊥`). -/
theorem capmWitnessGraph_ne_bot : capmWitnessGraph ≠ ⊥ := by
  intro h
  have hadj : capmWitnessGraph.Adj 0 1 := by decide
  rw [h] at hadj
  exact hadj

/-- Positive tail-weight vector `d = ![1, 2, 4]` for the `K = 3` CAPM witness. -/
noncomputable def capmWitnessTail : Fin 3 → ℝ :=
  ![1, 2, 4]

/-- Every entry of `capmWitnessTail` is nonnegative. -/
theorem capmWitnessTail_nonneg : ∀ i : Fin 3, 0 ≤ capmWitnessTail i := by
  intro i
  fin_cases i <;> norm_num [capmWitnessTail]

/-- Concrete `K = 3` CAPM matrix with `λ = 1`, `B = capmWitnessB`, `G = K_3`, `γ = 1`, `δ = 1`,
and `d = ![1, 2, 4]`. -/
noncomputable def capmWitnessMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  capmMatrix 1 capmWitnessB capmWitnessGraph 1 1 capmWitnessTail

/-- `capmWitnessMatrix` is Hermitian. -/
theorem isHermitian_capmWitnessMatrix : capmWitnessMatrix.IsHermitian :=
  isHermitian_capmMatrix 1 capmWitnessB capmWitnessGraph 1 1 capmWitnessTail

/-- `capmWitnessMatrix` is positive definite. -/
theorem posDef_capmWitnessMatrix : capmWitnessMatrix.PosDef :=
  posDef_capmMatrix (by norm_num) capmWitnessB capmWitnessGraph (by norm_num) (by norm_num)
    capmWitnessTail_nonneg

/-- Verification of strict propriety, conditional regret, quadratic Bregman divergence bounds,
loss range, logit gradient bound, and eigenvalue lower bound `1 ≤ λ_min` on the concrete `K = 3`
CAPM witness `capmWitnessMatrix`. -/
theorem capmWitness_properties :
    capmWitnessMatrix.PosDef ∧
      (1 : ℝ) ≤ capmMinEig isHermitian_capmWitnessMatrix ∧
      0 < capmMinEig isHermitian_capmWitnessMatrix ∧
      (IsStrictlyProperScore 3 (capmLoss capmWitnessMatrix) ∧
        IsStrictlyProperScore 3 (bregmanScore (capmGenerator capmWitnessMatrix))) ∧
      (∀ ⦃η p : EuclideanSpace ℝ (Fin 3)⦄, η ∈ probSimplex 3 → p ∈ probSimplex 3 →
        conditionalRisk (capmGenerator capmWitnessMatrix) η p -
            conditionalRisk (capmGenerator capmWitnessMatrix) η η =
          (1 / 2 : ℝ) * ⟪η - p, capmWitnessMatrix.toEuclideanLin (η - p)⟫_ℝ ∧
        (∑ y : Fin 3, η y * capmLoss capmWitnessMatrix p y) -
            (∑ y : Fin 3, η y * capmLoss capmWitnessMatrix η y) =
          (1 / 2 : ℝ) * ⟪η - p, capmWitnessMatrix.toEuclideanLin (η - p)⟫_ℝ) ∧
      (∀ ⦃η p : EuclideanSpace ℝ (Fin 3)⦄, η ∈ probSimplex 3 → p ∈ probSimplex 3 →
        capmMinEig isHermitian_capmWitnessMatrix / 2 * ‖η - p‖ ^ 2 ≤
            bregmanDivergence (capmGenerator capmWitnessMatrix) η p ∧
          bregmanDivergence (capmGenerator capmWitnessMatrix) η p ≤
            capmMaxEig isHermitian_capmWitnessMatrix / 2 * ‖η - p‖ ^ 2) ∧
      (∀ ⦃p : EuclideanSpace ℝ (Fin 3)⦄, p ∈ probSimplex 3 → ∀ y : Fin 3,
        0 ≤ capmLoss capmWitnessMatrix p y ∧
          capmLoss capmWitnessMatrix p y ≤ capmMaxEig isHermitian_capmWitnessMatrix) ∧
      (∀ ⦃T : ℝ⦄, 0 < T → ∀ (z : EuclideanSpace ℝ (Fin 3)) (y : Fin 3),
        ‖gradient (fun w ↦ capmLoss capmWitnessMatrix (softmaxVec (T⁻¹ • w)) y) z‖ ≤
          capmMaxEig isHermitian_capmWitnessMatrix / (Real.sqrt 2 * T)) :=
  capm_structured_properties (by norm_num) capmWitnessB capmWitnessGraph (by norm_num)
    (by norm_num) capmWitnessTail_nonneg

/-- Strict regret separation on `capmWitnessMatrix` between the uniform distribution
`uniformDist 3` and the vertex distribution `EuclideanSpace.single 0 (1 : ℝ)`. -/
theorem capmWitness_strict_regret_example :
    conditionalRisk (capmGenerator capmWitnessMatrix) (uniformDist 3) (uniformDist 3) <
      conditionalRisk (capmGenerator capmWitnessMatrix) (uniformDist 3)
        (EuclideanSpace.single 0 (1 : ℝ)) := by
  have hne : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ uniformDist 3 := by
    intro h
    have h0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) 0 = uniformDist 3 0 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp only [PiLp.single_apply, ↓reduceIte, uniformDist_apply] at h0
    norm_num at h0
  exact isStrictlyProperScore_bregmanScore_capmGenerator isHermitian_capmWitnessMatrix
    posDef_capmWitnessMatrix (uniformDist_mem_probSimplex 3) (single_mem_probSimplex 0) hne

end Papers.arxiv_2606_29471
