module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aada Hakula, Pauliina Hirvi, Nuutti Hyvönen,
   Altti Jääskeläinen, Ville Kolehmainen, "Projections for handling uncertainties and enabling
   domain truncation in diffuse optical tomography", arXiv:2604.26548 (v1),
   https://arxiv.org/abs/2604.26548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Bayesian Reconstruction Algorithm for Projected Diffuse Optical Tomography

Finite-dimensional Bayesian linear-Gaussian reconstruction and projection analysis for diffuse
optical tomography (`arXiv:2604.26548v1`), covering unprojected inversion, projected estimators,
exact degenerate-Gaussian conditioning, Loewner monotonicity, commutation repairs, and
counterexamples.

## Main declarations

* `Papers.arxiv_2604_26548.weightedNormSq`, `Papers.arxiv_2604_26548.posteriorMean`,
  `Papers.arxiv_2604_26548.posteriorCov`, `Papers.arxiv_2604_26548.posteriorCovPrecision`,
  `Papers.arxiv_2604_26548.posteriorMeanPrecision`.
* `Papers.arxiv_2604_26548.posDef_mul_mul_transpose_add`,
  `Papers.arxiv_2604_26548.posDef_priorInv_add_gram`,
  `Papers.arxiv_2604_26548.posSemidef_posteriorCov`,
  `Papers.arxiv_2604_26548.posteriorCov_eq_posteriorCovPrecision`,
  `Papers.arxiv_2604_26548.posteriorMean_eq_posteriorMeanPrecision`,
  `Papers.arxiv_2604_26548.posterior_completion_of_square`,
  `Papers.arxiv_2604_26548.multivariateGaussianPDFReal_likelihood_mul_prior`,
  `Papers.arxiv_2604_26548.condDistrib_linearGaussian`.
* `Papers.arxiv_2604_26548.hasLaw_proj_noise`,
  `Papers.arxiv_2604_26548.projPosteriorCovPrecision`,
  `Papers.arxiv_2604_26548.projPosteriorMeanPrecision`,
  `Papers.arxiv_2604_26548.projPosteriorMean`, `Papers.arxiv_2604_26548.projPosteriorCov`,
  `Papers.arxiv_2604_26548.projPosteriorCov_eq_projPosteriorCovPrecision`,
  `Papers.arxiv_2604_26548.projPosteriorMean_eq_projPosteriorMeanPrecision`,
  `Papers.arxiv_2604_26548.projPosterior_completion_of_square`,
  `Papers.arxiv_2604_26548.posSemidef_projPosteriorCov`,
  `Papers.arxiv_2604_26548.projPosteriorMean_add_nuisance`.
* `Papers.arxiv_2604_26548.exactProjPosteriorMean`,
  `Papers.arxiv_2604_26548.exactProjPosteriorCov`,
  `Papers.arxiv_2604_26548.condDistrib_projected_linearGaussian`,
  `Papers.arxiv_2604_26548.posteriorCov_le_exactProjPosteriorCov`,
  `Papers.arxiv_2604_26548.covariancePseudoInverse_proj_mul_mul_transpose`,
  `Papers.arxiv_2604_26548.projPosteriorCov_eq_exactProjPosteriorCov_of_commute`,
  `Papers.arxiv_2604_26548.projPosteriorMean_eq_exactProjPosteriorMean_of_commute`,
  `Papers.arxiv_2604_26548.posteriorCov_le_projPosteriorCov_of_commute`,
  `Papers.arxiv_2604_26548.commute_smul_one`,
  `Papers.arxiv_2604_26548.commute_fromBlocks_diag_scalar`,
  `Papers.arxiv_2604_26548.exists_noncommuting_projection_counterexample`.

## Source correspondence

From `projection_manuscript_AH_NH_AJ.tex` (`arXiv:2604.26548v1`),
`\label{sec:background}`: `\label{eq:Bayesian_system}`–`\label{eq:priors}`
(`condDistrib_linearGaussian`), `\label{eq:posterior}` (`posterior_completion_of_square`,
`multivariateGaussianPDFReal_likelihood_mul_prior`), `\label{eq:mean}`–`\label{eq:cov}`
(`posteriorMean`, `posteriorCov`, `posteriorCovPrecision`, `posteriorMeanPrecision`,
`posteriorCov_eq_posteriorCovPrecision`, `posteriorMean_eq_posteriorMeanPrecision`),
`\label{eq:proj_eq}` (`hasLaw_proj_noise`), `\label{eq:Pposterior}`–`\label{eq:Pcov}`
(`projPosteriorCovPrecision`, `projPosteriorMeanPrecision`, `projPosteriorMean`, `projPosteriorCov`,
`projPosterior_completion_of_square`, `projPosteriorCov_eq_projPosteriorCovPrecision`,
`projPosteriorMean_eq_projPosteriorMeanPrecision`), and the remark following `\label{eq:Pcov}`
(`exactProjPosteriorMean`, `exactProjPosteriorCov`, `condDistrib_projected_linearGaussian`,
`posteriorCov_le_exactProjPosteriorCov`, `posteriorCov_le_projPosteriorCov_of_commute`,
`exists_noncommuting_projection_counterexample`).

## Formalization Notes

Two statement discrepancies in `\label{sec:background}` of `arXiv:2604.26548v1`:
1. In `\label{eq:Pposterior}`–`\label{eq:Pcov}`, $(P \Gamma_e P^\top)^\dagger$ is replaced by
   $P^\top \Gamma_e^{-1} P$. This holds when `Commute Proj Γe` (e.g. isotropic or block-diagonal
   noise), but fails otherwise; the exact conditional distribution of $X \mid P Y$ uses
   $(P (J \Gamma_x J^\top + \Gamma_e) P^\top)^\dagger$.
2. In the remark following `\label{eq:Pcov}`, $\Gamma_{\mathrm{post}} \le \Gamma_{\mathrm{post}, P}$
   holds unconditionally for `exactProjPosteriorCov` (and for `projPosteriorCov` under
   `Commute Proj Γe`), but fails for `projPosteriorCov` when $P \Gamma_e \neq \Gamma_e P$
   (counterexample on $\Gamma_e = \mathrm{diag}(1, 100)$).
-/

@[expose] public section

namespace Papers.arxiv_2604_26548

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder RealInnerProductSpace

/-! ### Private matrix and Gaussian helpers -/

section PrivateHelpers

private lemma conjTranspose_eq_transpose_real {p q : Type*} (A : Matrix p q ℝ) : Aᴴ = Aᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial A
private lemma mul_inv_eq_one_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A * A⁻¹ = 1 :=
  A.mul_nonsing_inv ((isUnit_iff_isUnit_det A).mp hA.isUnit)
private lemma inv_mul_eq_one_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  A.nonsing_inv_mul ((isUnit_iff_isUnit_det A).mp hA.isUnit)
private lemma inv_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A⁻¹⁻¹ = A := by
  let _ : Invertible A := hA.isUnit.invertible
  simpa only [invOf_eq_nonsing_inv] using Matrix.inv_inv_of_invertible A
private lemma isSymm_of_posSemidef {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
private lemma ofLp_toEuclideanLin {p q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (x : EuclideanSpace ℝ q) : (A.toEuclideanLin x).ofLp = A.mulVec x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A x

private lemma det_add_mul_mul_eq_mul_det {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {A₁ : Matrix n n ℝ} (A₂ : Matrix n k ℝ)
    {A₃ : Matrix k k ℝ} (A₄ : Matrix k n ℝ) (hA₁ : IsUnit A₁) (hA₃ : IsUnit A₃) :
    (A₁ + A₂ * A₃ * A₄).det = A₁.det * A₃.det * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂).det := by
  have hA₁det := (isUnit_iff_isUnit_det A₁).mp hA₁
  have hA₃det := (isUnit_iff_isUnit_det A₃).mp hA₃
  have hfac : (1 : Matrix k k ℝ) + A₄ * A₁⁻¹ * (A₂ * A₃) = (A₃⁻¹ + A₄ * A₁⁻¹ * A₂) * A₃ := by
    rw [Matrix.add_mul, Matrix.nonsing_inv_mul A₃ hA₃det]; simp only [Matrix.mul_assoc]
  calc (A₁ + A₂ * A₃ * A₄).det = A₁.det * (1 + A₄ * A₁⁻¹ * (A₂ * A₃)).det :=
        Matrix.det_add_mul (A₂ * A₃) A₄ hA₁det
    _ = A₁.det * ((A₃⁻¹ + A₄ * A₁⁻¹ * A₂) * A₃).det := by rw [hfac]
    _ = A₁.det * A₃.det * (A₃⁻¹ + A₄ * A₁⁻¹ * A₂).det := by rw [Matrix.det_mul]; ring
private lemma isHermitian_fromBlocks_diag {ι κ : Type*} {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (fromBlocks A (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) D).IsHermitian := by
  ext (i | i) (j | j) <;> simp
  · simpa using (hA.apply j i).symm
  · simpa using (hD.apply j i).symm
private lemma fromBlocks_diag_quad {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) (v : ι ⊕ κ → ℝ) :
    star v ⬝ᵥ (fromBlocks A (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) D *ᵥ v) =
      star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) +
        star (v ∘ Sum.inr) ⬝ᵥ (D *ᵥ (v ∘ Sum.inr)) := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply]
private lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) D).PosSemidef := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_fromBlocks_diag hA.isHermitian hD.isHermitian, fun v ↦ ?_⟩
  rw [fromBlocks_diag_quad]; exact add_nonneg (hA.dotProduct_mulVec_nonneg _)
    (hD.dotProduct_mulVec_nonneg _)
private lemma posDef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) D).PosDef := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_fromBlocks_diag hA.isHermitian hD.isHermitian, fun v hv ↦ ?_⟩
  rw [fromBlocks_diag_quad]
  by_cases hl : v ∘ Sum.inl = 0
  · have hr : v ∘ Sum.inr ≠ 0 := fun hz ↦ hv (by ext (i | j); exacts [congrFun hl i, congrFun hz j])
    exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hD.dotProduct_mulVec_pos hr)
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl)
      (hD.posSemidef.dotProduct_mulVec_nonneg _)
private lemma commute_inv_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {Proj N : Matrix m m ℝ} (hN : N.PosDef) (hcomm : Commute Proj N) : Commute Proj N⁻¹ := by
  rw [Commute, SemiconjBy]
  calc Proj * N⁻¹ = N⁻¹ * (N * Proj) * N⁻¹ := by
        rw [← Matrix.mul_assoc N⁻¹ N Proj, inv_mul_eq_one_of_posDef hN, Matrix.one_mul]
    _ = N⁻¹ * (Proj * N) * N⁻¹ := by rw [hcomm.eq]
    _ = N⁻¹ * Proj := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_inv_eq_one_of_posDef hN, Matrix.mul_one]

private lemma hasLaw_fromCols_proj {ι κ ι' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι']
    {S₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS₀ : S₀.PosSemidef)
    (L : Matrix ι' (ι ⊕ κ) ℝ) {Γ : Matrix ι' ι' ℝ} (hL : L * S₀ * Lᵀ = Γ)
    {f : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι'} (hfm : Measurable f)
    (hf : ∀ x, f x = L.toEuclideanLin x + 0) :
    HasLaw f (multivariateGaussian 0 Γ) (multivariateGaussian 0 S₀) := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (ι ⊕ κ)) hS₀ L 0
  rw [map_zero, add_zero, hL] at hmap
  exact ⟨hfm.aemeasurable, (funext hf) ▸ hmap⟩

private lemma hasLaw_sumEquivProd_symm_indep_gaussian {n m Ω : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ n} {E : Ω → EuclideanSpace ℝ m}
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosSemidef) (hΓe : Γe.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 Γx) P)
    (hE : HasLaw E (multivariateGaussian 0 Γe) P) (hXE : IndepFun X E P) :
    HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := n) (κ := m)).symm (X ω, E ω))
      (multivariateGaussian 0 (fromBlocks Γx (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) Γe)) P := by
  let S₀ : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks Γx 0 0 Γe
  have hS₀ : S₀.PosSemidef := posSemidef_fromBlocks_diag hΓx hΓe
  let μ₀ : Measure (EuclideanSpace ℝ (n ⊕ m)) := multivariateGaussian 0 S₀
  have hmarg₁ : HasLaw (fun x : EuclideanSpace ℝ (n ⊕ m) ↦ (EuclideanSpace.sumEquivProd x).1)
      (multivariateGaussian 0 Γx) μ₀ :=
    hasLaw_fromCols_proj hS₀ (fromCols (1 : Matrix n n ℝ) (0 : Matrix n m ℝ))
      (by simp [S₀, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows])
      (by fun_prop) fun x ↦ by
        ext i; change (EuclideanSpace.sumEquivProd x).1 i =
          ((fromCols (1 : Matrix n n ℝ) (0 : Matrix n m ℝ)).toEuclideanLin x).ofLp i + 0
        rw [ofLp_toEuclideanLin, Matrix.fromCols_mulVec]; simp
  have hmarg₂ : HasLaw (fun x : EuclideanSpace ℝ (n ⊕ m) ↦ (EuclideanSpace.sumEquivProd x).2)
      (multivariateGaussian 0 Γe) μ₀ :=
    hasLaw_fromCols_proj hS₀ (fromCols (0 : Matrix m n ℝ) (1 : Matrix m m ℝ))
      (by simp [S₀, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows])
      (by fun_prop) fun x ↦ by
        ext i; change (EuclideanSpace.sumEquivProd x).2 i =
          ((fromCols (0 : Matrix m n ℝ) (1 : Matrix m m ℝ)).toEuclideanLin x).ofLp i + 0
        rw [ofLp_toEuclideanLin, Matrix.fromCols_mulVec]; simp
  have hindep_μ₀ :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hS₀).mpr (by ext; rfl)
  have hprod_μ₀ : μ₀.map (fun x : EuclideanSpace ℝ (n ⊕ m) ↦
        ((EuclideanSpace.sumEquivProd x).1, (EuclideanSpace.sumEquivProd x).2)) =
      (multivariateGaussian 0 Γx).prod (multivariateGaussian 0 Γe) :=
    ((indepFun_iff_hasLaw_prodMk_prod hmarg₁ hmarg₂).mp hindep_μ₀).map_eq
  have hprod_P : P.map (fun ω ↦ (X ω, E ω)) =
      (multivariateGaussian 0 Γx).prod (multivariateGaussian 0 Γe) :=
    ((indepFun_iff_hasLaw_prodMk_prod hX hE).mp hXE).map_eq
  refine ⟨by fun_prop, ?_⟩
  change P.map (⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := n) (κ := m)).symm ∘
      fun ω ↦ (X ω, E ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.aemeasurable.prodMk hE.aemeasurable),
    hprod_P, ← hprod_μ₀, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
  have hcomp : ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := n) (κ := m)).symm ∘
      fun x ↦ ((EuclideanSpace.sumEquivProd x).1, (EuclideanSpace.sumEquivProd x).2)) = id := by
    funext x; ext (i | j) <;> rfl
  rw [hcomp, Measure.map_id]

private lemma condDistrib_affine_linearGaussian {n m Ω : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ n} {E : Ω → EuclideanSpace ℝ m}
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosSemidef) (hΓe : Γe.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 Γx) P)
    (hE : HasLaw E (multivariateGaussian 0 Γe) P)
    (hXE : IndepFun X E P) (A : Matrix m n ℝ) (B : Matrix m m ℝ) :
    condDistrib X (fun ω ↦ A.toEuclideanLin (X ω) + B.toEuclideanLin (E ω)) P =ᵐ[
      P.map (fun ω ↦ A.toEuclideanLin (X ω) + B.toEuclideanLin (E ω))]
        fun y ↦ multivariateGaussian
          (WithLp.toLp 2 ((Γx * Aᵀ *
            (A * Γx * Aᵀ + B * Γe * Bᵀ).covariancePseudoInverse).mulVec y.ofLp))
          (Γx - Γx * Aᵀ * (A * Γx * Aᵀ + B * Γe * Bᵀ).covariancePseudoInverse * A * Γx) := by
  let W : Ω → EuclideanSpace ℝ (n ⊕ m) :=
    fun ω ↦ (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := n) (κ := m)).symm (X ω, E ω)
  have hW := hasLaw_sumEquivProd_symm_indep_gaussian hΓx hΓe hX hE hXE
  let L : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 1 0 A B
  let Z : Ω → EuclideanSpace ℝ (n ⊕ m) := fun ω ↦ L.toEuclideanLin (W ω)
  let S : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    fromBlocks Γx (Γx * Aᵀ) (A * Γx) (A * Γx * Aᵀ + B * Γe * Bᵀ)
  have hS₀ : (fromBlocks Γx (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) Γe).PosSemidef :=
    posSemidef_fromBlocks_diag hΓx hΓe
  have hLS : L * fromBlocks Γx 0 0 Γe * Lᵀ = S := by
    have h1 : L * fromBlocks Γx (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) Γe =
        fromBlocks Γx 0 (A * Γx) (B * Γe) := by simp [L, fromBlocks_multiply]
    have hLT : Lᵀ = fromBlocks 1 Aᵀ 0 Bᵀ := by
      ext (i | i) (j | j) <;> simp [L, Matrix.one_apply, eq_comm]
    rw [h1, hLT, fromBlocks_multiply]; ext (i | i) (j | j) <;> simp [S, Matrix.mul_assoc]
  have hS : S.PosSemidef := by
    rw [← hLS, ← conjTranspose_eq_transpose_real L]; exact hS₀.mul_mul_conjTranspose_same L
  have hZ : HasLaw Z (multivariateGaussian 0 S) P := by
    have hmap : HasLaw (fun x : EuclideanSpace ℝ (n ⊕ m) ↦ L.toEuclideanLin x + 0)
        (multivariateGaussian (L.toEuclideanLin 0 + 0) (L * fromBlocks Γx 0 0 Γe * Lᵀ))
        (multivariateGaussian 0 (fromBlocks Γx 0 0 Γe)) :=
      ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hS₀ L 0⟩
    rw [map_zero, add_zero, hLS] at hmap
    have hcomp : Z = (fun x : EuclideanSpace ℝ (n ⊕ m) ↦ L.toEuclideanLin x + 0) ∘ W := by
      funext ω; simp [Z]
    rw [hcomp]; exact hmap.comp hW
  have hZ₁ : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1) = X := by
    funext ω; ext i; change (L.toEuclideanLin (W ω)).ofLp (Sum.inl i) = X ω i
    rw [ofLp_toEuclideanLin]
    simp only [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, Matrix.one_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
  have hZ₂ : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) =
      fun ω ↦ A.toEuclideanLin (X ω) + B.toEuclideanLin (E ω) := by
    funext ω; ext j; change (L.toEuclideanLin (W ω)).ofLp (Sum.inr j) =
      (A.toEuclideanLin (X ω)).ofLp j + (B.toEuclideanLin (E ω)).ofLp j
    rw [ofLp_toEuclideanLin, ofLp_toEuclideanLin, ofLp_toEuclideanLin]
    simp only [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂]; rfl
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian Z 0 hZ hS
  rw [hZ₁, hZ₂] at hcond
  refine hcond.mono fun y hy ↦ ?_
  rw [hy, EuclideanSpace.gaussianCondKernel_apply]; congr 1
  · rw [EuclideanSpace.gaussianCondMean_def]
    simp only [ContinuousLinearEquiv.map_zero, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_add]
    ext i; change ((S.submatrix Sum.inl Sum.inr *
      (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin y).ofLp i = _
    rw [ofLp_toEuclideanLin]; rfl
  · rw [Matrix.gaussianCondCov_def]
    have h11 : S.submatrix Sum.inl Sum.inl = Γx := rfl
    have h12 : S.submatrix Sum.inl Sum.inr = Γx * Aᵀ := rfl
    have h21 : S.submatrix Sum.inr Sum.inl = A * Γx := rfl
    have h22 : S.submatrix Sum.inr Sum.inr = A * Γx * Aᵀ + B * Γe * Bᵀ := rfl
    rw [h11, h12, h21, h22]; simp only [Matrix.mul_assoc]

private lemma eq_covariancePseudoInverse_proj_mul_proj {m : Type*} [Fintype m] [DecidableEq m]
    {Proj M N : Matrix m m ℝ} (hPsym : Proj.IsSymm) (hPidem : Proj * Proj = Proj)
    (hM : M.PosSemidef) (hN : N.PosDef) (hcomm : Commute Proj N)
    (hProjEq : Proj * M * Proj = Proj * N * Proj) :
    (Proj * M * Projᵀ).covariancePseudoInverse = N⁻¹ * Proj := by
  have hcommInv := commute_inv_of_posDef hN hcomm
  let C : Matrix m m ℝ := Proj * M * Projᵀ
  let D : Matrix m m ℝ := N⁻¹ * Proj
  have hCeq : C = Proj * N * Proj := by simp only [C, hPsym.eq, hProjEq]
  have hC : C.PosSemidef := by
    dsimp only [C]; rw [← conjTranspose_eq_transpose_real Proj]
    exact hM.mul_mul_conjTranspose_same Proj
  have hCD : C * D = Proj := by
    rw [hCeq]
    calc (Proj * N * Proj) * (N⁻¹ * Proj) = Proj * (N * Proj) * N⁻¹ * Proj := by
          simp only [Matrix.mul_assoc]
      _ = Proj * (Proj * N) * N⁻¹ * Proj := by rw [← hcomm.eq]
      _ = (Proj * Proj) * (N * N⁻¹) * Proj := by simp only [Matrix.mul_assoc]
      _ = Proj := by rw [hPidem, mul_inv_eq_one_of_posDef hN, Matrix.mul_one, hPidem]
  have hDC : D * C = Proj := by
    rw [hCeq]
    calc (N⁻¹ * Proj) * (Proj * N * Proj) = N⁻¹ * (Proj * Proj) * (N * Proj) := by
          simp only [Matrix.mul_assoc]
      _ = N⁻¹ * (Proj * N) * Proj := by rw [hPidem]; simp only [Matrix.mul_assoc]
      _ = (N⁻¹ * N) * (Proj * Proj) := by rw [hcomm.eq]; simp only [Matrix.mul_assoc]
      _ = Proj := by rw [inv_mul_eq_one_of_posDef hN, Matrix.one_mul, hPidem]
  refine (Matrix.eq_covariancePseudoInverse_of_penrose hC ?_ ?_ ?_ ?_).symm
  · rw [hCD, hCeq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPidem]
  · rw [hDC, ← Matrix.mul_assoc, hcommInv.eq, Matrix.mul_assoc, hPidem]
  · rw [hCD, isHermitian_iff_isSymm]; exact hPsym
  · rw [hDC, isHermitian_iff_isSymm]; exact hPsym

end PrivateHelpers

/-! ### 1. Weighted quadratic norm and unprojected linear-Gaussian Bayesian inversion -/

section WeightedNorm

variable {ι : Type*} [Fintype ι]

/-- Weighted quadratic form `‖v‖_B^2 := vᵀ B v` associated with a matrix `B` and vector `v`. -/
def weightedNormSq (B : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ B.mulVec v
/-- Definitional expansion of `Papers.arxiv_2604_26548.weightedNormSq`. -/
lemma weightedNormSq_def (B : Matrix ι ι ℝ) (v : ι → ℝ) :
    weightedNormSq B v = v ⬝ᵥ B.mulVec v := rfl
/-- Evaluation of `Papers.arxiv_2604_26548.weightedNormSq` at the zero vector. -/
@[simp, grind =] lemma weightedNormSq_zero_right (B : Matrix ι ι ℝ) :
    weightedNormSq B 0 = 0 := by simp [weightedNormSq_def]
/-- Evaluation of `Papers.arxiv_2604_26548.weightedNormSq` at the zero matrix. -/
@[simp, grind =] lemma weightedNormSq_zero_left (v : ι → ℝ) :
    weightedNormSq (0 : Matrix ι ι ℝ) v = 0 := by simp [weightedNormSq_def]
/-- Negation invariance of `Papers.arxiv_2604_26548.weightedNormSq`. -/
@[simp, grind =] lemma weightedNormSq_neg (B : Matrix ι ι ℝ) (v : ι → ℝ) :
    weightedNormSq B (-v) = weightedNormSq B v := by simp [weightedNormSq_def, Matrix.mulVec_neg]
/-- Quadratic scaling of `Papers.arxiv_2604_26548.weightedNormSq`. -/
@[simp, grind =] lemma weightedNormSq_smul (B : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    weightedNormSq B (c • v) = c ^ 2 * weightedNormSq B v := by
  simp only [weightedNormSq_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]; ring
/-- Nonnegativity of `Papers.arxiv_2604_26548.weightedNormSq` for a positive-semidefinite
matrix. -/
lemma weightedNormSq_nonneg {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (v : ι → ℝ) :
    0 ≤ weightedNormSq B v := by
  simpa only [weightedNormSq_def, star_trivial] using hB.dotProduct_mulVec_nonneg v
/-- Strict positivity of `Papers.arxiv_2604_26548.weightedNormSq` on nonzero vectors for a
positive-definite matrix. -/
lemma weightedNormSq_pos {B : Matrix ι ι ℝ} (hB : B.PosDef) {v : ι → ℝ} (hv : v ≠ 0) :
    0 < weightedNormSq B v := by
  simpa only [weightedNormSq_def, star_trivial] using hB.dotProduct_mulVec_pos hv
/-- Bridge between `Papers.arxiv_2604_26548.weightedNormSq` and `Matrix.toEuclideanLin`. -/
lemma weightedNormSq_eq_inner [DecidableEq ι] (B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq B v.ofLp = ⟪v, B.toEuclideanLin v⟫ := by
  rw [weightedNormSq_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_toEuclideanLin, dotProduct_comm]

end WeightedNorm

section UnprojectedDefs

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- Data-space posterior mean estimator `Γx * Jᵀ * (J * Γx * Jᵀ + Γe)⁻¹ * y`. -/
noncomputable def posteriorMean (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ)
    (y : m → ℝ) : n → ℝ := (Γx * Jᵀ * (J * Γx * Jᵀ + Γe)⁻¹).mulVec y
/-- Definitional expansion of `Papers.arxiv_2604_26548.posteriorMean`. -/
lemma posteriorMean_def (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (y : m → ℝ) :
    posteriorMean J Γx Γe y = (Γx * Jᵀ * (J * Γx * Jᵀ + Γe)⁻¹).mulVec y := rfl
/-- Coordinatewise evaluation of `Papers.arxiv_2604_26548.posteriorMean`. -/
@[simp, grind =] lemma posteriorMean_apply (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (y : m → ℝ) (i : n) :
    posteriorMean J Γx Γe y i = (Γx * Jᵀ * (J * Γx * Jᵀ + Γe)⁻¹).mulVec y i := rfl
/-- Evaluation of `Papers.arxiv_2604_26548.posteriorMean` at zero observation. -/
@[simp, grind =] lemma posteriorMean_zero_right (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) : posteriorMean J Γx Γe 0 = 0 := by simp [posteriorMean_def]
/-- Additivity of `Papers.arxiv_2604_26548.posteriorMean` in `y`. -/
lemma posteriorMean_add (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (y₁ y₂ : m → ℝ) :
    posteriorMean J Γx Γe (y₁ + y₂) = posteriorMean J Γx Γe y₁ + posteriorMean J Γx Γe y₂ := by
  simp [posteriorMean_def, Matrix.mulVec_add]
/-- Scalar homogeneity of `Papers.arxiv_2604_26548.posteriorMean` in `y`. -/
lemma posteriorMean_smul (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (c : ℝ)
    (y : m → ℝ) : posteriorMean J Γx Γe (c • y) = c • posteriorMean J Γx Γe y := by
  simp [posteriorMean_def, Matrix.mulVec_smul]

/-- Data-space posterior covariance `Γx - Γx * Jᵀ * (J * Γx * Jᵀ + Γe)⁻¹ * J * Γx`, remaining
well-defined without inverting `Γx`. -/
noncomputable def posteriorCov (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) :
    Matrix n n ℝ := Γx - Γx * Jᵀ * (J * Γx * Jᵀ + Γe)⁻¹ * J * Γx
/-- Definitional expansion of `Papers.arxiv_2604_26548.posteriorCov`. -/
lemma posteriorCov_def (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) :
    posteriorCov J Γx Γe = Γx - Γx * Jᵀ * (J * Γx * Jᵀ + Γe)⁻¹ * J * Γx := rfl
/-- Entrywise evaluation of `Papers.arxiv_2604_26548.posteriorCov`. -/
@[simp, grind =] lemma posteriorCov_apply (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (i j : n) :
    posteriorCov J Γx Γe i j = (Γx - Γx * Jᵀ * (J * Γx * Jᵀ + Γe)⁻¹ * J * Γx) i j := rfl
/-- Evaluation of `Papers.arxiv_2604_26548.posteriorCov` at zero prior covariance. -/
@[simp, grind =] lemma posteriorCov_zero_prior (J : Matrix m n ℝ) (Γe : Matrix m m ℝ) :
    posteriorCov J 0 Γe = 0 := by simp [posteriorCov_def]
/-- Evaluation of `Papers.arxiv_2604_26548.posteriorCov` at zero forward operator. -/
@[simp, grind =] lemma posteriorCov_zero_jacobian (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) :
    posteriorCov (0 : Matrix m n ℝ) Γx Γe = Γx := by simp [posteriorCov_def]

variable [DecidableEq n]

/-- Precision-form posterior covariance `(Γx⁻¹ + Jᵀ * Γe⁻¹ * J)⁻¹`. -/
noncomputable def posteriorCovPrecision (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) : Matrix n n ℝ := (Γx⁻¹ + Jᵀ * Γe⁻¹ * J)⁻¹
/-- Definitional expansion of `Papers.arxiv_2604_26548.posteriorCovPrecision`. -/
lemma posteriorCovPrecision_def (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) :
    posteriorCovPrecision J Γx Γe = (Γx⁻¹ + Jᵀ * Γe⁻¹ * J)⁻¹ := rfl
/-- Entrywise evaluation of `Papers.arxiv_2604_26548.posteriorCovPrecision`. -/
@[simp, grind =] lemma posteriorCovPrecision_apply (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (i j : n) :
    posteriorCovPrecision J Γx Γe i j = (Γx⁻¹ + Jᵀ * Γe⁻¹ * J)⁻¹ i j := rfl

/-- Precision-form posterior mean estimator `(Γx⁻¹ + Jᵀ * Γe⁻¹ * J)⁻¹ * Jᵀ * Γe⁻¹ * y`. -/
noncomputable def posteriorMeanPrecision (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (y : m → ℝ) : n → ℝ :=
  (posteriorCovPrecision J Γx Γe * Jᵀ * Γe⁻¹).mulVec y
/-- Definitional expansion of `Papers.arxiv_2604_26548.posteriorMeanPrecision`. -/
lemma posteriorMeanPrecision_def (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ)
    (y : m → ℝ) :
    posteriorMeanPrecision J Γx Γe y = (posteriorCovPrecision J Γx Γe * Jᵀ * Γe⁻¹).mulVec y := rfl
/-- Coordinatewise evaluation of `Papers.arxiv_2604_26548.posteriorMeanPrecision`. -/
@[simp, grind =] lemma posteriorMeanPrecision_apply (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (y : m → ℝ) (i : n) :
    posteriorMeanPrecision J Γx Γe y i =
      (posteriorCovPrecision J Γx Γe * Jᵀ * Γe⁻¹).mulVec y i := rfl
/-- Evaluation of `Papers.arxiv_2604_26548.posteriorMeanPrecision` at zero observation. -/
@[simp, grind =] lemma posteriorMeanPrecision_zero_right (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) : posteriorMeanPrecision J Γx Γe 0 = 0 := by
  simp [posteriorMeanPrecision_def]
/-- Additivity of `Papers.arxiv_2604_26548.posteriorMeanPrecision` in `y`. -/
lemma posteriorMeanPrecision_add (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ)
    (y₁ y₂ : m → ℝ) :
    posteriorMeanPrecision J Γx Γe (y₁ + y₂) =
      posteriorMeanPrecision J Γx Γe y₁ + posteriorMeanPrecision J Γx Γe y₂ := by
  simp [posteriorMeanPrecision_def, Matrix.mulVec_add]
/-- Scalar homogeneity of `Papers.arxiv_2604_26548.posteriorMeanPrecision` in `y`. -/
lemma posteriorMeanPrecision_smul (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ)
    (c : ℝ) (y : m → ℝ) : posteriorMeanPrecision J Γx Γe (c • y) =
      c • posteriorMeanPrecision J Γx Γe y := by
  simp [posteriorMeanPrecision_def, Matrix.mulVec_smul]

end UnprojectedDefs

section UnprojectedTheory

/-- The marginal data covariance `J * Γx * Jᵀ + Γe` is positive definite whenever `Γx` is
positive semidefinite and `Γe` is positive definite. -/
theorem posDef_mul_mul_transpose_add {m n : Type*} [Finite m] [Fintype n] (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) :
    (J * Γx * Jᵀ + Γe).PosDef := by
  let _ := Fintype.ofFinite m
  have hJ : (J * Γx * Jᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_real J]; exact hΓx.mul_mul_conjTranspose_same J
  exact hΓe.posSemidef_add hJ

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- The data-space posterior covariance `posteriorCov J Γx Γe` is positive semidefinite under
mere positive semidefiniteness of `Γx` and positive definiteness of `Γe`. -/
theorem posSemidef_posteriorCov (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ}
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) : (posteriorCov J Γx Γe).PosSemidef := by
  classical
  let L : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 1 0 J 1
  let S : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks Γx (Γx * Jᵀ) (J * Γx) (J * Γx * Jᵀ + Γe)
  have hS₀ := posSemidef_fromBlocks_diag hΓx hΓe.posSemidef
  have hLS : L * fromBlocks Γx 0 0 Γe * Lᵀ = S := by
    have h1 : L * fromBlocks Γx (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) Γe =
        fromBlocks Γx 0 (J * Γx) Γe := by simp [L, fromBlocks_multiply]
    have hLT : Lᵀ = fromBlocks 1 Jᵀ 0 1 := by
      ext (i | i) (j | j) <;> simp [L, Matrix.one_apply, eq_comm]
    rw [h1, hLT, fromBlocks_multiply]; ext (i | i) (j | j) <;> simp [S, Matrix.mul_assoc]
  have hS : S.PosSemidef :=
    (hLS ▸ conjTranspose_eq_transpose_real L ▸ hS₀.mul_mul_conjTranspose_same L)
  have hD : (J * Γx * Jᵀ + Γe).PosDef := posDef_mul_mul_transpose_add J hΓx hΓe
  let _ : Invertible (J * Γx * Jᵀ + Γe) := hD.isUnit.invertible
  have hconj : (Γx * Jᵀ)ᴴ = J * Γx := by
    rw [conjTranspose_eq_transpose_real, transpose_mul, transpose_transpose,
      (isSymm_of_posSemidef hΓx).eq]
  simpa only [posteriorCov_def, hconj, Matrix.mul_assoc] using
    (PosDef.fromBlocks₂₂ Γx (Γx * Jᵀ) hD).mp (by rwa [hconj] :
      (fromBlocks Γx (Γx * Jᵀ) (Γx * Jᵀ)ᴴ (J * Γx * Jᵀ + Γe)).PosSemidef)

/-- Symmetry of `posteriorCov J Γx Γe` when `Γx` is positive semidefinite and `Γe` is positive
definite. -/
theorem isSymm_posteriorCov (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ}
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) : (posteriorCov J Γx Γe).IsSymm :=
  isSymm_of_posSemidef (posSemidef_posteriorCov J hΓx hΓe)

variable [DecidableEq n]

/-- The precision matrix `Γx⁻¹ + Jᵀ * Γe⁻¹ * J` is positive definite when `Γx` and `Γe` are
positive definite. -/
theorem posDef_priorInv_add_gram (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ}
    (hΓx : Γx.PosDef) (hΓe : Γe.PosDef) : (Γx⁻¹ + Jᵀ * Γe⁻¹ * J).PosDef := by
  rw [← conjTranspose_eq_transpose_real J]
  exact hΓx.inv.add_posSemidef (hΓe.inv.posSemidef.conjTranspose_mul_mul_same J)

/-- The precision-form posterior covariance is positive definite when `Γx` and `Γe` are positive
definite. -/
theorem posDef_posteriorCovPrecision (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ}
    (hΓx : Γx.PosDef) (hΓe : Γe.PosDef) : (posteriorCovPrecision J Γx Γe).PosDef :=
  (posDef_priorInv_add_gram J hΓx hΓe).inv

/-- Woodbury identity equating `posteriorCov` and `posteriorCovPrecision` when `Γx` and `Γe` are
positive definite. -/
theorem posteriorCov_eq_posteriorCovPrecision (J : Matrix m n ℝ) {Γx : Matrix n n ℝ}
    {Γe : Matrix m m ℝ} (hΓx : Γx.PosDef) (hΓe : Γe.PosDef) :
    posteriorCov J Γx Γe = posteriorCovPrecision J Γx Γe := by
  have hW := Matrix.add_mul_mul_inv_eq_sub Γx⁻¹ Jᴴ Γe⁻¹ J hΓx.inv.isUnit hΓe.inv.isUnit
    (hΓe.inv.inv.add_posSemidef (hΓx.inv.inv.posSemidef.mul_mul_conjTranspose_same J)).isUnit
  rw [inv_inv_of_posDef hΓx, inv_inv_of_posDef hΓe, conjTranspose_eq_transpose_real] at hW
  rw [posteriorCovPrecision_def, posteriorCov_def, hW, add_comm Γe (J * Γx * Jᵀ)]

omit [DecidableEq n] in
/-- The data-space posterior covariance is positive definite when `Γx` and `Γe` are positive
definite. -/
theorem posDef_posteriorCov (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ}
    (hΓx : Γx.PosDef) (hΓe : Γe.PosDef) : (posteriorCov J Γx Γe).PosDef := by
  classical
  rw [posteriorCov_eq_posteriorCovPrecision J hΓx hΓe]
  exact posDef_posteriorCovPrecision J hΓx hΓe

/-- Equivalence between `posteriorMean` and `posteriorMeanPrecision` when `Γx` and `Γe` are
positive definite. -/
theorem posteriorMean_eq_posteriorMeanPrecision (J : Matrix m n ℝ) {Γx : Matrix n n ℝ}
    {Γe : Matrix m m ℝ} (hΓx : Γx.PosDef) (hΓe : Γe.PosDef) (y : m → ℝ) :
    posteriorMean J Γx Γe y = posteriorMeanPrecision J Γx Γe y := by
  let A : Matrix n n ℝ := Γx⁻¹ + Jᵀ * Γe⁻¹ * J
  let B : Matrix m m ℝ := J * Γx * Jᵀ + Γe
  have hA : A.PosDef := posDef_priorInv_add_gram J hΓx hΓe
  have hB : B.PosDef := posDef_mul_mul_transpose_add J hΓx.posSemidef hΓe
  have hkey : A * (Γx * Jᵀ) = Jᵀ * Γe⁻¹ * B := by
    calc A * (Γx * Jᵀ) = (Γx⁻¹ * Γx) * Jᵀ + Jᵀ * Γe⁻¹ * (J * Γx * Jᵀ) := by
          simp only [A, Matrix.add_mul, Matrix.mul_assoc]
      _ = Jᵀ * (Γe⁻¹ * Γe) + Jᵀ * Γe⁻¹ * (J * Γx * Jᵀ) := by
          rw [inv_mul_eq_one_of_posDef hΓx, Matrix.one_mul,
            inv_mul_eq_one_of_posDef hΓe, Matrix.mul_one]
      _ = Jᵀ * Γe⁻¹ * B := by simp only [B, Matrix.mul_add, Matrix.mul_assoc, add_comm]
  have hmat : Γx * Jᵀ * B⁻¹ = A⁻¹ * Jᵀ * Γe⁻¹ := by
    rw [← Matrix.one_mul (Γx * Jᵀ), ← inv_mul_eq_one_of_posDef hA, Matrix.mul_assoc A⁻¹,
      Matrix.mul_assoc A⁻¹ (A * (Γx * Jᵀ)), hkey]
    simp only [Matrix.mul_assoc, mul_inv_eq_one_of_posDef hB, Matrix.mul_one]
  rw [posteriorMean_def, posteriorMeanPrecision_def, posteriorCovPrecision_def]
  exact congrArg (fun M ↦ M.mulVec y) hmat

/-- **Completion of the square** for the unprojected linear-Gaussian posterior exponent:
`‖y - J x‖_{Γe⁻¹}^2 + ‖x‖_{Γx⁻¹}^2 = ‖x - x̂_post‖_{Γ_post⁻¹}^2 + ‖y‖_{(J Γx Jᵀ + Γe)⁻¹}^2`
when `Γx` and `Γe` are positive definite. -/
theorem posterior_completion_of_square (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ}
    (hΓx : Γx.PosDef) (hΓe : Γe.PosDef) (y : m → ℝ) (x : n → ℝ) :
    weightedNormSq Γe⁻¹ (y - J.mulVec x) + weightedNormSq Γx⁻¹ x =
      weightedNormSq (posteriorCov J Γx Γe)⁻¹ (x - posteriorMean J Γx Γe y) +
        weightedNormSq (J * Γx * Jᵀ + Γe)⁻¹ y := by
  let A : Matrix n n ℝ := Γx⁻¹ + Jᵀ * Γe⁻¹ * J
  let B : Matrix m m ℝ := J * Γx * Jᵀ + Γe
  have hA : A.PosDef := posDef_priorInv_add_gram J hΓx hΓe
  have hAsym : A.IsSymm := isSymm_of_posSemidef hA.posSemidef
  have hΓeInvSym : Γe⁻¹.IsSymm := isSymm_of_posSemidef hΓe.inv.posSemidef
  have hPostInv : (posteriorCov J Γx Γe)⁻¹ = A := by
    rw [posteriorCov_eq_posteriorCovPrecision J hΓx hΓe, posteriorCovPrecision_def,
      inv_inv_of_posDef hA]
  set xhat : n → ℝ := posteriorMean J Γx Γe y
  have hxhat : xhat = (A⁻¹ * Jᵀ * Γe⁻¹).mulVec y := by
    dsimp [xhat]; rw [posteriorMean_eq_posteriorMeanPrecision J hΓx hΓe y]; rfl
  have hAxhat : A.mulVec xhat = (Jᵀ * Γe⁻¹).mulVec y := by
    rw [hxhat, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_inv_eq_one_of_posDef hA, Matrix.one_mul]
  have hW : B⁻¹ = Γe⁻¹ - Γe⁻¹ * J * A⁻¹ * Jᵀ * Γe⁻¹ := by
    have hW' := Matrix.add_mul_mul_inv_eq_sub Γe J Γx Jᴴ hΓe.isUnit hΓx.isUnit
      (hΓx.inv.add_posSemidef (hΓe.inv.posSemidef.conjTranspose_mul_mul_same J)).isUnit
    rw [conjTranspose_eq_transpose_real J, add_comm Γe (J * Γx * Jᵀ)] at hW'
    simpa only [B, A, Matrix.mul_assoc] using hW'
  have hcross1 : (J.mulVec x) ⬝ᵥ Γe⁻¹.mulVec y = x ⬝ᵥ (Jᵀ * Γe⁻¹).mulVec y := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm]
  have hcross2 : y ⬝ᵥ Γe⁻¹.mulVec (J.mulVec x) = x ⬝ᵥ (Jᵀ * Γe⁻¹).mulVec y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΓeInvSym.eq,
      dotProduct_comm _ (J.mulVec x), hcross1]
  have hquadx : (J.mulVec x) ⬝ᵥ Γe⁻¹.mulVec (J.mulVec x) = x ⬝ᵥ (Jᵀ * Γe⁻¹ * J).mulVec x := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm, Matrix.mul_assoc]
  have hAx : xhat ⬝ᵥ A.mulVec x = x ⬝ᵥ (Jᵀ * Γe⁻¹).mulVec y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsym.eq, hAxhat, dotProduct_comm]
  have hxhatA : xhat ⬝ᵥ A.mulVec xhat = y ⬝ᵥ (Γe⁻¹ * J * A⁻¹ * Jᵀ * Γe⁻¹).mulVec y := by
    rw [hAxhat, hxhat, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΓeInvSym.eq,
      hAsym.inv.eq, Matrix.mulVec_mulVec, dotProduct_comm]; simp only [Matrix.mul_assoc]
  simp only [weightedNormSq_def, hPostInv]
  have hLHS : (y - J.mulVec x) ⬝ᵥ Γe⁻¹.mulVec (y - J.mulVec x) + x ⬝ᵥ Γx⁻¹.mulVec x =
      y ⬝ᵥ Γe⁻¹.mulVec y - 2 * (x ⬝ᵥ (Jᵀ * Γe⁻¹).mulVec y) + x ⬝ᵥ A.mulVec x := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcross1, hcross2, hquadx,
      A, Matrix.add_mulVec, dotProduct_add]; ring
  have hRHS : (x - xhat) ⬝ᵥ A.mulVec (x - xhat) + y ⬝ᵥ B⁻¹.mulVec y =
      y ⬝ᵥ Γe⁻¹.mulVec y - 2 * (x ⬝ᵥ (Jᵀ * Γe⁻¹).mulVec y) + x ⬝ᵥ A.mulVec x := by
    rw [hW, Matrix.sub_mulVec, dotProduct_sub]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [hAx, hxhatA, hAxhat]; ring
  rw [hLHS, hRHS]

/-- Determinant factorization
`(J * Γx * Jᵀ + Γe).det * (posteriorCov J Γx Γe).det = Γe.det * Γx.det` for `Γx, Γe ≻ 0`. -/
theorem det_posteriorCov_mul_det (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ}
    (hΓx : Γx.PosDef) (hΓe : Γe.PosDef) :
    (J * Γx * Jᵀ + Γe).det * (posteriorCov J Γx Γe).det = Γe.det * Γx.det := by
  let A : Matrix n n ℝ := Γx⁻¹ + Jᵀ * Γe⁻¹ * J
  have hA : A.PosDef := posDef_priorInv_add_gram J hΓx hΓe
  have hdetS : (J * Γx * Jᵀ + Γe).det = Γe.det * Γx.det * A.det := by
    rw [add_comm (J * Γx * Jᵀ) Γe]
    exact det_add_mul_mul_eq_mul_det J Jᵀ hΓe.isUnit hΓx.isUnit
  have hdetPost : (posteriorCov J Γx Γe).det = A.det⁻¹ := by
    rw [posteriorCov_eq_posteriorCovPrecision J hΓx hΓe, posteriorCovPrecision_def,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hdetS, hdetPost, mul_assoc, mul_inv_cancel₀ hA.det_pos.ne', mul_one]

/-- Exact Gaussian density factorization for `\label{eq:posterior}`:
the likelihood density `N(0, Γe)` at `y - J x` times the prior density `N(0, Γx)` at `x`
equals the marginal data density `N(0, J Γx Jᵀ + Γe)` at `y` times the posterior Gaussian density
`N(x̂_post, Γ_post)` at `x`. -/
theorem multivariateGaussianPDFReal_likelihood_mul_prior (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosDef) (hΓe : Γe.PosDef)
    (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 Γe (y - J.toEuclideanLin x) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 Γx x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (J * Γx * Jᵀ + Γe) y *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (posteriorMean J Γx Γe y.ofLp)) (posteriorCov J Γx Γe) x := by
  let S : Matrix m m ℝ := J * Γx * Jᵀ + Γe
  let Γpost : Matrix n n ℝ := posteriorCov J Γx Γe
  let μ : EuclideanSpace ℝ n := WithLp.toLp 2 (posteriorMean J Γx Γe y.ofLp)
  have hS : S.PosDef := posDef_mul_mul_transpose_add J hΓx.posSemidef hΓe
  have hΓpost : Γpost.PosDef := posDef_posteriorCov J hΓx hΓe
  have hdet_eq : Γe.det ^ (-(1 : ℝ) / 2) * Γx.det ^ (-(1 : ℝ) / 2) =
      S.det ^ (-(1 : ℝ) / 2) * Γpost.det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow hΓe.det_pos.le hΓx.det_pos.le,
      ← Real.mul_rpow hS.det_pos.le hΓpost.det_pos.le, det_posteriorCov_mul_det J hΓx hΓe]
  have hexp :
      Real.exp (-⟪(y - J.toEuclideanLin x) - 0,
          Γe⁻¹.toEuclideanLin ((y - J.toEuclideanLin x) - 0)⟫ / 2) *
        Real.exp (-⟪x - 0, Γx⁻¹.toEuclideanLin (x - 0)⟫ / 2) =
      Real.exp (-⟪y - 0, S⁻¹.toEuclideanLin (y - 0)⟫ / 2) *
        Real.exp (-⟪x - μ, Γpost⁻¹.toEuclideanLin (x - μ)⟫ / 2) := by
    have hq₁ : ⟪(y - J.toEuclideanLin x) - 0, Γe⁻¹.toEuclideanLin ((y - J.toEuclideanLin x) - 0)⟫ =
        weightedNormSq Γe⁻¹ (y.ofLp - J.mulVec x.ofLp) := by
      rw [sub_zero, ← weightedNormSq_eq_inner]; rfl
    have hq₂ : ⟪x - 0, Γx⁻¹.toEuclideanLin (x - 0)⟫ = weightedNormSq Γx⁻¹ x.ofLp := by
      rw [sub_zero, ← weightedNormSq_eq_inner]
    have hq₃ : ⟪x - μ, Γpost⁻¹.toEuclideanLin (x - μ)⟫ =
        weightedNormSq Γpost⁻¹ (x.ofLp - posteriorMean J Γx Γe y.ofLp) := by
      rw [← weightedNormSq_eq_inner]; rfl
    have hq₄ : ⟪y - 0, S⁻¹.toEuclideanLin (y - 0)⟫ = weightedNormSq S⁻¹ y.ofLp := by
      rw [sub_zero, ← weightedNormSq_eq_inner]
    rw [hq₁, hq₂, hq₃, hq₄, ← Real.exp_add, ← Real.exp_add]
    congr 1; linarith [posterior_completion_of_square J hΓx hΓe y.ofLp x.ofLp]
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hreord : ∀ a b c d e f : ℝ, (a * c * e) * (b * d * f) = (a * b) * (c * d) * (e * f) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hreord, hdet_eq, hexp, ← hreord]

omit [DecidableEq n] in
/-- Strict positivity of the normalizing marginal data density in
`Papers.arxiv_2604_26548.multivariateGaussianPDFReal_likelihood_mul_prior`. -/
theorem multivariateGaussianPDFReal_marginal_pos (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef)
    (y : EuclideanSpace ℝ m) :
    0 < TauCeti.Probability.multivariateGaussianPDFReal 0 (J * Γx * Jᵀ + Γe) y :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (posDef_mul_mul_transpose_add J hΓx hΓe).det_pos 0 y

/-- **Measure-theoretic linear-Gaussian Bayes theorem**:
for independent zero-mean Gaussian vectors `X ~ N(0, Γx)` (`Γx.PosSemidef`) and `E ~ N(0, Γe)`
(`Γe.PosDef`) with observation `Y = J X + E`, the regular conditional distribution of `X` given
`Y` equals `y ↦ multivariateGaussian (posteriorMean J Γx Γe y) (posteriorCov J Γx Γe)` almost
surely under the marginal law of `Y`. -/
theorem condDistrib_linearGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ}
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef)
    {X : Ω → EuclideanSpace ℝ n} {E : Ω → EuclideanSpace ℝ m}
    (hX : HasLaw X (multivariateGaussian 0 Γx) P)
    (hE : HasLaw E (multivariateGaussian 0 Γe) P) (hXE : IndepFun X E P) :
    condDistrib X (fun ω ↦ J.toEuclideanLin (X ω) + E ω) P =ᵐ[
      P.map (fun ω ↦ J.toEuclideanLin (X ω) + E ω)]
        fun y ↦ multivariateGaussian
          (WithLp.toLp 2 (posteriorMean J Γx Γe y.ofLp)) (posteriorCov J Γx Γe) := by
  have hcond := condDistrib_affine_linearGaussian hΓx hΓe.posSemidef hX hE hXE J 1
  have hS : (J * Γx * Jᵀ + (1 : Matrix m m ℝ) * Γe * (1 : Matrix m m ℝ)ᵀ).PosDef := by
    simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using
      posDef_mul_mul_transpose_add J hΓx hΓe
  have hpinv :
      (J * Γx * Jᵀ + (1 : Matrix m m ℝ) * Γe * (1 : Matrix m m ℝ)ᵀ).covariancePseudoInverse =
        (J * Γx * Jᵀ + Γe)⁻¹ := by rw [Matrix.covariancePseudoInverse_of_posDef hS]; simp
  have hobs : (fun ω ↦ J.toEuclideanLin (X ω) + (1 : Matrix m m ℝ).toEuclideanLin (E ω)) =
      fun ω ↦ J.toEuclideanLin (X ω) + E ω := by funext ω; simp
  rw [hobs, hpinv] at hcond
  refine hcond.mono fun y hy ↦ ?_
  rw [hy]; simp only [posteriorMean_def, posteriorCov_def, Matrix.mul_assoc]

end UnprojectedTheory

/-! ### 2. Projected linear-Gaussian reconstruction -/

section ProjectedNoiseLaw

/-- **Degenerate Gaussian law of projected noise**: for any linear map `Proj : Matrix k m ℝ`
and `E ~ N(0, Γe)` with `Γe.PosSemidef`, the projected noise `Proj E` has Gaussian law
`N(0, Proj * Γe * Projᵀ)`. -/
theorem hasLaw_proj_noise {k m Ω : Type*} [Fintype k] [Fintype m] [DecidableEq k] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} (Proj : Matrix k m ℝ) {Γe : Matrix m m ℝ}
    (hΓe : Γe.PosSemidef) {E : Ω → EuclideanSpace ℝ m}
    (hE : HasLaw E (multivariateGaussian 0 Γe) P) :
    HasLaw (fun ω ↦ Proj.toEuclideanLin (E ω))
      (multivariateGaussian 0 (Proj * Γe * Projᵀ)) P := by
  have hmap : HasLaw (fun x : EuclideanSpace ℝ m ↦ Proj.toEuclideanLin x + 0)
      (multivariateGaussian (Proj.toEuclideanLin 0 + 0) (Proj * Γe * Projᵀ))
      (multivariateGaussian 0 Γe) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hΓe Proj 0⟩
  rw [map_zero, add_zero] at hmap
  simpa only [Function.comp_def, add_zero] using hmap.comp hE

end ProjectedNoiseLaw

section ProjectedDefs

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Projected precision-form posterior covariance `(Γx⁻¹ + (Proj * J)ᵀ * Γe⁻¹ * (Proj * J))⁻¹`. -/
noncomputable def projPosteriorCovPrecision (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) : Matrix n n ℝ :=
  posteriorCovPrecision (Proj * J) Γx Γe
/-- Definitional expansion of `Papers.arxiv_2604_26548.projPosteriorCovPrecision`. -/
lemma projPosteriorCovPrecision_def (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) :
    projPosteriorCovPrecision Proj J Γx Γe = (Γx⁻¹ + (Proj * J)ᵀ * Γe⁻¹ * (Proj * J))⁻¹ := rfl
/-- Entrywise evaluation of `Papers.arxiv_2604_26548.projPosteriorCovPrecision`. -/
@[simp, grind =] lemma projPosteriorCovPrecision_apply (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (i j : n) :
    projPosteriorCovPrecision Proj J Γx Γe i j =
      (Γx⁻¹ + (Proj * J)ᵀ * Γe⁻¹ * (Proj * J))⁻¹ i j := rfl

/-- Projected precision-form posterior mean
`projPosteriorCovPrecision Proj J Γx Γe * (Proj * J)ᵀ * Γe⁻¹ * Proj * y`. -/
noncomputable def projPosteriorMeanPrecision (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (y : m → ℝ) : n → ℝ :=
  (projPosteriorCovPrecision Proj J Γx Γe * (Proj * J)ᵀ * Γe⁻¹ * Proj).mulVec y
/-- Definitional expansion of `Papers.arxiv_2604_26548.projPosteriorMeanPrecision`. -/
lemma projPosteriorMeanPrecision_def (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (y : m → ℝ) : projPosteriorMeanPrecision Proj J Γx Γe y =
      (projPosteriorCovPrecision Proj J Γx Γe * (Proj * J)ᵀ * Γe⁻¹ * Proj).mulVec y := rfl
/-- Coordinatewise evaluation of `Papers.arxiv_2604_26548.projPosteriorMeanPrecision`. -/
@[simp, grind =] lemma projPosteriorMeanPrecision_apply (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (y : m → ℝ) (i : n) :
    projPosteriorMeanPrecision Proj J Γx Γe y i =
      (projPosteriorCovPrecision Proj J Γx Γe * (Proj * J)ᵀ * Γe⁻¹ * Proj).mulVec y i := rfl
/-- Evaluation of `Papers.arxiv_2604_26548.projPosteriorMeanPrecision` at zero data. -/
@[simp, grind =] lemma projPosteriorMeanPrecision_zero_right (Proj : Matrix m m ℝ)
    (J : Matrix m n ℝ) (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) :
    projPosteriorMeanPrecision Proj J Γx Γe 0 = 0 := by simp [projPosteriorMeanPrecision_def]
/-- Additivity of `Papers.arxiv_2604_26548.projPosteriorMeanPrecision` in `y`. -/
lemma projPosteriorMeanPrecision_add (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (y₁ y₂ : m → ℝ) : projPosteriorMeanPrecision Proj J Γx Γe (y₁ + y₂) =
      projPosteriorMeanPrecision Proj J Γx Γe y₁ + projPosteriorMeanPrecision Proj J Γx Γe y₂ := by
  simp [projPosteriorMeanPrecision_def, Matrix.mulVec_add]
/-- Scalar homogeneity of `Papers.arxiv_2604_26548.projPosteriorMeanPrecision` in `y`. -/
lemma projPosteriorMeanPrecision_smul (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (c : ℝ) (y : m → ℝ) : projPosteriorMeanPrecision Proj J Γx Γe (c • y) =
      c • projPosteriorMeanPrecision Proj J Γx Γe y := by
  simp [projPosteriorMeanPrecision_def, Matrix.mulVec_smul]

omit [DecidableEq n] in
/-- Projected data-space posterior mean
`Γx * (Proj * J)ᵀ * ((Proj * J) * Γx * (Proj * J)ᵀ + Γe)⁻¹ * (Proj * y)`. -/
noncomputable def projPosteriorMean (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (y : m → ℝ) : n → ℝ :=
  (Γx * (Proj * J)ᵀ * ((Proj * J) * Γx * (Proj * J)ᵀ + Γe)⁻¹).mulVec (Proj.mulVec y)
omit [DecidableEq n] in
/-- Definitional expansion of `Papers.arxiv_2604_26548.projPosteriorMean`. -/
lemma projPosteriorMean_def (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (y : m → ℝ) : projPosteriorMean Proj J Γx Γe y =
      (Γx * (Proj * J)ᵀ * ((Proj * J) * Γx * (Proj * J)ᵀ + Γe)⁻¹).mulVec (Proj.mulVec y) := rfl
omit [DecidableEq n] in
/-- Coordinatewise evaluation of `Papers.arxiv_2604_26548.projPosteriorMean`. -/
@[simp, grind =] lemma projPosteriorMean_apply (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (y : m → ℝ) (i : n) :
    projPosteriorMean Proj J Γx Γe y i =
      (Γx * (Proj * J)ᵀ * ((Proj * J) * Γx * (Proj * J)ᵀ + Γe)⁻¹).mulVec (Proj.mulVec y) i := rfl
omit [DecidableEq n] in
/-- Evaluation of `Papers.arxiv_2604_26548.projPosteriorMean` at zero observation. -/
@[simp, grind =] lemma projPosteriorMean_zero_right (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) : projPosteriorMean Proj J Γx Γe 0 = 0 := by
  simp [projPosteriorMean_def]
omit [DecidableEq n] in
/-- Additivity of `Papers.arxiv_2604_26548.projPosteriorMean` in `y`. -/
lemma projPosteriorMean_add (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (y₁ y₂ : m → ℝ) : projPosteriorMean Proj J Γx Γe (y₁ + y₂) =
      projPosteriorMean Proj J Γx Γe y₁ + projPosteriorMean Proj J Γx Γe y₂ := by
  simp [projPosteriorMean_def, Matrix.mulVec_add]
omit [DecidableEq n] in
/-- Scalar homogeneity of `Papers.arxiv_2604_26548.projPosteriorMean` in `y`. -/
lemma projPosteriorMean_smul (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (c : ℝ) (y : m → ℝ) :
    projPosteriorMean Proj J Γx Γe (c • y) = c • projPosteriorMean Proj J Γx Γe y := by
  simp [projPosteriorMean_def, Matrix.mulVec_smul]

omit [DecidableEq n] in
/-- Projected data-space posterior covariance
`Γx - Γx * (Proj * J)ᵀ * ((Proj * J) * Γx * (Proj * J)ᵀ + Γe)⁻¹ * (Proj * J) * Γx`. -/
noncomputable def projPosteriorCov (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) : Matrix n n ℝ := posteriorCov (Proj * J) Γx Γe
omit [DecidableEq n] in
/-- Definitional expansion of `Papers.arxiv_2604_26548.projPosteriorCov`. -/
lemma projPosteriorCov_def (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) : projPosteriorCov Proj J Γx Γe =
      Γx - Γx * (Proj * J)ᵀ * ((Proj * J) * Γx * (Proj * J)ᵀ + Γe)⁻¹ * (Proj * J) * Γx := rfl
omit [DecidableEq n] in
/-- Entrywise evaluation of `Papers.arxiv_2604_26548.projPosteriorCov`. -/
@[simp, grind =] lemma projPosteriorCov_apply (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (i j : n) : projPosteriorCov Proj J Γx Γe i j =
      (Γx - Γx * (Proj * J)ᵀ * ((Proj * J) * Γx * (Proj * J)ᵀ + Γe)⁻¹ * (Proj * J) *
        Γx) i j := rfl
omit [DecidableEq n] in
/-- Evaluation of `Papers.arxiv_2604_26548.projPosteriorCov` at zero projection. -/
@[simp, grind =] lemma projPosteriorCov_zero_proj (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) : projPosteriorCov (0 : Matrix m m ℝ) J Γx Γe = Γx := by
  simp [projPosteriorCov_def]
omit [DecidableEq n] in
/-- Evaluation of `Papers.arxiv_2604_26548.projPosteriorCov` at zero prior covariance. -/
@[simp, grind =] lemma projPosteriorCov_zero_prior (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γe : Matrix m m ℝ) : projPosteriorCov Proj J 0 Γe = 0 := by simp [projPosteriorCov_def]

end ProjectedDefs

section ProjectedTheory

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- Positive semidefiniteness of `projPosteriorCov` under mere positive semidefiniteness of `Γx`
and positive definiteness of `Γe`. -/
theorem posSemidef_projPosteriorCov (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) :
    (projPosteriorCov Proj J Γx Γe).PosSemidef := posSemidef_posteriorCov (Proj * J) hΓx hΓe

/-- Symmetry of `projPosteriorCov` when `Γx` is positive semidefinite and `Γe` is positive
definite. -/
theorem isSymm_projPosteriorCov (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) :
    (projPosteriorCov Proj J Γx Γe).IsSymm := isSymm_posteriorCov (Proj * J) hΓx hΓe

/-- Nuisance invariance of `projPosteriorMean`: adding any nuisance signal `Jc * c` annihilated
by `Proj` (`Proj * Jc = 0`) leaves the projected data-space posterior mean unchanged. -/
theorem projPosteriorMean_add_nuisance {k : Type*} [Fintype k]
    (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Jc : Matrix m k ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (hJc : Proj * Jc = 0)
    (y : m → ℝ) (c : k → ℝ) :
    projPosteriorMean Proj J Γx Γe (y + Jc.mulVec c) = projPosteriorMean Proj J Γx Γe y := by
  rw [projPosteriorMean_def, projPosteriorMean_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, hJc,
    Matrix.zero_mulVec, add_zero]

variable [DecidableEq n]

/-- Nuisance invariance of `projPosteriorMeanPrecision`: adding any nuisance signal `Jc * c`
annihilated by `Proj` (`Proj * Jc = 0`) leaves the precision-form posterior mean unchanged. -/
theorem projPosteriorMeanPrecision_add_nuisance {k : Type*} [Fintype k]
    (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Jc : Matrix m k ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (hJc : Proj * Jc = 0)
    (y : m → ℝ) (c : k → ℝ) :
    projPosteriorMeanPrecision Proj J Γx Γe (y + Jc.mulVec c) =
      projPosteriorMeanPrecision Proj J Γx Γe y := by
  rw [projPosteriorMeanPrecision_def, projPosteriorMeanPrecision_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mul_assoc _ Proj Jc, hJc, Matrix.mul_zero,
    Matrix.zero_mulVec, add_zero]

/-- Woodbury equivalence between `projPosteriorCov` and `projPosteriorCovPrecision` for
positive-definite `Γx` and `Γe` and any matrix `Proj`. -/
theorem projPosteriorCov_eq_projPosteriorCovPrecision (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosDef) (hΓe : Γe.PosDef) :
    projPosteriorCov Proj J Γx Γe = projPosteriorCovPrecision Proj J Γx Γe :=
  posteriorCov_eq_posteriorCovPrecision (Proj * J) hΓx hΓe

/-- Equivalence between `projPosteriorMean` and `projPosteriorMeanPrecision` for
positive-definite `Γx` and `Γe` and any matrix `Proj`. -/
theorem projPosteriorMean_eq_projPosteriorMeanPrecision (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosDef) (hΓe : Γe.PosDef) (y : m → ℝ) :
    projPosteriorMean Proj J Γx Γe y = projPosteriorMeanPrecision Proj J Γx Γe y := by
  have h := posteriorMean_eq_posteriorMeanPrecision (Proj * J) hΓx hΓe (Proj.mulVec y)
  simpa only [posteriorMean_def, posteriorMeanPrecision_def, projPosteriorMean_def,
    projPosteriorMeanPrecision_def, projPosteriorCovPrecision_def, posteriorCovPrecision_def,
    Matrix.mulVec_mulVec] using h

/-- **Completion of the square** for the exponential argument in `\label{eq:Pposterior}`, valid
for any matrix `Proj` and positive-definite `Γx`, `Γe`. -/
theorem projPosterior_completion_of_square (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosDef) (hΓe : Γe.PosDef)
    (y : m → ℝ) (x : n → ℝ) :
    weightedNormSq Γe⁻¹ (Proj.mulVec y - (Proj * J).mulVec x) + weightedNormSq Γx⁻¹ x =
      weightedNormSq (projPosteriorCovPrecision Proj J Γx Γe)⁻¹
          (x - projPosteriorMeanPrecision Proj J Γx Γe y) +
        weightedNormSq ((Proj * J) * Γx * (Proj * J)ᵀ + Γe)⁻¹ (Proj.mulVec y) := by
  have h := posterior_completion_of_square (Proj * J) hΓx hΓe (Proj.mulVec y) x
  rw [posteriorCov_eq_posteriorCovPrecision (Proj * J) hΓx hΓe,
    show posteriorMean (Proj * J) Γx Γe (Proj.mulVec y) =
      projPosteriorMeanPrecision Proj J Γx Γe y from
      projPosteriorMean_eq_projPosteriorMeanPrecision Proj J hΓx hΓe y] at h
  exact h

end ProjectedTheory

/-! ### 3. Exact degenerate-Gaussian conditional distribution, Loewner comparison, and repairs -/

section ExactProjectedDefs

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- True degenerate-Gaussian conditional mean of `X` given `Proj Y`, using the Moore–Penrose
covariance pseudoinverse `(Proj * (J * Γx * Jᵀ + Γe) * Projᵀ).covariancePseudoInverse`. -/
noncomputable def exactProjPosteriorMean (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (y : m → ℝ) : n → ℝ :=
  (Γx * (Proj * J)ᵀ *
    (Proj * (J * Γx * Jᵀ + Γe) * Projᵀ).covariancePseudoInverse).mulVec y
/-- Definitional expansion of `Papers.arxiv_2604_26548.exactProjPosteriorMean`. -/
lemma exactProjPosteriorMean_def (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (y : m → ℝ) : exactProjPosteriorMean Proj J Γx Γe y =
      (Γx * (Proj * J)ᵀ *
        (Proj * (J * Γx * Jᵀ + Γe) * Projᵀ).covariancePseudoInverse).mulVec y := rfl
/-- Coordinatewise evaluation of `Papers.arxiv_2604_26548.exactProjPosteriorMean`. -/
@[simp, grind =] lemma exactProjPosteriorMean_apply (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (y : m → ℝ) (i : n) :
    exactProjPosteriorMean Proj J Γx Γe y i = (Γx * (Proj * J)ᵀ *
      (Proj * (J * Γx * Jᵀ + Γe) * Projᵀ).covariancePseudoInverse).mulVec y i := rfl
/-- Evaluation of `Papers.arxiv_2604_26548.exactProjPosteriorMean` at zero observation. -/
@[simp, grind =] lemma exactProjPosteriorMean_zero_right (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) :
    exactProjPosteriorMean Proj J Γx Γe 0 = 0 := by simp [exactProjPosteriorMean_def]
/-- Additivity of `Papers.arxiv_2604_26548.exactProjPosteriorMean` in `y`. -/
lemma exactProjPosteriorMean_add (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (y₁ y₂ : m → ℝ) :
    exactProjPosteriorMean Proj J Γx Γe (y₁ + y₂) =
      exactProjPosteriorMean Proj J Γx Γe y₁ + exactProjPosteriorMean Proj J Γx Γe y₂ := by
  simp [exactProjPosteriorMean_def, Matrix.mulVec_add]
/-- Scalar homogeneity of `Papers.arxiv_2604_26548.exactProjPosteriorMean` in `y`. -/
lemma exactProjPosteriorMean_smul (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) (c : ℝ) (y : m → ℝ) :
    exactProjPosteriorMean Proj J Γx Γe (c • y) = c • exactProjPosteriorMean Proj J Γx Γe y := by
  simp [exactProjPosteriorMean_def, Matrix.mulVec_smul]

/-- True degenerate-Gaussian conditional covariance of `X` given `Proj Y`, using the generalized
Schur complement with `(Proj * (J * Γx * Jᵀ + Γe) * Projᵀ).covariancePseudoInverse`. -/
noncomputable def exactProjPosteriorCov (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) : Matrix n n ℝ :=
  Γx - Γx * (Proj * J)ᵀ *
    (Proj * (J * Γx * Jᵀ + Γe) * Projᵀ).covariancePseudoInverse * (Proj * J) * Γx
/-- Definitional expansion of `Papers.arxiv_2604_26548.exactProjPosteriorCov`. -/
lemma exactProjPosteriorCov_def (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) : exactProjPosteriorCov Proj J Γx Γe = Γx - Γx * (Proj * J)ᵀ *
      (Proj * (J * Γx * Jᵀ + Γe) * Projᵀ).covariancePseudoInverse * (Proj * J) * Γx := rfl
/-- Entrywise evaluation of `Papers.arxiv_2604_26548.exactProjPosteriorCov`. -/
@[simp, grind =] lemma exactProjPosteriorCov_apply (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (i j : n) : exactProjPosteriorCov Proj J Γx Γe i j =
      (Γx - Γx * (Proj * J)ᵀ *
        (Proj * (J * Γx * Jᵀ + Γe) * Projᵀ).covariancePseudoInverse * (Proj * J) * Γx) i j := rfl
/-- Evaluation of `Papers.arxiv_2604_26548.exactProjPosteriorCov` at zero projection. -/
@[simp, grind =] lemma exactProjPosteriorCov_zero_proj (J : Matrix m n ℝ) (Γx : Matrix n n ℝ)
    (Γe : Matrix m m ℝ) : exactProjPosteriorCov (0 : Matrix m m ℝ) J Γx Γe = Γx := by
  simp [exactProjPosteriorCov_def]
/-- Evaluation of `Papers.arxiv_2604_26548.exactProjPosteriorCov` at zero prior covariance. -/
@[simp, grind =] lemma exactProjPosteriorCov_zero_prior (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    (Γe : Matrix m m ℝ) : exactProjPosteriorCov Proj J 0 Γe = 0 := by
  simp [exactProjPosteriorCov_def]

/-- At `Proj = 1`, `exactProjPosteriorCov` reduces to `posteriorCov` for `Γx.PosSemidef` and
`Γe.PosDef`. -/
lemma exactProjPosteriorCov_one (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ}
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) :
    exactProjPosteriorCov (1 : Matrix m m ℝ) J Γx Γe = posteriorCov J Γx Γe := by
  have hS : (J * Γx * Jᵀ + Γe).PosDef := posDef_mul_mul_transpose_add J hΓx hΓe
  rw [exactProjPosteriorCov_def, posteriorCov_def]
  simp [Matrix.covariancePseudoInverse_of_posDef hS]

/-- At `Proj = 1`, `exactProjPosteriorMean` reduces to `posteriorMean` for `Γx.PosSemidef` and
`Γe.PosDef`. -/
lemma exactProjPosteriorMean_one (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ}
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) (y : m → ℝ) :
    exactProjPosteriorMean (1 : Matrix m m ℝ) J Γx Γe y = posteriorMean J Γx Γe y := by
  have hS : (J * Γx * Jᵀ + Γe).PosDef := posDef_mul_mul_transpose_add J hΓx hΓe
  rw [exactProjPosteriorMean_def, posteriorMean_def]
  simp [Matrix.covariancePseudoInverse_of_posDef hS]

end ExactProjectedDefs

section ExactProjectedTheory

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- **Nuisance invariance of the exact projected conditional mean** on projected observations
`Proj.mulVec (y + Jc.mulVec c)` whenever `Proj * Jc = 0`. -/
theorem exactProjPosteriorMean_proj_add_nuisance {k : Type*} [Fintype k]
    (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Jc : Matrix m k ℝ)
    (Γx : Matrix n n ℝ) (Γe : Matrix m m ℝ) (hJc : Proj * Jc = 0)
    (y : m → ℝ) (c : k → ℝ) :
    exactProjPosteriorMean Proj J Γx Γe (Proj.mulVec (y + Jc.mulVec c)) =
      exactProjPosteriorMean Proj J Γx Γe (Proj.mulVec y) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hJc, Matrix.zero_mulVec, add_zero]

/-- **Nuisance invariance of the exact projected conditional mean** directly on `y + Jc.mulVec c`
for any symmetric matrix `Proj` annihilating `Jc` (`Proj * Jc = 0`), when `Γx` is positive
semidefinite and `Γe` is positive definite. -/
theorem exactProjPosteriorMean_add_nuisance {k : Type*} [Fintype k]
    (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) (Jc : Matrix m k ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hPsym : Proj.IsSymm) (hJc : Proj * Jc = 0)
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) (y : m → ℝ) (c : k → ℝ) :
    exactProjPosteriorMean Proj J Γx Γe (y + Jc.mulVec c) =
      exactProjPosteriorMean Proj J Γx Γe y := by
  let S : Matrix m m ℝ := J * Γx * Jᵀ + Γe
  let C : Matrix m m ℝ := Proj * S * Projᵀ
  have hS : S.PosDef := posDef_mul_mul_transpose_add J hΓx hΓe
  have hCpinv : C.covariancePseudoInverse =
      C.covariancePseudoInverse * C.covariancePseudoInverse * Proj * S * Projᵀ := by
    calc C.covariancePseudoInverse = C.covariancePseudoInverse * C * C.covariancePseudoInverse :=
          (Matrix.covariancePseudoInverse_mul_self_mul C).symm
      _ = C.covariancePseudoInverse * C.covariancePseudoInverse * Proj * S * Projᵀ := by
          rw [Matrix.mul_assoc, (Matrix.commute_covariancePseudoInverse C).eq]
          simp only [C, Matrix.mul_assoc]
  have hkill : C.covariancePseudoInverse * Jc = 0 := by
    rw [hCpinv]; simp only [Matrix.mul_assoc, hPsym.eq, hJc, Matrix.mul_zero]
  rw [exactProjPosteriorMean_def, exactProjPosteriorMean_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mul_assoc (Γx * (Proj * J)ᵀ) _ Jc,
    show (Proj * (J * Γx * Jᵀ + Γe) * Projᵀ).covariancePseudoInverse * Jc = 0 from hkill,
    Matrix.mul_zero, Matrix.zero_mulVec, add_zero]

/-- **Exact conditional distribution of `X` given `Proj Y`**:
for independent zero-mean Gaussians `X ~ N(0, Γx)` (`Γx.PosSemidef`) and `E ~ N(0, Γe)`
(`Γe.PosDef`) with `Y = J X + E` and any matrix `Proj`, the regular conditional distribution of
`X` given `Proj Y` equals `y ↦ multivariateGaussian (exactProjPosteriorMean ...)
(exactProjPosteriorCov ...)` almost surely under the law of `Proj Y`. -/
theorem condDistrib_projected_linearGaussian [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef)
    {X : Ω → EuclideanSpace ℝ n} {E : Ω → EuclideanSpace ℝ m}
    (hX : HasLaw X (multivariateGaussian 0 Γx) P)
    (hE : HasLaw E (multivariateGaussian 0 Γe) P) (hXE : IndepFun X E P) :
    condDistrib X (fun ω ↦ Proj.toEuclideanLin (J.toEuclideanLin (X ω) + E ω)) P =ᵐ[
      P.map (fun ω ↦ Proj.toEuclideanLin (J.toEuclideanLin (X ω) + E ω))]
        fun y ↦ multivariateGaussian
          (WithLp.toLp 2 (exactProjPosteriorMean Proj J Γx Γe y.ofLp))
          (exactProjPosteriorCov Proj J Γx Γe) := by
  have hcond := condDistrib_affine_linearGaussian hΓx hΓe.posSemidef hX hE hXE (Proj * J) Proj
  have hobs : (fun ω ↦ (Proj * J).toEuclideanLin (X ω) + Proj.toEuclideanLin (E ω)) =
      fun ω ↦ Proj.toEuclideanLin (J.toEuclideanLin (X ω) + E ω) := by
    funext ω; rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_add]
  have hcov_eq : (Proj * J) * Γx * (Proj * J)ᵀ + Proj * Γe * Projᵀ =
      Proj * (J * Γx * Jᵀ + Γe) * Projᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hobs, hcov_eq] at hcond
  refine hcond.mono fun y hy ↦ ?_
  rw [hy]; simp only [exactProjPosteriorMean_def, exactProjPosteriorCov_def, Matrix.mul_assoc]

/-- **Unconditional Loewner monotonicity for the true conditional covariance**:
for all `Proj : Matrix m m ℝ`, `J : Matrix m n ℝ`, `Γx.PosSemidef`, and `Γe.PosDef`,
conditioning on `Proj Y` cannot yield a smaller conditional covariance than conditioning on `Y`:
`posteriorCov J Γx Γe ≤ exactProjPosteriorCov Proj J Γx Γe`. -/
theorem posteriorCov_le_exactProjPosteriorCov (Proj : Matrix m m ℝ) (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} {Γe : Matrix m m ℝ} (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) :
    posteriorCov J Γx Γe ≤ exactProjPosteriorCov Proj J Γx Γe := by
  let S : Matrix m m ℝ := J * Γx * Jᵀ + Γe
  have hS : S.PosDef := posDef_mul_mul_transpose_add J hΓx hΓe
  have hSinv : S⁻¹.IsSymm := isSymm_of_posSemidef hS.inv.posSemidef
  let U : Matrix (m ⊕ m) m ℝ := fromRows S⁻¹ Proj
  have hU : U * S * Uᴴ = fromBlocks S⁻¹ Projᴴ Proj (Proj * S * Projᴴ) := by
    have hUH : Uᴴ = fromCols S⁻¹ Projᴴ := by
      rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_eq_transpose_real S⁻¹,
        hSinv.eq]
    rw [show U * S = fromRows (S⁻¹ * S) (Proj * S) by simp [U, fromRows_mul],
      inv_mul_eq_one_of_posDef hS, hUH, fromRows_mul_fromCols]
    simp [Matrix.mul_assoc, mul_inv_eq_one_of_posDef hS]
  have hblock : (fromBlocks S⁻¹ Projᴴ (Projᴴ)ᴴ (Proj * S * Projᴴ)).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hU ▸ hS.posSemidef.mul_mul_conjTranspose_same U
  have hmid : (S⁻¹ - Projᴴ * (Proj * S * Projᴴ).covariancePseudoInverse * Proj).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hblock.schur_complement₂₂_covariancePseudoInverse
  have hdiff : exactProjPosteriorCov Proj J Γx Γe - posteriorCov J Γx Γe =
      (J * Γx)ᴴ * (S⁻¹ - Projᴴ * (Proj * S * Projᴴ).covariancePseudoInverse * Proj) *
        (J * Γx) := by
    have hJΓx : (J * Γx)ᴴ = Γx * Jᵀ := by
      rw [conjTranspose_eq_transpose_real, transpose_mul, (isSymm_of_posSemidef hΓx).eq]
    rw [exactProjPosteriorCov_def, posteriorCov_def, hJΓx]
    simp only [S, conjTranspose_eq_transpose_real, transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]; abel
  rw [Matrix.le_iff, hdiff]; exact hmid.conjTranspose_mul_mul_same (J * Γx)

end ExactProjectedTheory

/-! ### 4. Sharp commutation repair and specializations -/

section CommutationRepair

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- **Sharp commutation repair for projected noise pseudoinverse**:
if `Proj` is symmetric and idempotent (`Proj.IsSymm`, `Proj * Proj = Proj`), `Γe` is positive
definite, and `Commute Proj Γe`, then
`(Proj * Γe * Projᵀ).covariancePseudoInverse = Proj * Γe⁻¹ * Proj`. -/
theorem covariancePseudoInverse_proj_mul_mul_transpose {Proj Γe : Matrix m m ℝ}
    (hPsym : Proj.IsSymm) (hPidem : Proj * Proj = Proj) (hΓe : Γe.PosDef)
    (hcomm : Commute Proj Γe) :
    (Proj * Γe * Projᵀ).covariancePseudoInverse = Proj * Γe⁻¹ * Proj := by
  have h := eq_covariancePseudoInverse_proj_mul_proj hPsym hPidem hΓe.posSemidef hΓe hcomm rfl
  have hcommInv := commute_inv_of_posDef hΓe hcomm
  rw [h]; calc Γe⁻¹ * Proj = Γe⁻¹ * (Proj * Proj) := by rw [hPidem]
    _ = (Γe⁻¹ * Proj) * Proj := (Matrix.mul_assoc _ _ _).symm
    _ = Proj * Γe⁻¹ * Proj := by rw [hcommInv.eq]

/-- Under `Commute Proj Γe` (with symmetric idempotent `Proj`, `Γx.PosSemidef`, and `Γe.PosDef`),
the covariance pseudoinverse of `Proj * (J * Γx * Jᵀ + Γe) * Projᵀ` equals
`((Proj * J) * Γx * (Proj * J)ᵀ + Γe)⁻¹ * Proj`. -/
theorem covariancePseudoInverse_proj_dataCov {Proj Γe : Matrix m m ℝ} (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} (hPsym : Proj.IsSymm) (hPidem : Proj * Proj = Proj)
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) (hcomm : Commute Proj Γe) :
    (Proj * (J * Γx * Jᵀ + Γe) * Projᵀ).covariancePseudoInverse =
      ((Proj * J) * Γx * (Proj * J)ᵀ + Γe)⁻¹ * Proj := by
  let M : Matrix m m ℝ := J * Γx * Jᵀ + Γe
  let A : Matrix m m ℝ := (Proj * J) * Γx * (Proj * J)ᵀ + Γe
  have hM : M.PosSemidef := (posDef_mul_mul_transpose_add J hΓx hΓe).posSemidef
  have hA : A.PosDef := posDef_mul_mul_transpose_add (Proj * J) hΓx hΓe
  have hcommA : Commute Proj A := by
    rw [Commute, SemiconjBy]
    have hP : Proj * J * Γx * Jᵀ * (Proj * Proj) = Proj * J * Γx * Jᵀ * Proj := by rw [hPidem]
    calc Proj * A = (Proj * Proj) * J * Γx * Jᵀ * Projᵀ + Proj * Γe := by
          simp only [A, Matrix.mul_add, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Proj * J * Γx * Jᵀ * (Proj * Proj) + Γe * Proj := by
          rw [hPidem, hPsym.eq, hcomm.eq, ← hP]
      _ = A * Proj := by
          simp only [A, Matrix.add_mul, Matrix.transpose_mul, hPsym.eq, Matrix.mul_assoc]
  have hProjEq : Proj * M * Proj = Proj * A * Proj := by
    calc Proj * M * Proj = (Proj * Proj) * J * Γx * Jᵀ * (Proj * Proj) + Proj * Γe * Proj := by
          rw [hPidem]; simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Proj * A * Proj := by
          simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, hPsym.eq,
            Matrix.mul_assoc]
  exact eq_covariancePseudoInverse_proj_mul_proj hPsym hPidem hM hA hcommA hProjEq

/-- **Sharp commutation repair for the projected posterior covariance**:
when `Proj` is symmetric and idempotent, `Γx.PosSemidef`, `Γe.PosDef`, and `Commute Proj Γe`,
`projPosteriorCov` equals `exactProjPosteriorCov`. -/
theorem projPosteriorCov_eq_exactProjPosteriorCov_of_commute {Proj Γe : Matrix m m ℝ}
    (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} (hPsym : Proj.IsSymm) (hPidem : Proj * Proj = Proj)
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) (hcomm : Commute Proj Γe) :
    projPosteriorCov Proj J Γx Γe = exactProjPosteriorCov Proj J Γx Γe := by
  rw [exactProjPosteriorCov_def, covariancePseudoInverse_proj_dataCov J hPsym hPidem hΓx hΓe hcomm,
    projPosteriorCov_def]
  congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Proj Proj (J * Γx), hPidem]

/-- **Sharp commutation repair for the projected posterior mean**:
when `Proj` is symmetric and idempotent, `Γx.PosSemidef`, `Γe.PosDef`, and `Commute Proj Γe`,
`projPosteriorMean` equals `exactProjPosteriorMean`. -/
theorem projPosteriorMean_eq_exactProjPosteriorMean_of_commute {Proj Γe : Matrix m m ℝ}
    (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} (hPsym : Proj.IsSymm) (hPidem : Proj * Proj = Proj)
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) (hcomm : Commute Proj Γe) (y : m → ℝ) :
    projPosteriorMean Proj J Γx Γe y = exactProjPosteriorMean Proj J Γx Γe y := by
  rw [exactProjPosteriorMean_def,
    covariancePseudoInverse_proj_dataCov J hPsym hPidem hΓx hΓe hcomm, projPosteriorMean_def,
    Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

/-- Under `Commute Proj Γe` and positive-definite `Γx`, `Γe`, `projPosteriorCovPrecision` agrees
with `exactProjPosteriorCov`. -/
theorem projPosteriorCovPrecision_eq_exactProjPosteriorCov_of_commute [DecidableEq n]
    {Proj Γe : Matrix m m ℝ} (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} (hPsym : Proj.IsSymm)
    (hPidem : Proj * Proj = Proj) (hΓx : Γx.PosDef) (hΓe : Γe.PosDef)
    (hcomm : Commute Proj Γe) :
    projPosteriorCovPrecision Proj J Γx Γe = exactProjPosteriorCov Proj J Γx Γe := by
  rw [← projPosteriorCov_eq_projPosteriorCovPrecision Proj J hΓx hΓe,
    projPosteriorCov_eq_exactProjPosteriorCov_of_commute J hPsym hPidem hΓx.posSemidef hΓe hcomm]

/-- Under `Commute Proj Γe` and positive-definite `Γx`, `Γe`, `projPosteriorMeanPrecision` agrees
with `exactProjPosteriorMean`. -/
theorem projPosteriorMeanPrecision_eq_exactProjPosteriorMean_of_commute [DecidableEq n]
    {Proj Γe : Matrix m m ℝ} (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} (hPsym : Proj.IsSymm)
    (hPidem : Proj * Proj = Proj) (hΓx : Γx.PosDef) (hΓe : Γe.PosDef)
    (hcomm : Commute Proj Γe) (y : m → ℝ) :
    projPosteriorMeanPrecision Proj J Γx Γe y = exactProjPosteriorMean Proj J Γx Γe y := by
  rw [← projPosteriorMean_eq_projPosteriorMeanPrecision Proj J hΓx hΓe y,
    projPosteriorMean_eq_exactProjPosteriorMean_of_commute J hPsym hPidem hΓx.posSemidef hΓe hcomm]

/-- **Repaired measure-theoretic conditional distribution under commutation**:
when `Proj` is symmetric and idempotent and `Commute Proj Γe`, `condDistrib X (Proj Y) P`
equals `y ↦ multivariateGaussian (projPosteriorMean Proj J Γx Γe y) (projPosteriorCov Proj J Γx Γe)`
almost surely, for every `Γx.PosSemidef` and `Γe.PosDef`. -/
theorem condDistrib_projected_linearGaussian_of_commute [DecidableEq n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Proj Γe : Matrix m m ℝ}
    (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} (hPsym : Proj.IsSymm) (hPidem : Proj * Proj = Proj)
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) (hcomm : Commute Proj Γe)
    {X : Ω → EuclideanSpace ℝ n} {E : Ω → EuclideanSpace ℝ m}
    (hX : HasLaw X (multivariateGaussian 0 Γx) P)
    (hE : HasLaw E (multivariateGaussian 0 Γe) P) (hXE : IndepFun X E P) :
    condDistrib X (fun ω ↦ Proj.toEuclideanLin (J.toEuclideanLin (X ω) + E ω)) P =ᵐ[
      P.map (fun ω ↦ Proj.toEuclideanLin (J.toEuclideanLin (X ω) + E ω))]
        fun y ↦ multivariateGaussian
          (WithLp.toLp 2 (projPosteriorMean Proj J Γx Γe y.ofLp))
          (projPosteriorCov Proj J Γx Γe) := by
  filter_upwards [condDistrib_projected_linearGaussian Proj J hΓx hΓe hX hE hXE] with y hy
  rw [hy, projPosteriorCov_eq_exactProjPosteriorCov_of_commute J hPsym hPidem hΓx hΓe hcomm,
    projPosteriorMean_eq_exactProjPosteriorMean_of_commute J hPsym hPidem hΓx hΓe hcomm]

/-- **Repaired Loewner covariance comparison under commutation**:
for any symmetric idempotent `Proj`, `Γx.PosSemidef`, `Γe.PosDef`, and `Commute Proj Γe`,
`posteriorCov J Γx Γe ≤ projPosteriorCov Proj J Γx Γe`. -/
theorem posteriorCov_le_projPosteriorCov_of_commute {Proj Γe : Matrix m m ℝ} (J : Matrix m n ℝ)
    {Γx : Matrix n n ℝ} (hPsym : Proj.IsSymm) (hPidem : Proj * Proj = Proj)
    (hΓx : Γx.PosSemidef) (hΓe : Γe.PosDef) (hcomm : Commute Proj Γe) :
    posteriorCov J Γx Γe ≤ projPosteriorCov Proj J Γx Γe := by
  rw [projPosteriorCov_eq_exactProjPosteriorCov_of_commute J hPsym hPidem hΓx hΓe hcomm]
  exact posteriorCov_le_exactProjPosteriorCov Proj J hΓx hΓe

end CommutationRepair

section CommutationSpecializations

/-- Any matrix commutes with a scalar multiple of the identity matrix (covering isotropic noise). -/
theorem commute_smul_one {m : Type*} [Fintype m] [DecidableEq m] (Proj : Matrix m m ℝ) (c : ℝ) :
    Commute Proj (c • (1 : Matrix m m ℝ)) := by
  rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- Repaired posterior covariance identification and Loewner monotonicity for isotropic noise
`Γe = γ ^ 2 • 1` (`γ ≠ 0`) and any symmetric idempotent projection `Proj` (`Γx.PosSemidef`). -/
theorem projPosteriorCov_eq_and_posteriorCov_le_of_isotropic {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    (Proj : Matrix m m ℝ) (J : Matrix m n ℝ) {Γx : Matrix n n ℝ} {γ : ℝ}
    (hPsym : Proj.IsSymm) (hPidem : Proj * Proj = Proj) (hΓx : Γx.PosSemidef) (hγ : γ ≠ 0) :
    projPosteriorCov Proj J Γx (γ ^ 2 • 1) = exactProjPosteriorCov Proj J Γx (γ ^ 2 • 1) ∧
      posteriorCov J Γx (γ ^ 2 • 1) ≤ projPosteriorCov Proj J Γx (γ ^ 2 • 1) := by
  have hΓe : (γ ^ 2 • (1 : Matrix m m ℝ)).PosDef := PosDef.one.smul (sq_pos_of_ne_zero hγ)
  have hcomm := commute_smul_one Proj (γ ^ 2)
  exact ⟨projPosteriorCov_eq_exactProjPosteriorCov_of_commute J hPsym hPidem hΓx hΓe hcomm,
    posteriorCov_le_projPosteriorCov_of_commute J hPsym hPidem hΓx hΓe hcomm⟩

/-- A block-diagonal projection `fromBlocks P₁ 0 0 P₂` commutes with any two-block scalar
diagonal noise covariance `fromBlocks (a • 1) 0 0 (b • 1)`. -/
theorem commute_fromBlocks_diag_scalar {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (P₁ : Matrix m₁ m₁ ℝ) (P₂ : Matrix m₂ m₂ ℝ) (a b : ℝ) :
    Commute (fromBlocks P₁ 0 0 P₂) (fromBlocks (a • (1 : Matrix m₁ m₁ ℝ)) 0 0 (b • 1)) := by
  rw [Commute, SemiconjBy, fromBlocks_multiply, fromBlocks_multiply]; simp

/-- Repaired posterior covariance identification and Loewner monotonicity for block-diagonal
orthogonal projections `fromBlocks P₁ 0 0 P₂` and two-block diagonal noise
`fromBlocks (a • 1) 0 0 (b • 1)` (`0 < a`, `0 < b`, `Γx.PosSemidef`). -/
theorem projPosteriorCov_eq_and_posteriorCov_le_of_twoBlock {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq m₁] [DecidableEq m₂]
    {P₁ : Matrix m₁ m₁ ℝ} {P₂ : Matrix m₂ m₂ ℝ} (J : Matrix (m₁ ⊕ m₂) n ℝ)
    {Γx : Matrix n n ℝ} {a b : ℝ}
    (hP₁sym : P₁.IsSymm) (hP₁idem : P₁ * P₁ = P₁)
    (hP₂sym : P₂.IsSymm) (hP₂idem : P₂ * P₂ = P₂)
    (hΓx : Γx.PosSemidef) (ha : 0 < a) (hb : 0 < b) :
    let Proj : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ := fromBlocks P₁ 0 0 P₂
    let Γe : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ := fromBlocks (a • 1) 0 0 (b • 1)
    projPosteriorCov Proj J Γx Γe = exactProjPosteriorCov Proj J Γx Γe ∧
      posteriorCov J Γx Γe ≤ projPosteriorCov Proj J Γx Γe := by
  intro Proj Γe
  have hPsym : Proj.IsSymm := by ext (i | i) (j | j) <;> simp [Proj, hP₁sym.apply, hP₂sym.apply]
  have hPidem : Proj * Proj = Proj := by
    simp only [Proj, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hP₁idem, hP₂idem]
  have hΓe : Γe.PosDef := posDef_fromBlocks_diag (PosDef.one.smul ha) (PosDef.one.smul hb)
  have hcomm := commute_fromBlocks_diag_scalar P₁ P₂ a b
  exact ⟨projPosteriorCov_eq_exactProjPosteriorCov_of_commute J hPsym hPidem hΓx hΓe hcomm,
    posteriorCov_le_projPosteriorCov_of_commute J hPsym hPidem hΓx hΓe hcomm⟩

end CommutationSpecializations

/-! ### 5. Counterexamples refuting the unqualified projected formulas and Loewner bound -/

section Counterexamples

private lemma covariancePseudoInverse_smul_idem_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hPsym : P.IsSymm) (hPidem : P * P = P) {c : ℝ} (hc : 0 < c) :
    (c • P).covariancePseudoInverse = c⁻¹ • P := by
  have hPpsd : P.PosSemidef := by
    rw [← show Pᴴ * P = P by rw [conjTranspose_eq_transpose_real, hPsym.eq, hPidem]]
    exact posSemidef_conjTranspose_mul_self P
  have hCD : (c • P) * (c⁻¹ • P) = P := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, hPidem]
  have hDC : (c⁻¹ • P) * (c • P) = P := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, hPidem]
  refine (Matrix.eq_covariancePseudoInverse_of_penrose (hPpsd.smul hc.le) ?_ ?_ ?_ ?_).symm
  · rw [hCD, Matrix.mul_smul, hPidem]
  · rw [hDC, Matrix.mul_smul, hPidem]
  · rw [hCD, isHermitian_iff_isSymm]; exact hPsym
  · rw [hDC, isHermitian_iff_isSymm]; exact hPsym

private lemma inv_fromBlocks_fin_one {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (Matrix.fromBlocks (Matrix.of (fun _ _ : Fin 1 ↦ a)) (Matrix.of (fun _ _ : Fin 1 ↦ b))
      (Matrix.of (fun _ _ : Fin 1 ↦ c)) (Matrix.of (fun _ _ : Fin 1 ↦ d)))⁻¹ =
      (a * d - b * c)⁻¹ •
        Matrix.fromBlocks (Matrix.of (fun _ _ : Fin 1 ↦ d)) (Matrix.of (fun _ _ : Fin 1 ↦ -b))
          (Matrix.of (fun _ _ : Fin 1 ↦ -c)) (Matrix.of (fun _ _ : Fin 1 ↦ a)) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.mul_smul]
  ext (i | i) (j | j) <;>
    (fin_cases i; fin_cases j
     simp only [Matrix.smul_apply, smul_eq_mul, fromBlocks_multiply, Matrix.add_apply,
       Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
       fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
     field_simp [hdet]; ring)

/-- **Counterexample refuting the unqualified projected posterior formulas and Loewner bound**:
on `m = Fin 1 ⊕ Fin 1`, `n = Fin 1`, with `Γx = 1`, `Γe = diag(1, 100)`, `J = [0; 1]`, and
`P = (1/2) [1 1; 1 1]` (`P.IsSymm`, `P * P = P`, `Γx.PosDef`, `Γe.PosDef`), one has
`(P * Γe * Pᵀ).covariancePseudoInverse ≠ Pᵀ * Γe⁻¹ * P`,
`projPosteriorCov P J Γx Γe ≠ exactProjPosteriorCov P J Γx Γe`,
`projPosteriorMean P J Γx Γe ≠ exactProjPosteriorMean P J Γx Γe`, diagonal values
`100 / 101`, `400 / 501`, `101 / 102`, and
`¬ (posteriorCov J Γx Γe ≤ projPosteriorCov P J Γx Γe)`. -/
theorem exists_noncommuting_projection_counterexample :
    ∃ (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ)
      (Γx : Matrix (Fin 1) (Fin 1) ℝ) (Γe : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      P.IsSymm ∧ P * P = P ∧ Γx.PosDef ∧ Γe.PosDef ∧
        Γe = Matrix.fromBlocks ((1 : ℝ) • 1) 0 0 ((100 : ℝ) • 1) ∧
        (P * Γe * Pᵀ).covariancePseudoInverse ≠ Pᵀ * Γe⁻¹ * P ∧
        (∃ y : Fin 1 ⊕ Fin 1 → ℝ, P.mulVec y = y ∧
          weightedNormSq (P * Γe * Pᵀ).covariancePseudoInverse y ≠ weightedNormSq Γe⁻¹ y) ∧
        projPosteriorCov P J Γx Γe ≠ exactProjPosteriorCov P J Γx Γe ∧
        projPosteriorMean P J Γx Γe ≠ exactProjPosteriorMean P J Γx Γe ∧
        posteriorCov J Γx Γe 0 0 = 100 / 101 ∧ projPosteriorCov P J Γx Γe 0 0 = 400 / 501 ∧
        exactProjPosteriorCov P J Γx Γe 0 0 = 101 / 102 ∧
        ¬ (posteriorCov J Γx Γe ≤ projPosteriorCov P J Γx Γe) := by
  let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    (1 / 2 : ℝ) • Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1
  let J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.fromRows (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Γx : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Γe : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ((100 : ℝ) • 1)
  have hPsym : P.IsSymm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [P]
  have hPidem : P * P = P := by
    ext (i | i) (j | j) <;>
      (fin_cases i; fin_cases j; simp [P, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num)
  have hΓx : Γx.PosDef := PosDef.one
  have hΓe : Γe.PosDef :=
    posDef_fromBlocks_diag (PosDef.one.smul zero_lt_one) (PosDef.one.smul (by norm_num))
  have hΓeInv : Γe⁻¹ =
      Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ((1 / 100 : ℝ) • 1) := by
    refine Matrix.inv_eq_right_inv ?_
    ext (i | i) (j | j) <;> · fin_cases i; fin_cases j; simp [Γe, fromBlocks_multiply]
  have hPΓeP : P * Γe * Pᵀ = (101 / 2 : ℝ) • P := by
    rw [hPsym.eq]; ext (i | i) (j | j) <;>
      (fin_cases i; fin_cases j; simp [P, Γe, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num)
  have hPΓeP_pinv : (P * Γe * Pᵀ).covariancePseudoInverse = (2 / 101 : ℝ) • P := by
    rw [hPΓeP, covariancePseudoInverse_smul_idem_symm hPsym hPidem (by norm_num)]; norm_num
  have hpinv_ne : (P * Γe * Pᵀ).covariancePseudoInverse ≠ Pᵀ * Γe⁻¹ * P := by
    intro hEq; have h00 := congrArg (fun M : Matrix _ _ ℝ ↦ M (Sum.inl 0) (Sum.inl 0)) hEq
    rw [hPΓeP_pinv, hPsym.eq, hΓeInv] at h00
    simp [P, Matrix.mul_apply, Fintype.sum_sum_type] at h00; norm_num at h00
  let y₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
  have hy₀_proj : P.mulVec y₀ = y₀ := by
    ext (i | i) <;>
      (fin_cases i; simp [P, y₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; norm_num)
  have hy₀_norm_ne :
      weightedNormSq (P * Γe * Pᵀ).covariancePseudoInverse y₀ ≠ weightedNormSq Γe⁻¹ y₀ := by
    rw [weightedNormSq_def, weightedNormSq_def, hPΓeP_pinv, hΓeInv]
    simp [P, y₀, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]; norm_num
  have hS_eq : J * Γx * Jᵀ + Γe =
      Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ((101 : ℝ) • 1) := by
    ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [J, Γx, Γe]); norm_num
  have hS_inv : (J * Γx * Jᵀ + Γe)⁻¹ =
      Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ((1 / 101 : ℝ) • 1) := by
    rw [hS_eq]; refine Matrix.inv_eq_right_inv ?_
    ext (i | i) (j | j) <;> · fin_cases i; fin_cases j; simp [fromBlocks_multiply]
  have hpost : posteriorCov J Γx Γe 0 0 = 100 / 101 := by
    rw [posteriorCov_def, hS_inv]; simp [Γx, J, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num
  let PJ := P * J
  have hPJ_val : PJ = (1 / 2 : ℝ) • Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    ext (i | i) j <;>
      (fin_cases i; fin_cases j; simp [PJ, P, J, Matrix.mul_apply, Fintype.sum_sum_type])
  have hMP_eq : PJ * Γx * PJᵀ + Γe =
      Matrix.fromBlocks (Matrix.of (fun _ _ : Fin 1 ↦ (5 / 4 : ℝ)))
        (Matrix.of (fun _ _ : Fin 1 ↦ (1 / 4 : ℝ)))
        (Matrix.of (fun _ _ : Fin 1 ↦ (1 / 4 : ℝ)))
        (Matrix.of (fun _ _ : Fin 1 ↦ (401 / 4 : ℝ))) := by
    rw [hPJ_val]
    ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [Γx, Γe]); all_goals norm_num
  have hMP_inv : (PJ * Γx * PJᵀ + Γe)⁻¹ = (4 / 501 : ℝ) •
      Matrix.fromBlocks (Matrix.of (fun _ _ : Fin 1 ↦ (401 / 4 : ℝ)))
        (Matrix.of (fun _ _ : Fin 1 ↦ (-1 / 4 : ℝ)))
        (Matrix.of (fun _ _ : Fin 1 ↦ (-1 / 4 : ℝ)))
        (Matrix.of (fun _ _ : Fin 1 ↦ (5 / 4 : ℝ))) := by
    rw [hMP_eq, inv_fromBlocks_fin_one (by norm_num)]
    congr 1; · norm_num
    · ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp); all_goals norm_num
  have hprojPost : projPosteriorCov P J Γx Γe 0 0 = 400 / 501 := by
    rw [projPosteriorCov_def]; change (Γx - Γx * PJᵀ * (PJ * Γx * PJᵀ + Γe)⁻¹ * PJ * Γx) 0 0 = _
    rw [hMP_inv, hPJ_val]; simp [Γx, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num
  have hPSP : P * (J * Γx * Jᵀ + Γe) * Pᵀ = (51 : ℝ) • P := by
    rw [hS_eq, hPsym.eq]; ext (i | i) (j | j) <;>
      (fin_cases i; fin_cases j; simp [P, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num)
  have hPSP_pinv : (P * (J * Γx * Jᵀ + Γe) * Pᵀ).covariancePseudoInverse = (1 / 51 : ℝ) • P := by
    rw [hPSP, covariancePseudoInverse_smul_idem_symm hPsym hPidem (by norm_num)]; norm_num
  have hexactPost : exactProjPosteriorCov P J Γx Γe 0 0 = 101 / 102 := by
    rw [exactProjPosteriorCov_def, hPSP_pinv]
    change (Γx - Γx * PJᵀ * ((1 / 51 : ℝ) • P) * PJ * Γx) 0 0 = 101 / 102
    rw [hPJ_val]; simp [Γx, P, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num
  have hcov_ne : projPosteriorCov P J Γx Γe ≠ exactProjPosteriorCov P J Γx Γe := by
    intro hEq; have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hEq
    rw [hprojPost, hexactPost] at h00; norm_num at h00
  have hmean_ne : projPosteriorMean P J Γx Γe ≠ exactProjPosteriorMean P J Γx Γe := by
    intro hEq; have hval := congrArg (fun f : (Fin 1 ⊕ Fin 1 → ℝ) → (Fin 1 → ℝ) ↦ f y₀ 0) hEq
    rw [projPosteriorMean_def, exactProjPosteriorMean_def, hPSP_pinv] at hval
    change (Γx * PJᵀ * (PJ * Γx * PJᵀ + Γe)⁻¹).mulVec (P.mulVec y₀) 0 =
      (Γx * PJᵀ * ((1 / 51 : ℝ) • P)).mulVec y₀ 0 at hval
    rw [hy₀_proj, hMP_inv, hPJ_val] at hval
    simp [Γx, P, y₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type] at hval
    norm_num at hval
  have hnot_le : ¬ (posteriorCov J Γx Γe ≤ projPosteriorCov P J Γx Γe) := by
    intro hle; have hdiag : 0 ≤ (projPosteriorCov P J Γx Γe - posteriorCov J Γx Γe) 0 0 :=
      (Matrix.le_iff.mp hle).diag_nonneg
    rw [Matrix.sub_apply, hprojPost, hpost] at hdiag; norm_num at hdiag
  exact ⟨P, J, Γx, Γe, hPsym, hPidem, hΓx, hΓe, rfl, hpinv_ne, ⟨y₀, hy₀_proj, hy₀_norm_ne⟩,
    hcov_ne, hmean_ne, hpost, hprojPost, hexactPost, hnot_le⟩

end Counterexamples

end Papers.arxiv_2604_26548
