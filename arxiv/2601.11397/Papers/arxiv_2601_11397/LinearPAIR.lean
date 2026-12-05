module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Hart, Bas Peters, Julianne Chung,
   Matthias Chung, "Latent Space Inference via Paired Autoencoders", arXiv:2601.11397 (v1),
   https://arxiv.org/abs/2601.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.UnitaryGramPinv
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2601_11397.Defs

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.NormNum

/-!
# Linear Paired Autoencoders and Closed-Form Moore–Penrose Latent Space Inference

Formalization of Section 3.1 of Emma Hart, Bas Peters, Julianne Chung,
and Matthias Chung, *"Latent Space Inference via Paired Autoencoders"* (`arXiv:2601.11397v1`):

1. **Probabilistic linear forward model**: `linearObsRV`, `memLp_linearObsRV`, first moment
   `integral_linearObsRV` (`\mathbb{E}[Y] = \mathbf{A} \boldsymbol{\mu}_x`), raw second moment
   `secondMomentMatrix_linearObsRV`
   (   `\boldsymbol{\Gamma}_y =`
   `\mathbf{A} \boldsymbol{\Gamma}_x \mathbf{A}^\top + \boldsymbol{\Gamma}_\epsilon`),
   and positive definiteness `posDef_secondMomentMatrix_linearObsRV`.
2. **Bayes-optimal linear paired autoencoder**: `linearExMat`, `linearDxMat`, `linearEyMat`,
   `linearDyMat`, `linearMToMat`, `linearMFromMat`, and bundled `linearPairedAutoencoder`.
3. **Closed-form Moore–Penrose LSI solutions and least-squares optimality**: `linearLatentZHatX`,
   `linearLatentZHatY`, `isParamLatentMin_linearLatentZHatX`, `eq_linearLatentZHatX_of_minNorm`,
   `existsUnique_paramLatentMin_linear`, `isObsLatentMin_linearLatentZHatY`,
   `eq_linearLatentZHatY_of_minNorm`, `existsUnique_obsLatentMin_linear`,
   `isUnit_linearDy_truncSingularValues_sq_of_posDef`, and the expanded SVD reconstruction
   formulas `linearReconXFromZX_eq` and `linearReconXFromZY_eq`.
4. **Full-dimension identity regime (`P = I`, `\ell_x = n`, `\ell_y = q`)**:
   `linearReconXFromZX_full` (`\hat{\mathbf{x}}_{z_x} = \mathbf{A}^\dagger \mathbf{y}`),
   `linearReconXFromZY_full`
   (`\hat{\mathbf{x}}_{z_y} =`
   `\boldsymbol{\Gamma}_x \mathbf{A}^\top \boldsymbol{\Gamma}_y^{-1} \mathbf{y}`),
   and concrete `Fin 2` separation witness `exists_linearReconXFromZX_ne_linearReconXFromZY`.

## Source correspondence

From `main.tex` (`arXiv:2601.11397v1`, Section 3.1):

- Random variable first and second moments (lines 179–180): `linearObsRV`,
  `integral_linearObsRV`, `secondMomentMatrix_linearObsRV`, `posDef_secondMomentMatrix_linearObsRV`.
- Bayes-optimal linear PAIR components (lines 204–208): `linearExMat`, `linearDxMat`,
  `linearEyMat`, `linearDyMat`, `linearMToMat`, `linearMFromMat`, `linearPairedAutoencoder`.
- Linear least-squares and Moore–Penrose solutions (lines 209–226): `linearLatentZHatX`,
  `linearLatentZHatY`, `isParamLatentMin_linearLatentZHatX`, `eq_linearLatentZHatX_of_minNorm`,
  `existsUnique_paramLatentMin_linear`, `isObsLatentMin_linearLatentZHatY`,
  `eq_linearLatentZHatY_of_minNorm`, `existsUnique_obsLatentMin_linear`,
  `isUnit_linearDy_truncSingularValues_sq_of_posDef`, `linearReconXFromZX_eq`,
  `linearReconXFromZY_eq`.
- Full-dimension specialization and solution separation (lines 227–233):
  `linearReconXFromZX_full`, `linearReconXFromZY_full`,
  `exists_linearReconXFromZX_ne_linearReconXFromZY`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_11397

open MeasureTheory ProbabilityTheory Matrix PaperLib.Matrix WithLp

/-! ### 1. Random-Vector Moments for the Linear Forward Model -/

section ProbabilisticMoments

/-- Linear observation random vector `Y(ω) = A X(ω) + ε(ω)`. -/
noncomputable def linearObsRV {Ω : Type*} {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (ε : Ω → EuclideanSpace ℝ (Fin q)) (ω : Ω) :
    EuclideanSpace ℝ (Fin q) :=
  A.toEuclideanLin (X ω) + ε ω

/-- Square-integrability of `Y = A X + ε` from square-integrability of `X` and `ε`. -/
theorem memLp_linearObsRV {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q n : ℕ}
    (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : MemLp X 2 μ) (hε : MemLp ε 2 μ) :
    MemLp (linearObsRV A X ε) 2 μ :=
  (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX).add hε

/-- **First moment of linear observations (`\mathbb{E}[Y] = \mathbf{A} \boldsymbol{\mu}_x`).**
If `X` and `ε` are square-integrable on a finite measure space and `𝔼[ε] = 0`, then
`𝔼[A X + ε] = A 𝔼[X]`. -/
theorem integral_linearObsRV {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : MemLp X 2 μ) (hε : MemLp ε 2 μ) (hε0 : ∫ ω, ε ω ∂μ = 0) :
    ∫ ω, linearObsRV A X ε ω ∂μ = A.toEuclideanLin (∫ ω, X ω ∂μ) := by
  have hAX : Integrable (fun ω ↦ A.toEuclideanLin (X ω)) μ :=
    (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX).integrable one_le_two
  have hε1 : Integrable ε μ := hε.integrable one_le_two
  have hcomm : ∫ ω, A.toEuclideanLin (X ω) ∂μ = A.toEuclideanLin (∫ ω, X ω ∂μ) :=
    A.toEuclideanLin.toContinuousLinearMap.integral_comp_comm (hX.integrable one_le_two)
  simp_rw [linearObsRV]
  rw [integral_add hAX hε1, hcomm, hε0, add_zero]

private lemma memLp_coord_euclid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : MemLp Z 2 μ) (i : Fin d) :
    MemLp (fun ω ↦ Z ω i) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hZ

private lemma secondMomentMatrix_linearMap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 μ) :
    secondMomentMatrix μ (fun ω ↦ A.toEuclideanLin (X ω)) =
      A * secondMomentMatrix μ X * Aᵀ := by
  ext i j
  have hint : ∀ p : Fin n × Fin n,
      Integrable (fun ω ↦ A i p.1 * A j p.2 * (X ω p.1 * X ω p.2)) μ := fun p ↦
    ((memLp_coord_euclid hX p.1).integrable_mul (memLp_coord_euclid hX p.2)).const_mul _
  have hpt : ∀ ω : Ω,
      (A.toEuclideanLin (X ω)) i * (A.toEuclideanLin (X ω)) j =
        ∑ p : Fin n × Fin n, A i p.1 * A j p.2 * (X ω p.1 * X ω p.2) := by
    intro ω
    simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  simp_rw [secondMomentMatrix_apply, hpt, integral_finsetSum _ fun p _ ↦ hint p,
    integral_const_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, secondMomentMatrix_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma crossSecondMomentMatrix_linearMap_indep_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin q)}
    (hIndep : IndepFun X ε μ) (hX : MemLp X 2 μ) (hε : MemLp ε 2 μ)
    (hε0 : ∫ ω, ε ω ∂μ = 0) :
    crossSecondMomentMatrix μ (fun ω ↦ A.toEuclideanLin (X ω)) ε = 0 := by
  ext i j
  rw [crossSecondMomentMatrix_apply, Matrix.zero_apply]
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ (A.toEuclideanLin v) i
  let g : EuclideanSpace ℝ (Fin q) → ℝ := fun w ↦ w j
  have hf : Continuous f :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      A.toEuclideanLin.continuous_of_finiteDimensional
  have hg : Continuous g := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hind : IndepFun (f ∘ X) (g ∘ ε) μ := hIndep.comp hf.measurable hg.measurable
  have hAX : MemLp (fun ω ↦ A.toEuclideanLin (X ω)) 2 μ :=
    A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX
  have hfInt : Integrable (f ∘ X) μ := (memLp_coord_euclid hAX i).integrable one_le_two
  have hgInt : Integrable (g ∘ ε) μ := (memLp_coord_euclid hε j).integrable one_le_two
  have hmul : ∫ ω, (f ∘ X) ω * (g ∘ ε) ω ∂μ = (∫ ω, (f ∘ X) ω ∂μ) * (∫ ω, (g ∘ ε) ω ∂μ) :=
    hind.integral_mul_eq_mul_integral hfInt.aestronglyMeasurable hgInt.aestronglyMeasurable
  have hg0 : ∫ ω, (g ∘ ε) ω ∂μ = 0 := by
    change ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) j) (ε ω) ∂μ = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hε.integrable one_le_two), hε0]
    rfl
  change ∫ ω, (f ∘ X) ω * (g ∘ ε) ω ∂μ = 0
  rw [hmul, hg0, mul_zero]

/-- **Second-moment matrix identity** (`Γ_y = A Γ_x Aᵀ + Γ_ε`).
When `X` and `ε` are independent square-integrable random vectors on a finite measure space
with `𝔼[ε] = 0`, the raw second-moment matrix of `Y = A X + ε` equals
`A * Γ_x * Aᵀ + Γ_ε`. -/
theorem secondMomentMatrix_linearObsRV {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin q)}
    (hIndep : IndepFun X ε μ) (hX : MemLp X 2 μ) (hε : MemLp ε 2 μ)
    (hε0 : ∫ ω, ε ω ∂μ = 0) :
    secondMomentMatrix μ (linearObsRV A X ε) =
      A * secondMomentMatrix μ X * Aᵀ + secondMomentMatrix μ ε := by
  let AX : Ω → EuclideanSpace ℝ (Fin q) := fun ω ↦ A.toEuclideanLin (X ω)
  have hAX : MemLp AX 2 μ := A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX
  have hcross1 : crossSecondMomentMatrix μ AX ε = 0 :=
    crossSecondMomentMatrix_linearMap_indep_zero A hIndep hX hε hε0
  have hcross2 : crossSecondMomentMatrix μ ε AX = 0 := by
    rw [← crossSecondMomentMatrix_transpose, hcross1, Matrix.transpose_zero]
  rw [← secondMomentMatrix_linearMap A hX]
  ext i j
  have h11 : Integrable (fun ω ↦ AX ω i * AX ω j) μ :=
    (memLp_coord_euclid hAX i).integrable_mul (memLp_coord_euclid hAX j)
  have h12 : Integrable (fun ω ↦ AX ω i * ε ω j) μ :=
    (memLp_coord_euclid hAX i).integrable_mul (memLp_coord_euclid hε j)
  have h21 : Integrable (fun ω ↦ ε ω i * AX ω j) μ :=
    (memLp_coord_euclid hε i).integrable_mul (memLp_coord_euclid hAX j)
  have h22 : Integrable (fun ω ↦ ε ω i * ε ω j) μ :=
    (memLp_coord_euclid hε i).integrable_mul (memLp_coord_euclid hε j)
  have h12' : Integrable (fun ω ↦ AX ω i * AX ω j + AX ω i * ε ω j) μ := h11.add h12
  have h34' : Integrable (fun ω ↦ ε ω i * AX ω j + ε ω i * ε ω j) μ := h21.add h22
  have hpt : ∀ ω : Ω,
      linearObsRV A X ε ω i * linearObsRV A X ε ω j =
        (AX ω i * AX ω j + AX ω i * ε ω j) + (ε ω i * AX ω j + ε ω i * ε ω j) := by
    intro ω
    change (AX ω i + ε ω i) * (AX ω j + ε ω j) = _
    ring
  simp only [secondMomentMatrix_apply, Matrix.add_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add h12' h34', integral_add h11 h12, integral_add h21 h22]
  have hc12 : ∫ ω, AX ω i * ε ω j ∂μ = 0 := congrFun (congrFun hcross1 i) j
  have hc21 : ∫ ω, ε ω i * AX ω j ∂μ = 0 := congrFun (congrFun hcross2 i) j
  rw [hc12, hc21, add_zero, zero_add]

/-- **Positive definiteness of `Γ_y = A Γ_x Aᵀ + Γ_ε`.**
If `Γ_x` is positive semidefinite and `Γ_ε` is positive definite, then the observation
second-moment matrix `Γ_y = A Γ_x Aᵀ + Γ_ε` is positive definite regardless of the rank of `A`. -/
theorem posDef_secondMomentMatrix_linearObsRV {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ε : Ω → EuclideanSpace ℝ (Fin q)}
    (hIndep : IndepFun X ε μ) (hX : MemLp X 2 μ) (hε : MemLp ε 2 μ)
    (hε0 : ∫ ω, ε ω ∂μ = 0)
    (hΓx : (secondMomentMatrix μ X).PosSemidef)
    (hΓε : (secondMomentMatrix μ ε).PosDef) :
    (secondMomentMatrix μ (linearObsRV A X ε)).PosDef := by
  rw [secondMomentMatrix_linearObsRV A hIndep hX hε hε0]
  have hpsd : (A * secondMomentMatrix μ X * Aᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hΓx.mul_mul_conjTranspose_same A
  exact Matrix.PosDef.posSemidef_add hpsd hΓε

end ProbabilisticMoments

/-! ### 2. Bayes-Optimal Linear Paired Autoencoders -/

section LinearPAIRConstructions

/-- Bayes-optimal linear parameter encoder `E_x = U_{L_x, \ell_x}^\top`. -/
def linearExMat {n : ℕ} (U_Lx : Matrix (Fin n) (Fin n) ℝ) (lx : ℕ) (hlx : lx ≤ n) :
    Matrix (Fin lx) (Fin n) ℝ :=
  (U_Lx.submatrix id (Fin.castLE hlx))ᵀ

/-- Bayes-optimal linear parameter decoder `D_x = U_{L_x, \ell_x}`. -/
def linearDxMat {n : ℕ} (U_Lx : Matrix (Fin n) (Fin n) ℝ) (lx : ℕ) (hlx : lx ≤ n) :
    Matrix (Fin n) (Fin lx) ℝ :=
  U_Lx.submatrix id (Fin.castLE hlx)

/-- Bayes-optimal linear observation encoder `E_y = U_{L_y, \ell_y}^\top`. -/
def linearEyMat {q : ℕ} (U_Ly : Matrix (Fin q) (Fin q) ℝ) (ly : ℕ) (hly : ly ≤ q) :
    Matrix (Fin ly) (Fin q) ℝ :=
  (U_Ly.submatrix id (Fin.castLE hly))ᵀ

/-- Bayes-optimal linear observation decoder `D_y = U_{L_y, \ell_y}`. -/
def linearDyMat {q : ℕ} (U_Ly : Matrix (Fin q) (Fin q) ℝ) (ly : ℕ) (hly : ly ≤ q) :
    Matrix (Fin q) (Fin ly) ℝ :=
  U_Ly.submatrix id (Fin.castLE hly)

/-- Bayes-optimal linear forward latent map
`M^→ = U_{L_y, \ell_y}^\top A U_{L_x, \ell_x}`. -/
def linearMToMat {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) :
    Matrix (Fin ly) (Fin lx) ℝ :=
  (U_Ly.submatrix id (Fin.castLE hly))ᵀ * A * (U_Lx.submatrix id (Fin.castLE hlx))

/-- Bayes-optimal linear inverse latent map
`M^← =`
`\Sigma_{L_x, \ell_x}^2 U_{L_x, \ell_x}^\top A^\top U_{L_y, \ell_y} \Sigma_{L_y, \ell_y}^{-2}`. -/
noncomputable def linearMFromMat {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) :
    Matrix (Fin lx) (Fin ly) ℝ :=
  (truncSingularValues L_x lx ^ 2) * (U_Lx.submatrix id (Fin.castLE hlx))ᵀ * Aᵀ *
    (U_Ly.submatrix id (Fin.castLE hly)) * (truncSingularValues L_y ly ^ 2)⁻¹

/-- Whenever `Γ_y = L_y L_yᵀ` is positive definite and `ly ≤ q`, the truncated squared
singular-value factor `L_y.truncSingularValues ly ^ 2` inverted inside `linearMFromMat` is
strictly nonsingular (`IsUnit`). -/
theorem isUnit_linearDy_truncSingularValues_sq_of_posDef {q : ℕ}
    {L_y : Matrix (Fin q) (Fin q) ℝ} {U_Ly : unitaryGroup (Fin q) ℝ}
    {σ_y : Fin (min q q) → ℝ} {V_Ly : unitaryGroup (Fin q) ℝ}
    (hLy : IsUnitaryFullSVD L_y U_Ly σ_y V_Ly) (hPDy : (L_y * L_yᵀ).PosDef)
    {ly : ℕ} (hly : ly ≤ q) :
    IsUnit (truncSingularValues L_y ly ^ 2) :=
  IsUnitaryFullSVD.isUnit_truncSingularValues_sq hLy
    (by simpa [conjTranspose_eq_transpose_of_trivial] using hPDy) hly

/-- Bundled `PairedAutoencoder` realizing the Bayes-optimal linear PAIR components on
Euclidean spaces `ℝ^n, ℝ^q, ℝ^{\ell_x}, ℝ^{\ell_y}`. -/
noncomputable def linearPairedAutoencoder {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) :
    PairedAutoencoder
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin q))
      (EuclideanSpace ℝ (Fin lx)) (EuclideanSpace ℝ (Fin ly)) where
  ex := (linearExMat U_Lx lx hlx).toEuclideanLin
  dx := (linearDxMat U_Lx lx hlx).toEuclideanLin
  ey := (linearEyMat U_Ly ly hly).toEuclideanLin
  dy := (linearDyMat U_Ly ly hly).toEuclideanLin
  mTo := (linearMToMat A U_Lx U_Ly lx ly hlx hly).toEuclideanLin
  mFrom := (linearMFromMat A L_x L_y U_Lx U_Ly lx ly hlx hly).toEuclideanLin

/-- Closed-form Moore–Penrose parameter-latent LSI minimizer
`\hat{z}_x = (P D_y M^→)^\dagger P y`. -/
noncomputable def linearLatentZHatX {qSub q n : ℕ} (P : Matrix (Fin qSub) (Fin q) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) :
    Fin lx → ℝ :=
  (P * linearDyMat U_Ly ly hly * linearMToMat A U_Lx U_Ly lx ly hlx hly).pinv *ᵥ (P *ᵥ y)

/-- Closed-form Moore–Penrose observation-latent LSI minimizer
`\hat{z}_y = (P D_y)^\dagger P y`. -/
noncomputable def linearLatentZHatY {qSub q : ℕ} (P : Matrix (Fin qSub) (Fin q) ℝ)
    (U_Ly : Matrix (Fin q) (Fin q) ℝ) (ly : ℕ) (hly : ly ≤ q) (y : Fin q → ℝ) :
    Fin ly → ℝ :=
  (P * linearDyMat U_Ly ly hly).pinv *ᵥ (P *ᵥ y)

/-- Parameter reconstruction from parameter-latent LSI: `\hat{x}_{z_x} = D_x \hat{z}_x`. -/
noncomputable def linearReconXFromZX {qSub q n : ℕ} (P : Matrix (Fin qSub) (Fin q) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) :
    Fin n → ℝ :=
  linearDxMat U_Lx lx hlx *ᵥ linearLatentZHatX P A U_Lx U_Ly lx ly hlx hly y

/-- Parameter reconstruction from observation-latent LSI: `\hat{x}_{z_y} = D_x M^← \hat{z}_y`. -/
noncomputable def linearReconXFromZY {qSub q n : ℕ} (P : Matrix (Fin qSub) (Fin q) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) :
    Fin n → ℝ :=
  (linearDxMat U_Lx lx hlx * linearMFromMat A L_x L_y U_Lx U_Ly lx ly hlx hly) *ᵥ
    linearLatentZHatY P U_Ly ly hly y

private lemma norm_toEuclideanLin_sub_toLp {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (b : Fin m → ℝ) :
    ‖M.toEuclideanLin z - toLp 2 b‖ = ‖toLp 2 (M *ᵥ z.ofLp - b)‖ := by
  congr 1

private lemma isParamLatentMin_linear_iff {qSub q n : ℕ}
    (P : Matrix (Fin qSub) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) (z : Fin lx → ℝ) :
    IsParamLatentMin (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
      P.toEuclideanLin (P.toEuclideanLin (toLp 2 y)) (toLp 2 z) ↔
      ∀ w : Fin lx → ℝ,
        ‖toLp 2 ((P * linearDyMat U_Ly ly hly * linearMToMat A U_Lx U_Ly lx ly hlx hly) *ᵥ z -
          P *ᵥ y)‖ ≤
        ‖toLp 2 ((P * linearDyMat U_Ly ly hly * linearMToMat A U_Lx U_Ly lx ly hlx hly) *ᵥ w -
          P *ᵥ y)‖ := by
  classical
  set ae := linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly
  set M : Matrix (Fin qSub) (Fin lx) ℝ :=
    P * linearDyMat U_Ly ly hly * linearMToMat A U_Lx U_Ly lx ly hlx hly
  have hcomp : ∀ v : EuclideanSpace ℝ (Fin lx),
      P.toEuclideanLin (ae.dy (ae.mTo v)) = M.toEuclideanLin v := fun v ↦ by
    change P.toEuclideanLin ((linearDyMat U_Ly ly hly).toEuclideanLin
      ((linearMToMat A U_Lx U_Ly lx ly hlx hly).toEuclideanLin v)) = _
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    rw [← Matrix.mul_assoc]
  have hPy : P.toEuclideanLin (toLp 2 y) = toLp 2 (P *ᵥ y) := by
    ext i; simp [toEuclideanLin, toLpLin_apply]
  rw [isParamLatentMin_iff]
  constructor
  · intro hz w
    have hw := hz (toLp 2 w)
    rwa [hcomp, hcomp, hPy, norm_toEuclideanLin_sub_toLp, norm_toEuclideanLin_sub_toLp] at hw
  · intro hz w
    have hw := hz w.ofLp
    rwa [hcomp, hcomp, hPy, norm_toEuclideanLin_sub_toLp, norm_toEuclideanLin_sub_toLp]

/-- **Optimality of the closed-form Moore–Penrose solution in `\mathcal{Z}_{\mathcal{X}}`.**
`toLp 2 (linearLatentZHatX ...)` minimizes `‖P (d_y (m^→ z_x)) - P y‖` over `ℝ^{\ell_x}`. -/
theorem isParamLatentMin_linearLatentZHatX {qSub q n : ℕ}
    (P : Matrix (Fin qSub) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) :
    IsParamLatentMin
      (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
      P.toEuclideanLin
      (P.toEuclideanLin (toLp 2 y))
      (toLp 2 (linearLatentZHatX P A U_Lx U_Ly lx ly hlx hly y)) := by
  classical
  refine (isParamLatentMin_linear_iff P A L_x L_y U_Lx U_Ly lx ly hlx hly y _).mpr fun w ↦ ?_
  simpa [linearLatentZHatX] using isLeastSquaresSol_mulVec_pinv
    (P * linearDyMat U_Ly ly hly * linearMToMat A U_Lx U_Ly lx ly hlx hly) (P *ᵥ y) w

/-- Any parameter-latent minimizer of minimum Euclidean norm in `ℝ^{\ell_x}` equals
`toLp 2 (linearLatentZHatX ...)`. -/
theorem eq_linearLatentZHatX_of_minNorm {qSub q n : ℕ}
    (P : Matrix (Fin qSub) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ)
    {zHat : EuclideanSpace ℝ (Fin lx)}
    (hz_sol : IsParamLatentMin (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
      P.toEuclideanLin (P.toEuclideanLin (toLp 2 y)) zHat)
    (hz_min : ∀ z : EuclideanSpace ℝ (Fin lx),
      IsParamLatentMin (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
        P.toEuclideanLin (P.toEuclideanLin (toLp 2 y)) z → ‖zHat‖ ≤ ‖z‖) :
    zHat = toLp 2 (linearLatentZHatX P A U_Lx U_Ly lx ly hlx hly y) := by
  classical
  have hiff := isParamLatentMin_linear_iff P A L_x L_y U_Lx U_Ly lx ly hlx hly y
  have heq : zHat.ofLp = linearLatentZHatX P A U_Lx U_Ly lx ly hlx hly y :=
    pinv_mulVec_eq_of_isLeastSquaresSol_minNorm
      (P * linearDyMat U_Ly ly hly * linearMToMat A U_Lx U_Ly lx ly hlx hly) (P *ᵥ y)
      ((hiff zHat.ofLp).mp (by simpa using hz_sol))
      fun w hw ↦ by simpa using hz_min (toLp 2 w) ((hiff w).mpr hw)
  simpa using congrArg (toLp 2) heq

/-- **Unique minimum-norm characterization in `\mathcal{Z}_{\mathcal{X}}`.**
There is a unique minimizer `zHat` of `‖P (d_y (m^→ z_x)) - P y‖` having minimum Euclidean norm
in `ℝ^{\ell_x}`, namely `toLp 2 (linearLatentZHatX ...)`. -/
theorem existsUnique_paramLatentMin_linear {qSub q n : ℕ}
    (P : Matrix (Fin qSub) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) :
    ∃! zHat : EuclideanSpace ℝ (Fin lx),
      IsParamLatentMin (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
        P.toEuclideanLin (P.toEuclideanLin (toLp 2 y)) zHat ∧
      (∀ z : EuclideanSpace ℝ (Fin lx),
        IsParamLatentMin (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
          P.toEuclideanLin (P.toEuclideanLin (toLp 2 y)) z → ‖zHat‖ ≤ ‖z‖) := by
  classical
  have hiff := isParamLatentMin_linear_iff P A L_x L_y U_Lx U_Ly lx ly hlx hly y
  obtain ⟨z₀, ⟨hz₀_sol, hz₀_min⟩, hz₀_uniq⟩ := existsUnique_isLeastSquaresSol_mulVec
    (P * linearDyMat U_Ly ly hly * linearMToMat A U_Lx U_Ly lx ly hlx hly) (P *ᵥ y)
  refine ⟨toLp 2 z₀, ⟨(hiff z₀).mpr hz₀_sol, fun z hz ↦ ?_⟩, fun z ⟨hz_sol, hz_min⟩ ↦ ?_⟩
  · simpa using hz₀_min z.ofLp ((hiff z.ofLp).mp (by simpa using hz))
  · have hzeq : z.ofLp = z₀ := hz₀_uniq z.ofLp
      ⟨(hiff z.ofLp).mp (by simpa using hz_sol),
        fun w hw ↦ by simpa using hz_min (toLp 2 w) ((hiff w).mpr hw)⟩
    simpa using congrArg (toLp 2) hzeq

private lemma isObsLatentMin_linear_iff {qSub q n : ℕ}
    (P : Matrix (Fin qSub) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) (z : Fin ly → ℝ) :
    IsObsLatentMin (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
      P.toEuclideanLin (P.toEuclideanLin (toLp 2 y)) (toLp 2 z) ↔
      ∀ w : Fin ly → ℝ,
        ‖toLp 2 ((P * linearDyMat U_Ly ly hly) *ᵥ z - P *ᵥ y)‖ ≤
        ‖toLp 2 ((P * linearDyMat U_Ly ly hly) *ᵥ w - P *ᵥ y)‖ := by
  classical
  set ae := linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly
  set M : Matrix (Fin qSub) (Fin ly) ℝ := P * linearDyMat U_Ly ly hly
  have hcomp : ∀ v : EuclideanSpace ℝ (Fin ly),
      P.toEuclideanLin (ae.dy v) = M.toEuclideanLin v := fun v ↦ by
    change P.toEuclideanLin ((linearDyMat U_Ly ly hly).toEuclideanLin v) = _
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    rfl
  have hPy : P.toEuclideanLin (toLp 2 y) = toLp 2 (P *ᵥ y) := by
    ext i; simp [toEuclideanLin, toLpLin_apply]
  rw [isObsLatentMin_iff]
  constructor
  · intro hz w
    have hw := hz (toLp 2 w)
    rwa [hcomp, hcomp, hPy, norm_toEuclideanLin_sub_toLp, norm_toEuclideanLin_sub_toLp] at hw
  · intro hz w
    have hw := hz w.ofLp
    rwa [hcomp, hcomp, hPy, norm_toEuclideanLin_sub_toLp, norm_toEuclideanLin_sub_toLp]

/-- **Optimality of the closed-form Moore–Penrose solution in `\mathcal{Z}_{\mathcal{Y}}`.**
`toLp 2 (linearLatentZHatY ...)` minimizes `‖P (d_y z_y) - P y‖` over `ℝ^{\ell_y}`. -/
theorem isObsLatentMin_linearLatentZHatY {qSub q n : ℕ}
    (P : Matrix (Fin qSub) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) :
    IsObsLatentMin
      (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
      P.toEuclideanLin
      (P.toEuclideanLin (toLp 2 y))
      (toLp 2 (linearLatentZHatY P U_Ly ly hly y)) := by
  classical
  refine (isObsLatentMin_linear_iff P A L_x L_y U_Lx U_Ly lx ly hlx hly y _).mpr fun w ↦ ?_
  simpa [linearLatentZHatY] using isLeastSquaresSol_mulVec_pinv
    (P * linearDyMat U_Ly ly hly) (P *ᵥ y) w

/-- Any observation-latent minimizer of minimum Euclidean norm in `ℝ^{\ell_y}` equals
`toLp 2 (linearLatentZHatY ...)`. -/
theorem eq_linearLatentZHatY_of_minNorm {qSub q n : ℕ}
    (P : Matrix (Fin qSub) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ)
    {zHat : EuclideanSpace ℝ (Fin ly)}
    (hz_sol : IsObsLatentMin (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
      P.toEuclideanLin (P.toEuclideanLin (toLp 2 y)) zHat)
    (hz_min : ∀ z : EuclideanSpace ℝ (Fin ly),
      IsObsLatentMin (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
        P.toEuclideanLin (P.toEuclideanLin (toLp 2 y)) z → ‖zHat‖ ≤ ‖z‖) :
    zHat = toLp 2 (linearLatentZHatY P U_Ly ly hly y) := by
  classical
  have hiff := isObsLatentMin_linear_iff P A L_x L_y U_Lx U_Ly lx ly hlx hly y
  have heq : zHat.ofLp = linearLatentZHatY P U_Ly ly hly y :=
    pinv_mulVec_eq_of_isLeastSquaresSol_minNorm
      (P * linearDyMat U_Ly ly hly) (P *ᵥ y)
      ((hiff zHat.ofLp).mp (by simpa using hz_sol))
      fun w hw ↦ by simpa using hz_min (toLp 2 w) ((hiff w).mpr hw)
  simpa using congrArg (toLp 2) heq

/-- **Unique minimum-norm characterization in `\mathcal{Z}_{\mathcal{Y}}`.**
There is a unique minimizer `zHat` of `‖P (d_y z_y) - P y‖` having minimum Euclidean norm
in `ℝ^{\ell_y}`, namely `toLp 2 (linearLatentZHatY ...)`. -/
theorem existsUnique_obsLatentMin_linear {qSub q n : ℕ}
    (P : Matrix (Fin qSub) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) :
    ∃! zHat : EuclideanSpace ℝ (Fin ly),
      IsObsLatentMin (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
        P.toEuclideanLin (P.toEuclideanLin (toLp 2 y)) zHat ∧
      (∀ z : EuclideanSpace ℝ (Fin ly),
        IsObsLatentMin (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
          P.toEuclideanLin (P.toEuclideanLin (toLp 2 y)) z → ‖zHat‖ ≤ ‖z‖) := by
  classical
  have hiff := isObsLatentMin_linear_iff P A L_x L_y U_Lx U_Ly lx ly hlx hly y
  obtain ⟨z₀, ⟨hz₀_sol, hz₀_min⟩, hz₀_uniq⟩ :=
    existsUnique_isLeastSquaresSol_mulVec (P * linearDyMat U_Ly ly hly) (P *ᵥ y)
  refine ⟨toLp 2 z₀, ⟨(hiff z₀).mpr hz₀_sol, fun z hz ↦ ?_⟩, fun z ⟨hz_sol, hz_min⟩ ↦ ?_⟩
  · simpa using hz₀_min z.ofLp ((hiff z.ofLp).mp (by simpa using hz))
  · have hzeq : z.ofLp = z₀ := hz₀_uniq z.ofLp
      ⟨(hiff z.ofLp).mp (by simpa using hz_sol),
        fun w hw ↦ by simpa using hz_min (toLp 2 w) ((hiff w).mpr hw)⟩
    simpa using congrArg (toLp 2) hzeq

/-- **Expanded SVD reconstruction formula for `\hat{x}_{z_x}`.**
`\hat{x}_{z_x} =`
`U_{L_x, \ell_x} (P U_{L_y, \ell_y} U_{L_y, \ell_y}^\top A U_{L_x, \ell_x})^\dagger P y`. -/
theorem linearReconXFromZX_eq {qSub q n : ℕ}
    (P : Matrix (Fin qSub) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) :
    (lsiParamRecon (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
      (toLp 2 (linearLatentZHatX P A U_Lx U_Ly lx ly hlx hly y))).ofLp =
    U_Lx.submatrix id (Fin.castLE hlx) *ᵥ
      ((P * (U_Ly.submatrix id (Fin.castLE hly)) *
        (U_Ly.submatrix id (Fin.castLE hly))ᵀ * A *
        (U_Lx.submatrix id (Fin.castLE hlx))).pinv *ᵥ (P *ᵥ y)) := by
  simp only [lsiParamRecon_apply, linearPairedAutoencoder, toLpLin_apply, ofLp_toLp,
    linearDxMat, linearLatentZHatX, linearDyMat, linearMToMat, Matrix.mul_assoc]

/-- **Expanded SVD reconstruction formula for `\hat{x}_{z_y}`.**
`\hat{x}_{z_y} = U_{L_x, \ell_x} \Sigma_{L_x, \ell_x}^2 U_{L_x, \ell_x}^\top A^\top`
`U_{L_y, \ell_y} \Sigma_{L_y, \ell_y}^{-2} (P U_{L_y, \ell_y})^\dagger P y`. -/
theorem linearReconXFromZY_eq {qSub q n : ℕ}
    (P : Matrix (Fin qSub) (Fin q) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (L_x : Matrix (Fin n) (Fin n) ℝ) (L_y : Matrix (Fin q) (Fin q) ℝ)
    (U_Lx : Matrix (Fin n) (Fin n) ℝ) (U_Ly : Matrix (Fin q) (Fin q) ℝ)
    (lx ly : ℕ) (hlx : lx ≤ n) (hly : ly ≤ q) (y : Fin q → ℝ) :
    (lsiObsRecon (linearPairedAutoencoder A L_x L_y U_Lx U_Ly lx ly hlx hly)
      (toLp 2 (linearLatentZHatY P U_Ly ly hly y))).ofLp =
    (U_Lx.submatrix id (Fin.castLE hlx) * (truncSingularValues L_x lx ^ 2) *
      (U_Lx.submatrix id (Fin.castLE hlx))ᵀ * Aᵀ *
      (U_Ly.submatrix id (Fin.castLE hly)) * (truncSingularValues L_y ly ^ 2)⁻¹) *ᵥ
      ((P * U_Ly.submatrix id (Fin.castLE hly)).pinv *ᵥ (P *ᵥ y)) := by
  simp only [lsiObsRecon_apply, linearPairedAutoencoder, toLpLin_apply, ofLp_toLp,
    linearDxMat, linearMFromMat, linearLatentZHatY, linearDyMat, ← Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

end LinearPAIRConstructions

/-! ### 3. Full-Dimension Identity Regime and Solution Separation -/

section FullDimensionRegime

private lemma orthogonal_mul_transpose_self {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ unitaryGroup (Fin n) ℝ) :
    U * Uᵀ = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hU

/-- **Full-dimension parameter-latent LSI identity (`P = I`, `\ell_x = n`, `\ell_y = q`).**
When `P = 1`, `\ell_x = n`, `\ell_y = q`, and `U_{L_x}, U_{L_y}` are orthogonal,
`\hat{x}_{z_x} =`
`U_{L_x} (U_{L_y} U_{L_y}^\top A U_{L_x})^\dagger y =`
`U_{L_x} U_{L_x}^\top A^\dagger U_{L_y} U_{L_y}^\top y = A^\dagger y`. -/
theorem linearReconXFromZX_full {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    (U_Lx : unitaryGroup (Fin n) ℝ) (U_Ly : unitaryGroup (Fin q) ℝ)
    (y : Fin q → ℝ) :
    linearReconXFromZX (1 : Matrix (Fin q) (Fin q) ℝ) A U_Lx.1 U_Ly.1 n q le_rfl le_rfl y =
      U_Lx.1 *ᵥ ((U_Ly.1 * U_Ly.1ᵀ * A * U_Lx.1).pinv *ᵥ y) ∧
    U_Lx.1 *ᵥ ((U_Ly.1 * U_Ly.1ᵀ * A * U_Lx.1).pinv *ᵥ y) =
      (U_Lx.1 * U_Lx.1ᵀ * A.pinv * U_Ly.1 * U_Ly.1ᵀ) *ᵥ y ∧
    (U_Lx.1 * U_Lx.1ᵀ * A.pinv * U_Ly.1 * U_Ly.1ᵀ) *ᵥ y = A.pinv *ᵥ y := by
  classical
  have hUx1 : U_Lx.1 * U_Lx.1ᵀ = 1 := orthogonal_mul_transpose_self U_Lx.2
  have hUy1 : U_Ly.1 * U_Ly.1ᵀ = 1 := orthogonal_mul_transpose_self U_Ly.2
  have hUxH : U_Lx.1 * U_Lx.1ᴴ = 1 := by simpa [conjTranspose_eq_transpose_of_trivial] using hUx1
  have hpinv : (U_Ly.1 * U_Ly.1ᵀ * A * U_Lx.1).pinv = U_Lx.1ᵀ * A.pinv := by
    rw [hUy1, Matrix.one_mul]
    simpa [conjTranspose_eq_transpose_of_trivial] using pinv_mul_of_mul_conjTranspose_eq_one hUxH A
  have h1 :
      linearReconXFromZX (1 : Matrix (Fin q) (Fin q) ℝ) A U_Lx.1 U_Ly.1 n q le_rfl le_rfl y =
      U_Lx.1 *ᵥ ((U_Ly.1 * U_Ly.1ᵀ * A * U_Lx.1).pinv *ᵥ y) := by
    simp [linearReconXFromZX, linearDxMat, linearLatentZHatX, linearDyMat, linearMToMat,
      Matrix.mul_assoc]
  have h3 : (U_Lx.1 * U_Lx.1ᵀ * A.pinv * U_Ly.1 * U_Ly.1ᵀ) *ᵥ y = A.pinv *ᵥ y := by
    rw [hUx1, Matrix.one_mul, Matrix.mul_assoc A.pinv U_Ly.1 U_Ly.1ᵀ, hUy1, Matrix.mul_one]
  have h2 : U_Lx.1 *ᵥ ((U_Ly.1 * U_Ly.1ᵀ * A * U_Lx.1).pinv *ᵥ y) =
      (U_Lx.1 * U_Lx.1ᵀ * A.pinv * U_Ly.1 * U_Ly.1ᵀ) *ᵥ y := by
    rw [h3, hpinv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUx1, Matrix.one_mul]
  exact ⟨h1, h2, h3⟩

/-- **Full-dimension observation-latent LSI identity (`P = I`, `\ell_x = n`, `\ell_y = q`).**
When `P = 1`, `\ell_x = n`, `\ell_y = q`, `L_x` and `L_y` admit full unitary SVDs
`(U_{L_x}, σ_x, V_{L_x})` and `(U_{L_y}, σ_y, V_{L_y})` with `\Gamma_x = L_x L_x^\top` and
`\Gamma_y = L_y L_y^\top` positive definite,
`\hat{x}_{z_y} =`
`U_{L_x} \Sigma_{L_x}^2 U_{L_x}^\top A^\top U_{L_y} \Sigma_{L_y}^{-2} U_{L_y}^\top y =`
`\Gamma_x A^\top \Gamma_y^{-1} y`. -/
theorem linearReconXFromZY_full {q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ)
    {L_x : Matrix (Fin n) (Fin n) ℝ} {U_Lx : unitaryGroup (Fin n) ℝ}
    {σ_x : Fin (min n n) → ℝ} {V_Lx : unitaryGroup (Fin n) ℝ}
    {L_y : Matrix (Fin q) (Fin q) ℝ} {U_Ly : unitaryGroup (Fin q) ℝ}
    {σ_y : Fin (min q q) → ℝ} {V_Ly : unitaryGroup (Fin q) ℝ}
    (hLx : IsUnitaryFullSVD L_x U_Lx σ_x V_Lx)
    (hLy : IsUnitaryFullSVD L_y U_Ly σ_y V_Ly)
    (hPDy : (L_y * L_yᵀ).PosDef)
    {Γ_x : Matrix (Fin n) (Fin n) ℝ} {Γ_y : Matrix (Fin q) (Fin q) ℝ}
    (hΓx : Γ_x = L_x * L_xᵀ) (hΓy : Γ_y = L_y * L_yᵀ)
    (y : Fin q → ℝ) :
    linearReconXFromZY (1 : Matrix (Fin q) (Fin q) ℝ) A L_x L_y U_Lx.1 U_Ly.1 n q le_rfl le_rfl
        y =
      (U_Lx.1 * (truncSingularValues L_x n ^ 2) * U_Lx.1ᵀ * Aᵀ * U_Ly.1 *
        (truncSingularValues L_y q ^ 2)⁻¹ * U_Ly.1ᵀ) *ᵥ y ∧
    (U_Lx.1 * (truncSingularValues L_x n ^ 2) * U_Lx.1ᵀ * Aᵀ * U_Ly.1 *
      (truncSingularValues L_y q ^ 2)⁻¹ * U_Ly.1ᵀ) *ᵥ y =
      (Γ_x * Aᵀ * Γ_y⁻¹) *ᵥ y := by
  classical
  have hUyPinv : U_Ly.1.pinv = U_Ly.1ᵀ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using pinv_of_mem_unitaryGroup U_Ly.2
  have h1 :
      linearReconXFromZY (1 : Matrix (Fin q) (Fin q) ℝ) A L_x L_y U_Lx.1 U_Ly.1 n q le_rfl le_rfl
        y =
      (U_Lx.1 * (truncSingularValues L_x n ^ 2) * U_Lx.1ᵀ * Aᵀ * U_Ly.1 *
        (truncSingularValues L_y q ^ 2)⁻¹ * U_Ly.1ᵀ) *ᵥ y := by
    simp [linearReconXFromZY, linearDxMat, linearMFromMat, linearLatentZHatY, linearDyMat,
      hUyPinv, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hσx_eq := singularValues_eq_of_isUnitaryFullSVD hLx
  have hGramX : U_Lx.1 * (truncSingularValues L_x n ^ 2) * U_Lx.1ᵀ = Γ_x := by
    have hmul := mul_conjTranspose_mul_eq_of_isUnitaryFullSVD hLx
    have hUx : U_Lx.1 * U_Lx.1ᵀ = 1 := orthogonal_mul_transpose_self U_Lx.2
    have hSS :
        rectDiagMatrix σ_x * (rectDiagMatrix σ_x)ᴴ =
          truncSingularValues L_x n ^ 2 := by
      rw [rectDiagMatrix_mul_conjTranspose, sq, truncSingularValues_def, diagonal_mul_diagonal]
      congr 1; funext i
      simp only [min_self, i.2, ↓reduceDIte, star_trivial, ← sq, hσx_eq ⟨i, by simp⟩,
        RCLike.ofReal_real_eq_id, id_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hmul
    rw [hSS, conjTranspose_eq_transpose_of_trivial] at hmul
    rw [hΓx]
    calc U_Lx.1 * (truncSingularValues L_x n ^ 2) * U_Lx.1ᵀ
        = ((L_x * L_xᵀ) * U_Lx.1) * U_Lx.1ᵀ := by rw [← hmul]
      _ = L_x * L_xᵀ := by rw [Matrix.mul_assoc, hUx, Matrix.mul_one]
  have hPDyH : (L_y * L_yᴴ).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hPDy
  have hInvY : U_Ly.1 * (truncSingularValues L_y q ^ 2)⁻¹ * U_Ly.1ᵀ = Γ_y⁻¹ := by
    have hinv := IsUnitaryFullSVD.inv_mul_conjTranspose_eq hLy hPDyH
    simp only [conjTranspose_eq_transpose_of_trivial] at hinv
    rw [hΓy, hinv]
    congr 2
    exact IsUnitaryFullSVD.inv_truncSingularValues_sq hLy hPDyH le_rfl
  have h2 : (U_Lx.1 * (truncSingularValues L_x n ^ 2) * U_Lx.1ᵀ * Aᵀ * U_Ly.1 *
      (truncSingularValues L_y q ^ 2)⁻¹ * U_Ly.1ᵀ) *ᵥ y = (Γ_x * Aᵀ * Γ_y⁻¹) *ᵥ y := by
    have hassoc :
        U_Lx.1 * (truncSingularValues L_x n ^ 2) * U_Lx.1ᵀ * Aᵀ * U_Ly.1 *
          (truncSingularValues L_y q ^ 2)⁻¹ * U_Ly.1ᵀ =
        (U_Lx.1 * (truncSingularValues L_x n ^ 2) * U_Lx.1ᵀ) * Aᵀ *
          (U_Ly.1 * (truncSingularValues L_y q ^ 2)⁻¹ * U_Ly.1ᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hGramX, hInvY]
  exact ⟨h1, h2⟩

/-- **Separation between `\mathcal{Z}_{\mathcal{X}}` and `\mathcal{Z}_{\mathcal{Y}}` solutions.**
Constructs explicit `2 × 2` invertible `A` and symmetric positive definite second-moment matrices
`Γ_x = I_2`, `Γ_ε = diag(3, 5)`, `Γ_y = A Γ_x Aᵀ + Γ_ε = diag(4, 9)` where
`\hat{x}_{z_x} = A^\dagger y = (1, 1/2)^\top` differs from
`\hat{x}_{z_y} = \Gamma_x A^\top \Gamma_y^{-1} y = (1/4, 2/9)^\top`. -/
theorem exists_linearReconXFromZX_ne_linearReconXFromZY :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (L_x : Matrix (Fin 2) (Fin 2) ℝ) (U_Lx : unitaryGroup (Fin 2) ℝ)
      (σ_x : Fin (min 2 2) → ℝ) (V_Lx : unitaryGroup (Fin 2) ℝ)
      (L_y : Matrix (Fin 2) (Fin 2) ℝ) (U_Ly : unitaryGroup (Fin 2) ℝ)
      (σ_y : Fin (min 2 2) → ℝ) (V_Ly : unitaryGroup (Fin 2) ℝ)
      (Γ_x Γ_ε Γ_y : Matrix (Fin 2) (Fin 2) ℝ)
      (y : Fin 2 → ℝ),
      IsUnitaryFullSVD L_x U_Lx σ_x V_Lx ∧ IsUnitaryFullSVD L_y U_Ly σ_y V_Ly ∧
      Γ_x.PosDef ∧ Γ_ε.PosDef ∧ Γ_y.PosDef ∧
      Γ_x = L_x * L_xᵀ ∧ Γ_y = L_y * L_yᵀ ∧
      Γ_y = A * Γ_x * Aᵀ + Γ_ε ∧
      linearReconXFromZX (1 : Matrix (Fin 2) (Fin 2) ℝ) A U_Lx.1 U_Ly.1 2 2 le_rfl le_rfl y ≠
        linearReconXFromZY
          (1 : Matrix (Fin 2) (Fin 2) ℝ) A L_x L_y U_Lx.1 U_Ly.1 2 2 le_rfl le_rfl y := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let L_x : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L_y : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
  let Γ_x : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Γ_ε : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 5]
  let Γ_y : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 9]
  let y : Fin 2 → ℝ := ![1, 1]
  obtain ⟨U_Lx, V_Lx, σ_x, hLx, _⟩ := exists_unitary_full_svd L_x
  obtain ⟨U_Ly, V_Ly, σ_y, hLy, _⟩ := exists_unitary_full_svd L_y
  have hΓx : Γ_x = L_x * L_xᵀ := by simp [Γ_x, L_x]
  have hΓy : Γ_y = L_y * L_yᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ_y, L_y, Matrix.mul_apply] <;> norm_num
  have hCov : Γ_y = A * Γ_x * Aᵀ + Γ_ε := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Γ_y, A, Γ_x, Γ_ε] <;> norm_num
  have hPDx : Γ_x.PosDef := Matrix.PosDef.one
  have hPDε : Γ_ε.PosDef := by
    rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hPDy : Γ_y.PosDef := by
    rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hPDLy : (L_y * L_yᵀ).PosDef := hΓy ▸ hPDy
  have hzx := linearReconXFromZX_full A U_Lx U_Ly y
  have hzy := linearReconXFromZY_full A hLx hLy hPDLy hΓx hΓy y
  have hApinv : A.pinv = diagonal ![1, 2⁻¹] := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hΓyinv : Γ_y⁻¹ = diagonal ![4⁻¹, 9⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Γ_y, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨A, L_x, U_Lx, σ_x, V_Lx, L_y, U_Ly, σ_y, V_Ly, Γ_x, Γ_ε, Γ_y, y,
    hLx, hLy, hPDx, hPDε, hPDy, hΓx, hΓy, hCov, fun heq ↦ ?_⟩
  have hEqVal : A.pinv *ᵥ y = (Γ_x * Aᵀ * Γ_y⁻¹) *ᵥ y := by
    rw [← hzx.2.2, ← hzx.2.1, ← hzx.1, heq, hzy.1, hzy.2]
  have h0 := congrFun hEqVal 0
  rw [hApinv, hΓyinv] at h0
  simp [A, Γ_x, y, mulVec, dotProduct, Fin.sum_univ_two] at h0

end FullDimensionRegime

end Papers.arxiv_2601_11397
