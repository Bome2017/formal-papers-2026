module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13243.CoordinatePartition
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Proposal Families for Coordinate-Partition Sampling (Examples 1–2)

Formalizes the concrete proposal families on the independent coordinates `\Theta_{\mathcal{I}}`:
the uniform box proposal `boxUniformDensity` (Example 1) and the regularized local Gaussian
proposal `localGaussianDensity` with covariance `\underline{\Sigma} = \varepsilon_1
G(\boldsymbol{\theta}')^{-1} + \varepsilon_2 I` (Example 2), together with their normalization
and explicit coordinate-partition manifold densities `q_c(\boldsymbol{\theta})`. For the local
Gaussian proposal, positive-definiteness of the independent-coordinate Gram matrix
`G(\boldsymbol{\theta}')` is assumed explicitly in `localGaussianCov_posDef`.

## Main declarations
- `Papers.arxiv_2607_13243.coordBox`, `Papers.arxiv_2607_13243.boxUniformDensity`,
  `Papers.arxiv_2607_13243.lintegral_boxUniformDensity_eq_one`,
  `Papers.arxiv_2607_13243.boxUniform_coordPartitionDensity_eq`: hyper-rectangle uniform proposal
  (Example 1).
- `Papers.arxiv_2607_13243.indepGramMatrix`, `Papers.arxiv_2607_13243.localGaussianCov`,
  `Papers.arxiv_2607_13243.localGaussianDensity`,
  `Papers.arxiv_2607_13243.isProbabilityMeasure_localGaussian`,
  `Papers.arxiv_2607_13243.localGaussian_coordPartitionDensity_eq`: regularized local Gaussian
  proposal (Example 2).

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 3.2.2, Examples 1–2 (L2070–2184).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function
open scoped ENNReal Topology ContDiff Matrix

namespace Papers.arxiv_2607_13243

/-! ### Uniform Box and Local Gaussian Proposal Families (Examples 1–2) -/

section ProposalExamples

/-- Coordinate hyper-rectangle `\Theta_{\mathcal{I}} = \prod_j [a_j, b_j]` (Example 1). -/
def coordBox {m : ℕ} (a b : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ j : Fin m, x j ∈ Icc (a j) (b j)}

theorem coordBox_def {m : ℕ} (a b : Fin m → ℝ) :
    coordBox a b = {x | ∀ j : Fin m, x j ∈ Icc (a j) (b j)} := (rfl)

@[simp, grind =]
theorem mem_coordBox_iff {m : ℕ} (a b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ coordBox a b ↔ ∀ j : Fin m, x j ∈ Icc (a j) (b j) := Iff.rfl

theorem measurableSet_coordBox {m : ℕ} (a b : Fin m → ℝ) : MeasurableSet (coordBox a b) := by
  have heq : coordBox a b =
      ⋂ j : Fin m, (fun x : EuclideanSpace ℝ (Fin m) ↦ x j) ⁻¹' Icc (a j) (b j) := by
    ext x; simp [coordBox]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj j).continuous.measurable

/-- Lebesgue measure of `\Theta_{\mathcal{I}} = \prod_j [a_j, b_j]`. -/
theorem volume_coordBox_eq {m : ℕ} (a b : Fin m → ℝ) :
    volume (coordBox a b) = ∏ j : Fin m, ENNReal.ofReal (b j - a j) := by
  have hvol : (volume : Measure (Fin m → ℝ)).map (MeasurableEquiv.toLp 2 (Fin m → ℝ)) = volume :=
    (PiLp.volume_preserving_toLp (Fin m)).map_eq
  have hpre : (MeasurableEquiv.toLp 2 (Fin m → ℝ)) ⁻¹' coordBox a b = Icc a b := by
    ext x; simp [coordBox, Pi.le_def, forall_and]
  rw [← hvol, MeasurableEquiv.map_apply, hpre, Real.volume_Icc_pi]

/-- Uniform proposal density
`g_c(x) = |\Theta_{\mathcal{I}}|^{-1} \mathbf{1}_{\Theta_{\mathcal{I}}}(x)` (Example 1). -/
def boxUniformDensity {m q : ℕ} (a b : Fin m → ℝ) (_ : EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (coordBox a b).indicator (fun _ ↦ (∏ j : Fin m, (b j - a j))⁻¹) x

theorem boxUniformDensity_def {m q : ℕ} (a b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin m)) :
    boxUniformDensity a b c x =
      (coordBox a b).indicator (fun _ ↦ (∏ j : Fin m, (b j - a j))⁻¹) x := (rfl)

@[simp, grind =]
theorem boxUniformDensity_apply {m q : ℕ} (a b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin m)) :
    boxUniformDensity a b c x =
      (coordBox a b).indicator (fun _ ↦ (∏ j : Fin m, (b j - a j))⁻¹) x := (rfl)

theorem measurable_boxUniformDensity {m q : ℕ} (a b : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin q)) :
    Measurable (boxUniformDensity a b c) :=
  measurable_const.indicator (measurableSet_coordBox a b)

theorem boxUniformDensity_nonneg {m q : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j ≤ b j)
    (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ boxUniformDensity a b c x :=
  Set.indicator_nonneg
    (fun _ _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hab j))) _

theorem lintegral_boxUniformDensity_eq_one {m q : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j < b j)
    (c : EuclideanSpace ℝ (Fin q)) :
    ∫⁻ x, ENNReal.ofReal (boxUniformDensity a b c x) = 1 := by
  have heq : (fun x ↦ ENNReal.ofReal (boxUniformDensity a b c x)) =
      (coordBox a b).indicator (fun _ ↦ ENNReal.ofReal (∏ j : Fin m, (b j - a j))⁻¹) := by
    ext x; by_cases hx : x ∈ coordBox a b <;> simp [boxUniformDensity, hx]
  have hprod_pos : 0 < ∏ j : Fin m, (b j - a j) :=
    Finset.prod_pos fun j _ ↦ sub_pos.mpr (hab j)
  have hvol : volume (coordBox a b) = ENNReal.ofReal (∏ j : Fin m, (b j - a j)) := by
    rw [volume_coordBox_eq]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj,
        ENNReal.ofReal_mul (sub_pos.mpr (hab j)).le, ih]
  rw [heq, lintegral_indicator_const (measurableSet_coordBox a b), hvol,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hprod_pos.le), inv_mul_cancel₀ hprod_pos.ne',
    ENNReal.ofReal_one]

/-- Explicit manifold density formula for Example 1 (`boxUniformDensity`). -/
theorem boxUniform_coordPartitionDensity_eq {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    {a b : Fin (d - q) → ℝ} (c : EuclideanSpace ℝ (Fin q)) {θ : EuclideanSpace ℝ (Fin d)}
    (hmem : ((partitionEquiv hq σ).symm θ).1 ∈ coordBox a b) :
    coordPartitionDensity hq σ ξ Θ (boxUniformDensity a b) c θ =
      ((∏ j : Fin (d - q), (b j - a j))⁻¹ /
          (rootCount hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1 : ℝ)) *
        |(depJacMatrix hq σ (levelSetPoly ξ c) θ).det| / coareaJacobian (levelSetPoly ξ c) θ := by
  rw [coordPartitionDensity_apply, boxUniformDensity_apply, Set.indicator_of_mem hmem]

/-- Independent-coordinate Gram matrix `G(θ') = (D_I F_c(θ'))ᵀ (D_I F_c(θ'))` (Example 2). -/
def indepGramMatrix {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d - q)) (Fin (d - q)) ℝ :=
  (indepJacMatrix hq σ F θ')ᵀ * indepJacMatrix hq σ F θ'

theorem indepGramMatrix_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d)) :
    indepGramMatrix hq σ F θ' = (indepJacMatrix hq σ F θ')ᵀ * indepJacMatrix hq σ F θ' := (rfl)

theorem indepGramMatrix_posSemidef {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d)) :
    (indepGramMatrix hq σ F θ').PosSemidef := by
  simpa [indepGramMatrix_def] using
    Matrix.posSemidef_conjTranspose_mul_self (indepJacMatrix hq σ F θ')

theorem indepGramMatrix_posDef_of_injective {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d))
    (hinj : Injective (indepJacMatrix hq σ F θ').mulVec) :
    (indepGramMatrix hq σ F θ').PosDef := by
  simpa [indepGramMatrix_def] using
    Matrix.PosDef.conjTranspose_mul_self (indepJacMatrix hq σ F θ') hinj

/-- Regularized local Gaussian proposal covariance `\underline{\Sigma} = \varepsilon_1
G(\theta')^{-1} + \varepsilon_2 I` (Example 2). -/
def localGaussianCov {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d))
    (ε₁ ε₂ : ℝ) : Matrix (Fin (d - q)) (Fin (d - q)) ℝ :=
  ε₁ • (indepGramMatrix hq σ F θ')⁻¹ + ε₂ • (1 : Matrix (Fin (d - q)) (Fin (d - q)) ℝ)

theorem localGaussianCov_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d))
    (ε₁ ε₂ : ℝ) :
    localGaussianCov hq σ F θ' ε₁ ε₂ =
      ε₁ • (indepGramMatrix hq σ F θ')⁻¹ + ε₂ • (1 : Matrix (Fin (d - q)) (Fin (d - q)) ℝ) :=
  (rfl)

theorem localGaussianCov_posDef {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 < ε₂) (hG : (indepGramMatrix hq σ F θ').PosDef) :
    (localGaussianCov hq σ F θ' ε₁ ε₂).PosDef :=
  Matrix.PosDef.posSemidef_add (hG.posSemidef.inv.smul hε₁) (Matrix.PosDef.one.smul hε₂)

/-- Local Gaussian proposal density centered at `\boldsymbol{\theta}_{\mathcal{I}}'` with
covariance `\underline{\Sigma}` (Example 2). -/
def localGaussianDensity {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d))
    (ε₁ ε₂ : ℝ) (_ : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin (d - q))) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal ((partitionEquiv hq σ).symm θ').1
    (localGaussianCov hq σ F θ' ε₁ ε₂) x

theorem localGaussianDensity_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d))
    (ε₁ ε₂ : ℝ) (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin (d - q))) :
    localGaussianDensity hq σ F θ' ε₁ ε₂ c x =
      TauCeti.Probability.multivariateGaussianPDFReal ((partitionEquiv hq σ).symm θ').1
        (localGaussianCov hq σ F θ' ε₁ ε₂) x := (rfl)

@[simp, grind =]
theorem localGaussianDensity_apply {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d))
    (ε₁ ε₂ : ℝ) (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin (d - q))) :
    localGaussianDensity hq σ F θ' ε₁ ε₂ c x =
      TauCeti.Probability.multivariateGaussianPDFReal ((partitionEquiv hq σ).symm θ').1
        (localGaussianCov hq σ F θ' ε₁ ε₂) x := (rfl)

theorem localGaussianDensity_pos {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 < ε₂) (hG : (indepGramMatrix hq σ F θ').PosDef)
    (c : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin (d - q))) :
    0 < localGaussianDensity hq σ F θ' ε₁ ε₂ c x :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (localGaussianCov_posDef hq σ F θ' hε₁ hε₂ hG).det_pos _ _

theorem isProbabilityMeasure_localGaussian {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ' : EuclideanSpace ℝ (Fin d))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 < ε₂) (hG : (indepGramMatrix hq σ F θ').PosDef)
    (c : EuclideanSpace ℝ (Fin q)) :
    IsProbabilityMeasure (volume.withDensity fun x ↦
      ENNReal.ofReal (localGaussianDensity hq σ F θ' ε₁ ε₂ c x)) ∧
      ∫⁻ x, ENNReal.ofReal (localGaussianDensity hq σ F θ' ε₁ ε₂ c x) = 1 := by
  have hS := localGaussianCov_posDef hq σ F θ' hε₁ hε₂ hG
  have hwith : (volume.withDensity fun x ↦
        ENNReal.ofReal (localGaussianDensity hq σ F θ' ε₁ ε₂ c x)) =
      ProbabilityTheory.multivariateGaussian ((partitionEquiv hq σ).symm θ').1
        (localGaussianCov hq σ F θ' ε₁ ε₂) := by
    simpa only [localGaussianDensity_apply, TauCeti.Probability.multivariateGaussianPDF_def] using
      (TauCeti.Probability.multivariateGaussian_eq_withDensity hS _).symm
  have hprob : IsProbabilityMeasure (volume.withDensity fun x ↦
      ENNReal.ofReal (localGaussianDensity hq σ F θ' ε₁ ε₂ c x)) := by
    rw [hwith]; infer_instance
  refine ⟨hprob, ?_⟩
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
  exact hprob.measure_univ

/-- Explicit manifold density formula for Example 2 (`localGaussianDensity`). -/
theorem localGaussian_coordPartitionDensity_eq {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (θ' : EuclideanSpace ℝ (Fin d)) (ε₁ ε₂ : ℝ) (c : EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) :
    coordPartitionDensity hq σ ξ Θ (localGaussianDensity hq σ (levelSetPoly ξ c) θ' ε₁ ε₂) c θ =
      (TauCeti.Probability.multivariateGaussianPDFReal ((partitionEquiv hq σ).symm θ').1
          (localGaussianCov hq σ (levelSetPoly ξ c) θ' ε₁ ε₂) ((partitionEquiv hq σ).symm θ).1 /
          (rootCount hq σ (levelSetPoly ξ c) Θ ((partitionEquiv hq σ).symm θ).1 : ℝ)) *
        |(depJacMatrix hq σ (levelSetPoly ξ c) θ).det| / coareaJacobian (levelSetPoly ξ c) θ :=
  by rw [coordPartitionDensity_apply, localGaussianDensity_apply]

end ProposalExamples

end Papers.arxiv_2607_13243
