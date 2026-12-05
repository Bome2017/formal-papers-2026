module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximillian Newman, "Rigidity of infinite
   exchangeable sequences with Gaussian marginals", arXiv:2606.18654,
   https://arxiv.org/abs/2606.18654. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_18654/README.md.
-/

public import PaperLib.Probability.Distributions.InfinitelyDivisible.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.DeFinetti.Theorem

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.DeFinetti.Representation
import TauCeti.Probability.Exchangeability.ConditionallyIID.Construct
import TauCeti.Probability.Exchangeability.ConditionallyIID.Implications
import TauCeti.Probability.Exchangeability.ConditionallyIID.Map
import TauCeti.Probability.Exchangeability.L2.Covariance
import TauCeti.Probability.Exchangeability.PathSpace.Law.Bridge

/-!
# Equicorrelation Covariance, Gaussian de Finetti Representation, and Two-Point Conjecture

This module develops the foundational definitions, Gaussian directing-measure representation,
open two-point conjecture, boundary correlation cases, and canonical correlated Gaussian process
witness for Maximillian Newman's *Rigidity of infinite exchangeable sequences with Gaussian
marginals* (`arXiv:2606.18654`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_18654.equicorrMatrix`,
  `Papers.arxiv_2606_18654.equicorrMatrix_def`,
  `Papers.arxiv_2606_18654.equicorrMatrix_apply`,
  `Papers.arxiv_2606_18654.equicorrMatrix_apply_self`,
  `Papers.arxiv_2606_18654.equicorrMatrix_apply_of_ne`,
  `Papers.arxiv_2606_18654.isSymm_equicorrMatrix`,
  `Papers.arxiv_2606_18654.submatrix_equicorrMatrix`,
  `Papers.arxiv_2606_18654.dotProduct_mulVec_equicorrMatrix`,
  `Papers.arxiv_2606_18654.dotProduct_mulVec_equicorrMatrix_eq_add_upper`,
  `Papers.arxiv_2606_18654.posSemidef_equicorrMatrix`: the $r \times r$ equicorrelation matrix
  $\Sigma^{(r)}$ with unit diagonal and off-diagonal correlation $\rho$, its quadratic-form
  identities, and positive semidefiniteness for $\rho \in [0, 1]$.
* `Papers.arxiv_2606_18654.HasEquicorrGaussianLaw`,
  `Papers.arxiv_2606_18654.hasEquicorrGaussianLaw_def`,
  `Papers.arxiv_2606_18654.hasEquicorrGaussianLaw_iff`,
  `Papers.arxiv_2606_18654.HasEquicorrGaussianLaw.comp_injective`,
  `Papers.arxiv_2606_18654.HasEquicorrGaussianLaw.hasLaw_coord`,
  `Papers.arxiv_2606_18654.HasEquicorrGaussianLaw.posSemidef`,
  `Papers.arxiv_2606_18654.hasEquicorrGaussianLaw_iff_hasLaw_multivariateGaussian`,
  `Papers.arxiv_2606_18654.HasEquicorrGaussianLaw.le_one_of_two_le`,
  `Papers.arxiv_2606_18654.HasEquicorrGaussianLaw.hasLaw_sub`,
  `Papers.arxiv_2606_18654.HasEquicorrGaussianLaw.integrable_exp_sum`,
  `Papers.arxiv_2606_18654.HasEquicorrGaussianLaw.mgf_sum`,
  `Papers.arxiv_2606_18654.mem_Icc_of_exchangeable_of_hasEquicorrGaussianLaw`: centered
  multivariate Gaussian tuples with covariance $\Sigma^{(r)}$, equivalence with
  `multivariateGaussian`, joint moment-generating function formula, and automatic $\rho \in [0, 1]$
  bounds for infinite exchangeable sequences.
* `Papers.arxiv_2606_18654.measurable_probabilityMeasure_lintegral`,
  `Papers.arxiv_2606_18654.measurable_probabilityMeasure_charFun`,
  `Papers.arxiv_2606_18654.conditionallyIIDWith_lintegral_prod`,
  `Papers.arxiv_2606_18654.conditionallyIIDWith_lintegral_single`,
  `Papers.arxiv_2606_18654.conditionallyIIDWith_charFun_sum`,
  `Papers.arxiv_2606_18654.dirac_conv_gaussianReal`,
  `Papers.arxiv_2606_18654.dirac_conv_gaussianReal_zero`,
  `Papers.arxiv_2606_18654.isGaussianProcess_of_directing_eq_dirac_conv_gaussian`,
  `Papers.arxiv_2606_18654.isGaussianProcess_of_directing_eq_gaussianReal`,
  `Papers.arxiv_2606_18654.hasEquicorrGaussianLaw_of_directing_eq_gaussianReal`: conditional
  product integration against a de Finetti directing measure and the reverse Aldous Gaussian
  directing-measure representation $\eta = \delta_M * \mu$.
* `Papers.arxiv_2606_18654.TwoPointExchangeableGaussianConjecture`,
  `Papers.arxiv_2606_18654.twoPointExchangeableGaussianConjecture_def`,
  `Papers.arxiv_2606_18654.twoPointExchangeableGaussianConjecture_iff`,
  `Papers.arxiv_2606_18654.IsGaussianProcess.of_twoPointExchangeableGaussianConjecture`,
  `Papers.arxiv_2606_18654.isGaussianProcess_of_twoPoint_gaussian_zero`,
  `Papers.arxiv_2606_18654.isGaussianProcess_of_twoPoint_gaussian_one`: the open two-point
  conjecture, universe-polymorphic transfer via path laws, and unconditional proofs at the
  boundary correlations $\rho = 0$ and $\rho = 1$.
* `Papers.arxiv_2606_18654.CorrelatedSample`,
  `Papers.arxiv_2606_18654.correlatedMeasure`,
  `Papers.arxiv_2606_18654.correlatedProcess`,
  `Papers.arxiv_2606_18654.correlatedDirecting`,
  `Papers.arxiv_2606_18654.conditionallyIIDWith_correlatedProcess`,
  `Papers.arxiv_2606_18654.exchangeable_correlatedProcess`,
  `Papers.arxiv_2606_18654.isInfinitelyDivisible_correlatedDirecting`,
  `Papers.arxiv_2606_18654.isGaussianProcess_correlatedProcess`,
  `Papers.arxiv_2606_18654.hasEquicorrGaussianLaw_correlatedProcess`,
  `Papers.arxiv_2606_18654.correlatedProcess_nondegenerate_half`: canonical correlated Gaussian
  exchangeable process construction and non-degeneracy witness at $\rho = 1 / 2$.

## Source correspondence

* Section 1, covariance matrix $\Sigma^{(r)}$ (`main.tex`, lines 124–131):
  `equicorrMatrix`, `HasEquicorrGaussianLaw`,
  `hasEquicorrGaussianLaw_iff_hasLaw_multivariateGaussian`,
  `mem_Icc_of_exchangeable_of_hasEquicorrGaussianLaw`.
* Section 1, Equation `\eqref{E: representation_result}` (`main.tex`, lines 107–111) and Section 2,
  Equation `\eqref{E: tilt_moment_3}` (`main.tex`, lines 304–306):
  `HasEquicorrGaussianLaw.mgf_sum`, `conditionallyIIDWith_lintegral_prod`,
  `conditionallyIIDWith_charFun_sum`, `isGaussianProcess_of_directing_eq_dirac_conv_gaussian`,
  `isGaussianProcess_of_directing_eq_gaussianReal`.
* Section 1, Conjecture 1.2 (, `main.tex`, lines 134–136):
  `TwoPointExchangeableGaussianConjecture`,
  `IsGaussianProcess.of_twoPointExchangeableGaussianConjecture`,
  `isGaussianProcess_of_twoPoint_gaussian_zero`,
  `isGaussianProcess_of_twoPoint_gaussian_one`.

## Formalization Notes

None.
-/

public section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open PaperLib.ProbabilityTheory TauCeti TauCeti.Probability WithLp
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2606_18654

/-! ### 1. Equicorrelation covariance matrix -/

section EquicorrMatrix

/-- The $r \times r$ equicorrelation covariance matrix with diagonal entries equal to $1$ and
off-diagonal entries equal to $\rho$. -/
def equicorrMatrix (r : ℕ) (ρ : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Definitional unfolding of `equicorrMatrix`. -/
theorem equicorrMatrix_def (r : ℕ) (ρ : ℝ) :
    equicorrMatrix r ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by
  rfl

@[simp, grind =]
theorem equicorrMatrix_apply (r : ℕ) (ρ : ℝ) (i j : Fin r) :
    equicorrMatrix r ρ i j = if i = j then 1 else ρ := by
  rfl

/-- Every diagonal entry of `equicorrMatrix r ρ` is $1$. -/
theorem equicorrMatrix_apply_self (r : ℕ) (ρ : ℝ) (i : Fin r) :
    equicorrMatrix r ρ i i = 1 := by
  simp

/-- Every off-diagonal entry of `equicorrMatrix r ρ` is $\rho$. -/
theorem equicorrMatrix_apply_of_ne {r : ℕ} (ρ : ℝ) {i j : Fin r} (hij : i ≠ j) :
    equicorrMatrix r ρ i j = ρ := by
  simp [hij]

/-- The equicorrelation matrix `equicorrMatrix r ρ` is symmetric. -/
theorem isSymm_equicorrMatrix (r : ℕ) (ρ : ℝ) : (equicorrMatrix r ρ).IsSymm := by
  ext i j
  by_cases h : i = j <;> simp [h, eq_comm]

private theorem isHermitian_equicorrMatrix (r : ℕ) (ρ : ℝ) :
    (equicorrMatrix r ρ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_equicorrMatrix r ρ

/-- Extracting a principal submatrix of `equicorrMatrix r ρ` along an injection `f : Fin m → Fin r`
yields `equicorrMatrix m ρ`. -/
theorem submatrix_equicorrMatrix {m r : ℕ} (ρ : ℝ) {f : Fin m → Fin r}
    (hf : Function.Injective f) :
    (equicorrMatrix r ρ).submatrix f f = equicorrMatrix m ρ := by
  ext i j
  simp [hf.eq_iff]

private theorem quad_diag_add_const {m : ℕ} (v₀ v₁ : ℝ) (x : Fin m → ℝ) :
    dotProduct x
        ((Matrix.of fun i j : Fin m ↦ (if i = j then v₀ else 0) + v₁) *ᵥ x) =
      v₀ * (∑ i : Fin m, x i ^ 2) + v₁ * (∑ i : Fin m, x i) ^ 2 := by
  have hentry : ∀ i j : Fin m,
      x i * (((if i = j then v₀ else 0) + v₁) * x j) =
        (if i = j then v₀ * x i ^ 2 else 0) + v₁ * (x i * x j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]; ring
  calc
    dotProduct x ((Matrix.of fun i j : Fin m ↦ (if i = j then v₀ else 0) + v₁) *ᵥ x)
        = ∑ i : Fin m, ((∑ j : Fin m, if i = j then v₀ * x i ^ 2 else 0) +
            ∑ j : Fin m, v₁ * (x i * x j)) := by
          simp only [dotProduct, mulVec, Finset.mul_sum, of_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ hentry i j
    _ = v₀ * (∑ i : Fin m, x i ^ 2) + v₁ * (∑ i : Fin m, x i) ^ 2 := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp
          · simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul, sq]

/-- Decomposition of the quadratic form $x^\top \Sigma^{(r)} x$ into $(1 - \rho) \sum_i x_i^2$
plus $\rho (\sum_i x_i)^2$. -/
theorem dotProduct_mulVec_equicorrMatrix (r : ℕ) (ρ : ℝ) (x : Fin r → ℝ) :
    dotProduct x (equicorrMatrix r ρ *ᵥ x) =
      (1 - ρ) * (∑ i, x i ^ 2) + ρ * (∑ i, x i) ^ 2 := by
  have hmat : equicorrMatrix r ρ =
      Matrix.of fun i j : Fin r ↦ (if i = j then 1 - ρ else 0) + ρ := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hmat, quad_diag_add_const]

private theorem sq_sum_eq_sum_sq_add_two_mul_upper (r : ℕ) (x : Fin r → ℝ) :
    (∑ i : Fin r, x i) ^ 2 =
      (∑ i : Fin r, x i ^ 2) +
        2 * ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), x i * x j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, add_sq, ih]
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (r + 1) ↦ x i ^ 2)]
    rw [Fin.sum_univ_castSucc
      (f := fun i : Fin (r + 1) ↦ ∑ j ∈ Finset.univ.filter (i < ·), x i * x j)]
    have hlast : (Finset.univ.filter (Fin.last r < ·) : Finset (Fin (r + 1))) = ∅ := by
      ext j
      simp [Fin.le_last]
    have hsplit : ∀ i : Fin r,
        ∑ j ∈ Finset.univ.filter (i.castSucc < ·), x i.castSucc * x j =
          (∑ j ∈ Finset.univ.filter (i < ·), x i.castSucc * x j.castSucc) +
            x i.castSucc * x (Fin.last r) := by
      intro i
      have hset : (Finset.univ.filter (i.castSucc < ·) : Finset (Fin (r + 1))) =
          insert (Fin.last r)
            ((Finset.univ.filter (i < ·)).map
              ⟨Fin.castSucc, Fin.castSucc_injective r⟩) := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.castSucc_lt_last]
        · intro k
          simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]
      rw [hset, Finset.sum_insert]
      · rw [Finset.sum_map]
        dsimp
        ring
      · simp [Fin.castSucc_ne_last]
    simp_rw [hlast, Finset.sum_empty, add_zero, hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring

/-- Upper-triangular expansion of the quadratic form $x^\top \Sigma^{(r)} x$. -/
theorem dotProduct_mulVec_equicorrMatrix_eq_add_upper (r : ℕ) (ρ : ℝ) (x : Fin r → ℝ) :
    dotProduct x (equicorrMatrix r ρ *ᵥ x) =
      (∑ i, x i ^ 2) + 2 * ρ * ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), x i * x j := by
  rw [dotProduct_mulVec_equicorrMatrix, sq_sum_eq_sum_sq_add_two_mul_upper]
  ring

/-- For $\rho \in [0, 1]$, the equicorrelation matrix `equicorrMatrix r ρ` is positive
semidefinite. -/
theorem posSemidef_equicorrMatrix {r : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (equicorrMatrix r ρ).PosSemidef := by
  rcases hρ with ⟨hρ0, hρ1⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_equicorrMatrix r ρ) fun x ↦ ?_
  change 0 ≤ dotProduct x (equicorrMatrix r ρ *ᵥ x)
  rw [dotProduct_mulVec_equicorrMatrix]
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hsq : 0 ≤ ∑ i : Fin r, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  positivity

end EquicorrMatrix

/-! ### 2. Centered multivariate Gaussian tuples with equicorrelation covariance -/

section EquicorrGaussian

/-- Predicate asserting that an $r$-tuple $Y : \mathrm{Fin}\, r \to \Omega \to \mathbb{R}$ is
jointly Gaussian under $P$ with mean zero and covariance matrix `equicorrMatrix r ρ`. -/
def HasEquicorrGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (Y : Fin r → Ω → ℝ) (ρ : ℝ) (P : Measure Ω) : Prop :=
  HasGaussianLaw (fun ω (i : Fin r) ↦ Y i ω) P ∧
    (∀ i, P[Y i] = 0) ∧ ∀ i j, cov[Y i, Y j; P] = equicorrMatrix r ρ i j

/-- Definitional unfolding of `HasEquicorrGaussianLaw`. -/
theorem hasEquicorrGaussianLaw_def {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (Y : Fin r → Ω → ℝ) (ρ : ℝ) (P : Measure Ω) :
    HasEquicorrGaussianLaw Y ρ P =
      (HasGaussianLaw (fun ω (i : Fin r) ↦ Y i ω) P ∧
        (∀ i, P[Y i] = 0) ∧ ∀ i j, cov[Y i, Y j; P] = equicorrMatrix r ρ i j) := by
  rfl

@[simp, grind =]
theorem hasEquicorrGaussianLaw_iff {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} :
    HasEquicorrGaussianLaw Y ρ P ↔
      HasGaussianLaw (fun ω (i : Fin r) ↦ Y i ω) P ∧
        (∀ i, P[Y i] = 0) ∧ ∀ i j, cov[Y i, Y j; P] = equicorrMatrix r ρ i j := by
  rfl

/-- Joint Gaussianity of the tuple from `HasEquicorrGaussianLaw`. -/
theorem HasEquicorrGaussianLaw.hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P) :
    HasGaussianLaw (fun ω (i : Fin r) ↦ Y i ω) P :=
  h.1

/-- Any measure supporting an equicorrelated Gaussian tuple is a probability measure. -/
theorem HasEquicorrGaussianLaw.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P) :
    IsProbabilityMeasure P :=
  h.hasGaussianLaw.isProbabilityMeasure

/-- Each coordinate of an equicorrelated Gaussian tuple has a univariate Gaussian law. -/
theorem HasEquicorrGaussianLaw.hasGaussianLaw_coord {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P) (i : Fin r) :
    HasGaussianLaw (Y i) P :=
  h.hasGaussianLaw.eval i

/-- Each coordinate of an equicorrelated Gaussian tuple is almost everywhere measurable. -/
theorem HasEquicorrGaussianLaw.aemeasurable {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P) (i : Fin r) :
    AEMeasurable (Y i) P :=
  (h.hasGaussianLaw_coord i).aemeasurable

/-- Each coordinate of an equicorrelated Gaussian tuple belongs to $L^p(P)$ for every finite
exponent $p$. -/
theorem HasEquicorrGaussianLaw.memLp {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P) (i : Fin r)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (Y i) p P :=
  (h.hasGaussianLaw_coord i).memLp hp

/-- Each coordinate of an equicorrelated Gaussian tuple is integrable. -/
theorem HasEquicorrGaussianLaw.integrable {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P) (i : Fin r) :
    Integrable (Y i) P :=
  (h.hasGaussianLaw_coord i).integrable

/-- Each coordinate of an equicorrelated Gaussian tuple has zero expectation. -/
theorem HasEquicorrGaussianLaw.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P) (i : Fin r) :
    P[Y i] = 0 :=
  h.2.1 i

/-- Pairwise covariance identity for an equicorrelated Gaussian tuple. -/
theorem HasEquicorrGaussianLaw.cov_eq {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P)
    (i j : Fin r) :
    cov[Y i, Y j; P] = equicorrMatrix r ρ i j :=
  h.2.2 i j

/-- Each coordinate of an equicorrelated Gaussian tuple has unit variance. -/
theorem HasEquicorrGaussianLaw.variance_eq_one {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P) (i : Fin r) :
    Var[Y i; P] = 1 := by
  rw [← covariance_self (h.aemeasurable i), h.cov_eq]
  simp

/-- Distinct coordinates of an equicorrelated Gaussian tuple have covariance $\rho$. -/
theorem HasEquicorrGaussianLaw.cov_eq_of_ne {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P)
    {i j : Fin r} (hij : i ≠ j) :
    cov[Y i, Y j; P] = ρ := by
  rw [h.cov_eq, equicorrMatrix_apply_of_ne _ hij]

/-- Reindexing an equicorrelated Gaussian tuple along an injection preserves
`HasEquicorrGaussianLaw` with the same correlation parameter $\rho$. -/
theorem HasEquicorrGaussianLaw.comp_injective {Ω : Type*} [MeasurableSpace Ω] {m r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P)
    {f : Fin m → Fin r} (hf : Function.Injective f) :
    HasEquicorrGaussianLaw (fun j ↦ Y (f j)) ρ P := by
  let L : (Fin r → ℝ) →L[ℝ] Fin m → ℝ :=
    ContinuousLinearMap.pi fun j : Fin m ↦ ContinuousLinearMap.proj (f j)
  refine ⟨?_, fun j ↦ h.integral_eq_zero (f j), fun i j ↦ ?_⟩
  · simpa [L] using h.hasGaussianLaw.map_fun L
  · rw [h.cov_eq (f i) (f j), ← submatrix_equicorrMatrix ρ hf]
    rfl

/-- Every coordinate of an equicorrelated Gaussian tuple has standard normal law
`gaussianReal 0 1`. -/
theorem HasEquicorrGaussianLaw.hasLaw_coord {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P) (i : Fin r) :
    HasLaw (Y i) (gaussianReal 0 1) P where
  aemeasurable := h.aemeasurable i
  map_eq := by
    rw [(h.hasGaussianLaw_coord i).map_eq_gaussianReal, h.integral_eq_zero i,
      h.variance_eq_one i, Real.toNNReal_one]

private theorem variance_linear_comb_equicorr {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P)
    (a : Fin r → ℝ) :
    Var[fun ω ↦ ∑ i, a i * Y i ω; P] = dotProduct a (equicorrMatrix r ρ *ᵥ a) := by
  have := h.isProbabilityMeasure
  have hLp : ∀ i : Fin r, MemLp (fun ω ↦ a i * Y i ω) 2 P :=
    fun i ↦ (h.memLp i (by simp)).const_mul (a i)
  rw [variance_fun_sum hLp]
  calc
    ∑ i : Fin r, ∑ j : Fin r, cov[fun ω ↦ a i * Y i ω, fun ω ↦ a j * Y j ω; P]
        = ∑ i : Fin r, ∑ j : Fin r, a i * (equicorrMatrix r ρ i j * a j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [covariance_const_mul_left, covariance_const_mul_right, h.cov_eq]
          ring
    _ = dotProduct a (equicorrMatrix r ρ *ᵥ a) := by
          simp [dotProduct, mulVec, Finset.mul_sum]

/-- Realizability of an equicorrelated Gaussian tuple forces `equicorrMatrix r ρ` to be positive
semidefinite. -/
theorem HasEquicorrGaussianLaw.posSemidef {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P) :
    (equicorrMatrix r ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_equicorrMatrix r ρ) fun x ↦ ?_
  change 0 ≤ dotProduct x (equicorrMatrix r ρ *ᵥ x)
  rw [← variance_linear_comb_equicorr h x]
  exact variance_nonneg _ _

/-- An $r$-tuple satisfies `HasEquicorrGaussianLaw Y ρ P` if and only if `equicorrMatrix r ρ` is
positive semidefinite and the Euclidean vector `(Y_0, \dots, Y_{r-1})` has law
`multivariateGaussian 0 (equicorrMatrix r ρ)`. -/
theorem hasEquicorrGaussianLaw_iff_hasLaw_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {r : ℕ} {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} :
    HasEquicorrGaussianLaw Y ρ P ↔
      (equicorrMatrix r ρ).PosSemidef ∧
        HasLaw (fun ω ↦ toLp 2 (fun i ↦ Y i ω))
          (multivariateGaussian 0 (equicorrMatrix r ρ)) P := by
  constructor
  · intro h
    have := h.isProbabilityMeasure
    have hS : (equicorrMatrix r ρ).PosSemidef := h.posSemidef
    let Z : Ω → EuclideanSpace ℝ (Fin r) := fun ω ↦ toLp 2 (fun i ↦ Y i ω)
    have hZ_gauss : HasGaussianLaw Z P := h.hasGaussianLaw.toLp_pi 2
    have hZ_isG : IsGaussian (P.map Z) := hZ_gauss.isGaussian_map
    refine ⟨hS, ⟨hZ_gauss.aemeasurable, ?_⟩⟩
    apply IsGaussian.ext
    · rw [integral_id_multivariateGaussian', integral_map hZ_gauss.aemeasurable (by fun_prop)]
      ext i
      have hproj :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).integral_comp_comm
          hZ_gauss.integrable
      simpa [Z, h.integral_eq_zero i] using hproj.symm
    · ext x y
      rw [covarianceBilin_apply_pi (fun i ↦ h.memLp i (by simp)) x y,
        covarianceBilin_multivariateGaussian hS x y]
      simp_rw [h.cov_eq]
      change ∑ i : Fin r, ∑ j : Fin r, x i * y j * equicorrMatrix r ρ i j =
        ∑ i : Fin r, x i * ∑ j : Fin r, equicorrMatrix r ρ i j * y j
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  · rintro ⟨hS, hLaw⟩
    have hZ_gauss : HasGaussianLaw (fun ω ↦ toLp 2 (fun i ↦ Y i ω)) P := hLaw.hasGaussianLaw
    let L : EuclideanSpace ℝ (Fin r) →L[ℝ] Fin r → ℝ :=
      ContinuousLinearMap.pi fun i : Fin r ↦ EuclideanSpace.proj i
    have hY_gauss : HasGaussianLaw (fun ω (i : Fin r) ↦ Y i ω) P := hZ_gauss.map_fun L
    refine ⟨hY_gauss, fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hi : HasLaw (Y i) (gaussianReal 0 (equicorrMatrix r ρ i i).toNNReal) P := by
        simpa using (measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin r))) hS (i := i)).fun_comp_hasLaw hLaw
      rw [hi.integral_eq, integral_id_gaussianReal]
    · have hcov :=
        hLaw.covariance_fun_comp (f := fun z : EuclideanSpace ℝ (Fin r) ↦ z i)
          (g := fun z : EuclideanSpace ℝ (Fin r) ↦ z j) (by fun_prop) (by fun_prop)
      simpa [covariance_eval_multivariateGaussian hS i j] using hcov

/-- Whenever $r \ge 2$ and `HasEquicorrGaussianLaw Y ρ P` holds, the correlation satisfies
$\rho \le 1$. -/
theorem HasEquicorrGaussianLaw.le_one_of_two_le {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P)
    (hr : 2 ≤ r) :
    ρ ≤ 1 := by
  have := h.isProbabilityMeasure
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hnonneg : 0 ≤ Var[Y i₀ - Y i₁; P] := variance_nonneg _ _
  rw [variance_sub (h.memLp i₀ (by simp)) (h.memLp i₁ (by simp)),
    h.variance_eq_one i₀, h.variance_eq_one i₁, h.cov_eq_of_ne hne] at hnonneg
  linarith

/-- For distinct indices $i \ne j$, the difference $Y_i - Y_j$ of an equicorrelated Gaussian tuple
has centered Gaussian law with variance $2(1 - \rho)$. -/
theorem HasEquicorrGaussianLaw.hasLaw_sub {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P)
    {i j : Fin r} (hij : i ≠ j) :
    HasLaw (fun ω ↦ Y i ω - Y j ω) (gaussianReal 0 (2 * (1 - ρ)).toNNReal) P := by
  have := h.isProbabilityMeasure
  have hsub_gauss : HasGaussianLaw (fun ω ↦ Y i ω - Y j ω) P :=
    (h.hasGaussianLaw.prodMk i j).fun_sub
  refine ⟨hsub_gauss.aemeasurable, ?_⟩
  rw [hsub_gauss.map_eq_gaussianReal]
  have hmean : P[fun ω ↦ Y i ω - Y j ω] = 0 := by
    rw [integral_sub (h.integrable i) (h.integrable j), h.integral_eq_zero i,
      h.integral_eq_zero j, sub_zero]
  have hvar : Var[fun ω ↦ Y i ω - Y j ω; P] = 2 * (1 - ρ) := by
    rw [variance_fun_sub (h.memLp i (by simp)) (h.memLp j (by simp)),
      h.variance_eq_one i, h.variance_eq_one j, h.cov_eq_of_ne hij]
    ring
  rw [hmean, hvar]

private theorem hasLaw_linear_comb_equicorr {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P)
    (a : Fin r → ℝ) :
    HasLaw (fun ω ↦ ∑ i, a i * Y i ω)
      (gaussianReal 0 (dotProduct a (equicorrMatrix r ρ *ᵥ a)).toNNReal) P := by
  let L : (Fin r → ℝ) →L[ℝ] ℝ := ∑ i : Fin r, a i • ContinuousLinearMap.proj i
  have hL_gauss : HasGaussianLaw (fun ω ↦ ∑ i, a i * Y i ω) P := by
    simpa [L, Finset.sum_apply] using h.hasGaussianLaw.map_fun L
  refine ⟨hL_gauss.aemeasurable, ?_⟩
  rw [hL_gauss.map_eq_gaussianReal]
  have hmean : P[fun ω ↦ ∑ i, a i * Y i ω] = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (h.integrable i).const_mul (a i)]
    simp [integral_const_mul, h.integral_eq_zero]
  rw [hmean, variance_linear_comb_equicorr h a]

/-- Exponential integrability of any finite linear combination $\sum_i a_i Y_i$ of an
equicorrelated Gaussian tuple. -/
theorem HasEquicorrGaussianLaw.integrable_exp_sum {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P)
    (a : Fin r → ℝ) :
    Integrable (fun ω ↦ Real.exp (∑ i, a i * Y i ω)) P := by
  have hLaw := hasLaw_linear_comb_equicorr h a
  simpa using hLaw.integrable_fun_comp (integrable_exp_mul_gaussianReal (1 : ℝ))

/-- Joint moment-generating function identity for an equicorrelated Gaussian tuple:
$\mathbb{E}[\exp(\sum_i a_i Y_i)] = \exp(\frac{1}{2}\sum_i a_i^2 + \rho \sum_{i < j} a_i a_j)$. -/
theorem HasEquicorrGaussianLaw.mgf_sum {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {Y : Fin r → Ω → ℝ} {ρ : ℝ} {P : Measure Ω} (h : HasEquicorrGaussianLaw Y ρ P)
    (a : Fin r → ℝ) :
    ∫ ω, Real.exp (∑ i, a i * Y i ω) ∂P =
      Real.exp ((1 / 2) * (∑ i, a i ^ 2) +
        ρ * ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), a i * a j) := by
  have hLaw := hasLaw_linear_comb_equicorr h a
  have hmgf := mgf_gaussianReal hLaw 1
  have hquad_nonneg : 0 ≤ dotProduct a (equicorrMatrix r ρ *ᵥ a) := by
    simpa using h.posSemidef.dotProduct_mulVec_nonneg a
  have hquad_eq : ((dotProduct a (equicorrMatrix r ρ *ᵥ a)).toNNReal : ℝ) =
      dotProduct a (equicorrMatrix r ρ *ᵥ a) :=
    Real.coe_toNNReal _ hquad_nonneg
  calc
    ∫ ω, Real.exp (∑ i, a i * Y i ω) ∂P
        = mgf (fun ω ↦ ∑ i, a i * Y i ω) P 1 := by simp [mgf]
    _ = Real.exp (0 * 1 + (dotProduct a (equicorrMatrix r ρ *ᵥ a)).toNNReal * 1 ^ 2 / 2) := hmgf
    _ = Real.exp ((1 / 2) * (∑ i, a i ^ 2) +
          ρ * ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), a i * a j) := by
        rw [hquad_eq, dotProduct_mulVec_equicorrMatrix_eq_add_upper]
        congr 1
        ring

/-- For an infinite exchangeable sequence $X : \mathbb{N} \to \Omega \to \mathbb{R}$ whose first
$r \ge 2$ coordinates satisfy `HasEquicorrGaussianLaw`, the off-diagonal correlation $\rho$ lies
in $[0, 1]$. -/
theorem mem_Icc_of_exchangeable_of_hasEquicorrGaussianLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {r : ℕ} {ρ : ℝ}
    (hX_meas : ∀ n, AEMeasurable (X n) P) (hX_exch : Exchangeable P X)
    (hY : HasEquicorrGaussianLaw (fun i : Fin r ↦ X i) ρ P) (hr : 2 ≤ r) :
    ρ ∈ Set.Icc (0 : ℝ) 1 := by
  have := hY.isProbabilityMeasure
  refine ⟨?_, hY.le_one_of_two_le hr⟩
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hC : Contractable P X := hX_exch.contractable hX_meas
  have hX0_L2 : MemLp (X 0) 2 P := hY.memLp i₀ (by simp)
  have hX_L2 : ∀ n, MemLp (X n) 2 P :=
    fun n ↦ hC.memLp_comp hX_meas measurable_id hX0_L2 n
  have hVar : ∀ n, Var[X n; P] = 1 := fun n ↦
    (hC.variance_coord_eq (hX_meas n) (hX_meas 0)).trans (hY.variance_eq_one i₀)
  have hCov : ∀ m n, m ≠ n → cov[X m, X n; P] = ρ := fun m n hmn ↦
    (hC.covariance_eq_of_ne (hX_meas m) (hX_meas n) (hX_meas 0) (hX_meas 1) hmn zero_ne_one).trans
      (hY.cov_eq_of_ne hi01)
  by_contra! hρ_neg
  have hneg_pos : 0 < -ρ := neg_pos.mpr hρ_neg
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (-ρ))
  let N : ℕ := K + 2
  have hN_var_nonneg : 0 ≤ Var[∑ k ∈ Finset.range N, X k; P] := variance_nonneg _ _
  have hN_var_eq :
      Var[∑ k ∈ Finset.range N, X k; P] = (N : ℝ) * (1 + ((K : ℝ) + 1) * ρ) := by
    rw [variance_sum' (fun k _ ↦ hX_L2 k)]
    have hinner : ∀ k ∈ Finset.range N,
        ∑ l ∈ Finset.range N, cov[X k, X l; P] = 1 + ((K : ℝ) + 1) * ρ := by
      intro k hk
      rw [← Finset.add_sum_erase _ _ hk, covariance_self (hX_meas k), hVar k]
      have herase : ∀ l ∈ (Finset.range N).erase k, cov[X k, X l; P] = ρ :=
        fun l hl ↦ hCov k l (Finset.ne_of_mem_erase hl).symm
      rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem hk,
        Finset.card_range]
      simp [N, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hN_var_eq] at hN_var_nonneg
  have hK1 : 1 < ((K : ℝ) + 1) * (-ρ) := by
    have hlt : 1 / (-ρ) < (K : ℝ) + 1 := by linarith
    exact (div_lt_iff₀ hneg_pos).mp hlt
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.succ_pos (K + 1)
  have hprod_neg : (N : ℝ) * (1 + ((K : ℝ) + 1) * ρ) < 0 :=
    mul_neg_of_pos_of_neg hN_pos (by linarith)
  linarith

end EquicorrGaussian

/-! ### 3. Directing-measure integration and Aldous Gaussian representation -/

section DirectingRepresentation

/-- Lower Lebesgue integration of a measurable nonnegative function against a random probability
measure is measurable on `ProbabilityMeasure α`. -/
theorem measurable_probabilityMeasure_lintegral {α : Type*} [MeasurableSpace α]
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : ProbabilityMeasure α ↦ ∫⁻ x, f x ∂(p : Measure α) :=
  (Measure.measurable_lintegral hf).comp measurable_subtype_coe

private theorem measurable_probabilityMeasure_integral_real_of_bound {α : Type*}
    [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Measurable fun p : ProbabilityMeasure α ↦ ∫ x, g x ∂(p : Measure α) := by
  have heq : (fun p : ProbabilityMeasure α ↦ ∫ x, g x ∂(p : Measure α)) =
      fun p : ProbabilityMeasure α ↦
        (∫⁻ x, ENNReal.ofReal (g x) ∂(p : Measure α)).toReal -
          (∫⁻ x, ENNReal.ofReal (-g x) ∂(p : Measure α)).toReal := by
    ext p
    have hint : Integrable g (p : Measure α) :=
      Integrable.of_bound hg.aestronglyMeasurable C
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  rw [heq]
  exact ((measurable_probabilityMeasure_lintegral hg.ennreal_ofReal).ennreal_toReal).sub
    ((measurable_probabilityMeasure_lintegral hg.neg.ennreal_ofReal).ennreal_toReal)

/-- Evaluating the characteristic function at a fixed frequency $t \in \mathbb{R}$ is a measurable
complex-valued map on `ProbabilityMeasure ℝ`. -/
theorem measurable_probabilityMeasure_charFun (t : ℝ) :
    Measurable fun p : ProbabilityMeasure ℝ ↦ charFun (p : Measure ℝ) t := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (⟪x, t⟫ * Complex.I)
  have hg_meas : Measurable g := by fun_prop
  have hg_re : Measurable fun p : ProbabilityMeasure ℝ ↦ ∫ x, (g x).re ∂(p : Measure ℝ) :=
    measurable_probabilityMeasure_integral_real_of_bound (Complex.measurable_re.comp hg_meas)
      (C := 1) fun x ↦ (Complex.abs_re_le_norm (g x)).trans (by simp [g, Complex.norm_exp])
  have hg_im : Measurable fun p : ProbabilityMeasure ℝ ↦ ∫ x, (g x).im ∂(p : Measure ℝ) :=
    measurable_probabilityMeasure_integral_real_of_bound (Complex.measurable_im.comp hg_meas)
      (C := 1) fun x ↦ (Complex.abs_im_le_norm (g x)).trans (by simp [g, Complex.norm_exp])
  have heq : (fun p : ProbabilityMeasure ℝ ↦ charFun (p : Measure ℝ) t) =
      fun p : ProbabilityMeasure ℝ ↦
        ((∫ x, (g x).re ∂(p : Measure ℝ) : ℝ) : ℂ) +
          ((∫ x, (g x).im ∂(p : Measure ℝ) : ℝ) : ℂ) * Complex.I := by
    ext p
    have hint : Integrable g (p : Measure ℝ) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by simp [g, Complex.norm_exp])
    rw [charFun_apply, ← integral_re_add_im hint]
    rfl
  rw [heq]
  exact (Complex.measurable_ofReal.comp hg_re).add
    ((Complex.measurable_ofReal.comp hg_im).mul_const Complex.I)

private theorem lintegral_pi_fin_prod {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : Fin m → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin m → ℝ, (∏ i : Fin m, f i (x i)) ∂(Measure.pi fun _ : Fin m ↦ μ) =
      ∏ i : Fin m, ∫⁻ t, f i t ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hcongr : (fun z : ℝ × (Fin m → ℝ) ↦
        ∏ i : Fin (m + 1),
          f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm z i)) =
        fun z : ℝ × (Fin m → ℝ) ↦ f 0 z.1 * ∏ i : Fin m, f i.succ (z.2 i) := by
      ext z
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    rw [hcongr]
    have hprod_meas : Measurable fun y : Fin m → ℝ ↦ ∏ i : Fin m, f i.succ (y i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (hf 0).aemeasurable hprod_meas.aemeasurable,
      ih (fun i ↦ hf i.succ), Fin.prod_univ_succ]

/-- Under `ConditionallyIIDWith P X η`, the lower Lebesgue integral of a product of measurable
nonnegative observables along distinct coordinates factors through the directing measure $\eta$. -/
theorem conditionallyIIDWith_lintegral_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} (hη : ConditionallyIIDWith P X η)
    {m : ℕ} {k : Fin m → ℕ} (hk : Function.Injective k)
    {f : Fin m → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ ω, (∏ i : Fin m, f i (X (k i) ω)) ∂P =
      ∫⁻ ω, (∏ i : Fin m, ∫⁻ x, f i x ∂(η ω : Measure ℝ)) ∂P := by
  have hηm := hη.measurable_directing
  let F : ProbabilityMeasure ℝ × (Fin m → ℝ) → ℝ≥0∞ := fun z ↦ ∏ i : Fin m, f i (z.2 i)
  have hF : Measurable F :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (hf i).comp ((measurable_pi_apply i).comp measurable_snd)
  have hΦ : AEMeasurable (fun ω ↦ (η ω, fun i : Fin m ↦ X (k i) ω)) P :=
    hηm.aemeasurable.prodMk (AEMeasurable.of_eval fun i ↦ hη.aemeasurable (k i))
  have hκ : AEMeasurable (fun ω ↦
      (Measure.dirac (η ω)).prod (ProbabilityMeasure.pi fun _ : Fin m ↦ η ω).toMeasure) P :=
    (TauCeti.MeasureTheory.measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure η
      hηm).aemeasurable
  have hdis : ∫⁻ z, F z ∂(P.map fun ω ↦ (η ω, fun i : Fin m ↦ X (k i) ω)) =
      ∫⁻ z, F z ∂(P.bind fun ω ↦
        (Measure.dirac (η ω)).prod (ProbabilityMeasure.pi fun _ : Fin m ↦ η ω).toMeasure) := by
    rw [hη.jointLaw_eq_disintegration k hk]
  rw [lintegral_map' hF.aemeasurable hΦ, Measure.lintegral_bind hκ hF.aemeasurable] at hdis
  refine hdis.trans (lintegral_congr fun ω ↦ ?_)
  rw [Measure.dirac_prod, lintegral_map hF measurable_prodMk_left,
    ProbabilityMeasure.toMeasure_pi]
  exact lintegral_pi_fin_prod (η ω : Measure ℝ) hf

/-- One-coordinate specialization of `conditionallyIIDWith_lintegral_prod`: for any measurable
$f : \mathbb{R} \to \mathbb{R}_{\ge 0\infty}$, $\mathbb{E}[f(X_i)] = \mathbb{E}[\int f\, d\eta]$. -/
theorem conditionallyIIDWith_lintegral_single
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} (hη : ConditionallyIIDWith P X η)
    (i : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (X i ω) ∂P = ∫⁻ ω, (∫⁻ x, f x ∂(η ω : Measure ℝ)) ∂P := by
  have hinj : Function.Injective (fun _ : Fin 1 ↦ i) := fun a b _ ↦ Subsingleton.elim a b
  simpa using conditionallyIIDWith_lintegral_prod hη hinj (f := fun _ ↦ f) (fun _ ↦ hf)

private theorem ofReal_integral_add_one_prob {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg_int : Integrable g μ) (hg_nn : ∀ x, 0 ≤ g x + 1) :
    ∫⁻ x, ENNReal.ofReal (g x + 1) ∂μ = ENNReal.ofReal ((∫ x, g x ∂μ) + 1) := by
  have h1 : Integrable (fun _ : α ↦ (1 : ℝ)) μ := integrable_const (1 : ℝ)
  have hsum : Integrable (fun x ↦ g x + 1) μ := hg_int.add h1
  have hlin := ofReal_integral_eq_lintegral_ofReal hsum (ae_of_all _ hg_nn)
  rw [← hlin, integral_add hg_int h1, integral_const, probReal_univ, one_smul]

private theorem integral_real_of_map_eq_bind_prob
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ : Ω → β} (hΦ : AEMeasurable Φ P)
    {κ : Ω → Measure β} (hκ : Measurable κ) [∀ ω, IsProbabilityMeasure (κ ω)]
    (hdis : P.map Φ = P.bind κ)
    {u : β → ℝ} (hu : Measurable u) (hub : ∀ z, |u z| ≤ 1) :
    ∫ ω, u (Φ ω) ∂P = ∫ ω, (∫ z, u z ∂(κ ω)) ∂P := by
  have hu_nn : ∀ z, 0 ≤ u z + 1 := fun z ↦ by linarith [(abs_le.mp (hub z)).1]
  have hu1_meas : Measurable fun z ↦ ENNReal.ofReal (u z + 1) := (hu.add_const 1).ennreal_ofReal
  have hlin : ∫⁻ z, ENNReal.ofReal (u z + 1) ∂(P.map Φ) =
      ∫⁻ z, ENNReal.ofReal (u z + 1) ∂(P.bind κ) := by
    rw [hdis]
  rw [lintegral_map' hu1_meas.aemeasurable hΦ,
    Measure.lintegral_bind hκ.aemeasurable hu1_meas.aemeasurable] at hlin
  have hLHS_int : Integrable (fun ω ↦ u (Φ ω)) P :=
    Integrable.of_bound (hu.comp_aemeasurable hΦ).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hub (Φ ω))
  have hLHS := ofReal_integral_add_one_prob hLHS_int (fun ω ↦ hu_nn (Φ ω))
  have hκ_int : ∀ ω, Integrable u (κ ω) := fun ω ↦
    Integrable.of_bound hu.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hub z)
  have hRHS_inner : ∀ ω, ∫⁻ z, ENNReal.ofReal (u z + 1) ∂(κ ω) =
      ENNReal.ofReal ((∫ z, u z ∂(κ ω)) + 1) :=
    fun ω ↦ ofReal_integral_add_one_prob (hκ_int ω) hu_nn
  have hinner_abs : ∀ ω, |∫ z, u z ∂(κ ω)| ≤ 1 := fun ω ↦ by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := κ ω) (f := u) (C := 1) ?_).trans (by simp)
    exact ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hub z
  have hinner_meas : Measurable fun ω ↦ ∫ z, u z ∂(κ ω) := by
    let κP : Ω → ProbabilityMeasure β := fun ω ↦ ⟨κ ω, inferInstance⟩
    have hκP : Measurable κP := hκ.subtype_mk
    exact (measurable_probabilityMeasure_integral_real_of_bound hu hub).comp hκP
  have hinner_int : Integrable (fun ω ↦ ∫ z, u z ∂(κ ω)) P :=
    Integrable.of_bound hinner_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hinner_abs ω)
  have hinner_nn : ∀ ω, 0 ≤ (∫ z, u z ∂(κ ω)) + 1 := fun ω ↦ by
    linarith [(abs_le.mp (hinner_abs ω)).1]
  have hRHS : ∫⁻ ω, (∫⁻ z, ENNReal.ofReal (u z + 1) ∂(κ ω)) ∂P =
      ENNReal.ofReal ((∫ ω, (∫ z, u z ∂(κ ω)) ∂P) + 1) := by
    simp_rw [hRHS_inner]
    exact ofReal_integral_add_one_prob hinner_int hinner_nn
  rw [hLHS, hRHS] at hlin
  have hLHS_nn : 0 ≤ (∫ ω, u (Φ ω) ∂P) + 1 := by
    have hle : |∫ ω, u (Φ ω) ∂P| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (μ := P) (f := fun ω ↦ u (Φ ω)) (C := 1) ?_).trans
        (by simp)
      exact ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hub (Φ ω)
    linarith [(abs_le.mp hle).1]
  have hRHS_nn : 0 ≤ (∫ ω, (∫ z, u z ∂(κ ω)) ∂P) + 1 := by
    have hle : |∫ ω, (∫ z, u z ∂(κ ω)) ∂P| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (μ := P) (f := fun ω ↦ ∫ z, u z ∂(κ ω)) (C := 1)
        ?_).trans (by simp)
      exact ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hinner_abs ω
    linarith [(abs_le.mp hle).1]
  have heq := (ENNReal.ofReal_eq_ofReal_iff hLHS_nn hRHS_nn).mp hlin
  linarith

/-- Under `ConditionallyIIDWith P X η` on a probability space, the joint characteristic function of
a distinct coordinate block factors as the expectation of the product of conditional characteristic
functions of $\eta$. -/
theorem conditionallyIIDWith_charFun_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {η : Ω → ProbabilityMeasure ℝ} (hη : ConditionallyIIDWith P X η)
    {m : ℕ} {k : Fin m → ℕ} (hk : Function.Injective k) (t : Fin m → ℝ) :
    ∫ ω, Complex.exp ((∑ j : Fin m, t j * X (k j) ω : ℝ) * Complex.I) ∂P =
      ∫ ω, (∏ j : Fin m, charFun (η ω : Measure ℝ) (t j)) ∂P := by
  have hmixed := mixedIIDWith_of_conditionallyIIDWith hη
  have hΦ : AEMeasurable (fun ω (j : Fin m) ↦ X (k j) ω) P :=
    AEMeasurable.of_eval fun j ↦ hη.aemeasurable (k j)
  let κ : Ω → Measure (Fin m → ℝ) :=
    fun ω ↦ (ProbabilityMeasure.pi fun _ : Fin m ↦ η ω).toMeasure
  have hκ : Measurable κ :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure η
      hη.measurable_directing
  have hdis : P.map (fun ω (j : Fin m) ↦ X (k j) ω) = P.bind κ := by
    simpa [blockLaw_def, κ] using hmixed.blockLaw_eq_mixture k hk
  let H : (Fin m → ℝ) → ℂ := fun z ↦ Complex.exp ((∑ j : Fin m, t j * z j : ℝ) * Complex.I)
  have hH_meas : Measurable H := by fun_prop
  have hH_norm : ∀ z, ‖H z‖ ≤ 1 := fun z ↦ by simp [H, Complex.norm_exp]
  have hre := integral_real_of_map_eq_bind_prob hΦ hκ hdis
    (Complex.measurable_re.comp hH_meas)
    (fun z ↦ (Complex.abs_re_le_norm (H z)).trans (hH_norm z))
  have him := integral_real_of_map_eq_bind_prob hΦ hκ hdis
    (Complex.measurable_im.comp hH_meas)
    (fun z ↦ (Complex.abs_im_le_norm (H z)).trans (hH_norm z))
  have hLHS_int : Integrable (fun ω ↦ H (fun j ↦ X (k j) ω)) P :=
    Integrable.of_bound (hH_meas.comp_aemeasurable hΦ).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ hH_norm _)
  have hκ_H_eq : ∀ ω, ∫ z, H z ∂(κ ω) = ∏ j : Fin m, charFun (η ω : Measure ℝ) (t j) := by
    intro ω
    change ∫ z : Fin m → ℝ, Complex.exp ((∑ j : Fin m, t j * z j : ℝ) * Complex.I)
        ∂(ProbabilityMeasure.pi fun _ : Fin m ↦ η ω).toMeasure = _
    rw [ProbabilityMeasure.toMeasure_pi]
    have hprod_eq : ∀ z : Fin m → ℝ,
        Complex.exp ((∑ j : Fin m, t j * z j : ℝ) * Complex.I) =
          ∏ j : Fin m, Complex.exp ((t j * z j : ℝ) * Complex.I) := by
      intro z
      rw [← Complex.exp_sum]
      simp [Finset.sum_mul]
    simp_rw [hprod_eq]
    rw [integral_fintype_prod_eq_prod
      (f := fun (j : Fin m) (x : ℝ) ↦ Complex.exp ((t j * x : ℝ) * Complex.I))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [charFun_apply_real]
    simp [Complex.ofReal_mul]
  have hRHS_meas : Measurable fun ω ↦ ∏ j : Fin m, charFun (η ω : Measure ℝ) (t j) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_probabilityMeasure_charFun (t j)).comp hη.measurable_directing
  have hRHS_int : Integrable (fun ω ↦ ∏ j : Fin m, charFun (η ω : Measure ℝ) (t j)) P := by
    refine Integrable.of_bound hRHS_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [norm_prod]
    have hprod_le : ∀ s : Finset (Fin m), ∏ j ∈ s, ‖charFun (η ω : Measure ℝ) (t j)‖ ≤ 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        have ha1 : ‖charFun (η ω : Measure ℝ) (t a)‖ ≤ 1 := norm_charFun_le_one (t a)
        have hs0 : 0 ≤ ∏ j ∈ s, ‖charFun (η ω : Measure ℝ) (t j)‖ :=
          Finset.prod_nonneg fun j _ ↦ norm_nonneg _
        nlinarith
    exact hprod_le Finset.univ
  have hH_inner_int : ∀ ω, Integrable H (κ ω) := fun ω ↦
    Integrable.of_bound hH_meas.aestronglyMeasurable 1 (ae_of_all _ hH_norm)
  dsimp only [Function.comp_def] at hre him
  have hre' : ∫ ω, (∏ j : Fin m, charFun (η ω : Measure ℝ) (t j)).re ∂P =
      ∫ ω, (∫ z, (H z).re ∂(κ ω)) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [← hκ_H_eq ω, ← RCLike.re_to_complex, ← integral_re (hH_inner_int ω)]
    rfl
  have him' : ∫ ω, (∏ j : Fin m, charFun (η ω : Measure ℝ) (t j)).im ∂P =
      ∫ ω, (∫ z, (H z).im ∂(κ ω)) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [← hκ_H_eq ω, ← RCLike.im_to_complex, ← integral_im (hH_inner_int ω)]
    rfl
  apply Complex.ext
  · rw [← RCLike.re_to_complex, ← RCLike.re_to_complex,
      ← integral_re hLHS_int, ← integral_re hRHS_int]
    exact hre.trans hre'.symm
  · rw [← RCLike.im_to_complex, ← RCLike.im_to_complex,
      ← integral_im hLHS_int, ← integral_im hRHS_int]
    exact him.trans him'.symm

/-- Convolving a Dirac point mass $\delta_m$ with `gaussianReal m₀ v` shifts the mean to
$m + m_0$. -/
@[simp]
theorem dirac_conv_gaussianReal (m m₀ : ℝ) (v : ℝ≥0) :
    Measure.dirac m ∗ gaussianReal m₀ v = gaussianReal (m + m₀) v := by
  rw [← gaussianReal_zero_var m, gaussianReal_conv_gaussianReal, zero_add]

/-- Convolving a Dirac point mass $\delta_m$ with a centered Gaussian `gaussianReal 0 v` yields
`gaussianReal m v`. -/
theorem dirac_conv_gaussianReal_zero (m : ℝ) (v : ℝ≥0) :
    Measure.dirac m ∗ gaussianReal 0 v = gaussianReal m v := by
  simp

private theorem hasLaw_multivariateGaussian_of_directing_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {M : Ω → ℝ} {m₁ m₀ : ℝ} {v₁ v₀ : ℝ≥0}
    (hη : ConditionallyIIDWith P X η) (hM : HasLaw M (gaussianReal m₁ v₁) P)
    (hrepr : ∀ᵐ ω ∂P, (η ω : Measure ℝ) = gaussianReal (M ω + m₀) v₀)
    {m : ℕ} {k : Fin m → ℕ} (hk : Function.Injective k) :
    HasLaw (fun ω ↦ toLp 2 (fun j : Fin m ↦ X (k j) ω))
      (multivariateGaussian (toLp 2 fun _ : Fin m ↦ m₁ + m₀)
        (Matrix.of fun i j : Fin m ↦ (if i = j then (v₀ : ℝ) else 0) + (v₁ : ℝ))) P := by
  have := hM.isProbabilityMeasure
  let μZ : EuclideanSpace ℝ (Fin m) := toLp 2 fun _ : Fin m ↦ m₁ + m₀
  let SZ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j : Fin m ↦ (if i = j then (v₀ : ℝ) else 0) + (v₁ : ℝ)
  have hSZ_symm : SZ.IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [SZ, hij, eq_comm]
  have hSZ_psd : SZ.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSZ_symm fun x ↦ ?_
    change 0 ≤ dotProduct x (SZ *ᵥ x)
    rw [quad_diag_add_const]
    have hsq : 0 ≤ ∑ i : Fin m, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
    positivity
  let Z : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ toLp 2 (fun j : Fin m ↦ X (k j) ω)
  have hZ_meas : AEMeasurable Z P :=
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ hη.aemeasurable (k j))
  refine ⟨hZ_meas, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  rw [charFun_apply, integral_map hZ_meas (by fun_prop)]
  have hinner_Z : ∀ ω, (⟪Z ω, t⟫ : ℂ) * Complex.I =
      ((∑ j : Fin m, t j * X (k j) ω : ℝ) : ℂ) * Complex.I := by
    intro ω
    simp [Z, PiLp.inner_apply, mul_comm]
  simp_rw [hinner_Z]
  rw [conditionallyIIDWith_charFun_sum hη hk (fun j ↦ t j)]
  let s : ℝ := ∑ j : Fin m, t j
  let q : ℝ := ∑ j : Fin m, t j ^ 2
  have hae_prod : (fun ω ↦ ∏ j : Fin m, charFun (η ω : Measure ℝ) (t j)) =ᵐ[P]
      fun ω ↦ Complex.exp ((s * M ω : ℝ) * Complex.I) *
        Complex.exp ((s * m₀ : ℝ) * Complex.I - (v₀ : ℝ) * (q : ℂ) / 2) := by
    filter_upwards [hrepr] with ω hω
    rw [hω]
    simp_rw [charFun_gaussianReal]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp only [s, q, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hlin : ∑ x : Fin m, (t x : ℂ) * ((M ω : ℂ) + (m₀ : ℂ)) * Complex.I =
        (∑ x : Fin m, (t x : ℂ)) * (M ω : ℂ) * Complex.I +
          (∑ x : Fin m, (t x : ℂ)) * (m₀ : ℂ) * Complex.I := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    rw [hlin]
    ring
  rw [integral_congr_ae hae_prod, integral_mul_const]
  have hM_char : ∫ ω, Complex.exp ((s * M ω : ℝ) * Complex.I) ∂P =
      charFun (gaussianReal m₁ v₁) s := by
    rw [← hM.map_eq, charFun_apply_real, integral_map hM.aemeasurable (by fun_prop)]
    simp [Complex.ofReal_mul]
  rw [hM_char, charFun_gaussianReal, ← Complex.exp_add, charFun_multivariateGaussian hSZ_psd t]
  congr 1
  have hmuZ : ⟪t, μZ⟫ = s * (m₁ + m₀) := by
    simp [μZ, s, PiLp.inner_apply, Finset.sum_mul, mul_comm]
  have hSZ_quad : dotProduct t (SZ *ᵥ t) = (v₀ : ℝ) * q + (v₁ : ℝ) * s ^ 2 :=
    quad_diag_add_const (v₀ : ℝ) (v₁ : ℝ) t
  rw [hmuZ, hSZ_quad]
  push_cast
  ring

/-- Reverse direction of Aldous's Gaussian de Finetti representation: if $X$ is conditionally
independent and identically distributed given $\eta$, and almost surely
$\eta = \delta_{M} * \mu$ where $M$ has a Gaussian law and $\mu$ is a Gaussian measure on
$\mathbb{R}$, then $X$ is a Gaussian process. -/
theorem isGaussianProcess_of_directing_eq_dirac_conv_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {M : Ω → ℝ} {μ : Measure ℝ} [IsGaussian μ]
    (hη : ConditionallyIIDWith P X η) (hM : HasGaussianLaw M P)
    (hrepr : ∀ᵐ ω ∂P, (η ω : Measure ℝ) = Measure.dirac (M ω) ∗ μ) :
    IsGaussianProcess X P where
  hasGaussianLaw I := by
    let m₀ : ℝ := μ[id]
    let v₀ : ℝ≥0 := Var[id; μ].toNNReal
    have hμ_eq : μ = gaussianReal m₀ v₀ := IsGaussian.eq_gaussianReal μ inferInstance
    have hM_law : HasLaw M (gaussianReal P[M] Var[M; P].toNNReal) P :=
      ⟨hM.aemeasurable, hM.map_eq_gaussianReal⟩
    have hrepr' : ∀ᵐ ω ∂P,
        (η ω : Measure ℝ) = gaussianReal (M ω + m₀) v₀ := by
      filter_upwards [hrepr] with ω hω
      rw [hω, hμ_eq, dirac_conv_gaussianReal]
    let e : I ≃ Fin I.card := I.equivFin
    let k : Fin I.card → ℕ := fun j ↦ (e.symm j).1
    have hk : Function.Injective k := Subtype.val_injective.comp e.symm.injective
    have hLaw := hasLaw_multivariateGaussian_of_directing_gaussianReal hη hM_law hrepr' hk
    let L : EuclideanSpace ℝ (Fin I.card) →L[ℝ] I → ℝ :=
      ContinuousLinearMap.pi fun i : I ↦ EuclideanSpace.proj (e i)
    have hcomp : (fun ω ↦ I.restrict (X · ω)) =
        fun ω ↦ L (toLp 2 fun j : Fin I.card ↦ X (k j) ω) := by
      ext ω i
      simp [L, k]
    rw [hcomp]
    exact hLaw.hasGaussianLaw.map_fun L

/-- Specialization of `isGaussianProcess_of_directing_eq_dirac_conv_gaussian` to centered real
Gaussian factors `gaussianReal 0 ρ.toNNReal` and `gaussianReal 0 (1 - ρ).toNNReal`. -/
theorem isGaussianProcess_of_directing_eq_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {M : Ω → ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η) (hM : HasLaw M (gaussianReal 0 ρ.toNNReal) P)
    (hrepr : ∀ᵐ ω ∂P,
      (η ω : Measure ℝ) = Measure.dirac (M ω) ∗ gaussianReal 0 (1 - ρ).toNNReal) :
    IsGaussianProcess X P :=
  isGaussianProcess_of_directing_eq_dirac_conv_gaussian hη hM.hasGaussianLaw hrepr

/-- When $\rho \in [0, 1]$, $M \sim \mathcal{N}(0, \rho)$, and $\eta = \delta_M * \gamma_{1-\rho}$
almost surely, every prefix $(X_0, \dots, X_{r-1})$ satisfies `HasEquicorrGaussianLaw` with
parameter $\rho$. -/
theorem hasEquicorrGaussianLaw_of_directing_eq_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {M : Ω → ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hM : HasLaw M (gaussianReal 0 ρ.toNNReal) P)
    (hrepr : ∀ᵐ ω ∂P,
      (η ω : Measure ℝ) = Measure.dirac (M ω) ∗ gaussianReal 0 (1 - ρ).toNNReal)
    (r : ℕ) :
    HasEquicorrGaussianLaw (fun i : Fin r ↦ X i) ρ P := by
  rcases hρ with ⟨hρ0, hρ1⟩
  have hrepr' : ∀ᵐ ω ∂P,
      (η ω : Measure ℝ) = gaussianReal (M ω + 0) (1 - ρ).toNNReal := by
    filter_upwards [hrepr] with ω hω
    simpa using hω
  have hLaw :=
    hasLaw_multivariateGaussian_of_directing_gaussianReal hη hM hrepr'
      (Fin.val_injective (n := r))
  have hzero : (toLp 2 fun _ : Fin r ↦ (0 : ℝ) + 0) = 0 := by
    ext i
    simp
  have hmat : (Matrix.of fun i j : Fin r ↦
      (if i = j then (((1 - ρ).toNNReal : ℝ≥0) : ℝ) else 0) + ((ρ.toNNReal : ℝ≥0) : ℝ)) =
        equicorrMatrix r ρ := by
    ext i j
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hρ1), Real.coe_toNNReal _ hρ0]
    by_cases hij : i = j <;> simp [hij]
  rw [hzero, hmat] at hLaw
  exact hasEquicorrGaussianLaw_iff_hasLaw_multivariateGaussian.mpr
    ⟨posSemidef_equicorrMatrix ⟨hρ0, hρ1⟩, hLaw⟩

end DirectingRepresentation

/-! ### 4. Open two-point Gaussian conjecture and boundary correlation cases -/

section ConjectureAndBoundaries

/-- Newman's open two-point Gaussian rigidity conjecture: for any infinite exchangeable real
sequence $X$ on a probability space, if $(X_0, X_1)$ is a centered bivariate Gaussian vector, then
$X$ is a Gaussian process. -/
def TwoPointExchangeableGaussianConjecture : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
    (∀ i, AEMeasurable (X i) P) →
    Exchangeable P X →
    HasGaussianLaw (fun ω ↦ (X 0 ω, X 1 ω)) P →
    P[X 0] = 0 →
    P[X 1] = 0 →
    IsGaussianProcess X P

/-- Definitional unfolding of `TwoPointExchangeableGaussianConjecture`. -/
theorem twoPointExchangeableGaussianConjecture_def :
    TwoPointExchangeableGaussianConjecture =
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
        (∀ i, AEMeasurable (X i) P) →
        Exchangeable P X →
        HasGaussianLaw (fun ω ↦ (X 0 ω, X 1 ω)) P →
        P[X 0] = 0 →
        P[X 1] = 0 →
        IsGaussianProcess X P := by
  rfl

@[simp, grind =]
theorem twoPointExchangeableGaussianConjecture_iff :
    TwoPointExchangeableGaussianConjecture ↔
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
        (∀ i, AEMeasurable (X i) P) →
        Exchangeable P X →
        HasGaussianLaw (fun ω ↦ (X 0 ω, X 1 ω)) P →
        P[X 0] = 0 →
        P[X 1] = 0 →
        IsGaussianProcess X P := by
  rfl

/-- Universe-polymorphic conditional eliminator for `TwoPointExchangeableGaussianConjecture`: via
pushforward to the canonical path space `ℕ → ℝ` in `Type 0`, the conjecture transfers to sample
spaces `Ω : Type u` in arbitrary universes. -/
theorem IsGaussianProcess.of_twoPointExchangeableGaussianConjecture.{u}
    (hConj : TwoPointExchangeableGaussianConjecture)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_exch : Exchangeable P X)
    (hpair : HasGaussianLaw (fun ω ↦ (X 0 ω, X 1 ω)) P)
    (h0 : P[X 0] = 0) (h1 : P[X 1] = 0) :
    IsGaussianProcess X P := by
  let Q : Measure (ℕ → ℝ) := pathLaw P X
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i p ↦ p i
  have hΦ : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hX_meas
  have hQ_prob : IsProbabilityMeasure Q := by
    rw [show Q = P.map (fun ω i ↦ X i ω) from pathLaw_def P X]
    exact (hasLaw_map hΦ).isProbabilityMeasure_iff.mp inferInstance
  have hY_meas : ∀ i, AEMeasurable (Y i) Q := fun i ↦ (measurable_pi_apply i).aemeasurable
  have hQ_exchLaw : ExchangeableLaw Q :=
    (exchangeable_iff_exchangeableLaw_pathLaw hX_meas).mp hX_exch
  have hY_pathLaw : pathLaw Q Y = Q := by
    rw [pathLaw_def]
    exact Measure.map_id
  have hY_exch : Exchangeable Q Y :=
    exchangeable_of_exchangeableLaw_pathLaw hY_meas (by rwa [hY_pathLaw])
  have hY_pair : HasGaussianLaw (fun p : ℕ → ℝ ↦ (Y 0 p, Y 1 p)) Q :=
    { aemeasurable := ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable
      isGaussian_map := by
        have hmap : Q.map (fun p : ℕ → ℝ ↦ (Y 0 p, Y 1 p)) = P.map (fun ω ↦ (X 0 ω, X 1 ω)) := by
          rw [show Q = P.map (fun ω i ↦ X i ω) from pathLaw_def P X,
            AEMeasurable.map_map_of_aemeasurable
              ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable hΦ]
          rfl
        rw [hmap]
        exact hpair.isGaussian_map }
  have hY0 : Q[Y 0] = 0 := by
    rw [show Q = P.map (fun ω i ↦ X i ω) from pathLaw_def P X,
      integral_map hΦ (measurable_pi_apply 0).aestronglyMeasurable]
    exact h0
  have hY1 : Q[Y 1] = 0 := by
    rw [show Q = P.map (fun ω i ↦ X i ω) from pathLaw_def P X,
      integral_map hΦ (measurable_pi_apply 1).aestronglyMeasurable]
    exact h1
  have hGY : IsGaussianProcess Y Q := hConj Q Y hY_meas hY_exch hY_pair hY0 hY1
  refine ⟨fun I ↦ ?_⟩
  have hI_meas : Measurable (fun p : ℕ → ℝ ↦ I.restrict (Y · p)) :=
    Measurable.of_eval fun i : I ↦ measurable_pi_apply i.1
  refine ⟨AEMeasurable.of_eval fun i : I ↦ hX_meas i.1, ?_⟩
  have hmap_I : P.map (fun ω ↦ I.restrict (X · ω)) = Q.map (fun p ↦ I.restrict (Y · p)) := by
    rw [show Q = P.map (fun ω i ↦ X i ω) from pathLaw_def P X,
      AEMeasurable.map_map_of_aemeasurable hI_meas.aemeasurable hΦ]
    rfl
  rw [hmap_I]
  exact (hGY.hasGaussianLaw I).isGaussian_map

/-- Unconditional proof of the boundary case $\rho = 0$: if $X$ is an infinite exchangeable
sequence and $(X_0, X_1)$ is a centered bivariate Gaussian vector with identity covariance
`equicorrMatrix 2 0`, then $X$ is a Gaussian process. -/
theorem isGaussianProcess_of_twoPoint_gaussian_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_exch : Exchangeable P X)
    (h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) 0 P) :
    IsGaussianProcess X P := by
  have := h2.isProbabilityMeasure
  obtain ⟨η, hη⟩ := (deFinetti hX_meas hX_exch).exists_directing
  have hchar_pt : ∀ t : ℝ,
      ∀ᵐ ω ∂P, charFun (η ω : Measure ℝ) t = charFun (gaussianReal 0 1) t := by
    intro t
    let φ : Ω → ℂ := fun ω ↦ charFun (η ω : Measure ℝ) t
    let r : ℝ := Real.exp (-(t ^ 2 / 2))
    have hc_eq : charFun (gaussianReal 0 1) t = (r : ℂ) := by
      rw [charFun_gaussianReal]
      simp only [r, Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
        one_mul, zero_sub, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hφ_meas : Measurable φ :=
      (measurable_probabilityMeasure_charFun t).comp hη.measurable_directing
    have hφ_norm : ∀ ω, ‖φ ω‖ ≤ 1 := fun ω ↦ norm_charFun_le_one t
    have hφ_int : Integrable φ P :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ hφ_norm)
    have h1_eq : ∫ ω, φ ω ∂P = (r : ℂ) := by
      have hinj1 : Function.Injective (fun _ : Fin 1 ↦ 0) := fun a b _ ↦ Subsingleton.elim a b
      have hcs1 := conditionallyIIDWith_charFun_sum hη hinj1 (fun _ : Fin 1 ↦ t)
      simp only [Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.prod_singleton] at hcs1
      rw [← hcs1]
      have hX0 := h2.hasLaw_coord 0
      rw [← hc_eq, ← hX0.map_eq, charFun_apply_real, integral_map hX0.aemeasurable (by fun_prop)]
      simp [Complex.ofReal_mul]
    have h2_eq : ∫ ω, φ ω * conj (φ ω) ∂P = ((r ^ 2 : ℝ) : ℂ) := by
      have hinj2 : Function.Injective (![0, 1] : Fin 2 → ℕ) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      have hcs2 := conditionallyIIDWith_charFun_sum hη hinj2 ![t, -t]
      have hprod2 : ∀ ω, (∏ j : Fin 2, charFun (η ω : Measure ℝ) (![t, -t] j)) =
          φ ω * conj (φ ω) := by
        intro ω
        rw [Fin.prod_univ_two]
        simp [φ, charFun_neg]
      have hsum2 : ∀ ω,
          Complex.exp ((∑ j : Fin 2, ![t, -t] j * X (![0, 1] j) ω : ℝ) * Complex.I) =
            Complex.exp ((t * (X 0 ω - X 1 ω) : ℝ) * Complex.I) := by
        intro ω
        rw [Fin.sum_univ_two]
        congr 2
        simp
        ring
      simp_rw [hprod2, hsum2] at hcs2
      rw [← hcs2]
      have hsub := h2.hasLaw_sub (i := 0) (j := 1) (by decide)
      have hsub_char : ∫ ω, Complex.exp ((t * (X 0 ω - X 1 ω) : ℝ) * Complex.I) ∂P =
          charFun (gaussianReal 0 (2 * (1 - (0 : ℝ))).toNNReal) t := by
        rw [← hsub.map_eq, charFun_apply_real, integral_map hsub.aemeasurable (by fun_prop)]
        simp [Complex.ofReal_mul]
      rw [hsub_char, charFun_gaussianReal]
      have h2nn : ((2 * (1 - (0 : ℝ))).toNNReal : ℝ) = 2 := by norm_num
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, h2nn]
      have hr2 : r ^ 2 = Real.exp (-(t ^ 2)) := by
        dsimp only [r]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hr2, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hnorm_sq_eq : ∀ ω, ‖φ ω - (r : ℂ)‖ ^ 2 =
        (φ ω * conj (φ ω)).re - 2 * r * (φ ω).re + r ^ 2 := by
      intro ω
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hprod_int : Integrable (fun ω ↦ φ ω * conj (φ ω)) P :=
      Integrable.of_bound
        (hφ_meas.mul (Complex.continuous_conj.measurable.comp hφ_meas)).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          rw [norm_mul, RCLike.norm_conj]
          nlinarith [hφ_norm ω, norm_nonneg (φ ω)])
    have h1_int : Integrable (fun ω ↦ (φ ω * conj (φ ω)).re) P := hprod_int.re
    have h2_int : Integrable (fun ω ↦ 2 * r * (φ ω).re) P := hφ_int.re.const_mul (2 * r)
    have h12_int : Integrable (fun ω ↦ (φ ω * conj (φ ω)).re - 2 * r * (φ ω).re) P :=
      h1_int.sub h2_int
    have h3_int : Integrable (fun _ : Ω ↦ r ^ 2) P := integrable_const (r ^ 2)
    have hsq_int : Integrable (fun ω ↦ ‖φ ω - (r : ℂ)‖ ^ 2) P := by
      simp_rw [hnorm_sq_eq]
      exact h12_int.add h3_int
    have hint0 : ∫ ω, ‖φ ω - (r : ℂ)‖ ^ 2 ∂P = 0 := by
      simp_rw [hnorm_sq_eq]
      rw [integral_add h12_int h3_int, integral_sub h1_int h2_int,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      have hre1 : ∫ ω, (φ ω).re ∂P = r := by
        have h := congrArg RCLike.re h1_eq
        rw [← integral_re hφ_int] at h
        change ∫ ω, (φ ω).re ∂P = ((r : ℂ)).re at h
        rwa [Complex.ofReal_re] at h
      have hre2 : ∫ ω, (φ ω * conj (φ ω)).re ∂P = r ^ 2 := by
        have h := congrArg RCLike.re h2_eq
        rw [← integral_re hprod_int] at h
        change ∫ ω, (φ ω * conj (φ ω)).re ∂P = (((r ^ 2 : ℝ) : ℂ)).re at h
        rwa [Complex.ofReal_re] at h
      rw [hre1, hre2]
      ring
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hsq_int).mp hint0
    filter_upwards [hae0] with ω hω
    rw [hc_eq]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  have hae_rat : ∀ᵐ ω ∂P, ∀ q : ℚ,
      charFun (η ω : Measure ℝ) (q : ℝ) = charFun (gaussianReal 0 1) (q : ℝ) :=
    ae_all_iff.mpr fun q ↦ hchar_pt (q : ℝ)
  have hrepr : ∀ᵐ ω ∂P,
      (η ω : Measure ℝ) = Measure.dirac ((fun _ : Ω ↦ (0 : ℝ)) ω) ∗ gaussianReal 0 1 := by
    filter_upwards [hae_rat] with ω hω
    have hfun : charFun (η ω : Measure ℝ) = charFun (gaussianReal 0 1) :=
      Continuous.ext_on Rat.denseRange_cast continuous_charFun continuous_charFun
        (by rintro _ ⟨q, rfl⟩; exact hω q)
    rw [Measure.ext_of_charFun hfun]
    simp
  have hM0 : HasLaw (fun _ : Ω ↦ (0 : ℝ)) (gaussianReal 0 (0 : ℝ).toNNReal) P := by
    simpa using hasLaw_dirac_of_ae_eq (P := P) (X := fun _ : Ω ↦ (0 : ℝ)) (x := 0) EventuallyEq.rfl
  exact isGaussianProcess_of_directing_eq_dirac_conv_gaussian hη hM0.hasGaussianLaw hrepr

/-- Unconditional proof of the boundary case $\rho = 1$: if $X$ is an infinite exchangeable
sequence and $(X_0, X_1)$ is a centered bivariate Gaussian vector with all-ones covariance
`equicorrMatrix 2 1`, then $X$ is a Gaussian process. -/
theorem isGaussianProcess_of_twoPoint_gaussian_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_exch : Exchangeable P X)
    (h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) 1 P) :
    IsGaussianProcess X P := by
  have := h2.isProbabilityMeasure
  have hsub01 : HasLaw (fun ω ↦ X 0 ω - X 1 ω) (Measure.dirac 0) P := by
    simpa using h2.hasLaw_sub (i := 0) (j := 1) (by decide)
  have hC : Contractable P X := hX_exch.contractable hX_meas
  have hXn : ∀ n : ℕ, (fun _ : ℕ ↦ X 0) n =ᵐ[P] X n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact EventuallyEq.rfl
    · have hpair := hC.identDistrib_pair (hX_meas 0) (hX_meas n) (hX_meas 0) (hX_meas 1)
        hn zero_lt_one
      have hsub_id : IdentDistrib (fun ω ↦ X 0 ω - X n ω) (fun ω ↦ X 0 ω - X 1 ω) P P :=
        hpair.comp (measurable_fst.sub measurable_snd)
      have hsub0n : HasLaw (fun ω ↦ X 0 ω - X n ω) (Measure.dirac 0) P :=
        hsub_id.symm.hasLaw hsub01
      filter_upwards [hsub0n.ae_eq_of_dirac] with ω hω
      linarith [hω]
  have hconst : IsGaussianProcess (fun _ : ℕ ↦ X 0) P :=
    ⟨fun I ↦ by
      let L : ℝ →L[ℝ] I → ℝ := ContinuousLinearMap.pi fun _ : I ↦ ContinuousLinearMap.id ℝ ℝ
      simpa [L, Finset.restrict_def] using (h2.hasGaussianLaw_coord 0).map_fun L⟩
  exact hconst.congr hXn

end ConjectureAndBoundaries

/-! ### 5. Canonical correlated Gaussian exchangeable process -/

section CorrelatedWitness

/-- Canonical sample space $\mathbb{R} \times \mathbb{N}^{\mathbb{R}}$ carrying a latent common
Gaussian factor and an independent sequence of idiosyncratic Gaussian innovations. -/
abbrev CorrelatedSample : Type := ℝ × (ℕ → ℝ)

/-- Canonical product probability measure $\gamma_\rho \otimes \gamma_{1-\rho}^{\otimes \mathbb{N}}$
on `CorrelatedSample`. -/
noncomputable def correlatedMeasure (ρ : ℝ) : Measure CorrelatedSample :=
  (gaussianReal 0 ρ.toNNReal).prod
    (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 (1 - ρ).toNNReal)

/-- Definitional unfolding of `correlatedMeasure`. -/
theorem correlatedMeasure_def (ρ : ℝ) :
    correlatedMeasure ρ =
      (gaussianReal 0 ρ.toNNReal).prod
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 (1 - ρ).toNNReal) := by
  rfl

/-- Coordinate process $X_n(\omega) = \omega_1 + \omega_{2,n}$ on `CorrelatedSample`. -/
def correlatedProcess (n : ℕ) (ω : CorrelatedSample) : ℝ :=
  ω.1 + ω.2 n

/-- Definitional unfolding of `correlatedProcess`. -/
theorem correlatedProcess_def (n : ℕ) :
    correlatedProcess n = fun ω : CorrelatedSample ↦ ω.1 + ω.2 n := by
  rfl

@[simp, grind =]
theorem correlatedProcess_apply (n : ℕ) (ω : CorrelatedSample) :
    correlatedProcess n ω = ω.1 + ω.2 n := by
  rfl

/-- Directing random probability measure $\eta(\omega) = \mathcal{N}(\omega_1, 1 - \rho)$ for
`correlatedProcess`. -/
noncomputable def correlatedDirecting (ρ : ℝ) (ω : CorrelatedSample) :
    ProbabilityMeasure ℝ :=
  ⟨gaussianReal ω.1 (1 - ρ).toNNReal, inferInstance⟩

/-- Definitional unfolding of `correlatedDirecting`. -/
theorem correlatedDirecting_def (ρ : ℝ) (ω : CorrelatedSample) :
    correlatedDirecting ρ ω = ⟨gaussianReal ω.1 (1 - ρ).toNNReal, inferInstance⟩ := by
  rfl

@[simp, grind =]
theorem coe_correlatedDirecting (ρ : ℝ) (ω : CorrelatedSample) :
    (correlatedDirecting ρ ω : Measure ℝ) = gaussianReal ω.1 (1 - ρ).toNNReal := by
  rfl

/-- `correlatedMeasure ρ` is a probability measure for every real parameter $\rho$. -/
instance instIsProbabilityMeasureCorrelatedMeasure (ρ : ℝ) :
    IsProbabilityMeasure (correlatedMeasure ρ) := by
  rw [correlatedMeasure_def]
  infer_instance

private theorem hasLaw_fst_correlatedMeasure (ρ : ℝ) :
    HasLaw (Prod.fst : CorrelatedSample → ℝ) (gaussianReal 0 ρ.toNNReal)
      (correlatedMeasure ρ) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by
    rw [correlatedMeasure_def]
    exact Measure.fst_prod

/-- Under `correlatedMeasure ρ`, the sequence `correlatedProcess` is conditionally independent and
identically distributed given `correlatedDirecting ρ`. -/
theorem conditionallyIIDWith_correlatedProcess (ρ : ℝ) :
    ConditionallyIIDWith (correlatedMeasure ρ) correlatedProcess (correlatedDirecting ρ) := by
  let P_fam : ℝ → ProbabilityMeasure ℝ :=
    fun m ↦ ⟨gaussianReal m (1 - ρ).toNNReal, inferInstance⟩
  have hP_meas : Measurable P_fam :=
    (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)).subtype_mk
  let φ : CorrelatedSample → ℝ × (ℕ → ℝ) := fun ω ↦ (ω.1, fun n ↦ ω.1 + ω.2 n)
  have hφ : Measurable φ :=
    measurable_fst.prodMk
      (Measurable.of_eval fun n ↦ measurable_fst.add ((measurable_pi_apply n).comp measurable_snd))
  have hmap : (correlatedMeasure ρ).map φ =
      iidMixtureLaw (gaussianReal 0 ρ.toNNReal) P_fam := by
    rw [correlatedMeasure_def]
    exact Measure.map_prod_infinitePi_eq_iidMixtureLaw
      (gaussianReal 0 (1 - ρ).toNNReal) measurable_add fun m ↦ by
        simp [P_fam, gaussianReal_map_const_add]
  have hiid : ConditionallyIIDWith ((correlatedMeasure ρ).map φ)
      (fun n q ↦ q.2 n) (fun q ↦ P_fam q.1) := by
    rw [hmap]
    exact conditionallyIIDWith_iidMixtureLaw hP_meas
  exact ConditionallyIIDWith.of_map hφ hiid

/-- `correlatedProcess` is an infinite exchangeable sequence under `correlatedMeasure ρ`. -/
theorem exchangeable_correlatedProcess (ρ : ℝ) :
    Exchangeable (correlatedMeasure ρ) correlatedProcess :=
  (conditionallyIIDWith_correlatedProcess ρ).exchangeable

/-- Every fiber of `correlatedDirecting ρ` is an infinitely divisible probability measure on
$\mathbb{R}$. -/
theorem isInfinitelyDivisible_correlatedDirecting (ρ : ℝ) (ω : CorrelatedSample) :
    IsInfinitelyDivisible (correlatedDirecting ρ ω : Measure ℝ) :=
  gaussianReal_isInfinitelyDivisible ω.1 (1 - ρ).toNNReal

/-- `correlatedProcess` is a Gaussian process under `correlatedMeasure ρ`. -/
theorem isGaussianProcess_correlatedProcess (ρ : ℝ) :
    IsGaussianProcess correlatedProcess (correlatedMeasure ρ) := by
  refine isGaussianProcess_of_directing_eq_gaussianReal
    (conditionallyIIDWith_correlatedProcess ρ) (hasLaw_fst_correlatedMeasure ρ)
    (ae_of_all _ fun ω ↦ ?_)
  simp

/-- For $\rho \in [0, 1]$ and every $r \in \mathbb{N}$, the $r$-tuple
$(X_0, \dots, X_{r-1})$ of `correlatedProcess` satisfies `HasEquicorrGaussianLaw` with parameter
$\rho$ under `correlatedMeasure ρ`. -/
theorem hasEquicorrGaussianLaw_correlatedProcess {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    HasEquicorrGaussianLaw (fun i : Fin r ↦ correlatedProcess i) ρ (correlatedMeasure ρ) := by
  refine hasEquicorrGaussianLaw_of_directing_eq_gaussianReal
    (conditionallyIIDWith_correlatedProcess ρ) hρ (hasLaw_fst_correlatedMeasure ρ)
    (ae_of_all _ fun ω ↦ ?_) r
  simp

/-- Intended-domain non-degeneracy of the canonical correlated Gaussian process at $\rho = 1 / 2$:
the first two coordinates have covariance $1 / 2$ (hence are not uncorrelated), are not almost
surely equal, and the directing measure is not almost surely constant. -/
theorem correlatedProcess_nondegenerate_half :
    cov[correlatedProcess 0, correlatedProcess 1; correlatedMeasure (1 / 2)] = 1 / 2 ∧
      ¬ (correlatedProcess 0 =ᵐ[correlatedMeasure (1 / 2)] correlatedProcess 1) ∧
      ¬ (∃ ν₀ : ProbabilityMeasure ℝ,
          correlatedDirecting (1 / 2) =ᵐ[correlatedMeasure (1 / 2)] fun _ ↦ ν₀) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hEq2 := hasEquicorrGaussianLaw_correlatedProcess h12 2
  refine ⟨?_, ?_, ?_⟩
  · exact hEq2.cov_eq_of_ne (i := 0) (j := 1) (by decide)
  · intro heq
    have hsub_ae :
        (fun ω ↦ correlatedProcess 0 ω - correlatedProcess 1 ω) =ᵐ[correlatedMeasure (1 / 2)]
          (0 : CorrelatedSample → ℝ) := by
      filter_upwards [heq] with ω hω
      change correlatedProcess 0 ω - correlatedProcess 1 ω = 0
      rw [hω, sub_self]
    have hvar0 :
        Var[fun ω ↦ correlatedProcess 0 ω - correlatedProcess 1 ω;
          correlatedMeasure (1 / 2)] = 0 := by
      rw [variance_congr hsub_ae, variance_zero]
    have hsub_law :
        HasLaw (fun ω ↦ correlatedProcess 0 ω - correlatedProcess 1 ω)
          (gaussianReal 0 (2 * (1 - (1 / 2 : ℝ))).toNNReal) (correlatedMeasure (1 / 2)) :=
      hEq2.hasLaw_sub (i := 0) (j := 1) (by decide)
    have hvar1 :
        Var[fun ω ↦ correlatedProcess 0 ω - correlatedProcess 1 ω;
          correlatedMeasure (1 / 2)] = 1 := by
      rw [hsub_law.variance_eq, variance_id_gaussianReal]
      norm_num
    linarith
  · rintro ⟨ν₀, hν₀⟩
    let m₀ : ℝ := ∫ x, x ∂(ν₀ : Measure ℝ)
    have hfst_ae :
        (Prod.fst : CorrelatedSample → ℝ) =ᵐ[correlatedMeasure (1 / 2)] fun _ ↦ m₀ := by
      filter_upwards [hν₀] with ω hω
      have hmean := congrArg (fun p : ProbabilityMeasure ℝ ↦ ∫ x, x ∂(p : Measure ℝ)) hω
      simpa [m₀] using hmean
    have hvar_fst0 : Var[Prod.fst; correlatedMeasure (1 / 2)] = 0 := by
      rw [variance_congr hfst_ae]
      have hconst :
          (fun _ : CorrelatedSample ↦ m₀) = fun ω ↦ (0 : CorrelatedSample → ℝ) ω + m₀ := by
        ext ω
        simp
      rw [hconst, variance_add_const aestronglyMeasurable_zero m₀, variance_zero]
    have hfst_law := hasLaw_fst_correlatedMeasure (1 / 2)
    have hvar_fst_half : Var[Prod.fst; correlatedMeasure (1 / 2)] = 1 / 2 := by
      rw [hfst_law.variance_eq, variance_id_gaussianReal]
      norm_num
    linarith

end CorrelatedWitness

end Papers.arxiv_2606_18654
