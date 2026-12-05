module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashun Jin, Zheng Tracy Ke, Jingming Wang,
   "Applications of Royen's Gaussian Correlation Inequality in high-dimensional testing",
   arXiv:2610.15188, https://arxiv.org/abs/2610.15188. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianComparison.SimplexConjectures
public import PaperLib.Probability.GaussianComparison.SimplexLowDim
public import Papers.arxiv_2610_15188.ModelAndTests

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# One-Sided Max-Type Test, Simplex Conjecture Bridges, and Correlation Families

This module formalizes the one-sided max-type global testing analysis, the bridge to canonical
spherical-simplex conjectures, and the parametric correlation families and numerical-illustration
benchmarks from Sections 1, 2, 4, and the Appendix of Jin, Ke, and Wang, *Applications of Royen's
Gaussian Correlation Inequality in high-dimensional testing* (`arXiv:2610.15188`).

Unconditional results are proved under standard Lean axioms, including Slepian's comparison for
nonnegative correlation matrices, a negative-correlation separation witness on `Fin 2`, continuity
and threshold existence for the regular-simplex null distribution, the conjecture-implication
bridges, unconditional `n = 2` and `n = 3` one-sided Type I error bounds, and
positive-semidefiniteness/definiteness of the Section 4 correlation families.
General one-sided Type I error control for arbitrary correlation matrices assumes
`ProbabilityTheory.OneSidedGaussianMaxConjecture n` explicitly, matching the source paper.

## Main declarations

- `Papers.arxiv_2610_15188.oneSidedTypeIError`,
  `Papers.arxiv_2610_15188.oneSidedTypeIError_eq_one_sub_cdf`,
  `Papers.arxiv_2610_15188.oneSidedTypeIError_eq_real_le`:
  one-sided max-type Type I error and boundary equivalence between strict and non-strict rejection.
- `Papers.arxiv_2610_15188.oneSidedMaxCdf_le_of_entrywise_le`,
  `Papers.arxiv_2610_15188.oneSidedMaxCdf_one_le_of_nonneg`,
  `Papers.arxiv_2610_15188.HasGaussianLaw.oneSidedMax_le_of_nonneg`,
  `Papers.arxiv_2610_15188.oneSidedMaxCdf_neg_corr_witness`:
  nonnegative Slepian one-sided comparison bounds (both matrix and random-vector forms) and the
  `Fin 2` regular-simplex witness showing failure under negative correlation.
- `Papers.arxiv_2610_15188.oneSidedGaussianMaxConjecture_iff_oneSidedMaxCdf`,
  `Papers.arxiv_2610_15188.oneSidedGaussianMax_of_sphericalCapCovering`,
  `Papers.arxiv_2610_15188.oneSidedGaussianMax_of_simplexSphericalOrder`,
  `Papers.arxiv_2610_15188.simplexMeanWidth_of_simplexSphericalOrder`,
  `Papers.arxiv_2610_15188.weakSimplex_of_simplexSphericalOrder`:
  bridges between the paper's notation and canonical spherical-simplex conjectures.
- `Papers.arxiv_2610_15188.continuous_oneSidedMaxCdf`,
  `Papers.arxiv_2610_15188.tendsto_oneSidedMaxCdf_atTop`,
  `Papers.arxiv_2610_15188.oneSidedMaxCdf_regularSimplex_eq_zero_of_nonpos`,
  `Papers.arxiv_2610_15188.oneSidedRegularThreshold`,
  `Papers.arxiv_2610_15188.oneSidedTest_typeIError_le`,
  `Papers.arxiv_2610_15188.oneSidedTest_typeIError_regularSimplex`,
  `Papers.arxiv_2610_15188.HasGaussianLaw.oneSidedTest_typeIError_le`,
  `Papers.arxiv_2610_15188.oneSidedTest_typeIError_le_two`,
  `Papers.arxiv_2610_15188.oneSidedTest_typeIError_le_three`:
  continuity of `oneSidedMaxCdf`, positive calibration threshold for `regularSimplexCorrMatrix n`,
  conditional level-`α` one-sided Type I error bounds, and unconditional `n = 2, 3` bounds.
- `Papers.arxiv_2610_15188.equicorrMatrix`,
  `Papers.arxiv_2610_15188.ar1CorrMatrix`,
  `Papers.arxiv_2610_15188.twoBlockEquicorrMatrix`,
  `Papers.arxiv_2610_15188.section4_fin5_corrMatrices_benchmark`,
  `Papers.arxiv_2610_15188.section4_fin50_corrMatrices_benchmark`:
  parametric equicorrelation, signed AR(1), and two-block equicorrelation matrices with their
  Section 4 benchmark instantiations at `n = 5` and `n = 50`.

## Source correspondence

- `GCI_arXiv.tex` (`arXiv:2610.15188`), Sections 1, 2, 4, Appendix:
  - Section 2 (`\ref{cdf1}`): `oneSidedTypeIError`, `oneSidedMaxCdf_le_of_entrywise_le`,
    `oneSidedMaxCdf_one_le_of_nonneg`, `HasGaussianLaw.oneSidedMax_le_of_nonneg`,
    `oneSidedMaxCdf_neg_corr_witness`.
  - Section 2 (`\ref{conj1}`, `\ref{conj2}`, SCC, SMW, WS) and Appendix (`\ref{sec:appen}`):
    `oneSidedGaussianMaxConjecture_iff_oneSidedMaxCdf`,
    `oneSidedMaxCdf_regularSimplex_le_of_conjecture`,
    `oneSidedGaussianMax_of_sphericalCapCovering`, `oneSidedGaussianMax_of_simplexSphericalOrder`,
    `simplexMeanWidth_of_simplexSphericalOrder`, `weakSimplex_of_simplexSphericalOrder`,
    `oneSidedTest_typeIError_le_two`, `oneSidedTest_typeIError_le_three`.
  - Section 2 (`\ref{one-sided-test}`, `\ref{thm:Slepian}`): `continuous_oneSidedMaxCdf`,
    `tendsto_oneSidedMaxCdf_atTop`, `oneSidedMaxCdf_regularSimplex_eq_zero_of_nonpos`,
    `oneSidedRegularThreshold`, `oneSidedRegularThreshold_pos`,
    `oneSidedMaxCdf_regularSimplex_threshold`, `exists_oneSidedRegularThreshold`,
    `oneSidedTest_typeIError_le`, `oneSidedTest_typeIError_regularSimplex`,
    `HasGaussianLaw.oneSidedTest_typeIError_le`.
  - Section 4 (`n = 5`, `n = 50` correlation structures): `equicorrMatrix`, `ar1CorrMatrix`,
    `twoBlockEquicorrMatrix`, `section4_fin5_corrMatrices_benchmark`,
    `section4_fin50_corrMatrices_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_15188

/-! ### 1. One-Sided Max-Type Error and Nonnegative Slepian Bound -/

section OneSidedSlepian

/-- Type I error probability `P(t < max_i Z_i)` of the one-sided max-type test under the
centered multivariate Gaussian law `N(0, S)`. -/
def oneSidedTypeIError (n : ℕ) (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (multivariateGaussian 0 S).real {z | t < oneSidedMaxStat z.ofLp}

/-- Definitional unfolding of `oneSidedTypeIError`. -/
theorem oneSidedTypeIError_def (n : ℕ) (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    oneSidedTypeIError n t S = (multivariateGaussian 0 S).real {z | t < oneSidedMaxStat z.ofLp} :=
  rfl

/-- `oneSidedTypeIError` equals `1 - oneSidedMaxCdf n t S`. -/
theorem oneSidedTypeIError_eq_one_sub_cdf (n : ℕ) (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    oneSidedTypeIError n t S = 1 - oneSidedMaxCdf n t S := by
  rw [oneSidedTypeIError_def, multivariateGaussian_real_lt_oneSidedMaxStat]

/-- `oneSidedTypeIError` is always nonnegative. -/
theorem oneSidedTypeIError_nonneg (n : ℕ) (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ oneSidedTypeIError n t S :=
  measureReal_nonneg

/-- `oneSidedTypeIError` is always at most `1`. -/
theorem oneSidedTypeIError_le_one (n : ℕ) (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    oneSidedTypeIError n t S ≤ 1 :=
  measureReal_le_one

/-- `oneSidedTypeIError` is antitone in the rejection threshold `t`. -/
theorem oneSidedTypeIError_antitone (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Antitone fun t ↦ oneSidedTypeIError n t S := fun _ _ hxy ↦
  measureReal_mono fun _ hz ↦ hxy.trans_lt hz

/-- For `1 ≤ n` and any correlation matrix `S`, the non-strict rejection probability
`P(t ≤ max_i Z_i)` equals `oneSidedTypeIError n t S`. -/
theorem oneSidedTypeIError_eq_real_le {n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) (t : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {z | t ≤ oneSidedMaxStat z.ofLp} =
      oneSidedTypeIError n t S := by
  rw [measureReal_def, multivariateGaussian_oneSidedMaxStat_ge_eq_gt hn hS t,
    ← measureReal_def, oneSidedTypeIError_def]

/-- Slepian's comparison for `oneSidedMaxCdf` under positive semidefinite matrices with equal
diagonals and entrywise inequality `S₁ i j ≤ S₂ i j` (valid for all `n : ℕ`). -/
theorem oneSidedMaxCdf_le_of_posSemidef_entrywise_le {n : ℕ} (x : ℝ)
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hdiag : ∀ i, S₁ i i = S₂ i i) (hle : ∀ i j, S₁ i j ≤ S₂ i j) :
    oneSidedMaxCdf n x S₁ ≤ oneSidedMaxCdf n x S₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hS : S₁ = S₂ := Subsingleton.elim _ _
    subst hS
    exact le_rfl
  · have hset : {z : EuclideanSpace ℝ (Fin n) | oneSidedMaxStat z.ofLp ≤ x} =
        {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ x} := by
      ext z
      simp only [mem_ofPred_eq, oneSidedMaxStat_le_iff hn]
    rw [oneSidedMaxCdf_def, oneSidedMaxCdf_def, hset]
    exact multivariateGaussian_real_le_of_entrywise_le 0 hS₁ hS₂ hdiag hle (fun _ ↦ x)

/-- Slepian's comparison for `oneSidedMaxCdf`: for correlation matrices `S₁, S₂` with
`∀ i j, S₁ i j ≤ S₂ i j`, `oneSidedMaxCdf n x S₁ ≤ oneSidedMaxCdf n x S₂`. -/
theorem oneSidedMaxCdf_le_of_entrywise_le {n : ℕ} (x : ℝ)
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : IsCorrelationMatrix S₁)
    (hS₂ : IsCorrelationMatrix S₂) (hle : ∀ i j, S₁ i j ≤ S₂ i j) :
    oneSidedMaxCdf n x S₁ ≤ oneSidedMaxCdf n x S₂ :=
  oneSidedMaxCdf_le_of_posSemidef_entrywise_le x hS₁.posSemidef hS₂.posSemidef
    (fun i ↦ by rw [hS₁.diag_eq_one i, hS₂.diag_eq_one i]) hle

/-- Slepian's one-sided comparison for nonnegative correlation matrices: if `S` is a correlation
matrix with `∀ i j, 0 ≤ S i j`, then `oneSidedMaxCdf n x 1 ≤ oneSidedMaxCdf n x S`. -/
theorem oneSidedMaxCdf_one_le_of_nonneg {n : ℕ} (x : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) (hnonneg : ∀ i j, 0 ≤ S i j) :
    oneSidedMaxCdf n x 1 ≤ oneSidedMaxCdf n x S := by
  refine oneSidedMaxCdf_le_of_entrywise_le x isCorrelationMatrix_one hS fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [hS.diag_eq_one i]
  · simp [Matrix.one_apply_ne hij, hnonneg i j]

/-- Under any entrywise nonnegative correlation matrix `S`, the strict one-sided Type I error is at
most the independent Type I error `oneSidedTypeIError n t 1`. -/
theorem oneSidedTypeIError_le_of_nonneg {n : ℕ} (t : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) (hnonneg : ∀ i j, 0 ≤ S i j) :
    oneSidedTypeIError n t S ≤ oneSidedTypeIError n t 1 := by
  rw [oneSidedTypeIError_eq_one_sub_cdf, oneSidedTypeIError_eq_one_sub_cdf]
  linarith [oneSidedMaxCdf_one_le_of_nonneg t hS hnonneg]

/-- Non-strict rejection version of `oneSidedTypeIError_le_of_nonneg` for `1 ≤ n`. -/
theorem oneSidedTypeIError_le_nonStrict_of_nonneg {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (hnonneg : ∀ i j, 0 ≤ S i j) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {z | t ≤ oneSidedMaxStat z.ofLp} ≤
      oneSidedTypeIError n t 1 := by
  rw [oneSidedTypeIError_eq_real_le hn hS t]
  exact oneSidedTypeIError_le_of_nonneg t hS hnonneg

private lemma hasGaussianLaw_map_toLp_eq_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Z : Ω → Fin n → ℝ} (hZ : HasGaussianLaw Z P)
    (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0) (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, IsCorrelationMatrix S ∧
      (∀ i j, S i j = cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P]) ∧
      P.map (fun ω ↦ WithLp.toLp 2 (Z ω)) = multivariateGaussian 0 S := by
  have hP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hΦ : HasGaussianLaw Φ P := hZ.toLp_pi 2
  have : IsGaussian (P.map Φ) := hΦ.isGaussian_map
  let S : Matrix (Fin n) (Fin n) ℝ := TauCeti.covMatrix (P.map Φ)
  have hS_psd : S.PosSemidef := TauCeti.posSemidef_covMatrix (P.map Φ) IsGaussian.memLp_two_id
  have hcov (i j : Fin n) : S i j = cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] := by
    dsimp only [S]
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hΦ.aemeasurable]
    rfl
  have hdiag (i : Fin n) : S i i = 1 := by
    rw [hcov i i, covariance_self (hZ.eval i).aemeasurable]
    exact hvar i
  have hS : IsCorrelationMatrix S := ⟨hS_psd, hdiag⟩
  refine ⟨S, hS, hcov, IsGaussian.ext ?_ ?_⟩
  · rw [integral_id_multivariateGaussian']
    ext i
    have hi : (∫ x : EuclideanSpace ℝ (Fin n), x ∂(P.map Φ)) i =
        ∫ x : EuclideanSpace ℝ (Fin n), x i ∂(P.map Φ) := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm
        (IsGaussian.integrable_id (μ := P.map Φ))).symm
    change (∫ x : EuclideanSpace ℝ (Fin n), x ∂(P.map Φ)) i = 0
    rw [hi, integral_map hΦ.aemeasurable (by fun_prop)]
    exact hmean i
  · ext u v
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map Φ) IsGaussian.memLp_two_id u v,
      covarianceBilin_multivariateGaussian hS_psd]
    simp only [S, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply]
    exact dotProduct_comm (TauCeti.covMatrix (P.map Φ) *ᵥ v.ofLp) u.ofLp

/-- Random-vector form of the nonnegative one-sided Slepian CDF comparison on an arbitrary
probability space `Ω`: if `Z : Ω → Fin n → ℝ` is centered jointly Gaussian with unit coordinate
variances and nonnegative pairwise covariances, then `oneSidedMaxCdf n x 1 ≤ P(max_i Z_i ≤ x)`. -/
theorem HasGaussianLaw.oneSidedMax_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Z : Ω → Fin n → ℝ}
    (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1)
    (hcov : ∀ i j, 0 ≤ cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P]) (x : ℝ) :
    oneSidedMaxCdf n x 1 ≤ P.real {ω | oneSidedMaxStat (Z ω) ≤ x} := by
  obtain ⟨S, hS, hScov, hmap⟩ := hasGaussianLaw_map_toLp_eq_multivariateGaussian hZ hmean hvar
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hΦ : HasGaussianLaw Φ P := hZ.toLp_pi 2
  let A : Set (EuclideanSpace ℝ (Fin n)) := {z | oneSidedMaxStat z.ofLp ≤ x}
  have hA_meas : MeasurableSet A :=
    (isClosed_le (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))
      continuous_const).measurableSet
  have hpre : {ω | oneSidedMaxStat (Z ω) ≤ x} = Φ ⁻¹' A := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ.aemeasurable hA_meas,
    hmap, ← measureReal_def, ← oneSidedMaxCdf_def]
  exact oneSidedMaxCdf_one_le_of_nonneg x hS fun i j ↦ by rw [hScov i j]; exact hcov i j

/-- Random-vector Type I error bound under nonnegative covariances on an arbitrary probability
space `Ω`: `P(t < max_i Z_i) ≤ oneSidedTypeIError n t 1`. -/
theorem HasGaussianLaw.oneSidedTypeIError_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Z : Ω → Fin n → ℝ}
    (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1)
    (hcov : ∀ i j, 0 ≤ cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P]) (t : ℝ) :
    P.real {ω | t < oneSidedMaxStat (Z ω)} ≤ oneSidedTypeIError n t 1 := by
  obtain ⟨S, hS, hScov, hmap⟩ := hasGaussianLaw_map_toLp_eq_multivariateGaussian hZ hmean hvar
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hΦ : HasGaussianLaw Φ P := hZ.toLp_pi 2
  let A : Set (EuclideanSpace ℝ (Fin n)) := {z | t < oneSidedMaxStat z.ofLp}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const
      (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))).measurableSet
  have hpre : {ω | t < oneSidedMaxStat (Z ω)} = Φ ⁻¹' A := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ.aemeasurable hA_meas,
    hmap, ← measureReal_def, ← oneSidedTypeIError_def]
  exact arxiv_2610_15188.oneSidedTypeIError_le_of_nonneg t hS
    fun i j ↦ by rw [hScov i j]; exact hcov i j

/-- Non-strict rejection random-vector Type I error bound under nonnegative covariances for `1 ≤ n`:
`P(t ≤ max_i Z_i) ≤ oneSidedTypeIError n t 1`. -/
theorem HasGaussianLaw.oneSidedTypeIError_le_nonStrict_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {Z : Ω → Fin n → ℝ}
    (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1)
    (hcov : ∀ i j, 0 ≤ cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P]) (t : ℝ) :
    P.real {ω | t ≤ oneSidedMaxStat (Z ω)} ≤ oneSidedTypeIError n t 1 := by
  obtain ⟨S, hS, hScov, hmap⟩ := hasGaussianLaw_map_toLp_eq_multivariateGaussian hZ hmean hvar
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hΦ : HasGaussianLaw Φ P := hZ.toLp_pi 2
  let A : Set (EuclideanSpace ℝ (Fin n)) := {z | t ≤ oneSidedMaxStat z.ofLp}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const
      (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))).measurableSet
  have hpre : {ω | t ≤ oneSidedMaxStat (Z ω)} = Φ ⁻¹' A := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ.aemeasurable hA_meas,
    hmap, ← measureReal_def]
  exact arxiv_2610_15188.oneSidedTypeIError_le_nonStrict_of_nonneg hn t hS
    fun i j ↦ by rw [hScov i j]; exact hcov i j

/-- Counterexample showing that the independent one-sided CDF lower bound fails when negative
correlations are allowed: for `S = regularSimplexCorrMatrix 2` (`S 0 1 = -1`),
`oneSidedMaxCdf 2 0 S = 0 < 1 / 4 = oneSidedMaxCdf 2 0 1`. -/
theorem oneSidedMaxCdf_neg_corr_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := regularSimplexCorrMatrix 2
    IsCorrelationMatrix S ∧ S 0 1 = -1 ∧
      oneSidedMaxCdf 2 0 S = 0 ∧ oneSidedMaxCdf 2 0 1 = 1 / 4 ∧
      oneSidedMaxCdf 2 0 S < oneSidedMaxCdf 2 0 1 := by
  intro S
  have hS : IsCorrelationMatrix S := isCorrelationMatrix_regularSimplexCorrMatrix 2
  have h01 : S 0 1 = -1 := by
    simp [S, regularSimplexCorrMatrix_apply]
    norm_num
  have hcdfS : oneSidedMaxCdf 2 0 S = 0 := by
    have hset : {z : EuclideanSpace ℝ (Fin 2) | oneSidedMaxStat z.ofLp ≤ 0} =
        {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ≤ 0} := by
      ext z
      simp only [mem_ofPred_eq, oneSidedMaxStat_le_iff (by norm_num : 1 ≤ 2)]
    rw [oneSidedMaxCdf_def, measureReal_def, hset,
      multivariateGaussian_regularSimplexCorrMatrix_nonpos (by norm_num) le_rfl,
      ENNReal.toReal_zero]
  have hcdf1 : oneSidedMaxCdf 2 0 1 = 1 / 4 := by
    rw [oneSidedMaxCdf_one_eq_cdf_pow (by norm_num) 0,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  refine ⟨hS, h01, hcdfS, hcdf1, ?_⟩
  rw [hcdfS, hcdf1]
  norm_num

end OneSidedSlepian

/-! ### 2. Spherical-Simplex Conjecture Bridges -/

section ConjectureBridges

/-- Equivalence between `OneSidedGaussianMaxConjecture n` and its formulation in terms of
`oneSidedMaxCdf`. -/
theorem oneSidedGaussianMaxConjecture_iff_oneSidedMaxCdf (n : ℕ) :
    OneSidedGaussianMaxConjecture n ↔
      (2 ≤ n → ∀ (S : Matrix (Fin n) (Fin n) ℝ), IsCorrelationMatrix S → ∀ x : ℝ,
        oneSidedMaxCdf n x (regularSimplexCorrMatrix n) ≤ oneSidedMaxCdf n x S) := by
  rw [oneSidedGaussianMaxConjecture_iff]
  refine forall_congr' fun hn ↦ ?_
  have hn1 : 1 ≤ n := by omega
  refine forall₃_congr fun S _ x ↦ ?_
  have hset : {z : EuclideanSpace ℝ (Fin n) | oneSidedMaxStat z.ofLp ≤ x} =
      {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ x} := by
    ext z
    simp only [mem_ofPred_eq, oneSidedMaxStat_le_iff hn1]
  rw [oneSidedMaxCdf_def, oneSidedMaxCdf_def, hset, measureReal_def, measureReal_def]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).symm

/-- Direct `oneSidedMaxCdf` comparison from `OneSidedGaussianMaxConjecture n`. -/
theorem oneSidedMaxCdf_regularSimplex_le_of_conjecture {n : ℕ} (hn : 2 ≤ n)
    (hConj : OneSidedGaussianMaxConjecture n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) (x : ℝ) :
    oneSidedMaxCdf n x (regularSimplexCorrMatrix n) ≤ oneSidedMaxCdf n x S :=
  (oneSidedGaussianMaxConjecture_iff_oneSidedMaxCdf n).mp hConj hn S hS x

/-- `SphericalCapCoveringConjecture n` implies `SimplexSphericalOrderConjecture n`. -/
theorem simplexSphericalOrder_of_sphericalCapCovering {n : ℕ}
    (hSCC : SphericalCapCoveringConjecture n) : SimplexSphericalOrderConjecture n :=
  (sphericalCapCoveringConjecture_iff_simplexSphericalOrderConjecture n).mp hSCC

/-- `SphericalCapCoveringConjecture n` implies `OneSidedGaussianMaxConjecture n`. -/
theorem oneSidedGaussianMax_of_sphericalCapCovering {n : ℕ}
    (hSCC : SphericalCapCoveringConjecture n) : OneSidedGaussianMaxConjecture n :=
  (simplexSphericalOrder_of_sphericalCapCovering hSCC).oneSidedGaussianMax

/-- `SimplexSphericalOrderConjecture n` implies `OneSidedGaussianMaxConjecture n`. -/
theorem oneSidedGaussianMax_of_simplexSphericalOrder {n : ℕ}
    (hSSO : SimplexSphericalOrderConjecture n) : OneSidedGaussianMaxConjecture n :=
  hSSO.oneSidedGaussianMax

/-- `SimplexSphericalOrderRigidityConjecture n` implies `OneSidedGaussianMaxConjecture n`. -/
theorem oneSidedGaussianMax_of_simplexSphericalOrderRigidity {n : ℕ}
    (hRig : SimplexSphericalOrderRigidityConjecture n) : OneSidedGaussianMaxConjecture n :=
  ((simplexSphericalOrderConjecture_iff_rigidity n).mpr hRig).oneSidedGaussianMax

/-- `SimplexSphericalOrderConjecture n` implies `SimplexMeanWidthConjecture n`. -/
theorem simplexMeanWidth_of_simplexSphericalOrder {n : ℕ}
    (hSSO : SimplexSphericalOrderConjecture n) : SimplexMeanWidthConjecture n :=
  hSSO.simplexMeanWidth

/-- `SimplexSphericalOrderConjecture n` implies `WeakSimplexConjecture n`. -/
theorem weakSimplex_of_simplexSphericalOrder {n : ℕ}
    (hSSO : SimplexSphericalOrderConjecture n) : WeakSimplexConjecture n :=
  hSSO.weakSimplex

/-- `SphericalCapCoveringConjecture n` implies `SimplexMeanWidthConjecture n`. -/
theorem simplexMeanWidth_of_sphericalCapCovering {n : ℕ}
    (hSCC : SphericalCapCoveringConjecture n) : SimplexMeanWidthConjecture n :=
  (simplexSphericalOrder_of_sphericalCapCovering hSCC).simplexMeanWidth

/-- `SphericalCapCoveringConjecture n` implies `WeakSimplexConjecture n`. -/
theorem weakSimplex_of_sphericalCapCovering {n : ℕ}
    (hSCC : SphericalCapCoveringConjecture n) : WeakSimplexConjecture n :=
  (simplexSphericalOrder_of_sphericalCapCovering hSCC).weakSimplex

end ConjectureBridges

/-! ### 3. Continuity, Regular-Simplex Calibration, and One-Sided Test Bound -/

section ContinuityAndOneSidedTest

private lemma oneSidedMaxCdf_eq_cdf_map (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    oneSidedMaxCdf n x S =
      cdf ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).map
        (fun z ↦ oneSidedMaxStat z.ofLp)) x := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ oneSidedMaxStat z.ofLp) :=
    continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _) |>.measurable
  rw [Measure.cdf_map _ _ hmeas.aemeasurable, oneSidedMaxCdf_def]
  rfl

private lemma nullSingletonClass_map_oneSidedMaxStat {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    NullSingletonClass
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).map
        (fun z ↦ oneSidedMaxStat z.ofLp)) := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ oneSidedMaxStat z.ofLp) :=
    (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _)).measurable
  refine ⟨fun t ↦ ?_⟩
  rw [Measure.map_apply hmeas (measurableSet_singleton t)]
  exact multivariateGaussian_oneSidedMaxStat_eq_zero hn hS t

/-- For `1 ≤ n` and any correlation matrix `S`, `x ↦ oneSidedMaxCdf n x S` is continuous. -/
theorem continuous_oneSidedMaxCdf {n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) :
    Continuous (fun x ↦ oneSidedMaxCdf n x S) := by
  let μ : Measure ℝ :=
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).map (fun z ↦ oneSidedMaxStat z.ofLp)
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ oneSidedMaxStat z.ofLp) :=
    (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _)).measurable
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : NullSingletonClass μ := nullSingletonClass_map_oneSidedMaxStat hn hS
  have heq : (fun x ↦ oneSidedMaxCdf n x S) = cdf μ := funext (oneSidedMaxCdf_eq_cdf_map n S)
  rw [heq]
  exact Measure.continuous_cdf_of_noAtoms μ

/-- For every matrix `S`, `oneSidedMaxCdf n x S → 1` as `x → +∞`. -/
theorem tendsto_oneSidedMaxCdf_atTop (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun x ↦ oneSidedMaxCdf n x S) atTop (𝓝 1) := by
  let μ : Measure ℝ :=
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).map (fun z ↦ oneSidedMaxStat z.ofLp)
  have heq : (fun x ↦ oneSidedMaxCdf n x S) = cdf μ := funext (oneSidedMaxCdf_eq_cdf_map n S)
  rw [heq]
  exact tendsto_cdf_atTop μ

/-- For every matrix `S`, `oneSidedMaxCdf n x S → 0` as `x → -∞`. -/
theorem tendsto_oneSidedMaxCdf_atBot (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun x ↦ oneSidedMaxCdf n x S) atBot (𝓝 0) := by
  let μ : Measure ℝ :=
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).map (fun z ↦ oneSidedMaxStat z.ofLp)
  have heq : (fun x ↦ oneSidedMaxCdf n x S) = cdf μ := funext (oneSidedMaxCdf_eq_cdf_map n S)
  rw [heq]
  exact tendsto_cdf_atBot μ

/-- For `2 ≤ n` and `x ≤ 0`, `oneSidedMaxCdf n x (regularSimplexCorrMatrix n) = 0`. -/
theorem oneSidedMaxCdf_regularSimplex_eq_zero_of_nonpos {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ≤ 0) :
    oneSidedMaxCdf n x (regularSimplexCorrMatrix n) = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hset : {z : EuclideanSpace ℝ (Fin n) | oneSidedMaxStat z.ofLp ≤ x} =
      {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ x} := by
    ext z
    simp only [mem_ofPred_eq, oneSidedMaxStat_le_iff hn1]
  rw [oneSidedMaxCdf_def, measureReal_def, hset,
    multivariateGaussian_regularSimplexCorrMatrix_nonpos hn hx, ENNReal.toReal_zero]

/-- Canonical one-sided regular-simplex critical threshold `t_n^*` solving
`oneSidedMaxCdf n t_n^* (regularSimplexCorrMatrix n) = 1 - α`. -/
def oneSidedRegularThreshold (n : ℕ) (α : ℝ) : ℝ :=
  ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (regularSimplexCorrMatrix n)).map
    (fun z ↦ oneSidedMaxStat z.ofLp)).quantile (1 - α)

/-- Definitional unfolding of `oneSidedRegularThreshold`. -/
theorem oneSidedRegularThreshold_def (n : ℕ) (α : ℝ) :
    oneSidedRegularThreshold n α =
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (regularSimplexCorrMatrix n)).map
        (fun z ↦ oneSidedMaxStat z.ofLp)).quantile (1 - α) :=
  rfl

/-- Calibration identity for `oneSidedRegularThreshold n α`: for `2 ≤ n` and `0 < α < 1`,
`oneSidedMaxCdf n (oneSidedRegularThreshold n α) (regularSimplexCorrMatrix n) = 1 - α`. -/
theorem oneSidedMaxCdf_regularSimplex_threshold {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    oneSidedMaxCdf n (oneSidedRegularThreshold n α) (regularSimplexCorrMatrix n) = 1 - α := by
  have hn1 : 1 ≤ n := by omega
  let μ : Measure ℝ :=
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (regularSimplexCorrMatrix n)).map
      (fun z ↦ oneSidedMaxStat z.ofLp)
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ oneSidedMaxStat z.ofLp) :=
    (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _)).measurable
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : NullSingletonClass μ :=
    nullSingletonClass_map_oneSidedMaxStat hn1 (isCorrelationMatrix_regularSimplexCorrMatrix n)
  rw [oneSidedMaxCdf_eq_cdf_map, oneSidedRegularThreshold_def]
  exact Measure.cdf_quantile_of_noAtoms μ (sub_pos.mpr hα1) (sub_lt_self 1 hα0)

/-- For `2 ≤ n` and `0 < α < 1`, `oneSidedRegularThreshold n α` is strictly positive. -/
theorem oneSidedRegularThreshold_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    0 < oneSidedRegularThreshold n α := by
  by_contra hle
  push Not at hle
  have h0 := oneSidedMaxCdf_regularSimplex_eq_zero_of_nonpos hn hle
  rw [oneSidedMaxCdf_regularSimplex_threshold hn hα0 hα1] at h0
  linarith

/-- Existence of a strictly positive threshold `t > 0` solving
`oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α` for `2 ≤ n` and `0 < α < 1`. -/
theorem exists_oneSidedRegularThreshold {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ t : ℝ, 0 < t ∧ oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α :=
  ⟨oneSidedRegularThreshold n α, oneSidedRegularThreshold_pos hn hα0 hα1,
    oneSidedMaxCdf_regularSimplex_threshold hn hα0 hα1⟩

/-- Any threshold `t` satisfying `oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α` with
`2 ≤ n` and `α < 1` is automatically strictly positive. -/
theorem oneSidedTest_pos_of_eq {n : ℕ} (hn : 2 ≤ n) {α t : ℝ} (hα1 : α < 1)
    (ht : oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α) : 0 < t := by
  by_contra hle
  push Not at hle
  have h0 := oneSidedMaxCdf_regularSimplex_eq_zero_of_nonpos hn hle
  linarith

/-- Conditional one-sided Type I error bound (strict rejection `t < max_i Z_i`): under
`OneSidedGaussianMaxConjecture n` (`2 ≤ n`), for `0 < α < 1`, any calibrated threshold `t`
solving `oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α`, and any correlation matrix `S`,
`oneSidedTypeIError n t S ≤ α`. -/
theorem oneSidedTest_typeIError_le {n : ℕ} (hn : 2 ≤ n) (hConj : OneSidedGaussianMaxConjecture n)
    {α t : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1)
    (ht : oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    oneSidedTypeIError n t S ≤ α := by
  rw [oneSidedTypeIError_eq_one_sub_cdf]
  have hle := oneSidedMaxCdf_regularSimplex_le_of_conjecture hn hConj hS t
  rw [ht] at hle
  linarith

/-- Conditional one-sided Type I error bound (non-strict rejection `t ≤ max_i Z_i`): under
`OneSidedGaussianMaxConjecture n` (`2 ≤ n`), for `0 < α < 1`, any calibrated threshold `t`
solving `oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α`, and any correlation matrix `S`,
`(multivariateGaussian 0 S).real {z | t ≤ oneSidedMaxStat z.ofLp} ≤ α`. -/
theorem oneSidedTest_typeIError_le_nonStrict {n : ℕ} (hn : 2 ≤ n)
    (hConj : OneSidedGaussianMaxConjecture n) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {z | t ≤ oneSidedMaxStat z.ofLp} ≤ α := by
  rw [oneSidedTypeIError_eq_real_le (by omega) hS t]
  exact oneSidedTest_typeIError_le hn hConj hα0 hα1 ht hS

/-- Exact Type I error at the regular simplex correlation matrix (strict rejection `t < max_i Z_i`).
-/
theorem oneSidedTest_typeIError_regularSimplex {n : ℕ} (_hn : 2 ≤ n) {α t : ℝ}
    (ht : oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α) :
    oneSidedTypeIError n t (regularSimplexCorrMatrix n) = α := by
  rw [oneSidedTypeIError_eq_one_sub_cdf, ht]
  ring

/-- Exact Type I error at the regular simplex correlation matrix (non-strict rejection
`t ≤ max_i Z_i`). -/
theorem oneSidedTest_typeIError_regularSimplex_nonStrict {n : ℕ} (hn : 2 ≤ n) {α t : ℝ}
    (ht : oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (regularSimplexCorrMatrix n)).real
        {z | t ≤ oneSidedMaxStat z.ofLp} = α := by
  rw [oneSidedTypeIError_eq_real_le (by omega) (isCorrelationMatrix_regularSimplexCorrMatrix n) t]
  exact oneSidedTest_typeIError_regularSimplex hn ht

/-- Specialization of `oneSidedTest_typeIError_le` to the canonical threshold
`oneSidedRegularThreshold n α` (strict rejection). -/
theorem oneSidedRegularTest_typeIError_le {n : ℕ} (hn : 2 ≤ n)
    (hConj : OneSidedGaussianMaxConjecture n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    oneSidedTypeIError n (oneSidedRegularThreshold n α) S ≤ α :=
  oneSidedTest_typeIError_le hn hConj hα0 hα1
    (oneSidedMaxCdf_regularSimplex_threshold hn hα0 hα1) hS

/-- Specialization of `oneSidedTest_typeIError_le_nonStrict` to the canonical threshold
`oneSidedRegularThreshold n α` (non-strict rejection). -/
theorem oneSidedRegularTest_typeIError_le_nonStrict {n : ℕ} (hn : 2 ≤ n)
    (hConj : OneSidedGaussianMaxConjecture n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {z | oneSidedRegularThreshold n α ≤ oneSidedMaxStat z.ofLp} ≤ α :=
  oneSidedTest_typeIError_le_nonStrict hn hConj hα0 hα1
    (oneSidedMaxCdf_regularSimplex_threshold hn hα0 hα1) hS

/-- Exact Type I error at `regularSimplexCorrMatrix n` for `oneSidedRegularThreshold n α` (strict
rejection). -/
theorem oneSidedRegularTest_typeIError_regularSimplex {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    oneSidedTypeIError n (oneSidedRegularThreshold n α) (regularSimplexCorrMatrix n) = α :=
  oneSidedTest_typeIError_regularSimplex hn (oneSidedMaxCdf_regularSimplex_threshold hn hα0 hα1)

/-- Exact Type I error at `regularSimplexCorrMatrix n` for `oneSidedRegularThreshold n α`
(non-strict rejection). -/
theorem oneSidedRegularTest_typeIError_regularSimplex_nonStrict {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (regularSimplexCorrMatrix n)).real
        {z | oneSidedRegularThreshold n α ≤ oneSidedMaxStat z.ofLp} = α :=
  oneSidedTest_typeIError_regularSimplex_nonStrict hn
    (oneSidedMaxCdf_regularSimplex_threshold hn hα0 hα1)

/-- Random-vector formulation of the conditional one-sided Type I error bound on an arbitrary
probability space `Ω` (strict rejection `t < max_i Z_i`). -/
theorem HasGaussianLaw.oneSidedTest_typeIError_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) (hConj : OneSidedGaussianMaxConjecture n)
    {Z : Ω → Fin n → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α) :
    P.real {ω | t < oneSidedMaxStat (Z ω)} ≤ α := by
  obtain ⟨S, hS, _, hmap⟩ := hasGaussianLaw_map_toLp_eq_multivariateGaussian hZ hmean hvar
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hΦ : HasGaussianLaw Φ P := hZ.toLp_pi 2
  let A : Set (EuclideanSpace ℝ (Fin n)) := {z | t < oneSidedMaxStat z.ofLp}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const
      (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))).measurableSet
  have hpre : {ω | t < oneSidedMaxStat (Z ω)} = Φ ⁻¹' A := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ.aemeasurable hA_meas,
    hmap, ← measureReal_def, ← oneSidedTypeIError_def]
  exact arxiv_2610_15188.oneSidedTest_typeIError_le hn hConj hα0 hα1 ht hS

/-- Random-vector formulation of the conditional one-sided Type I error bound on an arbitrary
probability space `Ω` (non-strict rejection `t ≤ max_i Z_i`). -/
theorem HasGaussianLaw.oneSidedTest_typeIError_le_nonStrict {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) (hConj : OneSidedGaussianMaxConjecture n)
    {Z : Ω → Fin n → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : oneSidedMaxCdf n t (regularSimplexCorrMatrix n) = 1 - α) :
    P.real {ω | t ≤ oneSidedMaxStat (Z ω)} ≤ α := by
  obtain ⟨S, hS, _, hmap⟩ := hasGaussianLaw_map_toLp_eq_multivariateGaussian hZ hmean hvar
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hΦ : HasGaussianLaw Φ P := hZ.toLp_pi 2
  let A : Set (EuclideanSpace ℝ (Fin n)) := {z | t ≤ oneSidedMaxStat z.ofLp}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const
      (continuous_oneSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))).measurableSet
  have hpre : {ω | t ≤ oneSidedMaxStat (Z ω)} = Φ ⁻¹' A := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ.aemeasurable hA_meas,
    hmap, ← measureReal_def]
  exact arxiv_2610_15188.oneSidedTest_typeIError_le_nonStrict hn hConj hα0 hα1 ht hS

/-- Random-vector specialization to the canonical threshold `oneSidedRegularThreshold n α`
(strict rejection). -/
theorem HasGaussianLaw.oneSidedRegularTest_typeIError_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) (hConj : OneSidedGaussianMaxConjecture n)
    {Z : Ω → Fin n → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | oneSidedRegularThreshold n α < oneSidedMaxStat (Z ω)} ≤ α :=
  HasGaussianLaw.oneSidedTest_typeIError_le hn hConj hZ hmean hvar hα0 hα1
    (oneSidedMaxCdf_regularSimplex_threshold hn hα0 hα1)

/-- Random-vector specialization to the canonical threshold `oneSidedRegularThreshold n α`
(non-strict rejection). -/
theorem HasGaussianLaw.oneSidedRegularTest_typeIError_le_nonStrict {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) (hConj : OneSidedGaussianMaxConjecture n)
    {Z : Ω → Fin n → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | oneSidedRegularThreshold n α ≤ oneSidedMaxStat (Z ω)} ≤ α :=
  HasGaussianLaw.oneSidedTest_typeIError_le_nonStrict hn hConj hZ hmean hvar hα0 hα1
    (oneSidedMaxCdf_regularSimplex_threshold hn hα0 hα1)

/-- Unconditional one-sided max-type Type I error control for `n = 2` under any correlation
matrix `S : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem oneSidedTest_typeIError_le_two {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : IsCorrelationMatrix S) :
    oneSidedTypeIError 2 (oneSidedRegularThreshold 2 α) S ≤ α :=
  oneSidedTest_typeIError_le (by norm_num) ProbabilityTheory.oneSidedGaussianMaxConjecture_two
    hα0 hα1 (oneSidedMaxCdf_regularSimplex_threshold (by norm_num) hα0 hα1) hS

/-- Unconditional one-sided max-type Type I error control for `n = 3` under any correlation
matrix `S : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem oneSidedTest_typeIError_le_three {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : IsCorrelationMatrix S) :
    oneSidedTypeIError 3 (oneSidedRegularThreshold 3 α) S ≤ α :=
  oneSidedTest_typeIError_le (by norm_num) ProbabilityTheory.oneSidedGaussianMaxConjecture_three
    hα0 hα1 (oneSidedMaxCdf_regularSimplex_threshold (by norm_num) hα0 hα1) hS

end ContinuityAndOneSidedTest

/-! ### 4. Parametric Correlation Families -/

section CorrelationFamilies

/-! #### 4.1 Equicorrelation Matrices -/

/-- Equicorrelation matrix of order `n` with parameter `ρ`: `1` on the diagonal and `ρ` off the
diagonal. -/
def equicorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Definitional unfolding of `equicorrMatrix`. -/
theorem equicorrMatrix_def (n : ℕ) (ρ : ℝ) :
    equicorrMatrix n ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ :=
  rfl

/-- Entrywise evaluation of `equicorrMatrix`. -/
@[simp, grind =]
theorem equicorrMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    equicorrMatrix n ρ i j = if i = j then 1 else ρ :=
  rfl

/-- Diagonal entries of `equicorrMatrix n ρ` equal `1`. -/
theorem equicorrMatrix_diag (n : ℕ) (ρ : ℝ) (i : Fin n) : equicorrMatrix n ρ i i = 1 := by
  simp

/-- Off-diagonal entries of `equicorrMatrix n ρ` equal `ρ`. -/
theorem equicorrMatrix_offDiag {n : ℕ} (ρ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    equicorrMatrix n ρ i j = ρ := by
  simp [hij]

/-- `equicorrMatrix n ρ` is symmetric for every `n` and `ρ`. -/
theorem isSymm_equicorrMatrix (n : ℕ) (ρ : ℝ) : (equicorrMatrix n ρ).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, eq_comm]

/-- Decomposition `equicorrMatrix n ρ = (1 - ρ) • 1 + ρ • allOnes`. -/
theorem equicorrMatrix_eq_add_allOnes (n : ℕ) (ρ : ℝ) :
    equicorrMatrix n ρ =
      (1 - ρ) • (1 : Matrix (Fin n) (Fin n) ℝ) + ρ • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- At `ρ = 0`, `equicorrMatrix n 0` is the identity matrix `1`. -/
@[simp]
theorem equicorrMatrix_zero (n : ℕ) : equicorrMatrix n 0 = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply_eq]
  · simp [hij, Matrix.one_apply_ne hij]

/-- At `ρ = -1 / ((n : ℝ) - 1)`, `equicorrMatrix n ρ` equals `regularSimplexCorrMatrix n`. -/
theorem equicorrMatrix_neg_inv_sub_one (n : ℕ) :
    equicorrMatrix n (-1 / ((n : ℝ) - 1)) = regularSimplexCorrMatrix n := by
  ext i j
  simp [equicorrMatrix_apply, regularSimplexCorrMatrix_apply]

private lemma equicorrMatrix_dotProduct_mulVec (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (equicorrMatrix n ρ *ᵥ x) =
      (1 - ρ) * ∑ i : Fin n, x i ^ 2 + ρ * (∑ i : Fin n, x i) ^ 2 := by
  rw [equicorrMatrix_eq_add_allOnes, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 by simp [dotProduct, sq],
    show x ⬝ᵥ ((Matrix.of fun _ _ ↦ (1 : ℝ)) *ᵥ x) = (∑ i : Fin n, x i) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]]

private lemma equicorrMatrix_quadForm_ge_of_neg {n : ℕ} {ρ : ℝ} (hρ : ρ < 0)
    (x : Fin n → ℝ) :
    (1 + ((n : ℝ) - 1) * ρ) * ∑ i : Fin n, x i ^ 2 ≤ x ⬝ᵥ (equicorrMatrix n ρ *ᵥ x) := by
  rw [equicorrMatrix_dotProduct_mulVec]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hmul : ρ * ((n : ℝ) * ∑ i : Fin n, x i ^ 2) ≤ ρ * (∑ i : Fin n, x i) ^ 2 :=
    mul_le_mul_of_nonpos_left hcs hρ.le
  linarith

/-- For `2 ≤ n` and `-1 / ((n : ℝ) - 1) ≤ ρ ≤ 1`, `equicorrMatrix n ρ` is positive semidefinite. -/
theorem posSemidef_equicorrMatrix {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ_lo : -1 / ((n : ℝ) - 1) ≤ ρ) (hρ_hi : ρ ≤ 1) :
    (equicorrMatrix n ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_equicorrMatrix n ρ)) fun x ↦ ?_
  rw [star_trivial]
  rcases le_or_gt 0 ρ with hρ0 | hρ0
  · rw [equicorrMatrix_dotProduct_mulVec]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hρ_hi) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg hρ0 (sq_nonneg _))
  · have hm1 : 0 < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    have hcoeff : 0 ≤ 1 + ((n : ℝ) - 1) * ρ := by
      have hmul : -1 ≤ ((n : ℝ) - 1) * ρ := by
        calc (-1 : ℝ) = ((n : ℝ) - 1) * (-1 / ((n : ℝ) - 1)) := by field_simp [hm1.ne']
          _ ≤ ((n : ℝ) - 1) * ρ := mul_le_mul_of_nonneg_left hρ_lo hm1.le
      linarith
    exact (mul_nonneg hcoeff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (equicorrMatrix_quadForm_ge_of_neg hρ0 x)

/-- For `2 ≤ n` and `-1 / ((n : ℝ) - 1) ≤ ρ ≤ 1`, `equicorrMatrix n ρ` is a correlation matrix. -/
theorem isCorrelationMatrix_equicorrMatrix {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ_lo : -1 / ((n : ℝ) - 1) ≤ ρ) (hρ_hi : ρ ≤ 1) :
    IsCorrelationMatrix (equicorrMatrix n ρ) :=
  ⟨posSemidef_equicorrMatrix hn hρ_lo hρ_hi, equicorrMatrix_diag n ρ⟩

/-- For any `n : ℕ` and `0 ≤ ρ ≤ 1`, `equicorrMatrix n ρ` is positive semidefinite. -/
theorem posSemidef_equicorrMatrix_of_nonneg (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (equicorrMatrix n ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_equicorrMatrix n ρ)) fun x ↦ ?_
  rw [star_trivial, equicorrMatrix_dotProduct_mulVec]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hρ1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hρ0 (sq_nonneg _))

/-- For any `n : ℕ` and `0 ≤ ρ ≤ 1`, `equicorrMatrix n ρ` is a correlation matrix. -/
theorem isCorrelationMatrix_equicorrMatrix_of_nonneg (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsCorrelationMatrix (equicorrMatrix n ρ) :=
  ⟨posSemidef_equicorrMatrix_of_nonneg n hρ0 hρ1, equicorrMatrix_diag n ρ⟩

private lemma sum_sq_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < ∑ i : Fin n, x i ^ 2 := by
  by_contra hle
  push Not at hle
  have hzero : ∑ i : Fin n, x i ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero
  exact hx (funext fun i ↦ sq_eq_zero_iff.mp (hcoord i (Finset.mem_univ i)))

/-- For `2 ≤ n` and `-1 / ((n : ℝ) - 1) < ρ < 1`, `equicorrMatrix n ρ` is positive definite. -/
theorem posDef_equicorrMatrix {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ_lo : -1 / ((n : ℝ) - 1) < ρ) (hρ_hi : ρ < 1) :
    (equicorrMatrix n ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_equicorrMatrix n ρ)) fun x hx ↦ ?_
  rw [star_trivial]
  have hx_sq : 0 < ∑ i : Fin n, x i ^ 2 := sum_sq_pos_of_ne_zero hx
  rcases le_or_gt 0 ρ with hρ0 | hρ0
  · rw [equicorrMatrix_dotProduct_mulVec]
    have h1 : 0 < (1 - ρ) * ∑ i : Fin n, x i ^ 2 := mul_pos (sub_pos.mpr hρ_hi) hx_sq
    linarith [mul_nonneg hρ0 (sq_nonneg (∑ i : Fin n, x i))]
  · have hm1 : 0 < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    have hcoeff : 0 < 1 + ((n : ℝ) - 1) * ρ := by
      have hmul : -1 < ((n : ℝ) - 1) * ρ := by
        calc (-1 : ℝ) = ((n : ℝ) - 1) * (-1 / ((n : ℝ) - 1)) := by field_simp [hm1.ne']
          _ < ((n : ℝ) - 1) * ρ := mul_lt_mul_of_pos_left hρ_lo hm1
      linarith
    exact (mul_pos hcoeff hx_sq).trans_le (equicorrMatrix_quadForm_ge_of_neg hρ0 x)

/-- For any `n : ℕ` and `0 ≤ ρ < 1`, `equicorrMatrix n ρ` is positive definite. -/
theorem posDef_equicorrMatrix_of_nonneg (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (equicorrMatrix n ρ).PosDef := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    exact Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_equicorrMatrix 0 ρ))
      fun x hx ↦ (hx (Subsingleton.elim x 0)).elim
  · rw [show equicorrMatrix 1 ρ = 1 by
        ext i j; obtain rfl : i = j := Subsingleton.elim i j; simp]
    exact Matrix.PosDef.one
  · have hm1 : 0 < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
    exact posDef_equicorrMatrix hn2 ((div_neg_of_neg_of_pos (by norm_num) hm1).trans_le hρ0) hρ1

/-! #### 4.2 AR(1) Correlation Matrices -/

/-- AR(1) correlation matrix `ar1CorrMatrix n ρ` with `(i, j)`-entry `ρ ^ |i - j|`. -/
def ar1CorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ρ ^ (Int.natAbs ((i : ℤ) - (j : ℤ)))

/-- Definitional unfolding of `ar1CorrMatrix`. -/
theorem ar1CorrMatrix_def (n : ℕ) (ρ : ℝ) :
    ar1CorrMatrix n ρ = Matrix.of fun i j : Fin n ↦ ρ ^ (Int.natAbs ((i : ℤ) - (j : ℤ))) :=
  rfl

/-- Entrywise evaluation of `ar1CorrMatrix`. -/
@[simp, grind =]
theorem ar1CorrMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    ar1CorrMatrix n ρ i j = ρ ^ (Int.natAbs ((i : ℤ) - (j : ℤ))) :=
  rfl

/-- Diagonal entries of `ar1CorrMatrix n ρ` equal `1`. -/
theorem ar1CorrMatrix_diag (n : ℕ) (ρ : ℝ) (i : Fin n) : ar1CorrMatrix n ρ i i = 1 := by
  simp

/-- `ar1CorrMatrix n ρ` is symmetric for every `n` and `ρ`. -/
theorem isSymm_ar1CorrMatrix (n : ℕ) (ρ : ℝ) : (ar1CorrMatrix n ρ).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, show ((j : ℤ) - (i : ℤ)).natAbs = ((i : ℤ) - (j : ℤ)).natAbs from
    by rw [← Int.natAbs_neg, neg_sub]]

private def ar1Cholesky (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j.val = 0 then ρ ^ i.val
    else if j.val ≤ i.val then Real.sqrt (1 - ρ ^ 2) * ρ ^ (i.val - j.val)
    else 0

private lemma ar1Cholesky_sum_prefix {ρ : ℝ} (hρ : |ρ| ≤ 1) (a b : ℕ) (hab : a ≤ b) :
    ∀ m : ℕ, m ≤ a →
      ∑ j ∈ Finset.range (m + 1),
        (if j = 0 then ρ ^ a else Real.sqrt (1 - ρ ^ 2) * ρ ^ (a - j)) *
        (if j = 0 then ρ ^ b else Real.sqrt (1 - ρ ^ 2) * ρ ^ (b - j)) =
      ρ ^ (a + b - 2 * m) := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hρ]
    linarith
  intro m
  induction m with
  | zero =>
    intro _
    simp [← pow_add]
  | succ m ih =>
    intro hm
    have hm_le : m ≤ a := Nat.le_of_succ_le hm
    rw [Finset.sum_range_succ, ih hm_le]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsqrt : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) = 1 - ρ ^ 2 :=
      Real.mul_self_sqrt h1ρ
    have hexp1 : (a - (m + 1)) + (b - (m + 1)) = a + b - 2 * (m + 1) := by omega
    have hexp2 : a + b - 2 * (m + 1) + 2 = a + b - 2 * m := by omega
    calc ρ ^ (a + b - 2 * m) +
          (Real.sqrt (1 - ρ ^ 2) * ρ ^ (a - (m + 1))) *
          (Real.sqrt (1 - ρ ^ 2) * ρ ^ (b - (m + 1)))
        = ρ ^ (a + b - 2 * m) +
          (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2)) *
          (ρ ^ (a - (m + 1)) * ρ ^ (b - (m + 1))) := by ring
      _ = ρ ^ (a + b - 2 * m) + (1 - ρ ^ 2) * ρ ^ (a + b - 2 * (m + 1)) := by
          rw [hsqrt, ← pow_add, hexp1]
      _ = ρ ^ (a + b - 2 * m) +
          (ρ ^ (a + b - 2 * (m + 1)) - ρ ^ 2 * ρ ^ (a + b - 2 * (m + 1))) := by ring
      _ = ρ ^ (a + b - 2 * m) +
          (ρ ^ (a + b - 2 * (m + 1)) - ρ ^ (a + b - 2 * (m + 1) + 2)) := by
          rw [← pow_add, add_comm 2]
      _ = ρ ^ (a + b - 2 * (m + 1)) := by rw [hexp2]; ring

private lemma ar1Cholesky_mul_transpose (n : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ar1Cholesky n ρ * (ar1Cholesky n ρ)ᵀ = ar1CorrMatrix n ρ := by
  have hle_case (i k : Fin n) (hik : i.val ≤ k.val) :
      (ar1Cholesky n ρ * (ar1Cholesky n ρ)ᵀ) i k = ar1CorrMatrix n ρ i k := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, ar1Cholesky, Matrix.of_apply]
    have hsplit : (∑ j : Fin n,
        (if j.val = 0 then ρ ^ i.val
          else if j.val ≤ i.val then Real.sqrt (1 - ρ ^ 2) * ρ ^ (i.val - j.val) else 0) *
        (if j.val = 0 then ρ ^ k.val
          else if j.val ≤ k.val then Real.sqrt (1 - ρ ^ 2) * ρ ^ (k.val - j.val) else 0)) =
        ∑ j ∈ Finset.range (i.val + 1),
          (if j = 0 then ρ ^ i.val else Real.sqrt (1 - ρ ^ 2) * ρ ^ (i.val - j)) *
          (if j = 0 then ρ ^ k.val else Real.sqrt (1 - ρ ^ 2) * ρ ^ (k.val - j)) := by
      rw [Fin.sum_univ_eq_sum_range (n := n) (f := fun j : ℕ ↦
        (if j = 0 then ρ ^ i.val
          else if j ≤ i.val then Real.sqrt (1 - ρ ^ 2) * ρ ^ (i.val - j) else 0) *
        (if j = 0 then ρ ^ k.val
          else if j ≤ k.val then Real.sqrt (1 - ρ ^ 2) * ρ ^ (k.val - j) else 0))]
      have hsub : Finset.range (i.val + 1) ⊆ Finset.range n :=
        Finset.range_mono (Nat.succ_le_of_lt i.isLt)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjk : j ≤ k.val := hji.trans hik
        simp [hji, hjk]
      · intro j _ hjn
        have hgt : ¬ j ≤ i.val := fun hle ↦ hjn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        have hne0 : j ≠ 0 := by omega
        simp [hne0, hgt]
    rw [hsplit, ar1Cholesky_sum_prefix hρ i.val k.val hik i.val le_rfl]
    have hexp : Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) = k.val - i.val := by omega
    rw [ar1CorrMatrix_apply, hexp, show i.val + k.val - 2 * i.val = k.val - i.val by omega]
  ext i k
  rcases le_or_gt i.val k.val with hik | hki
  · exact hle_case i k hik
  · have hsymL : (ar1Cholesky n ρ * (ar1Cholesky n ρ)ᵀ) i k =
        (ar1Cholesky n ρ * (ar1Cholesky n ρ)ᵀ) k i := by
      rw [← Matrix.transpose_apply (ar1Cholesky n ρ * (ar1Cholesky n ρ)ᵀ) k i,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hsymL, hle_case k i hki.le]
    exact (isSymm_ar1CorrMatrix n ρ).apply i k

private lemma ar1Cholesky_dotProduct_mulVec (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((ar1Cholesky n ρ * (ar1Cholesky n ρ)ᵀ) *ᵥ x) =
      ((ar1Cholesky n ρ)ᵀ *ᵥ x) ⬝ᵥ ((ar1Cholesky n ρ)ᵀ *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  have hL :
      ∑ i : Fin n, x i *
          ∑ k : Fin n, (∑ j : Fin n, ar1Cholesky n ρ i j * ar1Cholesky n ρ k j) * x k =
        ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (ar1Cholesky n ρ i j * x i) * (ar1Cholesky n ρ k j * x k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hR :
      ∑ j : Fin n, (∑ i : Fin n, ar1Cholesky n ρ i j * x i) *
          ∑ k : Fin n, ar1Cholesky n ρ k j * x k =
        ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (ar1Cholesky n ρ i j * x i) * (ar1Cholesky n ρ k j * x k) := by
    have hprod :
        (∑ j : Fin n, (∑ i : Fin n, ar1Cholesky n ρ i j * x i) *
            ∑ k : Fin n, ar1Cholesky n ρ k j * x k) =
          ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
            (ar1Cholesky n ρ i j * x i) * (ar1Cholesky n ρ k j * x k) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hprod, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  exact hL.trans hR.symm

/-- For any `n : ℕ` and `|ρ| ≤ 1`, `ar1CorrMatrix n ρ` is positive semidefinite. -/
theorem posSemidef_ar1CorrMatrix (n : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (ar1CorrMatrix n ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_ar1CorrMatrix n ρ)) fun x ↦ ?_
  rw [star_trivial, ← ar1Cholesky_mul_transpose n hρ, ar1Cholesky_dotProduct_mulVec]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- For any `n : ℕ` and `|ρ| ≤ 1`, `ar1CorrMatrix n ρ` is a correlation matrix. -/
theorem isCorrelationMatrix_ar1CorrMatrix (n : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    IsCorrelationMatrix (ar1CorrMatrix n ρ) :=
  ⟨posSemidef_ar1CorrMatrix n hρ, ar1CorrMatrix_diag n ρ⟩

/-- For any `n : ℕ` and `|ρ| < 1`, `ar1CorrMatrix n ρ` is positive definite. -/
theorem posDef_ar1CorrMatrix (n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (ar1CorrMatrix n ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_ar1CorrMatrix n ρ)) fun x hx ↦ ?_
  rw [star_trivial, ← ar1Cholesky_mul_transpose n hρ.le, ar1Cholesky_dotProduct_mulVec]
  let y : Fin n → ℝ := (ar1Cholesky n ρ)ᵀ *ᵥ x
  change 0 < y ⬝ᵥ y
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
    linarith
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hx (funext fun i ↦ by
      by_contra hxi
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      rw [hemp] at hi
      simp at hi)
  let j₀ : Fin n := S.max' hSne
  have hj₀_mem : j₀ ∈ S := Finset.max'_mem S hSne
  have hj₀_ne : x j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_max : ∀ i : Fin n, j₀ < i → x i = 0 := fun i hi ↦ by
    by_contra hxi
    have hle : i ≤ j₀ := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
    exact hi.not_ge hle
  have hy_j0 : y j₀ = ar1Cholesky n ρ j₀ j₀ * x j₀ := by
    simp only [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hzero : ∑ i ∈ Finset.univ.erase j₀, ar1Cholesky n ρ i j₀ * x i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases lt_trichotomy i j₀ with hij | rfl | hij
      · have hnot : ¬ j₀.val ≤ i.val := not_le.mpr hij
        have hne0 : j₀.val ≠ 0 := by omega
        dsimp [ar1Cholesky]
        rw [ite_eq_right hne0, ite_eq_right hnot, zero_mul]
      · exact absurd rfl (Finset.mem_erase.mp hi).1
      · rw [hj₀_max i hij, mul_zero]
    rw [hzero, add_zero]
  have hL_pos : 0 < ar1Cholesky n ρ j₀ j₀ := by
    dsimp [ar1Cholesky]
    split_ifs with h0 hle
    · rw [h0, pow_zero]
      exact zero_lt_one
    · rw [Nat.sub_self, pow_zero, mul_one]
      exact Real.sqrt_pos.mpr h1ρ
    · exact absurd le_rfl hle
  have hy_ne : y j₀ ≠ 0 := by
    rw [hy_j0]
    exact mul_ne_zero hL_pos.ne' hj₀_ne
  have hy_sq_pos : 0 < y j₀ ^ 2 := sq_pos_of_ne_zero hy_ne
  rw [show y ⬝ᵥ y = ∑ j : Fin n, y j ^ 2 by simp [dotProduct, sq]]
  exact hy_sq_pos.trans_le
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ j₀))

/-! #### 4.3 Two-Block Equicorrelation Matrices -/

/-- Two-block equicorrelation matrix of order `n₁ + n₂` with block sizes `n₁` and `n₂`,
within-block correlation `ρ`, and zero between-block correlation. -/
def twoBlockEquicorrMatrix (n₁ n₂ : ℕ) (ρ : ℝ) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i.val < n₁ ↔ j.val < n₁) then ρ
    else 0

/-- Definitional unfolding of `twoBlockEquicorrMatrix`. -/
theorem twoBlockEquicorrMatrix_def (n₁ n₂ : ℕ) (ρ : ℝ) :
    twoBlockEquicorrMatrix n₁ n₂ ρ =
      Matrix.of fun i j ↦
        if i = j then 1
        else if (i.val < n₁ ↔ j.val < n₁) then ρ
        else 0 :=
  rfl

/-- Entrywise evaluation of `twoBlockEquicorrMatrix`. -/
@[simp, grind =]
theorem twoBlockEquicorrMatrix_apply (n₁ n₂ : ℕ) (ρ : ℝ) (i j : Fin (n₁ + n₂)) :
    twoBlockEquicorrMatrix n₁ n₂ ρ i j =
      if i = j then 1
      else if (i.val < n₁ ↔ j.val < n₁) then ρ
      else 0 :=
  rfl

/-- Diagonal entries of `twoBlockEquicorrMatrix n₁ n₂ ρ` equal `1`. -/
theorem twoBlockEquicorrMatrix_diag (n₁ n₂ : ℕ) (ρ : ℝ) (i : Fin (n₁ + n₂)) :
    twoBlockEquicorrMatrix n₁ n₂ ρ i i = 1 := by
  simp

/-- `twoBlockEquicorrMatrix n₁ n₂ ρ` is symmetric. -/
theorem isSymm_twoBlockEquicorrMatrix (n₁ n₂ : ℕ) (ρ : ℝ) :
    (twoBlockEquicorrMatrix n₁ n₂ ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, twoBlockEquicorrMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, hji, iff_comm]

private lemma twoBlockEquicorrMatrix_dotProduct_mulVec (n₁ n₂ : ℕ) (ρ : ℝ)
    (x : Fin (n₁ + n₂) → ℝ) :
    let x₁ : Fin n₁ → ℝ := fun i ↦ x (Fin.castAdd n₂ i)
    let x₂ : Fin n₂ → ℝ := fun j ↦ x (Fin.natAdd n₁ j)
    x ⬝ᵥ (twoBlockEquicorrMatrix n₁ n₂ ρ *ᵥ x) =
      x₁ ⬝ᵥ (equicorrMatrix n₁ ρ *ᵥ x₁) + x₂ ⬝ᵥ (equicorrMatrix n₂ ρ *ᵥ x₂) := by
  intro x₁ x₂
  have hmul₁ (i : Fin n₁) :
      (twoBlockEquicorrMatrix n₁ n₂ ρ *ᵥ x) (Fin.castAdd n₂ i) =
        (equicorrMatrix n₁ ρ *ᵥ x₁) i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_add]
    have hright :
        ∑ j' : Fin n₂, twoBlockEquicorrMatrix n₁ n₂ ρ (Fin.castAdd n₂ i) (Fin.natAdd n₁ j') *
          x (Fin.natAdd n₁ j') = 0 := by
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hne : Fin.castAdd n₂ i ≠ Fin.natAdd n₁ j' := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      simp [hne]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    have hinj : (Fin.castAdd n₂ i = Fin.castAdd n₂ i') ↔ i = i' := by
      simp [Fin.ext_iff]
    simp [x₁, hinj]
  have hmul₂ (j : Fin n₂) :
      (twoBlockEquicorrMatrix n₁ n₂ ρ *ᵥ x) (Fin.natAdd n₁ j) =
        (equicorrMatrix n₂ ρ *ᵥ x₂) j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_add]
    have hleft :
        ∑ i' : Fin n₁, twoBlockEquicorrMatrix n₁ n₂ ρ (Fin.natAdd n₁ j) (Fin.castAdd n₂ i') *
          x (Fin.castAdd n₂ i') = 0 := by
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      have hne : Fin.natAdd n₁ j ≠ Fin.castAdd n₂ i' := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp [hne]
    rw [hleft, zero_add]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hinj : (Fin.natAdd n₁ j = Fin.natAdd n₁ j') ↔ j = j' := by
      simp [Fin.ext_iff]
    simp [x₂, hinj]
  simp only [dotProduct]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmul₁ i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmul₂ j]

/-- For any `n₁, n₂ : ℕ` and `0 ≤ ρ ≤ 1`, `twoBlockEquicorrMatrix n₁ n₂ ρ` is positive
semidefinite. -/
theorem posSemidef_twoBlockEquicorrMatrix (n₁ n₂ : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (twoBlockEquicorrMatrix n₁ n₂ ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_twoBlockEquicorrMatrix n₁ n₂ ρ)) fun x ↦ ?_
  rw [star_trivial, twoBlockEquicorrMatrix_dotProduct_mulVec]
  have h1 := posSemidef_equicorrMatrix_of_nonneg n₁ hρ0 hρ1
  have h2 := posSemidef_equicorrMatrix_of_nonneg n₂ hρ0 hρ1
  exact add_nonneg
    (by simpa only [star_trivial] using h1.dotProduct_mulVec_nonneg _)
    (by simpa only [star_trivial] using h2.dotProduct_mulVec_nonneg _)

/-- For any `n₁, n₂ : ℕ` and `0 ≤ ρ ≤ 1`, `twoBlockEquicorrMatrix n₁ n₂ ρ` is a correlation
matrix. -/
theorem isCorrelationMatrix_twoBlockEquicorrMatrix (n₁ n₂ : ℕ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsCorrelationMatrix (twoBlockEquicorrMatrix n₁ n₂ ρ) :=
  ⟨posSemidef_twoBlockEquicorrMatrix n₁ n₂ hρ0 hρ1, twoBlockEquicorrMatrix_diag n₁ n₂ ρ⟩

/-- General valid range for `twoBlockEquicorrMatrix n₁ n₂ ρ` including negative correlations
bounded below by both block simplex thresholds `-1 / (n₁ - 1)` and `-1 / (n₂ - 1)`. -/
theorem isCorrelationMatrix_twoBlockEquicorrMatrix_of_blocks {n₁ n₂ : ℕ} {ρ : ℝ}
    (h1 : 2 ≤ n₁ → -1 / ((n₁ : ℝ) - 1) ≤ ρ) (h2 : 2 ≤ n₂ → -1 / ((n₂ : ℝ) - 1) ≤ ρ)
    (hρ_hi : ρ ≤ 1) :
    IsCorrelationMatrix (twoBlockEquicorrMatrix n₁ n₂ ρ) := by
  have hblock (m : ℕ) (hm : 2 ≤ m → -1 / ((m : ℝ) - 1) ≤ ρ) :
      (equicorrMatrix m ρ).PosSemidef := by
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
    · obtain rfl : m = 0 := by omega
      exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_equicorrMatrix 0 ρ))
        fun x ↦ by simp [dotProduct]
    · rw [show equicorrMatrix 1 ρ = 1 by
          ext i j; obtain rfl : i = j := Subsingleton.elim i j; simp]
      exact Matrix.PosSemidef.one
    · exact posSemidef_equicorrMatrix hm2 (hm hm2) hρ_hi
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_twoBlockEquicorrMatrix n₁ n₂ ρ)) fun x ↦ ?_,
    twoBlockEquicorrMatrix_diag n₁ n₂ ρ⟩
  rw [star_trivial, twoBlockEquicorrMatrix_dotProduct_mulVec]
  exact add_nonneg
    (by simpa only [star_trivial] using (hblock n₁ h1).dotProduct_mulVec_nonneg _)
    (by simpa only [star_trivial] using (hblock n₂ h2).dotProduct_mulVec_nonneg _)

/-- For any `n₁, n₂ : ℕ` and `0 ≤ ρ < 1`, `twoBlockEquicorrMatrix n₁ n₂ ρ` is positive definite. -/
theorem posDef_twoBlockEquicorrMatrix (n₁ n₂ : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (twoBlockEquicorrMatrix n₁ n₂ ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_twoBlockEquicorrMatrix n₁ n₂ ρ)) fun x hx ↦ ?_
  rw [star_trivial, twoBlockEquicorrMatrix_dotProduct_mulVec]
  let x₁ : Fin n₁ → ℝ := fun i ↦ x (Fin.castAdd n₂ i)
  let x₂ : Fin n₂ → ℝ := fun j ↦ x (Fin.natAdd n₁ j)
  have hpd1 := posDef_equicorrMatrix_of_nonneg n₁ hρ0 hρ1
  have hpd2 := posDef_equicorrMatrix_of_nonneg n₂ hρ0 hρ1
  have hnn1 : 0 ≤ x₁ ⬝ᵥ (equicorrMatrix n₁ ρ *ᵥ x₁) := by
    simpa only [star_trivial] using hpd1.posSemidef.dotProduct_mulVec_nonneg x₁
  have hnn2 : 0 ≤ x₂ ⬝ᵥ (equicorrMatrix n₂ ρ *ᵥ x₂) := by
    simpa only [star_trivial] using hpd2.posSemidef.dotProduct_mulVec_nonneg x₂
  have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hx
    ext k
    by_cases hk : k.val < n₁
    · have hk_eq : k = Fin.castAdd n₂ ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hk_eq]
      exact congrFun hboth.1 ⟨k.val, hk⟩
    · have hk_ge : n₁ ≤ k.val := not_lt.mp hk
      have hk_sub : k.val - n₁ < n₂ := by omega
      have hk_eq : k = Fin.natAdd n₁ ⟨k.val - n₁, hk_sub⟩ := Fin.ext (by simp; omega)
      rw [hk_eq]
      exact congrFun hboth.2 ⟨k.val - n₁, hk_sub⟩
  rcases hne with hx₁ | hx₂
  · have hpos1 : 0 < x₁ ⬝ᵥ (equicorrMatrix n₁ ρ *ᵥ x₁) := by
      simpa only [RCLike.re_to_real, star_trivial] using hpd1.re_dotProduct_pos hx₁
    linarith
  · have hpos2 : 0 < x₂ ⬝ᵥ (equicorrMatrix n₂ ρ *ᵥ x₂) := by
      simpa only [RCLike.re_to_real, star_trivial] using hpd2.re_dotProduct_pos hx₂
    linarith

end CorrelationFamilies

/-! ### 5. Section 4 Correlation Benchmarks (`n = 5` and `n = 50`) -/

section Section4Benchmarks

private lemma ne_of_entry_ne {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (i j : Fin n)
    (hne : A i j ≠ B i j) : A ≠ B := fun h ↦ hne (congrFun (congrFun h i) j)

/-- Section 4 benchmark (`n = 5`): the five correlation structures — regular simplex
`regularSimplexCorrMatrix 5`, identity `1`, equicorrelation `equicorrMatrix 5 (3 / 10)`, signed
AR(1) `ar1CorrMatrix 5 (-1 / 2)`, and two-block equicorrelation `twoBlockEquicorrMatrix 2 3 (1 / 2)`
— are all valid correlation matrices, pairwise distinct, with the latter four positive definite and
`regularSimplexCorrMatrix 5` singular (`det = 0`); the nonnegative structures dominate `1`
unconditionally by Slepian's inequality, and all five are dominated by `regularSimplexCorrMatrix 5`
under `OneSidedGaussianMaxConjecture 5`. -/
theorem section4_fin5_corrMatrices_benchmark :
    let S₁ : Matrix (Fin 5) (Fin 5) ℝ := regularSimplexCorrMatrix 5
    let S₂ : Matrix (Fin 5) (Fin 5) ℝ := 1
    let S₃ : Matrix (Fin 5) (Fin 5) ℝ := equicorrMatrix 5 (3 / 10)
    let S₄ : Matrix (Fin 5) (Fin 5) ℝ := ar1CorrMatrix 5 (-1 / 2)
    let S₅ : Matrix (Fin 5) (Fin 5) ℝ := twoBlockEquicorrMatrix 2 3 (1 / 2)
    IsCorrelationMatrix S₁ ∧ S₁.det = 0 ∧
      IsCorrelationMatrix S₂ ∧ S₂.PosDef ∧
      IsCorrelationMatrix S₃ ∧ S₃.PosDef ∧
      IsCorrelationMatrix S₄ ∧ S₄.PosDef ∧
      IsCorrelationMatrix S₅ ∧ S₅.PosDef ∧
      S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₁ ≠ S₄ ∧ S₁ ≠ S₅ ∧
      S₂ ≠ S₃ ∧ S₂ ≠ S₄ ∧ S₂ ≠ S₅ ∧
      S₃ ≠ S₄ ∧ S₃ ≠ S₅ ∧ S₄ ≠ S₅ ∧
      (∀ x : ℝ, oneSidedMaxCdf 5 x 1 ≤ oneSidedMaxCdf 5 x S₃ ∧
        oneSidedMaxCdf 5 x 1 ≤ oneSidedMaxCdf 5 x S₅) ∧
      (OneSidedGaussianMaxConjecture 5 → ∀ x : ℝ,
        oneSidedMaxCdf 5 x S₁ ≤ oneSidedMaxCdf 5 x S₂ ∧
        oneSidedMaxCdf 5 x S₁ ≤ oneSidedMaxCdf 5 x S₃ ∧
        oneSidedMaxCdf 5 x S₁ ≤ oneSidedMaxCdf 5 x S₄ ∧
        oneSidedMaxCdf 5 x S₁ ≤ oneSidedMaxCdf 5 x S₅) := by
  intro S₁ S₂ S₃ S₄ S₅
  have hS₁ : IsCorrelationMatrix S₁ := isCorrelationMatrix_regularSimplexCorrMatrix 5
  have hS₁_det : S₁.det = 0 := det_regularSimplexCorrMatrix (by norm_num)
  have hS₂ : IsCorrelationMatrix S₂ := isCorrelationMatrix_one
  have hS₂_pd : S₂.PosDef := Matrix.PosDef.one
  have hS₃ : IsCorrelationMatrix S₃ :=
    isCorrelationMatrix_equicorrMatrix_of_nonneg 5 (by norm_num) (by norm_num)
  have hS₃_pd : S₃.PosDef := posDef_equicorrMatrix_of_nonneg 5 (by norm_num) (by norm_num)
  have hS₄ : IsCorrelationMatrix S₄ :=
    isCorrelationMatrix_ar1CorrMatrix 5 (by norm_num)
  have hS₄_pd : S₄.PosDef := posDef_ar1CorrMatrix 5 (by norm_num)
  have hS₅ : IsCorrelationMatrix S₅ :=
    isCorrelationMatrix_twoBlockEquicorrMatrix 2 3 (by norm_num) (by norm_num)
  have hS₅_pd : S₅.PosDef := posDef_twoBlockEquicorrMatrix 2 3 (by norm_num) (by norm_num)
  have he1 : S₁ 0 1 = -1 / 4 := by simp [S₁, regularSimplexCorrMatrix_apply]; norm_num
  have he2 : S₂ 0 1 = 0 := by simp [S₂]
  have he3 : S₃ 0 1 = 3 / 10 := by simp [S₃, equicorrMatrix_apply]
  have he4 : S₄ 0 1 = -1 / 2 := by simp [S₄, ar1CorrMatrix_apply]
  have he5 : S₅ 0 1 = 1 / 2 := by simp [S₅, twoBlockEquicorrMatrix_apply]
  have hn12 : S₁ ≠ S₂ := ne_of_entry_ne 0 1 (by rw [he1, he2]; norm_num)
  have hn13 : S₁ ≠ S₃ := ne_of_entry_ne 0 1 (by rw [he1, he3]; norm_num)
  have hn14 : S₁ ≠ S₄ := ne_of_entry_ne 0 1 (by rw [he1, he4]; norm_num)
  have hn15 : S₁ ≠ S₅ := ne_of_entry_ne 0 1 (by rw [he1, he5]; norm_num)
  have hn23 : S₂ ≠ S₃ := ne_of_entry_ne 0 1 (by rw [he2, he3]; norm_num)
  have hn24 : S₂ ≠ S₄ := ne_of_entry_ne 0 1 (by rw [he2, he4]; norm_num)
  have hn25 : S₂ ≠ S₅ := ne_of_entry_ne 0 1 (by rw [he2, he5]; norm_num)
  have hn34 : S₃ ≠ S₄ := ne_of_entry_ne 0 1 (by rw [he3, he4]; norm_num)
  have hn35 : S₃ ≠ S₅ := ne_of_entry_ne 0 1 (by rw [he3, he5]; norm_num)
  have hn45 : S₄ ≠ S₅ := ne_of_entry_ne 0 1 (by rw [he4, he5]; norm_num)
  have hnonneg3 : ∀ i j : Fin 5, 0 ≤ S₃ i j := fun i j ↦ by
    simp only [S₃, equicorrMatrix_apply]; split_ifs <;> norm_num
  have hnonneg5 : ∀ i j : Fin 5, 0 ≤ S₅ i j := fun i j ↦ by
    simp only [S₅, twoBlockEquicorrMatrix_apply]; split_ifs <;> norm_num
  refine ⟨hS₁, hS₁_det, hS₂, hS₂_pd, hS₃, hS₃_pd, hS₄, hS₄_pd, hS₅, hS₅_pd,
    hn12, hn13, hn14, hn15, hn23, hn24, hn25, hn34, hn35, hn45, ?_, ?_⟩
  · intro x
    exact ⟨oneSidedMaxCdf_one_le_of_nonneg x hS₃ hnonneg3,
      oneSidedMaxCdf_one_le_of_nonneg x hS₅ hnonneg5⟩
  · intro hConj x
    exact ⟨oneSidedMaxCdf_regularSimplex_le_of_conjecture (by norm_num) hConj hS₂ x,
      oneSidedMaxCdf_regularSimplex_le_of_conjecture (by norm_num) hConj hS₃ x,
      oneSidedMaxCdf_regularSimplex_le_of_conjecture (by norm_num) hConj hS₄ x,
      oneSidedMaxCdf_regularSimplex_le_of_conjecture (by norm_num) hConj hS₅ x⟩

/-- Section 4 benchmark (`n = 50`): the four correlation structures — identity `1`, equicorrelation
`equicorrMatrix 50 (3 / 10)`, signed AR(1) `ar1CorrMatrix 50 (-1 / 2)`, and equal-block
two-block equicorrelation `twoBlockEquicorrMatrix 25 25 (1 / 2)` — are all positive-definite
correlation matrices, pairwise distinct, with the nonnegative structures dominating `1`
unconditionally by Slepian's inequality and all four dominated by `regularSimplexCorrMatrix 50`
under `OneSidedGaussianMaxConjecture 50`. -/
theorem section4_fin50_corrMatrices_benchmark :
    let S₁ : Matrix (Fin 50) (Fin 50) ℝ := regularSimplexCorrMatrix 50
    let S₂ : Matrix (Fin 50) (Fin 50) ℝ := 1
    let S₃ : Matrix (Fin 50) (Fin 50) ℝ := equicorrMatrix 50 (3 / 10)
    let S₄ : Matrix (Fin 50) (Fin 50) ℝ := ar1CorrMatrix 50 (-1 / 2)
    let S₅ : Matrix (Fin 50) (Fin 50) ℝ := twoBlockEquicorrMatrix 25 25 (1 / 2)
    IsCorrelationMatrix S₂ ∧ S₂.PosDef ∧
      IsCorrelationMatrix S₃ ∧ S₃.PosDef ∧
      IsCorrelationMatrix S₄ ∧ S₄.PosDef ∧
      IsCorrelationMatrix S₅ ∧ S₅.PosDef ∧
      S₂ ≠ S₃ ∧ S₂ ≠ S₄ ∧ S₂ ≠ S₅ ∧
      S₃ ≠ S₄ ∧ S₃ ≠ S₅ ∧ S₄ ≠ S₅ ∧
      (∀ x : ℝ, oneSidedMaxCdf 50 x 1 ≤ oneSidedMaxCdf 50 x S₃ ∧
        oneSidedMaxCdf 50 x 1 ≤ oneSidedMaxCdf 50 x S₅) ∧
      (OneSidedGaussianMaxConjecture 50 → ∀ x : ℝ,
        oneSidedMaxCdf 50 x S₁ ≤ oneSidedMaxCdf 50 x S₂ ∧
        oneSidedMaxCdf 50 x S₁ ≤ oneSidedMaxCdf 50 x S₃ ∧
        oneSidedMaxCdf 50 x S₁ ≤ oneSidedMaxCdf 50 x S₄ ∧
        oneSidedMaxCdf 50 x S₁ ≤ oneSidedMaxCdf 50 x S₅) := by
  intro S₁ S₂ S₃ S₄ S₅
  have hS₂ : IsCorrelationMatrix S₂ := isCorrelationMatrix_one
  have hS₂_pd : S₂.PosDef := Matrix.PosDef.one
  have hS₃ : IsCorrelationMatrix S₃ :=
    isCorrelationMatrix_equicorrMatrix_of_nonneg 50 (by norm_num) (by norm_num)
  have hS₃_pd : S₃.PosDef := posDef_equicorrMatrix_of_nonneg 50 (by norm_num) (by norm_num)
  have hS₄ : IsCorrelationMatrix S₄ :=
    isCorrelationMatrix_ar1CorrMatrix 50 (by norm_num)
  have hS₄_pd : S₄.PosDef := posDef_ar1CorrMatrix 50 (by norm_num)
  have hS₅ : IsCorrelationMatrix S₅ :=
    isCorrelationMatrix_twoBlockEquicorrMatrix 25 25 (by norm_num) (by norm_num)
  have hS₅_pd : S₅.PosDef := posDef_twoBlockEquicorrMatrix 25 25 (by norm_num) (by norm_num)
  have he2 : S₂ 0 1 = 0 := by simp [S₂]
  have he3 : S₃ 0 1 = 3 / 10 := by simp [S₃, equicorrMatrix_apply]
  have he4 : S₄ 0 1 = -1 / 2 := by simp [S₄, ar1CorrMatrix_apply]
  have he5 : S₅ 0 1 = 1 / 2 := by simp [S₅, twoBlockEquicorrMatrix_apply]
  have hn23 : S₂ ≠ S₃ := ne_of_entry_ne 0 1 (by rw [he2, he3]; norm_num)
  have hn24 : S₂ ≠ S₄ := ne_of_entry_ne 0 1 (by rw [he2, he4]; norm_num)
  have hn25 : S₂ ≠ S₅ := ne_of_entry_ne 0 1 (by rw [he2, he5]; norm_num)
  have hn34 : S₃ ≠ S₄ := ne_of_entry_ne 0 1 (by rw [he3, he4]; norm_num)
  have hn35 : S₃ ≠ S₅ := ne_of_entry_ne 0 1 (by rw [he3, he5]; norm_num)
  have hn45 : S₄ ≠ S₅ := ne_of_entry_ne 0 1 (by rw [he4, he5]; norm_num)
  have hnonneg3 : ∀ i j : Fin 50, 0 ≤ S₃ i j := fun i j ↦ by
    simp only [S₃, equicorrMatrix_apply]; split_ifs <;> norm_num
  have hnonneg5 : ∀ i j : Fin 50, 0 ≤ S₅ i j := fun i j ↦ by
    simp only [S₅, twoBlockEquicorrMatrix_apply]; split_ifs <;> norm_num
  refine ⟨hS₂, hS₂_pd, hS₃, hS₃_pd, hS₄, hS₄_pd, hS₅, hS₅_pd,
    hn23, hn24, hn25, hn34, hn35, hn45, ?_, ?_⟩
  · intro x
    exact ⟨oneSidedMaxCdf_one_le_of_nonneg x hS₃ hnonneg3,
      oneSidedMaxCdf_one_le_of_nonneg x hS₅ hnonneg5⟩
  · intro hConj x
    exact ⟨oneSidedMaxCdf_regularSimplex_le_of_conjecture (by norm_num) hConj hS₂ x,
      oneSidedMaxCdf_regularSimplex_le_of_conjecture (by norm_num) hConj hS₃ x,
      oneSidedMaxCdf_regularSimplex_le_of_conjecture (by norm_num) hConj hS₄ x,
      oneSidedMaxCdf_regularSimplex_le_of_conjecture (by norm_num) hConj hS₅ x⟩

end Section4Benchmarks

end Papers.arxiv_2610_15188
