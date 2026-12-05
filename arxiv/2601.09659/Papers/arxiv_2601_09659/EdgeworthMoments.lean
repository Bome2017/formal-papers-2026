module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel de Carvalho, "On the Kolmogorov
   Superposition Theorem and Regular Means", arXiv:2601.09659, https://arxiv.org/abs/2601.09659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.Edgeworth
public import PaperLib.Probability.Moments.Kurtosis
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Papers.arxiv_2601_09659.UniversalCLT
public import TauCeti.Probability.Distributions.LogNormal.Basic

import PaperLib.Probability.CentralLimitTheorem.EdgeworthExpansion
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Edgeworth Expansion, Standardized CDFs, and LogNormal Moments (Sections 3.1–3.2)

This module formalizes the Edgeworth expansion, standardized distribution functions, and LogNormal
moment comparison from Sections 3.1 and 3.2 of Miguel de
Carvalho, *On the Kolmogorov Superposition Theorem and Regular Means* (`arXiv:2601.09659`):

1. **Hermite polynomials & literal Edgeworth display (`paper.tex:396–402`)**: `p₁, p₂, p₃` and
   their bridges to `Polynomial.hermite` (`2`, `3`, `5`), the literal two-term display
   `edgeworthCdfApprox` printed at `paper.tex:396–399`, Hall's two-term Edgeworth expansion
   `hallTwoTermCdfApprox` (with `γ² p₃(x) / (72 n)`), and their `Θ(n⁻¹)` separation.
2. **One-term Edgeworth expansion for `g(X_j)` & non-vacuity**: expresses standardized skewness
   directly via canonical `ProbabilityTheory.centralMoment X 3 P / √Var[X; P] ^ 3`, specializes
   `ProbabilityTheory.tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF` to
   `Y j ω := g (X j ω)` under Cramér's nonlattice condition, and supplies a nonzero-skewness
   (`γ₁ = 2`) Gamma witness `exists_edgeworthOneTerm_gen_gamma_witness`.
3. **LogNormal moment reduction (Section 3.2)**: proves that `Real.log` under
   `TauCeti.Probability.logNormalMeasure μ v` has zero standardized skewness and (for `v ≠ 0`) zero
   excess kurtosis, so `edgeworthCdfApprox` collapses identically to `Φ(x)`.
4. **Standardized CDFs `F_n(x)`, `G_n(x)`, and `F_n(x) = G_n(x) + o(1)` (`paper.tex:381–393`)**:
   defines `standardizedRegularMeanCdf` (`F_n`) and `standardizedGenMeanCdf` (`G_n`) and proves
   both pointwise convergence `F_n(x) - G_n(x) → 0` and uniform convergence
   `sup_x |F_n(x) - G_n(x)| → 0` directly from `tendstoInDistribution_universalCLT` and
   `tendstoInDistribution_inv_sqrt_mul_sum_sub`.
5. **Refutation of the claimed `F_n` Edgeworth expansion (`paper.tex:394–402, 438`)**: on the
   Section 3.2 `LogNormal(0, 1)` + `g = Real.log` setup, proves the exact identity
   `F_n(1) = Φ(√n log(1 + (√n)⁻¹))` for `1 ≤ n` and the exact limit
   `√n (F_n(1) - Φ(1)) → -(1 / 2) φ(1) ≠ 0`, disproving the claimed `o(n⁻¹)` (and even
   `o(n^{-1/2})`) Edgeworth expansion for `F_n` under all standing Theorem 5 hypotheses plus
   `ContDiffOn ℝ ⊤`, `MemLp ... 4`, and `IsCramerNonlattice`.

## Main declarations

* `Papers.arxiv_2601_09659.edgeworthHermiteP1`, `edgeworthHermiteP2`, `edgeworthHermiteP3`,
  and `edgeworthHermiteP1_eq_hermite`, `edgeworthHermiteP2_eq_hermite`,
  `edgeworthHermiteP3_eq_hermite`: Hermite polynomials `p₁, p₂, p₃` and bridges to
  `Polynomial.hermite {2,3,5}`.
* `Papers.arxiv_2601_09659.edgeworthCdfApprox`, `hallTwoTermCdfApprox`, and
  `not_tendsto_mul_edgeworthCdfApprox_sub_hallTwoTermCdfApprox`: literal `paper.tex:396–399`
  display vs. Hall's two-term expansion.
* `Papers.arxiv_2601_09659.centralMoment_three_gaussianReal_eq_zero`,
  `standardizedSkewness_log_logNormalMeasure_eq_zero`,
  `excessKurtosis_log_logNormalMeasure_eq_zero`, `edgeworthCdfApprox_logNormal_log_eq`:
  vanishing of standardized skewness and excess kurtosis for `Real.log` under `logNormalMeasure`.
* `Papers.arxiv_2601_09659.edgeworthCdfApprox_zero_kurtosis_eq_edgeworthOneTermCDF`,
  `tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF_gen`, and
  `exists_edgeworthOneTerm_gen_gamma_witness`: bridge to `ProbabilityTheory.edgeworthOneTermCDF`,
  one-term Edgeworth expansion for `g ∘ X`, and nonzero-skewness Gamma witness.
* `Papers.arxiv_2601_09659.standardizedRegularMeanCdf`, `standardizedGenMeanCdf`,
  `tendsto_standardizedRegularMeanCdf_sub_standardizedGenMeanCdf`, and
  `tendsto_sSup_abs_standardizedRegularMeanCdf_sub_standardizedGenMeanCdf`: `F_n(x)`, `G_n(x)`,
  and `F_n = G_n + o(1)`.
* `Papers.arxiv_2601_09659.standardizedRegularMeanCdf_logNormal_log_one`,
  `tendsto_sqrt_mul_standardizedRegularMeanCdf_logNormal_sub`,
  `not_tendsto_sqrt_mul_standardizedRegularMeanCdf_logNormal_sub_edgeworthCdfApprox`,
  `not_tendsto_mul_standardizedRegularMeanCdf_logNormal_sub_edgeworthCdfApprox`,
  `not_forall_tendsto_sqrt_mul_standardizedRegularMeanCdf_sub_edgeworthCdfApprox`, and
  `not_forall_tendsto_mul_standardizedRegularMeanCdf_sub_edgeworthCdfApprox`: refutation of the
  claimed `F_n` Edgeworth expansion.

## Source correspondence

* Section 3.1 (`\label{ls}`, `paper.tex:381–393`): `standardizedRegularMeanCdf`,
  `standardizedGenMeanCdf`, `tendsto_standardizedRegularMeanCdf_sub_standardizedGenMeanCdf`,
  `tendsto_sSup_abs_standardizedRegularMeanCdf_sub_standardizedGenMeanCdf`.
* Section 3.1 (`\label{ls}`, `paper.tex:394–402`) and Section 3.2 (`\label{cltvs}`,
  `paper.tex:420–438`): `edgeworthHermiteP1`–`edgeworthHermiteP3`, `edgeworthCdfApprox`,
  `hallTwoTermCdfApprox`, `standardizedSkewness_log_logNormalMeasure_eq_zero`,
  `excessKurtosis_log_logNormalMeasure_eq_zero`, `edgeworthCdfApprox_logNormal_log_eq`,
  `tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF_gen`,
  `standardizedRegularMeanCdf_logNormal_log_one`,
  `tendsto_sqrt_mul_standardizedRegularMeanCdf_logNormal_sub`,
  `not_tendsto_sqrt_mul_standardizedRegularMeanCdf_logNormal_sub_edgeworthCdfApprox`,
  `not_forall_tendsto_mul_standardizedRegularMeanCdf_sub_edgeworthCdfApprox`.

## Formalization notes

1. **Standardized skewness & `F_n - G_n` convergence**: Standardized skewness is expressed directly
   via canonical `ProbabilityTheory.centralMoment X 3 P / √Var[X; P] ^ 3` (matching
   `PaperLib.Probability.Moments.Central` and
   `PaperLib.Probability.CentralLimitTheorem.EdgeworthExpansion`), and `F_n(x) - G_n(x) → 0`
   (pointwise and uniform) is proved directly from `MeasureTheory.TendstoInDistribution` and
   `ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto`.
2. **Claimed `o(n⁻¹)` Edgeworth expansion for `F_n` (`paper.tex:394–402, 438`)**: Although
   `F_n(x) = G_n(x) + o(1)` holds, `F_n(x) - G_n(x)` is generally `Θ(n^{-1/2})`, not `o(n⁻¹)`.
   For `X_k ~ LogNormal(0, 1)` i.i.d. and `g = Real.log` on `(0, ∞)`, all standing hypotheses
   (plus `ContDiffOn ℝ ⊤`, `MemLp ... 4`, and `IsCramerNonlattice`) hold and `γ_g = κ_g = 0`,
   yet `F_n(1) = Φ(√n log(1 + (√n)⁻¹))` for `1 ≤ n` satisfies
   `√n (F_n(1) - Φ(1)) → -(1 / 2) φ(1) ≠ 0`, disproving both `o(n⁻¹)` and `o(n^{-1/2})`.
3. **Coefficient `κ_g²` vs. `γ_g²` (`paper.tex:399`)**: `paper.tex:399` prints
   `κ_g² p_3(x) / (72 n)` whereas Hall (2013, Section 2.6) has `γ_g² p_3(x) / (72 n)`.
   `edgeworthCdfApprox` records the literal formula from `paper.tex:396–399` and
   `hallTwoTermCdfApprox` records Hall's formula; both agree when `γ = κ = 0` and separate at
   order `Θ(n⁻¹)` whenever `γ² ≠ κ²` and `p₃(x) ≠ 0`.
-/

public section

namespace Papers.arxiv_2601_09659

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Hermite Polynomials, Literal Edgeworth Display, and Hall Two-Term Comparison -/

/-- First Hermite polynomial `p₁(x) = x² - 1` appearing in the two-term Edgeworth expansion. -/
def edgeworthHermiteP1 (x : ℝ) : ℝ :=
  x ^ 2 - 1

theorem edgeworthHermiteP1_def (x : ℝ) : edgeworthHermiteP1 x = x ^ 2 - 1 := by
  rw [edgeworthHermiteP1]

private lemma hermite_two : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
  rw [Polynomial.hermite_succ 1, Polynomial.hermite_one, Polynomial.derivative_X]
  ring

private lemma hermite_three : Polynomial.hermite 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
  rw [Polynomial.hermite_succ 2, hermite_two]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_one, Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one, mul_one,
    sub_zero]
  ring

private lemma hermite_four :
    Polynomial.hermite 4 = Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 + 3 := by
  rw [Polynomial.hermite_succ 3, hermite_three]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_mul,
    Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
    Nat.cast_ofNat, map_ofNat]
  ring

private lemma hermite_five :
    Polynomial.hermite 5 = Polynomial.X ^ 5 - 10 * Polynomial.X ^ 3 + 15 * Polynomial.X := by
  rw [Polynomial.hermite_succ 4, hermite_four]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
    Polynomial.derivative_X, mul_one, add_zero, Nat.cast_ofNat, map_ofNat]
  ring

/-- `edgeworthHermiteP1 x` coincides with the evaluation of the degree-2 probabilists' Hermite
polynomial `Polynomial.hermite 2` at `x`. -/
theorem edgeworthHermiteP1_eq_hermite (x : ℝ) :
    edgeworthHermiteP1 x = Polynomial.aeval x (Polynomial.hermite 2) := by
  rw [edgeworthHermiteP1_def, hermite_two]
  simp

/-- Second Hermite polynomial `p₂(x) = x³ - 3x` appearing in the two-term Edgeworth expansion. -/
def edgeworthHermiteP2 (x : ℝ) : ℝ :=
  x ^ 3 - 3 * x

theorem edgeworthHermiteP2_def (x : ℝ) : edgeworthHermiteP2 x = x ^ 3 - 3 * x := by
  rw [edgeworthHermiteP2]

/-- `edgeworthHermiteP2 x` coincides with the evaluation of the degree-3 probabilists' Hermite
polynomial `Polynomial.hermite 3` at `x`. -/
theorem edgeworthHermiteP2_eq_hermite (x : ℝ) :
    edgeworthHermiteP2 x = Polynomial.aeval x (Polynomial.hermite 3) := by
  rw [edgeworthHermiteP2_def, hermite_three]
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_mul, map_ofNat]

/-- Third Hermite polynomial `p₃(x) = x⁵ - 10x³ + 15x` appearing in the two-term Edgeworth
expansion. -/
def edgeworthHermiteP3 (x : ℝ) : ℝ :=
  x ^ 5 - 10 * x ^ 3 + 15 * x

theorem edgeworthHermiteP3_def (x : ℝ) : edgeworthHermiteP3 x = x ^ 5 - 10 * x ^ 3 + 15 * x := by
  rw [edgeworthHermiteP3]

/-- `edgeworthHermiteP3 x` coincides with the evaluation of the degree-5 probabilists' Hermite
polynomial `Polynomial.hermite 5` at `x`. -/
theorem edgeworthHermiteP3_eq_hermite (x : ℝ) :
    edgeworthHermiteP3 x = Polynomial.aeval x (Polynomial.hermite 5) := by
  rw [edgeworthHermiteP3_def, hermite_five]
  simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, map_mul, map_ofNat]

/-- Literal two-term Edgeworth CDF formula
`Φ(x) - φ(x) (γ p₁(x) / (6 √n) + κ p₂(x) / (24 n) + κ² p₃(x) / (72 n))`
from the source paper's Edgeworth display. It records `κ²` in the `72 n` term (whereas Hall's
two-term Edgeworth expansion uses `γ²`) and omits the `O(n^{-1/2})` delta-method shift separating
the standardized regular mean CDF from the standardized generator-sum CDF. -/
noncomputable def edgeworthCdfApprox (γ κ x : ℝ) (n : ℕ) : ℝ :=
  cdf (gaussianReal 0 1) x -
    gaussianPDFReal 0 1 x *
      (γ * edgeworthHermiteP1 x / (6 * √(n : ℝ)) +
        κ * edgeworthHermiteP2 x / (24 * (n : ℝ)) +
        κ ^ 2 * edgeworthHermiteP3 x / (72 * (n : ℝ)))

theorem edgeworthCdfApprox_def (γ κ x : ℝ) (n : ℕ) :
    edgeworthCdfApprox γ κ x n =
      cdf (gaussianReal 0 1) x -
        gaussianPDFReal 0 1 x *
          (γ * edgeworthHermiteP1 x / (6 * √(n : ℝ)) +
            κ * edgeworthHermiteP2 x / (24 * (n : ℝ)) +
            κ ^ 2 * edgeworthHermiteP3 x / (72 * (n : ℝ))) := by
  rw [edgeworthCdfApprox]

/-- When skewness and excess kurtosis vanish (`γ = 0`, `κ = 0`), `edgeworthCdfApprox` reduces
identically to the standard normal CDF `Φ(x)`. -/
@[simp]
theorem edgeworthCdfApprox_zero (x : ℝ) (n : ℕ) :
    edgeworthCdfApprox 0 0 x n = cdf (gaussianReal 0 1) x := by
  simp [edgeworthCdfApprox]

/-- Hall's canonical two-term Edgeworth CDF expansion for a standardized i.i.d. sum:
`Φ(x) - φ(x) (γ p₁(x) / (6 √n) + κ p₂(x) / (24 n) + γ² p₃(x) / (72 n))`. -/
noncomputable def hallTwoTermCdfApprox (γ κ x : ℝ) (n : ℕ) : ℝ :=
  cdf (gaussianReal 0 1) x -
    gaussianPDFReal 0 1 x *
      (γ * edgeworthHermiteP1 x / (6 * √(n : ℝ)) +
        κ * edgeworthHermiteP2 x / (24 * (n : ℝ)) +
        γ ^ 2 * edgeworthHermiteP3 x / (72 * (n : ℝ)))

theorem hallTwoTermCdfApprox_def (γ κ x : ℝ) (n : ℕ) :
    hallTwoTermCdfApprox γ κ x n =
      cdf (gaussianReal 0 1) x -
        gaussianPDFReal 0 1 x *
          (γ * edgeworthHermiteP1 x / (6 * √(n : ℝ)) +
            κ * edgeworthHermiteP2 x / (24 * (n : ℝ)) +
            γ ^ 2 * edgeworthHermiteP3 x / (72 * (n : ℝ))) := by
  rw [hallTwoTermCdfApprox]

/-- When skewness and excess kurtosis vanish (`γ = 0`, `κ = 0`), `hallTwoTermCdfApprox` reduces
identically to the standard normal CDF `Φ(x)`. -/
@[simp]
theorem hallTwoTermCdfApprox_zero (x : ℝ) (n : ℕ) :
    hallTwoTermCdfApprox 0 0 x n = cdf (gaussianReal 0 1) x := by
  simp [hallTwoTermCdfApprox]

/-- Scaled difference `n * (edgeworthCdfApprox γ κ x n - hallTwoTermCdfApprox γ κ x n)` converges
to `-φ(x) * ((κ² - γ²) p₃(x) / 72)`. -/
theorem tendsto_mul_edgeworthCdfApprox_sub_hallTwoTermCdfApprox (γ κ x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * (edgeworthCdfApprox γ κ x n - hallTwoTermCdfApprox γ κ x n))
      atTop (𝓝 (-gaussianPDFReal 0 1 x * ((κ ^ 2 - γ ^ 2) * edgeworthHermiteP3 x / 72))) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (edgeworthCdfApprox γ κ x n - hallTwoTermCdfApprox γ κ x n) =
        -gaussianPDFReal 0 1 x * ((κ ^ 2 - γ ^ 2) * edgeworthHermiteP3 x / 72) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [edgeworthCdfApprox_def, hallTwoTermCdfApprox_def]
    field_simp [hn_ne]
    ring
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- The `κ²` coefficient in `edgeworthCdfApprox` differs from Hall's `γ²` coefficient in
`hallTwoTermCdfApprox` at order `Θ(n⁻¹)` (witnessed at `γ = 0`, `κ = 1`, `x = 1`). -/
theorem not_tendsto_mul_edgeworthCdfApprox_sub_hallTwoTermCdfApprox :
    ¬ Tendsto
      (fun n : ℕ ↦ (n : ℝ) * (edgeworthCdfApprox 0 1 1 n - hallTwoTermCdfApprox 0 1 1 n))
      atTop (𝓝 0) := by
  intro htend
  have hlim := tendsto_mul_edgeworthCdfApprox_sub_hallTwoTermCdfApprox 0 1 1
  have heq := tendsto_nhds_unique htend hlim
  have hp3 : edgeworthHermiteP3 1 = 6 := by rw [edgeworthHermiteP3_def]; norm_num
  have hpdf : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
  rw [hp3] at heq
  linarith

/-! ### 2. Moments, LogNormal Reduction, and One-Term Edgeworth Expansion -/

/-- When excess kurtosis vanishes (`κ = 0`), `edgeworthCdfApprox` equals the canonical one-term
Edgeworth CDF `ProbabilityTheory.edgeworthOneTermCDF` for every sample size `n`. -/
theorem edgeworthCdfApprox_zero_kurtosis_eq_edgeworthOneTermCDF (γ x : ℝ) (n : ℕ) :
    edgeworthCdfApprox γ 0 x n = ProbabilityTheory.edgeworthOneTermCDF γ n x := by
  rw [edgeworthCdfApprox_def, ProbabilityTheory.edgeworthOneTermCDF_def]
  dsimp [edgeworthHermiteP1]
  ring

/-- The third central moment of any real Gaussian distribution `gaussianReal μ v` vanishes. -/
theorem centralMoment_three_gaussianReal_eq_zero (μ : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.centralMoment (id : ℝ → ℝ) 3 (gaussianReal μ v) = 0 :=
  TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal μ v 1

private lemma centralMoment_three_eq_zero_of_map_gaussianReal {α : Type*} [MeasurableSpace α]
    {P : Measure α} {Y : α → ℝ} (hY : AEMeasurable Y P) {μ : ℝ} {v : ℝ≥0}
    (hmap : P.map Y = gaussianReal μ v) :
    ProbabilityTheory.centralMoment Y 3 P = 0 := by
  have hm1 : ∫ y, y ∂(P.map Y) = ∫ ω, Y ω ∂P := integral_map hY aestronglyMeasurable_id
  have hm3 : ∫ y, (y - ∫ ω', Y ω' ∂P) ^ 3 ∂(P.map Y) =
      ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ 3 ∂P := integral_map hY (by fun_prop)
  have hcm : ProbabilityTheory.centralMoment Y 3 P =
      ProbabilityTheory.centralMoment (id : ℝ → ℝ) 3 (gaussianReal μ v) := by
    rw [← hmap]
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq, hm1, hm3]
  rw [hcm, centralMoment_three_gaussianReal_eq_zero]

/-- Under the log-normal distribution `TauCeti.Probability.logNormalMeasure μ v`, `Real.log` has
exact Gaussian law `gaussianReal μ v`, so its standardized skewness is `0`. -/
theorem standardizedSkewness_log_logNormalMeasure_eq_zero (μ : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.centralMoment Real.log 3 (TauCeti.Probability.logNormalMeasure μ v) /
      √Var[Real.log; TauCeti.Probability.logNormalMeasure μ v] ^ 3 = 0 := by
  have hlaw : (TauCeti.Probability.logNormalMeasure μ v).map Real.log = gaussianReal μ v := by
    rw [TauCeti.Probability.logNormalMeasure_map_exp,
      Measure.map_map Real.measurable_log Real.measurable_exp]
    have hcomp : Real.log ∘ Real.exp = id := funext Real.log_exp
    rw [hcomp, Measure.map_id]
  rw [centralMoment_three_eq_zero_of_map_gaussianReal Real.measurable_log.aemeasurable hlaw,
    zero_div]

/-- Under `TauCeti.Probability.logNormalMeasure μ v` with `v ≠ 0`, `Real.log` has Gaussian law
`gaussianReal μ v`, so its canonical excess kurtosis vanishes identically. -/
theorem excessKurtosis_log_logNormalMeasure_eq_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ProbabilityTheory.excessKurtosis Real.log (TauCeti.Probability.logNormalMeasure μ v) = 0 := by
  have hlaw : (TauCeti.Probability.logNormalMeasure μ v).map Real.log = gaussianReal μ v := by
    rw [TauCeti.Probability.logNormalMeasure_map_exp,
      Measure.map_map Real.measurable_log Real.measurable_exp]
    have hcomp : Real.log ∘ Real.exp = id := funext Real.log_exp
    rw [hcomp, Measure.map_id]
  rw [ProbabilityTheory.excessKurtosis_def,
    ← ProbabilityTheory.pearsonKurtosis_id_map Real.measurable_log.aemeasurable, hlaw,
    ← ProbabilityTheory.excessKurtosis_def, ProbabilityTheory.excessKurtosis_id_gaussianReal μ hv]

/-- For any log-normal law with positive variance (`v ≠ 0`), substituting the standardized
skewness and excess kurtosis of `Real.log` into `edgeworthCdfApprox` collapses identically to the
standard normal CDF `Φ(x)`. -/
theorem edgeworthCdfApprox_logNormal_log_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) (n : ℕ) :
    edgeworthCdfApprox
      (ProbabilityTheory.centralMoment Real.log 3 (TauCeti.Probability.logNormalMeasure μ v) /
        √Var[Real.log; TauCeti.Probability.logNormalMeasure μ v] ^ 3)
      (ProbabilityTheory.excessKurtosis Real.log (TauCeti.Probability.logNormalMeasure μ v))
      x n = cdf (gaussianReal 0 1) x := by
  rw [standardizedSkewness_log_logNormalMeasure_eq_zero,
    excessKurtosis_log_logNormalMeasure_eq_zero μ hv, edgeworthCdfApprox_zero]

/-- One-term Edgeworth expansion for the standardized sum of `g(X_j)` under Cramér's nonlattice
condition on `g(X_0)` (specializing
`ProbabilityTheory.tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF`). -/
theorem tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF_gen
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    {X : ℕ → α → ℝ} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |g (X 0 ω)| ^ 3) P)
    (hvar : 0 < Var[fun ω ↦ g (X 0 ω); P])
    (hcramer : ProbabilityTheory.IsCramerNonlattice
      (Measure.map (fun ω ↦ g (X 0 ω)) P)) :
    Tendsto
      (fun n : ℕ ↦ √(n : ℝ) *
        sSup (Set.range fun z : ℝ ↦
          |P.real {ω | (√Var[fun ω ↦ g (X 0 ω); P] * √(n : ℝ))⁻¹ *
              ∑ j ∈ Finset.range n, (g (X j ω) - ∫ ω', g (X 0 ω') ∂P) ≤ z} -
            ProbabilityTheory.edgeworthOneTermCDF
              (ProbabilityTheory.centralMoment (fun ω ↦ g (X 0 ω)) 3 P /
                √Var[fun ω ↦ g (X 0 ω); P] ^ 3) n z|))
      atTop (𝓝 0) := by
  let Y : ℕ → α → ℝ := fun j ω ↦ g (X j ω)
  have hindY : iIndepFun Y P := hind.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hidentY : ∀ j : ℕ, IdentDistrib (Y j) (Y 0) P P := fun j ↦ (hident j).comp hg_meas
  have hskew : (∫ ω, (Y 0 ω - ∫ ω', Y 0 ω' ∂P) ^ 3 ∂P) / √Var[Y 0; P] ^ 3 =
      ProbabilityTheory.centralMoment (Y 0) 3 P / √Var[Y 0; P] ^ 3 := rfl
  simpa [Y, hskew] using
    ProbabilityTheory.tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF
      hindY hidentY hint3 hvar hcramer

/-- Non-vacuity witness with nonzero skewness (`γ₁ = 2`) for
`tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF_gen` on
`Measure.infinitePi (fun _ : ℕ ↦ gammaMeasure 1 1)` with coordinate projections and `g = id`. -/
theorem exists_edgeworthOneTerm_gen_gamma_witness :
    ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      Measurable (id : ℝ → ℝ) ∧
      iIndepFun X (P : Measure (ℕ → ℝ)) ∧
      (∀ j : ℕ, IdentDistrib (X j) (X 0) (P : Measure (ℕ → ℝ)) (P : Measure (ℕ → ℝ))) ∧
      Integrable (fun ω ↦ |(id : ℝ → ℝ) (X 0 ω)| ^ 3) (P : Measure (ℕ → ℝ)) ∧
      0 < Var[fun ω ↦ (id : ℝ → ℝ) (X 0 ω); (P : Measure (ℕ → ℝ))] ∧
      ProbabilityTheory.IsCramerNonlattice
        (Measure.map (fun ω ↦ (id : ℝ → ℝ) (X 0 ω)) (P : Measure (ℕ → ℝ))) ∧
      ProbabilityTheory.centralMoment (fun ω ↦ (id : ℝ → ℝ) (X 0 ω)) 3
          (P : Measure (ℕ → ℝ)) /
        √Var[fun ω ↦ (id : ℝ → ℝ) (X 0 ω); (P : Measure (ℕ → ℝ))] ^ 3 = 2 ∧
      Tendsto
        (fun n : ℕ ↦ √(n : ℝ) *
          sSup (Set.range fun z : ℝ ↦
            |(P : Measure (ℕ → ℝ)).real {ω |
                (√Var[fun ω' ↦ (id : ℝ → ℝ) (X 0 ω'); (P : Measure (ℕ → ℝ))] *
                  √(n : ℝ))⁻¹ *
                ∑ j ∈ Finset.range n, ((id : ℝ → ℝ) (X j ω) -
                  ∫ ω', (id : ℝ → ℝ) (X 0 ω') ∂(P : Measure (ℕ → ℝ))) ≤ z} -
              ProbabilityTheory.edgeworthOneTermCDF 2 n z|))
        atTop (𝓝 0) := by
  have hγ := ProbabilityTheory.exists_edgeworthOneTerm_gammaMeasure_witness
  have : IsProbabilityMeasure (gammaMeasure 1 1) := hγ.1
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gammaMeasure 1 1)
  let P : ProbabilityMeasure (ℕ → ℝ) := ⟨P₀, inferInstance⟩
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hP_coe : (P : Measure (ℕ → ℝ)) = P₀ := rfl
  have hind : iIndepFun X (P : Measure (ℕ → ℝ)) := by
    rw [hP_coe]
    exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ gammaMeasure 1 1)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hlaw (i : ℕ) : HasLaw (X i) (gammaMeasure 1 1) (P : Measure (ℕ → ℝ)) := by
    rw [hP_coe]
    exact ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) (P : Measure (ℕ → ℝ)) (P : Measure (ℕ → ℝ)) :=
    fun j ↦ (hlaw j).identDistrib (hlaw 0)
  have hmap0 : Measure.map (X 0) (P : Measure (ℕ → ℝ)) = gammaMeasure 1 1 := (hlaw 0).map_eq
  have hint3 : Integrable (fun ω ↦ |(id : ℝ → ℝ) (X 0 ω)| ^ 3) (P : Measure (ℕ → ℝ)) := by
    have h1 : Integrable (fun x : ℝ ↦ |x| ^ 3) (Measure.map (X 0) (P : Measure (ℕ → ℝ))) :=
      hmap0 ▸ hγ.2.1
    exact (integrable_map_measure (f := X 0) (g := fun x : ℝ ↦ |x| ^ 3)
      (by fun_prop) (hlaw 0).aemeasurable).mp h1
  have hvar_eq : Var[fun ω ↦ (id : ℝ → ℝ) (X 0 ω); (P : Measure (ℕ → ℝ))] =
      Var[id; gammaMeasure 1 1] := by
    rw [← hmap0]
    exact (variance_map aemeasurable_id (hlaw 0).aemeasurable).symm
  have hvar : 0 < Var[fun ω ↦ (id : ℝ → ℝ) (X 0 ω); (P : Measure (ℕ → ℝ))] :=
    hvar_eq ▸ hγ.2.2.1
  have hcramer : ProbabilityTheory.IsCramerNonlattice
      (Measure.map (fun ω ↦ (id : ℝ → ℝ) (X 0 ω)) (P : Measure (ℕ → ℝ))) := by
    simpa only [id_eq, hmap0] using hγ.2.2.2.1
  have hcm_eq : ProbabilityTheory.centralMoment (fun ω ↦ (id : ℝ → ℝ) (X 0 ω)) 3
      (P : Measure (ℕ → ℝ)) =
      ∫ x : ℝ, (x - ∫ y : ℝ, y ∂gammaMeasure 1 1) ^ 3 ∂gammaMeasure 1 1 := by
    have hm : ∫ ω, X 0 ω ∂(P : Measure (ℕ → ℝ)) = ∫ y : ℝ, y ∂gammaMeasure 1 1 :=
      (hlaw 0).integral_eq
    have hcm_map := integral_map (hlaw 0).aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦
        (x - ∫ y : ℝ, y ∂gammaMeasure 1 1) ^ 3).aestronglyMeasurable
    rw [hmap0] at hcm_map
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq, hm]
    exact hcm_map.symm
  have hskew : ProbabilityTheory.centralMoment (fun ω ↦ (id : ℝ → ℝ) (X 0 ω)) 3
      (P : Measure (ℕ → ℝ)) /
      √Var[fun ω ↦ (id : ℝ → ℝ) (X 0 ω); (P : Measure (ℕ → ℝ))] ^ 3 = 2 := by
    rw [hcm_eq, hvar_eq]
    exact hγ.2.2.2.2.1
  have htend := tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF_gen
    measurable_id hind hident hint3 hvar hcramer
  rw [hskew] at htend
  exact ⟨P, X, measurable_id, hind, hident, hint3, hvar, hcramer, hskew, htend⟩

/-! ### 3. Standardized CDFs `F_n(x)`, `G_n(x)`, and `F_n(x) = G_n(x) + o(1)` -/

/-- Distribution function `F_n(x)` of the standardized regular mean
`√n * (M_g(X₀, ..., X_{n-1}) - E_g(X₀)) / (√Var(g(X₀)) / g')`. -/
noncomputable def standardizedRegularMeanCdf {α : Type*} [MeasurableSpace α]
    (Ω : Set ℝ) (g : ℝ → ℝ) (P : Measure α) (X : ℕ → α → ℝ) (g' : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  P.real {ω | √(n : ℝ) *
    ((regularMean Ω g n (fun k : Fin n ↦ X k.1 ω) - kolmogorovExpectation Ω g P (X 0)) /
      (√Var[fun ω' ↦ g (X 0 ω'); P] / g')) ≤ x}

theorem standardizedRegularMeanCdf_def {α : Type*} [MeasurableSpace α]
    (Ω : Set ℝ) (g : ℝ → ℝ) (P : Measure α) (X : ℕ → α → ℝ) (g' : ℝ) (n : ℕ) (x : ℝ) :
    standardizedRegularMeanCdf Ω g P X g' n x =
      P.real {ω | √(n : ℝ) *
        ((regularMean Ω g n (fun k : Fin n ↦ X k.1 ω) - kolmogorovExpectation Ω g P (X 0)) /
          (√Var[fun ω' ↦ g (X 0 ω'); P] / g')) ≤ x} := by
  rw [standardizedRegularMeanCdf]

/-- Distribution function `G_n(x)` of the standardized sample mean of `g(X_j)`,
`√n * (n⁻¹ ∑_{j < n} g(X_j) - E[g(X₀)]) / √Var(g(X₀))`. -/
noncomputable def standardizedGenMeanCdf {α : Type*} [MeasurableSpace α]
    (g : ℝ → ℝ) (P : Measure α) (X : ℕ → α → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  P.real {ω | √(n : ℝ) *
    ((TauCeti.finiteMean ℝ (fun k : Fin n ↦ g (X k.1 ω)) - ∫ ω', g (X 0 ω') ∂P) /
      √Var[fun ω' ↦ g (X 0 ω'); P]) ≤ x}

theorem standardizedGenMeanCdf_def {α : Type*} [MeasurableSpace α]
    (g : ℝ → ℝ) (P : Measure α) (X : ℕ → α → ℝ) (n : ℕ) (x : ℝ) :
    standardizedGenMeanCdf g P X n x =
      P.real {ω | √(n : ℝ) *
        ((TauCeti.finiteMean ℝ (fun k : Fin n ↦ g (X k.1 ω)) - ∫ ω', g (X 0 ω') ∂P) /
          √Var[fun ω' ↦ g (X 0 ω'); P]) ≤ x} := by
  rw [standardizedGenMeanCdf]

/-- Expresses `standardizedGenMeanCdf g P X n x` directly in terms of the normalized sum
`(√Var(g(X₀)) * √n)⁻¹ * ∑_{j < n} (g(X_j) - E[g(X₀)])` for every `n : ℕ`. -/
theorem standardizedGenMeanCdf_eq_measureReal_sum {α : Type*} [MeasurableSpace α]
    (g : ℝ → ℝ) (P : Measure α) (X : ℕ → α → ℝ) (n : ℕ) (x : ℝ) :
    standardizedGenMeanCdf g P X n x =
      P.real {ω | (√Var[fun ω' ↦ g (X 0 ω'); P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (g (X j ω) - ∫ ω', g (X 0 ω') ∂P) ≤ x} := by
  rw [standardizedGenMeanCdf_def]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
    have hsq_ne : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hsum : ∑ j ∈ Finset.range n, (g (X j ω) - ∫ ω', g (X 0 ω') ∂P) =
        ∑ k : Fin n, g (X k.1 ω) - (n : ℝ) * ∫ ω', g (X 0 ω') ∂P := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ g (X k ω))]
    have hval : √(n : ℝ) *
        ((TauCeti.finiteMean ℝ (fun k : Fin n ↦ g (X k.1 ω)) - ∫ ω', g (X 0 ω') ∂P) /
          √Var[fun ω' ↦ g (X 0 ω'); P]) =
        (√Var[fun ω' ↦ g (X 0 ω'); P] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (g (X j ω) - ∫ ω', g (X 0 ω') ∂P) := by
      rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, hsum]
      by_cases hv : √Var[fun ω' ↦ g (X 0 ω'); P] = 0
      · simp [hv]
      · field_simp [hv, hsq_ne]; rw [sq, hsq]
    rw [hval]

private lemma tendsto_measureReal_Iic_cdf_of_tendstoInDistribution_gaussianReal_zero_one
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {Z : ℕ → α → ℝ}
    (hZ : TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1))
    (x : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | Z n ω ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨P.map (Z n),
    (Measure.isProbabilityMeasure_map_iff (hZ.forall_aemeasurable n)).mpr inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨(gaussianReal 0 1).map id, inferInstance⟩
  have hfront : μ (frontier (Set.Iic x)) = 0 := by
    rw [← ENNReal.coe_eq_zero, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    change ((gaussianReal 0 1).map id) (frontier (Set.Iic x)) = 0
    rw [frontier_Iic, Measure.map_id, measure_singleton]
  have ht_real : Tendsto (fun n : ℕ ↦ (μs n (Set.Iic x) : ℝ)) atTop
      (𝓝 (μ (Set.Iic x) : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hZ.tendsto hfront)
  have hlim_eq : (μ (Set.Iic x) : ℝ) = cdf (gaussianReal 0 1) x := by
    change ((gaussianReal 0 1).map id).real (Set.Iic x) = cdf (gaussianReal 0 1) x
    rw [Measure.map_id, ← cdf_eq_real]
  rw [hlim_eq] at ht_real
  refine ht_real.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  change (P.map (Z n)).real (Set.Iic x) = P.real {ω | Z n ω ≤ x}
  rw [measureReal_def, Measure.map_apply_of_aemeasurable (hZ.forall_aemeasurable n)
    measurableSet_Iic, ← measureReal_def]
  rfl

private lemma tendstoInDistribution_congr_scale_gaussianReal {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {U V : ℕ → α → ℝ} {v : ℝ≥0} {c : ℝ}
    (hU : TendstoInDistribution U atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v))
    (hUV : ∀ n ω, c * U n ω = V n ω) (hc : (c ^ 2) * (v : ℝ) = 1) :
    TendstoInDistribution V atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hcomp := hU.continuous_comp (continuous_const_mul c)
  have hlaw : (gaussianReal 0 v).map (fun z : ℝ ↦ c * z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective; simpa using hc
  refine ⟨fun n ↦ (hcomp.forall_aemeasurable n).congr
    (Filter.Eventually.of_forall fun ω ↦ hUV n ω), measurable_id.aemeasurable, ?_⟩
  have hcongr : ∀ n : ℕ,
      (⟨P.map (fun ω ↦ c * U n ω),
        (Measure.isProbabilityMeasure_map_iff (hcomp.forall_aemeasurable n)).mpr
          inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P.map (V n),
        (Measure.isProbabilityMeasure_map_iff ((hcomp.forall_aemeasurable n).congr
          (Filter.Eventually.of_forall fun ω ↦ hUV n ω))).mpr inferInstance⟩ := by
    intro n; apply Subtype.ext
    exact Measure.map_congr (Filter.Eventually.of_forall fun ω ↦ hUV n ω)
  have hlim : (⟨(gaussianReal 0 v).map ((fun z : ℝ ↦ c * z) ∘ id), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map id, inferInstance⟩ := by
    apply Subtype.ext; simpa [Function.comp_id, Measure.map_id] using hlaw
  exact (hlim ▸ hcomp.tendsto).congr fun n ↦ hcongr n

/-- Pointwise CLT convergence of the standardized regular mean CDF `F_n(x)` to `Φ(x)`. -/
theorem tendsto_standardizedRegularMeanCdf {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P]
    {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g) (hg_meas : Measurable g)
    {X : ℕ → α → ℝ} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hMemLp : MemLp (fun ω ↦ g (X 0 ω)) 2 P)
    (hvar : 0 < Var[fun ω ↦ g (X 0 ω); P])
    (hint : (∫ ω, g (X 0 ω) ∂P) ∈ g '' Ω)
    (hθ_int : kolmogorovExpectation Ω g P (X 0) ∈ interior Ω)
    {g' : ℝ} (hderiv : HasDerivAt g g' (kolmogorovExpectation Ω g P (X 0))) (hg' : g' ≠ 0)
    (x : ℝ) :
    Tendsto (fun n : ℕ ↦ standardizedRegularMeanCdf Ω g P X g' n x) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
  let σ : ℝ := √Var[fun ω ↦ g (X 0 ω); P]
  let v₁ : ℝ≥0 := ⟨Var[fun ω ↦ g (X 0 ω); P] / g' ^ 2,
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)⟩
  have hclt := tendstoInDistribution_universalCLT hg hg_meas hind hident hMemLp hint hθ_int
    hderiv hg' (W := id) (P' := gaussianReal 0 v₁) HasLaw.id
  have hZ := tendstoInDistribution_congr_scale_gaussianReal hclt (c := g' / σ)
    (V := fun n ω ↦ √(n : ℝ) *
      ((regularMean Ω g n (fun k : Fin n ↦ X k.1 ω) - kolmogorovExpectation Ω g P (X 0)) /
        (σ / g')))
    (fun n ω ↦ by field_simp [hg']) (by
      change (g' / σ) ^ 2 * (Var[fun ω ↦ g (X 0 ω); P] / g' ^ 2) = 1
      rw [div_pow, Real.sq_sqrt hvar.le]; field_simp [hvar.ne', hg'])
  simpa only [standardizedRegularMeanCdf_def, σ] using
    tendsto_measureReal_Iic_cdf_of_tendstoInDistribution_gaussianReal_zero_one hZ x

/-- Pointwise CLT convergence of the standardized generator-sum CDF `G_n(x)` to `Φ(x)`. -/
theorem tendsto_standardizedGenMeanCdf {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    {X : ℕ → α → ℝ} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hMemLp : MemLp (fun ω ↦ g (X 0 ω)) 2 P)
    (hvar : 0 < Var[fun ω ↦ g (X 0 ω); P])
    (x : ℝ) :
    Tendsto (fun n : ℕ ↦ standardizedGenMeanCdf g P X n x) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
  let Y : ℕ → α → ℝ := fun k ω ↦ g (X k ω)
  let μ₀ : ℝ := ∫ ω, Y 0 ω ∂P
  let v₀ : ℝ≥0 := Var[Y 0; P].toNNReal
  let σ : ℝ := √Var[Y 0; P]
  have hbase : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * μ₀))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v₀) :=
    tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id hMemLp
      (hind.comp (fun _ ↦ g) (fun _ ↦ hg_meas)) (fun j ↦ (hident j).comp hg_meas)
  have hZ := tendstoInDistribution_congr_scale_gaussianReal hbase (c := σ⁻¹)
    (V := fun n ω ↦ (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (Y j ω - μ₀))
    (fun n ω ↦ by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_inv_rev, mul_comm (√(n : ℝ))⁻¹ σ⁻¹, mul_assoc])
    (by
      have hσ2 : σ ^ 2 = Var[Y 0; P] := Real.sq_sqrt hvar.le
      simp only [v₀, Real.coe_toNNReal _ (variance_nonneg _ _), inv_pow]
      rw [hσ2]
      exact inv_mul_cancel₀ hvar.ne')
  exact (tendsto_measureReal_Iic_cdf_of_tendstoInDistribution_gaussianReal_zero_one hZ x).congr
    fun n ↦ (standardizedGenMeanCdf_eq_measureReal_sum g P X n x).symm

/-- Pointwise asymptotic equivalence `F_n(x) = G_n(x) + o(1)` between standardized regular and
generator-sum means. -/
theorem tendsto_standardizedRegularMeanCdf_sub_standardizedGenMeanCdf {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g) (hg_meas : Measurable g)
    {X : ℕ → α → ℝ} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hMemLp : MemLp (fun ω ↦ g (X 0 ω)) 2 P)
    (hvar : 0 < Var[fun ω ↦ g (X 0 ω); P])
    (hint : (∫ ω, g (X 0 ω) ∂P) ∈ g '' Ω)
    (hθ_int : kolmogorovExpectation Ω g P (X 0) ∈ interior Ω)
    {g' : ℝ} (hderiv : HasDerivAt g g' (kolmogorovExpectation Ω g P (X 0))) (hg' : g' ≠ 0)
    (x : ℝ) :
    Tendsto (fun n : ℕ ↦ standardizedRegularMeanCdf Ω g P X g' n x -
      standardizedGenMeanCdf g P X n x) atTop (𝓝 0) := by
  simpa only [sub_self] using
    (tendsto_standardizedRegularMeanCdf hg hg_meas hind hident hMemLp hvar hint hθ_int
      hderiv hg' x).sub (tendsto_standardizedGenMeanCdf hg_meas hind hident hMemLp hvar x)

private lemma tendsto_sSup_abs_sub_cdf_gaussianReal_of_monotone
    (H : ℕ → ℝ → ℝ) (hmono : ∀ n, Monotone (H n)) (h0 : ∀ n x, 0 ≤ H n x)
    (h1 : ∀ n x, H n x ≤ 1)
    (htend : ∀ x : ℝ, Tendsto (fun n ↦ H n x) atTop (𝓝 (cdf (gaussianReal 0 1) x))) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦ |H n x - cdf (gaussianReal 0 1) x|))
      atTop (𝓝 0) := by
  let Φ : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) x
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hΦ_mono : Monotone Φ := fun _ _ hab ↦ monotone_cdf (gaussianReal 0 1) hab
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a₀, ha₀⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually
    (Iio_mem_nhds (by positivity : 0 < ε / 4))).exists_forall_of_atBot
  obtain ⟨b₀, hb₀⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (Ioi_mem_nhds (by linarith : 1 - ε / 4 < 1))).exists_forall_of_atTop
  let a : ℝ := min a₀ 0
  let b : ℝ := max b₀ 1
  have ha_lt : a < b := lt_of_le_of_lt (min_le_right a₀ 0)
    (lt_of_lt_of_le zero_lt_one (le_max_right b₀ 1))
  have hΦa : Φ a < ε / 4 := ha₀ a (min_le_left a₀ 0)
  have hΦb : 1 - ε / 4 < Φ b := hb₀ b (le_max_left b₀ 1)
  have hunif := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous
    hΦ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 4) (by positivity)
  obtain ⟨K, hK_pos, hK⟩ : ∃ K : ℕ, 0 < K ∧ (b - a) / (K : ℝ) < δ := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨K + 1, Nat.succ_pos K, ?_⟩
    have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
    rw [div_lt_iff₀ hK1_pos, mul_comm]
    have hK' : (b - a) / δ < ((K + 1 : ℕ) : ℝ) := hK.trans (by push_cast; linarith)
    exact (div_lt_iff₀ hδ_pos).mp hK'
  let t : Fin (K + 1) → ℝ := fun i ↦ a + (i.1 : ℝ) * (b - a) / (K : ℝ)
  have ht0 : t 0 = a := by simp [t]
  have htK : t ⟨K, Nat.lt_succ_self K⟩ = b := by
    dsimp only [t]; field_simp [Nat.cast_ne_zero.mpr hK_pos.ne']; ring
  have ht_mem (i : Fin (K + 1)) : t i ∈ Set.Icc a b := by
    refine ⟨?_, ?_⟩
    · dsimp only [t]
      linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg i.1) (sub_nonneg.mpr ha_lt.le))
        (Nat.cast_nonneg K)]
    · dsimp only [t]
      have hstep : (i.1 : ℝ) * (b - a) / (K : ℝ) ≤ b - a := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hK_pos), mul_comm (b - a) (K : ℝ)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2))
          (sub_nonneg.mpr ha_lt.le)
      linarith
  have hev_fin : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (K + 1), |H n (t i) - Φ (t i)| < ε / 4 :=
    Filter.eventually_all.mpr fun i ↦ by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (htend (t i))) (ε / 4) (by positivity)
  filter_upwards [hev_fin] with n hn
  have hpt (x : ℝ) : |H n x - Φ x| ≤ ε / 2 := by
    rcases le_or_gt x a with hxa | hxa
    · have hHa : H n a < Φ a + ε / 4 := by
        have := hn 0; rw [ht0] at this; linarith [(abs_lt.mp this).2]
      rw [abs_le]
      constructor
      · linarith [h0 n x, hΦ_mono hxa, hΦa]
      · linarith [hmono n hxa, hHa, hΦa, cdf_nonneg (gaussianReal 0 1) x]
    · rcases le_or_gt b x with hbx | hbx
      · have hHb : Φ b - ε / 4 < H n b := by
          have := hn ⟨K, Nat.lt_succ_self K⟩; rw [htK] at this; linarith [(abs_lt.mp this).1]
        rw [abs_le]
        constructor
        · linarith [hmono n hbx, hHb, hΦb, cdf_le_one (gaussianReal 0 1) x]
        · linarith [h1 n x, hΦ_mono hbx, hΦb]
      · have hlen : 0 < b - a := sub_pos.mpr ha_lt
        have hidx_nn : 0 ≤ (x - a) * (K : ℝ) / (b - a) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hxa.le) (Nat.cast_nonneg _)) hlen.le
        have hidx_lt : (x - a) * (K : ℝ) / (b - a) < (K : ℝ) := by
          rw [div_lt_iff₀ hlen, mul_comm (K : ℝ) (b - a)]
          exact mul_lt_mul_of_pos_right (by linarith) (Nat.cast_pos.mpr hK_pos)
        let j : ℕ := Nat.floor ((x - a) * (K : ℝ) / (b - a))
        have hj_lt : j < K := by
          rw [← Nat.cast_lt (α := ℝ)]; exact (Nat.floor_le hidx_nn).trans_lt hidx_lt
        let i₀ : Fin (K + 1) := ⟨j, Nat.lt_succ_of_lt hj_lt⟩
        let i₁ : Fin (K + 1) := ⟨j + 1, Nat.succ_lt_succ hj_lt⟩
        have hj_le : t i₀ ≤ x := by
          dsimp only [t, i₀]
          have hmul : (j : ℝ) * (b - a) / (K : ℝ) ≤ x - a := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hK_pos)]
            exact (mul_le_mul_of_nonneg_right (Nat.floor_le hidx_nn) hlen.le).trans_eq
              (by field_simp [hlen.ne'])
          linarith
        have hx_le : x ≤ t i₁ := by
          dsimp only [t, i₁]
          have hfl : (x - a) * (K : ℝ) / (b - a) < ((j + 1 : ℕ) : ℝ) := by
            simpa [j] using Nat.lt_floor_add_one ((x - a) * (K : ℝ) / (b - a))
          have hmul : x - a ≤ ((j + 1 : ℕ) : ℝ) * (b - a) / (K : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hK_pos)]; exact ((div_lt_iff₀ hlen).mp hfl).le
          linarith
        have hgap : dist (t i₁) (t i₀) < δ := by
          rw [Real.dist_eq, show t i₁ - t i₀ = (b - a) / (K : ℝ) by
            dsimp only [t, i₀, i₁]; push_cast; ring, abs_of_nonneg (by positivity)]
          exact hK
        have hΦ_diff : |Φ (t i₁) - Φ (t i₀)| < ε / 4 := by
          simpa only [Real.dist_eq] using hδ (t i₁) (ht_mem i₁) (t i₀) (ht_mem i₀) hgap
        have hH0 := abs_lt.mp (hn i₀)
        have hH1 := abs_lt.mp (hn i₁)
        have hH_le : H n (t i₀) ≤ H n x ∧ H n x ≤ H n (t i₁) := ⟨hmono n hj_le, hmono n hx_le⟩
        have hΦ_le : Φ (t i₀) ≤ Φ x ∧ Φ x ≤ Φ (t i₁) := ⟨hΦ_mono hj_le, hΦ_mono hx_le⟩
        rw [abs_le]
        constructor <;> linarith [(abs_lt.mp hΦ_diff).1, (abs_lt.mp hΦ_diff).2]
  have hsup_nn : 0 ≤ sSup (Set.range fun x : ℝ ↦ |H n x - Φ x|) :=
    Real.sSup_nonneg fun y ⟨x, hx⟩ ↦ hx ▸ abs_nonneg _
  have hsup_le : sSup (Set.range fun x : ℝ ↦ |H n x - Φ x|) ≤ ε / 2 :=
    csSup_le ⟨|H n 0 - Φ 0|, ⟨0, rfl⟩⟩ fun y ⟨x, hx⟩ ↦ hx ▸ hpt x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]; linarith

/-- Uniform Pólya asymptotic equivalence `sup_x |F_n(x) - G_n(x)| → 0` between standardized
regular and generator-sum means. -/
theorem tendsto_sSup_abs_standardizedRegularMeanCdf_sub_standardizedGenMeanCdf {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g) (hg_meas : Measurable g)
    {X : ℕ → α → ℝ} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hMemLp : MemLp (fun ω ↦ g (X 0 ω)) 2 P)
    (hvar : 0 < Var[fun ω ↦ g (X 0 ω); P])
    (hint : (∫ ω, g (X 0 ω) ∂P) ∈ g '' Ω)
    (hθ_int : kolmogorovExpectation Ω g P (X 0) ∈ interior Ω)
    {g' : ℝ} (hderiv : HasDerivAt g g' (kolmogorovExpectation Ω g P (X 0))) (hg' : g' ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
        |standardizedRegularMeanCdf Ω g P X g' n x - standardizedGenMeanCdf g P X n x|))
      atTop (𝓝 0) := by
  have hF := tendsto_sSup_abs_sub_cdf_gaussianReal_of_monotone
    (fun n x ↦ standardizedRegularMeanCdf Ω g P X g' n x)
    (fun n _ _ hxy ↦ measureReal_mono fun _ hω ↦ hω.trans hxy)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)
    (tendsto_standardizedRegularMeanCdf hg hg_meas hind hident hMemLp hvar hint hθ_int hderiv hg')
  have hG := tendsto_sSup_abs_sub_cdf_gaussianReal_of_monotone
    (fun n x ↦ standardizedGenMeanCdf g P X n x)
    (fun n _ _ hxy ↦ measureReal_mono fun _ hω ↦ hω.trans hxy)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)
    (tendsto_standardizedGenMeanCdf hg_meas hind hident hMemLp hvar)
  have hbound : ∀ n : ℕ,
      sSup (Set.range fun x : ℝ ↦
        |standardizedRegularMeanCdf Ω g P X g' n x - standardizedGenMeanCdf g P X n x|) ≤
      sSup (Set.range fun x : ℝ ↦
        |standardizedRegularMeanCdf Ω g P X g' n x - cdf (gaussianReal 0 1) x|) +
      sSup (Set.range fun x : ℝ ↦
        |standardizedGenMeanCdf g P X n x - cdf (gaussianReal 0 1) x|) := by
    intro n
    have hbdd_mk : ∀ (H : ℝ → ℝ), (∀ x, 0 ≤ H x) → (∀ x, H x ≤ 1) →
        BddAbove (Set.range fun x : ℝ ↦ |H x - cdf (gaussianReal 0 1) x|) := fun H hH0 hH1 ↦
      ⟨2, fun _ ⟨x, hx⟩ ↦ hx ▸ by
        have htri := abs_sub (H x) (cdf (gaussianReal 0 1) x)
        rw [abs_of_nonneg (hH0 x), abs_of_nonneg (cdf_nonneg _ _)] at htri
        linarith [hH1 x, cdf_le_one (gaussianReal 0 1) x]⟩
    refine csSup_le ⟨|standardizedRegularMeanCdf Ω g P X g' n 0 -
      standardizedGenMeanCdf g P X n 0|, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    have htri := abs_sub_le (standardizedRegularMeanCdf Ω g P X g' n x)
      (cdf (gaussianReal 0 1) x) (standardizedGenMeanCdf g P X n x)
    rw [abs_sub_comm (cdf (gaussianReal 0 1) x)] at htri
    exact htri.trans (add_le_add
      (le_csSup (hbdd_mk _ (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)) ⟨x, rfl⟩)
      (le_csSup (hbdd_mk _ (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)) ⟨x, rfl⟩))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hF.add hG) (fun n ↦ Real.sSup_nonneg fun _ ⟨x, hx⟩ ↦ hx ▸ abs_nonneg _) hbound

/-! ### 4. Refutation of the Claimed `F_n` Edgeworth Expansion (`paper.tex:394–402, 438`) -/

private lemma hasLaw_finset_sum_infinitePi_gaussianReal (n : ℕ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    HasLaw (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, ω k) (gaussianReal 0 n) P := by
  intro P
  have hind : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hlaw_coord (k : ℕ) : HasLaw (fun ω : ℕ → ℝ ↦ ω k) (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  | succ k ih =>
    have hind_step : IndepFun (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range k, ω j)
        (fun ω : ℕ → ℝ ↦ ω k) P := by
      have hfn : (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range k, ω j) =
          ∑ j ∈ Finset.range k, fun ω : ℕ → ℝ ↦ ω j := by ext ω; simp
      rw [hfn]
      exact hind.indepFun_finsetSum_of_notMem₀
        (fun j ↦ (hlaw_coord j).aemeasurable) Finset.notMem_range_self
    have hconv : gaussianReal 0 k ∗ gaussianReal 0 1 = gaussianReal 0 (k + 1 : ℕ) := by
      rw [gaussianReal_conv_gaussianReal, add_zero]
      congr 1; apply NNReal.coe_injective; simp
    have hsum_fn : (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range (k + 1), ω j) =
        (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range k, ω j) + fun ω : ℕ → ℝ ↦ ω k := by
      ext ω; simp [Finset.sum_range_succ]
    rw [hsum_fn, ← hconv]
    exact IndepFun.hasLaw_add ih (hlaw_coord k) hind_step

/-- Exact closed form for `F_n(1)` in the `LogNormal(0, 1)` + `g = Real.log` setup:
for every `1 ≤ n`, `F_n(1) = Φ(√n log(1 + (√n)⁻¹))`. -/
theorem standardizedRegularMeanCdf_logNormal_log_one {n : ℕ} (hn : 1 ≤ n) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ Real.exp (ω k)
    standardizedRegularMeanCdf (Set.Ioi 0) Real.log P X 1 n 1 =
      cdf (gaussianReal 0 1) (√(n : ℝ) * Real.log (1 + (√(n : ℝ))⁻¹)) := by
  intro P X
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hlogX (ω : ℕ → ℝ) (k : ℕ) : Real.log (X k ω) = ω k := Real.log_exp (ω k)
  have hlaw0 : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
  have hvar : Var[fun ω : ℕ → ℝ ↦ Real.log (X 0 ω); P] = 1 := by
    simp_rw [hlogX]
    have hvm : Var[fun ω : ℕ → ℝ ↦ ω 0; P] = Var[id; P.map (fun ω : ℕ → ℝ ↦ ω 0)] :=
      (variance_map aemeasurable_id (measurable_pi_apply 0).aemeasurable).symm
    rw [hvm, hlaw0.map_eq, variance_id_gaussianReal]; rfl
  have hint : ∫ ω : ℕ → ℝ, Real.log (X 0 ω) ∂P = 0 := by
    simp_rw [hlogX]; exact hlaw0.integral_eq.trans (by simp [integral_id_gaussianReal])
  have hke : kolmogorovExpectation (Set.Ioi 0) Real.log P (X 0) = 1 := by
    rw [kolmogorovExpectation_log_eq, hint, Real.exp_zero]
  have hrm (ω : ℕ → ℝ) :
      regularMean (Set.Ioi 0) Real.log n (fun k : Fin n ↦ X k.1 ω) =
        Real.exp (TauCeti.finiteMean ℝ (fun k : Fin n ↦ ω k.1)) := by
    rw [regularMean_eq_iff isRegularGenerator_log hn (fun k ↦ Real.exp_pos _) (Real.exp_pos _)]
    simp only [Real.log_exp]
  have hset :
      {ω : ℕ → ℝ | √(n : ℝ) *
        ((regularMean (Set.Ioi 0) Real.log n (fun k : Fin n ↦ X k.1 ω) -
            kolmogorovExpectation (Set.Ioi 0) Real.log P (X 0)) /
          (√Var[fun ω' ↦ Real.log (X 0 ω'); P] / 1)) ≤ 1} =
      {ω : ℕ → ℝ | (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ω k ≤
        √(n : ℝ) * Real.log (1 + (√(n : ℝ))⁻¹)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hvar, hke, hrm, Real.sqrt_one, div_one]
    have hpos_arg : 0 < 1 + (√(n : ℝ))⁻¹ := by positivity
    rw [← le_div_iff₀' hsq_pos, div_eq_inv_mul, mul_one, sub_le_iff_le_add',
      ← Real.le_log_iff_exp_le hpos_arg, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin,
      smul_eq_mul, Fin.sum_univ_eq_sum_range (fun k ↦ ω k),
      show (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ by rw [← mul_inv, hsq2], mul_assoc]
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_left h hsq_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul] at h'
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hsq_pos.le)
      rw [← mul_assoc] at h' ⊢
      rwa [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul] at h'
  have hlaw_sum :
      HasLaw (fun ω : ℕ → ℝ ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ω k)
        (gaussianReal 0 1) P := by
    have hbase := hasLaw_finset_sum_infinitePi_gaussianReal n
    refine ⟨hbase.aemeasurable.const_mul _, ?_⟩
    rw [show (fun ω : ℕ → ℝ ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ω k) =
        (fun x : ℝ ↦ (√(n : ℝ))⁻¹ * x) ∘ (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, ω k) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
        hbase.aemeasurable, hbase.map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one, inv_pow,
        Real.sq_sqrt hn_pos.le]
      exact inv_mul_cancel₀ hn_pos.ne'
  rw [standardizedRegularMeanCdf_def, hset]
  exact (HasLaw.measureReal_eq hlaw_sum measurableSet_Iic).trans (by rw [cdf_eq_real]; rfl)

private lemma log_one_add_bounds {h : ℝ} (hh : 0 ≤ h) :
    -(h ^ 2) / 2 ≤ Real.log (1 + h) - h ∧ Real.log (1 + h) - h ≤ -(h ^ 2) / 2 + h ^ 3 / 3 := by
  let f₁ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  let f₂ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2 - t ^ 3 / 3
  have h1add_ne : ∀ t ∈ Set.Ici (0 : ℝ), (1 + t) ∈ ({0} : Set ℝ)ᶜ := fun t ht ↦ by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [show (0 : ℝ) ≤ t from ht]
  have hf₁_cont : ContinuousOn f₁ (Set.Ici 0) :=
    ((Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn h1add_ne).sub
      continuousOn_id).add ((continuousOn_pow 2).div_const 2)
  have hf₁_deriv (t : ℝ) (ht : t ∈ Set.Ioi 0) : HasDerivAt f₁ (t ^ 2 / (1 + t)) t := by
    have h1t : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
    have hd := (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1t.ne').sub
      (hasDerivAt_id t) |>.add ((hasDerivAt_pow 2 t).div_const 2)
    convert hd using 1
    · ext s; simp [f₁]
    · dsimp only [Pi.add_apply, id_eq]; field_simp [h1t.ne']; ring
  have hf₂_deriv (t : ℝ) (ht : t ∈ Set.Ioi 0) : HasDerivAt f₂ (-(t ^ 3 / (1 + t))) t := by
    have h1t : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
    have hd := (hf₁_deriv t ht).sub ((hasDerivAt_pow 3 t).div_const 3)
    convert hd using 1; field_simp [h1t.ne']; ring
  have hf₁_mono : MonotoneOn f₁ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf₁_cont
      (by rw [interior_Ici]
          exact fun t ht ↦ (hf₁_deriv t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Ici]; intro t ht; rw [(hf₁_deriv t ht).deriv]
          exact div_nonneg (sq_nonneg t) (by linarith [show (0 : ℝ) < t from ht]))
  have hf₂_anti : AntitoneOn f₂ (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (hf₁_cont.sub ((continuousOn_pow 3).div_const 3))
      (by rw [interior_Ici]
          exact fun t ht ↦ (hf₂_deriv t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Ici]; intro t ht; rw [(hf₂_deriv t ht).deriv]
          have h1t : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
          linarith [div_nonneg (pow_nonneg ht.le 3) h1t.le])
  have h1 := hf₁_mono (le_refl (0 : ℝ) : (0 : ℝ) ∈ Set.Ici 0) hh hh
  have h2 := hf₂_anti (le_refl (0 : ℝ) : (0 : ℝ) ∈ Set.Ici 0) hh hh
  simp only [f₁, f₂, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h1 h2
  constructor <;> linarith

/-- Exact first-order asymptotics of `F_n(1) - Φ(1)` in the `LogNormal(0, 1)` + `g = Real.log`
setup: `√n * (F_n(1) - Φ(1)) → -(1 / 2) * φ(1)`. -/
theorem tendsto_sqrt_mul_standardizedRegularMeanCdf_logNormal_sub :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ Real.exp (ω k)
    Tendsto
      (fun n : ℕ ↦ √(n : ℝ) *
        (standardizedRegularMeanCdf (Set.Ioi 0) Real.log P X 1 n 1 - cdf (gaussianReal 0 1) 1))
      atTop (𝓝 (-(1 / 2 : ℝ) * gaussianPDFReal 0 1 1)) := by
  intro P X
  let a : ℕ → ℝ := fun n ↦ √(n : ℝ) * Real.log (1 + (√(n : ℝ))⁻¹)
  have hsqrt_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have ha_rate : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (a n - 1)) atTop (𝓝 (-(1 / 2 : ℝ))) := by
    have hev_lo : ∀ᶠ n : ℕ in atTop, -(1 / 2 : ℝ) ≤ √(n : ℝ) * (a n - 1) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hbd := (log_one_add_bounds (inv_nonneg.mpr hsq_pos.le)).1
      have hid : √(n : ℝ) * (a n - 1) =
          (Real.log (1 + (√(n : ℝ))⁻¹) - (√(n : ℝ))⁻¹) / ((√(n : ℝ))⁻¹) ^ 2 := by
        dsimp only [a]; field_simp [hsq_pos.ne']
      rw [hid, le_div_iff₀ (sq_pos_of_pos (inv_pos.mpr hsq_pos))]; linarith
    have hev_hi : ∀ᶠ n : ℕ in atTop,
        √(n : ℝ) * (a n - 1) ≤ -(1 / 2 : ℝ) + (√(n : ℝ))⁻¹ / 3 := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hbd := (log_one_add_bounds (inv_nonneg.mpr hsq_pos.le)).2
      have hid : √(n : ℝ) * (a n - 1) =
          (Real.log (1 + (√(n : ℝ))⁻¹) - (√(n : ℝ))⁻¹) / ((√(n : ℝ))⁻¹) ^ 2 := by
        dsimp only [a]; field_simp [hsq_pos.ne']
      rw [hid, div_le_iff₀ (sq_pos_of_pos (inv_pos.mpr hsq_pos))]; nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (hinv_zero.div_const 3)) hev_lo hev_hi
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    have hdiff : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹ * (√(n : ℝ) * (a n - 1)) + 1) atTop
        (𝓝 (0 * (-(1 / 2 : ℝ)) + 1)) :=
      (hinv_zero.mul ha_rate).add tendsto_const_nhds
    rw [zero_mul, zero_add] at hdiff
    refine hdiff.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hsq_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    field_simp [hsq_ne]; ring
  have ha_ne : ∀ᶠ n : ℕ in atTop, a n ≠ 1 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hlog_lt := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + (√(n : ℝ))⁻¹)
      (ne_of_gt (lt_add_of_pos_right 1 (inv_pos.mpr hsq_pos)))
    exact (lt_of_lt_of_eq (mul_lt_mul_of_pos_left hlog_lt hsq_pos)
      (by simp [mul_inv_cancel₀ hsq_pos.ne'])).ne
  have hslope := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 1).tendsto_slope
  have hcdf_slope :
      Tendsto (fun n : ℕ ↦ (a n - 1)⁻¹ * (cdf (gaussianReal 0 1) (a n) - cdf (gaussianReal 0 1) 1))
        atTop (𝓝 (gaussianPDFReal 0 1 1)) := by
    refine (hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨ha_lim, ha_ne⟩)).congr fun n ↦ ?_
    dsimp only [Function.comp_def]; rw [slope_def_field]; ring
  refine (ha_rate.mul hcdf_slope).congr'
    ((Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩).and ha_ne |>.mono fun n ⟨hn1, hne⟩ ↦ ?_)
  dsimp only
  rw [standardizedRegularMeanCdf_logNormal_log_one hn1]
  change √(n : ℝ) * (a n - 1) * ((a n - 1)⁻¹ * (cdf (gaussianReal 0 1) (a n) -
    cdf (gaussianReal 0 1) 1)) =
    √(n : ℝ) * (cdf (gaussianReal 0 1) (a n) - cdf (gaussianReal 0 1) 1)
  rw [mul_assoc, mul_inv_cancel_left₀ (sub_ne_zero.mpr hne)]

private lemma tendsto_sqrt_mul_of_tendsto_nat_mul (f : ℕ → ℝ)
    (hf : Tendsto (fun n : ℕ ↦ (n : ℝ) * f n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * f n) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmul := hinv.mul hf
  rw [zero_mul] at hmul
  refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  calc (√(n : ℝ))⁻¹ * ((n : ℝ) * f n)
      = (√(n : ℝ))⁻¹ * ((√(n : ℝ) * √(n : ℝ)) * f n) := by rw [Real.mul_self_sqrt hn_pos.le]
    _ = ((√(n : ℝ))⁻¹ * √(n : ℝ)) * (√(n : ℝ) * f n) := by ring
    _ = √(n : ℝ) * f n := by rw [inv_mul_cancel₀ hsq_pos.ne', one_mul]

/-- Disproof of the `O(n^{-1/2})` error claim for `F_n(1)` in the `LogNormal(0, 1)` +
`g = Real.log` setup: `√n (F_n(1) - edgeworthCdfApprox γ κ 1 n)` does not tend to `0`. -/
theorem not_tendsto_sqrt_mul_standardizedRegularMeanCdf_logNormal_sub_edgeworthCdfApprox :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ Real.exp (ω k)
    let γ : ℝ := ProbabilityTheory.centralMoment (fun ω ↦ Real.log (X 0 ω)) 3 P /
      √Var[fun ω ↦ Real.log (X 0 ω); P] ^ 3
    let κ : ℝ := ProbabilityTheory.excessKurtosis (fun ω ↦ Real.log (X 0 ω)) P
    ¬ Tendsto
      (fun n : ℕ ↦ √(n : ℝ) *
        (standardizedRegularMeanCdf (Set.Ioi 0) Real.log P X 1 n 1 -
          edgeworthCdfApprox γ κ 1 n))
      atTop (𝓝 0) := by
  intro P X γ κ htend
  have hlaw : P.map (fun ω ↦ Real.log (X 0 ω)) = gaussianReal 0 1 := by
    have hlog0 : (fun ω : ℕ → ℝ ↦ Real.log (X 0 ω)) = fun ω ↦ ω 0 := by
      ext ω; exact Real.log_exp (ω 0)
    rw [hlog0]; exact Measure.infinitePi_map_eval _ 0
  have hγ0 : γ = 0 := by
    dsimp only [γ]
    rw [centralMoment_three_eq_zero_of_map_gaussianReal (by fun_prop) hlaw, zero_div]
  have hκ0 : κ = 0 := by
    dsimp only [κ]
    rw [ProbabilityTheory.excessKurtosis_def,
      ← ProbabilityTheory.pearsonKurtosis_id_map (by fun_prop : Measurable fun ω : ℕ → ℝ ↦
        Real.log (X 0 ω)).aemeasurable,
      hlaw, ← ProbabilityTheory.excessKurtosis_def,
      ProbabilityTheory.excessKurtosis_id_gaussianReal 0 one_ne_zero]
  simp_rw [hγ0, hκ0, edgeworthCdfApprox_zero] at htend
  have heq := tendsto_nhds_unique htend tendsto_sqrt_mul_standardizedRegularMeanCdf_logNormal_sub
  have hpdf : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
  linarith

/-- Disproof of the `o(n⁻¹)` error claim for `F_n(1)` in the `LogNormal(0, 1)` + `g = Real.log`
setup: `n * (F_n(1) - edgeworthCdfApprox γ κ 1 n)` does not tend to `0`. -/
theorem not_tendsto_mul_standardizedRegularMeanCdf_logNormal_sub_edgeworthCdfApprox :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ Real.exp (ω k)
    let γ : ℝ := ProbabilityTheory.centralMoment (fun ω ↦ Real.log (X 0 ω)) 3 P /
      √Var[fun ω ↦ Real.log (X 0 ω); P] ^ 3
    let κ : ℝ := ProbabilityTheory.excessKurtosis (fun ω ↦ Real.log (X 0 ω)) P
    ¬ Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        (standardizedRegularMeanCdf (Set.Ioi 0) Real.log P X 1 n 1 -
          edgeworthCdfApprox γ κ 1 n))
      atTop (𝓝 0) :=
  fun htend ↦ not_tendsto_sqrt_mul_standardizedRegularMeanCdf_logNormal_sub_edgeworthCdfApprox
    (tendsto_sqrt_mul_of_tendsto_nat_mul _ htend)

section UniversalDisproof

universe u

private lemma exists_ulift_logNormal_edgeworth_counterexample :
    ∃ (P : Measure (ULift.{u} (ℕ → ℝ))) (_ : IsProbabilityMeasure P)
      (X : ℕ → ULift.{u} (ℕ → ℝ) → ℝ),
      IsRegularGenerator (Set.Ioi 0) Real.log ∧ Measurable Real.log ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Real.log (Set.Ioi 0) ∧
      iIndepFun X P ∧ (∀ j, IdentDistrib (X j) (X 0) P P) ∧
      (∀ k ω, X k ω ∈ Set.Ioi 0) ∧
      MemLp (fun ω ↦ Real.log (X 0 ω)) 4 P ∧
      0 < Var[fun ω ↦ Real.log (X 0 ω); P] ∧
      ProbabilityTheory.IsCramerNonlattice (Measure.map (fun ω ↦ Real.log (X 0 ω)) P) ∧
      (∫ ω, Real.log (X 0 ω) ∂P) ∈ Real.log '' Set.Ioi 0 ∧
      kolmogorovExpectation (Set.Ioi 0) Real.log P (X 0) ∈ interior (Set.Ioi 0) ∧
      HasDerivAt Real.log 1 (kolmogorovExpectation (Set.Ioi 0) Real.log P (X 0)) ∧
      (1 : ℝ) ≠ 0 ∧
      ¬ Tendsto
        (fun n : ℕ ↦ √(n : ℝ) *
          (standardizedRegularMeanCdf (Set.Ioi 0) Real.log P X 1 n 1 -
            edgeworthCdfApprox
              (ProbabilityTheory.centralMoment (fun ω ↦ Real.log (X 0 ω)) 3 P /
                √Var[fun ω ↦ Real.log (X 0 ω); P] ^ 3)
              (ProbabilityTheory.excessKurtosis (fun ω ↦ Real.log (X 0 ω)) P)
              1 n))
        atTop (𝓝 0) := by
  let e : ULift.{u} (ℕ → ℝ) ≃ᵐ (ℕ → ℝ) := MeasurableEquiv.ulift
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let P : Measure (ULift.{u} (ℕ → ℝ)) := P₀.map e.symm
  have hprob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  let X₀ : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ Real.exp (ω k)
  let X : ℕ → ULift.{u} (ℕ → ℝ) → ℝ := fun k ω ↦ X₀ k (e ω)
  have hP_pre (A : Set (ℕ → ℝ)) : P (e ⁻¹' A) = P₀ A := by
    dsimp only [P]; rw [e.symm.measurableEmbedding.map_apply]
    have heq : e.symm ⁻¹' (e ⁻¹' A) = A := by ext ω; simp
    rw [heq]
  have hmap_e : P.map e = P₀ := by
    dsimp only [P]
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hind : iIndepFun X P := by
    have hind₀ : iIndepFun X₀ P₀ := ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ ↦ Real.exp) (fun _ ↦ Real.measurable_exp)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hinter : (⋂ i ∈ S, X i ⁻¹' sets i) = e ⁻¹' (⋂ i ∈ S, X₀ i ⁻¹' sets i) := by
      ext ω; simp [X]
    rw [hinter, hP_pre]
    simp_rw [show ∀ i, X i ⁻¹' sets i = e ⁻¹' (X₀ i ⁻¹' sets i) from fun _ ↦ rfl, hP_pre]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind₀) S hsets
  have hlaw_coord (i : ℕ) : HasLaw (fun ω : ℕ → ℝ ↦ ω i) (gaussianReal 0 1) P₀ :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hX_meas (k : ℕ) : Measurable (X k) := by
    dsimp only [X, X₀]
    exact (Real.measurable_exp.comp (measurable_pi_apply k)).comp e.measurable
  have hlaw_X (k : ℕ) : HasLaw (X k) (TauCeti.Probability.logNormalMeasure 0 1) P := by
    refine ⟨(hX_meas k).aemeasurable, ?_⟩
    have hcomp : X k = (Real.exp ∘ fun ω : ℕ → ℝ ↦ ω k) ∘ e := rfl
    rw [hcomp, ← Measure.map_map (Real.measurable_exp.comp (measurable_pi_apply k)) e.measurable,
      hmap_e, ← Measure.map_map Real.measurable_exp (measurable_pi_apply k),
      (hlaw_coord k).map_eq, TauCeti.Probability.logNormalMeasure_map_exp]
  have hlaw_log : HasLaw (fun ω ↦ Real.log (X 0 ω)) (gaussianReal 0 1) P := by
    refine ⟨(Real.measurable_log.comp (hX_meas 0)).aemeasurable, ?_⟩
    rw [show (fun ω ↦ Real.log (X 0 ω)) = (fun ω : ℕ → ℝ ↦ ω 0) ∘ e from by
        ext ω; exact Real.log_exp (e ω 0),
      ← Measure.map_map (measurable_pi_apply 0) e.measurable, hmap_e, (hlaw_coord 0).map_eq]
  have hmap_log₀ : P₀.map (fun ω ↦ Real.log (X₀ 0 ω)) = gaussianReal 0 1 := by
    rw [show (fun ω : ℕ → ℝ ↦ Real.log (X₀ 0 ω)) = fun ω ↦ ω 0 from by
      ext ω; exact Real.log_exp (ω 0)]
    exact (hlaw_coord 0).map_eq
  have hvar : Var[fun ω ↦ Real.log (X 0 ω); P] = 1 := by
    rw [← variance_id_map hlaw_log.aemeasurable, hlaw_log.map_eq, variance_id_gaussianReal]; rfl
  have hvar₀ : Var[fun ω ↦ Real.log (X₀ 0 ω); P₀] = 1 := by
    have hm₀ : Measurable fun ω : ℕ → ℝ ↦ Real.log (X₀ 0 ω) :=
      Real.measurable_log.comp (Real.measurable_exp.comp (measurable_pi_apply 0))
    rw [← variance_id_map hm₀.aemeasurable, hmap_log₀, variance_id_gaussianReal]; rfl
  have hint_eq : ∫ ω, Real.log (X 0 ω) ∂P = 0 :=
    hlaw_log.integral_eq.trans (by simp [integral_id_gaussianReal])
  have hint_eq₀ : ∫ ω, Real.log (X₀ 0 ω) ∂P₀ = 0 := by
    rw [show (fun ω : ℕ → ℝ ↦ Real.log (X₀ 0 ω)) = fun ω ↦ ω 0 from by
      ext ω; exact Real.log_exp (ω 0)]
    exact (hlaw_coord 0).integral_eq.trans (by simp [integral_id_gaussianReal])
  have hke : kolmogorovExpectation (Set.Ioi 0) Real.log P (X 0) = 1 := by
    rw [kolmogorovExpectation_log_eq, hint_eq, Real.exp_zero]
  have hke₀ : kolmogorovExpectation (Set.Ioi 0) Real.log P₀ (X₀ 0) = 1 := by
    rw [kolmogorovExpectation_log_eq, hint_eq₀, Real.exp_zero]
  have hcdf_eq (n : ℕ) :
      standardizedRegularMeanCdf (Set.Ioi 0) Real.log P X 1 n 1 =
        standardizedRegularMeanCdf (Set.Ioi 0) Real.log P₀ X₀ 1 n 1 := by
    rw [standardizedRegularMeanCdf_def, standardizedRegularMeanCdf_def]
    have hpre :
        {ω : ULift.{u} (ℕ → ℝ) | √(n : ℝ) *
          ((regularMean (Set.Ioi 0) Real.log n (fun k : Fin n ↦ X k.1 ω) -
              kolmogorovExpectation (Set.Ioi 0) Real.log P (X 0)) /
            (√Var[fun ω' ↦ Real.log (X 0 ω'); P] / 1)) ≤ 1} =
        e ⁻¹' {ω : ℕ → ℝ | √(n : ℝ) *
          ((regularMean (Set.Ioi 0) Real.log n (fun k : Fin n ↦ X₀ k.1 ω) -
              kolmogorovExpectation (Set.Ioi 0) Real.log P₀ (X₀ 0)) /
            (√Var[fun ω' ↦ Real.log (X₀ 0 ω'); P₀] / 1)) ≤ 1} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hvar, hvar₀, hke, hke₀, X]
    rw [hpre]; simp only [Measure.real, hP_pre]
  have hcm_eq :
      ProbabilityTheory.centralMoment (fun ω ↦ Real.log (X 0 ω)) 3 P /
        √Var[fun ω ↦ Real.log (X 0 ω); P] ^ 3 =
      ProbabilityTheory.centralMoment (fun ω ↦ Real.log (X₀ 0 ω)) 3 P₀ /
        √Var[fun ω ↦ Real.log (X₀ 0 ω); P₀] ^ 3 := by
    rw [centralMoment_three_eq_zero_of_map_gaussianReal hlaw_log.aemeasurable hlaw_log.map_eq,
      centralMoment_three_eq_zero_of_map_gaussianReal (by fun_prop) hmap_log₀, zero_div, zero_div]
  have hkurt_eq :
      ProbabilityTheory.excessKurtosis (fun ω ↦ Real.log (X 0 ω)) P =
        ProbabilityTheory.excessKurtosis (fun ω ↦ Real.log (X₀ 0 ω)) P₀ := by
    rw [ProbabilityTheory.excessKurtosis_def, ProbabilityTheory.excessKurtosis_def,
      ← ProbabilityTheory.pearsonKurtosis_id_map hlaw_log.aemeasurable,
      ← ProbabilityTheory.pearsonKurtosis_id_map
        (by fun_prop : Measurable fun ω : ℕ → ℝ ↦ Real.log (X₀ 0 ω)).aemeasurable,
      hlaw_log.map_eq, hmap_log₀]
  have hcont : ContDiffOn ℝ (⊤ : ℕ∞) Real.log (Set.Ioi 0) :=
    Real.contDiffOn_log.mono fun _ hx ↦ hx.ne'
  have hcramer :
      ProbabilityTheory.IsCramerNonlattice (Measure.map (fun ω ↦ Real.log (X 0 ω)) P) := by
    rw [hlaw_log.map_eq]
    exact ProbabilityTheory.isCramerNonlattice_of_absolutelyContinuous
      (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have hvar_pos : 0 < Var[fun ω ↦ Real.log (X 0 ω); P] := by
    rw [hvar]; exact zero_lt_one
  have hint_mem : (∫ ω, Real.log (X 0 ω) ∂P) ∈ Real.log '' Set.Ioi 0 :=
    ⟨1, zero_lt_one, by rw [hint_eq, Real.log_one]⟩
  have hθ_int : kolmogorovExpectation (Set.Ioi 0) Real.log P (X 0) ∈ interior (Set.Ioi 0) := by
    rw [hke, interior_Ioi]; exact zero_lt_one
  have hderiv : HasDerivAt Real.log 1 (kolmogorovExpectation (Set.Ioi 0) Real.log P (X 0)) := by
    have hd : HasDerivAt Real.log (1 : ℝ)⁻¹ 1 := Real.hasDerivAt_log one_ne_zero
    rw [inv_one] at hd
    rwa [hke]
  refine ⟨P, hprob, X, isRegularGenerator_log, Real.measurable_log, hcont, hind,
    fun j ↦ (hlaw_X j).identDistrib (hlaw_X 0), fun k ω ↦ Real.exp_pos _,
    hlaw_log.memLp (memLp_id_gaussianReal 4), hvar_pos, hcramer, hint_mem, hθ_int, hderiv,
    one_ne_zero, ?_⟩
  simp_rw [hcdf_eq, hcm_eq, hkurt_eq]
  exact not_tendsto_sqrt_mul_standardizedRegularMeanCdf_logNormal_sub_edgeworthCdfApprox

/-- Universal refutation of the `o(n^{-1/2})` Edgeworth approximation for `F_n`: even under all
standing Universal CLT hypotheses together with `ContDiffOn ℝ ⊤ g Ω`, `MemLp ... 4`,
`0 < Var[...]`, and Cramér's nonlattice condition, `√n (F_n(x) - edgeworthCdfApprox γ κ x n)`
need not tend to `0`. -/
theorem not_forall_tendsto_sqrt_mul_standardizedRegularMeanCdf_sub_edgeworthCdfApprox :
    ¬ ∀ (α : Type u) [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
      (Ω : Set ℝ) (g : ℝ → ℝ) (X : ℕ → α → ℝ) (g' : ℝ) (x : ℝ),
      IsRegularGenerator Ω g → Measurable g → ContDiffOn ℝ (⊤ : ℕ∞) g Ω →
      iIndepFun X P → (∀ j, IdentDistrib (X j) (X 0) P P) → (∀ k ω, X k ω ∈ Ω) →
      MemLp (fun ω ↦ g (X 0 ω)) 4 P → 0 < Var[fun ω ↦ g (X 0 ω); P] →
      ProbabilityTheory.IsCramerNonlattice (Measure.map (fun ω ↦ g (X 0 ω)) P) →
      (∫ ω, g (X 0 ω) ∂P) ∈ g '' Ω →
      kolmogorovExpectation Ω g P (X 0) ∈ interior Ω →
      HasDerivAt g g' (kolmogorovExpectation Ω g P (X 0)) → g' ≠ 0 →
      Tendsto
        (fun n : ℕ ↦ √(n : ℝ) *
          (standardizedRegularMeanCdf Ω g P X g' n x -
            edgeworthCdfApprox
              (ProbabilityTheory.centralMoment (fun ω ↦ g (X 0 ω)) 3 P /
                √Var[fun ω ↦ g (X 0 ω); P] ^ 3)
              (ProbabilityTheory.excessKurtosis (fun ω ↦ g (X 0 ω)) P)
              x n))
        atTop (𝓝 0) := by
  intro hall
  obtain ⟨P, _, X, hg, hg_meas, hcont, hind, hident, hmem, hMemLp, hvar, hcramer, hint,
    hθ_int, hderiv, hg', hnot⟩ := exists_ulift_logNormal_edgeworth_counterexample.{u}
  exact hnot (hall _ P (Set.Ioi 0) Real.log X 1 1 hg hg_meas hcont hind hident hmem hMemLp
    hvar hcramer hint hθ_int hderiv hg')

/-- Universal refutation of the `o(n⁻¹)` Edgeworth approximation for `F_n`: even under all
standing Universal CLT hypotheses together with `ContDiffOn ℝ ⊤ g Ω`, `MemLp ... 4`,
`0 < Var[...]`, and Cramér's nonlattice condition, `n (F_n(x) - edgeworthCdfApprox γ κ x n)`
need not tend to `0`. -/
theorem not_forall_tendsto_mul_standardizedRegularMeanCdf_sub_edgeworthCdfApprox :
    ¬ ∀ (α : Type u) [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
      (Ω : Set ℝ) (g : ℝ → ℝ) (X : ℕ → α → ℝ) (g' : ℝ) (x : ℝ),
      IsRegularGenerator Ω g → Measurable g → ContDiffOn ℝ (⊤ : ℕ∞) g Ω →
      iIndepFun X P → (∀ j, IdentDistrib (X j) (X 0) P P) → (∀ k ω, X k ω ∈ Ω) →
      MemLp (fun ω ↦ g (X 0 ω)) 4 P → 0 < Var[fun ω ↦ g (X 0 ω); P] →
      ProbabilityTheory.IsCramerNonlattice (Measure.map (fun ω ↦ g (X 0 ω)) P) →
      (∫ ω, g (X 0 ω) ∂P) ∈ g '' Ω →
      kolmogorovExpectation Ω g P (X 0) ∈ interior Ω →
      HasDerivAt g g' (kolmogorovExpectation Ω g P (X 0)) → g' ≠ 0 →
      Tendsto
        (fun n : ℕ ↦ (n : ℝ) *
          (standardizedRegularMeanCdf Ω g P X g' n x -
            edgeworthCdfApprox
              (ProbabilityTheory.centralMoment (fun ω ↦ g (X 0 ω)) 3 P /
                √Var[fun ω ↦ g (X 0 ω); P] ^ 3)
              (ProbabilityTheory.excessKurtosis (fun ω ↦ g (X 0 ω)) P)
              x n))
        atTop (𝓝 0) := by
  intro hall
  obtain ⟨P, _, X, hg, hg_meas, hcont, hind, hident, hmem, hMemLp, hvar, hcramer, hint,
    hθ_int, hderiv, hg', hnot⟩ := exists_ulift_logNormal_edgeworth_counterexample.{u}
  exact hnot (tendsto_sqrt_mul_of_tendsto_nat_mul _
    (hall _ P (Set.Ioi 0) Real.log X 1 1 hg hg_meas hcont hind hident hmem hMemLp
      hvar hcramer hint hθ_int hderiv hg'))

end UniversalDisproof

end Papers.arxiv_2601_09659
