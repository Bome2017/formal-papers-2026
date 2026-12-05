module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander J. Gates, "Finite-Resolution
   Information from Collision Statistics", arXiv:2606.01218 (v1),
   https://arxiv.org/abs/2606.01218v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01218.Preliminaries
public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Fixed-Order Asymptotics of Empirical Collision Approximations

Formalization under standard Lean axioms of Section 4 (`\label{sec:fixed-order-asymptotics}`,
§§4.1–4.4) of Alexander J. Gates, *Finite-Resolution Information from Collision Statistics*,
`arXiv:2606.01218v1`.

For a fixed approximation order $r$, increasing the sample size $N$ drives the stochastic
estimation error $\widehat{\widetilde{H}}_r(P) - \widetilde{H}_r(P)$ and
$\widehat{\widetilde{I}}_r(X; Y) - \widetilde{I}_r(X; Y)$ to zero at the $N^{-1/2}$
$U$-statistic rate, while the deterministic finite-resolution approximation error
$\widetilde{H}_r(P) - H(P)$ and $\widetilde{I}_r(X; Y) - I(X; Y)$ remains invariant with respect
to $N$.

## Main declarations

- **Empirical collision entropies, approximations, and error decompositions (§4.1 & §4.3)**:
  `empiricalCollisionEntropy`, `empiricalCollisionEntropy_def`, `empiricalCollisionEntropy_two`,
  `empiricalCollisionEntropyApprox`, `empiricalCollisionEntropyApprox_def`,
  `empiricalCollisionEntropyApprox_zero`, `empiricalCollisionEntropyApprox_one`,
  `empiricalCollisionEntropyApprox_two_eq`,
  `empiricalCollisionEntropyApprox_eq_neg_sum_log`, `empiricalEntropyEstimationError`,
  `empiricalEntropyEstimationError_def`, `entropyApproximationError`,
  `entropyApproximationError_def`, `empiricalCollisionEntropyApprox_sub_shannonEntropy_eq`,
  `empiricalRenyiContrast`, `empiricalRenyiContrast_def`,
  `empiricalRenyiContrast_eq_log_collisionProb`, `empiricalCollisionMutualInfoApprox`,
  `empiricalCollisionMutualInfoApprox_def`, `empiricalCollisionMutualInfoApprox_zero`,
  `empiricalCollisionMutualInfoApprox_one`, `empiricalCollisionMutualInfoApprox_eq_sub`,
  `empiricalCollisionMutualInfoApprox_eq_neg_sum_log`,
  `empiricalCollisionMutualInfoApprox_two_eq`,
  `empiricalMutualInfoEstimationError`, `empiricalMutualInfoEstimationError_def`,
  `mutualInfoApproximationError`, `mutualInfoApproximationError_def`,
  `empiricalCollisionMutualInfoApprox_sub_mutualInfo_eq`.
- **Fixed-order consistency in probability and positivity guard (§4.1 & §4.3)**:
  `variance_empiricalCollisionProb_le`, `measureReal_abs_empiricalCollisionProb_sub_ge_le`,
  `tendsto_measureReal_abs_empiricalCollisionProb_sub_ge`,
  `tendsto_measureReal_empiricalCollisionProb_pos`,
  `tendsto_measureReal_abs_empiricalCollisionEntropy_sub_ge`,
  `tendsto_measureReal_abs_empiricalCollisionEntropyApprox_sub_ge`,
  `tendsto_measureReal_abs_empiricalEntropyEstimationError_ge`,
  `tendsto_measureReal_abs_empiricalRenyiContrast_sub_ge`,
  `tendsto_measureReal_abs_empiricalCollisionMutualInfoApprox_sub_ge`,
  `tendsto_measureReal_abs_empiricalMutualInfoEstimationError_ge`.
- **Fixed-order asymptotic normality and $O_p(N^{-1/2})$ rates (§4.2 & §4.3)**:
  `uStatProj1_coincidenceKernel`, `variance_uStatProj1_coincidenceKernel`,
  `collisionAsymptoticVar`, `collisionAsymptoticVar_def`, `collisionAsymptoticVar_eq`,
  `collisionAsymptoticVar_nonneg`, `collisionAsymptoticVarNNReal`,
  `tendstoInDistribution_sqrt_mul_empiricalCollisionProb_sub`, `entropyAsymptoticVar`,
  `entropyAsymptoticVar_def`, `entropyAsymptoticVar_nonneg`, `entropyAsymptoticVarNNReal`,
  `tendstoInDistribution_sqrt_mul_empiricalCollisionEntropy_sub`,
  `tendstoInDistribution_sqrt_mul_empiricalCollisionEntropyApprox_one_sub`,
  `entropyApproxInfluence`, `entropyApproxInfluence_def`, `integral_entropyApproxInfluence`,
  `entropyApproxAsymptoticVar`, `entropyApproxAsymptoticVar_def`,
  `entropyApproxAsymptoticVar_nonneg`, `entropyApproxAsymptoticVarNNReal`,
  `entropyApproxAsymptoticVarNNReal_def`, `coe_entropyApproxAsymptoticVarNNReal`,
  `entropyApproxAsymptoticVar_one_eq`,
  `tendsto_measureReal_abs_sqrt_mul_empiricalCollisionEntropy_sub_linear`,
  `tendstoInDistribution_sqrt_mul_empiricalCollisionEntropyApprox_sub`,
  `isTight_sqrt_mul_empiricalEntropyEstimationError`,
  `mutualInfoApproxInfluence`, `mutualInfoApproxInfluence_def`,
  `integral_mutualInfoApproxInfluence`, `mutualInfoApproxAsymptoticVar`,
  `mutualInfoApproxAsymptoticVar_def`, `mutualInfoApproxAsymptoticVar_nonneg`,
  `mutualInfoApproxAsymptoticVarNNReal`, `mutualInfoApproxAsymptoticVarNNReal_def`,
  `coe_mutualInfoApproxAsymptoticVarNNReal`,
  `tendstoInDistribution_sqrt_mul_empiricalCollisionMutualInfoApprox_sub`,
  `isTight_sqrt_mul_empiricalMutualInfoEstimationError`,
  `biasedBoolPMF`, `collisionAsymptoticVar_one_biasedBoolPMF`,
  `entropyAsymptoticVar_one_biasedBoolPMF`, `collisionAsymptoticVar_one_biasedBoolPMF_pos`,
  `entropyAsymptoticVar_one_biasedBoolPMF_pos`, `entropyApproxAsymptoticVar_two_biasedBoolPMF`,
  `entropyApproxAsymptoticVar_two_biasedBoolPMF_pos`.

## Source correspondence

- `Gates_collisionapprox_05_08_26.tex`, Section 4
  (`\label{sec:fixed-order-asymptotics}`, §§4.1–4.4, lines 1051–1305).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_01218

variable {X Y : Type*}

/-! ### 1. Empirical Collision Entropies, Approximations, and Error Decompositions (§4.1 & §4.3) -/

section EmpiricalDefinitions

/-- Empirical order-$k$ collision (Rényi) entropy
$\widehat{H}_k(\omega) = \frac{1}{1 - k} \log \widehat{C}_k(\omega)$ computed from a finite
sample $\omega : \mathrm{Fin}\,N \to X$. -/
noncomputable def empiricalCollisionEntropy [Fintype X] [DecidableEq X] (k : ℕ) {N : ℕ}
    (ω : Fin N → X) : ℝ :=
  (1 - (k : ℝ))⁻¹ * Real.log (empiricalCollisionProb k ω)

/-- Definitional unfolding of `empiricalCollisionEntropy`. -/
lemma empiricalCollisionEntropy_def [Fintype X] [DecidableEq X] (k : ℕ) {N : ℕ} (ω : Fin N → X) :
    empiricalCollisionEntropy k ω = (1 - (k : ℝ))⁻¹ * Real.log (empiricalCollisionProb k ω) := rfl

/-- At order $k = 2$, the empirical collision entropy simplifies to
$\widehat{H}_2(\omega) = -\log \widehat{C}_2(\omega)$. -/
theorem empiricalCollisionEntropy_two [Fintype X] [DecidableEq X] {N : ℕ} (ω : Fin N → X) :
    empiricalCollisionEntropy 2 ω = -Real.log (empiricalCollisionProb 2 ω) := by
  rw [empiricalCollisionEntropy_def]; norm_num

/-- Empirical order-$r$ low-order entropy approximation
$\widehat{\widetilde{H}}_r(\omega) = \sum_{j = 1}^r (-1)^{j - 1} \binom{r}{j}
\widehat{H}_{j + 1}(\omega)$. -/
noncomputable def empiricalCollisionEntropyApprox [Fintype X] [DecidableEq X] (r : ℕ) {N : ℕ}
    (ω : Fin N → X) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r,
    (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * empiricalCollisionEntropy (j + 1) ω

/-- Definitional unfolding of `empiricalCollisionEntropyApprox`. -/
lemma empiricalCollisionEntropyApprox_def [Fintype X] [DecidableEq X] (r : ℕ) {N : ℕ}
    (ω : Fin N → X) :
    empiricalCollisionEntropyApprox r ω =
      ∑ j ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * empiricalCollisionEntropy (j + 1) ω := rfl

/-- At order $r = 0$, the empirical entropy approximation vanishes. -/
@[simp, grind =]
theorem empiricalCollisionEntropyApprox_zero [Fintype X] [DecidableEq X] {N : ℕ} (ω : Fin N → X) :
    empiricalCollisionEntropyApprox 0 ω = 0 := by simp [empiricalCollisionEntropyApprox_def]

/-- At order $r = 1$, the empirical entropy approximation coincides with the second-order
empirical collision entropy $\widehat{H}_2(\omega)$. -/
theorem empiricalCollisionEntropyApprox_one [Fintype X] [DecidableEq X] {N : ℕ} (ω : Fin N → X) :
    empiricalCollisionEntropyApprox 1 ω = empiricalCollisionEntropy 2 ω := by
  simp [empiricalCollisionEntropyApprox_def]

private lemma collisionEntropyApprox_one_eq [Fintype X] (P : PMF X) :
    collisionEntropyApprox 1 P = renyiEntropy 2 P := by
  rw [collisionEntropyApprox_eq_sum_renyiEntropy]; simp; norm_num

/-- At order $r = 2$, the empirical entropy approximation equals
$2 \widehat{H}_2(\omega) - \widehat{H}_3(\omega)$. -/
theorem empiricalCollisionEntropyApprox_two_eq [Fintype X] [DecidableEq X] {N : ℕ} (ω : Fin N → X) :
    empiricalCollisionEntropyApprox 2 ω =
      2 * empiricalCollisionEntropy 2 ω - empiricalCollisionEntropy 3 ω := by
  rw [empiricalCollisionEntropyApprox_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide)]
  norm_num; ring

/-- Equivalent logarithmic collision-probability expansion of the empirical order-$r$ entropy
approximation:
$\widehat{\widetilde{H}}_r(\omega) = -\sum_{j = 1}^r (-1)^{j - 1} \binom{r}{j} \frac{1}{j}
\log \widehat{C}_{j + 1}(\omega)$. -/
theorem empiricalCollisionEntropyApprox_eq_neg_sum_log [Fintype X] [DecidableEq X] (r : ℕ)
    {N : ℕ} (ω : Fin N → X) :
    empiricalCollisionEntropyApprox r ω =
      -∑ j ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * (1 / (j : ℝ)) *
          Real.log (empiricalCollisionProb (j + 1) ω) := by
  rw [empiricalCollisionEntropyApprox_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [empiricalCollisionEntropy_def]; push_cast
  rw [show (1 : ℝ) - ((j : ℝ) + 1) = -(j : ℝ) by ring, inv_neg, one_div]; ring

/-- Stochastic estimation error
$\widehat{\widetilde{H}}_r(\omega) - \widetilde{H}_r(P)$ of the order-$r$ empirical collision
entropy approximation relative to its finite-resolution population target
$\widetilde{H}_r(P)$. -/
noncomputable def empiricalEntropyEstimationError [Fintype X] [DecidableEq X] (r : ℕ)
    (P : PMF X) {N : ℕ} (ω : Fin N → X) : ℝ :=
  empiricalCollisionEntropyApprox r ω - collisionEntropyApprox r P

/-- Definitional unfolding of `empiricalEntropyEstimationError`. -/
lemma empiricalEntropyEstimationError_def [Fintype X] [DecidableEq X] (r : ℕ) (P : PMF X)
    {N : ℕ} (ω : Fin N → X) :
    empiricalEntropyEstimationError r P ω =
      empiricalCollisionEntropyApprox r ω - collisionEntropyApprox r P := rfl

/-- Deterministic finite-resolution approximation error
$\widetilde{H}_r(P) - H(P)$ of the order-$r$ population collision approximation relative to the
Shannon entropy $H(P)$. -/
noncomputable def entropyApproximationError [Fintype X] (r : ℕ) (P : PMF X) : ℝ :=
  collisionEntropyApprox r P - shannonEntropy P

/-- Definitional unfolding of `entropyApproximationError`. -/
lemma entropyApproximationError_def [Fintype X] (r : ℕ) (P : PMF X) :
    entropyApproximationError r P = collisionEntropyApprox r P - shannonEntropy P := rfl

/-- Fundamental additive decomposition of total empirical entropy error relative to Shannon
entropy into stochastic estimation error and deterministic finite-resolution approximation error:
$\widehat{\widetilde{H}}_r(\omega) - H(P) =
(\widehat{\widetilde{H}}_r(\omega) - \widetilde{H}_r(P)) + (\widetilde{H}_r(P) - H(P))$. -/
theorem empiricalCollisionEntropyApprox_sub_shannonEntropy_eq [Fintype X] [DecidableEq X]
    (r : ℕ) (P : PMF X) {N : ℕ} (ω : Fin N → X) :
    empiricalCollisionEntropyApprox r ω - shannonEntropy P =
      empiricalEntropyEstimationError r P ω + entropyApproximationError r P := by
  simp only [empiricalEntropyEstimationError_def, entropyApproximationError_def]; ring

/-- Empirical order-$k$ Rényi entropy contrast
$\widehat{K}_k(\omega) = \widehat{H}_k(X) + \widehat{H}_k(Y) - \widehat{H}_k(X, Y)$ for a joint
sample $\omega : \mathrm{Fin}\,N \to X \times Y$. -/
noncomputable def empiricalRenyiContrast [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (k : ℕ) {N : ℕ} (ω : Fin N → X × Y) : ℝ :=
  empiricalCollisionEntropy k (Prod.fst ∘ ω) +
    empiricalCollisionEntropy k (Prod.snd ∘ ω) -
    empiricalCollisionEntropy k ω

/-- Definitional unfolding of `empiricalRenyiContrast`. -/
lemma empiricalRenyiContrast_def [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (k : ℕ) {N : ℕ} (ω : Fin N → X × Y) :
    empiricalRenyiContrast k ω =
      empiricalCollisionEntropy k (Prod.fst ∘ ω) +
        empiricalCollisionEntropy k (Prod.snd ∘ ω) -
        empiricalCollisionEntropy k ω := rfl

/-- Logarithmic collision-probability form of the empirical order-$k$ Rényi entropy contrast:
$\widehat{K}_k(\omega) = \frac{1}{1 - k}
[\log \widehat{C}_k(X) + \log \widehat{C}_k(Y) - \log \widehat{C}_k(X, Y)]$. -/
theorem empiricalRenyiContrast_eq_log_collisionProb [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (k : ℕ) {N : ℕ} (ω : Fin N → X × Y) :
    empiricalRenyiContrast k ω =
      (1 - (k : ℝ))⁻¹ *
        (Real.log (empiricalCollisionProb k (Prod.fst ∘ ω)) +
          Real.log (empiricalCollisionProb k (Prod.snd ∘ ω)) -
          Real.log (empiricalCollisionProb k ω)) := by
  simp only [empiricalRenyiContrast_def, empiricalCollisionEntropy_def]; ring

/-- Empirical order-$r$ collision mutual information approximation
$\widehat{\widetilde{I}}_r(\omega) = \sum_{j = 1}^r (-1)^{j - 1} \binom{r}{j}
\widehat{K}_{j + 1}(\omega)$. -/
noncomputable def empiricalCollisionMutualInfoApprox [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (r : ℕ) {N : ℕ} (ω : Fin N → X × Y) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r,
    (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * empiricalRenyiContrast (j + 1) ω

/-- Definitional unfolding of `empiricalCollisionMutualInfoApprox`. -/
lemma empiricalCollisionMutualInfoApprox_def [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (r : ℕ) {N : ℕ} (ω : Fin N → X × Y) :
    empiricalCollisionMutualInfoApprox r ω =
      ∑ j ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * empiricalRenyiContrast (j + 1) ω := rfl

/-- At order $r = 0$, the empirical collision mutual information approximation vanishes. -/
@[simp, grind =]
theorem empiricalCollisionMutualInfoApprox_zero [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {N : ℕ} (ω : Fin N → X × Y) :
    empiricalCollisionMutualInfoApprox 0 ω = 0 := by simp [empiricalCollisionMutualInfoApprox_def]

/-- At order $r = 1$, the empirical collision mutual information approximation coincides with the
second-order empirical Rényi contrast $\widehat{K}_2(\omega)$. -/
theorem empiricalCollisionMutualInfoApprox_one [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {N : ℕ} (ω : Fin N → X × Y) :
    empiricalCollisionMutualInfoApprox 1 ω = empiricalRenyiContrast 2 ω := by
  simp [empiricalCollisionMutualInfoApprox_def]

/-- Marginal-minus-joint entropy approximation identity:
$\widehat{\widetilde{I}}_r(\omega) =
\widehat{\widetilde{H}}_r(X) + \widehat{\widetilde{H}}_r(Y) -
\widehat{\widetilde{H}}_r(X, Y)$. -/
theorem empiricalCollisionMutualInfoApprox_eq_sub [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (r : ℕ) {N : ℕ} (ω : Fin N → X × Y) :
    empiricalCollisionMutualInfoApprox r ω =
      empiricalCollisionEntropyApprox r (Prod.fst ∘ ω) +
        empiricalCollisionEntropyApprox r (Prod.snd ∘ ω) -
        empiricalCollisionEntropyApprox r ω := by
  simp only [empiricalCollisionMutualInfoApprox_def, empiricalCollisionEntropyApprox_def,
    empiricalRenyiContrast_def, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Explicit logarithmic collision-probability expansion of
`empiricalCollisionMutualInfoApprox`:
$\widehat{\widetilde{I}}_r(\omega) = -\sum_{j = 1}^r (-1)^{j - 1} \binom{r}{j} \frac{1}{j}
[\log \widehat{C}_{j + 1}(X) + \log \widehat{C}_{j + 1}(Y) -
\log \widehat{C}_{j + 1}(X, Y)]$. -/
theorem empiricalCollisionMutualInfoApprox_eq_neg_sum_log [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (r : ℕ) {N : ℕ} (ω : Fin N → X × Y) :
    empiricalCollisionMutualInfoApprox r ω =
      -∑ j ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * (1 / (j : ℝ)) *
          (Real.log (empiricalCollisionProb (j + 1) (Prod.fst ∘ ω)) +
            Real.log (empiricalCollisionProb (j + 1) (Prod.snd ∘ ω)) -
            Real.log (empiricalCollisionProb (j + 1) ω)) := by
  rw [empiricalCollisionMutualInfoApprox_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [empiricalRenyiContrast_eq_log_collisionProb]; push_cast
  rw [show (1 : ℝ) - ((j : ℝ) + 1) = -(j : ℝ) by ring, inv_neg, one_div]; ring

/-- Second-order empirical collision mutual information formula:
$\widehat{\widetilde{I}}_2(\omega) = 2 \widehat{K}_2(\omega) - \widehat{K}_3(\omega)$. -/
theorem empiricalCollisionMutualInfoApprox_two_eq [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {N : ℕ} (ω : Fin N → X × Y) :
    empiricalCollisionMutualInfoApprox 2 ω =
      2 * empiricalRenyiContrast 2 ω - empiricalRenyiContrast 3 ω := by
  rw [empiricalCollisionMutualInfoApprox_def,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  norm_num; ring

/-- Stochastic estimation error
$\widehat{\widetilde{I}}_r(\omega) - \widetilde{I}_r(X; Y)$ of the order-$r$ empirical collision
mutual information approximation relative to its finite-resolution population target
$\widetilde{I}_r(X; Y)$. -/
noncomputable def empiricalMutualInfoEstimationError [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (r : ℕ) (P : PMF (X × Y)) {N : ℕ} (ω : Fin N → X × Y) : ℝ :=
  empiricalCollisionMutualInfoApprox r ω - collisionMutualInfoApprox r P

/-- Definitional unfolding of `empiricalMutualInfoEstimationError`. -/
lemma empiricalMutualInfoEstimationError_def [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (r : ℕ) (P : PMF (X × Y)) {N : ℕ} (ω : Fin N → X × Y) :
    empiricalMutualInfoEstimationError r P ω =
      empiricalCollisionMutualInfoApprox r ω - collisionMutualInfoApprox r P := rfl

/-- Deterministic finite-resolution approximation error
$\widetilde{I}_r(X; Y) - I(X; Y)$ of the order-$r$ population collision mutual information
approximation relative to the Shannon mutual information $I(X; Y)$. -/
noncomputable def mutualInfoApproximationError [Fintype X] [Fintype Y] (r : ℕ)
    (P : PMF (X × Y)) : ℝ :=
  collisionMutualInfoApprox r P - mutualInfo P

/-- Definitional unfolding of `mutualInfoApproximationError`. -/
lemma mutualInfoApproximationError_def [Fintype X] [Fintype Y] (r : ℕ) (P : PMF (X × Y)) :
    mutualInfoApproximationError r P = collisionMutualInfoApprox r P - mutualInfo P := rfl

/-- Fundamental additive decomposition of total empirical mutual information error relative to
Shannon mutual information into stochastic estimation error and deterministic finite-resolution
approximation error:
$\widehat{\widetilde{I}}_r(\omega) - I(X; Y) =
(\widehat{\widetilde{I}}_r(\omega) - \widetilde{I}_r(X; Y)) +
(\widetilde{I}_r(X; Y) - I(X; Y))$. -/
theorem empiricalCollisionMutualInfoApprox_sub_mutualInfo_eq [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (r : ℕ) (P : PMF (X × Y)) {N : ℕ} (ω : Fin N → X × Y) :
    empiricalCollisionMutualInfoApprox r ω - mutualInfo P =
      empiricalMutualInfoEstimationError r P ω + mutualInfoApproximationError r P := by
  simp only [empiricalMutualInfoEstimationError_def, mutualInfoApproximationError_def]; ring

end EmpiricalDefinitions

/-! ### 2. Fixed-Order Consistency in Probability (§4.1 & §4.3) -/

section FixedOrderConsistency

private lemma tendsto_measureReal_abs_comp_sub_ge_of_continuousAt {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (μ N)]
    {f : (N : ℕ) → Ω N → ℝ} {a : ℝ}
    (hf : ∀ {δ : ℝ}, 0 < δ →
      Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | δ ≤ |f N ω - a|}) Filter.atTop (nhds 0))
    {g : ℝ → ℝ} (hg : ContinuousAt g a) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | ε ≤ |g (f N ω) - g a|}) Filter.atTop (nhds 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) (hf hδ_pos)
  refine ENNReal.toReal_mono (measure_ne_top (μ N) _) (measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hlt' : |g (f N ω) - g a| < ε := by
    simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq] using hlt)
  exact not_le_of_gt hlt' hω

private lemma tendsto_measureReal_abs_add_sub_ge {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (μ N)]
    {f₁ f₂ : (N : ℕ) → Ω N → ℝ} {a₁ a₂ : ℝ}
    (hf₁ : ∀ {δ : ℝ}, 0 < δ →
      Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | δ ≤ |f₁ N ω - a₁|}) Filter.atTop (nhds 0))
    (hf₂ : ∀ {δ : ℝ}, 0 < δ →
      Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | δ ≤ |f₂ N ω - a₂|}) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (μ N).real {ω | ε ≤ |(f₁ N ω + f₂ N ω) - (a₁ + a₂)|})
      Filter.atTop (nhds 0) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsum : Filter.Tendsto
      (fun N : ℕ ↦ (μ N).real {ω | ε / 2 ≤ |f₁ N ω - a₁|} +
        (μ N).real {ω | ε / 2 ≤ |f₂ N ω - a₂|})
      Filter.atTop (nhds 0) := by simpa using (hf₁ hε2).add (hf₂ hε2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum
  have hsub : {ω : Ω N | ε ≤ |(f₁ N ω + f₂ N ω) - (a₁ + a₂)|} ⊆
      {ω : Ω N | ε / 2 ≤ |f₁ N ω - a₁|} ∪ {ω : Ω N | ε / 2 ≤ |f₂ N ω - a₂|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hnot
    have htri := abs_add_le (f₁ N ω - a₁) (f₂ N ω - a₂)
    rw [show (f₁ N ω - a₁) + (f₂ N ω - a₂) = (f₁ N ω + f₂ N ω) - (a₁ + a₂) by ring] at htri
    linarith [hnot.1, hnot.2]
  calc (μ N).real {ω | ε ≤ |(f₁ N ω + f₂ N ω) - (a₁ + a₂)|}
      ≤ (μ N).real ({ω | ε / 2 ≤ |f₁ N ω - a₁|} ∪ {ω | ε / 2 ≤ |f₂ N ω - a₂|}) :=
        ENNReal.toReal_mono (measure_ne_top (μ N) _) (measure_mono hsub)
    _ ≤ (μ N).real {ω | ε / 2 ≤ |f₁ N ω - a₁|} + (μ N).real {ω | ε / 2 ≤ |f₂ N ω - a₂|} :=
        measureReal_union_le _ _

private lemma tendsto_measureReal_abs_sub_sub_ge {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (μ N)]
    {f₁ f₂ : (N : ℕ) → Ω N → ℝ} {a₁ a₂ : ℝ}
    (hf₁ : ∀ {δ : ℝ}, 0 < δ →
      Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | δ ≤ |f₁ N ω - a₁|}) Filter.atTop (nhds 0))
    (hf₂ : ∀ {δ : ℝ}, 0 < δ →
      Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | δ ≤ |f₂ N ω - a₂|}) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | ε ≤ |(f₁ N ω - f₂ N ω) - (a₁ - a₂)|})
      Filter.atTop (nhds 0) := by
  have hneg : ∀ {δ : ℝ}, 0 < δ →
      Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | δ ≤ |-f₂ N ω - -a₂|}) Filter.atTop (nhds 0) :=
    fun hδ ↦ tendsto_measureReal_abs_comp_sub_ge_of_continuousAt hf₂ continuous_neg.continuousAt hδ
  simpa only [sub_eq_add_neg] using tendsto_measureReal_abs_add_sub_ge hf₁ hneg hε

private lemma tendsto_measureReal_abs_finset_sum_sub_ge {ι : Type*} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (μ N)]
    (s : Finset ι) {f : ι → (N : ℕ) → Ω N → ℝ} {a : ι → ℝ}
    (hf : ∀ j ∈ s, ∀ {δ : ℝ}, 0 < δ →
      Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | δ ≤ |f j N ω - a j|}) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | ε ≤ |(∑ j ∈ s, f j N ω) - ∑ j ∈ s, a j|})
      Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => simp [not_le_of_gt hε]
  | @insert j₀ s hj₀ ih =>
    simp_rw [Finset.sum_insert hj₀]
    exact tendsto_measureReal_abs_add_sub_ge (fun hδ ↦ hf j₀ (Finset.mem_insert_self j₀ s) hδ)
      (fun hδ ↦ ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hδ) hε

private lemma variance_coincidenceKernel_le [Finite X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (k : ℕ) (P : PMF X) :
    ProbabilityTheory.variance (coincidenceKernel k)
      (Measure.pi fun _ : Fin k ↦ P.toMeasure) ≤ 1 := by
  let μk : Measure (Fin k → X) := Measure.pi fun _ : Fin k ↦ P.toMeasure
  have hmem : MemLp (coincidenceKernel (X := X) k) 2 μk := MemLp.of_discrete
  rw [ProbabilityTheory.variance_eq_sub hmem]; simp only [Pi.pow_apply]
  have hle1 : ∫ y, (coincidenceKernel k y) ^ 2 ∂μk ≤ ∫ _ : Fin k → X, (1 : ℝ) ∂μk := by
    refine integral_mono hmem.integrable_sq (integrable_const 1) fun y ↦ ?_
    dsimp only [coincidenceKernel_def]; split_ifs <;> norm_num
  rw [integral_const, probReal_univ, one_smul] at hle1
  linarith [hle1, sq_nonneg (∫ y, coincidenceKernel k y ∂μk)]

/-- Finite-sample $O(k^2 / N)$ variance bound for the empirical order-$k$ collision probability
under $P^{\otimes N}$ ($1 \le k \le N$):
$\mathrm{Var}_{P^{\otimes N}}(\widehat{C}_k) \le \frac{k^2}{N}$. -/
theorem variance_empiricalCollisionProb_le [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (P : PMF X) :
    ProbabilityTheory.variance (empiricalCollisionProb k)
      (Measure.pi fun _ : Fin N ↦ P.toMeasure) ≤ (k : ℝ) ^ 2 / (N : ℝ) := by
  let μN : Measure (Fin N → X) := Measure.pi fun _ : Fin N ↦ P.toMeasure
  have hEq : (empiricalCollisionProb k : (Fin N → X) → ℝ) =
      fun ω ↦ ProbabilityTheory.empiricalUStat k (coincidenceKernel k) (fun i ↦ ω i) := by
    ext ω; exact empiricalCollisionProb_eq_empiricalUStat hk ω
  rw [hEq]
  have hvar := ProbabilityTheory.variance_empiricalUStat_le (P := μN) (V := 1)
    (h := coincidenceKernel (X := X) k) hk hkN
    (X := fun i (ω : Fin N → X) ↦ ω i) (fun i ↦ measurable_pi_apply i)
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N ↦ P.toMeasure)
      (X := fun _ (a : X) ↦ a) (fun _ ↦ aemeasurable_id))
    Measurable.of_discrete (fun _ ↦ MemLp.of_discrete) (fun e ↦ ?_)
  · simpa only [mul_one] using hvar
  · have hmp := TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin N ↦ P.toMeasure) e.toEmbedding
    have hcomp : (fun ω : Fin N → X ↦ coincidenceKernel k (fun i ↦ ω (e i))) =
        coincidenceKernel k ∘ (fun (ω : Fin N → X) (i : Fin k) ↦ ω (e.toEmbedding i)) := rfl
    rw [hcomp, ← ProbabilityTheory.variance_map Measurable.of_discrete.aemeasurable
      hmp.measurable.aemeasurable, hmp.map_eq]
    exact variance_coincidenceKernel_le k P

/-- Finite-sample Chebyshev tail bound for the empirical order-$k$ collision probability under
$P^{\otimes N}$ ($1 \le k \le N$, $\varepsilon > 0$):
$P^{\otimes N}\{|\widehat{C}_k - C_k(P)| \ge \varepsilon\} \le \frac{k^2}{N \varepsilon^2}$. -/
theorem measureReal_abs_empiricalCollisionProb_sub_ge_le [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (P : PMF X) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |empiricalCollisionProb k ω - collisionProb (k : ℝ) P|} ≤
      ((k : ℝ) ^ 2 / (N : ℝ)) / ε ^ 2 := by
  let μN : Measure (Fin N → X) := Measure.pi fun _ : Fin N ↦ P.toMeasure
  have hmem : MemLp (empiricalCollisionProb (X := X) (N := N) k) 2 μN := MemLp.of_discrete
  have hmean : ∫ ω, empiricalCollisionProb k ω ∂μN = collisionProb (k : ℝ) P :=
    integral_empiricalCollisionProb_eq_collisionProb (N := N) hk hkN P
  have hcheb : μN.real {ω | ε ≤ |empiricalCollisionProb k ω - collisionProb (k : ℝ) P|} ≤
      ProbabilityTheory.variance (empiricalCollisionProb k) μN / ε ^ 2 := by
    refine ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)) ?_
    rw [← hmean]; exact ProbabilityTheory.meas_ge_le_variance_div_sq hmem hε
  exact hcheb.trans (div_le_div_of_nonneg_right
    (variance_empiricalCollisionProb_le hk hkN P) (sq_nonneg ε))

/-- Fixed-order consistency in probability of the empirical order-$k$ collision probability
($k \ge 1$): as $N \to \infty$, $\widehat{C}_k \xrightarrow{p} C_k(P)$. -/
theorem tendsto_measureReal_abs_empiricalCollisionProb_sub_ge [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {k : ℕ} (hk : 1 ≤ k) (P : PMF X)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |empiricalCollisionProb k ω - collisionProb (k : ℝ) P|})
      Filter.atTop (nhds 0) := by
  have hbound : Filter.Tendsto (fun N : ℕ ↦ ((k : ℝ) ^ 2 / (N : ℝ)) / ε ^ 2)
      Filter.atTop (nhds 0) := by
    simpa only [zero_div] using
      ((tendsto_const_nhds (x := (k : ℝ) ^ 2)).div_atTop tendsto_natCast_atTop_atTop).div_const
        (ε ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound
  filter_upwards [eventually_ge_atTop k] with N hkN
  exact measureReal_abs_empiricalCollisionProb_sub_ge_le hk hkN P hε

/-- Asymptotic positivity guard for empirical collision probabilities ($k \ge 1$): since
$C_k(P) > 0$, the event $\{\widehat{C}_k > 0\}$ (on which $\log \widehat{C}_k$ avoids the
$\log 0$ totalization) has probability tending to $1$ as $N \to \infty$. -/
theorem tendsto_measureReal_empiricalCollisionProb_pos [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {k : ℕ} (hk : 1 ≤ k) (P : PMF X) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | 0 < empiricalCollisionProb k ω})
      Filter.atTop (nhds 1) := by
  let c : ℝ := collisionProb (k : ℝ) P
  have hc_pos : 0 < c := collisionProb_pos (Nat.cast_pos.mpr (by omega)) P
  have ht := tendsto_measureReal_abs_empiricalCollisionProb_sub_ge hk P (half_pos hc_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht)
    tendsto_const_nhds (fun N ↦ ?_) (fun _ ↦ measureReal_le_one)
  let μN : Measure (Fin N → X) := Measure.pi fun _ : Fin N ↦ P.toMeasure
  have hsub : {ω : Fin N → X | 0 < empiricalCollisionProb k ω}ᶜ ⊆
      {ω : Fin N → X | c / 2 ≤ |empiricalCollisionProb k ω - c|} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
    rw [abs_of_nonpos (by linarith)]; linarith
  have hcompl := probReal_compl_eq_one_sub (μ := μN)
    (Set.toFinite {ω : Fin N → X | 0 < empiricalCollisionProb k ω}).measurableSet
  linarith [measureReal_mono (μ := μN) hsub]

/-- Fixed-order consistency in probability of the empirical order-$k$ collision entropy
($k \ge 2$): as $N \to \infty$, $\widehat{H}_k \xrightarrow{p} H_k(P)$. -/
theorem tendsto_measureReal_abs_empiricalCollisionEntropy_sub_ge [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {k : ℕ} (hk : 2 ≤ k) (P : PMF X)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |empiricalCollisionEntropy k ω - renyiEntropy (k : ℝ) P|})
      Filter.atTop (nhds 0) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
  have hkne : (k : ℝ) ≠ 1 := by have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
  have hc_pos : 0 < collisionProb (k : ℝ) P := collisionProb_pos (Nat.cast_pos.mpr (by omega)) P
  have hcont : ContinuousAt (fun c : ℝ ↦ (1 - (k : ℝ))⁻¹ * Real.log c) (collisionProb (k : ℝ) P) :=
    continuousAt_const.mul (Real.continuousAt_log hc_pos.ne')
  simpa only [empiricalCollisionEntropy_def, renyiEntropy_of_ne_one hkne] using
    tendsto_measureReal_abs_comp_sub_ge_of_continuousAt
      (fun hδ ↦ tendsto_measureReal_abs_empiricalCollisionProb_sub_ge hk1 P hδ) hcont hε

/-- Fixed-order consistency in probability of the order-$r$ empirical collision entropy
approximation: for any fixed $r \in \mathbb{N}$, as $N \to \infty$,
$\widehat{\widetilde{H}}_r \xrightarrow{p} \widetilde{H}_r(P)$. -/
theorem tendsto_measureReal_abs_empiricalCollisionEntropyApprox_sub_ge [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (r : ℕ) (P : PMF X)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |empiricalCollisionEntropyApprox r ω - collisionEntropyApprox r P|})
      Filter.atTop (nhds 0) := by
  simp only [empiricalCollisionEntropyApprox_def, collisionEntropyApprox_eq_sum_renyiEntropy]
  refine tendsto_measureReal_abs_finset_sum_sub_ge (Finset.Icc 1 r)
    (f := fun j N ω ↦ (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * empiricalCollisionEntropy (j + 1) ω)
    (a := fun j ↦ (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * renyiEntropy ((j : ℝ) + 1) P)
    (fun j hj δ hδ ↦ ?_) hε
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : 2 ≤ j + 1 := by omega
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
  rw [← hcast]
  exact tendsto_measureReal_abs_comp_sub_ge_of_continuousAt
    (fun hδ' ↦ tendsto_measureReal_abs_empiricalCollisionEntropy_sub_ge hj2 P hδ')
    (continuous_const.mul continuous_id).continuousAt hδ

/-- For any fixed order $r \in \mathbb{N}$, the stochastic entropy estimation error
`empiricalEntropyEstimationError r P` converges to $0$ in probability as $N \to \infty$. -/
theorem tendsto_measureReal_abs_empiricalEntropyEstimationError_ge [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (r : ℕ) (P : PMF X)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |empiricalEntropyEstimationError r P ω|})
      Filter.atTop (nhds 0) :=
  tendsto_measureReal_abs_empiricalCollisionEntropyApprox_sub_ge r P hε

private lemma measurePreserving_pi_comp_pmf_map [MeasurableSpace X] [MeasurableSpace Y]
    (P : PMF X) {f : X → Y} (hf : Measurable f) (N : ℕ) :
    MeasurePreserving (fun ω : Fin N → X ↦ f ∘ ω)
      (Measure.pi fun _ : Fin N ↦ P.toMeasure)
      (Measure.pi fun _ : Fin N ↦ (P.map f).toMeasure) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i), ?_⟩
  have hfun : (fun ω : Fin N → X ↦ f ∘ ω) = fun ω i ↦ f (ω i) := rfl
  rw [hfun, Measure.pi_map_pi fun _ ↦ hf.aemeasurable]; simp_rw [← PMF.toMeasure_map f P hf]

private lemma measureReal_comp_fst_eq [MeasurableSpace X] [MeasurableSpace Y]
    (P : PMF (X × Y)) {N : ℕ} {S : Set (Fin N → X)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin N ↦ P.toMeasure).real {ω : Fin N → X × Y | (Prod.fst ∘ ω) ∈ S} =
      (Measure.pi fun _ : Fin N ↦ (P.map Prod.fst).toMeasure).real S := by
  have hmp := measurePreserving_pi_comp_pmf_map P measurable_fst N
  rw [Measure.real, Measure.real, ← hmp.map_eq, Measure.map_apply hmp.measurable hS]; rfl

private lemma measureReal_comp_snd_eq [MeasurableSpace X] [MeasurableSpace Y]
    (P : PMF (X × Y)) {N : ℕ} {S : Set (Fin N → Y)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin N ↦ P.toMeasure).real {ω : Fin N → X × Y | (Prod.snd ∘ ω) ∈ S} =
      (Measure.pi fun _ : Fin N ↦ (P.map Prod.snd).toMeasure).real S := by
  have hmp := measurePreserving_pi_comp_pmf_map P measurable_snd N
  rw [Measure.real, Measure.real, ← hmp.map_eq, Measure.map_apply hmp.measurable hS]; rfl

/-- Fixed-order consistency in probability of the empirical order-$k$ Rényi entropy contrast
($k \ge 2$): as $N \to \infty$, $\widehat{K}_k \xrightarrow{p} K_k(X; Y)$. -/
theorem tendsto_measureReal_abs_empiricalRenyiContrast_sub_ge [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {k : ℕ} (hk : 2 ≤ k) (P : PMF (X × Y))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |empiricalRenyiContrast k ω - renyiContrast (k : ℝ) P|})
      Filter.atTop (nhds 0) := by
  have hfst : ∀ {δ : ℝ}, 0 < δ → Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω : Fin N → X × Y | δ ≤ |empiricalCollisionEntropy k (Prod.fst ∘ ω) -
          renyiEntropy (k : ℝ) (P.map Prod.fst)|}) Filter.atTop (nhds 0) := fun hδ ↦
    (tendsto_measureReal_abs_empiricalCollisionEntropy_sub_ge hk (P.map Prod.fst) hδ).congr fun _ ↦
      (measureReal_comp_fst_eq P (Set.toFinite _).measurableSet).symm
  have hsnd : ∀ {δ : ℝ}, 0 < δ → Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω : Fin N → X × Y | δ ≤ |empiricalCollisionEntropy k (Prod.snd ∘ ω) -
          renyiEntropy (k : ℝ) (P.map Prod.snd)|}) Filter.atTop (nhds 0) := fun hδ ↦
    (tendsto_measureReal_abs_empiricalCollisionEntropy_sub_ge hk (P.map Prod.snd) hδ).congr fun _ ↦
      (measureReal_comp_snd_eq P (Set.toFinite _).measurableSet).symm
  simp only [empiricalRenyiContrast_def, renyiContrast_def]
  exact tendsto_measureReal_abs_sub_sub_ge
    (fun hδ ↦ tendsto_measureReal_abs_add_sub_ge hfst hsnd hδ)
    (fun hδ ↦ tendsto_measureReal_abs_empiricalCollisionEntropy_sub_ge hk P hδ) hε

/-- Fixed-order consistency in probability of the order-$r$ empirical collision mutual
information approximation: for any fixed $r \in \mathbb{N}$, as $N \to \infty$,
$\widehat{\widetilde{I}}_r \xrightarrow{p} \widetilde{I}_r(X; Y)$. -/
theorem tendsto_measureReal_abs_empiricalCollisionMutualInfoApprox_sub_ge [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (r : ℕ) (P : PMF (X × Y))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |empiricalCollisionMutualInfoApprox r ω - collisionMutualInfoApprox r P|})
      Filter.atTop (nhds 0) := by
  simp only [empiricalCollisionMutualInfoApprox_def, collisionMutualInfoApprox_eq_sum_renyiContrast]
  refine tendsto_measureReal_abs_finset_sum_sub_ge (Finset.Icc 1 r)
    (f := fun j N ω ↦ (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * empiricalRenyiContrast (j + 1) ω)
    (a := fun j ↦ (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * renyiContrast ((j : ℝ) + 1) P)
    (fun j hj δ hδ ↦ ?_) hε
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : 2 ≤ j + 1 := by omega
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
  rw [← hcast]
  exact tendsto_measureReal_abs_comp_sub_ge_of_continuousAt
    (fun hδ' ↦ tendsto_measureReal_abs_empiricalRenyiContrast_sub_ge hj2 P hδ')
    (continuous_const.mul continuous_id).continuousAt hδ

/-- For any fixed order $r \in \mathbb{N}$, the stochastic mutual information estimation error
`empiricalMutualInfoEstimationError r P` converges to $0$ in probability as $N \to \infty$. -/
theorem tendsto_measureReal_abs_empiricalMutualInfoEstimationError_ge [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (r : ℕ) (P : PMF (X × Y))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |empiricalMutualInfoEstimationError r P ω|})
      Filter.atTop (nhds 0) :=
  tendsto_measureReal_abs_empiricalCollisionMutualInfoApprox_sub_ge r P hε

end FixedOrderConsistency

/-! ### 3. Fixed-Order Asymptotic Normality via $U$-Statistics and the Delta Method (§4.2) -/

section FixedOrderAsymptoticNormality

private lemma integral_pmf_toMeasure_fintype [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : PMF X) (f : X → ℝ) :
    ∫ x, f x ∂P.toMeasure = ∑ x : X, (P x).toReal * f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, P.toMeasure_apply_singleton x (measurableSet_singleton x), smul_eq_mul]

/-- Closed-form expression for the first-order Hájek projection $g_1$ of
`coincidenceKernel (k + 1)` under `P.toMeasure`: $g_1(x) = P(x)^k - C_{k + 1}(P)$. -/
theorem uStatProj1_coincidenceKernel [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (k : ℕ) (P : PMF X) (x : X) :
    ProbabilityTheory.uStatProj1 P.toMeasure (coincidenceKernel (k + 1)) x =
      (P x).toReal ^ k - collisionProb ((k + 1 : ℕ) : ℝ) P := by
  classical
  rw [ProbabilityTheory.uStatProj1_eq_integral_finCons, uStatMean_coincidenceKernel]; congr 1
  let S : Set (Fin k → X) := Set.univ.pi fun _ : Fin k ↦ ({x} : Set X)
  have hEq : (fun u : Fin k → X ↦ coincidenceKernel (k + 1) (Fin.cons x u)) =
      S.indicator (1 : (Fin k → X) → ℝ) := by
    ext u; let y : Fin (k + 1) → X := Fin.cons x u
    have hiff : (∀ i j : Fin (k + 1), y i = y j) ↔ u ∈ S := by
      simp only [S, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, forall_true_left]
      refine ⟨fun h i ↦ by simpa [y] using h i.succ 0, fun h i j ↦ ?_⟩
      have hi : y i = x := Fin.cases (motive := fun i ↦ y i = x) rfl (fun m ↦ h m) i
      have hj : y j = x := Fin.cases (motive := fun j ↦ y j = x) rfl (fun m ↦ h m) j
      exact hi.trans hj.symm
    change (if ∀ i j : Fin (k + 1), y i = y j then (1 : ℝ) else 0) = S.indicator 1 u
    rw [Set.indicator_apply]; simp only [hiff]; split_ifs <;> rfl
  rw [hEq, integral_indicator_one (Set.toFinite S).measurableSet, Measure.real]
  dsimp only [S]; rw [Measure.pi_pi]
  simp [P.toMeasure_apply_singleton x (measurableSet_singleton x), ENNReal.toReal_pow]

/-- Exact variance of the first-order Hájek projection of `coincidenceKernel (k + 1)` under
`P.toMeasure`: $\mathrm{Var}_P(g_1) = C_{2 k + 1}(P) - C_{k + 1}(P)^2$. -/
theorem variance_uStatProj1_coincidenceKernel [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (k : ℕ) (P : PMF X) :
    ProbabilityTheory.variance
        (ProbabilityTheory.uStatProj1 P.toMeasure (coincidenceKernel (k + 1))) P.toMeasure =
      collisionProb ((2 * k + 1 : ℕ) : ℝ) P - collisionProb ((k + 1 : ℕ) : ℝ) P ^ 2 := by
  have hmem : MemLp (coincidenceKernel (X := X) (k + 1)) 2
      (Measure.pi fun _ : Fin (k + 1) ↦ P.toMeasure) := MemLp.of_discrete
  rw [ProbabilityTheory.variance_uStatProj1_eq_integral_sq P.toMeasure hmem,
    integral_pmf_toMeasure_fintype]
  simp_rw [uStatProj1_coincidenceKernel]
  let c : ℝ := collisionProb ((k + 1 : ℕ) : ℝ) P
  change ∑ x : X, (P x).toReal * ((P x).toReal ^ k - c) ^ 2 =
    collisionProb ((2 * k + 1 : ℕ) : ℝ) P - c ^ 2
  have hterm (x : X) : (P x).toReal * ((P x).toReal ^ k - c) ^ 2 =
      (P x).toReal ^ (2 * k + 1) - 2 * c * (P x).toReal ^ (k + 1) + c ^ 2 * (P x).toReal := by
    have h1 : (P x).toReal * ((P x).toReal ^ k) ^ 2 = (P x).toReal ^ (2 * k + 1) := by
      rw [← pow_mul, mul_comm k 2, ← pow_succ']
    have h2 : (P x).toReal * (P x).toReal ^ k = (P x).toReal ^ (k + 1) := by rw [← pow_succ']
    calc (P x).toReal * ((P x).toReal ^ k - c) ^ 2
        = (P x).toReal * ((P x).toReal ^ k) ^ 2 -
            2 * c * ((P x).toReal * (P x).toReal ^ k) + c ^ 2 * (P x).toReal := by ring
      _ = (P x).toReal ^ (2 * k + 1) - 2 * c * (P x).toReal ^ (k + 1) + c ^ 2 * (P x).toReal := by
          rw [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← collisionProb_natCast (2 * k + 1) P, show ∑ x : X, (P x).toReal ^ (k + 1) = c from
    (collisionProb_natCast (k + 1) P).symm, PMF.sum_toReal_eq_one P]; ring

/-- Asymptotic variance $\sigma_{k + 1}^2 = (k + 1)^2 \mathrm{Var}_P(g_1)$ of the
$\sqrt{N}$-scaled empirical collision probability $\sqrt{N}(\widehat{C}_{k + 1} - C_{k + 1}(P))$. -/
noncomputable def collisionAsymptoticVar [DecidableEq X] [MeasurableSpace X] (k : ℕ)
    (P : PMF X) : ℝ :=
  ((k + 1 : ℕ) : ℝ) ^ 2 *
    ProbabilityTheory.variance
      (ProbabilityTheory.uStatProj1 P.toMeasure (coincidenceKernel (k + 1))) P.toMeasure

/-- Definitional unfolding of `collisionAsymptoticVar`. -/
lemma collisionAsymptoticVar_def [DecidableEq X] [MeasurableSpace X] (k : ℕ) (P : PMF X) :
    collisionAsymptoticVar k P =
      ((k + 1 : ℕ) : ℝ) ^ 2 *
        ProbabilityTheory.variance
          (ProbabilityTheory.uStatProj1 P.toMeasure (coincidenceKernel (k + 1))) P.toMeasure := rfl

/-- Explicit collision-probability formula for the asymptotic variance $\sigma_{k + 1}^2$:
$\sigma_{k + 1}^2 = (k + 1)^2 (C_{2 k + 1}(P) - C_{k + 1}(P)^2)$. -/
theorem collisionAsymptoticVar_eq [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (k : ℕ) (P : PMF X) :
    collisionAsymptoticVar k P =
      ((k + 1 : ℕ) : ℝ) ^ 2 *
        (collisionProb ((2 * k + 1 : ℕ) : ℝ) P - collisionProb ((k + 1 : ℕ) : ℝ) P ^ 2) := by
  rw [collisionAsymptoticVar_def, variance_uStatProj1_coincidenceKernel]

/-- The asymptotic variance `collisionAsymptoticVar k P` is always nonnegative. -/
theorem collisionAsymptoticVar_nonneg [DecidableEq X] [MeasurableSpace X] (k : ℕ) (P : PMF X) :
    0 ≤ collisionAsymptoticVar k P :=
  mul_nonneg (sq_nonneg _) (ProbabilityTheory.variance_nonneg _ _)

/-- Nonnegative real (`ℝ≥0`) wrapper for `collisionAsymptoticVar k P`. -/
noncomputable def collisionAsymptoticVarNNReal [DecidableEq X] [MeasurableSpace X] (k : ℕ)
    (P : PMF X) : ℝ≥0 :=
  ⟨collisionAsymptoticVar k P, collisionAsymptoticVar_nonneg k P⟩

/-- Definitional unfolding of `collisionAsymptoticVarNNReal`. -/
lemma collisionAsymptoticVarNNReal_def [DecidableEq X] [MeasurableSpace X] (k : ℕ) (P : PMF X) :
    collisionAsymptoticVarNNReal k P =
      ⟨collisionAsymptoticVar k P, collisionAsymptoticVar_nonneg k P⟩ := rfl

@[simp, grind =]
lemma coe_collisionAsymptoticVarNNReal [DecidableEq X] [MeasurableSpace X] (k : ℕ) (P : PMF X) :
    (collisionAsymptoticVarNNReal k P : ℝ) = collisionAsymptoticVar k P := rfl

/-- **$U$-statistic central limit theorem for empirical collision probabilities**: for any
$k \in \mathbb{N}$, under $P^{\otimes N}$,
$\sqrt{N}(\widehat{C}_{k + 1} - C_{k + 1}(P)) \Rightarrow \mathcal{N}(0, \sigma_{k + 1}^2)$. -/
theorem tendstoInDistribution_sqrt_mul_empiricalCollisionProb_sub [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (k : ℕ) (P : PMF X) :
    MeasureTheory.TendstoInDistribution
      (fun N (ω : Fin N → X) ↦
        √(N : ℝ) * (empiricalCollisionProb (k + 1) ω - collisionProb ((k + 1 : ℕ) : ℝ) P))
      Filter.atTop (id : ℝ → ℝ) (fun N ↦ Measure.pi fun _ : Fin N ↦ P.toMeasure)
      (ProbabilityTheory.gaussianReal 0 (collisionAsymptoticVarNNReal k P)) := by
  have hmem : MemLp (coincidenceKernel (X := X) (k + 1)) 2
      (Measure.pi fun _ : Fin (k + 1) ↦ P.toMeasure) := MemLp.of_discrete
  have hclt := ProbabilityTheory.tendstoInDistribution_orderedUStatistic P.toMeasure
    (isSymmetricKernel_coincidenceKernel (k + 1)) hmem
  have hfun : (fun N (ω : Fin N → X) ↦
        √(N : ℝ) * (empiricalCollisionProb (k + 1) ω - collisionProb ((k + 1 : ℕ) : ℝ) P)) =
      (fun N (ω : Fin N → X) ↦ √(N : ℝ) *
        (ProbabilityTheory.orderedUStatistic (coincidenceKernel (k + 1)) ω -
          ProbabilityTheory.uStatMean P.toMeasure (coincidenceKernel (k + 1)))) := by
    ext N ω
    rw [empiricalCollisionProb_eq_orderedUStatistic (Nat.succ_pos k), uStatMean_coincidenceKernel]
  have hvar : NNReal.mk (((k + 1 : ℝ) ^ 2) * ProbabilityTheory.variance
        (ProbabilityTheory.uStatProj1 P.toMeasure (coincidenceKernel (k + 1))) P.toMeasure)
      (mul_nonneg (sq_nonneg _) (ProbabilityTheory.variance_nonneg _ _)) =
      collisionAsymptoticVarNNReal k P := by
    apply NNReal.coe_injective; simp [collisionAsymptoticVar_def]
  simpa only [hfun, hvar] using hclt

/-- Delta-method asymptotic variance
$\eta_{k + 1}^2 = \frac{\sigma_{k + 1}^2}{(1 - (k + 1))^2 C_{k + 1}(P)^2}$ of the
$\sqrt{N}$-scaled empirical collision entropy $\sqrt{N}(\widehat{H}_{k + 1} - H_{k + 1}(P))$. -/
noncomputable def entropyAsymptoticVar [Fintype X] [DecidableEq X] [MeasurableSpace X] (k : ℕ)
    (P : PMF X) : ℝ :=
  collisionAsymptoticVar k P /
    ((1 - ((k + 1 : ℕ) : ℝ)) ^ 2 * collisionProb ((k + 1 : ℕ) : ℝ) P ^ 2)

/-- Definitional unfolding of `entropyAsymptoticVar`. -/
lemma entropyAsymptoticVar_def [Fintype X] [DecidableEq X] [MeasurableSpace X] (k : ℕ) (P : PMF X) :
    entropyAsymptoticVar k P =
      collisionAsymptoticVar k P /
        ((1 - ((k + 1 : ℕ) : ℝ)) ^ 2 * collisionProb ((k + 1 : ℕ) : ℝ) P ^ 2) := rfl

/-- The delta-method asymptotic variance `entropyAsymptoticVar k P` is always nonnegative. -/
theorem entropyAsymptoticVar_nonneg [Fintype X] [DecidableEq X] [MeasurableSpace X] (k : ℕ)
    (P : PMF X) : 0 ≤ entropyAsymptoticVar k P :=
  div_nonneg (collisionAsymptoticVar_nonneg k P) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Nonnegative real (`ℝ≥0`) wrapper for `entropyAsymptoticVar k P`. -/
noncomputable def entropyAsymptoticVarNNReal [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (k : ℕ) (P : PMF X) : ℝ≥0 :=
  ⟨entropyAsymptoticVar k P, entropyAsymptoticVar_nonneg k P⟩

/-- Definitional unfolding of `entropyAsymptoticVarNNReal`. -/
lemma entropyAsymptoticVarNNReal_def [Fintype X] [DecidableEq X] [MeasurableSpace X] (k : ℕ)
    (P : PMF X) :
    entropyAsymptoticVarNNReal k P = ⟨entropyAsymptoticVar k P, entropyAsymptoticVar_nonneg k P⟩ :=
  rfl

@[simp, grind =]
lemma coe_entropyAsymptoticVarNNReal [Fintype X] [DecidableEq X] [MeasurableSpace X] (k : ℕ)
    (P : PMF X) : (entropyAsymptoticVarNNReal k P : ℝ) = entropyAsymptoticVar k P := rfl

private lemma tendsto_sqrt_natCast_atTop :
    Filter.Tendsto (fun N : ℕ ↦ √(N : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro b
  let M : ℕ := Nat.ceil (max b 0 ^ 2)
  refine ⟨M, fun N hN ↦ ?_⟩
  have hle : max b 0 ≤ √((M : ℝ)) := by
    rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt (Nat.le_ceil _)
  exact (le_max_left b 0).trans (hle.trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hN)))

/-- **Delta-method central limit theorem for empirical collision entropies**: for any $k \ge 1$
(order $k + 1 \ge 2$), under $P^{\otimes N}$,
$\sqrt{N}(\widehat{H}_{k + 1} - H_{k + 1}(P)) \Rightarrow \mathcal{N}(0, \eta_{k + 1}^2)$. -/
theorem tendstoInDistribution_sqrt_mul_empiricalCollisionEntropy_sub [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] {k : ℕ} (hk : 1 ≤ k)
    (P : PMF X) :
    MeasureTheory.TendstoInDistribution
      (fun N (ω : Fin N → X) ↦
        √(N : ℝ) * (empiricalCollisionEntropy (k + 1) ω - renyiEntropy ((k + 1 : ℕ) : ℝ) P))
      Filter.atTop (id : ℝ → ℝ) (fun N ↦ Measure.pi fun _ : Fin N ↦ P.toMeasure)
      (ProbabilityTheory.gaussianReal 0 (entropyAsymptoticVarNNReal k P)) := by
  let θ : ℝ := collisionProb ((k + 1 : ℕ) : ℝ) P
  have hθ_pos : 0 < θ := collisionProb_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) P
  have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; push_cast; linarith
  let c : ℝ := (1 - ((k + 1 : ℕ) : ℝ))⁻¹
  let g : ℝ → ℝ := fun x ↦ c * Real.log x
  let slope : ℝ := c * θ⁻¹
  let g' : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) slope
  have hg_fderiv : HasFDerivAt g g' θ :=
    ((Real.hasDerivAt_log hθ_pos.ne').const_mul c).hasFDerivAt
  have hg_meas : Measurable g := measurable_const.mul Real.measurable_log
  have hclt_prob := tendstoInDistribution_sqrt_mul_empiricalCollisionProb_sub k P
  have hdelta := hclt_prob.smul_sub_of_measurable_of_hasFDerivAt
    tendsto_sqrt_natCast_atTop (fun _ ↦ Measurable.of_discrete.aemeasurable) hg_meas hg_fderiv
  have hfun : (fun N (ω : Fin N → X) ↦ √(N : ℝ) • (g (empiricalCollisionProb (k + 1) ω) - g θ)) =
      (fun N (ω : Fin N → X) ↦
        √(N : ℝ) * (empiricalCollisionEntropy (k + 1) ω - renyiEntropy ((k + 1 : ℕ) : ℝ) P)) := by
    ext N ω
    simp only [g, c, θ, smul_eq_mul, empiricalCollisionEntropy_def, renyiEntropy_of_ne_one hne1]
  rw [hfun] at hdelta
  have hmap : (ProbabilityTheory.gaussianReal 0 (collisionAsymptoticVarNNReal k P)).map
        (fun z : ℝ ↦ g' z) =
      (ProbabilityTheory.gaussianReal 0 (entropyAsymptoticVarNNReal k P)).map id := by
    have hg'_eq : (fun z : ℝ ↦ g' z) = fun z : ℝ ↦ slope * z := by ext z; simp [g', mul_comm]
    rw [hg'_eq, ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, Measure.map_id]
    congr 1; apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, coe_collisionAsymptoticVarNNReal,
      coe_entropyAsymptoticVarNNReal, entropyAsymptoticVar_def, slope, c, θ]
    rw [div_eq_mul_inv, mul_inv, mul_pow, inv_pow, inv_pow]; ring
  have hpm : (⟨(ProbabilityTheory.gaussianReal 0 (collisionAsymptoticVarNNReal k P)).map
        (fun z : ℝ ↦ g' z), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(ProbabilityTheory.gaussianReal 0 (entropyAsymptoticVarNNReal k P)).map id,
        inferInstance⟩ := ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨hdelta.forall_aemeasurable, aemeasurable_id, hpm ▸ hdelta.tendsto⟩

/-- First-order ($r = 1$) specialization of asymptotic normality for the empirical collision
entropy approximation:
$\sqrt{N}(\widehat{\widetilde{H}}_1 - \widetilde{H}_1(P)) \Rightarrow \mathcal{N}(0, \eta_2^2)$. -/
theorem tendstoInDistribution_sqrt_mul_empiricalCollisionEntropyApprox_one_sub [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (P : PMF X) :
    MeasureTheory.TendstoInDistribution
      (fun N (ω : Fin N → X) ↦
        √(N : ℝ) * (empiricalCollisionEntropyApprox 1 ω - collisionEntropyApprox 1 P))
      Filter.atTop (id : ℝ → ℝ) (fun N ↦ Measure.pi fun _ : Fin N ↦ P.toMeasure)
      (ProbabilityTheory.gaussianReal 0 (entropyAsymptoticVarNNReal 1 P)) := by
  simpa only [empiricalCollisionEntropyApprox_one, collisionEntropyApprox_one_eq,
    show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num] using
    tendstoInDistribution_sqrt_mul_empiricalCollisionEntropy_sub le_rfl P

/-- Order-$r$ influence function for the empirical collision entropy approximation
$\widehat{\widetilde{H}}_r$. -/
noncomputable def entropyApproxInfluence [Fintype X] (r : ℕ) (P : PMF X) (x : X) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) *
    (((j + 1 : ℕ) : ℝ) / ((1 - ((j + 1 : ℕ) : ℝ)) * collisionProb ((j + 1 : ℕ) : ℝ) P)) *
    ((P x).toReal ^ j - collisionProb ((j + 1 : ℕ) : ℝ) P)

/-- Definitional unfolding of `entropyApproxInfluence`. -/
lemma entropyApproxInfluence_def [Fintype X] (r : ℕ) (P : PMF X) (x : X) :
    entropyApproxInfluence r P x = ∑ j ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) *
      (((j + 1 : ℕ) : ℝ) / ((1 - ((j + 1 : ℕ) : ℝ)) * collisionProb ((j + 1 : ℕ) : ℝ) P)) *
      ((P x).toReal ^ j - collisionProb ((j + 1 : ℕ) : ℝ) P) := rfl

/-- The order-$r$ entropy influence function has zero expectation under $P$. -/
theorem integral_entropyApproxInfluence [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (r : ℕ) (P : PMF X) :
    ∫ x, entropyApproxInfluence r P x ∂P.toMeasure = 0 := by
  rw [integral_pmf_toMeasure_fintype]
  simp_rw [entropyApproxInfluence_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let a : ℝ := (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) *
    (((j + 1 : ℕ) : ℝ) / ((1 - ((j + 1 : ℕ) : ℝ)) * collisionProb ((j + 1 : ℕ) : ℝ) P))
  have hterm (x : X) :
      (P x).toReal * (a * ((P x).toReal ^ j - collisionProb ((j + 1 : ℕ) : ℝ) P)) =
        a * ((P x).toReal ^ (j + 1) - collisionProb ((j + 1 : ℕ) : ℝ) P * (P x).toReal) := by
    rw [pow_succ']; ring
  change ∑ x : X, (P x).toReal * (a * ((P x).toReal ^ j - collisionProb ((j + 1 : ℕ) : ℝ) P)) = 0
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← collisionProb_natCast (j + 1) P, PMF.sum_toReal_eq_one P]; ring

/-- Asymptotic variance $\mathrm{Var}_P(\psi_r(X))$ of
$\sqrt{N}(\widehat{\widetilde{H}}_r - \widetilde{H}_r(P))$. -/
noncomputable def entropyApproxAsymptoticVar [Fintype X] [MeasurableSpace X] (r : ℕ)
    (P : PMF X) : ℝ := ProbabilityTheory.variance (entropyApproxInfluence r P) P.toMeasure

/-- Definitional unfolding of `entropyApproxAsymptoticVar`. -/
lemma entropyApproxAsymptoticVar_def [Fintype X] [MeasurableSpace X] (r : ℕ) (P : PMF X) :
    entropyApproxAsymptoticVar r P =
      ProbabilityTheory.variance (entropyApproxInfluence r P) P.toMeasure := rfl

/-- The asymptotic variance `entropyApproxAsymptoticVar r P` is always nonnegative. -/
theorem entropyApproxAsymptoticVar_nonneg [Fintype X] [MeasurableSpace X] (r : ℕ) (P : PMF X) :
    0 ≤ entropyApproxAsymptoticVar r P := ProbabilityTheory.variance_nonneg _ _

/-- Nonnegative real (`ℝ≥0`) wrapper for `entropyApproxAsymptoticVar r P`. -/
noncomputable def entropyApproxAsymptoticVarNNReal [Fintype X] [MeasurableSpace X] (r : ℕ)
    (P : PMF X) : ℝ≥0 := ⟨entropyApproxAsymptoticVar r P, entropyApproxAsymptoticVar_nonneg r P⟩

/-- Definitional unfolding of `entropyApproxAsymptoticVarNNReal`. -/
lemma entropyApproxAsymptoticVarNNReal_def [Fintype X] [MeasurableSpace X] (r : ℕ) (P : PMF X) :
    entropyApproxAsymptoticVarNNReal r P =
      ⟨entropyApproxAsymptoticVar r P, entropyApproxAsymptoticVar_nonneg r P⟩ := rfl

@[simp, grind =]
lemma coe_entropyApproxAsymptoticVarNNReal [Fintype X] [MeasurableSpace X] (r : ℕ) (P : PMF X) :
    (entropyApproxAsymptoticVarNNReal r P : ℝ) = entropyApproxAsymptoticVar r P := rfl

/-- At order $r = 1$, `entropyApproxAsymptoticVar 1 P` equals `entropyAsymptoticVar 1 P`. -/
theorem entropyApproxAsymptoticVar_one_eq [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : PMF X) :
    entropyApproxAsymptoticVar 1 P = entropyAsymptoticVar 1 P := by
  let c : ℝ := ((1 + 1 : ℕ) : ℝ) / ((1 - ((1 + 1 : ℕ) : ℝ)) * collisionProb ((1 + 1 : ℕ) : ℝ) P)
  have hfun : entropyApproxInfluence 1 P =
      fun x ↦ c * ProbabilityTheory.uStatProj1 P.toMeasure (coincidenceKernel 2) x := funext fun x ↦
    by simp only [entropyApproxInfluence_def, Finset.Icc_self, Finset.sum_singleton,
      uStatProj1_coincidenceKernel]; norm_num [c]
  rw [entropyApproxAsymptoticVar_def, hfun, ProbabilityTheory.variance_const_mul,
    entropyAsymptoticVar_def, collisionAsymptoticVar_def]; simp only [c]; ring

private lemma tendsto_measureReal_abs_const_mul_ge {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : (N : ℕ) → Measure (Ω N)}
    {f : (N : ℕ) → Ω N → ℝ} (c : ℝ)
    (hf : ∀ {δ : ℝ}, 0 < δ →
      Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | δ ≤ |f N ω|}) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun N : ℕ ↦ (μ N).real {ω | ε ≤ |c * f N ω|}) Filter.atTop (nhds 0) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [not_le_of_gt hε]
  · refine (hf (div_pos hε (abs_pos.mpr hc))).congr fun N ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, abs_mul, div_le_iff₀' (abs_pos.mpr hc)]

/-- **Asymptotic linearization in probability for empirical collision entropies**: for $k \ge 1$
and $\varepsilon > 0$, $\sqrt{N}(\widehat{H}_{k + 1} - H_{k + 1}(P))$ is approximated in
probability by its order-$1$ influence sum under $P^{\otimes N}$. -/
theorem tendsto_measureReal_abs_sqrt_mul_empiricalCollisionEntropy_sub_linear [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] {k : ℕ} (hk : 1 ≤ k)
    (P : PMF X) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |√(N : ℝ) * (empiricalCollisionEntropy (k + 1) ω -
            renyiEntropy ((k + 1 : ℕ) : ℝ) P) -
          (√(N : ℝ))⁻¹ * ∑ i : Fin N,
            (((k + 1 : ℕ) : ℝ) /
              ((1 - ((k + 1 : ℕ) : ℝ)) * collisionProb ((k + 1 : ℕ) : ℝ) P)) *
              ((P (ω i)).toReal ^ k - collisionProb ((k + 1 : ℕ) : ℝ) P)|})
      Filter.atTop (nhds 0) := by
  let θ : ℝ := collisionProb ((k + 1 : ℕ) : ℝ) P
  have hθ_pos : 0 < θ := collisionProb_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) P
  have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; push_cast; linarith
  let c : ℝ := (1 - ((k + 1 : ℕ) : ℝ))⁻¹
  let slope : ℝ := c * θ⁻¹
  have hg_fderiv : HasFDerivAt (fun x ↦ c * Real.log x)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) slope) θ :=
    ((Real.hasDerivAt_log hθ_pos.ne').const_mul c).hasFDerivAt
  have hdelta : ∀ {δ : ℝ}, 0 < δ → Filter.Tendsto (fun N : ℕ ↦
      (Measure.pi fun _ : Fin N ↦ P.toMeasure).real {ω | δ ≤ |(√(N : ℝ) *
        (empiricalCollisionEntropy (k + 1) ω - renyiEntropy ((k + 1 : ℕ) : ℝ) P) -
        slope * (√(N : ℝ) * (empiricalCollisionProb (k + 1) ω - θ))) - 0|})
      Filter.atTop (nhds 0) := fun hδ ↦
    (MeasureTheory.tendsto_measureReal_norm_smul_sub_fderiv_ge tendsto_sqrt_natCast_atTop
      (tendstoInDistribution_sqrt_mul_empiricalCollisionProb_sub k P) hg_fderiv hδ).congr
      fun N ↦ by
        congr 1; ext ω
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, smul_eq_mul,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self, sub_zero,
          empiricalCollisionEntropy_def, renyiEntropy_of_ne_one hne1, c, θ]
        rw [mul_comm (√(N : ℝ) * _) slope]
  have hhajek : ∀ {δ : ℝ}, 0 < δ → Filter.Tendsto (fun N : ℕ ↦
      (Measure.pi fun _ : Fin N ↦ P.toMeasure).real {ω | δ ≤ |slope *
        (√(N : ℝ) * (empiricalCollisionProb (k + 1) ω - θ) -
        (√(N : ℝ))⁻¹ * ∑ i : Fin N, ((k + 1 : ℕ) : ℝ) * ((P (ω i)).toReal ^ k - θ)) - 0|})
      Filter.atTop (nhds 0) := fun hδ ↦ by
    simpa only [sub_zero] using tendsto_measureReal_abs_const_mul_ge slope (fun hδ' ↦
      (ProbabilityTheory.tendsto_measureReal_abs_sqrt_mul_sub_uStatHajekProj_ge P.toMeasure
        (isSymmetricKernel_coincidenceKernel (k + 1)) MemLp.of_discrete hδ').congr fun N ↦ by
        congr 1; ext ω
        simp only [Set.mem_ofPred_eq, uStatMean_coincidenceKernel,
          ← empiricalCollisionProb_eq_orderedUStatistic (Nat.succ_pos k)]
        have hproj := ProbabilityTheory.sqrt_mul_uStatHajekProj P.toMeasure
          (coincidenceKernel (k + 1)) ω
        simp_rw [uStatProj1_coincidenceKernel] at hproj
        rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl] at hproj
        rw [mul_sub, hproj]) hδ
  refine (tendsto_measureReal_abs_add_sub_ge hdelta hhajek hε).congr fun N ↦ by
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, add_zero, sub_zero]
    refine iff_of_eq (congrArg (fun t ↦ ε ≤ |t|) ?_)
    have halg : slope * ((√(N : ℝ))⁻¹ * ∑ i : Fin N,
          ((k + 1 : ℕ) : ℝ) * ((P (ω i)).toReal ^ k - θ)) =
        (√(N : ℝ))⁻¹ * ∑ i : Fin N,
          (((k + 1 : ℕ) : ℝ) / ((1 - ((k + 1 : ℕ) : ℝ)) * θ)) * ((P (ω i)).toReal ^ k - θ) := by
      rw [mul_left_comm, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [slope, c, div_eq_mul_inv, mul_inv]; ring
    rw [← halg]; ring

private lemma tendsto_measureReal_abs_sqrt_mul_empiricalCollisionEntropyApprox_sub_linear
    [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (r : ℕ)
    (P : PMF X) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |√(N : ℝ) * (empiricalCollisionEntropyApprox r ω - collisionEntropyApprox r P) -
          (√(N : ℝ))⁻¹ * ∑ i : Fin N, entropyApproxInfluence r P (ω i)|})
      Filter.atTop (nhds 0) := by
  let w : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ)
  let R : ℕ → (N : ℕ) → (Fin N → X) → ℝ := fun j N ω ↦
    w j * (√(N : ℝ) * (empiricalCollisionEntropy (j + 1) ω - renyiEntropy ((j + 1 : ℕ) : ℝ) P) -
      (√(N : ℝ))⁻¹ * ∑ i : Fin N,
        (((j + 1 : ℕ) : ℝ) / ((1 - ((j + 1 : ℕ) : ℝ)) * collisionProb ((j + 1 : ℕ) : ℝ) P)) *
          ((P (ω i)).toReal ^ j - collisionProb ((j + 1 : ℕ) : ℝ) P))
  refine (tendsto_measureReal_abs_finset_sum_sub_ge (Finset.Icc 1 r)
    (f := R) (a := fun _ ↦ (0 : ℝ)) (fun j hj _ hδ ↦ by
      simpa only [sub_zero] using tendsto_measureReal_abs_const_mul_ge (w j)
        (fun hδ' ↦ tendsto_measureReal_abs_sqrt_mul_empiricalCollisionEntropy_sub_linear
          (Finset.mem_Icc.mp hj).1 P hδ') hδ) hε).congr fun N ↦ by
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_const_zero, sub_zero]
    refine iff_of_eq (congrArg (fun t ↦ ε ≤ |t|) ?_)
    simp only [empiricalCollisionEntropyApprox_def, collisionEntropyApprox_eq_sum_renyiEntropy,
      entropyApproxInfluence_def]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 r), Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
    rw [← show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; rfl]
    dsimp only [R, w]; simp_rw [mul_assoc, ← Finset.mul_sum]; ring

private lemma uStatProj1_fin1_eq [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : PMF X) {ψ : X → ℝ} (hψ : ∫ x, ψ x ∂P.toMeasure = 0) :
    ProbabilityTheory.uStatMean P.toMeasure (fun y : Fin 1 → X ↦ ψ (y 0)) = 0 ∧
      ProbabilityTheory.uStatProj1 P.toMeasure (fun y : Fin 1 → X ↦ ψ (y 0)) = ψ := by
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ P.toMeasure) (0 : Fin 1)
  have hmean : ProbabilityTheory.uStatMean P.toMeasure (fun y : Fin 1 → X ↦ ψ (y 0)) = 0 := by
    rw [ProbabilityTheory.uStatMean_def]
    have hmap := integral_map hmp.measurable.aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable :
        AEStronglyMeasurable ψ ((Measure.pi fun _ : Fin 1 ↦ P.toMeasure).map fun y ↦ y 0))
    rw [hmp.map_eq, hψ] at hmap; exact hmap.symm
  refine ⟨hmean, funext fun x ↦ ?_⟩
  rw [ProbabilityTheory.uStatProj1_eq_integral_finCons, hmean, sub_zero]
  simp [integral_const, probReal_univ]

private lemma tendstoInDistribution_inv_sqrt_mul_sum_of_integral_zero [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : PMF X) {ψ : X → ℝ}
    (hψ : ∫ x, ψ x ∂P.toMeasure = 0) (v : ℝ≥0)
    (hv : (v : ℝ) = ProbabilityTheory.variance ψ P.toMeasure) :
    MeasureTheory.TendstoInDistribution
      (fun N (ω : Fin N → X) ↦ (√(N : ℝ))⁻¹ * ∑ i : Fin N, ψ (ω i)) Filter.atTop (id : ℝ → ℝ)
      (fun N ↦ Measure.pi fun _ : Fin N ↦ P.toMeasure) (ProbabilityTheory.gaussianReal 0 v) := by
  let h : (Fin 1 → X) → ℝ := fun y ↦ ψ (y 0)
  have hsym : ProbabilityTheory.IsSymmetricKernel h := ProbabilityTheory.isSymmetricKernel_iff.mpr
    fun e y ↦ by dsimp only [h, Function.comp_apply]; rw [Subsingleton.elim (e 0) 0]
  have hclt := ProbabilityTheory.tendstoInDistribution_orderedUStatistic P.toMeasure hsym
    (MemLp.of_discrete : MemLp h 2 (Measure.pi fun _ : Fin 1 ↦ P.toMeasure))
  obtain ⟨hmean, hproj⟩ := uStatProj1_fin1_eq P hψ
  have hfun : (fun N (ω : Fin N → X) ↦ (√(N : ℝ))⁻¹ * ∑ i : Fin N, ψ (ω i)) =
      (fun N (ω : Fin N → X) ↦ √(N : ℝ) *
        (ProbabilityTheory.orderedUStatistic h ω - ProbabilityTheory.uStatMean P.toMeasure h)) := by
    ext N ω
    let e : (Fin 1 ↪ Fin N) ≃ Fin N :=
      { toFun := fun f ↦ f 0, invFun := fun i ↦ ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
        left_inv := fun f ↦ Function.Embedding.ext fun j ↦ by dsimp; rw [Subsingleton.elim j 0]; rfl
        right_inv := fun _ ↦ rfl }
    have hord : ProbabilityTheory.orderedUStatistic h ω = (N : ℝ)⁻¹ * ∑ i : Fin N, ψ (ω i) := by
      rw [ProbabilityTheory.orderedUStatistic_def, smul_eq_mul, Fintype.card_congr e,
        Fintype.card_fin]
      exact congrArg _ (Fintype.sum_equiv e _ _ fun _ ↦ rfl)
    rw [hord, hmean, sub_zero, ← mul_assoc]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [eq_inv_of_mul_eq_one_left (a := √(N : ℝ) * (N : ℝ)⁻¹) (b := √(N : ℝ)) (by
        rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg N),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')])]
  have hvar : NNReal.mk ((((0 : ℕ) + 1 : ℝ) ^ 2) *
        ProbabilityTheory.variance (ProbabilityTheory.uStatProj1 P.toMeasure h) P.toMeasure)
      (mul_nonneg (sq_nonneg _) (ProbabilityTheory.variance_nonneg _ _)) = v :=
    NNReal.coe_injective (by simp [h, hproj, hv])
  simpa only [hfun, hvar] using hclt

private lemma isTight_of_linear_approx [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : PMF X) {ψ : X → ℝ} (hψ : ∫ x, ψ x ∂P.toMeasure = 0) {Y : (N : ℕ) → (Fin N → X) → ℝ}
    (hlin : ∀ {ε : ℝ}, 0 < ε → Filter.Tendsto (fun N : ℕ ↦
      (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |Y N ω - (√(N : ℝ))⁻¹ * ∑ i : Fin N, ψ (ω i)|}) Filter.atTop (nhds 0))
    {δ : ℝ} (hδ : 0 < δ) : ∃ M > 0, ∀ᶠ N in Filter.atTop,
      (Measure.pi fun _ : Fin N ↦ P.toMeasure).real {ω | M ≤ |Y N ω|} ≤ δ := by
  let V : ℝ := ProbabilityTheory.variance ψ P.toMeasure
  let R : ℝ := √(2 * V / δ) + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨R + 1, by positivity, ?_⟩
  let h : (Fin 1 → X) → ℝ := fun y ↦ ψ (y 0)
  have hmem : MemLp h 2 (Measure.pi fun _ : Fin 1 ↦ P.toMeasure) := MemLp.of_discrete
  have hproj := (uStatProj1_fin1_eq P hψ).2
  filter_upwards [eventually_ge_atTop 1, (hlin zero_lt_one).eventually (gt_mem_nhds (half_pos hδ))]
    with N hN hremN
  let μN : Measure (Fin N → X) := Measure.pi fun _ : Fin N ↦ P.toMeasure
  let L : (Fin N → X) → ℝ := fun ω ↦ (√(N : ℝ))⁻¹ * ∑ i : Fin N, ψ (ω i)
  have hL_eq : L = fun ω ↦ √(N : ℝ) * ProbabilityTheory.uStatHajekProj P.toMeasure h ω :=
    funext fun ω ↦ by rw [ProbabilityTheory.sqrt_mul_uStatHajekProj, hproj]; simp [L]
  have hL_mean : ∫ ω, L ω ∂μN = 0 := by
    rw [hL_eq, integral_const_mul,
      ProbabilityTheory.integral_uStatHajekProj_pi P.toMeasure (hmem.integrable one_le_two),
      mul_zero]
  have hL_var : ProbabilityTheory.variance L μN = V := by
    rw [hL_eq, ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_uStatHajekProj_pi P.toMeasure hN hmem, hproj,
      Real.sq_sqrt (Nat.cast_nonneg N)]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hNne]; simp [V]
  have hL_tail : μN.real {ω | R ≤ |L ω|} ≤ δ / 2 := by
    have hV : 0 ≤ V := ProbabilityTheory.variance_nonneg _ _
    have hcheb : μN.real {ω | R ≤ |L ω|} ≤ V / R ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg hV (sq_nonneg _)) (by
        simpa only [hL_mean, sub_zero, hL_var] using ProbabilityTheory.meas_ge_le_variance_div_sq
          (X := L) (μ := μN) MemLp.of_discrete hR_pos)
    have hR2 : 2 * V / δ ≤ R ^ 2 := by
      have hsq : 2 * V / δ = (√(2 * V / δ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      nlinarith [Real.sqrt_nonneg (2 * V / δ)]
    refine hcheb.trans ((div_le_iff₀ (sq_pos_of_pos hR_pos)).mpr ?_)
    have := (div_le_iff₀ hδ).mp hR2; linarith
  have hsub : {ω : Fin N → X | R + 1 ≤ |Y N ω|} ⊆
      {ω : Fin N → X | R ≤ |L ω|} ∪ {ω : Fin N → X | 1 ≤ |Y N ω - L ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have htri := abs_add_le (Y N ω - L ω) (L ω)
    rw [sub_add_cancel] at htri; linarith [hlt.1, hlt.2]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hL_tail hremN.le).trans_eq (add_halves δ))

/-- **General-$r$ asymptotic normality of the empirical collision entropy approximation**: for any
fixed $r \in \mathbb{N}$, $\sqrt{N}(\widehat{\widetilde{H}}_r - \widetilde{H}_r(P)) \Rightarrow
\mathcal{N}(0, \mathrm{Var}_P(\psi_r(X)))$. -/
theorem tendstoInDistribution_sqrt_mul_empiricalCollisionEntropyApprox_sub [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (r : ℕ) (P : PMF X) :
    MeasureTheory.TendstoInDistribution
      (fun N (ω : Fin N → X) ↦
        √(N : ℝ) * (empiricalCollisionEntropyApprox r ω - collisionEntropyApprox r P))
      Filter.atTop (id : ℝ → ℝ) (fun N ↦ Measure.pi fun _ : Fin N ↦ P.toMeasure)
      (ProbabilityTheory.gaussianReal 0 (entropyApproxAsymptoticVarNNReal r P)) :=
  MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_inv_sqrt_mul_sum_of_integral_zero P (integral_entropyApproxInfluence r P)
      (entropyApproxAsymptoticVarNNReal r P) rfl)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (fun _ hε ↦ by simpa only [Real.dist_eq] using
      tendsto_measureReal_abs_sqrt_mul_empiricalCollisionEntropyApprox_sub_linear r P hε)

/-- **$O_p(N^{-1/2})$ stochastic boundedness of the empirical entropy estimation error**. -/
theorem isTight_sqrt_mul_empiricalEntropyEstimationError [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (r : ℕ) (P : PMF X) :
    ∀ {δ : ℝ}, 0 < δ → ∃ M > 0, ∀ᶠ N in Filter.atTop,
      (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | M ≤ √(N : ℝ) * |empiricalEntropyEstimationError r P ω|} ≤ δ := fun hδ ↦ by
  obtain ⟨M, hM, hev⟩ := isTight_of_linear_approx P (integral_entropyApproxInfluence r P)
    (fun hε ↦ tendsto_measureReal_abs_sqrt_mul_empiricalCollisionEntropyApprox_sub_linear r P hε) hδ
  exact ⟨M, hM, hev.mono fun N hN ↦ by
    simpa only [empiricalEntropyEstimationError_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      using hN⟩

/-- Order-$r$ influence function for $\widehat{\widetilde{I}}_r$. -/
noncomputable def mutualInfoApproxInfluence [Fintype X] [Fintype Y] (r : ℕ) (P : PMF (X × Y))
    (z : X × Y) : ℝ :=
  entropyApproxInfluence r (P.map Prod.fst) z.1 + entropyApproxInfluence r (P.map Prod.snd) z.2 -
    entropyApproxInfluence r P z

/-- Definitional unfolding of `mutualInfoApproxInfluence`. -/
lemma mutualInfoApproxInfluence_def [Fintype X] [Fintype Y] (r : ℕ) (P : PMF (X × Y))
    (z : X × Y) :
    mutualInfoApproxInfluence r P z = entropyApproxInfluence r (P.map Prod.fst) z.1 +
      entropyApproxInfluence r (P.map Prod.snd) z.2 - entropyApproxInfluence r P z := rfl

/-- The order-$r$ mutual information influence function has zero expectation under $P$. -/
theorem integral_mutualInfoApproxInfluence [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : ℕ) (P : PMF (X × Y)) : ∫ z, mutualInfoApproxInfluence r P z ∂P.toMeasure = 0 := by
  simp only [mutualInfoApproxInfluence_def]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_entropyApproxInfluence]
  have hfst := (integral_map (μ := P.toMeasure) measurable_fst.aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable :
      AEStronglyMeasurable (entropyApproxInfluence r (P.map Prod.fst)) _)).symm
  have hsnd := (integral_map (μ := P.toMeasure) measurable_snd.aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable :
      AEStronglyMeasurable (entropyApproxInfluence r (P.map Prod.snd)) _)).symm
  rw [PMF.toMeasure_map Prod.fst P measurable_fst, integral_entropyApproxInfluence] at hfst
  rw [PMF.toMeasure_map Prod.snd P measurable_snd, integral_entropyApproxInfluence] at hsnd
  rw [hfst, hsnd]; ring

/-- Asymptotic variance $\mathrm{Var}_P(\phi_r(X, Y))$ of
$\sqrt{N}(\widehat{\widetilde{I}}_r - \widetilde{I}_r(X; Y))$. -/
noncomputable def mutualInfoApproxAsymptoticVar [Fintype X] [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] (r : ℕ) (P : PMF (X × Y)) : ℝ :=
  ProbabilityTheory.variance (mutualInfoApproxInfluence r P) P.toMeasure

/-- Definitional unfolding of `mutualInfoApproxAsymptoticVar`. -/
lemma mutualInfoApproxAsymptoticVar_def [Fintype X] [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] (r : ℕ) (P : PMF (X × Y)) :
    mutualInfoApproxAsymptoticVar r P =
      ProbabilityTheory.variance (mutualInfoApproxInfluence r P) P.toMeasure := rfl

/-- The asymptotic variance `mutualInfoApproxAsymptoticVar r P` is always nonnegative. -/
theorem mutualInfoApproxAsymptoticVar_nonneg [Fintype X] [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] (r : ℕ) (P : PMF (X × Y)) : 0 ≤ mutualInfoApproxAsymptoticVar r P :=
  ProbabilityTheory.variance_nonneg _ _

/-- Nonnegative real (`ℝ≥0`) wrapper for `mutualInfoApproxAsymptoticVar r P`. -/
noncomputable def mutualInfoApproxAsymptoticVarNNReal [Fintype X] [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] (r : ℕ) (P : PMF (X × Y)) : ℝ≥0 :=
  ⟨mutualInfoApproxAsymptoticVar r P, mutualInfoApproxAsymptoticVar_nonneg r P⟩

/-- Definitional unfolding of `mutualInfoApproxAsymptoticVarNNReal`. -/
lemma mutualInfoApproxAsymptoticVarNNReal_def [Fintype X] [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] (r : ℕ) (P : PMF (X × Y)) :
    mutualInfoApproxAsymptoticVarNNReal r P =
      ⟨mutualInfoApproxAsymptoticVar r P, mutualInfoApproxAsymptoticVar_nonneg r P⟩ := rfl

@[simp, grind =]
lemma coe_mutualInfoApproxAsymptoticVarNNReal [Fintype X] [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] (r : ℕ) (P : PMF (X × Y)) :
    (mutualInfoApproxAsymptoticVarNNReal r P : ℝ) = mutualInfoApproxAsymptoticVar r P := rfl

private lemma tendsto_measureReal_abs_sqrt_mul_empiricalCollisionMutualInfoApprox_sub_linear
    [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y]
    [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (r : ℕ) (P : PMF (X × Y))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | ε ≤ |√(N : ℝ) *
            (empiricalCollisionMutualInfoApprox r ω - collisionMutualInfoApprox r P) -
          (√(N : ℝ))⁻¹ * ∑ i : Fin N, mutualInfoApproxInfluence r P (ω i)|})
      Filter.atTop (nhds 0) := by
  have hfst : ∀ {δ : ℝ}, 0 < δ → Filter.Tendsto (fun N : ℕ ↦
      (Measure.pi fun _ : Fin N ↦ P.toMeasure).real {ω : Fin N → X × Y | δ ≤ |(√(N : ℝ) *
        (empiricalCollisionEntropyApprox r (Prod.fst ∘ ω) -
          collisionEntropyApprox r (P.map Prod.fst)) -
        (√(N : ℝ))⁻¹ * ∑ i : Fin N, entropyApproxInfluence r (P.map Prod.fst) (ω i).1) - 0|})
      Filter.atTop (nhds 0) := fun hδ ↦
    (tendsto_measureReal_abs_sqrt_mul_empiricalCollisionEntropyApprox_sub_linear r
      (P.map Prod.fst) hδ).congr fun N ↦ by
      rw [← measureReal_comp_fst_eq P (Set.toFinite _).measurableSet]
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, sub_zero]
  have hsnd : ∀ {δ : ℝ}, 0 < δ → Filter.Tendsto (fun N : ℕ ↦
      (Measure.pi fun _ : Fin N ↦ P.toMeasure).real {ω : Fin N → X × Y | δ ≤ |(√(N : ℝ) *
        (empiricalCollisionEntropyApprox r (Prod.snd ∘ ω) -
          collisionEntropyApprox r (P.map Prod.snd)) -
        (√(N : ℝ))⁻¹ * ∑ i : Fin N, entropyApproxInfluence r (P.map Prod.snd) (ω i).2) - 0|})
      Filter.atTop (nhds 0) := fun hδ ↦
    (tendsto_measureReal_abs_sqrt_mul_empiricalCollisionEntropyApprox_sub_linear r
      (P.map Prod.snd) hδ).congr fun N ↦ by
      rw [← measureReal_comp_snd_eq P (Set.toFinite _).measurableSet]
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, sub_zero]
  have hjoint : ∀ {δ : ℝ}, 0 < δ → Filter.Tendsto (fun N : ℕ ↦
      (Measure.pi fun _ : Fin N ↦ P.toMeasure).real {ω : Fin N → X × Y | δ ≤ |(√(N : ℝ) *
        (empiricalCollisionEntropyApprox r ω - collisionEntropyApprox r P) -
        (√(N : ℝ))⁻¹ * ∑ i : Fin N, entropyApproxInfluence r P (ω i)) - 0|})
      Filter.atTop (nhds 0) := fun hδ ↦ by
    simpa only [sub_zero] using
      tendsto_measureReal_abs_sqrt_mul_empiricalCollisionEntropyApprox_sub_linear r P hδ
  refine (tendsto_measureReal_abs_sub_sub_ge
    (fun hδ ↦ tendsto_measureReal_abs_add_sub_ge hfst hsnd hδ) hjoint hε).congr fun N ↦ by
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, empiricalCollisionMutualInfoApprox_eq_sub,
      collisionMutualInfoApprox_def, mutualInfoApproxInfluence_def, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, add_zero, sub_zero]
    exact iff_of_eq (congrArg (fun t ↦ ε ≤ |t|) (by ring))

/-- **General-$r$ asymptotic normality of the empirical collision mutual information
approximation**: for any fixed $r \in \mathbb{N}$,
$\sqrt{N}(\widehat{\widetilde{I}}_r - \widetilde{I}_r(X; Y)) \Rightarrow
\mathcal{N}(0, \mathrm{Var}_P(\phi_r(X, Y)))$. -/
theorem tendstoInDistribution_sqrt_mul_empiricalCollisionMutualInfoApprox_sub [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (r : ℕ) (P : PMF (X × Y)) :
    MeasureTheory.TendstoInDistribution
      (fun N (ω : Fin N → X × Y) ↦
        √(N : ℝ) * (empiricalCollisionMutualInfoApprox r ω - collisionMutualInfoApprox r P))
      Filter.atTop (id : ℝ → ℝ) (fun N ↦ Measure.pi fun _ : Fin N ↦ P.toMeasure)
      (ProbabilityTheory.gaussianReal 0 (mutualInfoApproxAsymptoticVarNNReal r P)) :=
  MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_inv_sqrt_mul_sum_of_integral_zero P
      (integral_mutualInfoApproxInfluence r P) (mutualInfoApproxAsymptoticVarNNReal r P) rfl)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (fun _ hε ↦ by simpa only [Real.dist_eq] using
      tendsto_measureReal_abs_sqrt_mul_empiricalCollisionMutualInfoApprox_sub_linear r P hε)

/-- **$O_p(N^{-1/2})$ stochastic boundedness of the empirical mutual information estimation
error**. -/
theorem isTight_sqrt_mul_empiricalMutualInfoEstimationError [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (r : ℕ) (P : PMF (X × Y)) :
    ∀ {δ : ℝ}, 0 < δ → ∃ M > 0, ∀ᶠ N in Filter.atTop,
      (Measure.pi fun _ : Fin N ↦ P.toMeasure).real
        {ω | M ≤ √(N : ℝ) * |empiricalMutualInfoEstimationError r P ω|} ≤ δ := fun hδ ↦ by
  obtain ⟨M, hM, hev⟩ := isTight_of_linear_approx P (integral_mutualInfoApproxInfluence r P)
    (fun hε ↦
      tendsto_measureReal_abs_sqrt_mul_empiricalCollisionMutualInfoApprox_sub_linear r P hε) hδ
  exact ⟨M, hM, hev.mono fun N hN ↦ by
    simpa only [empiricalMutualInfoEstimationError_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      using hN⟩

end FixedOrderAsymptoticNormality

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness on `Bool` -/

section NonDegenerateWitness

/-- Biased Bernoulli$(2/3)$ probability mass function on `Bool` with
$P(\mathrm{true}) = 2/3$ and $P(\mathrm{false}) = 1/3$. -/
noncomputable def biasedBoolPMF : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (2 / 3 : ℝ≥0∞) else (1 / 3 : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

@[simp]
private lemma biasedBoolPMF_true_toReal : (biasedBoolPMF true).toReal = 2 / 3 := by
  simp [biasedBoolPMF, PMF.ofFintype_apply]

@[simp]
private lemma biasedBoolPMF_false_toReal : (biasedBoolPMF false).toReal = 1 / 3 := by
  simp [biasedBoolPMF, PMF.ofFintype_apply]

private lemma collisionProb_two_biasedBoolPMF : collisionProb 2 biasedBoolPMF = 5 / 9 := by
  rw [collisionProb_def, Fintype.sum_bool, biasedBoolPMF_true_toReal, biasedBoolPMF_false_toReal]
  norm_num

private lemma collisionProb_three_biasedBoolPMF : collisionProb 3 biasedBoolPMF = 1 / 3 := by
  rw [collisionProb_def, Fintype.sum_bool, biasedBoolPMF_true_toReal, biasedBoolPMF_false_toReal]
  norm_num

/-- For the biased Bernoulli$(2/3)$ distribution on `Bool`, the second-order collision
asymptotic variance is $\sigma_2^2 = 8 / 81$. -/
theorem collisionAsymptoticVar_one_biasedBoolPMF :
    collisionAsymptoticVar 1 biasedBoolPMF = 8 / 81 := by
  rw [collisionAsymptoticVar_eq]
  norm_num [collisionProb_two_biasedBoolPMF, collisionProb_three_biasedBoolPMF]

/-- For the biased Bernoulli$(2/3)$ distribution on `Bool`, the second-order empirical collision
entropy asymptotic variance is $\eta_2^2 = 8 / 25$. -/
theorem entropyAsymptoticVar_one_biasedBoolPMF :
    entropyAsymptoticVar 1 biasedBoolPMF = 8 / 25 := by
  rw [entropyAsymptoticVar_def, collisionAsymptoticVar_one_biasedBoolPMF]
  norm_num [collisionProb_two_biasedBoolPMF]

/-- Non-degeneracy witness for `collisionAsymptoticVar` on `Bool`:
$0 < \sigma_2^2(\mathrm{Bernoulli}(2/3))$. -/
theorem collisionAsymptoticVar_one_biasedBoolPMF_pos :
    0 < collisionAsymptoticVar 1 biasedBoolPMF := by
  rw [collisionAsymptoticVar_one_biasedBoolPMF]; norm_num

/-- Non-degeneracy witness for `entropyAsymptoticVar` on `Bool`:
$0 < \eta_2^2(\mathrm{Bernoulli}(2/3))$. -/
theorem entropyAsymptoticVar_one_biasedBoolPMF_pos :
    0 < entropyAsymptoticVar 1 biasedBoolPMF := by
  rw [entropyAsymptoticVar_one_biasedBoolPMF]; norm_num

/-- For the biased Bernoulli$(2/3)$ distribution on `Bool`, the order-$2$ collision entropy
approximation asymptotic variance is $\mathrm{Var}_P(\psi_2(X)) = 9 / 50$. -/
theorem entropyApproxAsymptoticVar_two_biasedBoolPMF :
    entropyApproxAsymptoticVar 2 biasedBoolPMF = 9 / 50 := by
  rw [entropyApproxAsymptoticVar_def, ProbabilityTheory.variance_eq_sub MemLp.of_discrete,
    integral_entropyApproxInfluence, zero_pow two_ne_zero, sub_zero]
  simp only [Pi.pow_apply]
  rw [integral_pmf_toMeasure_fintype, Fintype.sum_bool]
  simp only [entropyApproxInfluence_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), biasedBoolPMF_true_toReal,
    biasedBoolPMF_false_toReal]
  norm_num [collisionProb_two_biasedBoolPMF, collisionProb_three_biasedBoolPMF]

/-- Non-degeneracy witness for `entropyApproxAsymptoticVar 2` on `Bool`:
$0 < \mathrm{Var}_P(\psi_2(X))$ for $P = \mathrm{Bernoulli}(2/3)$. -/
theorem entropyApproxAsymptoticVar_two_biasedBoolPMF_pos :
    0 < entropyApproxAsymptoticVar 2 biasedBoolPMF := by
  rw [entropyApproxAsymptoticVar_two_biasedBoolPMF]; norm_num

end NonDegenerateWitness

end Papers.arxiv_2606_01218
