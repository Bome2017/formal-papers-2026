module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, and
   Henrique M. Oliveira, "Evolutionary Entropy Shapes Reproductive Lifespan in Age-Structured
   Populations", arXiv:2606.22001 (v1), https://arxiv.org/abs/2606.22001. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2606_22001.OpenGroupModel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Scale Invariance of Evolutionary Entropy and Distributional Similarity Metrics

This module formalizes Section 2.4 and the mathematical metrics of Section 5 of Buescu, Elaydi,
and Oliveira (`arXiv:2606.22001v1`): degree-zero homogeneity of normalized reproductive
distributions, generation time, and evolutionary entropy under positive rescaling of survivorship
and fertility (in both finite and open-group / infinite-horizon models), together with the
overlap and Bhattacharyya similarity coefficients and mean reproductive age.

## Main declarations

* `Papers.arxiv_2606_22001.normalizedReprodMass`, `Papers.arxiv_2606_22001.normalizedGenTime`,
  `Papers.arxiv_2606_22001.normalizedEvolEntropy`, `Papers.arxiv_2606_22001.tsumGenTime`,
  `Papers.arxiv_2606_22001.tsumShannonEntropy`, `Papers.arxiv_2606_22001.tsumEvolEntropy`,
  `Papers.arxiv_2606_22001.tsumNormalizedReprodMass`,
  `Papers.arxiv_2606_22001.tsumNormalizedGenTime`,
  `Papers.arxiv_2606_22001.tsumNormalizedEvolEntropy`: finite- and infinite-horizon normalized
  reproductive distributions and associated generation time and evolutionary entropy.
* `Papers.arxiv_2606_22001.normalizedReprodMass_smul_left`,
  `Papers.arxiv_2606_22001.normalizedGenTime_smul_left`,
  `Papers.arxiv_2606_22001.normalizedEvolEntropy_smul_left`,
  `Papers.arxiv_2606_22001.normalizedEvolEntropy_smul_left_eq_evolEntropy_of_eulerLotka`,
  `Papers.arxiv_2606_22001.intervalGenTime_smul`,
  `Papers.arxiv_2606_22001.intervalEvolEntropy_smul`,
  `Papers.arxiv_2606_22001.openGenTime_smul`,
  `Papers.arxiv_2606_22001.openEvolEntropy_smul`,
  `Papers.arxiv_2606_22001.normalizedGenTime_smul_both`,
  `Papers.arxiv_2606_22001.normalizedEvolEntropy_smul_both`,
  `Papers.arxiv_2606_22001.tsumNormalizedReprodMass_smul_left`,
  `Papers.arxiv_2606_22001.tsumNormalizedEvolEntropy_smul_left_eq_tsumEvolEntropy_of_eulerLotka`,
  `Papers.arxiv_2606_22001.tsumNormalizedGenTime_smul_both`,
  `Papers.arxiv_2606_22001.tsumNormalizedEvolEntropy_smul_both`: degree-zero homogeneity under
  positive rescaling of survivorship and fertility in finite, open-group, and infinite-horizon
  models.
* `Papers.arxiv_2606_22001.overlapCoeff`, `Papers.arxiv_2606_22001.bhattacharyyaCoeff`,
  `Papers.arxiv_2606_22001.overlapCoeff_le_bhattacharyyaCoeff`,
  `Papers.arxiv_2606_22001.bhattacharyyaCoeff_le_one`,
  `Papers.arxiv_2606_22001.meanReprodAge`: distributional similarity measures and life-history
  midpoint age.

## Source correspondence

* Section 2.4 (Definition 2.3, Theorem 2.4 `\label{thm_scale_invariance}`, and Remark 2.5):
  `normalizedReprodMass` through `normalizedEvolEntropy_smul_both` (finite, open-group, and
  infinite-horizon regimes).
* Section 5: `overlapCoeff` through `meanReprodAge_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22001

open scoped BigOperators

noncomputable section

/-! ### Section 2.4: Homogeneity and reproductive structure -/

/-- The normalized reproductive mass
$\widetilde{p}_j = \ell_j m_j / \sum_{k=1}^\omega \ell_k m_k$ associated with an arbitrary
survivorship sequence $\ell$ and fertility schedule $m$. -/
def normalizedReprodMass (ω : ℕ) (ell m : ℕ → ℝ) (j : ℕ) : ℝ :=
  (ell j * m j) / (∑ k ∈ Finset.Icc 1 ω, ell k * m k)

theorem normalizedReprodMass_def (ω : ℕ) (ell m : ℕ → ℝ) (j : ℕ) :
    normalizedReprodMass ω ell m j = (ell j * m j) / (∑ k ∈ Finset.Icc 1 ω, ell k * m k) := by rfl

/-- Generation time associated with the normalized reproductive distribution
`normalizedReprodMass ω ell m`. -/
def normalizedGenTime (ω : ℕ) (ell m : ℕ → ℝ) : ℝ := genTime ω (normalizedReprodMass ω ell m)

theorem normalizedGenTime_def (ω : ℕ) (ell m : ℕ → ℝ) :
    normalizedGenTime ω ell m = genTime ω (normalizedReprodMass ω ell m) := by rfl

/-- Evolutionary entropy associated with the normalized reproductive distribution
`normalizedReprodMass ω ell m`. -/
def normalizedEvolEntropy (ω : ℕ) (ell m : ℕ → ℝ) : ℝ :=
  evolEntropy ω (normalizedReprodMass ω ell m)

theorem normalizedEvolEntropy_def (ω : ℕ) (ell m : ℕ → ℝ) :
    normalizedEvolEntropy ω ell m = evolEntropy ω (normalizedReprodMass ω ell m) := by rfl

/-- Scale invariance of the normalized reproductive distribution under uniform positive rescaling
$\widetilde{\ell}_j = c \ell_j$ ($c > 0$) of the survivorship sequence. -/
theorem normalizedReprodMass_smul_left (ω : ℕ) (ell m : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    normalizedReprodMass ω (fun j ↦ c * ell j) m = normalizedReprodMass ω ell m := by
  ext j
  unfold normalizedReprodMass
  have hsum : (∑ k ∈ Finset.Icc 1 ω, c * ell k * m k) =
      c * ∑ k ∈ Finset.Icc 1 ω, ell k * m k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, mul_assoc, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- When $\ell$ satisfies the Euler--Lotka normalization $\sum_{k=1}^\omega \ell_k m_k = 1$,
the normalized reproductive masses of any positively rescaled sequence
$\widetilde{\ell}_j = c \ell_j$ ($c > 0$) coincide with the original reproductive masses
$p_j = \ell_j m_j$. -/
theorem normalizedReprodMass_eq_reprodMass_of_eulerLotka (ω : ℕ) (ell m : ℕ → ℝ)
    (hEL : ∑ k ∈ Finset.Icc 1 ω, ell k * m k = 1) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    normalizedReprodMass ω (fun k ↦ c * ell k) m j = reprodMass ell m j := by
  rw [congrFun (normalizedReprodMass_smul_left ω ell m hc) j, normalizedReprodMass_def, hEL,
    div_one, reprodMass_def]

/-- Degree-zero homogeneity of normalized generation time under positive rescaling
$\widetilde{\ell}_j = c \ell_j$ ($c > 0$) of the survivorship sequence. -/
theorem normalizedGenTime_smul_left (ω : ℕ) (ell m : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    normalizedGenTime ω (fun j ↦ c * ell j) m = normalizedGenTime ω ell m := by
  simp [normalizedGenTime_def, normalizedReprodMass_smul_left ω ell m hc]

/-- Degree-zero homogeneity of evolutionary entropy under positive rescaling
$\widetilde{\ell}_j = c \ell_j$ ($c > 0$) of the survivorship sequence. -/
theorem normalizedEvolEntropy_smul_left (ω : ℕ) (ell m : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    normalizedEvolEntropy ω (fun j ↦ c * ell j) m = normalizedEvolEntropy ω ell m := by
  simp [normalizedEvolEntropy_def, normalizedReprodMass_smul_left ω ell m hc]

/-- When $\ell$ satisfies the Euler--Lotka normalization $\sum_{k=1}^\omega \ell_k m_k = 1$, the
evolutionary entropy of the normalized reproductive distribution associated with
$\widetilde{\ell}_j = c \ell_j$ ($c > 0$) equals the evolutionary entropy of $p_j = \ell_j m_j$. -/
theorem normalizedEvolEntropy_smul_left_eq_evolEntropy_of_eulerLotka (ω : ℕ) (ell m : ℕ → ℝ)
    (hEL : ∑ k ∈ Finset.Icc 1 ω, ell k * m k = 1) {c : ℝ} (hc : 0 < c) :
    evolEntropy ω (normalizedReprodMass ω (fun j ↦ c * ell j) m) =
      evolEntropy ω (reprodMass ell m) := by
  congr 1; ext j; exact normalizedReprodMass_eq_reprodMass_of_eulerLotka ω ell m hEL hc j

/-- Degree-zero homogeneity of `intervalGenTime` under positive rescaling
$\widetilde{\ell}_j = c \ell_j$ ($c > 0$). -/
theorem intervalGenTime_smul (ell : ℕ → ℝ) (A D : ℕ) {c : ℝ} (hc : 0 < c) :
    intervalGenTime (fun j ↦ c * ell j) A D = intervalGenTime ell A D := by
  rw [intervalGenTime_def, intervalGenTime_def, firstMoment_def, firstMoment_def,
    survMass_def, survMass_def]
  have hM : (∑ j ∈ Finset.Icc A D, (j : ℝ) * (c * ell j)) =
      c * ∑ j ∈ Finset.Icc A D, (j : ℝ) * ell j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hM, ← Finset.mul_sum, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- Degree-zero homogeneity of the closed-form constant-fertility evolutionary entropy functional
`intervalEvolEntropy` under positive rescaling $\widetilde{\ell}_j = c \ell_j$ ($c > 0$) of a
nonnegative survivorship sequence on $[A, D]$. -/
theorem intervalEvolEntropy_smul (ell : ℕ → ℝ) (A D : ℕ) {c : ℝ} (hc : 0 < c)
    (hnonneg : ∀ j ∈ Finset.Icc A D, 0 ≤ ell j) :
    intervalEvolEntropy (fun j ↦ c * ell j) A D = intervalEvolEntropy ell A D := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hS_nonneg : 0 ≤ survMass ell A D := by
    rw [survMass_def]; exact Finset.sum_nonneg hnonneg
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hsum0 : ∑ j ∈ Finset.Icc A D, ell j = 0 := by rw [← survMass_def, ← hS0]
    have hall0 : ∀ j ∈ Finset.Icc A D, ell j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
    have hM0 : firstMoment ell A D = 0 := by
      rw [firstMoment_def]; exact Finset.sum_eq_zero fun j hj ↦ by simp [hall0 j hj]
    have hMc0 : firstMoment (fun j ↦ c * ell j) A D = 0 := by
      rw [firstMoment_def]; exact Finset.sum_eq_zero fun j hj ↦ by simp [hall0 j hj]
    rw [intervalEvolEntropy_def, intervalEvolEntropy_def, hM0, hMc0, div_zero, div_zero]
  · have hS_smul : survMass (fun j ↦ c * ell j) A D = c * survMass ell A D := by
      rw [survMass_def, survMass_def, Finset.mul_sum]
    have hM_smul : firstMoment (fun j ↦ c * ell j) A D = c * firstMoment ell A D := by
      rw [firstMoment_def, firstMoment_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hC_smul : logDispersion (fun j ↦ c * ell j) A D =
        -(c * survMass ell A D * Real.log c) + c * logDispersion ell A D := by
      rw [logDispersion_def, logDispersion_def, survMass_def]
      have hterm : ∀ j ∈ Finset.Icc A D, c * ell j * Real.log (c * ell j) =
          c * ell j * Real.log c + c * (ell j * Real.log (ell j)) := by
        intro j _
        by_cases hj0 : ell j = 0
        · simp [hj0]
        · rw [Real.log_mul hc_ne hj0]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [intervalEvolEntropy_def, intervalEvolEntropy_def, hS_smul, hM_smul, hC_smul,
      Real.log_mul hc_ne (ne_of_gt hS_pos)]
    have hnum : c * survMass ell A D * (Real.log c + Real.log (survMass ell A D)) +
        (-(c * survMass ell A D * Real.log c) + c * logDispersion ell A D) =
        c * (survMass ell A D * Real.log (survMass ell A D) + logDispersion ell A D) := by ring
    rw [hnum, mul_div_mul_left _ _ hc_ne]

/-- Degree-zero homogeneity of `openGenTime` under positive rescaling
$\widetilde{\ell}_j = c \ell_j$ ($c > 0$). -/
theorem openGenTime_smul (ell : ℕ → ℝ) (A ω : ℕ) (q : ℝ) {c : ℝ} (hc : 0 < c) :
    openGenTime (fun j ↦ c * ell j) A ω q = openGenTime ell A ω q := by
  have hS : openSurvMass (fun j ↦ c * ell j) A ω q = c * openSurvMass ell A ω q := by
    rw [openSurvMass_def, openSurvMass_def, ← Finset.mul_sum]; ring
  have hM : openFirstMoment (fun j ↦ c * ell j) A ω q = c * openFirstMoment ell A ω q := by
    rw [openFirstMoment_def, openFirstMoment_def]
    have hsum : (∑ j ∈ Finset.Ico A ω, (j : ℝ) * (c * ell j)) =
        c * ∑ j ∈ Finset.Ico A ω, (j : ℝ) * ell j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring
  rw [openGenTime_def, openGenTime_def, hM, hS, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- Degree-zero homogeneity of `openEvolEntropy` under positive rescaling
$\widetilde{\ell}_j = c \ell_j$ ($c > 0$) with $q < 1$ and $S_\infty > 0$. -/
theorem openEvolEntropy_smul (ell : ℕ → ℝ) (A ω : ℕ) {q c : ℝ} (hc : 0 < c)
    (hq1 : q < 1) (hS_pos : 0 < openSurvMass ell A ω q) :
    openEvolEntropy (fun j ↦ c * ell j) A ω q = openEvolEntropy ell A ω q := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have h1q : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hS : openSurvMass (fun j ↦ c * ell j) A ω q = c * openSurvMass ell A ω q := by
    rw [openSurvMass_def, openSurvMass_def, ← Finset.mul_sum]; ring
  have hM : openFirstMoment (fun j ↦ c * ell j) A ω q = c * openFirstMoment ell A ω q := by
    rw [openFirstMoment_def, openFirstMoment_def]
    have hsum : (∑ j ∈ Finset.Ico A ω, (j : ℝ) * (c * ell j)) =
        c * ∑ j ∈ Finset.Ico A ω, (j : ℝ) * ell j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring
  have hC : openLogDispersion (fun j ↦ c * ell j) A ω q =
      -(c * openSurvMass ell A ω q * Real.log c) + c * openLogDispersion ell A ω q := by
    rw [openLogDispersion_def, openLogDispersion_def, openSurvMass_def]
    have hterm : ∀ j ∈ Finset.Ico A ω, c * ell j * Real.log (c * ell j) =
        c * ell j * Real.log c + c * (ell j * Real.log (ell j)) := by
      intro j _
      by_cases hj0 : ell j = 0
      · simp [hj0]
      · rw [Real.log_mul hc_ne hj0]; ring
    have htail : c * ell ω * Real.log (c * ell ω) =
        c * ell ω * Real.log c + c * (ell ω * Real.log (ell ω)) := by
      by_cases hw0 : ell ω = 0
      · simp [hw0]
      · rw [Real.log_mul hc_ne hw0]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, htail]
    field_simp [h1q]; ring
  rw [openEvolEntropy_def, openEvolEntropy_def, hS, hM, hC,
    Real.log_mul hc_ne (ne_of_gt hS_pos)]
  have hnum : c * openSurvMass ell A ω q * (Real.log c + Real.log (openSurvMass ell A ω q)) +
      (-(c * openSurvMass ell A ω q * Real.log c) + c * openLogDispersion ell A ω q) =
      c * (openSurvMass ell A ω q * Real.log (openSurvMass ell A ω q) +
        openLogDispersion ell A ω q) := by ring
  rw [hnum, mul_div_mul_left _ _ hc_ne]

/-- Infinite-horizon generation time $T = \sum_{j=1}^\infty j p_j$ of a reproductive distribution
$p$ across 1-indexed age classes $j = 1, 2, \dots$. -/
def tsumGenTime (p : ℕ → ℝ) : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * p (k + 1)

theorem tsumGenTime_def (p : ℕ → ℝ) :
    tsumGenTime p = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * p (k + 1) := by rfl

/-- Infinite-horizon Shannon entropy $\Psi = -\sum_{j=1}^\infty p_j \log p_j$ of a reproductive
distribution $p$ across 1-indexed age classes $j = 1, 2, \dots$. -/
def tsumShannonEntropy (p : ℕ → ℝ) : ℝ := -∑' k : ℕ, p (k + 1) * Real.log (p (k + 1))

theorem tsumShannonEntropy_def (p : ℕ → ℝ) :
    tsumShannonEntropy p = -∑' k : ℕ, p (k + 1) * Real.log (p (k + 1)) := by rfl

/-- Infinite-horizon evolutionary entropy $H = \Psi / T$ of a reproductive distribution $p$ across
1-indexed age classes $j = 1, 2, \dots$. -/
def tsumEvolEntropy (p : ℕ → ℝ) : ℝ := tsumShannonEntropy p / tsumGenTime p

theorem tsumEvolEntropy_def (p : ℕ → ℝ) :
    tsumEvolEntropy p = tsumShannonEntropy p / tsumGenTime p := by rfl

/-- The 1-indexed infinite-horizon normalized reproductive mass
$\widetilde{p}_j = \ell_j m_j / \sum_{k=1}^\infty \ell_k m_k$. -/
def tsumNormalizedReprodMass (ell m : ℕ → ℝ) (j : ℕ) : ℝ :=
  (ell j * m j) / (∑' k : ℕ, ell (k + 1) * m (k + 1))

theorem tsumNormalizedReprodMass_def (ell m : ℕ → ℝ) (j : ℕ) :
    tsumNormalizedReprodMass ell m j =
      (ell j * m j) / (∑' k : ℕ, ell (k + 1) * m (k + 1)) := by rfl

/-- Infinite-horizon generation time associated with `tsumNormalizedReprodMass ell m`. -/
def tsumNormalizedGenTime (ell m : ℕ → ℝ) : ℝ :=
  tsumGenTime (tsumNormalizedReprodMass ell m)

theorem tsumNormalizedGenTime_def (ell m : ℕ → ℝ) :
    tsumNormalizedGenTime ell m = tsumGenTime (tsumNormalizedReprodMass ell m) := by rfl

/-- Infinite-horizon evolutionary entropy associated with `tsumNormalizedReprodMass ell m`. -/
def tsumNormalizedEvolEntropy (ell m : ℕ → ℝ) : ℝ :=
  tsumEvolEntropy (tsumNormalizedReprodMass ell m)

theorem tsumNormalizedEvolEntropy_def (ell m : ℕ → ℝ) :
    tsumNormalizedEvolEntropy ell m = tsumEvolEntropy (tsumNormalizedReprodMass ell m) := by rfl

/-- Scale invariance of the infinite-horizon normalized reproductive distribution under positive
rescaling $\widetilde{\ell}_j = c \ell_j$ ($c > 0$) of the survivorship sequence. -/
theorem tsumNormalizedReprodMass_smul_left (ell m : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    tsumNormalizedReprodMass (fun j ↦ c * ell j) m = tsumNormalizedReprodMass ell m := by
  ext j; unfold tsumNormalizedReprodMass
  have hcongr : (fun k : ℕ ↦ c * ell (k + 1) * m (k + 1)) =
      fun k : ℕ ↦ c * (ell (k + 1) * m (k + 1)) := by ext k; ring
  rw [hcongr, tsum_mul_left, mul_assoc, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- When $\ell$ satisfies the infinite-horizon Euler--Lotka normalization
$\sum_{k=1}^\infty \ell_k m_k = 1$, the normalized reproductive masses of any positively rescaled
sequence $\widetilde{\ell}_j = c \ell_j$ ($c > 0$) coincide with $p_j = \ell_j m_j$. -/
theorem tsumNormalizedReprodMass_eq_reprodMass_of_eulerLotka (ell m : ℕ → ℝ)
    (hEL : (∑' k : ℕ, ell (k + 1) * m (k + 1)) = 1) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    tsumNormalizedReprodMass (fun k ↦ c * ell k) m j = reprodMass ell m j := by
  rw [congrFun (tsumNormalizedReprodMass_smul_left ell m hc) j, tsumNormalizedReprodMass_def, hEL,
    div_one, reprodMass_def]

/-- Degree-zero homogeneity of infinite-horizon generation time under positive rescaling
$\widetilde{\ell}_j = c \ell_j$ ($c > 0$). -/
theorem tsumNormalizedGenTime_smul_left (ell m : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    tsumNormalizedGenTime (fun j ↦ c * ell j) m = tsumNormalizedGenTime ell m := by
  simp [tsumNormalizedGenTime_def, tsumNormalizedReprodMass_smul_left ell m hc]

/-- Degree-zero homogeneity of infinite-horizon evolutionary entropy under positive rescaling
$\widetilde{\ell}_j = c \ell_j$ ($c > 0$). -/
theorem tsumNormalizedEvolEntropy_smul_left (ell m : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    tsumNormalizedEvolEntropy (fun j ↦ c * ell j) m = tsumNormalizedEvolEntropy ell m := by
  simp [tsumNormalizedEvolEntropy_def, tsumNormalizedReprodMass_smul_left ell m hc]

/-- Infinite-horizon Theorem 2.4: when
$\sum_{k=1}^\infty \ell_k m_k = 1$, the evolutionary entropy of the normalized reproductive
distribution associated with $\widetilde{\ell}_j = c \ell_j$ ($c > 0$) equals
`tsumEvolEntropy (reprodMass ell m)`. -/
theorem tsumNormalizedEvolEntropy_smul_left_eq_tsumEvolEntropy_of_eulerLotka (ell m : ℕ → ℝ)
    (hEL : (∑' k : ℕ, ell (k + 1) * m (k + 1)) = 1) {c : ℝ} (hc : 0 < c) :
    tsumEvolEntropy (tsumNormalizedReprodMass (fun j ↦ c * ell j) m) =
      tsumEvolEntropy (reprodMass ell m) := by
  congr 1; ext j; exact tsumNormalizedReprodMass_eq_reprodMass_of_eulerLotka ell m hEL hc j

/-- Joint degree-zero homogeneity of the infinite-horizon normalized reproductive distribution
under independent positive rescalings of survivorship and fertility. -/
theorem tsumNormalizedReprodMass_smul_both (ell m : ℕ → ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    tsumNormalizedReprodMass (fun j ↦ c * ell j) (fun j ↦ a * m j) =
      tsumNormalizedReprodMass ell m := by
  ext j; unfold tsumNormalizedReprodMass
  have hcongr : (fun k : ℕ ↦ c * ell (k + 1) * (a * m (k + 1))) =
      fun k : ℕ ↦ (c * a) * (ell (k + 1) * m (k + 1)) := by
    ext k; ring
  have hterm : c * ell j * (a * m j) = (c * a) * (ell j * m j) := by ring
  rw [hcongr, hterm, tsum_mul_left, mul_div_mul_left _ _ (ne_of_gt (mul_pos hc ha))]

/-- Joint degree-zero homogeneity of infinite-horizon generation time
$T(a \mathcal{M}, c \mathcal{L}) = T(\mathcal{M}, \mathcal{L})$ for $a, c > 0$. -/
theorem tsumNormalizedGenTime_smul_both (ell m : ℕ → ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    tsumNormalizedGenTime (fun j ↦ c * ell j) (fun j ↦ a * m j) =
      tsumNormalizedGenTime ell m := by
  simp [tsumNormalizedGenTime_def, tsumNormalizedReprodMass_smul_both ell m ha hc]

/-- Joint degree-zero homogeneity of infinite-horizon evolutionary entropy
$H(a \mathcal{M}, c \mathcal{L}) = H(\mathcal{M}, \mathcal{L})$ for $a, c > 0$. -/
theorem tsumNormalizedEvolEntropy_smul_both (ell m : ℕ → ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    tsumNormalizedEvolEntropy (fun j ↦ c * ell j) (fun j ↦ a * m j) =
      tsumNormalizedEvolEntropy ell m := by
  simp [tsumNormalizedEvolEntropy_def, tsumNormalizedReprodMass_smul_both ell m ha hc]

/-- Joint degree-zero homogeneity of the normalized reproductive distribution under independent
positive rescalings $\widetilde{\ell}_j = c \ell_j$ ($c > 0$) and $\widetilde{m}_j = a m_j$
($a > 0$) of survivorship and fertility. -/
theorem normalizedReprodMass_smul_both (ω : ℕ) (ell m : ℕ → ℝ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    normalizedReprodMass ω (fun j ↦ c * ell j) (fun j ↦ a * m j) =
      normalizedReprodMass ω ell m := by
  ext j; unfold normalizedReprodMass
  have hsum : (∑ k ∈ Finset.Icc 1 ω, c * ell k * (a * m k)) =
      (c * a) * ∑ k ∈ Finset.Icc 1 ω, ell k * m k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm : c * ell j * (a * m j) = (c * a) * (ell j * m j) := by ring
  rw [hsum, hterm, mul_div_mul_left _ _ (ne_of_gt (mul_pos hc ha))]

/-- Joint degree-zero homogeneity of normalized generation time $T(a \mathcal{M}, c \mathcal{L}) =
T(\mathcal{M}, \mathcal{L})$ for $a, c > 0$. -/
theorem normalizedGenTime_smul_both (ω : ℕ) (ell m : ℕ → ℝ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    normalizedGenTime ω (fun j ↦ c * ell j) (fun j ↦ a * m j) =
      normalizedGenTime ω ell m := by
  simp [normalizedGenTime_def, normalizedReprodMass_smul_both ω ell m ha hc]

/-- Joint degree-zero homogeneity of evolutionary entropy $H(a \mathcal{M}, c \mathcal{L}) =
H(\mathcal{M}, \mathcal{L})$ for $a, c > 0$. -/
theorem normalizedEvolEntropy_smul_both (ω : ℕ) (ell m : ℕ → ℝ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    normalizedEvolEntropy ω (fun j ↦ c * ell j) (fun j ↦ a * m j) =
      normalizedEvolEntropy ω ell m := by
  simp [normalizedEvolEntropy_def, normalizedReprodMass_smul_both ω ell m ha hc]

/-! ### Section 5: Distributional similarity and life-history summaries -/

/-- The overlap coefficient $O(p, q) = \sum_{j \in s} \min(p_j, q_j)$ measuring the shared
proportion of reproductive contribution between two distributions $p$ and $q$ on $s$. -/
def overlapCoeff {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ := ∑ j ∈ s, min (p j) (q j)

theorem overlapCoeff_def {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    overlapCoeff s p q = ∑ j ∈ s, min (p j) (q j) := by rfl

/-- The Bhattacharyya coefficient $BC(p, q) = \sum_{j \in s} \sqrt{p_j q_j}$ measuring overall
distributional similarity between two distributions $p$ and $q$ on $s$. -/
def bhattacharyyaCoeff {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ j ∈ s, Real.sqrt (p j * q j)

theorem bhattacharyyaCoeff_def {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    bhattacharyyaCoeff s p q = ∑ j ∈ s, Real.sqrt (p j * q j) := by rfl

/-- Symmetry of the overlap coefficient: $O(p, q) = O(q, p)$. -/
theorem overlapCoeff_comm {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    overlapCoeff s p q = overlapCoeff s q p := by
  unfold overlapCoeff; exact Finset.sum_congr rfl fun j _ ↦ min_comm (p j) (q j)

/-- Symmetry of the Bhattacharyya coefficient: $BC(p, q) = BC(q, p)$. -/
theorem bhattacharyyaCoeff_comm {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    bhattacharyyaCoeff s p q = bhattacharyyaCoeff s q p := by
  unfold bhattacharyyaCoeff; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

/-- Nonnegativity of the overlap coefficient for nonnegative distributions. -/
theorem overlapCoeff_nonneg {ι : Type*} {s : Finset ι} {p q : ι → ℝ}
    (hp : ∀ j ∈ s, 0 ≤ p j) (hq : ∀ j ∈ s, 0 ≤ q j) : 0 ≤ overlapCoeff s p q :=
  Finset.sum_nonneg fun j hj ↦ le_min (hp j hj) (hq j hj)

/-- Nonnegativity of the Bhattacharyya coefficient. -/
theorem bhattacharyyaCoeff_nonneg {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    0 ≤ bhattacharyyaCoeff s p q :=
  Finset.sum_nonneg fun j _ ↦ Real.sqrt_nonneg (p j * q j)

@[simp, grind =]
theorem overlapCoeff_self {ι : Type*} (s : Finset ι) (p : ι → ℝ) :
    overlapCoeff s p p = ∑ j ∈ s, p j := by simp [overlapCoeff]

/-- The self-overlap $O(p, p)$ of a probability distribution $p$ equals $1$. -/
theorem overlapCoeff_self_eq_one {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp_sum : ∑ j ∈ s, p j = 1) : overlapCoeff s p p = 1 := by
  rw [overlapCoeff_self, hp_sum]

/-- The self-Bhattacharyya coefficient $BC(p, p)$ of a nonnegative distribution $p$ equals its
total mass $\sum_{j \in s} p_j$. -/
theorem bhattacharyyaCoeff_self {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ j ∈ s, 0 ≤ p j) : bhattacharyyaCoeff s p p = ∑ j ∈ s, p j := by
  unfold bhattacharyyaCoeff; exact Finset.sum_congr rfl fun j hj ↦ Real.sqrt_mul_self (hp j hj)

/-- The self-Bhattacharyya coefficient $BC(p, p)$ of a probability distribution $p$ equals $1$. -/
theorem bhattacharyyaCoeff_self_eq_one {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ j ∈ s, 0 ≤ p j) (hp_sum : ∑ j ∈ s, p j = 1) : bhattacharyyaCoeff s p p = 1 := by
  rw [bhattacharyyaCoeff_self hp, hp_sum]

/-- The overlap coefficient is bounded above by the Bhattacharyya coefficient:
$O(p, q) \le BC(p, q)$ for all nonnegative distributions $p, q$ on $s$. -/
theorem overlapCoeff_le_bhattacharyyaCoeff {ι : Type*} {s : Finset ι} {p q : ι → ℝ}
    (hp : ∀ j ∈ s, 0 ≤ p j) (hq : ∀ j ∈ s, 0 ≤ q j) :
    overlapCoeff s p q ≤ bhattacharyyaCoeff s p q := by
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hmin_nonneg : 0 ≤ min (p j) (q j) := le_min (hp j hj) (hq j hj)
  have hmul : min (p j) (q j) * min (p j) (q j) ≤ p j * q j :=
    mul_le_mul (min_le_left (p j) (q j)) (min_le_right (p j) (q j)) hmin_nonneg (hp j hj)
  calc
    min (p j) (q j) = Real.sqrt (min (p j) (q j) * min (p j) (q j)) :=
      (Real.sqrt_mul_self hmin_nonneg).symm
    _ ≤ Real.sqrt (p j * q j) := Real.sqrt_le_sqrt hmul

/-- The Bhattacharyya coefficient between two probability distributions $p, q$ on $s$ satisfies
$BC(p, q) \le 1$. -/
theorem bhattacharyyaCoeff_le_one {ι : Type*} {s : Finset ι} {p q : ι → ℝ}
    (hp : ∀ j ∈ s, 0 ≤ p j) (hq : ∀ j ∈ s, 0 ≤ q j)
    (hp_sum : ∑ j ∈ s, p j = 1) (hq_sum : ∑ j ∈ s, q j = 1) :
    bhattacharyyaCoeff s p q ≤ 1 := by
  have hamgm : ∀ j ∈ s, Real.sqrt (p j * q j) ≤ (p j + q j) / 2 := by
    intro j hj
    have hsum_nonneg : 0 ≤ (p j + q j) / 2 := by linarith [hp j hj, hq j hj]
    rw [← Real.sqrt_sq hsum_nonneg]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p j - q j)])
  calc
    bhattacharyyaCoeff s p q ≤ ∑ j ∈ s, (p j + q j) / 2 := Finset.sum_le_sum hamgm
    _ = ((∑ j ∈ s, p j) + ∑ j ∈ s, q j) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 1 := by rw [hp_sum, hq_sum]; norm_num

/-- The overlap coefficient between a distribution $p$ with total mass $1$ and any distribution $q$
satisfies $O(p, q) \le 1$. -/
theorem overlapCoeff_le_one {ι : Type*} {s : Finset ι} {p q : ι → ℝ}
    (hp_sum : ∑ j ∈ s, p j = 1) : overlapCoeff s p q ≤ 1 := by
  calc
    overlapCoeff s p q ≤ ∑ j ∈ s, p j := Finset.sum_le_sum fun j _ ↦ min_le_left (p j) (q j)
    _ = 1 := hp_sum

/-- The observed mean reproductive age $(\mathrm{AgeFirst} + \mathrm{AgeLast}) / 2$ defined as the
midpoint between the ages at first and last reproduction. -/
def meanReprodAge (ageFirst ageLast : ℝ) : ℝ := (ageFirst + ageLast) / 2

@[simp, grind =]
theorem meanReprodAge_def (ageFirst ageLast : ℝ) :
    meanReprodAge ageFirst ageLast = (ageFirst + ageLast) / 2 := by rfl

/-- Symmetry of `meanReprodAge`. -/
theorem meanReprodAge_comm (ageFirst ageLast : ℝ) :
    meanReprodAge ageFirst ageLast = meanReprodAge ageLast ageFirst := by
  unfold meanReprodAge; ring

@[grind =]
theorem meanReprodAge_self (a : ℝ) : meanReprodAge a a = a := by
  unfold meanReprodAge; ring

end

end Papers.arxiv_2606_22001
