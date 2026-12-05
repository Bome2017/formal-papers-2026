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
public import Papers.arxiv_2606_22001.ExponentialSurvivorship
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Asymptotic Entropy Collapse and First-Moment Regimes

This module formalizes Section 4.1 of Buescu, Elaydi, and Oliveira (`arXiv:2606.22001v1`):
the discrete maximum-entropy upper bound on $\mathbb{N}_0$ with prescribed positive mean and its
characterization of equality by the geometric distribution, the equivalence $T_D \to \infty \iff
M_D \to \infty$ as $D \to \infty$ and resulting asymptotic collapse $H(D) \to 0$ of evolutionary
entropy, existence of a finite global entropy-maximizing reproductive endpoint $D^\ast > A$ in the
divergent first-moment regime, and the dichotomy between divergent and convergent first-moment
regimes.

## Main declarations

* `Papers.arxiv_2606_22001.maxMeanEntropyBound`, `Papers.arxiv_2606_22001.maxEntropyGeomDist`,
  `Papers.arxiv_2606_22001.summable_mul_log_of_summable_mean`,
  `Papers.arxiv_2606_22001.sum_shannon_le_maxMeanEntropyBound`,
  `Papers.arxiv_2606_22001.tsum_shannon_le_maxMeanEntropyBound`,
  `Papers.arxiv_2606_22001.tsum_shannon_eq_maxMeanEntropyBound_iff`,
  `Papers.arxiv_2606_22001.intervalShannonEntropy_le_maxMeanEntropyBound`: automatic
  summability of Shannon terms from finite mean, discrete Shannon entropy upper bound
  $(\mu + 1) \log(\mu + 1) - \mu \log \mu$ for mean $\mu > 0$, and equality characterization by
  the geometric distribution.
* `Papers.arxiv_2606_22001.tendsto_intervalGenTime_atTop_iff_firstMoment`,
  `Papers.arxiv_2606_22001.tendsto_intervalEvolEntropy_zero_of_genTime_atTop`,
  `Papers.arxiv_2606_22001.tendsto_intervalEvolEntropy_zero_of_firstMoment_atTop`: asymptotic
  entropy collapse ($T_D \to \infty \iff M_D \to \infty$, and either implies $H(D) \to 0$).
* `Papers.arxiv_2606_22001.intervalEvolEntropy_self`,
  `Papers.arxiv_2606_22001.exists_gt_isMaxOn_intervalEvolEntropy`: vanishing entropy on $[A, A]$
  and existence of a finite global entropy maximizer $D^\ast > A$.
* `Papers.arxiv_2606_22001.tendsto_firstMoment_atTop_iff_not_summable`,
  `Papers.arxiv_2606_22001.tendsto_intervalEvolEntropy_zero_of_not_summable`,
  `Papers.arxiv_2606_22001.summable_ell_of_summable_firstMoment`,
  `Papers.arxiv_2606_22001.summable_ell_mul_log_of_summable_firstMoment`,
  `Papers.arxiv_2606_22001.tendsto_intervalGenTime_atTop_of_summable`,
  `Papers.arxiv_2606_22001.tendsto_intervalEvolEntropy_atTop_of_summable`,
  `Papers.arxiv_2606_22001.tsum_evolEntropy_eq_shannon_div_genTime`: divergent and convergent
  first-moment regimes, automatic logarithmic dispersion summability, and identification of the
  limiting evolutionary entropy with $\Psi_\infty / T_\infty$.

## Source correspondence

* Section 4:
  endpoint-indexed entropy functionals from `LeslieFramework` and `ExponentialSurvivorship`.
* Section 4.1 (`\label{eq_entropybound}`, Theorem 4.1 `\label{thm:entropy-collapse}`,
  Corollary 4.3 `\label{cor:finite-maximizer}`, Remark 4.4 `\label{thm:first-moment-dichotomy}`):
  `maxMeanEntropyBound` through `tsum_evolEntropy_eq_shannon_div_genTime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22001

open Filter Topology
open scoped BigOperators

noncomputable section

/-! ### Discrete maximum-entropy bound on $\mathbb{N}_0$ with fixed mean -/

/-- The maximum-entropy upper bound $(\mu + 1) \log(\mu + 1) - \mu \log \mu$ for mean $\mu > 0$. -/
def maxMeanEntropyBound (μ : ℝ) : ℝ := (μ + 1) * Real.log (μ + 1) - μ * Real.log μ

theorem maxMeanEntropyBound_def (μ : ℝ) :
    maxMeanEntropyBound μ = (μ + 1) * Real.log (μ + 1) - μ * Real.log μ := by rfl

/-- The geometric probability distribution $g_j = \frac{1}{\mu + 1} (\frac{\mu}{\mu + 1})^j$
on $\mathbb{N}_0$ with mean $\mu > 0$. -/
def maxEntropyGeomDist (μ : ℝ) (j : ℕ) : ℝ := (1 / (μ + 1)) * (μ / (μ + 1)) ^ j

theorem maxEntropyGeomDist_def (μ : ℝ) (j : ℕ) :
    maxEntropyGeomDist μ j = (1 / (μ + 1)) * (μ / (μ + 1)) ^ j := by rfl

private lemma maxEntropyGeomDist_pos {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    0 < maxEntropyGeomDist μ j := by
  rw [maxEntropyGeomDist_def]
  exact mul_pos (one_div_pos.mpr (by linarith)) (pow_pos (div_pos hμ (by linarith)) j)

private lemma log_maxEntropyGeomDist {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    Real.log (maxEntropyGeomDist μ j) =
      -Real.log (μ + 1) + (j : ℝ) * (Real.log μ - Real.log (μ + 1)) := by
  have hμ1 : 0 < μ + 1 := by linarith
  have hratio : 0 < μ / (μ + 1) := div_pos hμ hμ1
  rw [maxEntropyGeomDist_def, Real.log_mul (ne_of_gt (one_div_pos.mpr hμ1))
    (ne_of_gt (pow_pos hratio j)), one_div, Real.log_inv, Real.log_pow,
    Real.log_div (ne_of_gt hμ) (ne_of_gt hμ1)]

private lemma summable_maxEntropyGeomDist {μ : ℝ} (hμ : 0 < μ) :
    Summable (maxEntropyGeomDist μ) := by
  have hμ1 : 0 < μ + 1 := by linarith
  exact (summable_geometric_of_lt_one (le_of_lt (div_pos hμ hμ1))
    ((div_lt_one hμ1).mpr (by linarith))).mul_left (1 / (μ + 1))

private lemma tsum_maxEntropyGeomDist {μ : ℝ} (hμ : 0 < μ) :
    (∑' j : ℕ, maxEntropyGeomDist μ j) = 1 := by
  have hμ1 : 0 < μ + 1 := by linarith
  simp only [maxEntropyGeomDist_def]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt (div_pos hμ hμ1))
    ((div_lt_one hμ1).mpr (by linarith))]; field_simp [ne_of_gt hμ1]; ring

private lemma mul_log_maxEntropyGeomDist_sub_le {μ x : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) (j : ℕ) :
    x * Real.log (maxEntropyGeomDist μ j) - x * Real.log x ≤
      maxEntropyGeomDist μ j - x := by
  have hg : 0 < maxEntropyGeomDist μ j := maxEntropyGeomDist_pos hμ j
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · linarith
  · have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hg hx_pos)) (le_of_lt hx_pos)
    rw [Real.log_div (ne_of_gt hg) (ne_of_gt hx_pos)] at hmul
    have hrhs : x * (maxEntropyGeomDist μ j / x - 1) = maxEntropyGeomDist μ j - x := by
      field_simp [ne_of_gt hx_pos]
    linarith

private lemma mul_log_maxEntropyGeomDist_sub_eq_iff {μ x : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) (j : ℕ) :
    x * Real.log (maxEntropyGeomDist μ j) - x * Real.log x =
      maxEntropyGeomDist μ j - x ↔ x = maxEntropyGeomDist μ j := by
  have hg : 0 < maxEntropyGeomDist μ j := maxEntropyGeomDist_pos hμ j
  constructor
  · intro heq
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · linarith
    · have hdiv_pos : 0 < maxEntropyGeomDist μ j / x := div_pos hg hx_pos
      have hlog_eq : Real.log (maxEntropyGeomDist μ j / x) = maxEntropyGeomDist μ j / x - 1 := by
        apply mul_left_cancel₀ (ne_of_gt hx_pos)
        rw [Real.log_div (ne_of_gt hg) (ne_of_gt hx_pos)]
        have hrhs : x * (maxEntropyGeomDist μ j / x - 1) = maxEntropyGeomDist μ j - x := by
          field_simp [ne_of_gt hx_pos]
        linarith
      have hdiv_one : maxEntropyGeomDist μ j / x = 1 := by
        by_contra hne; exact ne_of_lt (Real.log_lt_sub_one_of_pos hdiv_pos hne) hlog_eq
      exact ((div_eq_one_iff_eq (ne_of_gt hx_pos)).mp hdiv_one).symm
  · rintro rfl; ring

private lemma summable_mul_log_maxEntropyGeomDist {q : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hq_sum : Summable q) (hmean_sum : Summable (fun j : ℕ ↦ (j : ℝ) * q j)) :
    Summable (fun j : ℕ ↦ q j * Real.log (maxEntropyGeomDist μ j)) := by
  have hcongr : (fun j : ℕ ↦ q j * Real.log (maxEntropyGeomDist μ j)) =
      fun j : ℕ ↦ (-Real.log (μ + 1)) * q j +
        (Real.log μ - Real.log (μ + 1)) * ((j : ℝ) * q j) := by
    ext j; rw [log_maxEntropyGeomDist hμ j]; ring
  rw [hcongr]
  exact (hq_sum.mul_left (-Real.log (μ + 1))).add
    (hmean_sum.mul_left (Real.log μ - Real.log (μ + 1)))

private lemma tsum_mul_log_maxEntropyGeomDist {q : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hq_sum : Summable q) (hq_tsum : ∑' j : ℕ, q j = 1)
    (hmean_sum : Summable (fun j : ℕ ↦ (j : ℝ) * q j))
    (hq_mean : (∑' j : ℕ, (j : ℝ) * q j) = μ) :
    -(∑' j : ℕ, q j * Real.log (maxEntropyGeomDist μ j)) = maxMeanEntropyBound μ := by
  have hcongr : (fun j : ℕ ↦ q j * Real.log (maxEntropyGeomDist μ j)) =
      fun j : ℕ ↦ (-Real.log (μ + 1)) * q j +
        (Real.log μ - Real.log (μ + 1)) * ((j : ℝ) * q j) := by
    ext j; rw [log_maxEntropyGeomDist hμ j]; ring
  rw [hcongr,
    (hq_sum.mul_left (-Real.log (μ + 1))).tsum_add
      (hmean_sum.mul_left (Real.log μ - Real.log (μ + 1))),
    tsum_mul_left, tsum_mul_left, hq_tsum, hq_mean, maxMeanEntropyBound_def]; ring

/-- Finite-support maximum-entropy upper bound with fixed mean $\mu > 0$. -/
theorem sum_shannon_le_maxMeanEntropyBound {s : Finset ℕ} {q : ℕ → ℝ} {μ : ℝ}
    (hq_nonneg : ∀ j ∈ s, 0 ≤ q j) (hq_sum : ∑ j ∈ s, q j = 1)
    (hq_mean : ∑ j ∈ s, (j : ℝ) * q j = μ) (hμ : 0 < μ) :
    -(∑ j ∈ s, q j * Real.log (q j)) ≤ maxMeanEntropyBound μ := by
  have hcross : -(∑ j ∈ s, q j * Real.log (maxEntropyGeomDist μ j)) = maxMeanEntropyBound μ := by
    have hcongr : (∑ j ∈ s, q j * Real.log (maxEntropyGeomDist μ j)) =
        ∑ j ∈ s, (-Real.log (μ + 1) * q j +
          (Real.log μ - Real.log (μ + 1)) * ((j : ℝ) * q j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [log_maxEntropyGeomDist hμ j]; ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq_sum, hq_mean,
      maxMeanEntropyBound_def]; ring
  have hsum_g_le : ∑ j ∈ s, maxEntropyGeomDist μ j ≤ 1 := by
    rw [← tsum_maxEntropyGeomDist hμ]
    exact (summable_maxEntropyGeomDist hμ).sum_le_tsum s
      (fun j _ ↦ le_of_lt (maxEntropyGeomDist_pos hμ j))
  have hdiff : ∑ j ∈ s, (q j * Real.log (maxEntropyGeomDist μ j) - q j * Real.log (q j)) ≤
      ∑ j ∈ s, (maxEntropyGeomDist μ j - q j) :=
    Finset.sum_le_sum fun j hj ↦ mul_log_maxEntropyGeomDist_sub_le hμ (hq_nonneg j hj) j
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq_sum] at hdiff; linarith

/-- Any probability distribution $q$ on $\mathbb{N}_0$ with finite mean has summable Shannon
entropy terms $q_j \log q_j$. -/
theorem summable_mul_log_of_summable_mean {q : ℕ → ℝ}
    (hq_nonneg : ∀ j : ℕ, 0 ≤ q j) (hq_sum : Summable q) (hq_tsum : ∑' j : ℕ, q j = 1)
    (hmean_sum : Summable (fun j : ℕ ↦ (j : ℝ) * q j)) :
    Summable (fun j : ℕ ↦ q j * Real.log (q j)) := by
  have hneg : Summable (fun j : ℕ ↦ -(q j * Real.log (q j))) := by
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
      (((summable_maxEntropyGeomDist zero_lt_one).sub hq_sum).sub
        (summable_mul_log_maxEntropyGeomDist zero_lt_one hq_sum hmean_sum))
    · rcases eq_or_lt_of_le (hq_nonneg j) with hj0 | hj_pos
      · simp [← hj0]
      · have hj_le : q j ≤ 1 := by
          rw [← hq_tsum]; exact hq_sum.le_tsum j (fun k _ ↦ hq_nonneg k)
        have hlog : Real.log (q j) ≤ 0 := Real.log_nonpos hj_pos.le hj_le
        nlinarith
    · have hle := mul_log_maxEntropyGeomDist_sub_le zero_lt_one (hq_nonneg j) j
      linarith
  simpa using hneg.neg

/-- Infinite-support maximum-entropy upper bound on $\mathbb{N}_0$ with fixed mean $\mu > 0$. -/
theorem tsum_shannon_le_maxMeanEntropyBound {q : ℕ → ℝ} {μ : ℝ}
    (hq_nonneg : ∀ j : ℕ, 0 ≤ q j) (hq_sum : Summable q) (hq_tsum : ∑' j : ℕ, q j = 1)
    (hmean_sum : Summable (fun j : ℕ ↦ (j : ℝ) * q j))
    (hq_mean : (∑' j : ℕ, (j : ℝ) * q j) = μ) (hμ : 0 < μ) :
    -(∑' j : ℕ, q j * Real.log (q j)) ≤ maxMeanEntropyBound μ := by
  have hshannon_sum := summable_mul_log_of_summable_mean hq_nonneg hq_sum hq_tsum hmean_sum
  have hcross_sum := summable_mul_log_maxEntropyGeomDist hμ hq_sum hmean_sum
  have hcross := tsum_mul_log_maxEntropyGeomDist hμ hq_sum hq_tsum hmean_sum hq_mean
  have hdiff := (hcross_sum.sub hshannon_sum).tsum_le_tsum
    (fun j ↦ mul_log_maxEntropyGeomDist_sub_le hμ (hq_nonneg j) j)
    ((summable_maxEntropyGeomDist hμ).sub hq_sum)
  rw [hcross_sum.tsum_sub hshannon_sum, (summable_maxEntropyGeomDist hμ).tsum_sub hq_sum,
    tsum_maxEntropyGeomDist hμ, hq_tsum, sub_self] at hdiff; linarith

/-- Equality holds in the maximum-entropy upper bound on $\mathbb{N}_0$ if and only if $q$ is the
geometric distribution `maxEntropyGeomDist μ`. -/
theorem tsum_shannon_eq_maxMeanEntropyBound_iff {q : ℕ → ℝ} {μ : ℝ}
    (hq_nonneg : ∀ j : ℕ, 0 ≤ q j) (hq_sum : Summable q) (hq_tsum : ∑' j : ℕ, q j = 1)
    (hmean_sum : Summable (fun j : ℕ ↦ (j : ℝ) * q j))
    (hq_mean : (∑' j : ℕ, (j : ℝ) * q j) = μ) (hμ : 0 < μ) :
    -(∑' j : ℕ, q j * Real.log (q j)) = maxMeanEntropyBound μ ↔
      ∀ j : ℕ, q j = maxEntropyGeomDist μ j := by
  have hshannon_sum := summable_mul_log_of_summable_mean hq_nonneg hq_sum hq_tsum hmean_sum
  have hcross_sum := summable_mul_log_maxEntropyGeomDist hμ hq_sum hmean_sum
  have hcross := tsum_mul_log_maxEntropyGeomDist hμ hq_sum hq_tsum hmean_sum hq_mean
  set d : ℕ → ℝ := fun j ↦ (maxEntropyGeomDist μ j - q j) -
    (q j * Real.log (maxEntropyGeomDist μ j) - q j * Real.log (q j))
  have hd_nonneg : ∀ j : ℕ, 0 ≤ d j := fun j ↦
    sub_nonneg.mpr (mul_log_maxEntropyGeomDist_sub_le hμ (hq_nonneg j) j)
  have hd_sum : Summable d :=
    ((summable_maxEntropyGeomDist hμ).sub hq_sum).sub (hcross_sum.sub hshannon_sum)
  have hd_tsum : (∑' j : ℕ, d j) =
      maxMeanEntropyBound μ - -(∑' j : ℕ, q j * Real.log (q j)) := by
    change (∑' j : ℕ, ((maxEntropyGeomDist μ j - q j) -
      (q j * Real.log (maxEntropyGeomDist μ j) - q j * Real.log (q j)))) = _
    rw [((summable_maxEntropyGeomDist hμ).sub hq_sum).tsum_sub (hcross_sum.sub hshannon_sum),
      (summable_maxEntropyGeomDist hμ).tsum_sub hq_sum, hcross_sum.tsum_sub hshannon_sum,
      tsum_maxEntropyGeomDist hμ, hq_tsum, ← hcross]; ring
  constructor
  · intro heq j
    have hle : d j ≤ ∑' k : ℕ, d k := hd_sum.le_tsum j (fun k _ ↦ hd_nonneg k)
    have hdj : d j = 0 := le_antisymm (by linarith [hd_tsum, heq]) (hd_nonneg j)
    exact (mul_log_maxEntropyGeomDist_sub_eq_iff hμ (hq_nonneg j) j).mp (by linarith [hdj])
  · intro hall
    have hd_zero : d = fun _ ↦ 0 := by
      ext j
      have heqj := (mul_log_maxEntropyGeomDist_sub_eq_iff hμ (hq_nonneg j) j).mpr (hall j)
      change (maxEntropyGeomDist μ j - q j) -
        (q j * Real.log (maxEntropyGeomDist μ j) - q j * Real.log (q j)) = 0
      linarith
    have htsum0 : (∑' k : ℕ, d k) = 0 := by rw [hd_zero, tsum_zero]
    linarith [hd_tsum, htsum0]

private lemma le_intervalGenTime {ell : ℕ → ℝ} {A D : ℕ}
    (hnonneg : ∀ j ∈ Finset.Icc A D, 0 ≤ ell j) (hS : 0 < survMass ell A D) :
    (A : ℝ) ≤ intervalGenTime ell A D := by
  rw [intervalGenTime_def, le_div_iff₀ hS, firstMoment_def, survMass_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1) (hnonneg j hj)

/-- For $A \ge 1$, $\ell_j \ge 0$, and $S_D > 0$,
$\Psi_D \le (T_D + 1) \log(T_D + 1) - T_D \log T_D$. -/
theorem intervalShannonEntropy_le_maxMeanEntropyBound {ell : ℕ → ℝ} {A D : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ∈ Finset.Icc A D, 0 ≤ ell j) (hS : 0 < survMass ell A D) :
    intervalShannonEntropy ell A D ≤ maxMeanEntropyBound (intervalGenTime ell A D) := by
  have hT_pos : 0 < intervalGenTime ell A D :=
    lt_of_lt_of_le zero_lt_one ((Nat.one_le_cast.mpr hA).trans (le_intervalGenTime hnonneg hS))
  have hq_nonneg : ∀ j ∈ Finset.Icc A D, 0 ≤ ell j / survMass ell A D :=
    fun j hj ↦ div_nonneg (hnonneg j hj) (le_of_lt hS)
  have hq_sum : (∑ j ∈ Finset.Icc A D, ell j / survMass ell A D) = 1 := by
    rw [← Finset.sum_div, ← survMass_def, div_self (ne_of_gt hS)]
  rw [intervalShannonEntropy_def]
  exact sum_shannon_le_maxMeanEntropyBound hq_nonneg hq_sum
    (sum_mul_intervalReprodDist ell A D) hT_pos

/-! ### Asymptotic entropy collapse and finite maximizer existence -/

private lemma survMass_mono {ell : ℕ → ℝ} {A : ℕ} (hnonneg : ∀ j ≥ A, 0 ≤ ell j)
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) : survMass ell A D₁ ≤ survMass ell A D₂ := by
  rw [survMass_def, survMass_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hD)
    fun j hj _ ↦ hnonneg j (Finset.mem_Icc.mp hj).1

private lemma firstMoment_nonneg {ell : ℕ → ℝ} {A : ℕ} (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (D : ℕ) :
    0 ≤ firstMoment ell A D := by
  rw [firstMoment_def]
  exact Finset.sum_nonneg fun j hj ↦
    mul_nonneg (Nat.cast_nonneg j) (hnonneg j (Finset.mem_Icc.mp hj).1)

private lemma survMass_pos_of_ge {ell : ℕ → ℝ} {A j₀ D : ℕ}
    (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (hj₀A : A ≤ j₀) (hj₀ : 0 < ell j₀) (hD : j₀ ≤ D) :
    0 < survMass ell A D := by
  rw [survMass_def]
  exact lt_of_lt_of_le hj₀ (Finset.single_le_sum
    (fun j hj ↦ hnonneg j (Finset.mem_Icc.mp hj).1) (Finset.mem_Icc.mpr ⟨hj₀A, hD⟩))

/-- For nonnegative survivorship weights $\ell_j \ge 0$ ($j \ge A$) with at least one positive
weight $\ell_{j_0} > 0$, generation time diverges ($T_D \to \infty$) as $D \to \infty$ if and only
if the first temporal moment diverges ($M_D \to \infty$). -/
theorem tendsto_intervalGenTime_atTop_iff_firstMoment {ell : ℕ → ℝ} {A : ℕ}
    (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (hpos : ∃ j₀ ≥ A, 0 < ell j₀) :
    Tendsto (intervalGenTime ell A) atTop atTop ↔
      Tendsto (firstMoment ell A) atTop atTop := by
  rcases hpos with ⟨j₀, hj₀A, hj₀_pos⟩
  have hS₀ : 0 < survMass ell A j₀ := survMass_pos_of_ge hnonneg hj₀A hj₀_pos le_rfl
  constructor
  · intro hT
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hS₀ hT)
    filter_upwards [eventually_ge_atTop j₀] with D hD
    have hSD_ge : survMass ell A j₀ ≤ survMass ell A D := survMass_mono hnonneg hD
    have hSD_pos : 0 < survMass ell A D := lt_of_lt_of_le hS₀ hSD_ge
    have hTD_nonneg : 0 ≤ intervalGenTime ell A D := by
      rw [intervalGenTime_def]; exact div_nonneg (firstMoment_nonneg hnonneg D) (le_of_lt hSD_pos)
    calc
      survMass ell A j₀ * intervalGenTime ell A D
          ≤ survMass ell A D * intervalGenTime ell A D :=
        mul_le_mul_of_nonneg_right hSD_ge hTD_nonneg
      _ = firstMoment ell A D := by rw [intervalGenTime_def, mul_div_cancel₀ _ (ne_of_gt hSD_pos)]
  · intro hM
    by_cases hS_bdd : ∃ B : ℝ, ∀ D : ℕ, survMass ell A D ≤ B
    · rcases hS_bdd with ⟨B, hB⟩
      have hB_pos : 0 < B := lt_of_lt_of_le hS₀ (hB j₀)
      refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (inv_pos.mpr hB_pos) hM)
      filter_upwards [eventually_ge_atTop j₀] with D hD
      have hSD_pos : 0 < survMass ell A D := survMass_pos_of_ge hnonneg hj₀A hj₀_pos hD
      rw [intervalGenTime_def, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (firstMoment_nonneg hnonneg D) hSD_pos (hB D)
    · push Not at hS_bdd
      rw [tendsto_atTop_atTop]; intro K
      obtain ⟨N₁, hN₁⟩ := exists_nat_ge (2 * max K 1)
      set N := max j₀ N₁
      have hNA : j₀ ≤ N := le_max_left j₀ N₁
      have hNK : 2 * max K 1 ≤ (N : ℝ) := hN₁.trans (Nat.cast_le.mpr (le_max_right j₀ N₁))
      obtain ⟨D₀, hD₀⟩ := hS_bdd (2 * survMass ell A N)
      refine ⟨max N D₀, fun D hD ↦ ?_⟩
      have hDN : N ≤ D := (le_max_left N D₀).trans hD
      have hDD₀ : D₀ ≤ D := (le_max_right N D₀).trans hD
      have hSD_ge2 : 2 * survMass ell A N ≤ survMass ell A D :=
        (le_of_lt hD₀).trans (survMass_mono hnonneg hDD₀)
      have hSN_pos : 0 < survMass ell A N := survMass_pos_of_ge hnonneg hj₀A hj₀_pos hNA
      have hSD_pos : 0 < survMass ell A D := by linarith
      have hdisj : Disjoint (Finset.Icc A N) (Finset.Icc (N + 1) D) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        have h1 := (Finset.mem_Icc.mp hj1).2; have h2 := (Finset.mem_Icc.mp hj2).1; omega
      have hunion : Finset.Icc A N ∪ Finset.Icc (N + 1) D = Finset.Icc A D := by
        have hAN : A ≤ N := hj₀A.trans hNA
        ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hS_split : survMass ell A D =
          survMass ell A N + ∑ j ∈ Finset.Icc (N + 1) D, ell j := by
        rw [survMass_def, ← hunion, Finset.sum_union hdisj, ← survMass_def]
      have htail : (N : ℝ) * (∑ j ∈ Finset.Icc (N + 1) D, ell j) ≤
          ∑ j ∈ Finset.Icc (N + 1) D, (j : ℝ) * ell j := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (hnonneg j (by omega))
      have hM_split : firstMoment ell A D =
          firstMoment ell A N + ∑ j ∈ Finset.Icc (N + 1) D, (j : ℝ) * ell j := by
        rw [firstMoment_def, ← hunion, Finset.sum_union hdisj, ← firstMoment_def]
      have hMN_nonneg : 0 ≤ firstMoment ell A N := firstMoment_nonneg hnonneg N
      have hK_le : K ≤ (N : ℝ) / 2 := by linarith [le_max_left K 1]
      rw [intervalGenTime_def, le_div_iff₀ hSD_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) N, mul_le_mul_of_nonneg_right hK_le (le_of_lt hSD_pos)]

/-- The upper bound ratio `maxMeanEntropyBound μ / μ` tends to $0$ as $\mu \to \infty$. -/
theorem tendsto_maxMeanEntropyBound_div_atTop :
    Tendsto (fun μ : ℝ ↦ maxMeanEntropyBound μ / μ) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun μ : ℝ ↦ (2 : ℝ) / μ + 2 * (Real.log (μ + 1) / (μ + 1))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun μ : ℝ ↦ (2 : ℝ) / μ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hshift : Tendsto (fun μ : ℝ ↦ Real.log (μ + 1) / (μ + 1)) atTop (𝓝 0) :=
      hlog_div.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    simpa using hinv.add (hshift.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with μ hμ
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
    have hlog_le : Real.log μ ≤ Real.log (μ + 1) := Real.log_le_log hμ_pos (by linarith)
    have hlog1_nonneg : 0 ≤ Real.log (μ + 1) := Real.log_nonneg (by linarith)
    rw [maxMeanEntropyBound_def]; exact div_nonneg (by nlinarith) (le_of_lt hμ_pos)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with μ hμ
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
    have hμ1_pos : 0 < μ + 1 := by linarith
    have hrew : maxMeanEntropyBound μ = μ * Real.log ((μ + 1) / μ) + Real.log (μ + 1) := by
      rw [maxMeanEntropyBound_def, Real.log_div (ne_of_gt hμ1_pos) (ne_of_gt hμ_pos)]; ring
    have hlog_ratio : Real.log ((μ + 1) / μ) ≤ 1 / μ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hμ1_pos hμ_pos)
      have h2 : (μ + 1) / μ - 1 = 1 / μ := by field_simp [ne_of_gt hμ_pos]; ring
      linarith
    have hterm1 : μ * Real.log ((μ + 1) / μ) ≤ 1 := by
      calc
        μ * Real.log ((μ + 1) / μ) ≤ μ * (1 / μ) :=
          mul_le_mul_of_nonneg_left hlog_ratio (le_of_lt hμ_pos)
        _ = 1 := mul_one_div_cancel (ne_of_gt hμ_pos)
    have hlog1_nonneg : 0 ≤ Real.log (μ + 1) := Real.log_nonneg (by linarith)
    have hterm2 : Real.log (μ + 1) / μ ≤ 2 * (Real.log (μ + 1) / (μ + 1)) := by
      rw [div_le_iff₀ hμ_pos]
      have hfrac : 2 * (Real.log (μ + 1) / (μ + 1)) * μ =
          Real.log (μ + 1) * (2 * μ / (μ + 1)) := by ring
      have h1_le : 1 ≤ 2 * μ / (μ + 1) := (one_le_div hμ1_pos).mpr (by linarith)
      rw [hfrac]; nlinarith
    rw [hrew, add_div]
    have hdiv1 : μ * Real.log ((μ + 1) / μ) / μ ≤ 2 / μ :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hμ_pos)
    linarith

private lemma neg_reprod_mul_log_nonneg {ell : ℕ → ℝ} {A D j : ℕ}
    (hnonneg : ∀ k ∈ Finset.Icc A D, 0 ≤ ell k) (hj : j ∈ Finset.Icc A D) :
    0 ≤ -((ell j / survMass ell A D) * Real.log (ell j / survMass ell A D)) := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg hnonneg) with hS0 | hS_pos
  · have hS0' : survMass ell A D = 0 := by rw [survMass_def, ← hS0]
    simp [hS0']
  · have hSD_pos : 0 < survMass ell A D := by rwa [survMass_def]
    rcases eq_or_lt_of_le (hnonneg j hj) with hj0 | hj_pos
    · simp [← hj0]
    · have hp_pos : 0 < ell j / survMass ell A D := div_pos hj_pos hSD_pos
      have hp_le : ell j / survMass ell A D ≤ 1 := by
        rw [div_le_one hSD_pos, survMass_def]; exact Finset.single_le_sum hnonneg hj
      have hlog_nonpos : Real.log (ell j / survMass ell A D) ≤ 0 :=
        Real.log_nonpos (le_of_lt hp_pos) hp_le
      nlinarith

private lemma intervalShannonEntropy_nonneg {ell : ℕ → ℝ} {A D : ℕ}
    (hnonneg : ∀ j ∈ Finset.Icc A D, 0 ≤ ell j) :
    0 ≤ intervalShannonEntropy ell A D := by
  rw [intervalShannonEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_nonneg fun j hj ↦ neg_reprod_mul_log_nonneg hnonneg hj

/-- Asymptotic collapse of evolutionary entropy from diverging generation time: if $A \ge 1$,
$\ell_j \ge 0$ ($j \ge A$) with some $\ell_{j_0} > 0$, and $T_D \to \infty$ as $D \to \infty$,
then $H(D) \to 0$ as $D \to \infty$. -/
theorem tendsto_intervalEvolEntropy_zero_of_genTime_atTop {ell : ℕ → ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (hpos : ∃ j₀ ≥ A, 0 < ell j₀)
    (hT : Tendsto (intervalGenTime ell A) atTop atTop) :
    Tendsto (intervalEvolEntropy ell A) atTop (𝓝 0) := by
  rcases hpos with ⟨j₀, hj₀A, hj₀_pos⟩
  have hupper : Tendsto (fun D ↦
      maxMeanEntropyBound (intervalGenTime ell A D) / intervalGenTime ell A D) atTop (𝓝 0) :=
    tendsto_maxMeanEntropyBound_div_atTop.comp hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop j₀] with D hD
    have hSD_pos : 0 < survMass ell A D := survMass_pos_of_ge hnonneg hj₀A hj₀_pos hD
    have hnonneg_D : ∀ j ∈ Finset.Icc A D, 0 ≤ ell j :=
      fun j hj ↦ hnonneg j (Finset.mem_Icc.mp hj).1
    have hTD_pos : 0 < intervalGenTime ell A D :=
      lt_of_lt_of_le zero_lt_one
        ((Nat.one_le_cast.mpr hA).trans (le_intervalGenTime hnonneg_D hSD_pos))
    rw [← intervalShannonEntropy_div_intervalGenTime_eq hSD_pos]
    exact div_nonneg (intervalShannonEntropy_nonneg hnonneg_D) (le_of_lt hTD_pos)
  · filter_upwards [eventually_ge_atTop j₀] with D hD
    have hSD_pos : 0 < survMass ell A D := survMass_pos_of_ge hnonneg hj₀A hj₀_pos hD
    have hnonneg_D : ∀ j ∈ Finset.Icc A D, 0 ≤ ell j :=
      fun j hj ↦ hnonneg j (Finset.mem_Icc.mp hj).1
    have hTD_pos : 0 < intervalGenTime ell A D :=
      lt_of_lt_of_le zero_lt_one
        ((Nat.one_le_cast.mpr hA).trans (le_intervalGenTime hnonneg_D hSD_pos))
    rw [← intervalShannonEntropy_div_intervalGenTime_eq hSD_pos]
    exact div_le_div_of_nonneg_right
      (intervalShannonEntropy_le_maxMeanEntropyBound hA hnonneg_D hSD_pos) (le_of_lt hTD_pos)

/-- Asymptotic collapse of evolutionary entropy from diverging first temporal moment: if
$A \ge 1$, $\ell_j \ge 0$ ($j \ge A$) with some $\ell_{j_0} > 0$, and $M_D \to \infty$ as
$D \to \infty$, then $H(D) \to 0$ as $D \to \infty$. -/
theorem tendsto_intervalEvolEntropy_zero_of_firstMoment_atTop {ell : ℕ → ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (hpos : ∃ j₀ ≥ A, 0 < ell j₀)
    (hM : Tendsto (firstMoment ell A) atTop atTop) :
    Tendsto (intervalEvolEntropy ell A) atTop (𝓝 0) :=
  tendsto_intervalEvolEntropy_zero_of_genTime_atTop hA hnonneg hpos
    ((tendsto_intervalGenTime_atTop_iff_firstMoment hnonneg hpos).mpr hM)

/-- Single-age-class reproductive interval $[A, A]$ has zero evolutionary entropy: $H(A) = 0$. -/
@[simp, grind =] theorem intervalEvolEntropy_self (ell : ℕ → ℝ) (A : ℕ) :
    intervalEvolEntropy ell A A = 0 := by
  rw [intervalEvolEntropy_def, survMass_def, logDispersion_def, Finset.Icc_self,
    Finset.sum_singleton, Finset.sum_singleton, add_neg_cancel, zero_div]

private lemma intervalEvolEntropy_pos_of_two_pos {ell : ℕ → ℝ} {A j₁ j₂ D : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (hj₁A : A ≤ j₁) (hj₁₂ : j₁ < j₂)
    (hj₂D : j₂ ≤ D) (hj₁_pos : 0 < ell j₁) (hj₂_pos : 0 < ell j₂) :
    0 < intervalEvolEntropy ell A D := by
  have hj₁_mem : j₁ ∈ Finset.Icc A D := Finset.mem_Icc.mpr ⟨hj₁A, (le_of_lt hj₁₂).trans hj₂D⟩
  have hj₂_mem : j₂ ∈ Finset.Icc A D := Finset.mem_Icc.mpr ⟨hj₁A.trans (le_of_lt hj₁₂), hj₂D⟩
  have hnonneg_D : ∀ j ∈ Finset.Icc A D, 0 ≤ ell j :=
    fun j hj ↦ hnonneg j (Finset.mem_Icc.mp hj).1
  have hS_gt : ell j₁ < survMass ell A D := by
    rw [survMass_def, ← Finset.insert_erase hj₁_mem, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hj₂_erase : j₂ ∈ (Finset.Icc A D).erase j₁ :=
      Finset.mem_erase.mpr ⟨ne_of_gt hj₁₂, hj₂_mem⟩
    have hle : ell j₂ ≤ ∑ j ∈ (Finset.Icc A D).erase j₁, ell j :=
      Finset.single_le_sum (fun j hj ↦ hnonneg_D j (Finset.mem_of_mem_erase hj)) hj₂_erase
    linarith
  have hS_pos : 0 < survMass ell A D := lt_trans hj₁_pos hS_gt
  have hp₁_pos : 0 < ell j₁ / survMass ell A D := div_pos hj₁_pos hS_pos
  have hp₁_lt : ell j₁ / survMass ell A D < 1 := (div_lt_one hS_pos).mpr hS_gt
  have hterm₁_pos : 0 < -((ell j₁ / survMass ell A D) * Real.log (ell j₁ / survMass ell A D)) := by
    have hlog_neg : Real.log (ell j₁ / survMass ell A D) < 0 := Real.log_neg hp₁_pos hp₁_lt
    nlinarith
  have hΨ_pos : 0 < intervalShannonEntropy ell A D := by
    rw [intervalShannonEntropy_def, ← Finset.sum_neg_distrib]
    exact lt_of_lt_of_le hterm₁_pos
      (Finset.single_le_sum
        (f := fun j ↦ -((ell j / survMass ell A D) * Real.log (ell j / survMass ell A D)))
        (fun j hj ↦ neg_reprod_mul_log_nonneg hnonneg_D hj) hj₁_mem)
  have hT_pos : 0 < intervalGenTime ell A D :=
    lt_of_lt_of_le zero_lt_one
      ((Nat.one_le_cast.mpr hA).trans (le_intervalGenTime hnonneg_D hS_pos))
  rw [← intervalShannonEntropy_div_intervalGenTime_eq hS_pos]; exact div_pos hΨ_pos hT_pos

/-- Existence of a finite global entropy-maximizing endpoint: if $A \ge 1$, $\ell_j \ge 0$ for
$j \ge A$, at least two age classes $j_2 > j_1 \ge A$ have $\ell_{j_1} > 0$ and $\ell_{j_2} > 0$,
and $M_D \to \infty$, then there exists $D^\ast > A$ maximizing $H(D)$ over all $D \ge A$. -/
theorem exists_gt_isMaxOn_intervalEvolEntropy {ell : ℕ → ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ≥ A, 0 ≤ ell j)
    (htwo : ∃ j₁ ≥ A, ∃ j₂ > j₁, 0 < ell j₁ ∧ 0 < ell j₂)
    (hM : Tendsto (firstMoment ell A) atTop atTop) :
    ∃ D_star > A, 0 < intervalEvolEntropy ell A D_star ∧
      ∀ D ≥ A, intervalEvolEntropy ell A D ≤ intervalEvolEntropy ell A D_star := by
  rcases htwo with ⟨j₁, hj₁A, j₂, hj₁₂, hj₁_pos, hj₂_pos⟩
  have hH_j₂ : 0 < intervalEvolEntropy ell A j₂ :=
    intervalEvolEntropy_pos_of_two_pos hA hnonneg hj₁A hj₁₂ le_rfl hj₁_pos hj₂_pos
  have hcollapse : Tendsto (intervalEvolEntropy ell A) atTop (𝓝 0) :=
    tendsto_intervalEvolEntropy_zero_of_firstMoment_atTop hA hnonneg ⟨j₁, hj₁A, hj₁_pos⟩ hM
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hcollapse).2 _ hH_j₂)
  set N := max j₂ N₀
  have hAN : A ≤ N := (hj₁A.trans (le_of_lt hj₁₂)).trans (le_max_left j₂ N₀)
  obtain ⟨D_star, hD_mem, hD_max⟩ := Finset.exists_max_image (Finset.Icc A N)
    (intervalEvolEntropy ell A) (Finset.nonempty_Icc.mpr hAN)
  have hj₂_mem : j₂ ∈ Finset.Icc A N :=
    Finset.mem_Icc.mpr ⟨hj₁A.trans (le_of_lt hj₁₂), le_max_left j₂ N₀⟩
  have hH_star_ge : intervalEvolEntropy ell A j₂ ≤ intervalEvolEntropy ell A D_star :=
    hD_max j₂ hj₂_mem
  have hH_star_pos : 0 < intervalEvolEntropy ell A D_star := lt_of_lt_of_le hH_j₂ hH_star_ge
  have hD_ge_A : A ≤ D_star := (Finset.mem_Icc.mp hD_mem).1
  have hD_ne_A : D_star ≠ A := by
    rintro rfl; rw [intervalEvolEntropy_self] at hH_star_pos; exact lt_irrefl 0 hH_star_pos
  refine ⟨D_star, lt_of_le_of_ne hD_ge_A hD_ne_A.symm, hH_star_pos, fun D hDA ↦ ?_⟩
  by_cases hDN : D ≤ N
  · exact hD_max D (Finset.mem_Icc.mpr ⟨hDA, hDN⟩)
  · exact le_of_lt (lt_of_lt_of_le (hN₀ D ((le_max_right j₂ N₀).trans (by omega))) hH_star_ge)

/-! ### Divergent and finite first-moment dichotomy -/

private lemma tendsto_sum_Icc_atTop_of_summable (f : ℕ → ℝ) (A : ℕ)
    (hf : Summable (fun k : ℕ ↦ f (A + k))) :
    Tendsto (fun D : ℕ ↦ ∑ j ∈ Finset.Icc A D, f j) atTop (𝓝 (∑' k : ℕ, f (A + k))) := by
  have hlen : Tendsto (fun D : ℕ ↦ windowLen A D) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; refine ⟨A + b, fun D hD ↦ ?_⟩; rw [windowLen_def]; omega
  refine (hf.hasSum.tendsto_sum_nat.comp hlen).congr' ?_
  filter_upwards [eventually_ge_atTop A] with D hD
  exact (sum_Icc_eq_sum_range_windowLen hD f).symm

/-- For nonnegative survivorship weights $\ell_j \ge 0$ ($j \ge A$), the first temporal moment
diverges ($M_D \to \infty$) if and only if the series $\sum_{k=0}^\infty (A + k) \ell_{A + k}$ is
not summable. -/
theorem tendsto_firstMoment_atTop_iff_not_summable {ell : ℕ → ℝ} {A : ℕ}
    (hnonneg : ∀ j ≥ A, 0 ≤ ell j) :
    Tendsto (firstMoment ell A) atTop atTop ↔
      ¬Summable (fun k : ℕ ↦ ((A + k : ℕ) : ℝ) * ell (A + k)) := by
  set f : ℕ → ℝ := fun k ↦ ((A + k : ℕ) : ℝ) * ell (A + k)
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (hnonneg (A + k) (Nat.le_add_right A k))
  constructor
  · intro hM
    rw [not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nn, tendsto_atTop_atTop]
    intro K
    obtain ⟨D₀, hD₀⟩ := (tendsto_atTop_atTop.mp hM) K
    refine ⟨max D₀ A - A + 1, fun n hn ↦ ?_⟩
    have hlen : windowLen A (A + n - 1) = n := by rw [windowLen_def]; omega
    have hAD : A ≤ A + n - 1 := by omega
    have hD_ge : D₀ ≤ A + n - 1 := by omega
    have h1 := hD₀ (A + n - 1) hD_ge
    rwa [firstMoment_def, sum_Icc_eq_sum_range_windowLen hAD, hlen] at h1
  · intro h_not_sum
    have hrange := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nn).mp h_not_sum
    have hlen : Tendsto (fun D : ℕ ↦ windowLen A D) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b; refine ⟨A + b, fun D hD ↦ ?_⟩; rw [windowLen_def]; omega
    refine (hrange.comp hlen).congr' ?_
    filter_upwards [eventually_ge_atTop A] with D hD
    rw [Function.comp_apply, firstMoment_def]
    exact (sum_Icc_eq_sum_range_windowLen hD (fun j ↦ (j : ℝ) * ell j)).symm

/-- In the divergent first-moment regime ($\sum_{k=0}^\infty (A + k) \ell_{A + k} = \infty$),
evolutionary entropy collapses ($H(D) \to 0$) as $D \to \infty$. -/
theorem tendsto_intervalEvolEntropy_zero_of_not_summable {ell : ℕ → ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (hpos : ∃ j₀ ≥ A, 0 < ell j₀)
    (hdiv : ¬Summable (fun k : ℕ ↦ ((A + k : ℕ) : ℝ) * ell (A + k))) :
    Tendsto (intervalEvolEntropy ell A) atTop (𝓝 0) :=
  tendsto_intervalEvolEntropy_zero_of_firstMoment_atTop hA hnonneg hpos
    ((tendsto_firstMoment_atTop_iff_not_summable hnonneg).mpr hdiv)

/-- In the convergent first-moment regime, if $A \ge 1$, $\ell_j \ge 0$ for $j \ge A$, and
$\sum_{k=0}^\infty (A + k) \ell_{A + k} < \infty$, then
$\sum_{k=0}^\infty \ell_{A + k} < \infty$. -/
theorem summable_ell_of_summable_firstMoment {ell : ℕ → ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ≥ A, 0 ≤ ell j)
    (hM_sum : Summable (fun k : ℕ ↦ ((A + k : ℕ) : ℝ) * ell (A + k))) :
    Summable (fun k : ℕ ↦ ell (A + k)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ hnonneg (A + k) (Nat.le_add_right A k)) (fun k ↦ ?_)
    hM_sum
  have h1 : (1 : ℝ) ≤ ((A + k : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  simpa using mul_le_mul_of_nonneg_right h1 (hnonneg (A + k) (Nat.le_add_right A k))

/-- In the convergent survivorship regime, $S_D \to S_\infty = \sum_{k=0}^\infty \ell_{A + k}$. -/
theorem tendsto_survMass_atTop_of_summable {ell : ℕ → ℝ} {A : ℕ}
    (hS_sum : Summable (fun k : ℕ ↦ ell (A + k))) :
    Tendsto (survMass ell A) atTop (𝓝 (∑' k : ℕ, ell (A + k))) :=
  (tendsto_sum_Icc_atTop_of_summable ell A hS_sum).congr fun D ↦ (survMass_def ell A D).symm

/-- In the convergent first-moment regime,
$M_D \to M_\infty = \sum_{k=0}^\infty (A + k) \ell_{A + k}$. -/
theorem tendsto_firstMoment_atTop_of_summable {ell : ℕ → ℝ} {A : ℕ}
    (hM_sum : Summable (fun k : ℕ ↦ ((A + k : ℕ) : ℝ) * ell (A + k))) :
    Tendsto (firstMoment ell A) atTop
      (𝓝 (∑' k : ℕ, ((A + k : ℕ) : ℝ) * ell (A + k))) :=
  (tendsto_sum_Icc_atTop_of_summable (fun j : ℕ ↦ (j : ℝ) * ell j) A hM_sum).congr
    fun D ↦ (firstMoment_def ell A D).symm

private lemma tsum_ell_pos_of_exists_pos {ell : ℕ → ℝ} {A : ℕ}
    (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (hpos : ∃ j₀ ≥ A, 0 < ell j₀)
    (hS_sum : Summable (fun k : ℕ ↦ ell (A + k))) :
    0 < ∑' k : ℕ, ell (A + k) := by
  rcases hpos with ⟨j₀, hj₀A, hj₀_pos⟩
  have hle : ell (A + (j₀ - A)) ≤ ∑' k : ℕ, ell (A + k) :=
    hS_sum.le_tsum (j₀ - A) fun k _ ↦ hnonneg (A + k) (Nat.le_add_right A k)
  rw [Nat.add_sub_of_le hj₀A] at hle; exact lt_of_lt_of_le hj₀_pos hle

/-- In the convergent first-moment regime, $T_D \to T_\infty = M_\infty / S_\infty$ as
$D \to \infty$. -/
theorem tendsto_intervalGenTime_atTop_of_summable {ell : ℕ → ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (hpos : ∃ j₀ ≥ A, 0 < ell j₀)
    (hM_sum : Summable (fun k : ℕ ↦ ((A + k : ℕ) : ℝ) * ell (A + k))) :
    Tendsto (intervalGenTime ell A) atTop
      (𝓝 ((∑' k : ℕ, ((A + k : ℕ) : ℝ) * ell (A + k)) / (∑' k : ℕ, ell (A + k)))) := by
  have hS_sum := summable_ell_of_summable_firstMoment hA hnonneg hM_sum
  have hS_pos := tsum_ell_pos_of_exists_pos hnonneg hpos hS_sum
  exact ((tendsto_firstMoment_atTop_of_summable hM_sum).div
    (tendsto_survMass_atTop_of_summable hS_sum) (ne_of_gt hS_pos)).congr
    fun D ↦ (intervalGenTime_def ell A D).symm

/-- In the convergent first-moment regime, if $A \ge 1$, $\ell_j \ge 0$ for $j \ge A$, and
$\sum_{k=0}^\infty (A + k) \ell_{A + k} < \infty$, then the logarithmic dispersion series
$\sum_{k=0}^\infty \ell_{A + k} \log \ell_{A + k}$ is automatically summable. -/
theorem summable_ell_mul_log_of_summable_firstMoment {ell : ℕ → ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ≥ A, 0 ≤ ell j)
    (hM_sum : Summable (fun k : ℕ ↦ ((A + k : ℕ) : ℝ) * ell (A + k))) :
    Summable (fun k : ℕ ↦ ell (A + k) * Real.log (ell (A + k))) := by
  have hS_sum := summable_ell_of_summable_firstMoment hA hnonneg hM_sum
  by_cases hpos : ∃ j₀ ≥ A, 0 < ell j₀
  · have hS_pos := tsum_ell_pos_of_exists_pos hnonneg hpos hS_sum
    set S := ∑' k : ℕ, ell (A + k)
    set q : ℕ → ℝ := fun k ↦ ell (A + k) / S
    have hq_nonneg : ∀ k : ℕ, 0 ≤ q k :=
      fun k ↦ div_nonneg (hnonneg (A + k) (Nat.le_add_right A k)) hS_pos.le
    have hq_sum : Summable q := hS_sum.div_const S
    have hq_tsum : ∑' k : ℕ, q k = 1 := by
      simp only [q, tsum_div_const]; exact div_self hS_pos.ne'
    have hmean_sum : Summable (fun k : ℕ ↦ (k : ℝ) * q k) := by
      have hkm : Summable (fun k : ℕ ↦ (k : ℝ) * ell (A + k)) := by
        refine Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hnonneg (A + k) (Nat.le_add_right A k)))
          (fun k ↦ ?_) hM_sum
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left k A))
          (hnonneg (A + k) (Nat.le_add_right A k))
      simpa [q, mul_div_assoc] using hkm.div_const S
    have hqlog : Summable (fun k : ℕ ↦ q k * Real.log (q k)) :=
      summable_mul_log_of_summable_mean hq_nonneg hq_sum hq_tsum hmean_sum
    have hcongr : (fun k : ℕ ↦ ell (A + k) * Real.log (ell (A + k))) =
        fun k : ℕ ↦ S * (q k * Real.log (q k)) + Real.log S * ell (A + k) := by
      ext k
      rcases eq_or_lt_of_le (hnonneg (A + k) (Nat.le_add_right A k)) with h0 | hk_pos
      · simp [q, ← h0]
      · simp only [q, Real.log_div hk_pos.ne' hS_pos.ne']
        field_simp [hS_pos.ne']; ring
    rw [hcongr]
    exact (hqlog.mul_left S).add (hS_sum.mul_left (Real.log S))
  · push Not at hpos
    have hzero : (fun k : ℕ ↦ ell (A + k) * Real.log (ell (A + k))) = fun _ ↦ 0 := by
      ext k
      have h0 : ell (A + k) = 0 :=
        le_antisymm (hpos (A + k) (Nat.le_add_right A k))
          (hnonneg (A + k) (Nat.le_add_right A k))
      simp [h0]
    rw [hzero]; exact summable_zero

/-- In the convergent first-moment regime,
$H(D) \to H_\infty = (S_\infty \log S_\infty - \sum_{k=0}^\infty \ell_{A+k} \log \ell_{A+k}) /
M_\infty$ as $D \to \infty$. -/
theorem tendsto_intervalEvolEntropy_atTop_of_summable {ell : ℕ → ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (hpos : ∃ j₀ ≥ A, 0 < ell j₀)
    (hM_sum : Summable (fun k : ℕ ↦ ((A + k : ℕ) : ℝ) * ell (A + k))) :
    Tendsto (intervalEvolEntropy ell A) atTop
      (𝓝 (((∑' k : ℕ, ell (A + k)) * Real.log (∑' k : ℕ, ell (A + k)) -
            ∑' k : ℕ, ell (A + k) * Real.log (ell (A + k))) /
          (∑' k : ℕ, ((A + k : ℕ) : ℝ) * ell (A + k)))) := by
  have hS_sum := summable_ell_of_summable_firstMoment hA hnonneg hM_sum
  have hC_sum := summable_ell_mul_log_of_summable_firstMoment hA hnonneg hM_sum
  have hS_pos := tsum_ell_pos_of_exists_pos hnonneg hpos hS_sum
  rcases hpos with ⟨j₀, hj₀A, hj₀_pos⟩
  have hM_pos : 0 < ∑' k : ℕ, ((A + k : ℕ) : ℝ) * ell (A + k) := by
    have hle : ((A + (j₀ - A) : ℕ) : ℝ) * ell (A + (j₀ - A)) ≤
        ∑' k : ℕ, ((A + k : ℕ) : ℝ) * ell (A + k) :=
      hM_sum.le_tsum (j₀ - A) fun k _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hnonneg (A + k) (Nat.le_add_right A k))
    rw [Nat.add_sub_of_le hj₀A] at hle
    exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) hj₀_pos) hle
  have hS_lim := tendsto_survMass_atTop_of_summable hS_sum
  have hM_lim := tendsto_firstMoment_atTop_of_summable hM_sum
  have hC_lim : Tendsto (logDispersion ell A) atTop
      (𝓝 (-(∑' k : ℕ, ell (A + k) * Real.log (ell (A + k))))) :=
    ((tendsto_sum_Icc_atTop_of_summable (fun j : ℕ ↦ ell j * Real.log (ell j)) A hC_sum).neg).congr
      fun D ↦ (logDispersion_def ell A D).symm
  have hlogS := (Real.continuousAt_log (ne_of_gt hS_pos)).tendsto.comp hS_lim
  have hdiv := ((hS_lim.mul hlogS).add hC_lim).div hM_lim (ne_of_gt hM_pos)
  rw [← sub_eq_add_neg] at hdiv
  exact hdiv.congr fun D ↦ (intervalEvolEntropy_def ell A D).symm

/-- In the convergent first-moment regime, the limiting evolutionary entropy equals
$\Psi_\infty / T_\infty$ for the normalized infinite-horizon reproductive distribution
$p_k^{(\infty)} = \ell_{A + k} / S_\infty$. -/
theorem tsum_evolEntropy_eq_shannon_div_genTime {ell : ℕ → ℝ} {A : ℕ}
    (hA : 1 ≤ A) (hnonneg : ∀ j ≥ A, 0 ≤ ell j) (hpos : ∃ j₀ ≥ A, 0 < ell j₀)
    (hM_sum : Summable (fun k : ℕ ↦ ((A + k : ℕ) : ℝ) * ell (A + k))) :
    ((∑' k : ℕ, ell (A + k)) * Real.log (∑' k : ℕ, ell (A + k)) -
        ∑' k : ℕ, ell (A + k) * Real.log (ell (A + k))) /
      (∑' k : ℕ, ((A + k : ℕ) : ℝ) * ell (A + k)) =
    (-(∑' k : ℕ, (ell (A + k) / ∑' m : ℕ, ell (A + m)) *
          Real.log (ell (A + k) / ∑' m : ℕ, ell (A + m)))) /
      ((∑' k : ℕ, ((A + k : ℕ) : ℝ) * ell (A + k)) / (∑' k : ℕ, ell (A + k))) := by
  have hS_sum := summable_ell_of_summable_firstMoment hA hnonneg hM_sum
  have hC_sum := summable_ell_mul_log_of_summable_firstMoment hA hnonneg hM_sum
  have hS_pos := tsum_ell_pos_of_exists_pos hnonneg hpos hS_sum
  set S := ∑' k : ℕ, ell (A + k)
  have hSne : S ≠ 0 := hS_pos.ne'
  have hcongr : (fun k : ℕ ↦ (ell (A + k) / S) * Real.log (ell (A + k) / S)) =
      fun k : ℕ ↦ (ell (A + k) * Real.log (ell (A + k))) / S -
        (Real.log S / S) * ell (A + k) := by
    ext k
    rcases eq_or_lt_of_le (hnonneg (A + k) (Nat.le_add_right A k)) with h0 | hk_pos
    · simp [← h0]
    · rw [Real.log_div hk_pos.ne' hSne]; ring
  have hshannon : -(∑' k : ℕ, (ell (A + k) / S) * Real.log (ell (A + k) / S)) =
      (S * Real.log S - ∑' k : ℕ, ell (A + k) * Real.log (ell (A + k))) / S := by
    rw [hcongr, (hC_sum.div_const S).tsum_sub (hS_sum.mul_left _), tsum_div_const, tsum_mul_left]
    field_simp [hSne]; ring
  rw [hshannon, div_div_div_cancel_right₀ hSne]

end

end Papers.arxiv_2606_22001
