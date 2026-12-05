module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen, Emily J. King, Hungjui Yu,
   "Taylor Diagram and Wasserstein Distance for Model Evaluation", arXiv:2609.17950 (v1),
   https://arxiv.org/abs/2609.17950v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2609_17950.TaylorDiagram
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Empirical Quantile Step Functions, Rearrangement Optimality, and Comonotone Recovery

This module formalizes Proposition 3.2 (`\label{prop:sort}`, Equation `\label{eqn:disccorr1}`)
and Corollary 3.3 from Section 3 of Dongwei Chen, Emily J. King,
and Hungjui Yu, *Taylor Diagram and Wasserstein Distance for Model Evaluation*
(`arXiv:2609.17950v1`).

## Main declarations

- `Papers.arxiv_2609_17950.sortPerm`, `Papers.arxiv_2609_17950.sortedVec`:
  canonical sorting permutation and nondecreasing rearrangement $X_\circ = (x_{(i)})_{i=1}^N$ of a
  finite data tuple $X : \mathrm{Fin}\,N \to \mathbb{R}$.
- `Papers.arxiv_2609_17950.IsComonotone`, `Papers.arxiv_2609_17950.isComonotone_iff_monovary`:
  comonotonicity predicate $\forall i, j,\ (x_i - x_j)(y_i - y_j) \ge 0$ and its equivalence with
  `Monovary x y`.
- `Papers.arxiv_2609_17950.sum_mul_le_sum_sortedVec_mul`,
  `Papers.arxiv_2609_17950.sum_mul_eq_sum_sortedVec_mul_iff_isComonotone`: rearrangement
  inequality $\sum_{i=1}^N a_i b_i \le \sum_{i=1}^N a_{(i)} b_{(i)}$ with equality if and only if
  $(a_i - a_j)(b_i - b_j) \ge 0$ for all $i, j$.
- `Papers.arxiv_2609_17950.sampleEmpiricalMeasure`,
  `Papers.arxiv_2609_17950.sampleEmpiricalMeasure_eq_coe_empiricalMeasureToWassersteinSpace`,
  `Papers.arxiv_2609_17950.quantile_sampleEmpiricalMeasure_of_mem_Ioc`,
  `Papers.arxiv_2609_17950.centeredQuantile_sampleEmpiricalMeasure_of_mem_Ioc`: empirical
  measure $\mu_X = \frac{1}{N} \sum_{i=1}^N \delta_{x_i}$, its bridge to
  `MeasureTheory.empiricalMeasureToWassersteinSpace`, and its explicit step-function quantile
  and centered quantile representations on $\left(\frac{i-1}{N}, \frac{i}{N}\right] \cap (0, 1)$.
- `Papers.arxiv_2609_17950.quantileCovariance_sampleEmpiricalMeasure`,
  `Papers.arxiv_2609_17950.quantileCorr_sampleEmpiricalMeasure`,
  `Papers.arxiv_2609_17950.wassersteinDist2_centeredMeasure_sampleEmpiricalMeasure`,
  `Papers.arxiv_2609_17950.dist_centeredWasserstein_empiricalMeasure_eq`:
  Proposition 3.2 identities
  $\langle \widetilde{F}^{-1}, \widetilde{G}^{-1} \rangle_{L^2(0, 1)} =
  \frac{1}{N} \langle X'_\circ, Y'_\circ \rangle_{\ell^2(N)}$,
  $\rho_q(\mu_X, \nu_Y) = \rho(X_\circ, Y_\circ)$, and
  $W_2(\widetilde{\mu}_X, \widetilde{\nu}_Y) = E(X'_\circ, Y'_\circ)$.
- `Papers.arxiv_2609_17950.empiricalCorrelation_le_quantileCorr_sampleEmpiricalMeasure`,
  `Papers.arxiv_2609_17950.empiricalCorrelation_sortPerm`,
  `Papers.arxiv_2609_17950.isGreatest_empiricalCorrelation_perm`,
  `Papers.arxiv_2609_17950.sSup_empiricalCorrelation_perm`:
  Proposition 3.2 (`\label{prop:sort}`, Equation `\label{eqn:disccorr1}`) proving
  $\rho(X, Y) \le \rho(X_\circ, Y_\circ) = \rho_q(\mu_X, \nu_Y)$ with equality iff $X$ and $Y$ are
  comonotone (`empiricalCorrelation_eq_quantileCorr_sampleEmpiricalMeasure_iff_isComonotone`), and
  attainment of the maximum over all support permutations.
- `Papers.arxiv_2609_17950.wasserstein_taylor_recovers_taylor_of_isComonotone`,
  `Papers.arxiv_2609_17950.quantileAngle_sampleEmpiricalMeasure_eq_taylorAngle_of_isComonotone`,
  `Papers.arxiv_2609_17950.wasserstein_taylor_recovers_taylor_of_monotone`:
  Corollary 3.3 showing that the Wasserstein-Taylor diagram recovers
  the classical Taylor diagram when the samples are comonotone (in particular, for nondecreasing
  cumulative climate variables).

## Source correspondence

From `Wasserstein.tex` (`arXiv:2609.17950v1`):

- `\label{prop:sort}`, `\label{eqn:disccorr1}` (Proposition 3.2, lines 366--420, and lines
  160--161, 657):
  `sum_mul_le_sum_sortedVec_mul`, `sum_mul_eq_sum_sortedVec_mul_iff_isComonotone`,
  `measureMean_sampleEmpiricalMeasure`, `measureStdDev_sampleEmpiricalMeasure`,
  `quantile_sampleEmpiricalMeasure_of_mem_Ioc`,
  `centeredQuantile_sampleEmpiricalMeasure_of_mem_Ioc`,
  `quantileCovariance_sampleEmpiricalMeasure`, `quantileCorr_sampleEmpiricalMeasure`,
  `wassersteinDist2_centeredMeasure_sampleEmpiricalMeasure`,
  `dist_centeredWasserstein_empiricalMeasure_eq`,
  `empiricalCorrelation_le_quantileCorr_sampleEmpiricalMeasure`,
  `empiricalCorrelation_eq_quantileCorr_sampleEmpiricalMeasure_iff_isComonotone`,
  `empiricalCorrelation_comp_perm_le_quantileCorr_sampleEmpiricalMeasure`,
  `empiricalCorrelation_sortPerm`, `isGreatest_empiricalCorrelation_perm`,
  `sSup_empiricalCorrelation_perm`.
- `\label{WTaylorAsTayloe}` (Corollary 3.3, lines 424--430):
  `wasserstein_taylor_recovers_taylor_of_isComonotone`,
  `quantileAngle_sampleEmpiricalMeasure_eq_taylorAngle_of_isComonotone`,
  `wasserstein_taylor_recovers_taylor_iff_isComonotone`,
  `wasserstein_taylor_recovers_taylor_of_monotone`,
  `quantileAngle_sampleEmpiricalMeasure_eq_taylorAngle_of_monotone`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_17950

/-! ### 1. Sorted Tuples, Comonotonicity, and Rearrangement Optimality -/

section SortingAndComonotonicity

variable {N : ℕ}

/-- The canonical permutation sorting a tuple $x : \mathrm{Fin}\,N \to \mathbb{R}$ in
nondecreasing order, defined via `Tuple.sort x`. -/
def sortPerm (x : Fin N → ℝ) : Equiv.Perm (Fin N) :=
  Tuple.sort x

/-- Definitional unfolding of `sortPerm`. -/
lemma sortPerm_def (x : Fin N → ℝ) :
    sortPerm x = Tuple.sort x := by
  rfl

/-- The nondecreasing rearrangement $X_\circ = (x_{(i)})_{i=1}^N$ of a tuple
$x : \mathrm{Fin}\,N \to \mathbb{R}$, defined as `x ∘ sortPerm x`. -/
def sortedVec (x : Fin N → ℝ) : Fin N → ℝ :=
  x ∘ sortPerm x

/-- Definitional unfolding of `sortedVec`. -/
lemma sortedVec_def (x : Fin N → ℝ) :
    sortedVec x = x ∘ sortPerm x := by
  rfl

@[simp, grind =]
lemma sortedVec_apply (x : Fin N → ℝ) (i : Fin N) :
    sortedVec x i = x (sortPerm x i) := by
  rfl

/-- The sorted tuple $X_\circ$ is monotone nondecreasing: $x_{(1)} \le \dots \le x_{(N)}$. -/
theorem monotone_sortedVec (x : Fin N → ℝ) :
    Monotone (sortedVec x) :=
  Tuple.monotone_sort x

/-- Any permutation of $x$ has the same sorted tuple as $x$. -/
@[simp]
theorem sortedVec_comp_perm (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    sortedVec (x ∘ σ) = sortedVec x := by
  have hmono : Monotone (x ∘ ⇑((Tuple.sort (x ∘ σ)).trans σ)) :=
    Tuple.monotone_sort (x ∘ σ)
  exact Tuple.unique_monotone hmono (Tuple.monotone_sort x)

/-- If $x : \mathrm{Fin}\,N \to \mathbb{R}$ is already monotone nondecreasing, its sorted tuple
equals $x$. -/
theorem sortedVec_eq_self_of_monotone {x : Fin N → ℝ} (hx : Monotone x) :
    sortedVec x = x := by
  have hmono : Monotone (x ∘ ⇑(Equiv.refl (Fin N))) := hx
  exact Tuple.unique_monotone (Tuple.monotone_sort x) hmono

/-- Sorting preserves the sample mean: $\overline{x_\circ} = \overline{x}$ (line 401). -/
@[grind =]
theorem sampleMean_sortedVec (x : Fin N → ℝ) :
    sampleMean (sortedVec x) = sampleMean x :=
  sampleMean_comp_equiv (sortPerm x) x

/-- Centering the sorted vector equals permuting the centered vector by `sortPerm x`. -/
theorem centerVec_sortedVec (x : Fin N → ℝ) :
    centerVec (sortedVec x) = centerVec x ∘ sortPerm x :=
  centerVec_comp_equiv (sortPerm x) x

/-- The centered sorted vector $X'_\circ$ coincides with the sorted centered vector $(X')_\circ$. -/
theorem sortedVec_centerVec (x : Fin N → ℝ) :
    sortedVec (centerVec x) = centerVec (sortedVec x) := by
  rw [centerVec_sortedVec]
  refine Tuple.unique_monotone (Tuple.monotone_sort (centerVec x)) ?_
  intro i j hij
  simp only [Function.comp_apply, centerVec_apply]
  exact sub_le_sub_right (monotone_sortedVec x hij) (sampleMean x)

/-- Sorting preserves the sample variance: $\sigma_{X_\circ}^2 = \sigma_X^2$. -/
@[simp, grind =]
theorem sampleVariance_sortedVec (x : Fin N → ℝ) :
    sampleVariance (sortedVec x) = sampleVariance x :=
  sampleVariance_comp_equiv (sortPerm x) x

/-- Sorting preserves the sample standard deviation: $\sigma_{X_\circ} = \sigma_X$. -/
@[simp, grind =]
theorem sampleStdDev_sortedVec (x : Fin N → ℝ) :
    sampleStdDev (sortedVec x) = sampleStdDev x :=
  sampleStdDev_comp_equiv (sortPerm x) x

/-- Two data sequences $x, y : \iota \to \mathbb{R}$ are **comonotone** if
$(x_i - x_j)(y_i - y_j) \ge 0$ for all indices $i, j \in \iota$ (Proposition 3.2, line 379,
and Corollary 3.3, line 429). -/
def IsComonotone {ι : Type*} (x y : ι → ℝ) : Prop :=
  ∀ i j : ι, 0 ≤ (x i - x j) * (y i - y j)

/-- Definitional unfolding of `IsComonotone`. -/
lemma isComonotone_def {ι : Type*} (x y : ι → ℝ) :
    IsComonotone x y ↔ ∀ i j : ι, 0 ≤ (x i - x j) * (y i - y j) := by
  rfl

@[simp, grind =]
lemma isComonotone_iff {ι : Type*} (x y : ι → ℝ) :
    IsComonotone x y ↔ ∀ i j : ι, 0 ≤ (x i - x j) * (y i - y j) := by
  rfl

/-- Symmetry of `IsComonotone`. -/
theorem IsComonotone.symm {ι : Type*} {x y : ι → ℝ} (h : IsComonotone x y) :
    IsComonotone y x :=
  fun i j ↦ by rw [mul_comm]; exact h i j

/-- Every sequence is comonotone with itself. -/
theorem isComonotone_self {ι : Type*} (x : ι → ℝ) :
    IsComonotone x x :=
  fun i j ↦ mul_self_nonneg (x i - x j)

/-- Two real sequences $x, y : \iota \to \mathbb{R}$ satisfy $(x_i - x_j)(y_i - y_j) \ge 0$ for
all $i, j$ if and only if `Monovary x y` holds. -/
theorem isComonotone_iff_monovary {ι : Type*} (x y : ι → ℝ) :
    IsComonotone x y ↔ Monovary x y := by
  constructor
  · intro h i j hy
    by_contra! hx
    have hprod : (x i - x j) * (y i - y j) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hx) (sub_neg.mpr hy)
    exact hprod.not_ge (h i j)
  · intro h i j
    rcases lt_trichotomy (y i) (y j) with hlt | heq | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h hlt)) (sub_nonpos.mpr hlt.le)
    · simp [heq]
    · exact mul_nonneg (sub_nonneg.mpr (h hgt)) (sub_nonneg.mpr hgt.le)

/-- Two monotone sequences on a linearly ordered index type are automatically comonotone
(Section 3, lines 425--426, for cumulative climate variables indexed by time). -/
theorem isComonotone_of_monotone {ι : Type*} [LinearOrder ι] {x y : ι → ℝ}
    (hx : Monotone x) (hy : Monotone y) :
    IsComonotone x y :=
  (isComonotone_iff_monovary x y).mpr (hx.monovary hy)

/-- Centering preserves comonotonicity: $X'$ and $Y'$ are comonotone iff $X$ and $Y$ are
comonotone. -/
theorem isComonotone_centerVec_iff {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    IsComonotone (centerVec x) (centerVec y) ↔ IsComonotone x y := by
  simp only [IsComonotone, centerVec_apply, sub_sub_sub_cancel_right]

/-- The sorted vectors $X_\circ$ and $Y_\circ$ are always comonotone. -/
theorem isComonotone_sortedVec (x y : Fin N → ℝ) :
    IsComonotone (sortedVec x) (sortedVec y) :=
  isComonotone_of_monotone (monotone_sortedVec x) (monotone_sortedVec y)

/-- **Rearrangement inequality for sorted tuples** (proof of Proposition 3.2, line 390):
for any two real tuples $a, b : \mathrm{Fin}\,N \to \mathbb{R}$,
$\sum_{i=1}^N a_i b_i \le \sum_{i=1}^N a_{(i)} b_{(i)}$. -/
theorem sum_mul_le_sum_sortedVec_mul (a b : Fin N → ℝ) :
    ∑ i : Fin N, a i * b i ≤ ∑ i : Fin N, sortedVec a i * sortedVec b i := by
  have hfg : Monovary (sortedVec a) (sortedVec b) :=
    (monotone_sortedVec a).monovary (monotone_sortedVec b)
  let σ : Equiv.Perm (Fin N) := (sortPerm a).trans (sortPerm b).symm
  have hsum : ∑ i : Fin N, a i * b i = ∑ i : Fin N, sortedVec a i * sortedVec b (σ i) := by
    rw [← Equiv.sum_comp (sortPerm a) (fun i ↦ a i * b i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [σ]
  rw [hsum]
  exact hfg.sum_mul_comp_perm_le_sum_mul

/-- **Equality characterization in the rearrangement inequality** (proof of Proposition 3.2,
lines 390--392):
$\sum_{i=1}^N a_i b_i = \sum_{i=1}^N a_{(i)} b_{(i)}$ holds if and only if
$(a_i - a_j)(b_i - b_j) \ge 0$ for all $i, j$ (`IsComonotone a b`). -/
theorem sum_mul_eq_sum_sortedVec_mul_iff_isComonotone (a b : Fin N → ℝ) :
    ∑ i : Fin N, a i * b i = ∑ i : Fin N, sortedVec a i * sortedVec b i ↔ IsComonotone a b := by
  have hfg : Monovary (sortedVec a) (sortedVec b) :=
    (monotone_sortedVec a).monovary (monotone_sortedVec b)
  let σ : Equiv.Perm (Fin N) := (sortPerm a).trans (sortPerm b).symm
  have hsum : ∑ i : Fin N, a i * b i = ∑ i : Fin N, sortedVec a i * sortedVec b (σ i) := by
    rw [← Equiv.sum_comp (sortPerm a) (fun i ↦ a i * b i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [σ]
  have hcomp : sortedVec b ∘ σ = b ∘ sortPerm a := by
    ext i
    simp [sortedVec_def, σ]
  rw [hsum, hfg.sum_mul_comp_perm_eq_sum_mul_iff, hcomp, isComonotone_iff_monovary]
  constructor
  · intro h
    simpa [sortedVec_def, Function.comp_assoc] using h.comp_right (sortPerm a).symm
  · intro h
    exact h.comp_right (sortPerm a)

/-- Rearrangement inequality for centered data sums (proof of Proposition 3.2, lines 394--397):
$\sum_{i=1}^N (x_i - \overline{x})(y_i - \overline{y}) \le
\sum_{i=1}^N (x_{(i)} - \overline{x})(y_{(i)} - \overline{y})$. -/
theorem sum_centerVec_mul_le_sum_centerVec_sortedVec_mul (x y : Fin N → ℝ) :
    ∑ i : Fin N, centerVec x i * centerVec y i ≤
      ∑ i : Fin N, centerVec (sortedVec x) i * centerVec (sortedVec y) i := by
  rw [← sortedVec_centerVec x, ← sortedVec_centerVec y]
  exact sum_mul_le_sum_sortedVec_mul (centerVec x) (centerVec y)

/-- Equality characterization for centered data sums (proof of Proposition 3.2, line 398):
$\sum_{i=1}^N (x_i - \overline{x})(y_i - \overline{y}) =
\sum_{i=1}^N (x_{(i)} - \overline{x})(y_{(i)} - \overline{y})$ iff `IsComonotone x y`. -/
theorem sum_centerVec_mul_eq_sum_centerVec_sortedVec_mul_iff_isComonotone (x y : Fin N → ℝ) :
    ∑ i : Fin N, centerVec x i * centerVec y i =
      ∑ i : Fin N, centerVec (sortedVec x) i * centerVec (sortedVec y) i ↔ IsComonotone x y := by
  rw [← sortedVec_centerVec x, ← sortedVec_centerVec y,
    sum_mul_eq_sum_sortedVec_mul_iff_isComonotone, isComonotone_centerVec_iff]

/-- Sorting increases or preserves sample covariance:
$\mathrm{Cov}_N(X, Y) \le \mathrm{Cov}_N(X_\circ, Y_\circ)$. -/
theorem sampleCovariance_le_sampleCovariance_sortedVec (x y : Fin N → ℝ) :
    sampleCovariance x y ≤ sampleCovariance (sortedVec x) (sortedVec y) := by
  rw [sampleCovariance_eq_sum_centerVec, sampleCovariance_eq_sum_centerVec]
  exact div_le_div_of_nonneg_right (sum_centerVec_mul_le_sum_centerVec_sortedVec_mul x y)
    (Nat.cast_nonneg _)

/-- For $N > 0$, $\mathrm{Cov}_N(X, Y) = \mathrm{Cov}_N(X_\circ, Y_\circ)$ iff
`IsComonotone x y`. -/
theorem sampleCovariance_eq_sampleCovariance_sortedVec_iff_isComonotone [NeZero N]
    (x y : Fin N → ℝ) :
    sampleCovariance x y = sampleCovariance (sortedVec x) (sortedVec y) ↔ IsComonotone x y := by
  have hN : (Fintype.card (Fin N) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [Fintype.card_fin]; exact NeZero.ne N)
  rw [sampleCovariance_eq_sum_centerVec, sampleCovariance_eq_sum_centerVec,
    div_left_inj₀ hN, sum_centerVec_mul_eq_sum_centerVec_sortedVec_mul_iff_isComonotone]

/-- **First inequality of Proposition 3.2 (`\label{prop:sort}`, Equation `\label{eqn:disccorr1}`)**:
$\rho(X, Y) \le \rho(X_\circ, Y_\circ)$. -/
theorem empiricalCorrelation_le_empiricalCorrelation_sortedVec (x y : Fin N → ℝ) :
    empiricalCorrelation x y ≤ empiricalCorrelation (sortedVec x) (sortedVec y) := by
  rw [empiricalCorrelation_def, empiricalCorrelation_def, sampleStdDev_sortedVec,
    sampleStdDev_sortedVec]
  exact div_le_div_of_nonneg_right (sampleCovariance_le_sampleCovariance_sortedVec x y)
    (mul_nonneg (sampleStdDev_nonneg x) (sampleStdDev_nonneg y))

/-- **Equality condition in Proposition 3.2**: for non-constant paired data
with $\sigma_X > 0$ and $\sigma_Y > 0$, $\rho(X, Y) = \rho(X_\circ, Y_\circ)$ holds if and only if
$(x_i - x_j)(y_i - y_j) \ge 0$ for all $i, j$ (`IsComonotone x y`). -/
theorem empiricalCorrelation_eq_empiricalCorrelation_sortedVec_iff_isComonotone
    {x y : Fin N → ℝ} (hx : 0 < sampleStdDev x) (hy : 0 < sampleStdDev y) :
    empiricalCorrelation x y = empiricalCorrelation (sortedVec x) (sortedVec y) ↔
      IsComonotone x y := by
  have : Nonempty (Fin N) :=
    nonempty_of_sampleVariance_pos ((sampleStdDev_pos_iff_sampleVariance_pos x).mp hx)
  have : NeZero N := ⟨Fin.pos_iff_nonempty.mpr inferInstance |>.ne'⟩
  have hσ : sampleStdDev x * sampleStdDev y ≠ 0 := mul_ne_zero hx.ne' hy.ne'
  rw [empiricalCorrelation_def, empiricalCorrelation_def, sampleStdDev_sortedVec,
    sampleStdDev_sortedVec, div_left_inj₀ hσ,
    sampleCovariance_eq_sampleCovariance_sortedVec_iff_isComonotone]

/-- Sorting decreases or preserves `centeredRMSE`:
$E(X'_\circ, Y'_\circ) \le E(X', Y')$. -/
theorem centeredRMSE_sortedVec_le_centeredRMSE (x y : Fin N → ℝ) :
    centeredRMSE (sortedVec x) (sortedVec y) ≤ centeredRMSE x y := by
  have hsq : centeredRMSE (sortedVec x) (sortedVec y) ^ 2 ≤ centeredRMSE x y ^ 2 := by
    rw [centeredRMSE_sq_eq_add_sub_two_mul_sampleCovariance,
      centeredRMSE_sq_eq_add_sub_two_mul_sampleCovariance,
      sampleStdDev_sortedVec, sampleStdDev_sortedVec]
    linarith [sampleCovariance_le_sampleCovariance_sortedVec x y]
  exact le_of_sq_le_sq hsq (centeredRMSE_nonneg x y)

/-- When $X$ and $Y$ are comonotone, sorting leaves `centeredRMSE` unchanged:
$E(X'_\circ, Y'_\circ) = E(X', Y')$. -/
theorem centeredRMSE_sortedVec_eq_of_isComonotone {x y : Fin N → ℝ} (h : IsComonotone x y) :
    centeredRMSE (sortedVec x) (sortedVec y) = centeredRMSE x y := by
  have hcov : sampleCovariance (sortedVec x) (sortedVec y) = sampleCovariance x y := by
    rw [sampleCovariance_eq_sum_centerVec, sampleCovariance_eq_sum_centerVec,
      ((sum_centerVec_mul_eq_sum_centerVec_sortedVec_mul_iff_isComonotone x y).mpr h).symm]
  have hsq : centeredRMSE (sortedVec x) (sortedVec y) ^ 2 = centeredRMSE x y ^ 2 := by
    rw [centeredRMSE_sq_eq_add_sub_two_mul_sampleCovariance,
      centeredRMSE_sq_eq_add_sub_two_mul_sampleCovariance,
      sampleStdDev_sortedVec, sampleStdDev_sortedVec, hcov]
  nlinarith [centeredRMSE_nonneg (sortedVec x) (sortedVec y), centeredRMSE_nonneg x y]

end SortingAndComonotonicity

/-! ### 2. Empirical Measure Step-Function Quantiles and Proof of Proposition 3.2 -/

section EmpiricalQuantileStepFunction

variable {N : ℕ} [NeZero N]

/-- The empirical probability measure
$\mu_X = \frac{1}{N} \sum_{i=1}^N \delta_{x_i}$ of a sample $X : \mathrm{Fin}\,N \to \mathbb{R}$
(`TauCeti.Probability.empiricalMeasureOfFintype x`). -/
def sampleEmpiricalMeasure (x : Fin N → ℝ) : Measure ℝ :=
  (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)

/-- Definitional unfolding of `sampleEmpiricalMeasure`. -/
lemma sampleEmpiricalMeasure_def (x : Fin N → ℝ) :
    sampleEmpiricalMeasure x =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) := by
  rfl

/-- Bridge identifying `sampleEmpiricalMeasure x` with the canonical
`TauCeti.WassersteinSpace 2 ℝ` embedding `MeasureTheory.empiricalMeasureToWassersteinSpace 2 x`. -/
theorem sampleEmpiricalMeasure_eq_coe_empiricalMeasureToWassersteinSpace (x : Fin N → ℝ) :
    sampleEmpiricalMeasure x =
      ((MeasureTheory.empiricalMeasureToWassersteinSpace 2 x : ProbabilityMeasure ℝ) :
        Measure ℝ) := by
  rw [sampleEmpiricalMeasure_def, MeasureTheory.coe_empiricalMeasureToWassersteinSpace]

/-- `sampleEmpiricalMeasure x` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureSampleEmpiricalMeasure (x : Fin N → ℝ) :
    IsProbabilityMeasure (sampleEmpiricalMeasure x) := by
  rw [sampleEmpiricalMeasure_def]
  infer_instance

/-- Every empirical measure $\mu_X$ on $\mathrm{Fin}\,N$ belongs to $\mathcal{P}_2(\mathbb{R})$. -/
theorem hasFiniteMoment_two_sampleEmpiricalMeasure (x : Fin N → ℝ) :
    TauCeti.HasFiniteMoment 2 (sampleEmpiricalMeasure x) := by
  obtain ⟨s, hs⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype x
  exact TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : ℝ) hs

/-- Permuting a sample leaves its empirical measure unchanged:
$\mu_{X \circ \sigma} = \mu_X$. -/
@[simp]
theorem sampleEmpiricalMeasure_comp_perm (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    sampleEmpiricalMeasure (x ∘ σ) = sampleEmpiricalMeasure x := by
  rw [sampleEmpiricalMeasure_def, sampleEmpiricalMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ x]

/-- Sorting a sample leaves its empirical measure unchanged:
$\mu_{X_\circ} = \mu_X$. -/
@[simp]
theorem sampleEmpiricalMeasure_sortedVec (x : Fin N → ℝ) :
    sampleEmpiricalMeasure (sortedVec x) = sampleEmpiricalMeasure x :=
  sampleEmpiricalMeasure_comp_perm x (sortPerm x)

/-- Equation (line 401) in Proposition 3.2: the mean of the empirical measure $\mu_X$ equals the
sample mean $\overline{x} = \overline{x_\circ}$. -/
@[simp, grind =]
theorem measureMean_sampleEmpiricalMeasure (x : Fin N → ℝ) :
    measureMean (sampleEmpiricalMeasure x) = sampleMean x := by
  rw [measureMean_def, sampleEmpiricalMeasure_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype (f := fun y : ℝ ↦ y)
      continuous_id'.stronglyMeasurable,
    sampleMean_apply, smul_eq_mul, inv_mul_eq_div]

/-- The variance of the empirical measure $\mu_X$ equals the sample variance $\sigma_X^2$. -/
@[simp, grind =]
theorem measureVariance_sampleEmpiricalMeasure (x : Fin N → ℝ) :
    measureVariance (sampleEmpiricalMeasure x) = sampleVariance x := by
  rw [measureVariance_def, measureMean_sampleEmpiricalMeasure, sampleEmpiricalMeasure_def,
    TauCeti.Probability.integral_empiricalMeasureOfFintype
      (f := fun y : ℝ ↦ (y - sampleMean x) ^ 2)
      ((continuous_id'.sub continuous_const).pow 2).stronglyMeasurable,
    sampleVariance_def, sampleCentralMoment_def, smul_eq_mul, inv_mul_eq_div]

/-- The standard deviation of the empirical measure $\mu_X$ equals the sample standard deviation
$\sigma_X = \sigma_{X_\circ}$. -/
@[simp, grind =]
theorem measureStdDev_sampleEmpiricalMeasure (x : Fin N → ℝ) :
    measureStdDev (sampleEmpiricalMeasure x) = sampleStdDev x := by
  rw [measureStdDev_def, measureVariance_sampleEmpiricalMeasure, sampleStdDev_def]

/-- Cumulative distribution function of $\mu_X$ expressed via the sorted tuple $X_\circ$:
$F_{\mu_X}(z) = \frac{1}{N} \#\{i \in \mathrm{Fin}\,N \mid x_{(i)} \le z\}$. -/
theorem cdf_sampleEmpiricalMeasure_eq_card_filter_sortedVec (x : Fin N → ℝ) (z : ℝ) :
    cdf (sampleEmpiricalMeasure x) z =
      ((Finset.univ.filter fun i : Fin N ↦ sortedVec x i ≤ z).card : ℝ) / (N : ℝ) := by
  classical
  rw [← sampleEmpiricalMeasure_sortedVec x]
  change empiricalCdfOfFintype (sortedVec x) z = _
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin, inv_mul_eq_div]
  congr 1
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, Finset.sum_boole]

/-- **Step-function representation of the empirical quantile function** (proof of Proposition 3.2,
lines 405--408): for each $k \in \mathrm{Fin}\,N$ and each level
$t \in \left(\frac{k}{N}, \frac{k + 1}{N}\right]$ with $t < 1$,
$F_{\mu_X}^{-1}(t) = x_{(k)}$. -/
theorem quantile_sampleEmpiricalMeasure_of_mem_Ioc (x : Fin N → ℝ) (k : Fin N) {t : ℝ}
    (ht_low : (k : ℝ) / (N : ℝ) < t) (ht_high : t ≤ ((k : ℝ) + 1) / (N : ℝ)) (ht1 : t < 1) :
    (sampleEmpiricalMeasure x).quantile t = sortedVec x k := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have ht0 : 0 < t := (div_nonneg (Nat.cast_nonneg k) hN_pos.le).trans_lt ht_low
  have hkt : (k : ℝ) < t * (N : ℝ) := (div_lt_iff₀ hN_pos).mp ht_low
  have htk1 : t * (N : ℝ) ≤ (k : ℝ) + 1 := (le_div_iff₀ hN_pos).mp ht_high
  have hiff : ∀ z : ℝ, (sampleEmpiricalMeasure x).quantile t ≤ z ↔ sortedVec x k ≤ z := by
    intro z
    rw [Measure.quantile_le_iff (sampleEmpiricalMeasure x) ht0 ht1,
      cdf_sampleEmpiricalMeasure_eq_card_filter_sortedVec, le_div_iff₀ hN_pos,
      ← Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_sortedVec x)]
    set c : ℕ := (Finset.univ.filter fun i : Fin N ↦ sortedVec x i ≤ z).card
    constructor
    · intro htc
      have hkc : (k : ℝ) < (c : ℝ) := hkt.trans_le htc
      exact Nat.cast_lt.mp hkc
    · intro hkc
      have hkc1 : (k : ℕ) + 1 ≤ c := Nat.succ_le_of_lt hkc
      have hkc1_real : (k : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hkc1
      exact htk1.trans hkc1_real
  exact le_antisymm ((hiff (sortedVec x k)).mpr le_rfl)
    ((hiff ((sampleEmpiricalMeasure x).quantile t)).mp le_rfl)

/-- **Step-function representation of the centered empirical quantile function** (proof of
Proposition 3.2, lines 403--409): for each $k \in \mathrm{Fin}\,N$ and each level
$t \in \left(\frac{k}{N}, \frac{k + 1}{N}\right]$ with $t < 1$,
$\widetilde{F}_{\mu_X}^{-1}(t) = x_{(k)} - \overline{x_\circ} = (X'_\circ)_k$. -/
theorem centeredQuantile_sampleEmpiricalMeasure_of_mem_Ioc (x : Fin N → ℝ) (k : Fin N) {t : ℝ}
    (ht_low : (k : ℝ) / (N : ℝ) < t) (ht_high : t ≤ ((k : ℝ) + 1) / (N : ℝ)) (ht1 : t < 1) :
    centeredQuantile (sampleEmpiricalMeasure x) t = centerVec (sortedVec x) k := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have ht0 : 0 < t := (div_nonneg (Nat.cast_nonneg k) hN_pos.le).trans_lt ht_low
  rw [centeredQuantile_eq_sub_measureMean (sampleEmpiricalMeasure x) ht0 ht1,
    quantile_sampleEmpiricalMeasure_of_mem_Ioc x k ht_low ht_high ht1,
    measureMean_sampleEmpiricalMeasure, ← sampleMean_sortedVec x, centerVec_apply]

private lemma setIntegral_Ioo_prefix_eq_sum_range {H : ℝ → ℝ} (c : ℕ → ℝ) (m : ℕ)
    (hH : IntegrableOn H (Ioo (0 : ℝ) ((m : ℝ) / (N : ℝ))))
    (hc : ∀ k < m, ∀ t ∈ Ioo ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)), H t = c k) :
    ∫ t in Ioo (0 : ℝ) ((m : ℝ) / (N : ℝ)), H t =
      (∑ k ∈ Finset.range m, c k) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  induction m with
  | zero =>
    simp
  | succ m ih =>
    push_cast at hH ⊢
    set a : ℝ := (m : ℝ) / (N : ℝ)
    set b : ℝ := ((m : ℝ) + 1) / (N : ℝ)
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg m) hN_pos.le
    have hab : a < b := by
      dsimp [a, b]
      exact div_lt_div_of_pos_right (by linarith) hN_pos
    have hsub1 : Ioo (0 : ℝ) a ⊆ Ioo (0 : ℝ) b := Ioo_subset_Ioo_right hab.le
    have hsub2 : Ioo a b ⊆ Ioo (0 : ℝ) b := Ioo_subset_Ioo_left ha0
    have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ioo a b) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ (ht1.2.trans ht2.1).false
    have hae_union : (Ioo (0 : ℝ) a ∪ Ioo a b : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) b := by
      have hdiff : Ioo (0 : ℝ) b \ (Ioo (0 : ℝ) a ∪ Ioo a b) ⊆ {a} := by
        intro t ⟨⟨ht0, htb⟩, hnot⟩
        simp only [mem_union, mem_Ioo, not_or, not_and] at hnot
        have h1 : a ≤ t := le_of_not_gt (hnot.1 ht0)
        have h2 : t ≤ a := le_of_not_gt fun hat ↦ (hnot.2 hat) htb
        exact mem_singleton_iff.mpr (le_antisymm h2 h1)
      have hnull1 : volume ((Ioo (0 : ℝ) a ∪ Ioo a b) \ Ioo (0 : ℝ) b) = 0 := by
        rw [sdiff_eq_empty.mpr (union_subset hsub1 hsub2), measure_empty]
      have hnull2 : volume (Ioo (0 : ℝ) b \ (Ioo (0 : ℝ) a ∪ Ioo a b)) = 0 :=
        measure_mono_null hdiff (measure_singleton a)
      exact ae_eq_set.mpr ⟨hnull1, hnull2⟩
    have hsplit : ∫ t in Ioo (0 : ℝ) b, H t =
        (∫ t in Ioo (0 : ℝ) a, H t) + ∫ t in Ioo a b, H t := by
      rw [← setIntegral_congr_set hae_union,
        setIntegral_union hdisj measurableSet_Ioo (hH.mono_set hsub1) (hH.mono_set hsub2)]
    have hpiece : ∫ t in Ioo a b, H t = c m / (N : ℝ) := by
      have hcongr : ∫ t in Ioo a b, H t = ∫ _t in Ioo a b, c m :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hc m (Nat.lt_succ_self m) t ht
      have hlen : b - a = 1 / (N : ℝ) := by
        dsimp [a, b]
        ring
      rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), hlen, smul_eq_mul, one_div_mul_eq_div]
    rw [hsplit, ih (hH.mono_set hsub1) (fun k hk ↦ hc k (Nat.lt_succ_of_lt hk)),
      hpiece, Finset.sum_range_succ, add_div]

private lemma setIntegral_Ioo_zero_one_eq_sum_fin {H : ℝ → ℝ}
    (hH : IntegrableOn H (Ioo (0 : ℝ) 1)) (c : Fin N → ℝ)
    (hc : ∀ (k : Fin N) (t : ℝ),
      t ∈ Ioo ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) → H t = c k) :
    ∫ t in Ioo (0 : ℝ) 1, H t = (∑ k : Fin N, c k) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 : (1 : ℝ) = (N : ℝ) / (N : ℝ) := (div_self hN_ne).symm
  let cNat : ℕ → ℝ := fun k ↦ if hk : k < N then c ⟨k, hk⟩ else 0
  have hsum_eq : ∑ k ∈ Finset.range N, cNat k = ∑ k : Fin N, c k := by
    rw [← Fin.sum_univ_eq_sum_range cNat N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [cNat, k.isLt]
  have hInt : IntegrableOn H (Ioo (0 : ℝ) ((N : ℝ) / (N : ℝ))) := by
    rwa [← h1]
  have hmain := setIntegral_Ioo_prefix_eq_sum_range (N := N) cNat N hInt
    (fun k hk t ht ↦ by
      simp only [cNat, hk, ↓reduceDIte]
      exact hc ⟨k, hk⟩ t ht)
  rwa [← h1, hsum_eq] at hmain

/-- **Inner-product identity in the proof of Proposition 3.2 (`\label{prop:sort}`, line 413)**:
$\langle \widetilde{F}_{\mu_X}^{-1}, \widetilde{G}_{\nu_Y}^{-1} \rangle_{L^2(0, 1)} =
\frac{1}{N} \langle X'_\circ, Y'_\circ \rangle_{\ell^2(N)} = \mathrm{Cov}_N(X_\circ, Y_\circ)$. -/
theorem quantileCovariance_sampleEmpiricalMeasure (x y : Fin N → ℝ) :
    quantileCovariance (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) =
      sampleCovariance (sortedVec x) (sortedVec y) := by
  have hInt : IntegrableOn
      (fun t ↦ centeredQuantile (sampleEmpiricalMeasure x) t *
        centeredQuantile (sampleEmpiricalMeasure y) t) (Ioo (0 : ℝ) 1) := by
    change Integrable _ (volume.restrict (Ioo (0 : ℝ) 1))
    exact (memLp_centeredQuantile_of_hasFiniteMoment_two
      (hasFiniteMoment_two_sampleEmpiricalMeasure x)).integrable_mul
      (memLp_centeredQuantile_of_hasFiniteMoment_two
        (hasFiniteMoment_two_sampleEmpiricalMeasure y))
  rw [quantileCovariance_def, sampleCovariance_eq_sum_centerVec, Fintype.card_fin]
  refine setIntegral_Ioo_zero_one_eq_sum_fin hInt
    (fun k ↦ centerVec (sortedVec x) k * centerVec (sortedVec y) k) fun k t ht ↦ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hk1_le : ((k : ℝ) + 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  have ht1 : t < 1 := ht.2.trans_le hk1_le
  rw [centeredQuantile_sampleEmpiricalMeasure_of_mem_Ioc x k ht.1 ht.2.le ht1,
    centeredQuantile_sampleEmpiricalMeasure_of_mem_Ioc y k ht.1 ht.2.le ht1]

/-- **Second equality of Proposition 3.2 (`\label{prop:sort}`, Equation `\label{eqn:disccorr1}`)**:
$\rho(X_\circ, Y_\circ) = \rho_q(\mu_X, \nu_Y)$. -/
theorem quantileCorr_sampleEmpiricalMeasure (x y : Fin N → ℝ) :
    quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) =
      empiricalCorrelation (sortedVec x) (sortedVec y) := by
  rw [quantileCorr_def, empiricalCorrelation_def,
    quantileCovariance_sampleEmpiricalMeasure,
    measureStdDev_sampleEmpiricalMeasure, measureStdDev_sampleEmpiricalMeasure,
    sampleStdDev_sortedVec, sampleStdDev_sortedVec]

/-- **Proposition 3.2 (`\label{prop:sort}`, Equation `\label{eqn:disccorr1}`)**:
for any paired data $X, Y : \mathrm{Fin}\,N \to \mathbb{R}$,
$\rho(X, Y) \le \rho(X_\circ, Y_\circ) = \rho_q(\mu_X, \nu_Y)$. -/
theorem empiricalCorrelation_le_quantileCorr_sampleEmpiricalMeasure (x y : Fin N → ℝ) :
    empiricalCorrelation x y ≤
      quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) := by
  rw [quantileCorr_sampleEmpiricalMeasure]
  exact empiricalCorrelation_le_empiricalCorrelation_sortedVec x y

/-- **Equality characterization in Proposition 3.2 (`\label{prop:sort}`, lines 377--379)**:
for non-constant paired data with $\sigma_X > 0$ and $\sigma_Y > 0$,
$\rho(X, Y) = \rho_q(\mu_X, \nu_Y)$ holds if and only if $(x_i - x_j)(y_i - y_j) \ge 0$ for all
$i, j$ (`IsComonotone x y`). -/
theorem empiricalCorrelation_eq_quantileCorr_sampleEmpiricalMeasure_iff_isComonotone
    {x y : Fin N → ℝ} (hx : 0 < sampleStdDev x) (hy : 0 < sampleStdDev y) :
    empiricalCorrelation x y =
      quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) ↔
      IsComonotone x y := by
  rw [quantileCorr_sampleEmpiricalMeasure]
  exact empiricalCorrelation_eq_empiricalCorrelation_sortedVec_iff_isComonotone hx hy

/-- **Permutation-maximization form of Proposition 3.2 (lines 160--161 and 657)**:
the quantile correlation coefficient $\rho_q(\mu_X, \nu_Y)$ bounds the product-moment correlation
$\rho(X \circ \pi_1, Y \circ \pi_2)$ for every pair of permutations $\pi_1, \pi_2 \in S_N$, and
attains this maximum at $\pi_1 = \mathrm{sortPerm}\,X$, $\pi_2 = \mathrm{sortPerm}\,Y$. -/
theorem empiricalCorrelation_comp_perm_le_quantileCorr_sampleEmpiricalMeasure
    (x y : Fin N → ℝ) (π₁ π₂ : Equiv.Perm (Fin N)) :
    empiricalCorrelation (x ∘ π₁) (y ∘ π₂) ≤
      quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) := by
  simpa only [sampleEmpiricalMeasure_comp_perm] using
    empiricalCorrelation_le_quantileCorr_sampleEmpiricalMeasure (x ∘ π₁) (y ∘ π₂)

/-- Attainment of the permutation maximum in Proposition 3.2 (`\label{prop:sort}`,
lines 160--161 and 657):
$\rho(X \circ \mathrm{sortPerm}\,X, Y \circ \mathrm{sortPerm}\,Y) = \rho_q(\mu_X, \nu_Y)$. -/
theorem empiricalCorrelation_sortPerm (x y : Fin N → ℝ) :
    empiricalCorrelation (x ∘ sortPerm x) (y ∘ sortPerm y) =
      quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) := by
  rw [← sortedVec_def, ← sortedVec_def, quantileCorr_sampleEmpiricalMeasure]

/-- **Maximum over all support permutations** (lines 160--161 and 657):
$\rho_q(\mu_X, \nu_Y)$ is the greatest value of $\rho(X \circ \pi_1, Y \circ \pi_2)$ over all
pairs of permutations $(\pi_1, \pi_2) \in S_N \times S_N$. -/
theorem isGreatest_empiricalCorrelation_perm (x y : Fin N → ℝ) :
    IsGreatest
      (Set.range fun p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦
        empiricalCorrelation (x ∘ p.1) (y ∘ p.2))
      (quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y)) :=
  ⟨⟨(sortPerm x, sortPerm y), empiricalCorrelation_sortPerm x y⟩, by
    rintro _ ⟨⟨π₁, π₂⟩, rfl⟩
    exact empiricalCorrelation_comp_perm_le_quantileCorr_sampleEmpiricalMeasure x y π₁ π₂⟩

/-- **Supremum over all support permutations** (lines 160--161 and 657):
$\sup_{\pi_1, \pi_2 \in S_N} \rho(X \circ \pi_1, Y \circ \pi_2) = \rho_q(\mu_X, \nu_Y)$. -/
theorem sSup_empiricalCorrelation_perm (x y : Fin N → ℝ) :
    sSup (Set.range fun p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦
        empiricalCorrelation (x ∘ p.1) (y ∘ p.2)) =
      quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) :=
  (isGreatest_empiricalCorrelation_perm x y).csSup_eq

/-- **Squared $2$-Wasserstein distance of empirical measures**:
$W_2^2(\mu_X, \nu_Y) = \frac{1}{N} \sum_{i=1}^N (x_{(i)} - y_{(i)})^2$. -/
theorem wassersteinDist2_sampleEmpiricalMeasure_sq (x y : Fin N → ℝ) :
    wassersteinDist2 (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) ^ 2 =
      (∑ i : Fin N, (sortedVec x i - sortedVec y i) ^ 2) / (N : ℝ) := by
  have hx := hasFiniteMoment_two_sampleEmpiricalMeasure x
  have hy := hasFiniteMoment_two_sampleEmpiricalMeasure y
  rw [wassersteinDist2_sq_eq_integral_quantile_sub_sq hx hy]
  have hInt : IntegrableOn
      (fun t ↦ ((sampleEmpiricalMeasure x).quantile t -
        (sampleEmpiricalMeasure y).quantile t) ^ 2) (Ioo (0 : ℝ) 1) := by
    change Integrable _ (volume.restrict (Ioo (0 : ℝ) 1))
    exact ((memLp_quantile_of_hasFiniteMoment_two hx).sub
      (memLp_quantile_of_hasFiniteMoment_two hy)).integrable_sq
  refine setIntegral_Ioo_zero_one_eq_sum_fin hInt
    (fun k ↦ (sortedVec x k - sortedVec y k) ^ 2) fun k t ht ↦ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hk1_le : ((k : ℝ) + 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  have ht1 : t < 1 := ht.2.trans_le hk1_le
  rw [quantile_sampleEmpiricalMeasure_of_mem_Ioc x k ht.1 ht.2.le ht1,
    quantile_sampleEmpiricalMeasure_of_mem_Ioc y k ht.1 ht.2.le ht1]

/-- **Second main identity of Proposition 3.2 (`\label{prop:sort}`, lines 382 and 416--419)**:
the centered $2$-Wasserstein distance between the empirical measures $\mu_X$ and $\nu_Y$ equals
the centered RMSE of the sorted data sequences:
$W_2(\widetilde{\mu}_X, \widetilde{\nu}_Y) = E(X'_\circ, Y'_\circ)$. -/
theorem wassersteinDist2_centeredMeasure_sampleEmpiricalMeasure (x y : Fin N → ℝ) :
    wassersteinDist2 (centeredMeasure (sampleEmpiricalMeasure x))
      (centeredMeasure (sampleEmpiricalMeasure y)) =
      centeredRMSE (sortedVec x) (sortedVec y) := by
  have hsq :
      wassersteinDist2 (centeredMeasure (sampleEmpiricalMeasure x))
        (centeredMeasure (sampleEmpiricalMeasure y)) ^ 2 =
        centeredRMSE (sortedVec x) (sortedVec y) ^ 2 := by
    rw [wassersteinDist2_centeredMeasure_sq_eq_add_sub_two_mul_quantileCovariance
        (hasFiniteMoment_two_sampleEmpiricalMeasure x)
        (hasFiniteMoment_two_sampleEmpiricalMeasure y),
      centeredRMSE_sq_eq_add_sub_two_mul_sampleCovariance,
      measureStdDev_sampleEmpiricalMeasure, measureStdDev_sampleEmpiricalMeasure,
      sampleStdDev_sortedVec, sampleStdDev_sortedVec,
      quantileCovariance_sampleEmpiricalMeasure]
  have h1 := wassersteinDist2_nonneg (centeredMeasure (sampleEmpiricalMeasure x))
    (centeredMeasure (sampleEmpiricalMeasure y))
  have h2 := centeredRMSE_nonneg (sortedVec x) (sortedVec y)
  nlinarith

/-- Canonical `TauCeti.WassersteinSpace 2 ℝ` form of Proposition 3.2:
the metric distance between centered empirical measures in $\mathcal{P}_2(\mathbb{R})$ equals
$E(X'_\circ, Y'_\circ)$. -/
theorem dist_centeredWasserstein_empiricalMeasure_eq (x y : Fin N → ℝ) :
    dist (centeredWasserstein (MeasureTheory.empiricalMeasureToWassersteinSpace 2 x))
      (centeredWasserstein (MeasureTheory.empiricalMeasureToWassersteinSpace 2 y)) =
      centeredRMSE (sortedVec x) (sortedVec y) := by
  rw [← wassersteinDist2_centeredMeasure_eq_dist,
    ← sampleEmpiricalMeasure_eq_coe_empiricalMeasureToWassersteinSpace x,
    ← sampleEmpiricalMeasure_eq_coe_empiricalMeasureToWassersteinSpace y,
    wassersteinDist2_centeredMeasure_sampleEmpiricalMeasure]

/-! ### 3. Corollary 3.3: Comonotone Recovery of the Classical Taylor Diagram -/

/-- **Corollary 3.3 (`\label{WTaylorAsTayloe}`, lines 424--430)**:
if the data sequences $X = (x_i)_{i=1}^N$ and $Y = (y_i)_{i=1}^N$ are comonotone
($(x_i - x_j)(y_i - y_j) \ge 0$ for all $i, j$), then the Wasserstein-Taylor diagram recovers the
classical Taylor diagram:
1. $\rho_q(\mu_X, \nu_Y) = \rho(X, Y)$,
2. $W_2(\widetilde{\mu}_X, \widetilde{\nu}_Y) = E(X', Y')$,
3. $\sigma_{\mu_X} = \sigma_X$ and $\sigma_{\nu_Y} = \sigma_Y$. -/
theorem wasserstein_taylor_recovers_taylor_of_isComonotone {x y : Fin N → ℝ}
    (h : IsComonotone x y) :
    quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) =
      empiricalCorrelation x y ∧
    wassersteinDist2 (centeredMeasure (sampleEmpiricalMeasure x))
      (centeredMeasure (sampleEmpiricalMeasure y)) = centeredRMSE x y ∧
    measureStdDev (sampleEmpiricalMeasure x) = sampleStdDev x ∧
    measureStdDev (sampleEmpiricalMeasure y) = sampleStdDev y := by
  have hcov : sampleCovariance (sortedVec x) (sortedVec y) = sampleCovariance x y :=
    ((sampleCovariance_eq_sampleCovariance_sortedVec_iff_isComonotone x y).mpr h).symm
  refine ⟨?_, ?_, measureStdDev_sampleEmpiricalMeasure x, measureStdDev_sampleEmpiricalMeasure y⟩
  · rw [quantileCorr_sampleEmpiricalMeasure, empiricalCorrelation_def, empiricalCorrelation_def,
      sampleStdDev_sortedVec, sampleStdDev_sortedVec, hcov]
  · rw [wassersteinDist2_centeredMeasure_sampleEmpiricalMeasure,
      centeredRMSE_sortedVec_eq_of_isComonotone h]

/-- Angle recovery in Corollary 3.3: when $X$ and $Y$ are comonotone,
the quantile angle coincides with the classical Taylor azimuthal angle. -/
theorem quantileAngle_sampleEmpiricalMeasure_eq_taylorAngle_of_isComonotone {x y : Fin N → ℝ}
    (h : IsComonotone x y) :
    quantileAngle (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) = taylorAngle x y := by
  rw [quantileAngle_def, taylorAngle_def,
    (wasserstein_taylor_recovers_taylor_of_isComonotone h).1]

/-- **Necessity and sufficiency for Corollary 3.3**:
for non-constant data with $\sigma_X > 0$ and $\sigma_Y > 0$, the Wasserstein-Taylor diagram
coincides with the classical Taylor diagram ($\rho_q(\mu_X, \nu_Y) = \rho(X, Y)$ and
$W_2(\widetilde{\mu}_X, \widetilde{\nu}_Y) = E(X', Y')$) if and only if $X$ and $Y$ are
comonotone. -/
theorem wasserstein_taylor_recovers_taylor_iff_isComonotone {x y : Fin N → ℝ}
    (hx : 0 < sampleStdDev x) (hy : 0 < sampleStdDev y) :
    (quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) =
        empiricalCorrelation x y ∧
      wassersteinDist2 (centeredMeasure (sampleEmpiricalMeasure x))
        (centeredMeasure (sampleEmpiricalMeasure y)) = centeredRMSE x y) ↔
      IsComonotone x y := by
  constructor
  · rintro ⟨hcorr, -⟩
    exact (empiricalCorrelation_eq_quantileCorr_sampleEmpiricalMeasure_iff_isComonotone hx hy).mp
      hcorr.symm
  · intro h
    obtain ⟨h1, h2, -, -⟩ := wasserstein_taylor_recovers_taylor_of_isComonotone h
    exact ⟨h1, h2⟩

/-- **Cumulative climate time-series specialization of Corollary 3.3 (lines 425--426 and 661)**:
if two time-indexed cumulative climate sequences $X, Y : \mathrm{Fin}\,N \to \mathbb{R}$ are both
nondecreasing (`Monotone x` and `Monotone y`), then the Wasserstein-Taylor diagram recovers the
classical Taylor diagram. -/
theorem wasserstein_taylor_recovers_taylor_of_monotone {x y : Fin N → ℝ}
    (hx : Monotone x) (hy : Monotone y) :
    quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) =
      empiricalCorrelation x y ∧
    wassersteinDist2 (centeredMeasure (sampleEmpiricalMeasure x))
      (centeredMeasure (sampleEmpiricalMeasure y)) = centeredRMSE x y ∧
    measureStdDev (sampleEmpiricalMeasure x) = sampleStdDev x ∧
    measureStdDev (sampleEmpiricalMeasure y) = sampleStdDev y :=
  wasserstein_taylor_recovers_taylor_of_isComonotone (isComonotone_of_monotone hx hy)

/-- Angle recovery for nondecreasing cumulative climate time series (Corollary 3.3). -/
theorem quantileAngle_sampleEmpiricalMeasure_eq_taylorAngle_of_monotone {x y : Fin N → ℝ}
    (hx : Monotone x) (hy : Monotone y) :
    quantileAngle (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) = taylorAngle x y :=
  quantileAngle_sampleEmpiricalMeasure_eq_taylorAngle_of_isComonotone
    (isComonotone_of_monotone hx hy)

end EmpiricalQuantileStepFunction

end Papers.arxiv_2609_17950

end
