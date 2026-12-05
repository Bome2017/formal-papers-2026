module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dmitriy Kompaneets,
"A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a
Trade-Off Triangle for Scalar Summaries", arXiv:2606.11222 (v1),
https://arxiv.org/abs/2606.11222.
Original paper copyright (c) 2026 Dmitriy Kompaneets, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Statistics.MultipleTesting.StepUp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The Trade-Off Triangle (Refuted) and Two Recommended Composite Scalars

This module formalizes **Section 6** ("The No-Go Theorem: Trade-Off Triangle", lines 168–225) and
**Section 7** ("Two Recommended Scalars", lines 226–257) of Kompaneets (`arXiv:2606.11222v1`),
proved under standard Lean axioms.

Section 6 considers the parametric scalar family
$S(T; \Phi) = \Phi(\varphi_N(N(T); \mathcal{R}), \varphi_B(B(T); \mathcal{R}),
\varphi_I(I(T); \mathcal{R}))$ with per-coordinate min-max ($\varphi^{\mathrm{mm}}$) and rank
($\varphi^{\mathrm{r}}$) normalizations, and defines analytic stability `(A)`, ordinal robustness
`(O)` (bootstrap pass rate and Benjamini–Hochberg correction at $\alpha = 0.05$ via canonical
`Statistics.bhCount`), and shared-reference cross-representation comparability `(R)` (Spearman
rank correlation and linear CKA).

Theorem 2 (`\label{thm:nogo}`, lines 188–202) claims that for any $\varepsilon_A < 1/2$ and
$\delta_A, \delta_O, \delta_R \in (0, 1/2)$, no scalar in $\{S(\cdot; \Phi)\}$ satisfies more
than one of `(A)`, `(O)`, `(R)` on all non-degenerate benchmarks. We formally refute Theorem 2 via
strictly increasing affine compression $\Phi_\eta(u, v, w) = (1 - \eta) + \eta\,\Phi_0(u, v, w)$
with $\eta = \min(\varepsilon_A / 2, \delta_A)$ (`refute_tradeOffTriangle_noGo`), exhibit a
concrete non-degenerate benchmark where `S_rank` post-composed with `affineCompressPhi` satisfies
`(A) ∧ (O) ∧ (R)` simultaneously (`tradeOffTriangle_counterexample_nonvacuous`), and refute
line 195's claim that min-max (up to affine rescaling) is the only Lipschitz reference-parameterized
normalization (`exists_nonAffine_strictMono_lipschitz_refNorm`). All sound normalization mechanisms
and Section 7 composite scalars $S_{\mathrm{minmax}} \in [0, 1]$, $S_{\mathrm{rank}} \in
(\varepsilon, 1]$, and recommended parameters are proved.

## Formalization Notes

Theorem 2 (`\label{thm:nogo}`, lines 188–202) and the Lipschitz uniqueness claim in its proof
(line 195) are refuted under standard Lean axioms; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_11222

open Matrix

/-! ### Per-Coordinate Min-Max Normalization -/

/-- Per-coordinate min-max normalization $(x - r_{\min}) / (r_{\max} - r_{\min})$. -/
def minMaxNorm (rMin rMax x : ℝ) : ℝ :=
  (x - rMin) / (rMax - rMin)

/-- Unfolding lemma for `minMaxNorm`. -/
theorem minMaxNorm_def (rMin rMax x : ℝ) :
    minMaxNorm rMin rMax x = (x - rMin) / (rMax - rMin) := by rfl

/-- Per-coordinate min-max normalization against a nonempty finite reference set $\mathcal{R}$. -/
def minMaxNormFinset (R : Finset ℝ) (hR : R.Nonempty) (x : ℝ) : ℝ :=
  minMaxNorm (R.min' hR) (R.max' hR) x

/-- Unfolding lemma for `minMaxNormFinset`. -/
theorem minMaxNormFinset_def (R : Finset ℝ) (hR : R.Nonempty) (x : ℝ) :
    minMaxNormFinset R hR x = minMaxNorm (R.min' hR) (R.max' hR) x := by rfl

/-- Total reference-set min-max normalization scheme (returning $0$ when $\mathcal{R} = \emptyset$).
-/
def minMaxScheme (R : Finset ℝ) (x : ℝ) : ℝ :=
  if hR : R.Nonempty then minMaxNormFinset R hR x else 0

/-- Unfolding lemma for `minMaxScheme`. -/
theorem minMaxScheme_def (R : Finset ℝ) (x : ℝ) :
    minMaxScheme R x = if hR : R.Nonempty then minMaxNormFinset R hR x else 0 := by rfl

/-- Evaluation of `minMaxScheme` on a nonempty reference set. -/
@[simp]
theorem minMaxScheme_of_nonempty {R : Finset ℝ} (hR : R.Nonempty) (x : ℝ) :
    minMaxScheme R x = minMaxNormFinset R hR x := by simp [minMaxScheme, hR]

/-- Min-max normalization sends the lower endpoint $r_{\min}$ to $0$. -/
@[simp]
theorem minMaxNorm_left (rMin rMax : ℝ) : minMaxNorm rMin rMax rMin = 0 := by simp [minMaxNorm]

/-- Min-max normalization sends $r_{\max}$ to $1$ when $r_{\min} \ne r_{\max}$. -/
@[simp]
theorem minMaxNorm_right {rMin rMax : ℝ} (h : rMin ≠ rMax) : minMaxNorm rMin rMax rMax = 1 := by
  rw [minMaxNorm, div_self (sub_ne_zero.mpr h.symm)]

/-- Min-max normalization is non-negative for $x \ge r_{\min}$ when $r_{\min} < r_{\max}$. -/
theorem minMaxNorm_nonneg {rMin rMax x : ℝ} (h : rMin < rMax) (hx : rMin ≤ x) :
    0 ≤ minMaxNorm rMin rMax x :=
  div_nonneg (sub_nonneg.mpr hx) (le_of_lt (sub_pos.mpr h))

/-- Min-max normalization is at most $1$ for $x \le r_{\max}$ when $r_{\min} < r_{\max}$. -/
theorem minMaxNorm_le_one {rMin rMax x : ℝ} (h : rMin < rMax) (hx : x ≤ rMax) :
    minMaxNorm rMin rMax x ≤ 1 := by
  rw [minMaxNorm, div_le_one (sub_pos.mpr h)]; linarith

/-- For $x \in [r_{\min}, r_{\max}]$ with $r_{\min} < r_{\max}$,
$\varphi^{\mathrm{mm}}(x) \in [0, 1]$. -/
theorem minMaxNorm_mem_Icc {rMin rMax x : ℝ} (h : rMin < rMax) (hMin : rMin ≤ x)
    (hMax : x ≤ rMax) : minMaxNorm rMin rMax x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨minMaxNorm_nonneg h hMin, minMaxNorm_le_one h hMax⟩

/-- Min-max normalization is strictly increasing when $r_{\min} < r_{\max}$. -/
theorem minMaxNorm_strictMono {rMin rMax : ℝ} (h : rMin < rMax) :
    StrictMono (minMaxNorm rMin rMax) := fun _ _ hxy ↦
  div_lt_div_of_pos_right (sub_lt_sub_right hxy rMin) (sub_pos.mpr h)

/-- Min-max normalization commutes with midpoint averaging. -/
theorem minMaxNorm_midpoint (rMin rMax x₁ x₂ : ℝ) :
    minMaxNorm rMin rMax ((x₁ + x₂) / 2) =
      (minMaxNorm rMin rMax x₁ + minMaxNorm rMin rMax x₂) / 2 := by
  unfold minMaxNorm; ring

/-- Exact difference identity for min-max normalization. -/
theorem abs_minMaxNorm_sub (rMin rMax x y : ℝ) :
    |minMaxNorm rMin rMax x - minMaxNorm rMin rMax y| = |x - y| / |rMax - rMin| := by
  have hsub : minMaxNorm rMin rMax x - minMaxNorm rMin rMax y = (x - y) / (rMax - rMin) := by
    unfold minMaxNorm; ring
  rw [hsub, abs_div]

/-- Exact Lipschitz identity for min-max normalization with constant $(r_{\max} - r_{\min})^{-1}$.
-/
theorem minMaxNorm_lipschitz {rMin rMax : ℝ} (h : rMin < rMax) (x y : ℝ) :
    |minMaxNorm rMin rMax x - minMaxNorm rMin rMax y| = (rMax - rMin)⁻¹ * |x - y| := by
  rw [abs_minMaxNorm_sub, abs_of_pos (sub_pos.mpr h), div_eq_inv_mul]

/-- Outlier compression of min-max normalization: whenever $r_{\max} > r_{\min} + |x - y| / \delta$,
the normalized gap is strictly compressed below $\delta$. -/
theorem minMaxNorm_outlier_compression {rMin rMax x y δO : ℝ} (hδ : 0 < δO)
    (hOutlier : rMin + |x - y| / δO < rMax) :
    |minMaxNorm rMin rMax x - minMaxNorm rMin rMax y| < δO := by
  have hdiv : 0 ≤ |x - y| / δO := div_nonneg (abs_nonneg _) hδ.le
  have hr : rMin < rMax := by linarith
  rw [minMaxNorm_lipschitz hr, inv_mul_lt_iff₀ (sub_pos.mpr hr)]
  have hmul : |x - y| < (rMax - rMin) * δO := (div_lt_iff₀ hδ).mp (by linarith)
  linarith

/-! ### Per-Coordinate Rank and $\varepsilon$-Rank Normalization -/

/-- Number of elements in a finite reference set $\mathcal{R}$ that are $\le x$. -/
def rankCount (R : Finset ℝ) (x : ℝ) : ℕ :=
  (R.filter (· ≤ x)).card

/-- Unfolding lemma for `rankCount`. -/
theorem rankCount_def (R : Finset ℝ) (x : ℝ) :
    rankCount R x = (R.filter (· ≤ x)).card := by rfl

/-- Per-coordinate rank normalization $\mathrm{rank}_{\mathcal{R}}(x) / |\mathcal{R}|$. -/
def rankNorm (R : Finset ℝ) (x : ℝ) : ℝ :=
  (rankCount R x : ℝ) / (R.card : ℝ)

/-- Unfolding lemma for `rankNorm`. -/
theorem rankNorm_def (R : Finset ℝ) (x : ℝ) :
    rankNorm R x = (rankCount R x : ℝ) / (R.card : ℝ) := by rfl

/-- $\varepsilon$-regularized percentile-rank normalization
$\varepsilon + (1 - \varepsilon)\,\mathrm{rankNorm}(x; \mathcal{R})$. -/
def epsRankNorm (ε : ℝ) (R : Finset ℝ) (x : ℝ) : ℝ :=
  ε + (1 - ε) * rankNorm R x

/-- Unfolding lemma for `epsRankNorm`. -/
theorem epsRankNorm_def (ε : ℝ) (R : Finset ℝ) (x : ℝ) :
    epsRankNorm ε R x = ε + (1 - ε) * rankNorm R x := by rfl

/-- `rankCount R` is monotone on $\mathbb{R}$. -/
theorem rankCount_mono (R : Finset ℝ) : Monotone (rankCount R) := fun _ _ hxy ↦
  Finset.card_le_card fun _ hr ↦ by
    simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.trans hxy⟩

/-- `rankNorm R` is monotone on $\mathbb{R}$. -/
theorem rankNorm_mono (R : Finset ℝ) : Monotone (rankNorm R) := fun _ _ hxy ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (rankCount_mono R hxy)) (Nat.cast_nonneg R.card)

/-- `rankCount R x` is at most `R.card`. -/
theorem rankCount_le_card (R : Finset ℝ) (x : ℝ) : rankCount R x ≤ R.card :=
  Finset.card_filter_le R (· ≤ x)

/-- Rank normalization is non-negative. -/
theorem rankNorm_nonneg (R : Finset ℝ) (x : ℝ) : 0 ≤ rankNorm R x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Rank normalization is at most $1$. -/
theorem rankNorm_le_one (R : Finset ℝ) (x : ℝ) : rankNorm R x ≤ 1 := by
  unfold rankNorm
  by_cases hcard : R.card = 0
  · simp [hcard]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))]
    exact Nat.cast_le.mpr (rankCount_le_card R x)

/-- Rank normalization always takes values in $[0, 1]$. -/
theorem rankNorm_mem_Icc (R : Finset ℝ) (x : ℝ) : rankNorm R x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨rankNorm_nonneg R x, rankNorm_le_one R x⟩

/-- When $x < \min \mathcal{R}$, `rankCount R x = 0`. -/
theorem rankCount_eq_zero_of_lt_min' {R : Finset ℝ} (hR : R.Nonempty) {x : ℝ}
    (hx : x < R.min' hR) : rankCount R x = 0 := by
  rw [rankCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun r hr ↦ not_le_of_gt (hx.trans_le (Finset.min'_le R r hr))

/-- When $x < \min \mathcal{R}$, `rankNorm R x = 0`. -/
theorem rankNorm_eq_zero_of_lt_min' {R : Finset ℝ} (hR : R.Nonempty) {x : ℝ}
    (hx : x < R.min' hR) : rankNorm R x = 0 := by
  simp [rankNorm, rankCount_eq_zero_of_lt_min' hR hx]

/-- When $x \ge \min \mathcal{R}$, `0 < rankCount R x`. -/
theorem rankCount_pos_of_min'_le {R : Finset ℝ} (hR : R.Nonempty) {x : ℝ}
    (hx : R.min' hR ≤ x) : 0 < rankCount R x :=
  Finset.card_pos.mpr ⟨R.min' hR, Finset.mem_filter.mpr ⟨Finset.min'_mem R hR, hx⟩⟩

/-- When $x \ge \min \mathcal{R}$, $1 / |\mathcal{R}| \le \varphi^{\mathrm{r}}(x; \mathcal{R})$. -/
theorem one_div_card_le_rankNorm_of_min'_le {R : Finset ℝ} (hR : R.Nonempty) {x : ℝ}
    (hx : R.min' hR ≤ x) : 1 / (R.card : ℝ) ≤ rankNorm R x :=
  div_le_div_of_nonneg_right (by exact_mod_cast rankCount_pos_of_min'_le hR hx)
    (Nat.cast_nonneg R.card)

/-- When $x \ge \min \mathcal{R}$, `0 < rankNorm R x`. -/
theorem rankNorm_pos_of_min'_le {R : Finset ℝ} (hR : R.Nonempty) {x : ℝ}
    (hx : R.min' hR ≤ x) : 0 < rankNorm R x :=
  lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hR.card_pos))
    (one_div_card_le_rankNorm_of_min'_le hR hx)

/-- When $x \ge \max \mathcal{R}$ on a nonempty reference set $\mathcal{R}$, `rankNorm R x = 1`. -/
theorem rankNorm_eq_one_of_max'_le {R : Finset ℝ} (hR : R.Nonempty) {x : ℝ}
    (hx : R.max' hR ≤ x) : rankNorm R x = 1 := by
  have hf : R.filter (· ≤ x) = R :=
    Finset.filter_eq_self.mpr fun r hr ↦ (Finset.le_max' R r hr).trans hx
  rw [rankNorm, rankCount, hf, div_self (Nat.cast_ne_zero.mpr hR.card_pos.ne')]

/-- For $\varepsilon \le 1$, $\varepsilon \le \tilde{X}_{\mathrm{rk}}(x; \varepsilon)$. -/
theorem epsRankNorm_ge_eps {ε : ℝ} (hε : ε ≤ 1) (R : Finset ℝ) (x : ℝ) :
    ε ≤ epsRankNorm ε R x := by
  rw [epsRankNorm, le_add_iff_nonneg_right]
  exact mul_nonneg (sub_nonneg.mpr hε) (rankNorm_nonneg R x)

/-- For $\varepsilon < 1$ and $x \ge \min \mathcal{R}$,
$\varepsilon < \tilde{X}_{\mathrm{rk}}(x; \varepsilon)$. -/
theorem epsRankNorm_gt_eps {ε : ℝ} (hε1 : ε < 1) {R : Finset ℝ} (hR : R.Nonempty) {x : ℝ}
    (hx : R.min' hR ≤ x) : ε < epsRankNorm ε R x := by
  rw [epsRankNorm, lt_add_iff_pos_right]
  exact mul_pos (sub_pos.mpr hε1) (rankNorm_pos_of_min'_le hR hx)

/-- For $\varepsilon \le 1$, $\tilde{X}_{\mathrm{rk}}(x; \varepsilon) \le 1$. -/
theorem epsRankNorm_le_one {ε : ℝ} (hε : ε ≤ 1) (R : Finset ℝ) (x : ℝ) :
    epsRankNorm ε R x ≤ 1 := by
  rw [epsRankNorm]
  have hle : (1 - ε) * rankNorm R x ≤ (1 - ε) * 1 :=
    mul_le_mul_of_nonneg_left (rankNorm_le_one R x) (sub_nonneg.mpr hε)
  linarith

/-- For $\varepsilon < 1$ and $x \ge \min \mathcal{R}$,
$\tilde{X}_{\mathrm{rk}}(x; \varepsilon) \in (\varepsilon, 1]$. -/
theorem epsRankNorm_mem_Ioc {ε : ℝ} (hε1 : ε < 1) {R : Finset ℝ} (hR : R.Nonempty) {x : ℝ}
    (hx : R.min' hR ≤ x) : epsRankNorm ε R x ∈ Set.Ioc ε 1 :=
  ⟨epsRankNorm_gt_eps hε1 hR hx, epsRankNorm_le_one hε1.le R x⟩

/-- For $0 < \varepsilon \le 1$, $\tilde{X}_{\mathrm{rk}}(x; \varepsilon) > 0$. -/
theorem epsRankNorm_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (R : Finset ℝ) (x : ℝ) :
    0 < epsRankNorm ε R x :=
  lt_of_lt_of_le hε0 (epsRankNorm_ge_eps hε1 R x)

/-! ### Weighted Geometric-Mean Composite Scalars $S_{\mathrm{minmax}}$ and $S_{\mathrm{rank}}$ -/

/-- Weighted geometric mean
$(\tilde{N}^\alpha \cdot \tilde{B}^\beta \cdot \tilde{I}^\gamma)^{1/(\alpha+\beta+\gamma)}$. -/
def weightedGeomMean (α β γ nT bT iT : ℝ) : ℝ :=
  (nT ^ α * bT ^ β * iT ^ γ) ^ (1 / (α + β + γ))

/-- Unfolding lemma for `weightedGeomMean`. -/
theorem weightedGeomMean_def (α β γ nT bT iT : ℝ) :
    weightedGeomMean α β γ nT bT iT = (nT ^ α * bT ^ β * iT ^ γ) ^ (1 / (α + β + γ)) := by rfl

/-- Analytic composite scalar $S_{\mathrm{minmax}}$ via min-max normalization. -/
def scalarMinMax (α β γ : ℝ) (rMinN rMaxN rMinB rMaxB rMinI rMaxI : ℝ)
    (rawN rawB rawI : ℝ) : ℝ :=
  weightedGeomMean α β γ (minMaxNorm rMinN rMaxN rawN) (minMaxNorm rMinB rMaxB rawB)
    (minMaxNorm rMinI rMaxI rawI)

/-- Unfolding lemma for `scalarMinMax`. -/
theorem scalarMinMax_def (α β γ : ℝ) (rMinN rMaxN rMinB rMaxB rMinI rMaxI : ℝ)
    (rawN rawB rawI : ℝ) :
    scalarMinMax α β γ rMinN rMaxN rMinB rMaxB rMinI rMaxI rawN rawB rawI =
      weightedGeomMean α β γ (minMaxNorm rMinN rMaxN rawN) (minMaxNorm rMinB rMaxB rawB)
        (minMaxNorm rMinI rMaxI rawI) := by rfl

/-- Ranking composite scalar $S_{\mathrm{rank}}$ via $\varepsilon$-rank normalization. -/
def scalarRank (α β γ ε : ℝ) (refN refB refI : Finset ℝ) (rawN rawB rawI : ℝ) : ℝ :=
  weightedGeomMean α β γ (epsRankNorm ε refN rawN) (epsRankNorm ε refB rawB)
    (epsRankNorm ε refI rawI)

/-- Unfolding lemma for `scalarRank`. -/
theorem scalarRank_def (α β γ ε : ℝ) (refN refB refI : Finset ℝ) (rawN rawB rawI : ℝ) :
    scalarRank α β γ ε refN refB refI rawN rawB rawI =
      weightedGeomMean α β γ (epsRankNorm ε refN rawN) (epsRankNorm ε refB rawB)
        (epsRankNorm ε refI rawI) := by rfl

/-- Recommended novelty exponent $\alpha = 0.5$. -/
def recommendedAlpha : ℝ := 1 / 2

/-- Unfolding lemma for `recommendedAlpha`. -/
theorem recommendedAlpha_def : recommendedAlpha = 1 / 2 := by rfl

/-- Recommended breadth exponent $\beta = 3.0$. -/
def recommendedBeta : ℝ := 3

/-- Unfolding lemma for `recommendedBeta`. -/
theorem recommendedBeta_def : recommendedBeta = 3 := by rfl

/-- Recommended integration exponent $\gamma = 1.0$. -/
def recommendedGamma : ℝ := 1

/-- Unfolding lemma for `recommendedGamma`. -/
theorem recommendedGamma_def : recommendedGamma = 1 := by rfl

/-- Recommended rank-floor regularization parameter $\varepsilon = 0.05$. -/
def recommendedEpsilon : ℝ := 1 / 20

/-- Unfolding lemma for `recommendedEpsilon`. -/
theorem recommendedEpsilon_def : recommendedEpsilon = 1 / 20 := by rfl

/-- Recommended natural-prose deduplication threshold $\tau = 0.70$. -/
def recommendedTau : ℝ := 7 / 10

/-- Unfolding lemma for `recommendedTau`. -/
theorem recommendedTau_def : recommendedTau = 7 / 10 := by rfl

/-- The recommended exponents $(\alpha, \beta, \gamma) = (0.5, 3.0, 1.0)$ sum to $9/2$. -/
theorem recommendedWeights_sum :
    recommendedAlpha + recommendedBeta + recommendedGamma = 9 / 2 := by
  unfold recommendedAlpha recommendedBeta recommendedGamma; norm_num

/-- The recommended parameters lie in their valid operating domains. -/
theorem recommendedParams_valid :
    0 < recommendedAlpha ∧ 0 < recommendedBeta ∧ 0 < recommendedGamma ∧
      recommendedEpsilon ∈ Set.Ioo (0 : ℝ) 1 ∧ recommendedTau ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold recommendedAlpha recommendedBeta recommendedGamma recommendedEpsilon recommendedTau
  simp only [Set.mem_Ioo]; norm_num

/-- `weightedGeomMean` is non-negative for non-negative normalized coordinates. -/
theorem weightedGeomMean_nonneg (α β γ : ℝ) {nT bT iT : ℝ}
    (hn : 0 ≤ nT) (hb : 0 ≤ bT) (hi : 0 ≤ iT) : 0 ≤ weightedGeomMean α β γ nT bT iT :=
  Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn α) (Real.rpow_nonneg hb β))
    (Real.rpow_nonneg hi γ)) _

/-- `weightedGeomMean` is strictly positive for strictly positive normalized coordinates. -/
theorem weightedGeomMean_pos (α β γ : ℝ) {nT bT iT : ℝ}
    (hn : 0 < nT) (hb : 0 < bT) (hi : 0 < iT) : 0 < weightedGeomMean α β γ nT bT iT :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hn α) (Real.rpow_pos_of_pos hb β))
    (Real.rpow_pos_of_pos hi γ)) _

/-- Idempotence of the weighted geometric mean for $x \ge 0$ and $\alpha, \beta, \gamma > 0$. -/
@[simp]
theorem weightedGeomMean_self {α β γ x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hx : 0 ≤ x) :
    weightedGeomMean α β γ x x x = x := by
  unfold weightedGeomMean
  have hsum : 0 < α + β + γ := by linarith
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow hα.ne', zero_mul, zero_mul, Real.zero_rpow (one_div_ne_zero hsum.ne')]
  · rw [← Real.rpow_add hx_pos α β, ← Real.rpow_add hx_pos (α + β) γ,
      ← Real.rpow_mul hx_pos.le, mul_one_div_cancel hsum.ne', Real.rpow_one]

/-- Monotonicity of the weighted geometric mean for non-negative arguments and weights. -/
theorem weightedGeomMean_mono {α β γ n₁ b₁ i₁ n₂ b₂ i₂ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hn1 : 0 ≤ n₁) (hb1 : 0 ≤ b₁) (hi1 : 0 ≤ i₁)
    (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) (hi : i₁ ≤ i₂) :
    weightedGeomMean α β γ n₁ b₁ i₁ ≤ weightedGeomMean α β γ n₂ b₂ i₂ := by
  unfold weightedGeomMean
  have hmul12 := mul_le_mul (Real.rpow_le_rpow hn1 hn hα) (Real.rpow_le_rpow hb1 hb hβ)
    (Real.rpow_nonneg hb1 β) (Real.rpow_nonneg (hn1.trans hn) α)
  have hmul := mul_le_mul hmul12 (Real.rpow_le_rpow hi1 hi hγ) (Real.rpow_nonneg hi1 γ)
    (mul_nonneg (Real.rpow_nonneg (hn1.trans hn) α) (Real.rpow_nonneg (hb1.trans hb) β))
  exact Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn1 α) (Real.rpow_nonneg hb1 β))
      (Real.rpow_nonneg hi1 γ))
    hmul (one_div_nonneg.mpr (by linarith))

/-- Strict lower bound for the weighted geometric mean when all coordinates strictly exceed
$lo \ge 0$. -/
theorem lt_weightedGeomMean_of_lt {α β γ lo nT bT iT : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hlo : 0 ≤ lo)
    (hn : lo < nT) (hb : lo < bT) (hi : lo < iT) : lo < weightedGeomMean α β γ nT bT iT := by
  rw [← weightedGeomMean_self hα hβ hγ hlo]
  unfold weightedGeomMean
  have hmul12 := mul_lt_mul'' (Real.rpow_lt_rpow hlo hn hα) (Real.rpow_lt_rpow hlo hb hβ)
    (Real.rpow_nonneg hlo α) (Real.rpow_nonneg hlo β)
  have hmul := mul_lt_mul'' hmul12 (Real.rpow_lt_rpow hlo hi hγ)
    (mul_nonneg (Real.rpow_nonneg hlo α) (Real.rpow_nonneg hlo β)) (Real.rpow_nonneg hlo γ)
  exact Real.rpow_lt_rpow
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hlo α) (Real.rpow_nonneg hlo β))
      (Real.rpow_nonneg hlo γ))
    hmul (one_div_pos.mpr (by linarith))

/-- If all three coordinates lie in $[lo, hi]$ ($0 \le lo \le hi$), their weighted geometric mean
lies in $[lo, hi]$. -/
theorem weightedGeomMean_mem_Icc {α β γ lo hi nT bT iT : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hlo : 0 ≤ lo)
    (hn : nT ∈ Set.Icc lo hi) (hb : bT ∈ Set.Icc lo hi) (hi_mem : iT ∈ Set.Icc lo hi) :
    weightedGeomMean α β γ nT bT iT ∈ Set.Icc lo hi := by
  have hhi : 0 ≤ hi := hlo.trans (hn.1.trans hn.2)
  refine ⟨?_, ?_⟩
  · calc lo = weightedGeomMean α β γ lo lo lo := (weightedGeomMean_self hα hβ hγ hlo).symm
      _ ≤ weightedGeomMean α β γ nT bT iT :=
        weightedGeomMean_mono hα.le hβ.le hγ.le hlo hlo hlo hn.1 hb.1 hi_mem.1
  · calc weightedGeomMean α β γ nT bT iT ≤ weightedGeomMean α β γ hi hi hi :=
        weightedGeomMean_mono hα.le hβ.le hγ.le (hlo.trans hn.1) (hlo.trans hb.1)
          (hlo.trans hi_mem.1) hn.2 hb.2 hi_mem.2
      _ = hi := weightedGeomMean_self hα hβ hγ hhi

/-- When each raw coordinate lies within its reference bounds $[r_{\min}, r_{\max}]$,
$S_{\mathrm{minmax}}(T) \in [0, 1]$. -/
theorem scalarMinMax_mem_Icc_zero_one
    {α β γ rMinN rMaxN rMinB rMaxB rMinI rMaxI rawN rawB rawI : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hN : rMinN < rMaxN) (hB : rMinB < rMaxB) (hI : rMinI < rMaxI)
    (hrawN : rawN ∈ Set.Icc rMinN rMaxN) (hrawB : rawB ∈ Set.Icc rMinB rMaxB)
    (hrawI : rawI ∈ Set.Icc rMinI rMaxI) :
    scalarMinMax α β γ rMinN rMaxN rMinB rMaxB rMinI rMaxI rawN rawB rawI ∈ Set.Icc (0 : ℝ) 1 :=
  weightedGeomMean_mem_Icc hα hβ hγ le_rfl (minMaxNorm_mem_Icc hN hrawN.1 hrawN.2)
    (minMaxNorm_mem_Icc hB hrawB.1 hrawB.2) (minMaxNorm_mem_Icc hI hrawI.1 hrawI.2)

/-- When $0 \le \varepsilon < 1$, $\alpha, \beta, \gamma > 0$, and each raw coordinate is at least
its reference minimum, $S_{\mathrm{rank}}(T) \in (\varepsilon, 1]$. -/
theorem scalarRank_mem_Ioc_eps_one
    {α β γ ε : ℝ} {refN refB refI : Finset ℝ} {rawN rawB rawI : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hN : refN.Nonempty) (hB : refB.Nonempty) (hI : refI.Nonempty)
    (hrawN : refN.min' hN ≤ rawN) (hrawB : refB.min' hB ≤ rawB) (hrawI : refI.min' hI ≤ rawI) :
    scalarRank α β γ ε refN refB refI rawN rawB rawI ∈ Set.Ioc ε 1 :=
  ⟨lt_weightedGeomMean_of_lt hα hβ hγ hε0 (epsRankNorm_gt_eps hε1 hN hrawN)
    (epsRankNorm_gt_eps hε1 hB hrawB) (epsRankNorm_gt_eps hε1 hI hrawI),
   (weightedGeomMean_mem_Icc hα hβ hγ hε0
    ⟨epsRankNorm_ge_eps hε1.le refN rawN, epsRankNorm_le_one hε1.le refN rawN⟩
    ⟨epsRankNorm_ge_eps hε1.le refB rawB, epsRankNorm_le_one hε1.le refB rawB⟩
    ⟨epsRankNorm_ge_eps hε1.le refI rawI, epsRankNorm_le_one hε1.le refI rawI⟩).2⟩

/-! ### Sound Mechanisms of Rank and Min-Max Normalizations -/

/-- Rank count is invariant under any strictly increasing transformation
$h : \mathbb{R} \to \mathbb{R}$. -/
theorem rankCount_strictMono_invariant {h : ℝ → ℝ} (hh : StrictMono h) (R : Finset ℝ) (x : ℝ) :
    rankCount (R.image h) (h x) = rankCount R x := by
  unfold rankCount
  have hf : (R.image h).filter (· ≤ h x) = (R.filter (· ≤ x)).image h := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨r, hr, hry⟩, hle⟩ ↦ ⟨r, ⟨hr, hh.le_iff_le.mp (hry ▸ hle)⟩, hry⟩,
      fun ⟨r, ⟨hr, hle⟩, hry⟩ ↦ ⟨⟨r, hr, hry⟩, hry ▸ hh.le_iff_le.mpr hle⟩⟩
  rw [hf, Finset.card_image_of_injective _ hh.injective]

/-- Rank normalization is invariant under any strictly increasing transformation. -/
theorem rankNorm_strictMono_invariant {h : ℝ → ℝ} (hh : StrictMono h) (R : Finset ℝ) (x : ℝ) :
    rankNorm (R.image h) (h x) = rankNorm R x := by
  rw [rankNorm, rankCount_strictMono_invariant hh, Finset.card_image_of_injective R hh.injective,
    ← rankNorm]

/-- Inserting an outlier $r_{\mathrm{out}} > x$ leaves `rankCount` at $x$ unchanged. -/
theorem rankCount_insert_outlier {R : Finset ℝ} {x rOut : ℝ} (hOut : x < rOut) :
    rankCount (insert rOut R) x = rankCount R x := by
  unfold rankCount; simp [Finset.filter_insert, not_le_of_gt hOut]

/-- Rank normalization violates Lipschitz continuity and relative-drift analytic stability `(A.1)`
at the lower rank boundary $r = \min \mathcal{R}$. -/
theorem rankNorm_not_lipschitz_at_boundary {R : Finset ℝ} (hR : R.Nonempty)
    {η : ℝ} (hη : 0 < η) (εA : ℝ) :
    |(R.min' hR - η) - R.min' hR| = η ∧
      rankNorm R (R.min' hR - η) = 0 ∧
      1 / (R.card : ℝ) ≤ rankNorm R (R.min' hR) - rankNorm R (R.min' hR - η) ∧
      εA * rankNorm R (R.min' hR - η) <
        |rankNorm R (R.min' hR - η) - rankNorm R (R.min' hR)| := by
  have hzero := rankNorm_eq_zero_of_lt_min' hR (sub_lt_self (R.min' hR) hη)
  have hmin := one_div_card_le_rankNorm_of_min'_le hR le_rfl
  have hpos := rankNorm_pos_of_min'_le hR le_rfl
  refine ⟨by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hη], hzero, by linarith,
    by rw [hzero, mul_zero, zero_sub, abs_neg, abs_of_pos hpos]; exact hpos⟩

private lemma pair_min'_eq {a b : ℝ} (hab : a ≤ b) : ({a, b} : Finset ℝ).min' (by simp) = a :=
  le_antisymm (Finset.min'_le _ a (by simp))
    (Finset.le_min' _ _ a fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hy]; exact hab)

private lemma pair_max'_eq {a b : ℝ} (hab : a ≤ b) : ({a, b} : Finset ℝ).max' (by simp) = b :=
  le_antisymm
    (Finset.max'_le _ _ b fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hab
      · rw [Finset.mem_singleton.mp hy])
    (Finset.le_max' _ b (by simp))

private lemma rankNorm_pair_of_lt_left {a b x : ℝ} (hab : a < b) (hx : x < a) :
    rankNorm ({a, b} : Finset ℝ) x = 0 :=
  rankNorm_eq_zero_of_lt_min' (by simp) (by rwa [pair_min'_eq hab.le])

private lemma rankNorm_pair_of_mem_Ico {a b x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x < b) :
    rankNorm ({a, b} : Finset ℝ) x = 1 / 2 := by
  unfold rankNorm rankCount
  have hf : ({a, b} : Finset ℝ).filter (· ≤ x) = {a} := by
    simp [Finset.filter_insert, Finset.filter_singleton, hax, not_le_of_gt hxb]
  rw [hf, Finset.card_singleton, Finset.card_pair hab.ne]; norm_num

private lemma rankNorm_pair_of_right_le {a b x : ℝ} (hab : a < b) (hbx : b ≤ x) :
    rankNorm ({a, b} : Finset ℝ) x = 1 :=
  rankNorm_eq_one_of_max'_le (by simp) (by rwa [pair_max'_eq hab.le])

/-- General non-composability principle: identical individual normalizations whose composed values
differ by more than $2\delta_A$ cannot both be approximated within $\delta_A$ by any $f$. -/
theorem not_approx_composable_of_same_norm_diff_comp
    {φ : ℝ → ℝ} {comp : ℝ → ℝ → ℝ} {x₁ x₂ x₁' x₂' δA : ℝ}
    (h1 : φ x₁ = φ x₁') (h2 : φ x₂ = φ x₂')
    (hdiff : 2 * δA < |φ (comp x₁ x₂) - φ (comp x₁' x₂')|) :
    ¬ ∃ f : ℝ → ℝ → ℝ,
      |φ (comp x₁ x₂) - f (φ x₁) (φ x₂)| ≤ δA ∧
      |φ (comp x₁' x₂') - f (φ x₁') (φ x₂')| ≤ δA := by
  rintro ⟨f, hf, hf'⟩
  rw [← h1, ← h2] at hf'
  have htri : |φ (comp x₁ x₂) - φ (comp x₁' x₂')| ≤
      |φ (comp x₁ x₂) - f (φ x₁) (φ x₂)| + |φ (comp x₁' x₂') - f (φ x₁) (φ x₂)| := by
    have hsub : φ (comp x₁ x₂) - φ (comp x₁' x₂') =
        (φ (comp x₁ x₂) - f (φ x₁) (φ x₂)) - (φ (comp x₁' x₂') - f (φ x₁) (φ x₂)) := by ring
    rw [hsub]; exact abs_sub _ _
  linarith

/-- Rank normalization violates closed-form midpoint composition for any tolerance $\delta_A < 1/2$.
-/
theorem rankNorm_concatenation_not_rank_determined {δA : ℝ} (hδA : δA < 1 / 2) :
    let R : Finset ℝ := {1, 2}
    rankNorm R (-2) = rankNorm R 0 ∧ rankNorm R 2 = rankNorm R 4 ∧
      ¬ ∃ f : ℝ → ℝ → ℝ,
        ∀ x₁ x₂ : ℝ, |rankNorm R ((x₁ + x₂) / 2) - f (rankNorm R x₁) (rankNorm R x₂)| ≤ δA := by
  dsimp only
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hr_neg2 := rankNorm_pair_of_lt_left h12 (x := -2) (by norm_num)
  have hr_0 := rankNorm_pair_of_lt_left h12 (x := 0) (by norm_num)
  have hr_2 := rankNorm_pair_of_right_le h12 (x := 2) (by norm_num)
  have hr_4 := rankNorm_pair_of_right_le h12 (x := 4) (by norm_num)
  refine ⟨by rw [hr_neg2, hr_0], by rw [hr_2, hr_4], ?_⟩
  rintro ⟨f, hf⟩
  exact not_approx_composable_of_same_norm_diff_comp
    (φ := rankNorm ({1, 2} : Finset ℝ)) (comp := fun a b ↦ (a + b) / 2)
    (by rw [hr_neg2, hr_0]) (by rw [hr_2, hr_4])
    (by
      have hm1 : ((-2 : ℝ) + 2) / 2 = 0 := by norm_num
      have hm2 : ((0 : ℝ) + 4) / 2 = 2 := by norm_num
      rw [hm1, hm2, hr_0, hr_2]; norm_num; linarith)
    ⟨f, hf (-2) 2, hf 0 4⟩

/-- Cross-representation collapse of `rankNorm` under an order-preserving shift $x \mapsto x + s$
($s \ge 1$) against the fixed shared reference set $\mathcal{R} = \{1, 2\}$. -/
theorem rankNorm_shared_ref_cross_rep_collapse {s : ℝ} (hs : 1 ≤ s) :
    let R : Finset ℝ := {1, 2}
    rankNorm R 2 - rankNorm R 1 = 1 / 2 ∧
      rankNorm R (2 + s) - rankNorm R (1 + s) = 0 := by
  dsimp only
  have h12 : (1 : ℝ) < 2 := by norm_num
  rw [rankNorm_pair_of_right_le h12 le_rfl, rankNorm_pair_of_mem_Ico h12 le_rfl h12,
    rankNorm_pair_of_right_le h12 (by linarith), rankNorm_pair_of_right_le h12 (by linarith)]
  norm_num

/-! ### Faithful Formalization of Section 6 Properties `(A)`, `(O)`, and `(R)` -/

/-- Parametric scalar summary
$S(T; \Phi) = \Phi(\varphi_N(N(T); \mathcal{R}_N), \varphi_B(B(T); \mathcal{R}_B),
\varphi_I(I(T); \mathcal{R}_I))$ of Section 6. -/
def profileScalar {Text : Type*} (Φ : ℝ → ℝ → ℝ → ℝ)
    (φN φB φI : Finset ℝ → ℝ → ℝ) (RN RB RI : Finset ℝ)
    (N B I : Text → ℝ) (T : Text) : ℝ :=
  Φ (φN RN (N T)) (φB RB (B T)) (φI RI (I T))

/-- Unfolding lemma for `profileScalar`. -/
theorem profileScalar_def {Text : Type*} (Φ : ℝ → ℝ → ℝ → ℝ)
    (φN φB φI : Finset ℝ → ℝ → ℝ) (RN RB RI : Finset ℝ)
    (N B I : Text → ℝ) (T : Text) :
    profileScalar Φ φN φB φI RN RB RI N B I T =
      Φ (φN RN (N T)) (φB RB (B T)) (φI RI (I T)) := by rfl

/-- Property **(A) Analytic stability**:
`(A.1)` relative paraphrase drift $|S(T) - S(T')| \le \varepsilon_A \cdot S(T)$ and
`(A.2)` continuous approximate composition
$|S(T_1 \oplus T_2) - f(S(T_1), S(T_2))| \le \delta_A$. -/
def SatisfiesPropertyA {Text : Type*} (εA δA : ℝ)
    (paraphrase : Text → Text → Prop) (concat : Text → Text → Text)
    (S : Text → ℝ) : Prop :=
  (∀ T T', paraphrase T T' → |S T - S T'| ≤ εA * S T) ∧
  (∃ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) ∧
    ∀ T₁ T₂, |S (concat T₁ T₂) - f (S T₁) (S T₂)| ≤ δA)

/-- Unfolding lemma for `SatisfiesPropertyA`. -/
theorem satisfiesPropertyA_iff {Text : Type*} (εA δA : ℝ)
    (paraphrase : Text → Text → Prop) (concat : Text → Text → Text) (S : Text → ℝ) :
    SatisfiesPropertyA εA δA paraphrase concat S ↔
      (∀ T T', paraphrase T T' → |S T - S T'| ≤ εA * S T) ∧
      (∃ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) ∧
        ∀ T₁ T₂, |S (concat T₁ T₂) - f (S T₁) (S T₂)| ≤ δA) := by rfl

/-- Number of bootstrap resamples $b \in \mathrm{Fin}\,B$ on which pairwise check $i$ passes. -/
def checkPassCount {Text : Type*} {B m : ℕ}
    (bootChecks : Fin B → Fin m → Text × Text) (S : Text → ℝ) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun b : Fin B ↦ S (bootChecks b i).2 < S (bootChecks b i).1).card

/-- Unfolding lemma for `checkPassCount`. -/
theorem checkPassCount_def {Text : Type*} {B m : ℕ}
    (bootChecks : Fin B → Fin m → Text × Text) (S : Text → ℝ) (i : Fin m) :
    checkPassCount bootChecks S i =
      (Finset.univ.filter fun b : Fin B ↦ S (bootChecks b i).2 < S (bootChecks b i).1).card := by
  rfl

/-- Mean pass rate across all $B$ bootstrap resamples and $m$ pairwise ordinal checks. -/
def bootstrapMeanPassRate {Text : Type*} {B m : ℕ}
    (bootChecks : Fin B → Fin m → Text × Text) (S : Text → ℝ) : ℝ :=
  (∑ i : Fin m, (checkPassCount bootChecks S i : ℝ)) / ((B : ℝ) * (m : ℝ))

/-- Unfolding lemma for `bootstrapMeanPassRate`. -/
theorem bootstrapMeanPassRate_def {Text : Type*} {B m : ℕ}
    (bootChecks : Fin B → Fin m → Text × Text) (S : Text → ℝ) :
    bootstrapMeanPassRate bootChecks S =
      (∑ i : Fin m, (checkPassCount bootChecks S i : ℝ)) / ((B : ℝ) * (m : ℝ)) := by rfl

/-- Exact one-sided binomial $p$-value $\Pr[\mathrm{Bin}(B, 1/2) \ge k]$ under $H_0 : p = 1/2$. -/
def binomialOneSidedPVal (B k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc k B, (Nat.choose B j : ℝ)) / (2 : ℝ) ^ B

/-- Unfolding lemma for `binomialOneSidedPVal`. -/
theorem binomialOneSidedPVal_def (B k : ℕ) :
    binomialOneSidedPVal B k =
      (∑ j ∈ Finset.Icc k B, (Nat.choose B j : ℝ)) / (2 : ℝ) ^ B := by rfl

/-- Property **(O) Ordinal robustness**: bootstrap mean pass rate strictly exceeds $1/2 + \delta_O$
and at least $\lceil (1 - \delta_O) m \rceil$ checks survive Benjamini–Hochberg correction at
$\alpha = 0.05$ (`Statistics.bhCount`). -/
def SatisfiesPropertyO {Text : Type*} {B m : ℕ} (δO : ℝ)
    (bootChecks : Fin B → Fin m → Text × Text) (S : Text → ℝ) : Prop :=
  1 / 2 + δO < bootstrapMeanPassRate bootChecks S ∧
  Nat.ceil ((1 - δO) * (m : ℝ)) ≤
    Statistics.bhCount (1 / 20)
      (fun i : Fin m ↦ binomialOneSidedPVal B (checkPassCount bootChecks S i))

/-- Unfolding lemma for `SatisfiesPropertyO`. -/
theorem satisfiesPropertyO_iff {Text : Type*} {B m : ℕ} (δO : ℝ)
    (bootChecks : Fin B → Fin m → Text × Text) (S : Text → ℝ) :
    SatisfiesPropertyO δO bootChecks S ↔
      1 / 2 + δO < bootstrapMeanPassRate bootChecks S ∧
      Nat.ceil ((1 - δO) * (m : ℝ)) ≤
        Statistics.bhCount (1 / 20)
          (fun i : Fin m ↦ binomialOneSidedPVal B (checkPassCount bootChecks S i)) := by rfl

/-- Midrank vector on `Fin K → ℝ` assigning average tie-aware ranks
$(\#\{j : u_j < u_i\} + \#\{j : u_j \le u_i\} + 1) / 2$. -/
def rankVec {K : ℕ} (u : Fin K → ℝ) (i : Fin K) : ℝ :=
  (((Finset.univ.filter fun j : Fin K ↦ u j < u i).card +
    (Finset.univ.filter fun j : Fin K ↦ u j ≤ u i).card + 1 : ℕ) : ℝ) / 2

/-- Unfolding lemma for `rankVec`. -/
theorem rankVec_def {K : ℕ} (u : Fin K → ℝ) (i : Fin K) :
    rankVec u i =
      (((Finset.univ.filter fun j : Fin K ↦ u j < u i).card +
        (Finset.univ.filter fun j : Fin K ↦ u j ≤ u i).card + 1 : ℕ) : ℝ) / 2 := by rfl

/-- Sample arithmetic mean of $x : \mathrm{Fin}\,K \to \mathbb{R}$. -/
def meanVec {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, x i) / (K : ℝ)

/-- Unfolding lemma for `meanVec`. -/
theorem meanVec_def {K : ℕ} (x : Fin K → ℝ) :
    meanVec x = (∑ i : Fin K, x i) / (K : ℝ) := by rfl

/-- Centered inner product $\sum_{i=1}^K (x_i - \bar{x})(y_i - \bar{y})$. -/
def centeredDot {K : ℕ} (x y : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (x i - meanVec x) * (y i - meanVec y)

/-- Unfolding lemma for `centeredDot`. -/
theorem centeredDot_def {K : ℕ} (x y : Fin K → ℝ) :
    centeredDot x y = ∑ i : Fin K, (x i - meanVec x) * (y i - meanVec y) := by rfl

/-- Sample Pearson correlation coefficient on `Fin K → ℝ`. -/
def pearsonCorr {K : ℕ} (x y : Fin K → ℝ) : ℝ :=
  centeredDot x y / Real.sqrt (centeredDot x x * centeredDot y y)

/-- Unfolding lemma for `pearsonCorr`. -/
theorem pearsonCorr_def {K : ℕ} (x y : Fin K → ℝ) :
    pearsonCorr x y = centeredDot x y / Real.sqrt (centeredDot x x * centeredDot y y) := by rfl

/-- Spearman rank correlation $\rho_{\mathrm{Spearman}}(u, v)$ via midranks. -/
def spearmanCorr {K : ℕ} (u v : Fin K → ℝ) : ℝ :=
  pearsonCorr (rankVec u) (rankVec v)

/-- Unfolding lemma for `spearmanCorr`. -/
theorem spearmanCorr_def {K : ℕ} (u v : Fin K → ℝ) :
    spearmanCorr u v = pearsonCorr (rankVec u) (rankVec v) := by rfl

/-- Gram matrix $K = X X^\top$ of a $K \times d$ representation matrix $X$. -/
def gramMatrix {K d : ℕ} (X : Matrix (Fin K) (Fin d) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  X * Xᵀ

/-- Unfolding lemma for `gramMatrix`. -/
theorem gramMatrix_def {K d : ℕ} (X : Matrix (Fin K) (Fin d) ℝ) :
    gramMatrix X = X * Xᵀ := by rfl

/-- Centering matrix $H_K = I_K - \frac{1}{K}\mathbf{1}\mathbf{1}^\top$. -/
def centeringMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  1 - Matrix.of (fun _ _ ↦ (1 : ℝ) / (K : ℝ))

/-- Unfolding lemma for `centeringMatrix`. -/
theorem centeringMatrix_def (K : ℕ) :
    centeringMatrix K = 1 - Matrix.of (fun _ _ ↦ (1 : ℝ) / (K : ℝ)) := by rfl

/-- Doubly centered Gram matrix $K_c = H_K (X X^\top) H_K$. -/
def centeredGram {K d : ℕ} (X : Matrix (Fin K) (Fin d) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  centeringMatrix K * gramMatrix X * centeringMatrix K

/-- Unfolding lemma for `centeredGram`. -/
theorem centeredGram_def {K d : ℕ} (X : Matrix (Fin K) (Fin d) ℝ) :
    centeredGram X = centeringMatrix K * gramMatrix X * centeringMatrix K := by rfl

/-- Frobenius inner product $\langle A, B \rangle_F = \sum_{i,j} A_{ij} B_{ij}$. -/
def frobeniusInner {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin K, A i j * B i j

/-- Unfolding lemma for `frobeniusInner`. -/
theorem frobeniusInner_def {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℝ) :
    frobeniusInner A B = ∑ i : Fin K, ∑ j : Fin K, A i j * B i j := by rfl

/-- Linear Centered Kernel Alignment on $K \times d_1$ and $K \times d_2$ representation matrices.
-/
def linearCKA {K d₁ d₂ : ℕ}
    (X : Matrix (Fin K) (Fin d₁) ℝ) (Y : Matrix (Fin K) (Fin d₂) ℝ) : ℝ :=
  frobeniusInner (centeredGram X) (centeredGram Y) /
    Real.sqrt (frobeniusInner (centeredGram X) (centeredGram X) *
      frobeniusInner (centeredGram Y) (centeredGram Y))

/-- Unfolding lemma for `linearCKA`. -/
theorem linearCKA_def {K d₁ d₂ : ℕ}
    (X : Matrix (Fin K) (Fin d₁) ℝ) (Y : Matrix (Fin K) (Fin d₂) ℝ) :
    linearCKA X Y =
      frobeniusInner (centeredGram X) (centeredGram Y) /
        Real.sqrt (frobeniusInner (centeredGram X) (centeredGram X) *
          frobeniusInner (centeredGram Y) (centeredGram Y)) := by rfl

/-- Property **(R) Cross-representation comparability** with a shared reference set $\mathcal{R}$.
-/
def SatisfiesPropertyR {Text Emb : Type*} {K : ℕ} (δR : ℝ)
    (cka : Emb → Emb → ℝ) (evalItems : Fin K → Text) (SOfEmb : Emb → Text → ℝ) : Prop :=
  ∃ g : ℝ → ℝ,
    (∀ c ∈ Set.Icc (0 : ℝ) 1, g c ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ c ∈ Set.Icc (0 : ℝ) 1, δR < c → δR < g c) ∧
    ∀ E₁ E₂ c, c ∈ Set.Icc (0 : ℝ) 1 → c ≤ cka E₁ E₂ →
      g c ≤ spearmanCorr (fun i ↦ SOfEmb E₁ (evalItems i)) (fun i ↦ SOfEmb E₂ (evalItems i))

/-- Unfolding lemma for `SatisfiesPropertyR`. -/
theorem satisfiesPropertyR_iff {Text Emb : Type*} {K : ℕ} (δR : ℝ)
    (cka : Emb → Emb → ℝ) (evalItems : Fin K → Text) (SOfEmb : Emb → Text → ℝ) :
    SatisfiesPropertyR δR cka evalItems SOfEmb ↔
      ∃ g : ℝ → ℝ,
        (∀ c ∈ Set.Icc (0 : ℝ) 1, g c ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ c ∈ Set.Icc (0 : ℝ) 1, δR < c → δR < g c) ∧
        ∀ E₁ E₂ c, c ∈ Set.Icc (0 : ℝ) 1 → c ≤ cka E₁ E₂ →
          g c ≤ spearmanCorr
            (fun i ↦ SOfEmb E₁ (evalItems i)) (fun i ↦ SOfEmb E₂ (evalItems i)) := by rfl

/-! ### Exact Order-Invariance of Spearman Correlation, `(O)`, and `(R)` -/

/-- `rankVec` is invariant under strictly increasing post-composition. -/
theorem rankVec_comp_strictMono {K : ℕ} {h : ℝ → ℝ} (hh : StrictMono h) (u : Fin K → ℝ) :
    rankVec (h ∘ u) = rankVec u := by
  funext i; simp only [rankVec, Function.comp_apply, hh.lt_iff_lt, hh.le_iff_le]

/-- Spearman rank correlation is invariant under strictly increasing post-compositions. -/
theorem spearmanCorr_comp_strictMono {K : ℕ} {h₁ h₂ : ℝ → ℝ}
    (hh₁ : StrictMono h₁) (hh₂ : StrictMono h₂) (u v : Fin K → ℝ) :
    spearmanCorr (h₁ ∘ u) (h₂ ∘ v) = spearmanCorr u v := by
  rw [spearmanCorr, rankVec_comp_strictMono hh₁, rankVec_comp_strictMono hh₂, ← spearmanCorr]

/-- Strictly ordered entries in `u` yield strictly ordered entries in `rankVec u`. -/
theorem rankVec_lt_of_lt {K : ℕ} {u : Fin K → ℝ} {i j : Fin K} (hij : u i < u j) :
    rankVec u i < rankVec u j := by
  unfold rankVec
  have hlt_sub : (Finset.univ.filter fun k : Fin K ↦ u k < u i) ⊂
      (Finset.univ.filter fun k : Fin K ↦ u k < u j) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun k hk ↦ by
         simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
         exact hk.trans hij,
       fun heq ↦ by
         have hi : i ∈ Finset.univ.filter (fun k : Fin K ↦ u k < u j) := by simp [hij]
         rw [← heq] at hi
         simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
         exact lt_irrefl _ hi⟩
  have hle_sub : (Finset.univ.filter fun k : Fin K ↦ u k ≤ u i) ⊆
      (Finset.univ.filter fun k : Fin K ↦ u k ≤ u j) := fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.trans hij.le
  have hnat : (Finset.univ.filter fun k : Fin K ↦ u k < u i).card +
      (Finset.univ.filter fun k : Fin K ↦ u k ≤ u i).card + 1 <
      (Finset.univ.filter fun k : Fin K ↦ u k < u j).card +
      (Finset.univ.filter fun k : Fin K ↦ u k ≤ u j).card + 1 :=
    Nat.add_lt_add_right (Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card hlt_sub)
      (Finset.card_le_card hle_sub)) 1
  have hreal : (((Finset.univ.filter fun k : Fin K ↦ u k < u i).card +
      (Finset.univ.filter fun k : Fin K ↦ u k ≤ u i).card + 1 : ℕ) : ℝ) <
      (((Finset.univ.filter fun k : Fin K ↦ u k < u j).card +
      (Finset.univ.filter fun k : Fin K ↦ u k ≤ u j).card + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- A non-constant vector has strictly positive centered self-inner product. -/
theorem centeredDot_self_pos_of_ne {K : ℕ} {x : Fin K → ℝ} {i j : Fin K} (hne : x i ≠ x j) :
    0 < centeredDot x x := by
  refine Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _) ?_
  by_cases hi : x i = meanVec x
  · exact ⟨j, Finset.mem_univ j, mul_self_pos.mpr (sub_ne_zero.mpr (hi ▸ hne.symm))⟩
  · exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr (sub_ne_zero.mpr hi)⟩

/-- A non-constant vector has Pearson self-correlation equal to $1$. -/
theorem pearsonCorr_self_of_ne {K : ℕ} {x : Fin K → ℝ} {i j : Fin K} (hne : x i ≠ x j) :
    pearsonCorr x x = 1 := by
  have hpos := centeredDot_self_pos_of_ne hne
  rw [pearsonCorr, Real.sqrt_mul_self hpos.le, div_self hpos.ne']

/-- A non-constant vector has Spearman self-correlation equal to $1$. -/
theorem spearmanCorr_self_of_lt {K : ℕ} {u : Fin K → ℝ} {i j : Fin K} (hij : u i < u j) :
    spearmanCorr u u = 1 :=
  pearsonCorr_self_of_ne (rankVec_lt_of_lt hij).ne

/-- Two non-constant vectors with identical midrank vectors have Spearman correlation $1$. -/
theorem spearmanCorr_eq_one_of_rankVec_eq {K : ℕ} {u v : Fin K → ℝ}
    (hr : rankVec u = rankVec v) {i j : Fin K} (hij : u i < u j) : spearmanCorr u v = 1 := by
  rw [spearmanCorr, ← hr]; exact pearsonCorr_self_of_ne (rankVec_lt_of_lt hij).ne

/-- Any strictly increasing post-composition $\psi$ preserves Property `(O)` exactly. -/
theorem strictMono_preserves_propertyO {Text : Type*} {B m : ℕ}
    (δO : ℝ) (bootChecks : Fin B → Fin m → Text × Text)
    (S₀ : Text → ℝ) {ψ : ℝ → ℝ} (hψ : StrictMono ψ) :
    SatisfiesPropertyO δO bootChecks (ψ ∘ S₀) ↔ SatisfiesPropertyO δO bootChecks S₀ := by
  have hcnt : ∀ i : Fin m, checkPassCount bootChecks (ψ ∘ S₀) i = checkPassCount bootChecks S₀ i :=
    fun i ↦ by simp only [checkPassCount, Function.comp_apply, hψ.lt_iff_lt]
  have hrate : bootstrapMeanPassRate bootChecks (ψ ∘ S₀) = bootstrapMeanPassRate bootChecks S₀ := by
    simp only [bootstrapMeanPassRate, hcnt]
  simp only [SatisfiesPropertyO, hrate, hcnt]

/-- Any strictly increasing post-composition $\psi$ preserves Property `(R)` exactly. -/
theorem strictMono_preserves_propertyR {Text Emb : Type*} {K : ℕ}
    (δR : ℝ) (cka : Emb → Emb → ℝ) (evalItems : Fin K → Text)
    (S₀ : Emb → Text → ℝ) {ψ : ℝ → ℝ} (hψ : StrictMono ψ) :
    SatisfiesPropertyR δR cka evalItems (fun E T ↦ ψ (S₀ E T)) ↔
      SatisfiesPropertyR δR cka evalItems S₀ := by
  have hsp : ∀ E₁ E₂,
      spearmanCorr (fun i ↦ ψ (S₀ E₁ (evalItems i))) (fun i ↦ ψ (S₀ E₂ (evalItems i))) =
        spearmanCorr (fun i ↦ S₀ E₁ (evalItems i)) (fun i ↦ S₀ E₂ (evalItems i)) :=
    fun E₁ E₂ ↦ spearmanCorr_comp_strictMono hψ hψ
      (fun i ↦ S₀ E₁ (evalItems i)) (fun i ↦ S₀ E₂ (evalItems i))
  simp only [SatisfiesPropertyR, hsp]

/-! ### Case-2 Refutation of Theorem 2 via Affine Compression -/

/-- Strictly increasing affine compression wrapper
$\Phi_\eta(u, v, w) = (1 - \eta) + \eta\,\Phi_0(u, v, w)$ inside $\{S(\cdot; \Phi)\}$. -/
def affineCompressPhi (η : ℝ) (Φ₀ : ℝ → ℝ → ℝ → ℝ) (u v w : ℝ) : ℝ :=
  (1 - η) + η * Φ₀ u v w

/-- Unfolding lemma for `affineCompressPhi`. -/
theorem affineCompressPhi_def (η : ℝ) (Φ₀ : ℝ → ℝ → ℝ → ℝ) (u v w : ℝ) :
    affineCompressPhi η Φ₀ u v w = (1 - η) + η * Φ₀ u v w := by rfl

/-- `profileScalar` with `affineCompressPhi` is the affine post-composition of the base
`profileScalar` on the exact same normalizations and reference sets. -/
theorem profileScalar_affineCompressPhi {Text : Type*} (η : ℝ) (Φ₀ : ℝ → ℝ → ℝ → ℝ)
    (φN φB φI : Finset ℝ → ℝ → ℝ) (RN RB RI : Finset ℝ) (N B I : Text → ℝ) (T : Text) :
    profileScalar (affineCompressPhi η Φ₀) φN φB φI RN RB RI N B I T =
      (1 - η) + η * profileScalar Φ₀ φN φB φI RN RB RI N B I T := by rfl

/-- For $\eta > 0$, $x \mapsto (1 - \eta) + \eta x$ is strictly increasing. -/
theorem affineCompress_strictMono {η : ℝ} (hη : 0 < η) :
    StrictMono (fun x : ℝ ↦ (1 - η) + η * x) := fun _ _ hxy ↦ by
  have := mul_lt_mul_of_pos_left hxy hη; linarith

/-- Universal `(A)` theorem: for any $\varepsilon_A, \delta_A \in (0, 1/2)$, any paraphrase relation
and concatenation, and any $S_0 : \mathrm{Text} \to [0, 1]$, setting
$\eta = \min(\varepsilon_A / 2, \delta_A) \in (0, 1)$ yields $S(T) = (1 - \eta) + \eta S_0(T)$
satisfying Property `(A)`. -/
theorem affineCompress_satisfiesPropertyA {Text : Type*}
    {εA δA : ℝ} (hεA0 : 0 < εA) (hεA1 : εA < 1 / 2) (hδA0 : 0 < δA) (hδA1 : δA < 1 / 2)
    (paraphrase : Text → Text → Prop) (concat : Text → Text → Text)
    {S₀ : Text → ℝ} (hS₀ : ∀ T, S₀ T ∈ Set.Icc (0 : ℝ) 1) :
    let η := min (εA / 2) δA
    0 < η ∧ η < 1 ∧
      SatisfiesPropertyA εA δA paraphrase concat (fun T ↦ (1 - η) + η * S₀ T) := by
  intro η
  have hη_pos : 0 < η := lt_min (by linarith) hδA0
  have hη_eps : η ≤ εA / 2 := min_le_left _ _
  have hη_del : η ≤ δA := min_le_right _ _
  have hη_lt : η < 1 := lt_trans (lt_of_le_of_lt hη_del hδA1) (by norm_num)
  have h1_half : (1 : ℝ) / 2 ≤ 1 - η := by linarith only [hη_eps, hεA1]
  have hb : ∀ T, 1 - η ≤ (1 - η) + η * S₀ T ∧ (1 - η) + η * S₀ T ≤ 1 := fun T ↦ by
    have ⟨h0, h1⟩ := hS₀ T; constructor <;> nlinarith
  refine ⟨hη_pos, hη_lt, ?_, fun u v ↦ (u + v) / 2, (continuous_fst.add continuous_snd).div_const 2,
    ?_⟩
  · intro T T' _
    have ⟨hT0, hT1⟩ := hb T; have ⟨hT'0, hT'1⟩ := hb T'
    have habs : |((1 - η) + η * S₀ T) - ((1 - η) + η * S₀ T')| ≤ η :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul : εA / 2 ≤ εA * ((1 - η) + η * S₀ T) := by nlinarith [hεA0, h1_half, hT0]
    linarith
  · intro T₁ T₂
    have ⟨hc0, hc1⟩ := hb (concat T₁ T₂); have ⟨h10, h11⟩ := hb T₁; have ⟨h20, h21⟩ := hb T₂
    have habs : |((1 - η) + η * S₀ (concat T₁ T₂)) -
        (((1 - η) + η * S₀ T₁) + ((1 - η) + η * S₀ T₂)) / 2| ≤ η :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans hη_del

/-- **Case-2 Refutation of Theorem 2**:
for any $\varepsilon_A, \delta_A \in (0, 1/2)$ and any $\delta_O, \delta_R$, given any bounded
base aggregator $\Phi_0$ in $\{S(\cdot; \Phi)\}$ on shared reference sets
$(\mathcal{R}_N, \mathcal{R}_B, \mathcal{R}_I)$, the affine-compressed aggregator
$\Phi = \mathrm{affineCompressPhi}(\min(\varepsilon_A / 2, \delta_A), \Phi_0)$ lies in
$\{S(\cdot; \Phi)\}$ on the exact same shared reference sets, satisfies `(A)` for every embedding,
and preserves both `(O)` and `(R)`. -/
theorem refute_tradeOffTriangle_noGo {Text Emb : Type*} {B m K : ℕ}
    {εA δA δO δR : ℝ} (hεA0 : 0 < εA) (hεA1 : εA < 1 / 2) (hδA0 : 0 < δA) (hδA1 : δA < 1 / 2)
    (paraphrase : Text → Text → Prop) (concat : Text → Text → Text)
    (bootChecks : Fin B → Fin m → Text × Text)
    (cka : Emb → Emb → ℝ) (evalItems : Fin K → Text)
    (φN φB φI : Finset ℝ → ℝ → ℝ) (RN RB RI : Finset ℝ)
    (N B_prof I : Emb → Text → ℝ) (E₀ : Emb) (Φ₀ : ℝ → ℝ → ℝ → ℝ)
    (hΦ₀ : ∀ E T,
      profileScalar Φ₀ φN φB φI RN RB RI (N E) (B_prof E) (I E) T ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Φ : ℝ → ℝ → ℝ → ℝ,
      let SOfEmb : Emb → Text → ℝ :=
        fun E ↦ profileScalar Φ φN φB φI RN RB RI (N E) (B_prof E) (I E)
      let S₀OfEmb : Emb → Text → ℝ :=
        fun E ↦ profileScalar Φ₀ φN φB φI RN RB RI (N E) (B_prof E) (I E)
      (∀ E, SatisfiesPropertyA εA δA paraphrase concat (SOfEmb E)) ∧
      (SatisfiesPropertyO δO bootChecks (S₀OfEmb E₀) →
        SatisfiesPropertyO δO bootChecks (SOfEmb E₀)) ∧
      (SatisfiesPropertyR δR cka evalItems S₀OfEmb →
        SatisfiesPropertyR δR cka evalItems SOfEmb) := by
  let η : ℝ := min (εA / 2) δA
  have hη : 0 < η := lt_min (by linarith) hδA0
  refine ⟨affineCompressPhi η Φ₀,
    fun E ↦ (affineCompress_satisfiesPropertyA hεA0 hεA1 hδA0 hδA1 paraphrase concat (hΦ₀ E)).2.2,
    fun hO ↦ (strictMono_preserves_propertyO δO bootChecks _ (affineCompress_strictMono hη)).mpr hO,
    fun hR ↦ (strictMono_preserves_propertyR δR cka evalItems _ (affineCompress_strictMono hη)).mpr
      hR⟩

/-! ### Concrete Non-Degenerate Witness Simultaneously Achieving `(A) ∧ (O) ∧ (R)` -/

private lemma centeringMatrix_symm (K : ℕ) : (centeringMatrix K)ᵀ = centeringMatrix K := by
  ext i j; simp [centeringMatrix, Matrix.one_apply, eq_comm]

private lemma centeringMatrix_mul_of_colSum_zero {K d : ℕ} (X : Matrix (Fin K) (Fin d) ℝ)
    (hsum : ∀ r : Fin d, ∑ j : Fin K, X j r = 0) : centeringMatrix K * X = X := by
  rw [centeringMatrix, Matrix.sub_mul, Matrix.one_mul]
  ext i r
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [← Finset.mul_sum, hsum r, mul_zero, sub_zero]

private lemma centeredGram_eq_gramMatrix_of_colSum_zero {K d : ℕ} (X : Matrix (Fin K) (Fin d) ℝ)
    (hsum : ∀ r : Fin d, ∑ j : Fin K, X j r = 0) : centeredGram X = gramMatrix X := by
  unfold centeredGram gramMatrix
  have h1 := centeringMatrix_mul_of_colSum_zero X hsum
  calc centeringMatrix K * (X * Xᵀ) * centeringMatrix K
      = (centeringMatrix K * X) * (Xᵀ * centeringMatrix K) := by simp only [Matrix.mul_assoc]
    _ = (centeringMatrix K * X) * (centeringMatrix K * X)ᵀ := by
          rw [Matrix.transpose_mul, centeringMatrix_symm]
    _ = X * Xᵀ := by rw [h1]

private lemma rankNorm_scale_three {c s : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s < c)
    (t : Fin 3) :
    rankNorm ({c, 2 * c, 3 * c} : Finset ℝ) (c * ((t.1 + 1 : ℕ) : ℝ) + s) =
      ((t.1 + 1 : ℕ) : ℝ) / 3 := by
  have hcard : ({c, 2 * c, 3 * c} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (by linarith)]
    simp [show c ≠ 2 * c by linarith, show c ≠ 3 * c by linarith]
  rw [rankNorm, hcard, rankCount]
  fin_cases t
  · have hf : ({c, 2 * c, 3 * c} : Finset ℝ).filter (· ≤ c + s) = {c} := by
      simp [Finset.filter_insert, Finset.filter_singleton, hs0,
        show ¬ 2 * c ≤ c + s by linarith, show ¬ 3 * c ≤ c + s by linarith]
    simp [hf]
  · have hf : ({c, 2 * c, 3 * c} : Finset ℝ).filter (· ≤ c * 2 + s) = {c, 2 * c} := by
      simp [Finset.filter_insert, Finset.filter_singleton,
        show c ≤ c * 2 + s by linarith, show 2 * c ≤ c * 2 + s by linarith,
        show ¬ 3 * c ≤ c * 2 + s by linarith]
    simp only [Nat.reduceAdd, Nat.cast_ofNat]
    rw [hf, Finset.card_pair (by linarith)]
    norm_num
  · have hf : ({c, 2 * c, 3 * c} : Finset ℝ).filter (· ≤ c * 3 + s) = {c, 2 * c, 3 * c} := by
      simp [Finset.filter_insert, Finset.filter_singleton,
        show c ≤ c * 3 + s by linarith, show 2 * c ≤ c * 3 + s by linarith,
        show 3 * c ≤ c * 3 + s by linarith]
    simp only [Nat.reduceAdd, Nat.cast_ofNat]
    rw [hf, hcard]
    norm_num

private lemma bhCount_fin2_all_pass {p : Fin 2 → ℝ} (hp : ∀ i : Fin 2, p i ≤ 1 / 20) :
    Statistics.bhCount (1 / 20) p = 2 := by
  apply le_antisymm
  · rw [Statistics.bhCount_def]
    simpa using Statistics.stepUpCount_le_card (Statistics.bhThreshold (Fin 2) (1 / 20)) p
  · rw [Statistics.bhCount_def]
    apply Statistics.le_stepUpCount_of_le_card_filter _ _ (by decide) (by simp)
    have hthr : Statistics.bhThreshold (Fin 2) (1 / 20) 2 = 1 / 20 := by
      rw [Statistics.bhThreshold_def]; norm_num
    have hf : (Finset.univ.filter fun i : Fin 2 ↦
        p i ≤ Statistics.bhThreshold (Fin 2) (1 / 20) 2) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ by rw [hthr]; exact hp i
    rw [hf]; simp

/-- **Concrete Non-Vacuity and Simultaneous `(A) ∧ (O) ∧ (R)` Witness**:
explicit non-degenerate benchmark ($K = 3$ texts, $m = 2$ pairwise checks, $B = 5$ bootstrap
resamples, two distinct $3 \times 2$ embedding matrices with genuine `linearCKA` $= 25/\sqrt{760}
\in (1/2, 1)$, distinct raw profiles across embeddings, shared reference sets
$(\{1,2,3\}, \{2,4,6\}, \{10,20,30\})$, non-trivial paraphrase relation and concatenation) on which
$S_{\mathrm{rank}}$ has `Statistics.bhCount (1 / 20) = 2` and satisfies `(O) ∧ (R)`, and its
affine compression inside $\{S(\cdot; \Phi)\}$ satisfies `(A) ∧ (O) ∧ (R)` simultaneously for all
$\varepsilon_A, \delta_A, \delta_O, \delta_R \in (0, 1/2)$. -/
theorem tradeOffTriangle_counterexample_nonvacuous :
    let embMat : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ :=
      fun e ↦ if e = 0 then ![![1, 0], ![0, 1], ![-1, -1]] else ![![2, 0], ![0, 1], ![-2, -1]]
    let cka : Fin 2 → Fin 2 → ℝ := fun e₁ e₂ ↦ linearCKA (embMat e₁) (embMat e₂)
    let RN : Finset ℝ := {1, 2, 3}
    let RB : Finset ℝ := {2, 4, 6}
    let RI : Finset ℝ := {10, 20, 30}
    let N : Fin 2 → Fin 3 → ℝ :=
      fun e t ↦ ((t.1 + 1 : ℕ) : ℝ) + if e = 0 then 0 else 1 / 4
    let B_prof : Fin 2 → Fin 3 → ℝ :=
      fun e t ↦ 2 * ((t.1 + 1 : ℕ) : ℝ) + if e = 0 then 0 else 1 / 2
    let I : Fin 2 → Fin 3 → ℝ :=
      fun e t ↦ 10 * ((t.1 + 1 : ℕ) : ℝ) + if e = 0 then 0 else 1
    let paraphrase : Fin 3 → Fin 3 → Prop :=
      fun t₁ t₂ ↦ t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0)
    let concat : Fin 3 → Fin 3 → Fin 3 := fun t₁ t₂ ↦ max t₁ t₂
    let bootChecks : Fin 5 → Fin 2 → Fin 3 × Fin 3 :=
      fun b i ↦ if i = 0 then (if b.1 < 3 then (1, 0) else (2, 0)) else (2, 1)
    let Φ₀ : ℝ → ℝ → ℝ → ℝ :=
      weightedGeomMean recommendedAlpha recommendedBeta recommendedGamma
    let φ : Finset ℝ → ℝ → ℝ := epsRankNorm recommendedEpsilon
    let S₀ : Fin 2 → Fin 3 → ℝ :=
      fun e ↦ profileScalar Φ₀ φ φ φ RN RB RI (N e) (B_prof e) (I e)
    (embMat 0 ≠ embMat 1) ∧
    (cka 0 1 = 25 / Real.sqrt 760 ∧ cka 0 1 ∈ Set.Ioo (1 / 2 : ℝ) 1) ∧
    (N 0 ≠ N 1) ∧
    (∃ t₁ t₂ : Fin 3, t₁ ≠ t₂ ∧ paraphrase t₁ t₂) ∧
    (Statistics.bhCount (1 / 20)
      (fun i : Fin 2 ↦ binomialOneSidedPVal 5 (checkPassCount bootChecks (S₀ 0) i)) = 2) ∧
    (∀ εA δA δO δR : ℝ,
      0 < εA → εA < 1 / 2 → 0 < δA → δA < 1 / 2 →
      0 < δO → δO < 1 / 2 → 0 < δR → δR < 1 / 2 →
      (SatisfiesPropertyO δO bootChecks (S₀ 0) ∧ SatisfiesPropertyR δR cka id S₀) ∧
      ∃ Φ : ℝ → ℝ → ℝ → ℝ,
        let S : Fin 2 → Fin 3 → ℝ :=
          fun e ↦ profileScalar Φ φ φ φ RN RB RI (N e) (B_prof e) (I e)
        (∀ e, SatisfiesPropertyA εA δA paraphrase concat (S e)) ∧
        (∀ e, SatisfiesPropertyO δO bootChecks (S e)) ∧
        SatisfiesPropertyR δR cka id S) := by
  intro embMat cka RN RB RI N B_prof I paraphrase concat bootChecks Φ₀ φ S₀
  have hcg0 : centeredGram (embMat 0) = gramMatrix (embMat 0) :=
    centeredGram_eq_gramMatrix_of_colSum_zero _ fun r ↦ by
      fin_cases r <;> simp [embMat, Fin.sum_univ_three]
  have hcg1 : centeredGram (embMat 1) = gramMatrix (embMat 1) :=
    centeredGram_eq_gramMatrix_of_colSum_zero _ fun r ↦ by
      fin_cases r <;> simp [embMat, Fin.sum_univ_three]
  have hfn00 : frobeniusInner (gramMatrix (embMat 0)) (gramMatrix (embMat 0)) = 10 := by
    simp only [frobeniusInner, gramMatrix, Matrix.mul_apply, Matrix.transpose_apply, embMat,
      Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hfn11 : frobeniusInner (gramMatrix (embMat 1)) (gramMatrix (embMat 1)) = 76 := by
    simp only [frobeniusInner, gramMatrix, Matrix.mul_apply, Matrix.transpose_apply, embMat,
      Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hfn01 : frobeniusInner (gramMatrix (embMat 0)) (gramMatrix (embMat 1)) = 25 := by
    simp only [frobeniusInner, gramMatrix, Matrix.mul_apply, Matrix.transpose_apply, embMat,
      Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hcka01 : cka 0 1 = 25 / Real.sqrt 760 := by
    change linearCKA (embMat 0) (embMat 1) = 25 / Real.sqrt 760
    rw [linearCKA, hcg0, hcg1, hfn01, hfn00, hfn11]; norm_num
  have hcka_mem : cka 0 1 ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    rw [hcka01, Set.mem_Ioo]
    have hs : 0 < Real.sqrt 760 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨?_, (div_lt_one hs).mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))⟩
    rw [div_lt_div_iff₀ (by norm_num) hs]
    have hlt : Real.sqrt 760 < 50 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hrankN : ∀ e t, rankNorm RN (N e t) = ((t.1 + 1 : ℕ) : ℝ) / 3 := fun e t ↦ by
    have hR : RN = {(1 : ℝ), 2 * 1, 3 * 1} := by norm_num [RN]
    rw [hR]; simp only [N]; split_ifs
    · simpa using rankNorm_scale_three (c := 1) (s := 0) (by norm_num) le_rfl (by norm_num) t
    · simpa using rankNorm_scale_three (c := 1) (s := 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) t
  have hrankB : ∀ e t, rankNorm RB (B_prof e t) = ((t.1 + 1 : ℕ) : ℝ) / 3 := fun e t ↦ by
    have hR : RB = {(2 : ℝ), 2 * 2, 3 * 2} := by norm_num [RB]
    rw [hR]; simp only [B_prof]; split_ifs
    · exact rankNorm_scale_three (c := 2) (s := 0) (by norm_num) le_rfl (by norm_num) t
    · exact rankNorm_scale_three (c := 2) (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num) t
  have hrankI : ∀ e t, rankNorm RI (I e t) = ((t.1 + 1 : ℕ) : ℝ) / 3 := fun e t ↦ by
    have hR : RI = {(10 : ℝ), 2 * 10, 3 * 10} := by norm_num [RI]
    rw [hR]; simp only [I]; split_ifs
    · exact rankNorm_scale_three (c := 10) (s := 0) (by norm_num) le_rfl (by norm_num) t
    · exact rankNorm_scale_three (c := 10) (s := 1) (by norm_num) (by norm_num) (by norm_num) t
  have hS₀_val : ∀ e t,
      S₀ e t = recommendedEpsilon + (1 - recommendedEpsilon) * (((t.1 + 1 : ℕ) : ℝ) / 3) := by
    intro e t
    simp only [S₀, profileScalar, Φ₀, φ, epsRankNorm, hrankN, hrankB, hrankI]
    exact weightedGeomMean_self recommendedParams_valid.1 recommendedParams_valid.2.1
      recommendedParams_valid.2.2.1 (by rw [recommendedEpsilon_def]; positivity)
  have hS₀_mono : ∀ e, StrictMono (S₀ e) := fun e t₁ t₂ hlt ↦ by
    rw [hS₀_val e t₁, hS₀_val e t₂, recommendedEpsilon_def]
    have : ((t₁.1 + 1 : ℕ) : ℝ) < ((t₂.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_lt_add_right hlt 1
    linarith
  have hS₀_mem : ∀ e t, S₀ e t ∈ Set.Icc (0 : ℝ) 1 := fun e t ↦ by
    rw [hS₀_val e t, recommendedEpsilon_def]
    have h1 : ((t.1 + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_of_lt t.2
    have h0 : (0 : ℝ) ≤ ((t.1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hpass : ∀ e i, checkPassCount bootChecks (S₀ e) i = 5 := fun e i ↦ by
    unfold checkPassCount
    have hf : (Finset.univ.filter fun b : Fin 5 ↦
        S₀ e (bootChecks b i).2 < S₀ e (bootChecks b i).1) = Finset.univ :=
      Finset.filter_eq_self.mpr fun b _ ↦ by
        simp only [bootChecks]
        split_ifs <;> exact hS₀_mono e (by decide)
    rw [hf]; simp
  have hpval5 : binomialOneSidedPVal 5 5 = 1 / 32 := by
    rw [binomialOneSidedPVal, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self]; norm_num
  have hbh : ∀ e, Statistics.bhCount (1 / 20)
      (fun i : Fin 2 ↦ binomialOneSidedPVal 5 (checkPassCount bootChecks (S₀ e) i)) = 2 :=
    fun e ↦ bhCount_fin2_all_pass fun i ↦ by rw [hpass e i, hpval5]; norm_num
  have hS₀_O : ∀ δO, 0 < δO → δO < 1 / 2 → ∀ e, SatisfiesPropertyO δO bootChecks (S₀ e) :=
    fun δO hδO0 hδO1 e ↦
      ⟨by
        rw [bootstrapMeanPassRate]
        simp only [hpass e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num; linarith,
       by rw [hbh e]; exact Nat.ceil_le.mpr (by norm_num; linarith)⟩
  have hS₀_R : ∀ δR, δR < 1 / 2 → SatisfiesPropertyR δR cka id S₀ := fun δR hδR1 ↦
    ⟨fun _ ↦ 1, fun _ _ ↦ ⟨by norm_num, le_rfl⟩, fun _ _ _ ↦ by linarith, fun E₁ E₂ _ _ _ ↦ by
      have heq : (fun i : Fin 3 ↦ S₀ E₁ i) = (fun i : Fin 3 ↦ S₀ E₂ i) := by
        funext i; rw [hS₀_val E₁ i, hS₀_val E₂ i]
      simp only [id_eq]
      rw [← heq, spearmanCorr_self_of_lt (hS₀_mono E₁ (show (0 : Fin 3) < 1 by decide))]⟩
  refine ⟨fun heq ↦ by have h := congrArg (fun M ↦ M 0 0) heq; simp [embMat] at h,
    ⟨hcka01, hcka_mem⟩,
    fun heq ↦ by have h := congrFun heq 0; simp [N] at h,
    ⟨0, 1, by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, hbh 0, ?_⟩
  intro εA δA δO δR hεA0 hεA1 hδA0 hδA1 hδO0 hδO1 _ hδR1
  refine ⟨⟨hS₀_O δO hδO0 hδO1 0, hS₀_R δR hδR1⟩, ?_⟩
  let η : ℝ := min (εA / 2) δA
  have hη : 0 < η := lt_min (by linarith) hδA0
  exact ⟨affineCompressPhi η Φ₀,
    fun e ↦ (affineCompress_satisfiesPropertyA hεA0 hεA1 hδA0 hδA1 paraphrase concat
      (hS₀_mem e)).2.2,
    fun e ↦ (strictMono_preserves_propertyO δO bootChecks (S₀ e)
      (affineCompress_strictMono hη)).mpr (hS₀_O δO hδO0 hδO1 e),
    (strictMono_preserves_propertyR δR cka id S₀
      (affineCompress_strictMono hη)).mpr (hS₀_R δR hδR1)⟩

/-! ### Refutation of Line 195's Claim That Min-Max / Affine Is the Only Lipschitz Normalization -/

private lemma abs_arctan_sub_arctan_le (x y : ℝ) :
    |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have hlip : LipschitzWith 1 Real.arctan :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun t ↦ by
      rw [Real.deriv_arctan, ← NNReal.coe_le_coe]
      simp only [NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs, one_div,
        abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + t ^ 2))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
  simpa [Real.dist_eq] using hlip.dist_le_mul x y

/-- **Refutation of line 195's Lipschitz uniqueness claim**:
$\varphi(\mathcal{R}, x) = \frac{4}{\pi}\arctan(\varphi^{\mathrm{mm}}(x; \mathcal{R}))$ is
endpoint-calibrated ($\varphi(\mathcal{R}, \min \mathcal{R}) = 0$,
$\varphi(\mathcal{R}, \max \mathcal{R}) = 1$), strictly increasing, uniformly bounded
($|\varphi(\mathcal{R}, x)| < 2$), and globally Lipschitz on every non-degenerate reference set
$\mathcal{R}$, yet is not affine on $\mathcal{R} = \{0, 1\}$. -/
theorem exists_nonAffine_strictMono_lipschitz_refNorm :
    ∃ φ : Finset ℝ → ℝ → ℝ,
      (∀ (R : Finset ℝ) (hR : R.Nonempty), R.min' hR < R.max' hR →
        φ R (R.min' hR) = 0 ∧ φ R (R.max' hR) = 1) ∧
      (∀ (R : Finset ℝ) (hR : R.Nonempty), R.min' hR < R.max' hR → StrictMono (φ R)) ∧
      (∀ R x, |φ R x| < 2) ∧
      (∀ (R : Finset ℝ) (hR : R.Nonempty), R.min' hR < R.max' hR →
        ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ, |φ R x - φ R y| ≤ L * |x - y|) ∧
      ¬ ∃ a b : ℝ, ∀ x : ℝ, φ ({0, 1} : Finset ℝ) x = a * x + b := by
  refine ⟨fun R x ↦ (4 / Real.pi) * Real.arctan (minMaxScheme R x), ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR hlt
    simp only [minMaxScheme_of_nonempty hR, minMaxNormFinset]
    rw [minMaxNorm_left, minMaxNorm_right hlt.ne, Real.arctan_zero, mul_zero, Real.arctan_one]
    exact ⟨rfl, by field_simp [Real.pi_ne_zero]⟩
  · intro R hR hlt _ _ hxy
    simp only [minMaxScheme_of_nonempty hR, minMaxNormFinset]
    exact mul_lt_mul_of_pos_left (Real.arctan_strictMono (minMaxNorm_strictMono hlt hxy))
      (div_pos (by norm_num) Real.pi_pos)
  · intro R x
    rw [abs_mul, abs_of_pos (div_pos (by norm_num) Real.pi_pos)]
    have hmul := mul_lt_mul_of_pos_left
      (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (minMaxScheme R x), Real.arctan_lt_pi_div_two _⟩)
      (div_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos)
    have htwo : (4 / Real.pi) * (Real.pi / 2) = 2 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  · intro R hR hlt
    refine ⟨(4 / Real.pi) * (R.max' hR - R.min' hR)⁻¹,
      mul_pos (div_pos (by norm_num) Real.pi_pos) (inv_pos.mpr (sub_pos.mpr hlt)), fun x y ↦ ?_⟩
    simp only [minMaxScheme_of_nonempty hR, minMaxNormFinset]
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos (by norm_num) Real.pi_pos)]
    calc (4 / Real.pi) * |Real.arctan (minMaxNorm (R.min' hR) (R.max' hR) x) -
            Real.arctan (minMaxNorm (R.min' hR) (R.max' hR) y)|
        ≤ (4 / Real.pi) * |minMaxNorm (R.min' hR) (R.max' hR) x -
            minMaxNorm (R.min' hR) (R.max' hR) y| :=
          mul_le_mul_of_nonneg_left (abs_arctan_sub_arctan_le _ _)
            (div_nonneg (by norm_num) Real.pi_pos.le)
      _ = (4 / Real.pi) * (R.max' hR - R.min' hR)⁻¹ * |x - y| := by
          rw [minMaxNorm_lipschitz hlt, mul_assoc]
  · rintro ⟨a, b, hab⟩
    have hne : ({0, 1} : Finset ℝ).Nonempty := by simp
    have hmin : ({0, 1} : Finset ℝ).min' hne = 0 := pair_min'_eq (by norm_num)
    have hmax : ({0, 1} : Finset ℝ).max' hne = 1 := pair_max'_eq (by norm_num)
    have hmm : ∀ x : ℝ, minMaxScheme ({0, 1} : Finset ℝ) x = x := fun x ↦ by
      simp [minMaxNormFinset, hmin, hmax, minMaxNorm]
    have h0 := hab 0; dsimp only at h0
    rw [hmm 0, Real.arctan_zero, mul_zero, mul_zero, zero_add] at h0
    have h1 := hab 1; dsimp only at h1
    rw [hmm 1, Real.arctan_one, mul_one, ← h0, add_zero] at h1
    have ha : a = 1 := by rw [← h1]; field_simp [Real.pi_ne_zero]
    have h2 := hab 2; dsimp only at h2
    rw [hmm 2, ha, ← h0, one_mul, add_zero] at h2
    have harctan2 : Real.arctan 2 = Real.pi / 2 := by
      have hmul := congrArg (fun t ↦ (Real.pi / 4) * t) h2
      have hL : Real.pi / 4 * (4 / Real.pi * Real.arctan 2) = Real.arctan 2 := by
        field_simp [Real.pi_ne_zero]
      have hR : Real.pi / 4 * 2 = Real.pi / 2 := by ring
      linarith
    linarith [Real.arctan_lt_pi_div_two 2]

end Papers.arxiv_2606_11222

end
