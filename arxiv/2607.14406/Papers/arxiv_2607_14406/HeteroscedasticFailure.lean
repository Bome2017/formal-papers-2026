module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Better Privacy Guarantees
   for Larger Groups", arXiv:2607.14406 (v1), https://arxiv.org/abs/2607.14406. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Gaussian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2607_14406.Problem

import PaperLib.InformationTheory.Renyi.DataProcessing
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Failure of the Unequal-Variance Gaussian Mechanism

This module formalizes the analysis of the deterministic heteroscedastic Gaussian mechanism
$X_n \sim \mathcal{N}(n, r^2 n^2)$ from `arXiv:2607.14406v1`. Although $X_n$ achieves the
positive-count expected relative-error target $\mathbb{E}|X_n - n| \le r n$, unequal neighboring
variances create a tail obstruction in the reverse Rényi divergence:

1. **Unequal-variance Gaussian finiteness criterion**: for Gaussians $P = \mathcal{N}(\mu_P, s_P^2)$
   and $Q = \mathcal{N}(\mu_Q, s_Q^2)$ with positive variances and $\alpha > 1$,
   $D_\alpha(P \Vert Q) < \infty$ if and only if $\alpha s_Q^2 + (1 - \alpha) s_P^2 > 0$.
2. **Boundary edge $0 \leftrightarrow 1$ failure**: since $X_0 = \delta_0$ and $X_1 \sim
   \mathcal{N}(1, r^2)$ is nondegenerate for $r > 0$, $X_1$ is not absolutely continuous with
   respect to $X_0$, so $D_\alpha(X_1 \Vert X_0) = \infty$ for every $\alpha > 1$.
3. **Positive edge $n \leftrightarrow n + 1$ threshold**: for $n \ge 1$ and $\alpha > 1$, the
   forward divergence $D_\alpha(X_n \Vert X_{n+1})$ is always finite, whereas the reverse
   divergence $D_\alpha(X_{n+1} \Vert X_n)$ is finite if and only if $\alpha < \frac{(n+1)^2}{2n+1}$
   and equals $\infty$ whenever $\alpha \ge \frac{(n+1)^2}{2n+1}$.
4. **Full-mechanism failure**: on any nonempty data universe, the coordinate-wise independent
   mechanism releasing $X_{x_i(D)}$ fails count-dependent $v$-group-wise zCDP for every budget
   $v : \mathbb{N} \to \mathbb{R}$, both at the zero-count boundary edge and on every positive edge.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.14406».renyiDiv_gaussianReal_var_lt_top_iff`,
  `Papers.«arxiv-2607.14406».renyiDiv_gaussianReal_lt_top_iff`: necessary and sufficient variance
  condition for finiteness of $D_\alpha(\mathcal{N}(\mu_P, s_P^2) \Vert \mathcal{N}(\mu_Q, s_Q^2))$
  at orders $\alpha > 1$.
- `Papers.«arxiv-2607.14406».heteroGaussianLaw`,
  `Papers.«arxiv-2607.14406».heteroGaussianLaw_def`,
  `Papers.«arxiv-2607.14406».heteroGaussianLaw_zero`,
  `Papers.«arxiv-2607.14406».heteroGaussianLaw_utility_le`: marginal law
  $X_n \sim \mathcal{N}(n, r^2 n^2)$, its collapse to $\delta_0$ at $n = 0$, and its expected
  absolute error bound $\mathbb{E}|X_n - n| \le r n$.
- `Papers.«arxiv-2607.14406».heteroGaussianLaw_one_zero_eq_top`: infinite reverse Rényi divergence
  $D_\alpha(X_1 \Vert X_0) = \infty$ for all $\alpha > 1$ across the $0 \leftrightarrow 1$ edge.
- `Papers.«arxiv-2607.14406».heteroGaussianLaw_succ_lt_top_iff`,
  `Papers.«arxiv-2607.14406».heteroGaussianLaw_succ_eq_top_of_ge`,
  `Papers.«arxiv-2607.14406».heteroGaussianLaw_forward_lt_top`: sharp Rényi order threshold
  $\alpha < \frac{(n+1)^2}{2n+1}$ for $D_\alpha(X_{n+1} \Vert X_n) < \infty$ at $n \ge 1$ and
  finiteness of the forward direction $D_\alpha(X_n \Vert X_{n+1})$.
- `Papers.«arxiv-2607.14406».heteroGaussianMechanism`,
  `Papers.«arxiv-2607.14406».heteroGaussianMechanism_def`,
  `Papers.«arxiv-2607.14406».heteroGaussianMechanism_map_eval`,
  `Papers.«arxiv-2607.14406».heteroGaussianMechanism_satisfiesPositiveUtility`: the full
  heteroscedastic Gaussian histogram mechanism and verification that it meets
  `SatisfiesPositiveUtility`.
- `Papers.«arxiv-2607.14406».heteroGaussianMechanism_replicate_succ_renyiDiv_eq_top`,
  `Papers.«arxiv-2607.14406».heteroGaussianMechanism_not_isGroupZCDP`,
  `Papers.«arxiv-2607.14406».heteroGaussianMechanism_fails_positive_edge`,
  `Papers.«arxiv-2607.14406».heteroGaussianMechanism_not_positive_zCDP`: impossibility of
  count-dependent group-wise zCDP for `heteroGaussianMechanism` at the boundary edge and across
  every positive-count neighboring edge.

## Source correspondence

From `main.tex` (`arXiv:2607.14406v1`), Section `\label{sec:hetero}`:
- Equation `\eqref{eq:hetero}` (lines 960--963): `heteroGaussianLaw`, `heteroGaussianMechanism`,
  `heteroGaussianLaw_utility_le`, `heteroGaussianMechanism_satisfiesPositiveUtility`.
- `\label[lemma]{lem:unequal-gaussian}` and Equation `\eqref{eq:gaussian-finite}` (lines 966--982):
  `renyiDiv_gaussianReal_var_lt_top_iff`, `renyiDiv_gaussianReal_lt_top_iff`.
- Boundary edge $0 \leftrightarrow 1$ failure (lines 984--989): `heteroGaussianLaw_one_zero_eq_top`,
  `heteroGaussianMechanism_not_isGroupZCDP`.
- Positive edge $n \leftrightarrow n + 1$ threshold and Equation `\eqref{eq:alpha-threshold}`
  (lines 991--1001): `heteroGaussianLaw_succ_lt_top_iff`, `heteroGaussianLaw_succ_eq_top_of_ge`,
  `heteroGaussianLaw_forward_lt_top`, `heteroGaussianMechanism_replicate_succ_renyiDiv_eq_top`,
  `heteroGaussianMechanism_fails_positive_edge`, `heteroGaussianMechanism_not_positive_zCDP`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_14406

/-! ### Finite Rényi divergence criterion for unequal-variance Gaussians -/

section UnequalGaussianRenyi

/-- **Finite Rényi divergence for unequal Gaussians (variance form)**: for nonzero variances
$v_P, v_Q > 0$ and real order $\alpha > 1$,
$D_\alpha(\mathcal{N}(\mu_P, v_P) \Vert \mathcal{N}(\mu_Q, v_Q)) < \infty$ if and only if
$\alpha v_Q + (1 - \alpha) v_P > 0$. -/
theorem renyiDiv_gaussianReal_var_lt_top_iff (μP μQ : ℝ) {vP vQ : ℝ≥0}
    (hvP : vP ≠ 0) (hvQ : vQ ≠ 0) {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) (gaussianReal μP vP) (gaussianReal μQ vQ) < ⊤ ↔
      0 < α * (vQ : ℝ) + (1 - α) * (vP : ℝ) := by
  refine ⟨fun hlt ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hle
    push Not at hle
    have hσ : (1 - α) * (vP : ℝ) + α * (vQ : ℝ) ≤ 0 := by linarith
    exact hlt.ne (renyiDiv_gaussianReal_of_nonpos μP μQ hvP hvQ hα hσ)
  · have hσ : 0 < (1 - α) * (vP : ℝ) + α * (vQ : ℝ) := by linarith
    rw [renyiDiv_gaussianReal_of_pos μP μQ hvP hvQ (zero_lt_one.trans hα) hα.ne' hσ]
    exact ENNReal.ofReal_lt_top

/-- **Finite Rényi divergence for unequal Gaussians (standard-deviation form)**: for positive
standard deviations $s_P, s_Q > 0$ and real order $\alpha > 1$,
$D_\alpha(\mathcal{N}(\mu_P, s_P^2) \Vert \mathcal{N}(\mu_Q, s_Q^2)) < \infty$ if and only if
$\alpha s_Q^2 + (1 - \alpha) s_P^2 > 0$. -/
theorem renyiDiv_gaussianReal_lt_top_iff (μP μQ sP sQ α : ℝ)
    (hsP : 0 < sP) (hsQ : 0 < sQ) (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α)
        (gaussianReal μP (Real.toNNReal (sP ^ 2)))
        (gaussianReal μQ (Real.toNNReal (sQ ^ 2))) < ⊤ ↔
      0 < α * sQ ^ 2 + (1 - α) * sP ^ 2 := by
  have hvP : Real.toNNReal (sP ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hsP)).ne'
  have hvQ : Real.toNNReal (sQ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hsQ)).ne'
  rw [renyiDiv_gaussianReal_var_lt_top_iff μP μQ hvP hvQ hα,
    Real.coe_toNNReal _ (sq_nonneg sP), Real.coe_toNNReal _ (sq_nonneg sQ)]

end UnequalGaussianRenyi

/-! ### Marginal laws $X_n \sim \mathcal{N}(n, r^2 n^2)$: utility and edge divergences -/

section HeteroGaussianLaw

/-- Marginal output distribution $X_n \sim \mathcal{N}(n, r^2 n^2)$ of the heteroscedastic
Gaussian mechanism at integer count $n$. -/
noncomputable def heteroGaussianLaw (r : ℝ) (n : ℕ) : Measure ℝ :=
  gaussianReal (n : ℝ) (Real.toNNReal ((r * (n : ℝ)) ^ 2))

/-- Definitional unfolding of `heteroGaussianLaw`. -/
lemma heteroGaussianLaw_def (r : ℝ) (n : ℕ) :
    heteroGaussianLaw r n = gaussianReal (n : ℝ) (Real.toNNReal ((r * (n : ℝ)) ^ 2)) :=
  rfl

instance isProbabilityMeasure_heteroGaussianLaw (r : ℝ) (n : ℕ) :
    IsProbabilityMeasure (heteroGaussianLaw r n) := by
  rw [heteroGaussianLaw_def]; infer_instance

/-- At count zero, the heteroscedastic Gaussian law collapses to the point mass $\delta_0$. -/
@[simp, grind =]
lemma heteroGaussianLaw_zero (r : ℝ) : heteroGaussianLaw r 0 = Measure.dirac 0 := by
  simp [heteroGaussianLaw_def]

/-- For any $r > 0$ and count $n \in \mathbb{N}$, the heteroscedastic Gaussian law
$\mathcal{N}(n, r^2 n^2)$ has integrable absolute error and satisfies
$\mathbb{E}|X_n - n| \le r n$. -/
theorem heteroGaussianLaw_utility_le {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun y : ℝ ↦ |y - (n : ℝ)|) (heteroGaussianLaw r n) ∧
      ∫ y : ℝ, |y - (n : ℝ)| ∂(heteroGaussianLaw r n) ≤ r * (n : ℝ) := by
  rw [heteroGaussianLaw_def]
  set v : ℝ≥0 := Real.toNNReal ((r * (n : ℝ)) ^ 2)
  refine ⟨?_, ?_⟩
  · have hsub : Integrable (fun y : ℝ ↦ y - (n : ℝ)) (gaussianReal (n : ℝ) v) :=
      ((memLp_id_gaussianReal' (μ := (n : ℝ)) (v := v) 1 (by simp)).integrable le_rfl).sub
        (integrable_const (n : ℝ))
    simpa only [Real.norm_eq_abs] using hsub.norm
  · have hm := integral_abs_sub_pow_gaussianReal (n : ℝ) v 1
    simp only [pow_one, Nat.cast_one] at hm
    rw [hm, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_div (by positivity)]
    have hv_coe : (v : ℝ) = (r * (n : ℝ)) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
    have hdiv_le : 2 * (v : ℝ) / Real.pi ≤ (v : ℝ) := by
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [Real.two_le_pi, v.coe_nonneg]
    calc Real.sqrt (2 * (v : ℝ) / Real.pi)
        ≤ Real.sqrt (v : ℝ) := Real.sqrt_le_sqrt hdiv_le
      _ = Real.sqrt ((r * (n : ℝ)) ^ 2) := by rw [hv_coe]
      _ = r * (n : ℝ) := Real.sqrt_sq (mul_nonneg hr.le (Nat.cast_nonneg n))

private lemma renyiDiv_ofReal_eq_top_of_not_ac {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {α : ℝ} (hα : 1 < α) (hμν : ¬ μ ≪ ν) :
    renyiDiv (ENNReal.ofReal α) μ ν = ∞ := by
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', hellingerIntegral_of_one_lt_of_not_ac hα hμν,
    ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hα)),
    EReal.toENNReal_top]

/-- **Zero-count boundary failure**: for every $r > 0$ and every Rényi order $\alpha > 1$,
the reverse divergence $D_\alpha(X_1 \Vert X_0)$ from $X_1 \sim \mathcal{N}(1, r^2)$ to
$X_0 = \delta_0$ is infinite because $X_1$ is not absolutely continuous with respect to $X_0$. -/
theorem heteroGaussianLaw_one_zero_eq_top {r : ℝ} (hr : 0 < r) {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) (heteroGaussianLaw r 1) (heteroGaussianLaw r 0) = ∞ := by
  refine renyiDiv_ofReal_eq_top_of_not_ac hα fun hac ↦ ?_
  have h0_compl : heteroGaussianLaw r 0 ({(0 : ℝ)}ᶜ) = 0 := by
    rw [heteroGaussianLaw_zero]
    simp
  have h1_compl : heteroGaussianLaw r 1 ({(0 : ℝ)}ᶜ) = 0 := hac h0_compl
  have hv₁ : Real.toNNReal ((r * ((1 : ℕ) : ℝ)) ^ 2) ≠ 0 :=
    (Real.toNNReal_pos.mpr (by positivity)).ne'
  have h1_zero : heteroGaussianLaw r 1 {(0 : ℝ)} = 0 := by
    rw [heteroGaussianLaw_def]
    exact (nullSingletonClass_gaussianReal hv₁).measure_singleton 0
  have h1_compl_one : heteroGaussianLaw r 1 ({(0 : ℝ)}ᶜ) = 1 := by
    have huniv : heteroGaussianLaw r 1 {(0 : ℝ)} + heteroGaussianLaw r 1 ({(0 : ℝ)}ᶜ) = 1 := by
      rw [measure_add_measure_compl (measurableSet_singleton (0 : ℝ)), measure_univ]
    rwa [h1_zero, zero_add] at huniv
  exact zero_ne_one (h1_compl.symm.trans h1_compl_one)

private lemma hetero_threshold_algebra (r α : ℝ) (n : ℕ) :
    α * (r * (n : ℝ)) ^ 2 + (1 - α) * (r * (((n + 1 : ℕ) : ℝ))) ^ 2 =
      r ^ 2 * (((n : ℝ) + 1) ^ 2 - α * (2 * (n : ℝ) + 1)) := by
  push_cast
  ring

/-- **Positive-edge Rényi divergence threshold**: for $r > 0$, count $n \ge 1$, and order
$\alpha > 1$, the reverse Rényi divergence $D_\alpha(X_{n+1} \Vert X_n)$ is finite if and only
if $\alpha < \frac{(n + 1)^2}{2n + 1}$. -/
theorem heteroGaussianLaw_succ_lt_top_iff {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) (heteroGaussianLaw r (n + 1)) (heteroGaussianLaw r n) < ⊤ ↔
      α < ((n : ℝ) + 1) ^ 2 / (2 * (n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsP : 0 < r * ((n + 1 : ℕ) : ℝ) := by positivity
  have hsQ : 0 < r * (n : ℝ) := mul_pos hr hn_pos
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  rw [heteroGaussianLaw_def, heteroGaussianLaw_def,
    renyiDiv_gaussianReal_lt_top_iff _ _ _ _ α hsP hsQ hα,
    hetero_threshold_algebra, mul_pos_iff_of_pos_left (sq_pos_of_pos hr),
    sub_pos, lt_div_iff₀ hden]

/-- **Supercritical positive-edge divergence**: for $r > 0$, count $n \ge 1$, and any order
$\alpha \ge \frac{(n + 1)^2}{2n + 1}$, the reverse Rényi divergence $D_\alpha(X_{n+1} \Vert X_n)$
is infinite. -/
theorem heteroGaussianLaw_succ_eq_top_of_ge {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : ((n : ℝ) + 1) ^ 2 / (2 * (n : ℝ) + 1) ≤ α) :
    renyiDiv (ENNReal.ofReal α) (heteroGaussianLaw r (n + 1)) (heteroGaussianLaw r n) = ∞ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hsP : 0 < r * ((n + 1 : ℕ) : ℝ) := by positivity
  have hsQ : 0 < r * (n : ℝ) := mul_pos hr hn_pos
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hthresh_gt : 1 < ((n : ℝ) + 1) ^ 2 / (2 * (n : ℝ) + 1) := by
    rw [one_lt_div hden]
    nlinarith
  have hα_gt : 1 < α := hthresh_gt.trans_le hα
  have hle : α * (r * (n : ℝ)) ^ 2 + (1 - α) * (r * ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 0 := by
    rw [hetero_threshold_algebra]
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) ?_
    have hmul : ((n : ℝ) + 1) ^ 2 ≤ α * (2 * (n : ℝ) + 1) := (div_le_iff₀ hden).mp hα
    linarith
  rw [heteroGaussianLaw_def, heteroGaussianLaw_def]
  exact renyiDiv_gaussianReal_stdDev_of_nonpos _ _ hsP hsQ hα_gt (by linarith)

/-- For $r > 0$, count $n \ge 1$, and every $\alpha > 1$, the forward Rényi divergence
$D_\alpha(X_n \Vert X_{n+1})$ from smaller to larger variance remains finite, showing that the
positive-edge obstruction occurs specifically in the reverse direction. -/
theorem heteroGaussianLaw_forward_lt_top {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) (heteroGaussianLaw r n) (heteroGaussianLaw r (n + 1)) < ⊤ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsP : 0 < r * (n : ℝ) := mul_pos hr hn_pos
  have hsQ : 0 < r * ((n + 1 : ℕ) : ℝ) := by positivity
  rw [heteroGaussianLaw_def, heteroGaussianLaw_def,
    renyiDiv_gaussianReal_lt_top_iff _ _ _ _ α hsP hsQ hα]
  have hid : α * (r * ((n + 1 : ℕ) : ℝ)) ^ 2 + (1 - α) * (r * (n : ℝ)) ^ 2 =
      r ^ 2 * ((n : ℝ) ^ 2 + α * (2 * (n : ℝ) + 1)) := by
    push_cast
    ring
  rw [hid]
  positivity

end HeteroGaussianLaw

/-! ### Full heteroscedastic Gaussian histogram mechanism and failure of group-wise zCDP -/

section HeteroGaussianMechanism

/-- Heteroscedastic Gaussian histogram mechanism releasing independent samples
$X_{x_i(D)} \sim \mathcal{N}(x_i(D), r^2 x_i(D)^2)$ across all groups $i \in \{0, \dots, k-1\}$. -/
noncomputable def heteroGaussianMechanism (U : Type*) (k : ℕ) (groupOf : U → Fin k)
    (r : ℝ) (D : Multiset U) : Measure (Fin k → ℝ) :=
  Measure.pi (fun i ↦ heteroGaussianLaw r (groupCount groupOf i D))

/-- Definitional unfolding of `heteroGaussianMechanism`. -/
lemma heteroGaussianMechanism_def (U : Type*) (k : ℕ) (groupOf : U → Fin k)
    (r : ℝ) (D : Multiset U) :
    heteroGaussianMechanism U k groupOf r D =
      Measure.pi (fun i ↦ heteroGaussianLaw r (groupCount groupOf i D)) :=
  rfl

instance isProbabilityMeasure_heteroGaussianMechanism (U : Type*) (k : ℕ)
    (groupOf : U → Fin k) (r : ℝ) (D : Multiset U) :
    IsProbabilityMeasure (heteroGaussianMechanism U k groupOf r D) := by
  rw [heteroGaussianMechanism_def]; infer_instance

/-- Coordinate marginal of `heteroGaussianMechanism` on group $i$ is `heteroGaussianLaw` at
count `groupCount groupOf i D`. -/
@[simp]
lemma heteroGaussianMechanism_map_eval (U : Type*) (k : ℕ) (groupOf : U → Fin k)
    (r : ℝ) (D : Multiset U) (i : Fin k) :
    (heteroGaussianMechanism U k groupOf r D).map (fun y : Fin k → ℝ ↦ y i) =
      heteroGaussianLaw r (groupCount groupOf i D) := by
  rw [heteroGaussianMechanism_def]
  exact (measurePreserving_eval (fun j ↦ heteroGaussianLaw r (groupCount groupOf j D)) i).map_eq

variable {U : Type*} {k : ℕ}

/-- For any $r > 0$, `heteroGaussianMechanism` satisfies the positive-count expected
relative-error criterion `SatisfiesPositiveUtility`. -/
theorem heteroGaussianMechanism_satisfiesPositiveUtility (groupOf : U → Fin k)
    {r : ℝ} (hr : 0 < r) :
    SatisfiesPositiveUtility groupOf (heteroGaussianMechanism U k groupOf r) r := by
  rw [satisfiesPositiveUtility_def]
  intro D i _
  obtain ⟨hint, hle⟩ := heteroGaussianLaw_utility_le hr (groupCount groupOf i D)
  have hmeas_i : Measurable (fun y : Fin k → ℝ ↦ y i) := measurable_pi_apply i
  have hmap := heteroGaussianMechanism_map_eval U k groupOf r D i
  refine ⟨?_, ?_⟩
  · exact (integrable_map_measure (g := fun z : ℝ ↦ |z - (groupCount groupOf i D : ℝ)|)
      (by fun_prop) hmeas_i.aemeasurable).mp (hmap.symm ▸ hint)
  · rw [← integral_map hmeas_i.aemeasurable
      (f := fun z : ℝ ↦ |z - (groupCount groupOf i D : ℝ)|) (by fun_prop), hmap]
    exact hle

/-- On any positive-count replicated neighboring pair $D = \{u_0^n\}$ and $D' = \{u_0^{n+1}\}$
with $n \ge 1$ and $u_0 \in U_i$, the reverse Rényi divergence of `heteroGaussianMechanism` is
infinite for every $\alpha \ge \frac{(n + 1)^2}{2n + 1}$. -/
theorem heteroGaussianMechanism_replicate_succ_renyiDiv_eq_top (groupOf : U → Fin k)
    {u₀ : U} {i : Fin k} (hu : groupOf u₀ = i) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : ((n : ℝ) + 1) ^ 2 / (2 * (n : ℝ) + 1) ≤ α) :
    renyiDiv (ENNReal.ofReal α)
      (heteroGaussianMechanism U k groupOf r (Multiset.replicate (n + 1) u₀))
      (heteroGaussianMechanism U k groupOf r (Multiset.replicate n u₀)) = ∞ := by
  have hdp : renyiDiv (ENNReal.ofReal α)
      ((heteroGaussianMechanism U k groupOf r (Multiset.replicate (n + 1) u₀)).map
        (fun y : Fin k → ℝ ↦ y i))
      ((heteroGaussianMechanism U k groupOf r (Multiset.replicate n u₀)).map
        (fun y : Fin k → ℝ ↦ y i)) ≤
      renyiDiv (ENNReal.ofReal α)
        (heteroGaussianMechanism U k groupOf r (Multiset.replicate (n + 1) u₀))
        (heteroGaussianMechanism U k groupOf r (Multiset.replicate n u₀)) :=
    renyiDiv_map_le (ENNReal.ofReal α) (measurable_pi_apply i)
  rw [heteroGaussianMechanism_map_eval, heteroGaussianMechanism_map_eval,
    groupCount_replicate_self hu (n + 1), groupCount_replicate_self hu n,
    heteroGaussianLaw_succ_eq_top_of_ge hr hn hα] at hdp
  exact eq_top_iff.mpr hdp

/-- **Boundary failure of the heteroscedastic Gaussian mechanism**: on any nonempty data
universe, for any $r > 0$ and any candidate budget $v : \mathbb{N} \to \mathbb{R}$,
`heteroGaussianMechanism` fails count-dependent $v$-group-wise zCDP because the
$0 \leftrightarrow 1$ boundary edge has infinite reverse Rényi divergence at order $\alpha = 2$. -/
theorem heteroGaussianMechanism_not_isGroupZCDP [Nonempty U] (groupOf : U → Fin k)
    {r : ℝ} (hr : 0 < r) (v : ℕ → ℝ) :
    ¬ IsGroupZCDP groupOf (heteroGaussianMechanism U k groupOf r) v := by
  intro hzcdp
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let i : Fin k := groupOf u₀
  let D₀ : Multiset U := Multiset.replicate 0 u₀
  let D₁ : Multiset U := Multiset.replicate 1 u₀
  have hadj : NeighborInGroup groupOf i D₀ D₁ :=
    neighborInGroup_replicate_succ (rfl : groupOf u₀ = i) 0
  have hα : (1 : ℝ) < 2 := by norm_num
  have hbound := hzcdp.renyiDiv_le hadj.symm hα
  have hdp : renyiDiv (ENNReal.ofReal 2)
      ((heteroGaussianMechanism U k groupOf r D₁).map (fun y : Fin k → ℝ ↦ y i))
      ((heteroGaussianMechanism U k groupOf r D₀).map (fun y : Fin k → ℝ ↦ y i)) ≤
      renyiDiv (ENNReal.ofReal 2)
        (heteroGaussianMechanism U k groupOf r D₁)
        (heteroGaussianMechanism U k groupOf r D₀) :=
    renyiDiv_map_le (ENNReal.ofReal 2) (measurable_pi_apply i)
  rw [heteroGaussianMechanism_map_eval, heteroGaussianMechanism_map_eval,
    groupCount_replicate_self (rfl : groupOf u₀ = i) 1,
    groupCount_replicate_self (rfl : groupOf u₀ = i) 0,
    heteroGaussianLaw_one_zero_eq_top hr hα] at hdp
  exact lt_irrefl ∞ ((hdp.trans hbound).trans_lt ENNReal.ofReal_lt_top)

/-- **Positive-edge failure of the heteroscedastic Gaussian mechanism**: on any nonempty data
universe, for any $r > 0$, any positive count $n \ge 1$, and any finite bound $B \in \mathbb{R}$,
there exist neighboring datasets $D, D'$ differing in some group $i$ with maximum count $n + 1$
and an order $\alpha > 1$ at which the reverse Rényi divergence of `heteroGaussianMechanism`
exceeds $\mathrm{ofReal}(B)$. -/
theorem heteroGaussianMechanism_fails_positive_edge [Nonempty U] (groupOf : U → Fin k)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) (B : ℝ) :
    ∃ (D D' : Multiset U) (i : Fin k) (α : ℝ),
      NeighborInGroup groupOf i D D' ∧
      max (groupCount groupOf i D) (groupCount groupOf i D') = n + 1 ∧
      1 < α ∧
      ENNReal.ofReal B < renyiDiv (ENNReal.ofReal α)
        (heteroGaussianMechanism U k groupOf r D')
        (heteroGaussianMechanism U k groupOf r D) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let i : Fin k := groupOf u₀
  let D : Multiset U := Multiset.replicate n u₀
  let D' : Multiset U := Multiset.replicate (n + 1) u₀
  let α : ℝ := ((n : ℝ) + 1) ^ 2 / (2 * (n : ℝ) + 1)
  have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hα : 1 < α := by
    dsimp only [α]
    rw [one_lt_div hden]
    nlinarith
  have hmax : max (groupCount groupOf i D) (groupCount groupOf i D') = n + 1 := by
    dsimp only [D, D']
    rw [groupCount_replicate_self (rfl : groupOf u₀ = i) n,
      groupCount_replicate_self (rfl : groupOf u₀ = i) (n + 1)]
    exact Nat.max_eq_right (Nat.le_succ n)
  have hdiv : renyiDiv (ENNReal.ofReal α)
      (heteroGaussianMechanism U k groupOf r D')
      (heteroGaussianMechanism U k groupOf r D) = ∞ :=
    heteroGaussianMechanism_replicate_succ_renyiDiv_eq_top groupOf
      (rfl : groupOf u₀ = i) hr hn le_rfl
  refine ⟨D, D', i, α, neighborInGroup_replicate_succ (rfl : groupOf u₀ = i) n, hmax, hα, ?_⟩
  rw [hdiv]
  exact ENNReal.ofReal_lt_top

/-- Even if the zero-count boundary edge $0 \leftrightarrow 1$ is excluded, no real-valued
budget $v : \mathbb{N} \to \mathbb{R}$ can bound the two-sided Rényi divergence of
`heteroGaussianMechanism` across positive-count neighboring pairs for all $\alpha > 1$. -/
theorem heteroGaussianMechanism_not_positive_zCDP [Nonempty U] (groupOf : U → Fin k)
    {r : ℝ} (hr : 0 < r) (v : ℕ → ℝ) :
    ¬ (∀ ⦃D D' : Multiset U⦄ ⦃i : Fin k⦄,
        NeighborInGroup groupOf i D D' →
        1 ≤ groupCount groupOf i D →
        1 ≤ groupCount groupOf i D' →
        ∀ α : ℝ, 1 < α →
          max (renyiDiv (ENNReal.ofReal α)
                (heteroGaussianMechanism U k groupOf r D)
                (heteroGaussianMechanism U k groupOf r D'))
              (renyiDiv (ENNReal.ofReal α)
                (heteroGaussianMechanism U k groupOf r D')
                (heteroGaussianMechanism U k groupOf r D)) ≤
            ENNReal.ofReal (α * v (max (groupCount groupOf i D) (groupCount groupOf i D')))) := by
  intro hpos
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let i : Fin k := groupOf u₀
  let D₁ : Multiset U := Multiset.replicate 1 u₀
  let D₂ : Multiset U := Multiset.replicate 2 u₀
  have hadj : NeighborInGroup groupOf i D₁ D₂ :=
    neighborInGroup_replicate_succ (rfl : groupOf u₀ = i) 1
  have hc₁ : 1 ≤ groupCount groupOf i D₁ := by
    dsimp only [D₁]
    rw [groupCount_replicate_self (rfl : groupOf u₀ = i) 1]
  have hc₂ : 1 ≤ groupCount groupOf i D₂ := by
    dsimp only [D₂]
    rw [groupCount_replicate_self (rfl : groupOf u₀ = i) 2]
    exact Nat.le_add_left 1 1
  have hα : (1 : ℝ) < ((1 : ℕ) + 1) ^ 2 / (2 * (1 : ℕ) + 1) := by norm_num
  have hbound := (le_max_right _ _).trans (hpos hadj hc₁ hc₂ _ hα)
  have hdiv := heteroGaussianMechanism_replicate_succ_renyiDiv_eq_top groupOf
    (rfl : groupOf u₀ = i) hr le_rfl le_rfl
  change renyiDiv (ENNReal.ofReal (((1 : ℕ) + 1) ^ 2 / (2 * (1 : ℕ) + 1)))
    (heteroGaussianMechanism U k groupOf r D₂)
    (heteroGaussianMechanism U k groupOf r D₁) ≤ _ at hbound
  rw [hdiv] at hbound
  exact lt_irrefl ∞ (hbound.trans_lt ENNReal.ofReal_lt_top)

end HeteroGaussianMechanism

end Papers.arxiv_2607_14406
