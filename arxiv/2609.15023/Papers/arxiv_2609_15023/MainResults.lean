module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi,
"From torpid to rapid mixing: group averaging for a weakly interacting Ising star",
arXiv:2609.15023v1, https://arxiv.org/abs/2609.15023v1.
Original paper copyright (c) 2026 Michael C. H. Choi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2609.15023/README.md.
-/

public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import Papers.arxiv_2609_15023.Defs
public import Papers.arxiv_2609_15023.FastMixing
public import Papers.arxiv_2609_15023.SlowMixing

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Mixing-Time and Exponential-to-Polynomial Separation Results for the Ising Star

General spectral-gap mixing-time inequalities for positive-semidefinite reversible primitive
chains, minimum stationary mass bounds, the main slow- and fast-mixing theorem for the weakly
interacting Ising star, the uniform exponential-vs-polynomial mixing-time and computational-work
separation (`arXiv:2609.15023v1`), and an explicit frustrated $d = 4$ boundary witness.

## Main declarations

- **General spectral mixing-time and stationary mass bounds**:
  `mixingTime_le_ceil_of_spectralGap_ge`, `le_mixingTime_of_spectralGap_le`,
  `log_inv_inf'_isingStarGibbs_le`, `half_mul_log_inv_inf'_isingStarGibbs_le`.
- **Main spectral-gap and mixing-time bounds**: `theorem_main_slowGap`, `theorem_main_slowMix`,
  `theorem_main_fastGap_mult`, `theorem_main_fastGap_add`, `theorem_main_fastMix_mult`,
  `theorem_main_fastMix_add`, `theorem_main_fastMix_mult_real`, `theorem_main_fastMix_add_real`,
  `theorem_main`.
- **Exponential vs. polynomial separation and computational work**: `isingStarSepConst`,
  `isingStarSepConst_def`, `isingStarSepConst_pos`, `mul_log_cosh_le_log_cosh_mul`,
  `theorem_separation_lower`, `theorem_separation_upper_explicit`,
  `theorem_separation_polynomial_upper`, `theorem_separation`, `theorem_work_separation_explicit`.
- **Non-vacuity witness**: `witnessStarK`, `witnessStarK_def`, `witnessStarK_apply`,
  `witnessStarK_isSymm`, `witnessStarK_diag`, `witnessStarK_frustrated`,
  `isingStarKappa_witnessStarK`, `witnessStar_joint_satisfaction`.

## Source correspondence

`torpid-to-rapid_v7.tex`:
- Section 2.5 (`\label{subsec:mixing}`, `\eqref{eq:mixuppergeneral}`–`\eqref{eq:mixlowergeneral}`,
  lines 546–572 & 576–586): `mixingTime_le_ceil_of_spectralGap_ge`,
  `le_mixingTime_of_spectralGap_le`, `log_inv_inf'_isingStarGibbs_le`,
  `half_mul_log_inv_inf'_isingStarGibbs_le`.
- Section 1, Theorem 1.1 (`\label{thm:main}`, `\eqref{eq:slowgapmain}`–`\eqref{eq:fastmixA}`,
  lines 102–141): `theorem_main_slowGap`, `theorem_main_slowMix`, `theorem_main_fastGap_mult`,
  `theorem_main_fastGap_add`, `theorem_main_fastMix_mult`, `theorem_main_fastMix_add`,
  `theorem_main_fastMix_mult_real`, `theorem_main_fastMix_add_real`, `theorem_main`.
- Section 1 (`\eqref{eq:separation}` & work-cost analysis, lines 143–175) and Section 2.5
  (lines 590–596): `isingStarSepConst`, `isingStarSepConst_pos`, `mul_log_cosh_le_log_cosh_mul`,
  `theorem_separation_lower`, `theorem_separation_upper_explicit`,
  `theorem_separation_polynomial_upper`, `theorem_separation`, `theorem_work_separation_explicit`.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2609_15023

/-! ### 1. General spectral-gap mixing bounds and stationary mass estimate -/

section SpectralMixingBounds

/-- Ceiling mixing-time upper bound in terms of a lower bound `γ ≤ T.spectralGap` for a
primitive reversible stochastic matrix with nonnegative spectrum (`T.absSpectralGap =
T.spectralGap`) and stationary minimum lower bound `0 < m ≤ inf' π` (`0 < ε`). -/
theorem mixingTime_le_ceil_of_spectralGap_ge {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {T : Matrix S S ℝ} {π : S → ℝ} (hT : IsStochasticMatrix T) (hPrim : T.IsPrimitive)
    (hrev : IsReversibleMeasure T π) (hπ_prob : IsProbDist π)
    (hspec : T.absSpectralGap = T.spectralGap) {γ m ε : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ T.spectralGap) (hm0 : 0 < m)
    (hm : m ≤ Finset.univ.inf' Finset.univ_nonempty π) (hε : 0 < ε) :
    T.mixingTime π ε ≤
      ⌈γ⁻¹ * (Real.log (2 * ε)⁻¹ + (1 / 2 : ℝ) * Real.log m⁻¹)⌉₊ := by
  have hbd := Matrix.mixingTime_le_ceil_relaxationTime_mul_log hT hPrim hrev hπ_prob hε
  set mπ : ℝ := Finset.univ.inf' Finset.univ_nonempty π
  have hmπ_pos : 0 < mπ := lt_of_lt_of_le hm0 hm
  set Lπ : ℝ := Real.log (2 * ε)⁻¹ + (1 / 2 : ℝ) * Real.log mπ⁻¹
  set Lm : ℝ := Real.log (2 * ε)⁻¹ + (1 / 2 : ℝ) * Real.log m⁻¹
  have hτ_pos : 0 < T.relaxationTime := Matrix.relaxationTime_pos_of_isPrimitive hT hPrim
  by_cases hL : Lπ ≤ 0
  · have hprod : T.relaxationTime * Lπ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ_pos.le hL
    rw [Nat.ceil_eq_zero.mpr hprod] at hbd
    exact hbd.trans (Nat.zero_le _)
  · have hL_pos : 0 < Lπ := lt_of_not_ge hL
    have hτ_le : T.relaxationTime ≤ γ⁻¹ := by
      rw [Matrix.relaxationTime_def, hspec, one_div]
      exact (inv_le_inv₀ (hγ0.trans_le hγ) hγ0).mpr hγ
    have hlog_m : Real.log mπ⁻¹ ≤ Real.log m⁻¹ :=
      Real.log_le_log (inv_pos.mpr hmπ_pos) ((inv_le_inv₀ hmπ_pos hm0).mpr hm)
    have hL_le : Lπ ≤ Lm := by dsimp only [Lπ, Lm]; linarith
    have hmul : T.relaxationTime * Lπ ≤ γ⁻¹ * Lm :=
      (mul_le_mul_of_nonneg_right hτ_le hL_pos.le).trans
        (mul_le_mul_of_nonneg_left hL_le (inv_nonneg.mpr hγ0.le))
    exact hbd.trans (Nat.ceil_mono hmul)

/-- Spectral-gap mixing-time lower bound in terms of an upper bound `T.spectralGap ≤ γ` for a
primitive reversible stochastic matrix with nonnegative spectrum (`T.absSpectralGap =
T.spectralGap`) and `0 < ε ≤ 1 / 2`. -/
theorem le_mixingTime_of_spectralGap_le {S : Type*} [Fintype S] [DecidableEq S]
    {T : Matrix S S ℝ} {π : S → ℝ} (hT : IsStochasticMatrix T) (hPrim : T.IsPrimitive)
    (hrev : IsReversibleMeasure T π) (hπ_prob : IsProbDist π)
    (hspec : T.absSpectralGap = T.spectralGap) {γ ε : ℝ} (hγ0 : 0 < γ)
    (hγ : T.spectralGap ≤ γ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (γ⁻¹ - 1) * Real.log (2 * ε)⁻¹ ≤ (T.mixingTime π ε : ℝ) := by
  have hbd := Matrix.relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime
    hT hPrim hrev hπ_prob hε0
  have hgap_pos : 0 < T.spectralGap := by
    rw [← hspec]
    exact Matrix.absSpectralGap_pos_of_isPrimitive hT hPrim
  have hτ_ge : γ⁻¹ ≤ T.relaxationTime := by
    rw [Matrix.relaxationTime_def, hspec, one_div]
    exact (inv_le_inv₀ hγ0 hgap_pos).mpr hγ
  have hlog_nn : 0 ≤ Real.log (2 * ε)⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ (by positivity : 0 < 2 * ε)).mpr (by linarith))
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hτ_ge 1) hlog_nn).trans hbd

/-- Logarithmic upper bound on the reciprocal minimum stationary Gibbs mass
$\log(\pi_{\beta, \min}^{-1}) \le d \log 2 + \beta (2 + \kappa(K)) (d - 1)$
(`0 < d`, `0 ≤ β`, symmetric `K`). -/
theorem log_inv_inf'_isingStarGibbs_le {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm) :
    Real.log (Finset.univ.inf' Finset.univ_nonempty (isingStarGibbs β K))⁻¹ ≤
      (d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ) := by
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (isingStarGibbs β K)
  set L : ℝ := (2 : ℝ) ^ (-(d : ℝ)) * Real.exp (-β * (2 + isingStarKappa K) * (d - 1 : ℝ))
  have hL_pos : 0 < L := by positivity
  have hLm : L ≤ m := le_inf'_isingStarGibbs hd hβ hK_symm
  have hm_pos : 0 < m := lt_of_lt_of_le hL_pos hLm
  have hlog : Real.log m⁻¹ ≤ Real.log L⁻¹ :=
    Real.log_le_log (inv_pos.mpr hm_pos) ((inv_le_inv₀ hm_pos hL_pos).mpr hLm)
  have hlogL : Real.log L⁻¹ = (d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ) := by
    rw [Real.log_inv]
    dsimp only [L]
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.exp_pos _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_exp]
    ring
  exact hlog.trans_eq hlogL

/-- Half-logarithmic upper bound on the reciprocal minimum stationary Gibbs mass (`0 < d`, `0 ≤ β`,
symmetric `K`). -/
theorem half_mul_log_inv_inf'_isingStarGibbs_le {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm) :
    (1 / 2 : ℝ) * Real.log (Finset.univ.inf' Finset.univ_nonempty (isingStarGibbs β K))⁻¹ ≤
      ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2 := by
  linarith [log_inv_inf'_isingStarGibbs_le hd hβ hK_symm]

end SpectralMixingBounds

/-! ### 2. Slow- and fast-mixing spectral gap and mixing-time bounds -/

section MainTheorem

/-- Slow-mixing spectral-gap upper bound for the original single-site Metropolis chain
(`3 ≤ d`, `0 ≤ β`, symmetric `K`, `isingStarKappa K ≤ 1 / 2`):
$\gamma(P_\beta) \le \frac{1}{d \cosh^{d - 1}(\beta(1 - \kappa(K)))}$. -/
theorem theorem_main_slowGap {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) :
    (isingStarMetropolis β K).spectralGap ≤
      1 / ((d : ℝ) * (Real.cosh (β * (1 - isingStarKappa K))) ^ (d - 1)) :=
  spectralGap_isingStarMetropolis_le (by omega) hβ hK_symm (by linarith)

/-- Slow-mixing total-variation mixing-time lower bound for the original single-site Metropolis
chain (`3 ≤ d`, `0 ≤ β`, symmetric `K`, `isingStarKappa K ≤ 1 / 2`, `0 < ε < 1 / 2`):
$[d \cosh^{d - 1}(\beta(1 - \kappa(K))) - 1] \log \frac{1}{2\varepsilon} \le
t_{\mathrm{mix}}(P_\beta, \varepsilon)$. -/
theorem theorem_main_slowMix {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ((d : ℝ) * (Real.cosh (β * (1 - isingStarKappa K))) ^ (d - 1) - 1) *
        Real.log (1 / (2 * ε)) ≤
      ((isingStarMetropolis β K).mixingTime (isingStarGibbs β K) ε : ℝ) := by
  have hd0 : 0 < d := by omega
  have hspec : (isingStarMetropolis β K).absSpectralGap = (isingStarMetropolis β K).spectralGap :=
    Matrix.absSpectralGap_eq_spectralGap_of_half_le_diag
      (isStochasticMatrix_isingStarMetropolis hd0 β K)
      (isReversibleMeasure_isingStarMetropolis β K)
      (isProbDist_isingStarGibbs β K) (isingStarGibbs_pos β K)
      (half_le_isingStarMetropolis_self hd0 β K)
  set γ : ℝ := 1 / ((d : ℝ) * (Real.cosh (β * (1 - isingStarKappa K))) ^ (d - 1))
  have hγ0 : 0 < γ := by positivity
  have hbd := le_mixingTime_of_spectralGap_le
    (isStochasticMatrix_isingStarMetropolis hd0 β K)
    (isPrimitive_isingStarMetropolis hd0 β K)
    (isReversibleMeasure_isingStarMetropolis β K)
    (isProbDist_isingStarGibbs β K)
    hspec hγ0 (theorem_main_slowGap hd hβ hK_symm hκ) hε0 hε1.le
  simpa only [γ, one_div, inv_inv] using hbd

/-- Spectral-gap lower-bound chain for the multiplicatively group-averaged kernel $G P_\beta G$
(`3 ≤ d`, `0 ≤ β`, symmetric `K`, `isingStarKappa K ≤ 1 / 2`):
$\gamma(G P_\beta G) \ge \frac{1}{4}\gamma(\overline{P_\beta}) \ge
\frac{1 - \kappa(K)}{8d} \ge \frac{1}{16d}$. -/
theorem theorem_main_fastGap_mult {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) :
    (1 / 4 : ℝ) * (isingStarProjChain β K).spectralGap ≤ (isingStarMultAvg β K).spectralGap ∧
      (1 - isingStarKappa K) / (8 * (d : ℝ)) ≤
        (1 / 4 : ℝ) * (isingStarProjChain β K).spectralGap ∧
      1 / (16 * (d : ℝ)) ≤ (1 - isingStarKappa K) / (8 * (d : ℝ)) := by
  have hd0 : 0 < d := by omega
  have h1 := quarter_mul_spectralGap_isingStarProjChain_le_isingStarMultAvg hd0 β K
  have h2 : (1 - isingStarKappa K) / (8 * (d : ℝ)) ≤
      (1 / 4 : ℝ) * (isingStarProjChain β K).spectralGap := by
    have hproj := mul_le_mul_of_nonneg_left
      (spectralGap_isingStarProjChain_ge hd hK_symm hκ hβ) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine le_trans (le_of_eq ?_) hproj
    ring
  have h3 : 1 / (16 * (d : ℝ)) ≤ (1 - isingStarKappa K) / (8 * (d : ℝ)) := by
    rw [show 1 / (16 * (d : ℝ)) = (1 / 2 : ℝ) / (8 * (d : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact ⟨h1, h2, h3⟩

/-- Spectral-gap lower-bound chain for the additively group-averaged kernel
$\frac{1}{2}(P_\beta + G)$ (`3 ≤ d`, `0 ≤ β`, symmetric `K`, `isingStarKappa K ≤ 1 / 2`):
$\gamma(\frac{1}{2}(P_\beta + G)) \ge \frac{1}{8}\gamma(\overline{P_\beta}) \ge
\frac{1 - \kappa(K)}{16d} \ge \frac{1}{32d}$. -/
theorem theorem_main_fastGap_add {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) :
    (1 / 8 : ℝ) * (isingStarProjChain β K).spectralGap ≤ (isingStarAddAvg β K).spectralGap ∧
      (1 - isingStarKappa K) / (16 * (d : ℝ)) ≤
        (1 / 8 : ℝ) * (isingStarProjChain β K).spectralGap ∧
      1 / (32 * (d : ℝ)) ≤ (1 - isingStarKappa K) / (16 * (d : ℝ)) := by
  have h1 := eighth_mul_spectralGap_isingStarProjChain_le_isingStarAddAvg hd β K
  have h2 : (1 - isingStarKappa K) / (16 * (d : ℝ)) ≤
      (1 / 8 : ℝ) * (isingStarProjChain β K).spectralGap := by
    have hproj := mul_le_mul_of_nonneg_left
      (spectralGap_isingStarProjChain_ge hd hK_symm hκ hβ) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    refine le_trans (le_of_eq ?_) hproj
    ring
  have h3 : 1 / (32 * (d : ℝ)) ≤ (1 - isingStarKappa K) / (16 * (d : ℝ)) := by
    rw [show 1 / (32 * (d : ℝ)) = (1 / 2 : ℝ) / (16 * (d : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact ⟨h1, h2, h3⟩

/-- Polynomial mixing-time upper bound for the multiplicatively group-averaged kernel $G P_\beta G$
(`3 ≤ d`, `0 ≤ β`, symmetric `K`, `isingStarKappa K ≤ 1 / 2`, `0 < ε`). -/
theorem theorem_main_fastMix_mult {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    (isingStarMultAvg β K).mixingTime (isingStarGibbs β K) ε ≤
      ⌈(8 * (d : ℝ) / (1 - isingStarKappa K)) *
        (Real.log (1 / (2 * ε)) +
          ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2)⌉₊ := by
  have hd0 : 0 < d := by omega
  obtain ⟨h1, h2, _⟩ := theorem_main_fastGap_mult hd hβ hK_symm hκ
  set γ : ℝ := (1 - isingStarKappa K) / (8 * (d : ℝ))
  have hγ : γ ≤ (isingStarMultAvg β K).spectralGap := h2.trans h1
  have hγ0 : 0 < γ := by
    have h1κ : 0 < 1 - isingStarKappa K := by linarith
    dsimp only [γ]
    positivity
  set m : ℝ := (2 : ℝ) ^ (-(d : ℝ)) * Real.exp (-β * (2 + isingStarKappa K) * (d - 1 : ℝ))
  have hm0 : 0 < m := by positivity
  have hm : m ≤ Finset.univ.inf' Finset.univ_nonempty (isingStarGibbs β K) :=
    le_inf'_isingStarGibbs hd0 hβ hK_symm
  have hbd := mixingTime_le_ceil_of_spectralGap_ge
    (isStochasticMatrix_isingStarMultAvg hd0 β K)
    (isPrimitive_isingStarMultAvg hd0 β K)
    (isReversibleMeasure_isingStarMultAvg β K)
    (isProbDist_isingStarGibbs β K)
    (absSpectralGap_isingStarMultAvg hd0 β K)
    hγ0 hγ hm0 hm hε
  have hm_eq : (1 / 2 : ℝ) * Real.log m⁻¹ =
      ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2 := by
    rw [Real.log_inv]
    dsimp only [m]
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.exp_pos _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_exp]
    ring
  have hgoal_eq : γ⁻¹ * (Real.log (2 * ε)⁻¹ + (1 / 2 : ℝ) * Real.log m⁻¹) =
      (8 * (d : ℝ) / (1 - isingStarKappa K)) *
        (Real.log (1 / (2 * ε)) +
          ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2) := by
    rw [hm_eq, one_div (2 * ε)]
    dsimp only [γ]
    rw [inv_div]
  rwa [hgoal_eq] at hbd

/-- Polynomial mixing-time upper bound for the additively group-averaged kernel
$\frac{1}{2}(P_\beta + G)$ (`3 ≤ d`, `0 ≤ β`, symmetric `K`, `isingStarKappa K ≤ 1 / 2`,
`0 < ε`). -/
theorem theorem_main_fastMix_add {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    (isingStarAddAvg β K).mixingTime (isingStarGibbs β K) ε ≤
      ⌈(16 * (d : ℝ) / (1 - isingStarKappa K)) *
        (Real.log (1 / (2 * ε)) +
          ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2)⌉₊ := by
  have hd0 : 0 < d := by omega
  obtain ⟨h1, h2, _⟩ := theorem_main_fastGap_add hd hβ hK_symm hκ
  set γ : ℝ := (1 - isingStarKappa K) / (16 * (d : ℝ))
  have hγ : γ ≤ (isingStarAddAvg β K).spectralGap := h2.trans h1
  have hγ0 : 0 < γ := by
    have h1κ : 0 < 1 - isingStarKappa K := by linarith
    dsimp only [γ]
    positivity
  set m : ℝ := (2 : ℝ) ^ (-(d : ℝ)) * Real.exp (-β * (2 + isingStarKappa K) * (d - 1 : ℝ))
  have hm0 : 0 < m := by positivity
  have hm : m ≤ Finset.univ.inf' Finset.univ_nonempty (isingStarGibbs β K) :=
    le_inf'_isingStarGibbs hd0 hβ hK_symm
  have hbd := mixingTime_le_ceil_of_spectralGap_ge
    (isStochasticMatrix_isingStarAddAvg hd0 β K)
    (isPrimitive_isingStarAddAvg hd0 β K)
    (isReversibleMeasure_isingStarAddAvg β K)
    (isProbDist_isingStarGibbs β K)
    (absSpectralGap_isingStarAddAvg hd0 β K)
    hγ0 hγ hm0 hm hε
  have hm_eq : (1 / 2 : ℝ) * Real.log m⁻¹ =
      ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2 := by
    rw [Real.log_inv]
    dsimp only [m]
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.exp_pos _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_exp]
    ring
  have hgoal_eq : γ⁻¹ * (Real.log (2 * ε)⁻¹ + (1 / 2 : ℝ) * Real.log m⁻¹) =
      (16 * (d : ℝ) / (1 - isingStarKappa K)) *
        (Real.log (1 / (2 * ε)) +
          ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2) := by
    rw [hm_eq, one_div (2 * ε)]
    dsimp only [γ]
    rw [inv_div]
  rwa [hgoal_eq] at hbd

/-- Real-valued mixing-time upper bound for the multiplicatively group-averaged kernel $G P_\beta G$
(`3 ≤ d`, `0 ≤ β`, symmetric `K`, `isingStarKappa K ≤ 1 / 2`, `0 < ε ≤ 1 / 2`). -/
theorem theorem_main_fastMix_mult_real {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ((isingStarMultAvg β K).mixingTime (isingStarGibbs β K) ε : ℝ) ≤
      (8 * (d : ℝ) / (1 - isingStarKappa K)) *
        (Real.log (1 / (2 * ε)) +
          ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2) + 1 := by
  have hceil := Nat.cast_le (α := ℝ).mpr (theorem_main_fastMix_mult hd hβ hK_symm hκ hε0)
  have h1κ : 0 < 1 - isingStarKappa K := by linarith
  have hlog : 0 ≤ Real.log (1 / (2 * ε)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have hd_ge : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hκ0 : 0 ≤ isingStarKappa K := isingStarKappa_nonneg K
  exact hceil.trans (Nat.ceil_lt_add_one (by positivity)).le

/-- Real-valued mixing-time upper bound for the additively group-averaged kernel
$\frac{1}{2}(P_\beta + G)$ (`3 ≤ d`, `0 ≤ β`, symmetric `K`, `isingStarKappa K ≤ 1 / 2`,
`0 < ε ≤ 1 / 2`). -/
theorem theorem_main_fastMix_add_real {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ((isingStarAddAvg β K).mixingTime (isingStarGibbs β K) ε : ℝ) ≤
      (16 * (d : ℝ) / (1 - isingStarKappa K)) *
        (Real.log (1 / (2 * ε)) +
          ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2) + 1 := by
  have hceil := Nat.cast_le (α := ℝ).mpr (theorem_main_fastMix_add hd hβ hK_symm hκ hε0)
  have h1κ : 0 < 1 - isingStarKappa K := by linarith
  have hlog : 0 ≤ Real.log (1 / (2 * ε)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have hd_ge : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hκ0 : 0 ≤ isingStarKappa K := isingStarKappa_nonneg K
  exact hceil.trans (Nat.ceil_lt_add_one (by positivity)).le

/-- Combined slow- and fast-mixing theorem for the weakly interacting Ising star (`3 ≤ d`,
`0 ≤ β`, symmetric `K`, `isingStarKappa K ≤ 1 / 2`, `0 < ε < 1 / 2`). -/
theorem theorem_main {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ((isingStarMetropolis β K).spectralGap ≤
        1 / ((d : ℝ) * (Real.cosh (β * (1 - isingStarKappa K))) ^ (d - 1)) ∧
      ((d : ℝ) * (Real.cosh (β * (1 - isingStarKappa K))) ^ (d - 1) - 1) *
          Real.log (1 / (2 * ε)) ≤
        ((isingStarMetropolis β K).mixingTime (isingStarGibbs β K) ε : ℝ)) ∧
    ((1 / 4 : ℝ) * (isingStarProjChain β K).spectralGap ≤ (isingStarMultAvg β K).spectralGap ∧
      (1 - isingStarKappa K) / (8 * (d : ℝ)) ≤
        (1 / 4 : ℝ) * (isingStarProjChain β K).spectralGap ∧
      1 / (16 * (d : ℝ)) ≤ (1 - isingStarKappa K) / (8 * (d : ℝ))) ∧
    ((1 / 8 : ℝ) * (isingStarProjChain β K).spectralGap ≤ (isingStarAddAvg β K).spectralGap ∧
      (1 - isingStarKappa K) / (16 * (d : ℝ)) ≤
        (1 / 8 : ℝ) * (isingStarProjChain β K).spectralGap ∧
      1 / (32 * (d : ℝ)) ≤ (1 - isingStarKappa K) / (16 * (d : ℝ))) ∧
    (isingStarMultAvg β K).mixingTime (isingStarGibbs β K) ε ≤
      ⌈(8 * (d : ℝ) / (1 - isingStarKappa K)) *
        (Real.log (1 / (2 * ε)) +
          ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2)⌉₊ ∧
    (isingStarAddAvg β K).mixingTime (isingStarGibbs β K) ε ≤
      ⌈(16 * (d : ℝ) / (1 - isingStarKappa K)) *
        (Real.log (1 / (2 * ε)) +
          ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2)⌉₊ :=
  ⟨⟨theorem_main_slowGap hd hβ hK_symm hκ, theorem_main_slowMix hd hβ hK_symm hκ hε0 hε1⟩,
    theorem_main_fastGap_mult hd hβ hK_symm hκ,
    theorem_main_fastGap_add hd hβ hK_symm hκ,
    theorem_main_fastMix_mult hd hβ hK_symm hκ hε0,
    theorem_main_fastMix_add hd hβ hK_symm hκ hε0⟩

end MainTheorem

/-! ### 3. Exponential vs. polynomial separation and computational work -/

section Separation

/-- Universal exponential separation constant $c_* = \log \cosh(1 / 2) > 0$. -/
noncomputable def isingStarSepConst : ℝ := Real.log (Real.cosh (1 / 2))

theorem isingStarSepConst_def : isingStarSepConst = Real.log (Real.cosh (1 / 2)) := rfl

private lemma tanh_eq_one_sub_two_div_main (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq]
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hpos : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  rw [h1, Real.exp_neg]
  field_simp [hexp, hpos]
  ring

private lemma monotone_tanh_main : Monotone Real.tanh := by
  intro x y hxy
  rw [tanh_eq_one_sub_two_div_main x, tanh_eq_one_sub_two_div_main y]
  have hle : Real.exp (2 * x) + 1 ≤ Real.exp (2 * y) + 1 := by
    linarith [Real.exp_le_exp.mpr (by linarith : 2 * x ≤ 2 * y)]
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : 0 < Real.exp (2 * x) + 1) hle
  linarith

/-- Strict positivity of `isingStarSepConst`: $0 < \log \cosh(1 / 2)$. -/
theorem isingStarSepConst_pos : 0 < isingStarSepConst := by
  rw [isingStarSepConst_def]
  have h1 : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have h2 : (1 / 2 : ℝ) < Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
  have hcosh : (1 : ℝ) < Real.cosh (1 / 2) := by
    rw [Real.cosh_eq]
    linarith
  exact Real.log_pos hcosh

/-- Super-linear growth of $b \mapsto \log \cosh(b a)$ for `0 ≤ a` and `1 ≤ b`:
$b \log \cosh(a) \le \log \cosh(b a)$. -/
theorem mul_log_cosh_le_log_cosh_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    b * Real.log (Real.cosh a) ≤ Real.log (Real.cosh (b * a)) := by
  let h : ℝ → ℝ := fun t ↦ Real.log (Real.cosh (t * a)) - t * Real.log (Real.cosh a)
  let h' : ℝ → ℝ := fun t ↦ a * Real.tanh (t * a) - Real.log (Real.cosh a)
  have hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ s * a) a t := by
      simpa using (hasDerivAt_id t).mul_const a
    have hcosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (s * a)) (Real.sinh (t * a) * a) t :=
      hmul.cosh
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (Real.cosh (s * a)))
        (a * Real.tanh (t * a)) t := by
      convert hcosh.log (Real.cosh_pos _).ne' using 1
      rw [Real.tanh_eq_sinh_div_cosh]
      ring
    have hlin : HasDerivAt (fun s : ℝ ↦ s * Real.log (Real.cosh a))
        (Real.log (Real.cosh a)) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.log (Real.cosh a))
    exact hlog.sub hlin
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' (by norm_num : (0 : ℝ) < 1)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hderiv t)
  have hc0 : h' c = 0 := by
    dsimp only [h] at hslope
    norm_num at hslope
    linarith
  have hmono_deriv : Monotone h' := fun t₁ t₂ ht ↦ by
    dsimp only [h']
    have htanh := monotone_tanh_main (mul_le_mul_of_nonneg_right ht ha)
    linarith [mul_le_mul_of_nonneg_left htanh ha]
  have hmono_h : MonotoneOn h (Set.Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t).deriv, ← hc0]
        exact hmono_deriv (hc.2.le.trans (interior_subset ht)))
  have h1b := hmono_h Set.self_mem_Ici hb hb
  dsimp only [h] at h1b
  norm_num at h1b
  linarith

/-- Exponential mixing-time lower bound at tolerance $\varepsilon = 1 / 4$ for $\beta \ge 1$:
$(d - 1) (\log 2) \exp(c_* \beta (d - 1)) \le t_{\mathrm{mix}}(P_\beta, 1 / 4)$. -/
theorem theorem_separation_lower {d : ℕ} (hd : 3 ≤ d)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {β : ℝ} (hβ : 1 ≤ β) :
    ((d - 1 : ℕ) : ℝ) * Real.log 2 * Real.exp (isingStarSepConst * β * (d - 1 : ℝ)) ≤
      ((isingStarMetropolis β K).mixingTime (isingStarGibbs β K) (1 / 4) : ℝ) := by
  have hslow := theorem_main_slowMix hd (by linarith : 0 ≤ β) hK_symm hκ
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  rw [show (1 / (2 * (1 / 4 : ℝ))) = 2 by norm_num] at hslow
  set A : ℝ := (Real.cosh (β * (1 - isingStarKappa K))) ^ (d - 1)
  have hA_ge_one : 1 ≤ A := one_le_pow₀ (Real.one_le_cosh _)
  have hcast : ((d - 1 : ℕ) : ℝ) = (d - 1 : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdA : ((d - 1 : ℕ) : ℝ) * A ≤ (d : ℝ) * A - 1 := by rw [hcast]; linarith
  have hcosh_κ : Real.cosh (1 / 2) ≤ Real.cosh (1 - isingStarKappa K) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]
    linarith
  have hlog_κ : isingStarSepConst ≤ Real.log (Real.cosh (1 - isingStarKappa K)) := by
    rw [isingStarSepConst_def]
    exact Real.log_le_log (Real.cosh_pos _) hcosh_κ
  have hmul_log : isingStarSepConst * β ≤ Real.log (Real.cosh (β * (1 - isingStarKappa K))) := by
    calc isingStarSepConst * β
        = β * isingStarSepConst := by ring
      _ ≤ β * Real.log (Real.cosh (1 - isingStarKappa K)) :=
          mul_le_mul_of_nonneg_left hlog_κ (by linarith)
      _ ≤ Real.log (Real.cosh (β * (1 - isingStarKappa K))) :=
          mul_log_cosh_le_log_cosh_mul (by linarith) hβ
  have hexp_base : Real.exp (isingStarSepConst * β) ≤ Real.cosh (β * (1 - isingStarKappa K)) := by
    have h := Real.exp_le_exp.mpr hmul_log
    rwa [Real.exp_log (Real.cosh_pos _)] at h
  have hexp_pow : Real.exp (isingStarSepConst * β * (d - 1 : ℝ)) ≤ A := by
    calc Real.exp (isingStarSepConst * β * (d - 1 : ℝ))
        = Real.exp (((d - 1 : ℕ) : ℝ) * (isingStarSepConst * β)) := by rw [hcast]; ring_nf
      _ = (Real.exp (isingStarSepConst * β)) ^ (d - 1) := by rw [Real.exp_nat_mul]
      _ ≤ A := pow_le_pow_left₀ (Real.exp_pos _).le hexp_base (d - 1)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc ((d - 1 : ℕ) : ℝ) * Real.log 2 * Real.exp (isingStarSepConst * β * (d - 1 : ℝ))
      = Real.log 2 * (((d - 1 : ℕ) : ℝ) * Real.exp (isingStarSepConst * β * (d - 1 : ℝ))) :=
        by ring
    _ ≤ Real.log 2 * (((d - 1 : ℕ) : ℝ) * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_pow (Nat.cast_nonneg _)) hlog2_nn
    _ ≤ Real.log 2 * ((d : ℝ) * A - 1) := mul_le_mul_of_nonneg_left hdA hlog2_nn
    _ = ((d : ℝ) * A - 1) * Real.log 2 := by ring
    _ ≤ ((isingStarMetropolis β K).mixingTime (isingStarGibbs β K) (1 / 4) : ℝ) := hslow

private lemma quarter_log_factor_bounds {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hκ : isingStarKappa K ≤ 1 / 2) :
    0 ≤ Real.log (1 / (2 * (1 / 4 : ℝ))) +
        ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2 ∧
      Real.log (1 / (2 * (1 / 4 : ℝ))) +
          ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2 ≤
        (5 / 4 : ℝ) * (d : ℝ) * (1 + β) := by
  rw [show (1 / (2 * (1 / 4 : ℝ))) = 2 by norm_num]
  have hd_ge : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hκ0 : 0 ≤ isingStarKappa K := isingStarKappa_nonneg K
  refine ⟨by positivity, ?_⟩
  have h1 : Real.log 2 + (d : ℝ) * Real.log 2 / 2 ≤ (5 / 4 : ℝ) * (d : ℝ) := by nlinarith
  have hκ2 : (2 + isingStarKappa K) * ((d : ℝ) - 1) ≤ (5 / 2 : ℝ) * (d : ℝ) := by nlinarith
  have h2 : β * (2 + isingStarKappa K) * ((d : ℝ) - 1) / 2 ≤ (5 / 4 : ℝ) * (d : ℝ) * β := by
    nlinarith
  linarith

private lemma fastMix_mult_quarter_le_explicit {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) :
    ((isingStarMultAvg β K).mixingTime (isingStarGibbs β K) (1 / 4) : ℝ) ≤
      20 * ((d : ℝ) ^ 2 * (1 + β)) + 1 := by
  have hceil := theorem_main_fastMix_mult hd hβ hK_symm hκ (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨hback_nn, hback_le⟩ := quarter_log_factor_bounds hd hβ hκ
  set B : ℝ := Real.log (1 / (2 * (1 / 4 : ℝ))) +
    ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2
  set X : ℝ := (8 * (d : ℝ) / (1 - isingStarKappa K)) * B
  have h1κ : (1 / 2 : ℝ) ≤ 1 - isingStarKappa K := by linarith
  have hX_nn : 0 ≤ X := mul_nonneg (div_nonneg (by positivity) (by linarith)) hback_nn
  have hcast_le : ((isingStarMultAvg β K).mixingTime (isingStarGibbs β K) (1 / 4) : ℝ) < X + 1 :=
    lt_of_le_of_lt (Nat.cast_le.mpr hceil) (Nat.ceil_lt_add_one hX_nn)
  have hfront : 8 * (d : ℝ) / (1 - isingStarKappa K) ≤ 16 * (d : ℝ) := by
    calc 8 * (d : ℝ) / (1 - isingStarKappa K)
        ≤ 8 * (d : ℝ) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h1κ
      _ = 16 * (d : ℝ) := by ring
  have hX_le : X ≤ 20 * ((d : ℝ) ^ 2 * (1 + β)) :=
    (mul_le_mul hfront hback_le hback_nn (by positivity)).trans_eq (by ring)
  linarith

private lemma fastMix_add_quarter_le_explicit {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) :
    ((isingStarAddAvg β K).mixingTime (isingStarGibbs β K) (1 / 4) : ℝ) ≤
      40 * ((d : ℝ) ^ 2 * (1 + β)) + 1 := by
  have hceil := theorem_main_fastMix_add hd hβ hK_symm hκ (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨hback_nn, hback_le⟩ := quarter_log_factor_bounds hd hβ hκ
  set B : ℝ := Real.log (1 / (2 * (1 / 4 : ℝ))) +
    ((d : ℝ) * Real.log 2 + β * (2 + isingStarKappa K) * (d - 1 : ℝ)) / 2
  set X : ℝ := (16 * (d : ℝ) / (1 - isingStarKappa K)) * B
  have h1κ : (1 / 2 : ℝ) ≤ 1 - isingStarKappa K := by linarith
  have hX_nn : 0 ≤ X := mul_nonneg (div_nonneg (by positivity) (by linarith)) hback_nn
  have hcast_le : ((isingStarAddAvg β K).mixingTime (isingStarGibbs β K) (1 / 4) : ℝ) < X + 1 :=
    lt_of_le_of_lt (Nat.cast_le.mpr hceil) (Nat.ceil_lt_add_one hX_nn)
  have hfront : 16 * (d : ℝ) / (1 - isingStarKappa K) ≤ 32 * (d : ℝ) := by
    calc 16 * (d : ℝ) / (1 - isingStarKappa K)
        ≤ 16 * (d : ℝ) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h1κ
      _ = 32 * (d : ℝ) := by ring
  have hX_le : X ≤ 40 * ((d : ℝ) ^ 2 * (1 + β)) :=
    (mul_le_mul hfront hback_le hback_nn (by positivity)).trans_eq (by ring)
  linarith

/-- Explicit universal-constant polynomial mixing-time upper bound for both group-averaged
Ising star kernels at tolerance $\varepsilon = 1 / 4$ (`3 ≤ d`, `0 ≤ β`, symmetric `K`,
`isingStarKappa K ≤ 1 / 2`):
$\max\{t_{\mathrm{mix}}(G P_\beta G, 1 / 4),\, t_{\mathrm{mix}}(\frac{1}{2}(P_\beta + G), 1 / 4)\}
\le 48\,d^2(1 + \beta)$. -/
theorem theorem_separation_upper_explicit {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) :
    (max ((isingStarMultAvg β K).mixingTime (isingStarGibbs β K) (1 / 4))
      ((isingStarAddAvg β K).mixingTime (isingStarGibbs β K) (1 / 4)) : ℝ) ≤
      48 * ((d : ℝ) ^ 2 * (1 + β)) := by
  have hd_ge : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (1 + β) := by nlinarith
  have hm := fastMix_mult_quarter_le_explicit hd hβ hK_symm hκ
  have ha := fastMix_add_quarter_le_explicit hd hβ hK_symm hκ
  exact max_le (by linarith) (by linarith)

/-- Uniform existential polynomial mixing-time upper bound for both group-averaged Ising star
kernels at tolerance $\varepsilon = 1 / 4$ (`3 ≤ d`, `0 ≤ β`, symmetric `K`,
`isingStarKappa K ≤ 1 / 2`). -/
theorem theorem_separation_polynomial_upper :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ), 3 ≤ d →
        ∀ (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ), K.IsSymm →
        isingStarKappa K ≤ 1 / 2 → ∀ β : ℝ, 0 ≤ β →
        (max ((isingStarMultAvg β K).mixingTime (isingStarGibbs β K) (1 / 4))
            ((isingStarAddAvg β K).mixingTime (isingStarGibbs β K) (1 / 4)) : ℝ) ≤
          C * ((d : ℝ) ^ 2 * (1 + β)) :=
  ⟨48, by norm_num, fun _ hd _ hK_symm hκ _ hβ ↦
    theorem_separation_upper_explicit hd hβ hK_symm hκ⟩

/-- Full exponential-vs-polynomial mixing-time separation for $\beta \ge 1$ with a uniform
constant $C > 0$ independent of $d \ge 3$, $\beta \ge 1$, and symmetric $K$ with
$\kappa(K) \le 1 / 2$. -/
theorem theorem_separation :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ), 3 ≤ d →
        ∀ (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ), K.IsSymm →
        isingStarKappa K ≤ 1 / 2 → ∀ β : ℝ, 1 ≤ β →
        ((d - 1 : ℕ) : ℝ) * Real.log 2 * Real.exp (isingStarSepConst * β * (d - 1 : ℝ)) ≤
            ((isingStarMetropolis β K).mixingTime (isingStarGibbs β K) (1 / 4) : ℝ) ∧
          (max ((isingStarMultAvg β K).mixingTime (isingStarGibbs β K) (1 / 4))
              ((isingStarAddAvg β K).mixingTime (isingStarGibbs β K) (1 / 4)) : ℝ) ≤
            C * ((d : ℝ) ^ 2 * (1 + β)) := by
  obtain ⟨C, hC0, hC⟩ := theorem_separation_polynomial_upper
  exact ⟨C, hC0, fun d hd K hK_symm hκ β hβ ↦
    ⟨theorem_separation_lower hd hK_symm hκ hβ, hC d hd K hK_symm hκ β (by linarith)⟩⟩

/-- Computational-work separation corollary at tolerance $\varepsilon = 1 / 4$ (`3 ≤ d`,
symmetric `K`, `isingStarKappa K ≤ 1 / 2`, `1 ≤ β`): under unit work for `P_β` and `G` (so
`GP_βG` costs `3` units per step while `(P_β + G)/2` and `P_β` cost `1` unit per step), the
worst-case work of both averaged kernels is at most $64\,d^2(1 + \beta)$ whereas the work of
`P_β` is at least $(d - 1)(\log 2) \exp(c_* \beta (d - 1))$. -/
theorem theorem_work_separation_explicit {d : ℕ} (hd : 3 ≤ d)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1 / 2) {β : ℝ} (hβ : 1 ≤ β) :
    ((d - 1 : ℕ) : ℝ) * Real.log 2 * Real.exp (isingStarSepConst * β * (d - 1 : ℝ)) ≤
        1 * ((isingStarMetropolis β K).mixingTime (isingStarGibbs β K) (1 / 4) : ℝ) ∧
      max (3 * ((isingStarMultAvg β K).mixingTime (isingStarGibbs β K) (1 / 4) : ℝ))
          (1 * ((isingStarAddAvg β K).mixingTime (isingStarGibbs β K) (1 / 4) : ℝ)) ≤
        64 * ((d : ℝ) ^ 2 * (1 + β)) := by
  have hd_ge : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (1 + β) := by nlinarith
  have hm := fastMix_mult_quarter_le_explicit hd (by linarith) hK_symm hκ
  have ha := fastMix_add_quarter_le_explicit hd (by linarith) hK_symm hκ
  refine ⟨?_, max_le (by linarith) (by linarith)⟩
  simpa only [one_mul] using theorem_separation_lower hd hK_symm hκ hβ

end Separation

/-! ### 4. Concrete frustrated $d = 4$ non-vacuity witness -/

section NonVacuityWitness

/-- Explicit $d = 4$ ($3 \times 3$ leaf) symmetric frustrated leaf-coupling matrix with both
positive and negative off-diagonal entries, zero diagonal, and exact boundary norm $\kappa = 1 / 2$.
-/
noncomputable def witnessStarK : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 1 / 4
    | 1, 0 => 1 / 4
    | 0, 2 => -(1 / 4)
    | 2, 0 => -(1 / 4)
    | 1, 2 => 1 / 8
    | 2, 1 => 1 / 8
    | _, _ => 0

theorem witnessStarK_def : witnessStarK = Matrix.of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 1 => (1 / 4 : ℝ)
    | 1, 0 => 1 / 4
    | 0, 2 => -(1 / 4)
    | 2, 0 => -(1 / 4)
    | 1, 2 => 1 / 8
    | 2, 1 => 1 / 8
    | _, _ => 0 := rfl

@[simp, grind =] theorem witnessStarK_apply (i j : Fin 3) :
    witnessStarK i j =
      match i.1, j.1 with
      | 0, 1 => (1 / 4 : ℝ)
      | 1, 0 => 1 / 4
      | 0, 2 => -(1 / 4)
      | 2, 0 => -(1 / 4)
      | 1, 2 => 1 / 8
      | 2, 1 => 1 / 8
      | _, _ => 0 := rfl

/-- `witnessStarK` is symmetric. -/
theorem witnessStarK_isSymm : witnessStarK.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessStarK_apply]

/-- `witnessStarK` has zero diagonal entries. -/
theorem witnessStarK_diag (i : Fin 3) : witnessStarK i i = 0 := by
  fin_cases i <;> norm_num [witnessStarK_apply]

/-- `witnessStarK` has a frustrated signed triangle ($K_{0,1} K_{1,2} K_{0,2} < 0$). -/
theorem witnessStarK_frustrated :
    witnessStarK 0 1 * witnessStarK 1 2 * witnessStarK 0 2 < 0 := by
  norm_num [witnessStarK_apply]

/-- `witnessStarK` attains the exact boundary norm $\kappa(K) = 1 / 2$. -/
theorem isingStarKappa_witnessStarK : isingStarKappa witnessStarK = 1 / 2 := by
  rw [isingStarKappa_of_pos (by decide : 0 < 3)]
  have hrow (i : Fin 3) : (∑ j ∈ Finset.univ.erase i, |witnessStarK i j|) =
      if i = 0 then (1 / 2 : ℝ) else (3 / 8 : ℝ) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), witnessStarK_diag i, abs_zero, sub_zero,
      Fin.sum_univ_three]
    fin_cases i <;> norm_num [witnessStarK_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [hrow i]; split_ifs <;> norm_num
  · calc (1 / 2 : ℝ) = ∑ j ∈ Finset.univ.erase (0 : Fin 3), |witnessStarK 0 j| := by
          rw [hrow 0]; norm_num
      _ ≤ _ := Finset.le_sup' (fun i : Fin 3 ↦ ∑ j ∈ Finset.univ.erase i, |witnessStarK i j|)
          (Finset.mem_univ (0 : Fin 3))

/-- Joint non-vacuity witness at `(d := 4, K := witnessStarK, β := 2, ε := 1 / 4)`:
simultaneously verifies symmetry, zero diagonal, signed triangle frustration, exact boundary
norm `κ = 1 / 2`, the full slow- and fast-mixing theorem conclusions, and concrete exponential
vs. polynomial mixing separation. -/
theorem witnessStar_joint_satisfaction :
    witnessStarK.IsSymm ∧
    (∀ i : Fin 3, witnessStarK i i = 0) ∧
    witnessStarK 0 1 * witnessStarK 1 2 * witnessStarK 0 2 < 0 ∧
    isingStarKappa witnessStarK = 1 / 2 ∧
    ((isingStarMetropolis (d := 4) (2 : ℝ) witnessStarK).spectralGap ≤
        1 / ((4 : ℝ) * (Real.cosh 1) ^ 3) ∧
      ((4 : ℝ) * (Real.cosh 1) ^ 3 - 1) * Real.log 2 ≤
        ((isingStarMetropolis (d := 4) (2 : ℝ) witnessStarK).mixingTime
          (isingStarGibbs (d := 4) (2 : ℝ) witnessStarK) (1 / 4) : ℝ) ∧
      (1 / 4 : ℝ) * (isingStarProjChain (d := 4) (2 : ℝ) witnessStarK).spectralGap ≤
        (isingStarMultAvg (d := 4) (2 : ℝ) witnessStarK).spectralGap ∧
      (1 / 16 : ℝ) / (4 : ℝ) ≤
        (1 / 4 : ℝ) * (isingStarProjChain (d := 4) (2 : ℝ) witnessStarK).spectralGap ∧
      (1 / 8 : ℝ) * (isingStarProjChain (d := 4) (2 : ℝ) witnessStarK).spectralGap ≤
        (isingStarAddAvg (d := 4) (2 : ℝ) witnessStarK).spectralGap ∧
      (1 / 32 : ℝ) / (4 : ℝ) ≤
        (1 / 8 : ℝ) * (isingStarProjChain (d := 4) (2 : ℝ) witnessStarK).spectralGap ∧
      (isingStarMultAvg (d := 4) (2 : ℝ) witnessStarK).mixingTime
          (isingStarGibbs (d := 4) (2 : ℝ) witnessStarK) (1 / 4) ≤
        ⌈(64 : ℝ) * (Real.log 2 + ((4 : ℝ) * Real.log 2 + 15) / 2)⌉₊ ∧
      (isingStarAddAvg (d := 4) (2 : ℝ) witnessStarK).mixingTime
          (isingStarGibbs (d := 4) (2 : ℝ) witnessStarK) (1 / 4) ≤
        ⌈(128 : ℝ) * (Real.log 2 + ((4 : ℝ) * Real.log 2 + 15) / 2)⌉₊) ∧
    ((3 : ℝ) * Real.log 2 * Real.exp (6 * isingStarSepConst) ≤
        ((isingStarMetropolis (d := 4) (2 : ℝ) witnessStarK).mixingTime
          (isingStarGibbs (d := 4) (2 : ℝ) witnessStarK) (1 / 4) : ℝ) ∧
      (max ((isingStarMultAvg (d := 4) (2 : ℝ) witnessStarK).mixingTime
            (isingStarGibbs (d := 4) (2 : ℝ) witnessStarK) (1 / 4))
          ((isingStarAddAvg (d := 4) (2 : ℝ) witnessStarK).mixingTime
            (isingStarGibbs (d := 4) (2 : ℝ) witnessStarK) (1 / 4)) : ℝ) ≤ 2304) ∧
    (∃ C : ℝ, 0 < C ∧
      ((3 : ℕ) : ℝ) * Real.log 2 * Real.exp (isingStarSepConst * 2 * (3 : ℝ)) ≤
          ((isingStarMetropolis (d := 4) (2 : ℝ) witnessStarK).mixingTime
            (isingStarGibbs (d := 4) (2 : ℝ) witnessStarK) (1 / 4) : ℝ) ∧
        (max ((isingStarMultAvg (d := 4) (2 : ℝ) witnessStarK).mixingTime
              (isingStarGibbs (d := 4) (2 : ℝ) witnessStarK) (1 / 4))
            ((isingStarAddAvg (d := 4) (2 : ℝ) witnessStarK).mixingTime
              (isingStarGibbs (d := 4) (2 : ℝ) witnessStarK) (1 / 4)) : ℝ) ≤
          C * ((4 : ℝ) ^ 2 * (1 + 2))) := by
  have hsymm : witnessStarK.IsSymm := witnessStarK_isSymm
  have hκ : isingStarKappa witnessStarK ≤ 1 / 2 := isingStarKappa_witnessStarK.le
  have hmain := theorem_main (d := 4) (by decide) (β := 2) (by norm_num) hsymm hκ
    (ε := 1 / 4) (by norm_num) (by norm_num)
  have hsep_lo := theorem_separation_lower (d := 4) (by decide) hsymm hκ (β := 2) (by norm_num)
  have hsep_hi := theorem_separation_upper_explicit (d := 4) (by decide) (β := 2)
    (by norm_num) hsymm hκ
  obtain ⟨C, hC0, hC⟩ := theorem_separation
  have hsep := hC 4 (by decide) witnessStarK hsymm hκ 2 (by norm_num)
  rw [isingStarKappa_witnessStarK] at hmain
  refine ⟨hsymm, witnessStarK_diag, witnessStarK_frustrated, isingStarKappa_witnessStarK,
    ⟨?_, ?_, hmain.2.1.1, ?_, hmain.2.2.1.1, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨C, hC0, ?_, ?_⟩⟩
  · convert hmain.1.1 using 2; norm_num
  · convert hmain.1.2 using 2 <;> norm_num
  · have h := hmain.2.1.2.1; norm_num at h ⊢; exact h
  · have h := hmain.2.2.1.2.1; norm_num at h ⊢; exact h
  · convert hmain.2.2.2.1 using 2; norm_num
  · convert hmain.2.2.2.2 using 2; norm_num
  · convert hsep_lo using 1; norm_num; ring_nf
  · convert hsep_hi using 1; norm_num
  · convert hsep.1 using 1; norm_num
  · exact hsep.2

end NonVacuityWitness

end Papers.arxiv_2609_15023
