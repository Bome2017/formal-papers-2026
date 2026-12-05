module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mehmet Siddik Cadirci and Martin Singull, "Bootstrap-Calibrated Spectral Divergence Tests for
Online Detection of Covariance Matrix Changes", arXiv:2609.14506 (v1),
https://arxiv.org/abs/2609.14506. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_14506.LocalExpansion

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Scaling Ratios and Section 2.4 Prose Discrepancy (`arXiv:2609.14506v1`)

This module formalizes the local asymptotic scaling limits and ratio comparisons of Section 2.4
(`\label{sec:local}`) of Mehmet Sıddık Çadırcı and Martin Singull, *Bootstrap-Calibrated Spectral
Divergence Tests for Online Detection of Covariance Matrix Changes* (`arXiv:2609.14506v1`,
`main.tex` lines 310–333):

1. **Scaled monitoring-statistic limit**: under $\lambda_{k,j} = 1 + h_{k,j}/\sqrt{k}$ with
   $\sum_{j=1}^p h_{k,j}^2 \to s^2$, $T_t(D; k)(\Psi_k) \to c_D s^2$.
2. **Exact local scaling ratios**: whenever $s^2 > 0$,
   $T_{\mathrm{J}}(k) / T_{\mathrm{KL}}^{1\to 0}(k) \to 2$,
   $T_{\mathrm{B}}(k) / T_{\mathrm{J}}(k) \to 1/8$, and
   $T_{\mathrm{B}}(k) / T_{\mathrm{KL}}^{1\to 0}(k) \to 1/4$.
3. **Counterexample to the Section 2.4 prose ratio claim**: explicit two-dimensional
   positive-definite local alternative $\Psi_k = \mathrm{diag}(1 + k^{-1/2}, 1)$ refuting the prose
   statement in Section 2.4 (lines 326–329) that Jeffreys is $4\times$ unidirectional KL and
   Bhattacharyya is $1/4\times$ Jeffreys.

## Main declarations

* `Papers.«arxiv-2609.14506».tendsto_scaled_monitoringStat_of_sum_sq`: local convergence
  $T_t(D; k)(\Psi_k) \to c_D s^2$.
* `Papers.«arxiv-2609.14506».tendsto_jeffreys_div_kl10_local`,
  `Papers.«arxiv-2609.14506».tendsto_bhattacharyya_div_jeffreys_local`,
  `Papers.«arxiv-2609.14506».tendsto_bhattacharyya_div_kl10_local`: repaired local scaling ratios.
* `Papers.«arxiv-2609.14506».localCounterexampleMat`,
  `Papers.«arxiv-2609.14506».posDef_localCounterexampleMat`,
  `Papers.«arxiv-2609.14506».not_tendsto_jeffreys_div_kl10_four`,
  `Papers.«arxiv-2609.14506».not_tendsto_bhattacharyya_div_jeffreys_quarter`: two-dimensional
  positive-definite counterexample to the Section 2.4 prose ratio claim.

## Source correspondence

* Section 2.4 (`\label{sec:local}`, lines 326–329): `tendsto_scaled_monitoringStat_of_sum_sq`,
  `tendsto_jeffreys_div_kl10_local`, `tendsto_bhattacharyya_div_jeffreys_local`,
  `tendsto_bhattacharyya_div_kl10_local`, `localCounterexampleMat`, `posDef_localCounterexampleMat`,
  `not_tendsto_jeffreys_div_kl10_four`, `not_tendsto_bhattacharyya_div_jeffreys_quarter`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Real Set
open scoped BigOperators Matrix MatrixOrder Topology

namespace Papers.arxiv_2609_14506

/-! ### Local Scaling Ratios and Counterexample to Section 2.4 Prose Ratios -/

section LocalScalingRatios

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma tendsto_natCast_rpow_neg_half :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
  have h : (fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ)) = fun k : ℕ ↦ ((k : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    ext k
    norm_num
  rw [h]
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop

/-- Local limit of the scaled monitoring statistic (`\label{sec:local}`):
under $\lambda_{k,j} = 1 + h_{k,j}/\sqrt{k}$ with $|h_{k,j}| \le M$ and
$\sum_{j=1}^p h_{k,j}^2 \to s^2$, $T_t(D; k)(\Psi_k) \to c_D s^2$ as $k \to \infty$. -/
theorem tendsto_scaled_monitoringStat_of_sum_sq {d : DivergenceKind}
    {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ k, (Ψ k).IsSymm) {h : ℕ → ι → ℝ} {M sSq : ℝ}
    (hM : ∀ k j, |h k j| ≤ M)
    (heig : ∀ k j, ((Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)).eigenvalues j =
      1 + h k j / Real.sqrt k)
    (hsum : Tendsto (fun k : ℕ ↦ ∑ j, (h k j) ^ 2) atTop (𝓝 sSq)) :
    Tendsto (fun k : ℕ ↦ monitoringStat d k (Ψ k)) atTop (𝓝 (localScaleCoeff d * sSq)) := by
  have hrem := (isBigO_monitoringStat_local d hΨ hM heig).trans_tendsto
    tendsto_natCast_rpow_neg_half
  have hlead : Tendsto (fun k : ℕ ↦ localScaleCoeff d * ∑ j, (h k j) ^ 2) atTop
      (𝓝 (localScaleCoeff d * sSq)) :=
    tendsto_const_nhds.mul hsum
  have hadd := hrem.add hlead
  simp only [zero_add, sub_add_cancel] at hadd
  exact hadd

/-- **Repaired local ratio between Jeffreys and forward KL (`\label{sec:local}`)**:
whenever $\sum_{j=1}^p h_{k,j}^2 \to s^2 > 0$,
$\lim_{k\to\infty} \frac{T_{\mathrm{J}}(k)(\Psi_k)}{T_{\mathrm{KL}}^{1\to 0}(k)(\Psi_k)} = 2$
(not $4$). -/
theorem tendsto_jeffreys_div_kl10_local {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ k, (Ψ k).IsSymm) {h : ℕ → ι → ℝ} {M sSq : ℝ}
    (hM : ∀ k j, |h k j| ≤ M)
    (heig : ∀ k j, ((Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)).eigenvalues j =
      1 + h k j / Real.sqrt k)
    (hsum : Tendsto (fun k : ℕ ↦ ∑ j, (h k j) ^ 2) atTop (𝓝 sSq)) (hs : 0 < sSq) :
    Tendsto (fun k : ℕ ↦ monitoringStat .jeffreys k (Ψ k) / monitoringStat .kl10 k (Ψ k))
      atTop (𝓝 2) := by
  have hnum := tendsto_scaled_monitoringStat_of_sum_sq (d := .jeffreys) hΨ hM heig hsum
  have hden := tendsto_scaled_monitoringStat_of_sum_sq (d := .kl10) hΨ hM heig hsum
  have hden_ne : localScaleCoeff .kl10 * sSq ≠ 0 := by
    rw [localScaleCoeff_kl10]
    positivity
  have hdiv := hnum.div hden hden_ne
  have hval : localScaleCoeff .jeffreys * sSq / (localScaleCoeff .kl10 * sSq) = 2 := by
    rw [localScaleCoeff_jeffreys, localScaleCoeff_kl10]
    field_simp [hs.ne']
    norm_num
  rwa [hval] at hdiv

/-- **Repaired local ratio between Bhattacharyya and Jeffreys (`\label{sec:local}`)**:
whenever $\sum_{j=1}^p h_{k,j}^2 \to s^2 > 0$,
$\lim_{k\to\infty} \frac{T_{\mathrm{B}}(k)(\Psi_k)}{T_{\mathrm{J}}(k)(\Psi_k)} = \frac{1}{8}$
(not $\frac{1}{4}$). -/
theorem tendsto_bhattacharyya_div_jeffreys_local {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ k, (Ψ k).IsSymm) {h : ℕ → ι → ℝ} {M sSq : ℝ}
    (hM : ∀ k j, |h k j| ≤ M)
    (heig : ∀ k j, ((Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)).eigenvalues j =
      1 + h k j / Real.sqrt k)
    (hsum : Tendsto (fun k : ℕ ↦ ∑ j, (h k j) ^ 2) atTop (𝓝 sSq)) (hs : 0 < sSq) :
    Tendsto
      (fun k : ℕ ↦ monitoringStat .bhattacharyya k (Ψ k) / monitoringStat .jeffreys k (Ψ k))
      atTop (𝓝 (1 / 8)) := by
  have hnum := tendsto_scaled_monitoringStat_of_sum_sq (d := .bhattacharyya) hΨ hM heig hsum
  have hden := tendsto_scaled_monitoringStat_of_sum_sq (d := .jeffreys) hΨ hM heig hsum
  have hden_ne : localScaleCoeff .jeffreys * sSq ≠ 0 := by
    rw [localScaleCoeff_jeffreys]
    positivity
  have hdiv := hnum.div hden hden_ne
  have hval : localScaleCoeff .bhattacharyya * sSq / (localScaleCoeff .jeffreys * sSq) = 1 / 8 := by
    rw [localScaleCoeff_bhattacharyya, localScaleCoeff_jeffreys]
    field_simp [hs.ne']
    norm_num
  rwa [hval] at hdiv

/-- **Repaired local ratio between Bhattacharyya and unidirectional KL**:
whenever $\sum_{j=1}^p h_{k,j}^2 \to s^2 > 0$,
$\lim_{k\to\infty} \frac{T_{\mathrm{B}}(k)(\Psi_k)}{T_{\mathrm{KL}}^{1\to 0}(k)(\Psi_k)} =
\frac{1}{4}$. -/
theorem tendsto_bhattacharyya_div_kl10_local {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ k, (Ψ k).IsSymm) {h : ℕ → ι → ℝ} {M sSq : ℝ}
    (hM : ∀ k j, |h k j| ≤ M)
    (heig : ∀ k j, ((Matrix.isHermitian_iff_isSymm (A := Ψ k)).mpr (hΨ k)).eigenvalues j =
      1 + h k j / Real.sqrt k)
    (hsum : Tendsto (fun k : ℕ ↦ ∑ j, (h k j) ^ 2) atTop (𝓝 sSq)) (hs : 0 < sSq) :
    Tendsto
      (fun k : ℕ ↦ monitoringStat .bhattacharyya k (Ψ k) / monitoringStat .kl10 k (Ψ k))
      atTop (𝓝 (1 / 4)) := by
  have hnum := tendsto_scaled_monitoringStat_of_sum_sq (d := .bhattacharyya) hΨ hM heig hsum
  have hden := tendsto_scaled_monitoringStat_of_sum_sq (d := .kl10) hΨ hM heig hsum
  have hden_ne : localScaleCoeff .kl10 * sSq ≠ 0 := by
    rw [localScaleCoeff_kl10]
    positivity
  have hdiv := hnum.div hden hden_ne
  have hval : localScaleCoeff .bhattacharyya * sSq / (localScaleCoeff .kl10 * sSq) = 1 / 4 := by
    rw [localScaleCoeff_bhattacharyya, localScaleCoeff_kl10]
    field_simp [hs.ne']
    norm_num
  rwa [hval] at hdiv

/-- Explicit two-dimensional local alternative $\Psi_k = \mathrm{diag}(1 + k^{-1/2}, 1) =
\mathrm{relativeCov}(I_2, \mathrm{diag}(1 + k^{-1/2}, 1))$ with $h = (1, 0)$ and
$\sum_{j=1}^2 h_j^2 = 1$. -/
def localCounterexampleMat (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 + 1 / Real.sqrt k, 1]

/-- For every $k$, `localCounterexampleMat k` is positive definite. -/
theorem posDef_localCounterexampleMat (k : ℕ) : (localCounterexampleMat k).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    positivity
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_lt_one]

private lemma localCounterexampleMat_eq_perturbation (k : ℕ) :
    localCounterexampleMat k =
      1 + (Real.sqrt k)⁻¹ • Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [localCounterexampleMat, div_eq_inv_mul]

/-- **Counterexample to Section 2.4 prose ratio (Jeffreys vs. unidirectional KL)**:
on the local alternative family `localCounterexampleMat k = diag(1 + k^{-1/2}, 1)` ($h = (1, 0)$),
the local ratio $T_{\mathrm{J}}(k) / T_{\mathrm{KL}}^{1\to 0}(k)$ converges to $2$ and therefore
does **not** converge to $4$. -/
theorem not_tendsto_jeffreys_div_kl10_four :
    ¬ Tendsto (fun k : ℕ ↦
      monitoringStat .jeffreys k (localCounterexampleMat k) /
        monitoringStat .kl10 k (localCounterexampleMat k)) atTop (𝓝 4) := by
  let H : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 0]
  have hH_symm : ∀ k, (H k).IsSymm := fun k ↦ Matrix.isSymm_diagonal _
  have hC : ∀ k (i j : Fin 2), |H k i j| ≤ 1 := fun k i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [H]
  have htr : (Matrix.diagonal (![1, 0] : Fin 2 → ℝ) * Matrix.diagonal ![1, 0]).trace = 1 := by
    simp [Matrix.trace]
  have hnum_rem := (isBigO_monitoringStat_matrixPerturb_local .jeffreys hH_symm hC).trans_tendsto
    tendsto_natCast_rpow_neg_half
  have hden_rem := (isBigO_monitoringStat_matrixPerturb_local .kl10 hH_symm hC).trans_tendsto
    tendsto_natCast_rpow_neg_half
  dsimp only [H] at hnum_rem hden_rem
  simp_rw [← localCounterexampleMat_eq_perturbation, htr, localScaleCoeff_jeffreys,
    localScaleCoeff_kl10, mul_one] at hnum_rem hden_rem
  have hnum : Tendsto (fun k : ℕ ↦ monitoringStat .jeffreys k (localCounterexampleMat k))
      atTop (𝓝 (1 / 2)) := by
    simpa using hnum_rem.add_const (1 / 2 : ℝ)
  have hden : Tendsto (fun k : ℕ ↦ monitoringStat .kl10 k (localCounterexampleMat k))
      atTop (𝓝 (1 / 4)) := by
    simpa using hden_rem.add_const (1 / 4 : ℝ)
  have hlim : Tendsto (fun k : ℕ ↦
      monitoringStat .jeffreys k (localCounterexampleMat k) /
        monitoringStat .kl10 k (localCounterexampleMat k)) atTop (𝓝 2) := by
    have hdiv := hnum.div hden (by norm_num)
    have h2 : (1 / 2 : ℝ) / (1 / 4 : ℝ) = 2 := by norm_num
    rwa [h2] at hdiv
  intro h4
  have heq := tendsto_nhds_unique hlim h4
  norm_num at heq

/-- **Counterexample to Section 2.4 prose ratio (Bhattacharyya vs. Jeffreys)**:
on the local alternative family `localCounterexampleMat k = diag(1 + k^{-1/2}, 1)` ($h = (1, 0)$),
the local ratio $T_{\mathrm{B}}(k) / T_{\mathrm{J}}(k)$ converges to $1/8$ and therefore does
**not** converge to $1/4$. -/
theorem not_tendsto_bhattacharyya_div_jeffreys_quarter :
    ¬ Tendsto (fun k : ℕ ↦
      monitoringStat .bhattacharyya k (localCounterexampleMat k) /
        monitoringStat .jeffreys k (localCounterexampleMat k)) atTop (𝓝 (1 / 4)) := by
  let H : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 0]
  have hH_symm : ∀ k, (H k).IsSymm := fun k ↦ Matrix.isSymm_diagonal _
  have hC : ∀ k (i j : Fin 2), |H k i j| ≤ 1 := fun k i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [H]
  have htr : (Matrix.diagonal (![1, 0] : Fin 2 → ℝ) * Matrix.diagonal ![1, 0]).trace = 1 := by
    simp [Matrix.trace]
  have hnum_rem :=
    (isBigO_monitoringStat_matrixPerturb_local .bhattacharyya hH_symm hC).trans_tendsto
      tendsto_natCast_rpow_neg_half
  have hden_rem := (isBigO_monitoringStat_matrixPerturb_local .jeffreys hH_symm hC).trans_tendsto
    tendsto_natCast_rpow_neg_half
  dsimp only [H] at hnum_rem hden_rem
  simp_rw [← localCounterexampleMat_eq_perturbation, htr, localScaleCoeff_bhattacharyya,
    localScaleCoeff_jeffreys, mul_one] at hnum_rem hden_rem
  have hnum : Tendsto (fun k : ℕ ↦ monitoringStat .bhattacharyya k (localCounterexampleMat k))
      atTop (𝓝 (1 / 16)) := by
    simpa using hnum_rem.add_const (1 / 16 : ℝ)
  have hden : Tendsto (fun k : ℕ ↦ monitoringStat .jeffreys k (localCounterexampleMat k))
      atTop (𝓝 (1 / 2)) := by
    simpa using hden_rem.add_const (1 / 2 : ℝ)
  have hlim : Tendsto (fun k : ℕ ↦
      monitoringStat .bhattacharyya k (localCounterexampleMat k) /
        monitoringStat .jeffreys k (localCounterexampleMat k)) atTop (𝓝 (1 / 8)) := by
    have hdiv := hnum.div hden (by norm_num)
    have h8 : (1 / 16 : ℝ) / (1 / 2 : ℝ) = 1 / 8 := by norm_num
    rwa [h8] at hdiv
  intro h4
  have heq := tendsto_nhds_unique hlim h4
  norm_num at heq

end LocalScalingRatios

end Papers.arxiv_2609_14506

end
