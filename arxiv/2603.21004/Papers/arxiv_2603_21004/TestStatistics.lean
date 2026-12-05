module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo J. Moreira, Geert Ridder, Mahrad
   Sharifvaghefi, "Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV
   Regression", arXiv:2603.21004 (v1), https://arxiv.org/abs/2603.21004. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21004.Model
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# IV Test Statistics, Conditional Critical Value Bound, and QLR Asymptotics

This module formalizes the test statistics and conditional critical value bounds from Sections 2,
3, and 4 of Moreira, Ridder, and Sharifvaghefi (`arXiv:2603.21004v1`):

1. **Test statistics (Section 2, equations 2.7–2.12)**:
   * Anderson--Rubin statistic `arStat` ($AR = S'S$).
   * One-sided and two-sided Lagrange multiplier statistics `lm1Stat` and `lmStat`
     (`\eqref{eqLM1}`).
   * Quasi-likelihood ratio statistics `qlrStat`, `qlr1Stat`, `qlr2Stat` (`\eqref{QLR}`) and
     conditional linear combinations `clcStat` (`\eqref{CLC}`).
   * Profile objective `quadObj` ($Q(\beta)$) and likelihood ratio statistic `lrStat`
     ($LR = Q(\beta_0) - \inf_{\beta \in \mathbb{R}} Q(\beta)$, `\eqref{eq:LR_stat}`).
   * Conditional critical value function `condCriticalValue` (`\eqref{eq:conditional_cvf}`).
2. **Conditional critical value upper bound (Lemma 2)**:
   `condCriticalValue_lr_le_chiSqQuantile` proves $c_\alpha(T) \le q_{1-\alpha}(k)$ under null
   independence and positivity $Q(\beta) \ge 0$.
3. **QLR collapse to LM (Proposition 4)**:
   `tendsto_qlrStat_atTop` and `qlrStat_le_of_gt` prove $QLR \to LM$ as $r(T) \to \infty$ and
   $QLR \le \frac{LM \cdot r(T)}{r(T) - AR} = \frac{LM}{1 - AR / r(T)}$ whenever $r(T) > AR$.

## Source correspondence

Corresponds to `Low_Power_arxiv.tex`:
* Section 2, equations `\eqref{AR}`, `\eqref{eqLM1}`, `\eqref{QLR}`,
  `\eqref{eq:conditional_cvf}`, `\eqref{CLC}`, and `\eqref{eq:LR_stat}`.
* Section 3, Lemma 2.
* Section 4, Proposition 4.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_21004

section StatisticsDefinitions

/-- First rank statistic $r_1(T) = T'T = \|T\|^2$. -/
def rankStat1 {ι : Type*} [Fintype ι] (t : EuclideanSpace ℝ ι) : ℝ :=
  ‖t‖ ^ 2

lemma rankStat1_def {ι : Type*} [Fintype ι] (t : EuclideanSpace ℝ ι) :
    rankStat1 t = ‖t‖ ^ 2 := by
  unfold rankStat1; rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Anderson--Rubin statistic $AR = S_{\mathrm{piv}}' S_{\mathrm{piv}} = \|S_{\mathrm{piv}}\|^2$
from `\eqref{AR}`. -/
def arStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : ℝ :=
  ‖pivotalStat S β₀ vecR‖ ^ 2

lemma arStat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    arStat S β₀ vecR = ‖pivotalStat S β₀ vecR‖ ^ 2 := by
  unfold arStat; rfl

/-- Weighting vector $\Sigma_{11}^{-1/2} (\Sigma^{22})^{-1/2} T$ appearing in $LM_1$ and $LM$. -/
def lmWeightVec (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (t : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin t

lemma lmWeightVec_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (t : EuclideanSpace ℝ ι) :
    lmWeightVec S β₀ t =
      ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin t := by
  unfold lmWeightVec; rfl

/-- One-sided Lagrange multiplier statistic
$LM_1 = \frac{S_{\mathrm{piv}}' \Sigma_{11}^{-1/2} (\Sigma^{22})^{-1/2} T}
  {\|\Sigma_{11}^{-1/2} (\Sigma^{22})^{-1/2} T\|}$ from `\eqref{eqLM1}`. -/
def lm1Stat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : ℝ :=
  ⟪pivotalStat S β₀ vecR, lmWeightVec S β₀ (sufficientStat S β₀ vecR)⟫ /
    ‖lmWeightVec S β₀ (sufficientStat S β₀ vecR)‖

lemma lm1Stat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    lm1Stat S β₀ vecR =
      ⟪pivotalStat S β₀ vecR, lmWeightVec S β₀ (sufficientStat S β₀ vecR)⟫ /
        ‖lmWeightVec S β₀ (sufficientStat S β₀ vecR)‖ := by
  unfold lm1Stat; rfl

/-- Two-sided Lagrange multiplier statistic $LM = LM_1^2$ from `\eqref{eqLM1}`. -/
def lmStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : ℝ :=
  lm1Stat S β₀ vecR ^ 2

lemma lmStat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    lmStat S β₀ vecR = lm1Stat S β₀ vecR ^ 2 := by
  unfold lmStat; rfl

/-- Quasi-likelihood ratio formula
$QLR(AR, LM, r) = \frac{AR - r + \sqrt{(AR - r)^2 + 4 \, LM \, r}}{2}$ from `\eqref{QLR}`. -/
def qlrStat (ar lm r : ℝ) : ℝ :=
  (ar - r + Real.sqrt ((ar - r) ^ 2 + 4 * lm * r)) / 2

lemma qlrStat_def (ar lm r : ℝ) :
    qlrStat ar lm r = (ar - r + Real.sqrt ((ar - r) ^ 2 + 4 * lm * r)) / 2 := by
  unfold qlrStat; rfl

/-- Second rank statistic
$r_2(T) = T' (\Sigma^{22})^{-1/2} \Sigma_{11}^{-1} (\Sigma^{22})^{-1/2} T
  = \|\Sigma_{11}^{-1/2} (\Sigma^{22})^{-1/2} T\|^2$. -/
def rankStat2 (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (t : EuclideanSpace ℝ ι) : ℝ :=
  ‖lmWeightVec S β₀ t‖ ^ 2

lemma rankStat2_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (t : EuclideanSpace ℝ ι) :
    rankStat2 S β₀ t = ‖lmWeightVec S β₀ t‖ ^ 2 := by
  unfold rankStat2; rfl

/-- $QLR_1$ statistic using rank statistic $r_1(T) = T'T$. -/
def qlr1Stat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : ℝ :=
  qlrStat (arStat S β₀ vecR) (lmStat S β₀ vecR) (rankStat1 (sufficientStat S β₀ vecR))

lemma qlr1Stat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    qlr1Stat S β₀ vecR =
      qlrStat (arStat S β₀ vecR) (lmStat S β₀ vecR) (rankStat1 (sufficientStat S β₀ vecR)) := by
  unfold qlr1Stat; rfl

/-- $QLR_2$ statistic using rank statistic $r_2(T)$. -/
def qlr2Stat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : ℝ :=
  qlrStat (arStat S β₀ vecR) (lmStat S β₀ vecR)
    (rankStat2 S β₀ (sufficientStat S β₀ vecR))

lemma qlr2Stat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    qlr2Stat S β₀ vecR =
      qlrStat (arStat S β₀ vecR) (lmStat S β₀ vecR)
        (rankStat2 S β₀ (sufficientStat S β₀ vecR)) := by
  unfold qlr2Stat; rfl

/-- Conditional linear combination statistic $LC = w \cdot AR + (1 - w) \cdot LM$ from
`\eqref{CLC}`. -/
def clcStat (w ar lm : ℝ) : ℝ :=
  w * ar + (1 - w) * lm

lemma clcStat_def (w ar lm : ℝ) :
    clcStat w ar lm = w * ar + (1 - w) * lm := by
  unfold clcStat; rfl

/-- Profile quadratic objective
$Q(\beta) = \mathrm{vec}(R)' (b(\beta) \otimes I_k) [(b(\beta)' \otimes I_k) S
  (b(\beta) \otimes I_k)]^{-1} (b(\beta)' \otimes I_k) \mathrm{vec}(R)$
from `\eqref{eq:LR_stat}`. -/
def quadObj (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : ℝ :=
  ProbabilityTheory.mahalanobisForm (quadCovMatrix S β)
    ((kronRowMat (bVec β)).toEuclideanLin vecR)

lemma quadObj_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    quadObj S β vecR =
      ProbabilityTheory.mahalanobisForm (quadCovMatrix S β)
        ((kronRowMat (bVec β)).toEuclideanLin vecR) := by
  unfold quadObj; rfl

/-- Likelihood ratio statistic $LR = Q(\beta_0) - \inf_{\beta \in \mathbb{R}} Q(\beta)$ from
`\eqref{eq:LR_stat}`. -/
def lrStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : ℝ :=
  quadObj S β₀ vecR - sInf (Set.range fun β : ℝ ↦ quadObj S β vecR)

lemma lrStat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    lrStat S β₀ vecR =
      quadObj S β₀ vecR - sInf (Set.range fun β : ℝ ↦ quadObj S β vecR) := by
  unfold lrStat; rfl

/-- $(1 - \alpha)$-quantile $q_{1-\alpha}(k)$ of the $\chi^2(k)$ distribution. -/
def chiSqQuantile (k α : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure k).quantile (1 - α)

lemma chiSqQuantile_def (k α : ℝ) :
    chiSqQuantile k α = (TauCeti.Probability.chiSquaredMeasure k).quantile (1 - α) := by
  unfold chiSqQuantile; rfl

/-- Conditional critical value function
$c_\alpha(t) = \inf \{ c \in \mathbb{R} \mid \Pr_{S_0 \sim \mathcal{N}(0, I_k)}(\psi(S_0, t) > c)
  \le \alpha \}$
representing `\eqref{eq:conditional_cvf}` via the null pivotal distribution
$S_{\mathrm{piv}} \sim \mathcal{N}(0, I_k)$ independent of $T$. -/
def condCriticalValue
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (α : ℝ)
    (t : EuclideanSpace ℝ ι) : ℝ :=
  sInf {c : ℝ | (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).real {s | c < ψ s t} ≤ α}

lemma condCriticalValue_def
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (α : ℝ)
    (t : EuclideanSpace ℝ ι) :
    condCriticalValue ψ α t =
      sInf {c : ℝ | (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).real
        {s | c < ψ s t} ≤ α} := by
  unfold condCriticalValue; rfl

end StatisticsDefinitions

section BasicBoundsAndLaws

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `arStat` is always nonnegative. -/
theorem arStat_nonneg (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    0 ≤ arStat S β₀ vecR := by
  rw [arStat_def]
  exact sq_nonneg _

/-- `lmStat` is always nonnegative. -/
theorem lmStat_nonneg (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    0 ≤ lmStat S β₀ vecR := by
  rw [lmStat_def]
  exact sq_nonneg _

/-- By Cauchy--Schwarz, $LM \le AR$. -/
theorem lmStat_le_arStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    lmStat S β₀ vecR ≤ arStat S β₀ vecR := by
  rw [lmStat_def, lm1Stat_def, arStat_def]
  let s := pivotalStat S β₀ vecR
  let w := lmWeightVec S β₀ (sufficientStat S β₀ vecR)
  change (⟪s, w⟫ / ‖w‖) ^ 2 ≤ ‖s‖ ^ 2
  by_cases hw : w = 0
  · simp [hw]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hcs : |⟪s, w⟫| ≤ ‖s‖ * ‖w‖ := abs_real_inner_le_norm s w
    have hdiv : |⟪s, w⟫ / ‖w‖| ≤ ‖s‖ := by
      rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
      exact hcs
    calc
      (⟪s, w⟫ / ‖w‖) ^ 2 = |⟪s, w⟫ / ‖w‖| ^ 2 := (sq_abs _).symm
      _ ≤ ‖s‖ ^ 2 := sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (norm_nonneg s)])

/-- For positive-definite `S`, $Q(\beta) \ge 0$ for every $\beta \in \mathbb{R}$. -/
theorem quadObj_nonneg {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    0 ≤ quadObj S β vecR := by
  rw [quadObj_def]
  exact ProbabilityTheory.mahalanobisForm_nonneg (posDef_quadCovMatrix hS β) _

/-- The range `{Q(β) | β : ℝ}` is bounded below by `0` when `S` is positive definite. -/
theorem bddBelow_range_quadObj {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    BddBelow (Set.range fun β : ℝ ↦ quadObj S β vecR) :=
  ⟨0, by rintro _ ⟨β, rfl⟩; exact quadObj_nonneg hS β vecR⟩

/-- At $\beta = \beta_0$, $Q(\beta_0) = AR$. -/
theorem quadObj_beta0_eq_arStat {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    quadObj S β₀ vecR = arStat S β₀ vecR := by
  rw [quadObj_def, arStat_def, pivotalStat_def,
    ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt (posDef_quadCovMatrix hS β₀)]
  congr 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- $LR \ge 0$ when `S` is positive definite. -/
theorem lrStat_nonneg {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    0 ≤ lrStat S β₀ vecR := by
  rw [lrStat_def, sub_nonneg]
  exact csInf_le (bddBelow_range_quadObj hS vecR) ⟨β₀, rfl⟩

/-- Since $\inf_{\beta \in \mathbb{R}} Q(\beta) \ge 0$, $LR \le Q(\beta_0)$. -/
theorem lrStat_le_quadObj_beta0 {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    lrStat S β₀ vecR ≤ quadObj S β₀ vecR := by
  rw [lrStat_def]
  have hinf_nn : 0 ≤ sInf (Set.range fun β : ℝ ↦ quadObj S β vecR) :=
    le_csInf (Set.range_nonempty _) (by rintro _ ⟨β, rfl⟩; exact quadObj_nonneg hS β vecR)
  linarith

/-- For every $\beta \in \mathbb{R}$, $Q(\beta_0) - Q(\beta) \le LR$. -/
theorem quadObj_sub_le_lrStat {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ β : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    quadObj S β₀ vecR - quadObj S β vecR ≤ lrStat S β₀ vecR := by
  rw [lrStat_def]
  have hle : sInf (Set.range fun b : ℝ ↦ quadObj S b vecR) ≤ quadObj S β vecR :=
    csInf_le (bddBelow_range_quadObj hS vecR) ⟨β, rfl⟩
  linarith

/-- Under the true parameter $\beta$, $Q(\beta) \sim \chi^2(k)$. -/
theorem hasLaw_quadObj_true {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β : ℝ)
    (μ : EuclideanSpace ℝ ι) {vecR : Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hR : HasLaw vecR (multivariateGaussian (vecOuter μ (aVec β)) S) P) :
    HasLaw (fun ω ↦ quadObj S β (vecR ω))
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)) P := by
  have hlin_law : HasLaw (fun ω ↦ (kronRowMat (bVec β)).toEuclideanLin (vecR ω))
      (multivariateGaussian 0 (quadCovMatrix S β)) P := by
    refine (HasLaw.mk (by fun_prop) ?_).fun_comp hR
    have hmean : (kronRowMat (bVec β)).toEuclideanLin (vecOuter μ (aVec β)) = 0 := by
      rw [kronRowMat_toEuclideanLin_vecOuter, bVec_zero, bVec_one, aVec_zero, aVec_one]
      simp
    have hcov : kronRowMat (bVec β) * S * (kronRowMat (bVec β))ᵀ = quadCovMatrix S β := by
      rw [kronRowMat_def, quadCovMatrix_def]
      ext i j
      simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, eq_comm]
    simpa only [add_zero, hmean, hcov] using
      TauCeti.Probability.map_affine_multivariateGaussian (vecOuter μ (aVec β))
        hS.posSemidef (kronRowMat (bVec β)) 0
  have hchi := ProbabilityTheory.hasLaw_mahalanobisForm_multivariateGaussian_zero
    (posDef_quadCovMatrix hS β) hlin_law
  simpa only [Function.comp_def, quadObj_def] using hchi

/-- Under $\beta^* = \beta_0 + \Delta$, $AR = \|S_{\mathrm{piv}}\|^2 \sim
\chi^2(k, \Delta^2 \mu' \Sigma_{11}^{-1} \mu)$. -/
theorem hasLaw_arStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) {vecR : Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hR : HasLaw vecR (multivariateGaussian (vecOuter μ (aVec (β₀ + Δ))) S) P) :
    HasLaw (fun ω ↦ arStat S β₀ (vecR ω))
      (TauCeti.Probability.noncentralChiSquaredMeasure (Fintype.card ι)
        ⟨Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μ,
          mul_nonneg (sq_nonneg Δ)
            (ProbabilityTheory.mahalanobisForm_nonneg (posDef_sigma11 hS β₀) μ)⟩) P := by
  have hS_law := hasLaw_pivotalStat hS β₀ Δ μ hR
  have hnc := ProbabilityTheory.hasLaw_mahalanobisForm_multivariateGaussian
    (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef) hS_law
  simp only [ProbabilityTheory.mahalanobisForm_one] at hnc
  have har : (fun ω ↦ arStat S β₀ (vecR ω)) =
      fun ω ↦ ‖pivotalStat S β₀ (vecR ω)‖ ^ 2 :=
    funext fun ω ↦ arStat_def S β₀ (vecR ω)
  have hncp :
      (⟨Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μ,
        mul_nonneg (sq_nonneg Δ)
          (ProbabilityTheory.mahalanobisForm_nonneg (posDef_sigma11 hS β₀) μ)⟩ : ℝ≥0) =
      NNReal.mk (‖Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)‖ ^ 2)
        (by rw [← ProbabilityTheory.mahalanobisForm_one]
            exact ProbabilityTheory.mahalanobisForm_nonneg Matrix.PosDef.one _) := by
    ext
    change Δ ^ 2 * ProbabilityTheory.mahalanobisForm (sigma11 S β₀) μ =
      ‖Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)‖ ^ 2
    rw [ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt (posDef_sigma11 hS β₀),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rwa [har, hncp]

/-- Under the null hypothesis $\Delta = 0$, $AR \sim \chi^2(k)$. -/
theorem hasLaw_arStat_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μ : EuclideanSpace ℝ ι) {vecR : Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hR : HasLaw vecR (multivariateGaussian (vecOuter μ (aVec β₀)) S) P) :
    HasLaw (fun ω ↦ arStat S β₀ (vecR ω))
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)) P := by
  have hS0 := hasLaw_pivotalStat_null hS β₀ μ hR
  have hchi := ProbabilityTheory.hasLaw_mahalanobisForm_multivariateGaussian_zero
    (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef) hS0
  simpa only [Function.comp_def, arStat_def, ProbabilityTheory.mahalanobisForm_one] using hchi

end BasicBoundsAndLaws

section ConditionalCriticalValueBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under the null hypothesis $\Delta = 0$, the conditional exceedance probability given $T = t$
does not depend on $\mu$, so taking $\sup_{\mu \neq 0}$ leaves the threshold set unchanged. -/
theorem condCriticalValue_eq_sup_null [Nonempty ι]
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (α : ℝ)
    (t : EuclideanSpace ℝ ι) :
    condCriticalValue ψ α t =
      sInf {c : ℝ | ∀ μ : EuclideanSpace ℝ ι, μ ≠ 0 →
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).real {s | c < ψ s t} ≤ α} := by
  rw [condCriticalValue_def]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h _ _ ↦ h, fun h ↦ ?_⟩
  let ⟨i₀⟩ := ‹Nonempty ι›
  exact h (WithLp.toLp 2 (Pi.single i₀ 1)) fun h0 ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h0

/-- **Conditional Critical Value Upper Bound (Lemma 2)**:
Under Assumption NA and for any nominal size $\alpha \in (0, 1)$, the conditional critical value
function $c_\alpha(T)$ of the CLR test satisfies $c_\alpha(T) \le q_{1-\alpha}(k)$. -/
theorem condCriticalValue_lr_le_chiSqQuantile
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (t : EuclideanSpace ℝ ι) :
    condCriticalValue (fun s t' ↦ lrStat S β₀ (reconstructVecR S β₀ s t')) α t ≤
      chiSqQuantile (Fintype.card ι) α := by
  let q := chiSqQuantile (Fintype.card ι) α
  let P₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  have hbdd : BddBelow {c : ℝ | P₀.real {s | c < lrStat S β₀ (reconstructVecR S β₀ s t)} ≤ α} := by
    refine ⟨0, fun c hc ↦ ?_⟩
    by_contra hc_neg
    push Not at hc_neg
    have huniv :
        {s : EuclideanSpace ℝ ι | c < lrStat S β₀ (reconstructVecR S β₀ s t)} = Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hc_neg.trans_le (lrStat_nonneg hS β₀ _)
    dsimp [P₀] at hc
    rw [huniv, probReal_univ] at hc
    linarith [hα.2]
  rw [condCriticalValue_def]
  refine csInf_le hbdd ?_
  change P₀.real {s | q < lrStat S β₀ (reconstructVecR S β₀ s t)} ≤ α
  have hsub : {s : EuclideanSpace ℝ ι | q < lrStat S β₀ (reconstructVecR S β₀ s t)} ⊆
      {s : EuclideanSpace ℝ ι | q < ‖s‖ ^ 2} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    have hle : lrStat S β₀ (reconstructVecR S β₀ s t) ≤ ‖s‖ ^ 2 := by
      calc
        lrStat S β₀ (reconstructVecR S β₀ s t)
            ≤ quadObj S β₀ (reconstructVecR S β₀ s t) := lrStat_le_quadObj_beta0 hS β₀ _
        _ = arStat S β₀ (reconstructVecR S β₀ s t) := quadObj_beta0_eq_arStat hS β₀ _
        _ = ‖pivotalStat S β₀ (reconstructVecR S β₀ s t)‖ ^ 2 := arStat_def _ _ _
        _ = ‖s‖ ^ 2 := by rw [pivotalStat_reconstructVecR hS β₀ s t]
    exact hs.trans_le hle
  have hchi_law : P₀.map (fun s : EuclideanSpace ℝ ι ↦ ‖s‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (Fintype.card ι) := by
    have h := ProbabilityTheory.map_mahalanobisForm_multivariateGaussian_zero
      (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
    have hfun : (fun s : EuclideanSpace ℝ ι ↦ ‖s‖ ^ 2) = ProbabilityTheory.mahalanobisForm 1 :=
      funext fun s ↦ (ProbabilityTheory.mahalanobisForm_one s).symm
    rwa [hfun]
  have hmeas_norm : Measurable (fun s : EuclideanSpace ℝ ι ↦ ‖s‖ ^ 2) := by fun_prop
  have hprob_eq : P₀.real {s : EuclideanSpace ℝ ι | q < ‖s‖ ^ 2} =
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)).real (Set.Ioi q) := by
    have hpre : {s : EuclideanSpace ℝ ι | q < ‖s‖ ^ 2} =
        (fun s : EuclideanSpace ℝ ι ↦ ‖s‖ ^ 2) ⁻¹' Set.Ioi q := rfl
    rw [hpre, ← map_measureReal_apply hmeas_norm measurableSet_Ioi, hchi_law]
  have hprob_chi :
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)).real (Set.Ioi q) ≤ α := by
    have hprob_inst : IsProbabilityMeasure
        (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    rw [MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf]
    have hq_le : 1 - α ≤
        cdf (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)) q := by
      dsimp [q]
      rw [chiSqQuantile_def]
      exact MeasureTheory.Measure.le_cdf_quantile _ (by linarith [hα.1])
    linarith
  exact (measureReal_mono hsub).trans (hprob_eq ▸ hprob_chi)

end ConditionalCriticalValueBound

section QLRCollapse

/-- **QLR Upper Bound (Proposition 4, part (ii), first form)**:
When $0 \le AR$, $0 \le LM$, and $r > AR$,
$$QLR = \frac{AR - r + \sqrt{(AR - r)^2 + 4 \, LM \, r}}{2}
  \le \frac{LM \cdot r}{r - AR}.$$ -/
theorem qlrStat_le_of_gt {ar lm r : ℝ} (har : 0 ≤ ar) (hlm : 0 ≤ lm) (hr : ar < r) :
    qlrStat ar lm r ≤ lm * r / (r - ar) := by
  rw [qlrStat_def]
  have hdiff_pos : 0 < r - ar := sub_pos.mpr hr
  have hr_pos : 0 < r := har.trans_lt hr
  have hsqrt_le : Real.sqrt ((ar - r) ^ 2 + 4 * lm * r) ≤
      (r - ar) + 2 * lm * r / (r - ar) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq_nonneg : 0 ≤ (2 * lm * r / (r - ar)) ^ 2 := sq_nonneg _
    have hcross : 2 * (r - ar) * (2 * lm * r / (r - ar)) = 4 * lm * r := by
      field_simp [hdiff_pos.ne']
      ring
    have hsq_eq : (ar - r) ^ 2 = (r - ar) ^ 2 := by ring
    linarith [show ((r - ar) + 2 * lm * r / (r - ar)) ^ 2 =
      (r - ar) ^ 2 + 2 * (r - ar) * (2 * lm * r / (r - ar)) +
        (2 * lm * r / (r - ar)) ^ 2 by ring]
  have hlin : (ar - r + ((r - ar) + 2 * lm * r / (r - ar))) / 2 = lm * r / (r - ar) := by ring
  linarith

/-- **QLR Upper Bound (Proposition 4, part (ii), ratio form)**:
When $0 \le AR$, $0 \le LM$, and $r > AR$,
$$QLR \le \frac{LM}{1 - AR / r}.$$ -/
theorem qlrStat_le_div_one_sub {ar lm r : ℝ} (har : 0 ≤ ar) (hlm : 0 ≤ lm) (hr : ar < r) :
    qlrStat ar lm r ≤ lm / (1 - ar / r) := by
  have hr_pos : 0 < r := har.trans_lt hr
  have hrew : lm * r / (r - ar) = lm / (1 - ar / r) := by
    field_simp [hr_pos.ne']
  exact hrew ▸ qlrStat_le_of_gt har hlm hr

/-- Whenever $0 \le LM \le AR$ and $r \ge 0$, $LM \le QLR(AR, LM, r)$. -/
theorem lm_le_qlrStat {ar lm r : ℝ} (hlm : 0 ≤ lm) (hlm_le : lm ≤ ar) (hr : 0 ≤ r) :
    lm ≤ qlrStat ar lm r := by
  rw [qlrStat_def]
  have hle : 2 * lm - (ar - r) ≤ Real.sqrt ((ar - r) ^ 2 + 4 * lm * r) := by
    by_cases hneg : 2 * lm - (ar - r) ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [Real.le_sqrt (by linarith) (by positivity)]
      have hdiff : ((ar - r) ^ 2 + 4 * lm * r) - (2 * lm - (ar - r)) ^ 2 =
          4 * lm * (ar - lm) := by ring
      have h4 : 0 ≤ 4 * lm * (ar - lm) :=
        mul_nonneg (mul_nonneg (by norm_num) hlm) (sub_nonneg.mpr hlm_le)
      linarith
  linarith

/-- **QLR Convergence to LM (Proposition 4, part (i))**:
For fixed $0 \le LM \le AR$, as $r \to \infty$, $QLR(AR, LM, r) \to LM$. -/
theorem tendsto_qlrStat_atTop {ar lm : ℝ} (hlm : 0 ≤ lm) (hlm_le : lm ≤ ar) :
    Tendsto (fun r : ℝ ↦ qlrStat ar lm r) atTop (𝓝 lm) := by
  have har : 0 ≤ ar := hlm.trans hlm_le
  have hdiv0 : Tendsto (fun r : ℝ ↦ ar / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun r : ℝ ↦ 1 - ar / r) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hdiv0
  rw [sub_zero] at hden
  have hupper : Tendsto (fun r : ℝ ↦ lm / (1 - ar / r)) atTop (𝓝 (lm / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  rw [div_one] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact lm_le_qlrStat hlm hlm_le hr
  · filter_upwards [eventually_gt_atTop ar] with r hr
    exact qlrStat_le_div_one_sub har hlm hr

/-- Specialization of Proposition 4 (`\label{Prop QLR}`, part (ii)) to $QLR_2$ when
$r_2(T) > AR$. -/
theorem rankStat2_gt_arStat_imp_qlr2_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι))
    (hgt : arStat S β₀ vecR < rankStat2 S β₀ (sufficientStat S β₀ vecR)) :
    qlr2Stat S β₀ vecR ≤
      lmStat S β₀ vecR * rankStat2 S β₀ (sufficientStat S β₀ vecR) /
        (rankStat2 S β₀ (sufficientStat S β₀ vecR) - arStat S β₀ vecR) := by
  rw [qlr2Stat_def]
  exact qlrStat_le_of_gt (arStat_nonneg S β₀ vecR) (lmStat_nonneg S β₀ vecR) hgt

end QLRCollapse

end Papers.arxiv_2603_21004

end
