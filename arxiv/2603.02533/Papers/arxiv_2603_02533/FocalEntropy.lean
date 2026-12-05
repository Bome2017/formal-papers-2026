module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaimin Shah, Martina Cardone, Alex Dytso,
   "Functional Properties of the Focal-Entropy", arXiv:2603.02533 (v1),
   https://arxiv.org/abs/2603.02533v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2603_02533.FocalLoss

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Topology.Instances.ENNReal

/-!
# Functional Properties of the Focal-Entropy (`arXiv:2603.02533`, Sections 3.1–3.2)

Formalization of Sections 3.1–3.2 (and Appendix B.1–B.4) of Jaimin Shah, Martina Cardone, and
Alex Dytso, *Functional Properties of the Focal-Entropy* (`arXiv:2603.02533v1`), proved in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Definition & API**: `focalEntropy`, `focalEntropyReal`, `focalEntropy_def`,
  `focalEntropyReal_def`, `focalEntropy_zero`, `focalEntropy_eq_top_of_not_support_subset`,
  `focalEntropy_eq_tsum_of_support_subset`, `focalEntropyReal_nonneg`, `focalEntropy_lt_top_iff`,
  `focalEntropy_eq_ofReal_of_lt_top`, `toReal_focalEntropy_of_lt_top`, `focalEntropy_fintype`,
  `focalEntropyReal_fintype`.
* **Behavior in $\gamma$**: `focalEntropy_antitoneOn_gamma`, `focalEntropy_le_crossEntropy`,
  `focalEntropy_convex_gamma_ennreal`, `focalEntropy_convexOn_gamma`,
  `hasDerivAt_focalEntropyReal_gamma`, `hasDerivAt_focalEntropyRealDeriv_gamma`,
  `focalEntropyRealDeriv_gamma_nonpos`, `focalEntropyRealSecondDeriv_gamma_nonneg`,
  `tendsto_focalEntropy_rpow_inv_sSup`, `tendsto_focalEntropy_rpow_inv_finset_sup'`,
  `tendsto_focalEntropy_rpow_inv_infinite`.
* **Finiteness, weak lower semicontinuity & convexity in $Q$**:
  `focalEntropy_lt_top_iff_crossEntropy_lt_top`, `focalEntropy_self_lt_top_iff`,
  `focalEntropy_liminf_le`, `pmfProbabilityMeasure`, `focalEntropy_liminf_le_of_tendsto_measure`,
  `focalEntropy_convex_right`, `focalEntropyReal_convex_right`,
  `focalEntropyReal_strictConvex_right`, `focalEntropy_strictConvex_right`, `geomTwoPMF`,
  `geomTwoTruncPMF`, `focalEntropy_not_weakly_continuous_nat`.

## Source correspondence

* `AISTATS_arXiv_v2.tex` (Section 3.1–3.2, ll. 281–292 &
  435–508; Appendix B.1–B.4, ll. 1260–1345): Eq. (4) (`def:FocalEntropy`), Proposition 4
  (`prop: focal-entropy vs gamma`, Eqs. (17) & (84)–(85)), Proposition 5 (`Prop:LimitGammaInf`,
  Eq. (18)), Proposition 6 (`prop:focal-finite-iff-cross-finite`), Proposition 7
  (`prop:convexity-Hgamma`), and Remark 1 (weak discontinuity counterexample on $\mathbb{N}$).

## Formalization Notes

None for Sections 3.1–3.2 (see `Papers/arxiv_2603_02533/FocalMinimizer.lean` and
`README.md#formalization-notes` for Section 3.3–3.4 boundary refinements).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory BoundedContinuousFunction
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_02533

/-! ### Private summability and analytic helpers -/

private lemma summable_of_tsum_ofReal_lt_top {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfin : (∑' x : X, ENNReal.ofReal (f x)) < ⊤) : Summable f := by
  have hnn : Summable (fun x : X ↦ (f x).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hfin.ne
  simpa [Real.coe_toNNReal _ (hf _)] using NNReal.summable_coe.mpr hnn

private lemma pmf_summable_toReal {X : Type*} (P : PMF X) :
    Summable (fun x : X ↦ (P x).toReal) := by
  refine summable_of_tsum_ofReal_lt_top (fun _ ↦ ENNReal.toReal_nonneg) ?_
  simp_rw [ENNReal.ofReal_toReal (P.apply_ne_top _)]; rw [P.tsum_coe]; exact ENNReal.one_lt_top

private lemma pmf_tsum_toReal {X : Type*} (P : PMF X) : (∑' x : X, (P x).toReal) = 1 := by
  have h1 : ENNReal.ofReal (∑' x : X, (P x).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (pmf_summable_toReal P)]
    simp_rw [ENNReal.ofReal_toReal (P.apply_ne_top _)]; exact P.tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg), ENNReal.toReal_one] at h2

private lemma summable_indicator_support_toReal {X : Type*} (P Q : PMF X) :
    Summable (P.support.indicator fun x : X ↦ (Q x).toReal) :=
  Summable.of_nonneg_of_le (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) x)
    (fun x ↦ Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) x) (pmf_summable_toReal Q)

private lemma tsum_indicator_support_self {X : Type*} (P : PMF X) :
    (∑' x : X, P.support.indicator (fun x : X ↦ (P x).toReal) x) = 1 := by
  rw [← pmf_tsum_toReal P]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ P.support
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, (P.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero]

private lemma pmf_toReal_pos_of_mem_support {X : Type*} {P : PMF X} {x : X}
    (hx : x ∈ P.support) : 0 < (P x).toReal :=
  ENNReal.toReal_pos ((P.mem_support_iff x).mp hx) (P.apply_ne_top x)

private lemma pmf_toReal_le_one {X : Type*} (P : PMF X) (x : X) : (P x).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one x)

private lemma pmf_toReal_lt_one_of_nontrivial {X : Type*} {P : PMF X}
    (hnt : P.support.Nontrivial) (x : X) : (P x).toReal < 1 := by
  classical
  by_cases hx : x ∈ P.support
  · obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
    have hsum := (pmf_summable_toReal P).sum_le_tsum {x, y} (fun _ _ ↦ ENNReal.toReal_nonneg)
    rw [Finset.sum_pair hyx.symm, pmf_tsum_toReal P] at hsum
    linarith [pmf_toReal_pos_of_mem_support hy]
  · rw [(P.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero]; exact zero_lt_one

private lemma ennreal_tsum_liminf_le {X : Type*} (f : ℕ → X → ℝ≥0∞) :
    (∑' x : X, Filter.liminf (fun n ↦ f n x) atTop) ≤
      Filter.liminf (fun n ↦ ∑' x : X, f n x) atTop := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (ENNReal.sum_liminf_le_liminf_sum s (fun x n ↦ f n x)).trans
    (Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ sum_le_tsum s))

private lemma focalLoss_tangent_lt {γ q_star q : ℝ} (hγ : 0 ≤ γ) (hq_star : q_star ∈ Ioo 0 1)
    (hq : q ∈ Ioc 0 1) (hne : q ≠ q_star) :
    focalLoss γ q_star + focalLossDeriv γ q_star * (q - q_star) < focalLoss γ q := by
  rcases lt_trichotomy q q_star with hlt | rfl | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (focalLoss γ) (focalLossDeriv γ) hlt
      ((continuousOn_focalLoss hγ).mono fun x hx ↦
        ⟨hq.1.trans_le hx.1, (hx.2.trans_lt hq_star.2).le⟩)
      (fun c hc ↦ hasDerivAt_focalLoss γ ⟨hq.1.trans hc.1, hc.2.trans hq_star.2⟩)
    have hmul : (focalLoss γ q_star - focalLoss γ q) / (q_star - q) * (q_star - q) <
        focalLossDeriv γ q_star * (q_star - q) := by
      rw [← hc_eq]; exact mul_lt_mul_of_pos_right (focalLossDeriv_strictMonoOn hγ
        ⟨hq.1.trans hc_mem.1, hc_mem.2.trans hq_star.2⟩ hq_star hc_mem.2) (sub_pos.mpr hlt)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul; linarith
  · exact absurd rfl hne
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (focalLoss γ) (focalLossDeriv γ) hgt
      ((continuousOn_focalLoss hγ).mono fun x hx ↦ ⟨hq_star.1.trans_le hx.1, hx.2.trans hq.2⟩)
      (fun c hc ↦ hasDerivAt_focalLoss γ ⟨hq_star.1.trans hc.1, hc.2.trans_le hq.2⟩)
    have hmul : focalLossDeriv γ q_star * (q - q_star) <
        (focalLoss γ q - focalLoss γ q_star) / (q - q_star) * (q - q_star) := by
      rw [← hc_eq]; exact mul_lt_mul_of_pos_right (focalLossDeriv_strictMonoOn hγ hq_star
        ⟨hq_star.1.trans hc_mem.1, hc_mem.2.trans_le hq.2⟩ hc_mem.1) (sub_pos.mpr hgt)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hmul; linarith

private lemma focalLoss_tangent_le {γ q_star q : ℝ} (hγ : 0 ≤ γ) (hq_star : q_star ∈ Ioo 0 1)
    (hq : q ∈ Ioc 0 1) :
    focalLoss γ q_star + focalLossDeriv γ q_star * (q - q_star) ≤ focalLoss γ q := by
  rcases eq_or_ne q q_star with rfl | hne
  · simp
  · exact (focalLoss_tangent_lt hγ hq_star hq hne).le

/-! ### Definition and Basic API of Focal-Entropy -/

/-- The focal-entropy $H_\gamma(P_X, Q_X) = \mathbb{E}_{X \sim P_X}[\mathsf{L}_\gamma(Q_X(X))]$
when $P_X \ll Q_X$ (`P.support ⊆ Q.support`), and $\infty$ otherwise. -/
def focalEntropy {X : Type*} (γ : ℝ) (P Q : PMF X) : ℝ≥0∞ :=
  by classical exact
    if P.support ⊆ Q.support then ∑' x : X, P x * ENNReal.ofReal (focalLoss γ (Q x).toReal) else ⊤

/-- Definitional unfolding of `focalEntropy`. -/
theorem focalEntropy_def {X : Type*} (γ : ℝ) (P Q : PMF X) :
    focalEntropy γ P Q =
      by classical exact
        if P.support ⊆ Q.support then
          ∑' x : X, P x * ENNReal.ofReal (focalLoss γ (Q x).toReal)
        else ⊤ := rfl

/-- Real-valued focal-entropy sum
$H_{\gamma,\mathbb{R}}(P_X, Q_X) = \sum_{x \in \mathcal{X}} P_X(x) \mathsf{L}_\gamma(Q_X(x))$. -/
def focalEntropyReal {X : Type*} (γ : ℝ) (P Q : PMF X) : ℝ :=
  ∑' x : X, (P x).toReal * focalLoss γ (Q x).toReal

/-- Definitional unfolding of `focalEntropyReal`. -/
theorem focalEntropyReal_def {X : Type*} (γ : ℝ) (P Q : PMF X) :
    focalEntropyReal γ P Q = ∑' x : X, (P x).toReal * focalLoss γ (Q x).toReal := rfl

/-- When $P_X \not\ll Q_X$, the focal-entropy equals $\infty$. -/
theorem focalEntropy_eq_top_of_not_support_subset {X : Type*} (γ : ℝ) {P Q : PMF X}
    (h : ¬ P.support ⊆ Q.support) : focalEntropy γ P Q = ⊤ := by
  classical dsimp only [focalEntropy]; split_ifs; rfl

/-- When $P_X \ll Q_X$, the focal-entropy equals the `ℝ≥0∞`-series of weighted focal losses. -/
theorem focalEntropy_eq_tsum_of_support_subset {X : Type*} (γ : ℝ) {P Q : PMF X}
    (h : P.support ⊆ Q.support) :
    focalEntropy γ P Q = ∑' x : X, P x * ENNReal.ofReal (focalLoss γ (Q x).toReal) := by
  classical dsimp only [focalEntropy]; split_ifs; rfl

/-- At $\gamma = 0$, the focal-entropy reduces to the discrete cross-entropy:
$H_0(P_X, Q_X) = H(P_X, Q_X)$. -/
@[simp, grind =]
theorem focalEntropy_zero {X : Type*} (P Q : PMF X) :
    focalEntropy 0 P Q = InformationTheory.pmfCrossEntropy P Q := by
  by_cases hsub : P.support ⊆ Q.support
  · rw [focalEntropy_eq_tsum_of_support_subset 0 hsub, InformationTheory.pmfCrossEntropy_def]
    refine tsum_congr fun x ↦ ?_
    by_cases hpx : P x = 0
    · simp [hpx]
    · have hqx : Q x ≠ 0 := hsub ((P.mem_support_iff x).mpr hpx)
      rw [focalLoss_zero, logLoss_def, one_div, Real.log_inv,
        ENNReal.log_pos_real hqx (Q.apply_ne_top x), ← EReal.coe_neg, EReal.real_coe_toENNReal]
  · rw [focalEntropy_eq_top_of_not_support_subset 0 hsub, InformationTheory.pmfCrossEntropy_def]
    obtain ⟨x₀, hx₀p, hx₀q⟩ := Set.not_subset.mp hsub
    have htop : P x₀ * (-ENNReal.log (Q x₀)).toENNReal = ⊤ := by
      rw [(Q.apply_eq_zero_iff x₀).mpr hx₀q, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top,
        ENNReal.mul_top ((P.mem_support_iff x₀).mp hx₀p)]
    exact (top_unique (htop ▸ le_tsum (fun x ↦ P x * (-ENNReal.log (Q x)).toENNReal) x₀)).symm

private lemma focalEntropy_term_real_nonneg {X : Type*} (γ : ℝ) (P Q : PMF X) (x : X) :
    0 ≤ (P x).toReal * focalLoss γ (Q x).toReal := by
  by_cases hqx : Q x = 0
  · simp [hqx, focalLoss_def]
  · exact mul_nonneg ENNReal.toReal_nonneg
      (focalLoss_nonneg (ENNReal.toReal_pos hqx (Q.apply_ne_top x)) (pmf_toReal_le_one Q x))

/-- Nonnegativity of `focalEntropyReal`: $0 \le H_{\gamma,\mathbb{R}}(P_X, Q_X)$. -/
theorem focalEntropyReal_nonneg {X : Type*} (γ : ℝ) (P Q : PMF X) :
    0 ≤ focalEntropyReal γ P Q :=
  tsum_nonneg (focalEntropy_term_real_nonneg γ P Q)

private lemma focalEntropy_summand_eq_ofReal {X : Type*} (γ : ℝ) {P Q : PMF X}
    (hsub : P.support ⊆ Q.support) (x : X) :
    P x * ENNReal.ofReal (focalLoss γ (Q x).toReal) =
      ENNReal.ofReal ((P x).toReal * focalLoss γ (Q x).toReal) := by
  by_cases hpx : P x = 0
  · simp [hpx]
  · have hqx : Q x ≠ 0 := hsub ((P.mem_support_iff x).mpr hpx)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top x)]

/-- Characterization of finiteness of `focalEntropy γ P Q`:
$H_\gamma(P_X, Q_X) < \infty$ iff $P_X \ll Q_X$ and the real focal-entropy series is summable. -/
theorem focalEntropy_lt_top_iff {X : Type*} {γ : ℝ} (P Q : PMF X) :
    focalEntropy γ P Q < ⊤ ↔
      P.support ⊆ Q.support ∧ Summable (fun x : X ↦ (P x).toReal * focalLoss γ (Q x).toReal) := by
  constructor
  · intro hfin
    have hsub : P.support ⊆ Q.support := by
      by_contra hnot
      rw [focalEntropy_eq_top_of_not_support_subset γ hnot] at hfin; exact lt_irrefl ⊤ hfin
    refine ⟨hsub, summable_of_tsum_ofReal_lt_top (focalEntropy_term_real_nonneg γ P Q) ?_⟩
    simpa only [← focalEntropy_summand_eq_ofReal γ hsub,
      ← focalEntropy_eq_tsum_of_support_subset γ hsub] using hfin
  · rintro ⟨hsub, hsumm⟩
    rw [focalEntropy_eq_tsum_of_support_subset γ hsub]
    simp_rw [focalEntropy_summand_eq_ofReal γ hsub]
    exact hsumm.tsum_ofReal_lt_top

/-- When $H_\gamma(P_X, Q_X) < \infty$, `focalEntropy γ P Q` equals
`ENNReal.ofReal (focalEntropyReal γ P Q)`. -/
theorem focalEntropy_eq_ofReal_of_lt_top {X : Type*} {γ : ℝ} {P Q : PMF X}
    (hfin : focalEntropy γ P Q < ⊤) :
    focalEntropy γ P Q = ENNReal.ofReal (focalEntropyReal γ P Q) := by
  have hsub : P.support ⊆ Q.support := by
    by_contra hnot
    rw [focalEntropy_eq_top_of_not_support_subset γ hnot] at hfin; exact lt_irrefl ⊤ hfin
  have hsumm : Summable (fun x : X ↦ (P x).toReal * focalLoss γ (Q x).toReal) := by
    refine summable_of_tsum_ofReal_lt_top (focalEntropy_term_real_nonneg γ P Q) ?_
    simpa only [← focalEntropy_summand_eq_ofReal γ hsub,
      ← focalEntropy_eq_tsum_of_support_subset γ hsub] using hfin
  rw [focalEntropy_eq_tsum_of_support_subset γ hsub, focalEntropyReal_def,
    ENNReal.ofReal_tsum_of_nonneg (focalEntropy_term_real_nonneg γ P Q) hsumm]
  exact tsum_congr (focalEntropy_summand_eq_ofReal γ hsub)

/-- When $H_\gamma(P_X, Q_X) < \infty$, `(focalEntropy γ P Q).toReal = focalEntropyReal γ P Q`. -/
theorem toReal_focalEntropy_of_lt_top {X : Type*} {γ : ℝ} {P Q : PMF X}
    (hfin : focalEntropy γ P Q < ⊤) :
    (focalEntropy γ P Q).toReal = focalEntropyReal γ P Q := by
  rw [focalEntropy_eq_ofReal_of_lt_top hfin, ENNReal.toReal_ofReal (focalEntropyReal_nonneg γ P Q)]

/-- On a finite type `X`, `focalEntropyReal γ P Q` is the finite sum over `X`. -/
theorem focalEntropyReal_fintype {X : Type*} [Fintype X] (γ : ℝ) (P Q : PMF X) :
    focalEntropyReal γ P Q = ∑ x : X, (P x).toReal * focalLoss γ (Q x).toReal :=
  tsum_fintype _

/-- On a finite type `X`, whenever `P.support ⊆ Q.support`, `focalEntropy γ P Q` equals
`ENNReal.ofReal (∑ x : X, (P x).toReal * focalLoss γ (Q x).toReal)`. -/
theorem focalEntropy_fintype {X : Type*} [Fintype X] (γ : ℝ) {P Q : PMF X}
    (hsub : P.support ⊆ Q.support) :
    focalEntropy γ P Q = ENNReal.ofReal (∑ x : X, (P x).toReal * focalLoss γ (Q x).toReal) := by
  have hfin : focalEntropy γ P Q < ⊤ := by
    rw [focalEntropy_eq_tsum_of_support_subset γ hsub]
    simp_rw [focalEntropy_summand_eq_ofReal γ hsub]
    exact (hasSum_fintype _).summable.tsum_ofReal_lt_top
  rw [focalEntropy_eq_ofReal_of_lt_top hfin, focalEntropyReal_fintype]

/-! ### Monotonicity and Convexity in $\gamma$ -/

/-- For fixed $P_X, Q_X$ with $P_X \ll Q_X$, $\gamma \mapsto H_\gamma(P_X, Q_X)$ is antitone
(non-increasing) on $[0, \infty)$. -/
theorem focalEntropy_antitoneOn_gamma {X : Type*} {P Q : PMF X} (hsub : P.support ⊆ Q.support) :
    AntitoneOn (fun γ ↦ focalEntropy γ P Q) (Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hγ; dsimp only
  rw [focalEntropy_eq_tsum_of_support_subset γ₁ hsub,
    focalEntropy_eq_tsum_of_support_subset γ₂ hsub]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hpx : P x = 0
  · simp [hpx]
  · have hqx : Q x ≠ 0 := hsub ((P.mem_support_iff x).mpr hpx)
    have hq_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hqx (Q.apply_ne_top x)
    rcases eq_or_lt_of_le (pmf_toReal_le_one Q x) with hq1 | hq1
    · simp [hq1, focalLoss_one]
    · exact mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal ((focalLoss_strictAntiOn_gamma ⟨hq_pos, hq1⟩).antitoneOn
          hγ₁ hγ₂ hγ)) zero_le

/-- Upper bound by cross-entropy: for all $\gamma \ge 0$ and all $P_X, Q_X$,
$H_\gamma(P_X, Q_X) \le H(P_X, Q_X)$. -/
theorem focalEntropy_le_crossEntropy {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P Q : PMF X) :
    focalEntropy γ P Q ≤ InformationTheory.pmfCrossEntropy P Q := by
  by_cases hsub : P.support ⊆ Q.support
  · rw [← focalEntropy_zero P Q]; exact focalEntropy_antitoneOn_gamma hsub le_rfl hγ hγ
  · rw [focalEntropy_eq_top_of_not_support_subset γ hsub, ← focalEntropy_zero P Q,
      focalEntropy_eq_top_of_not_support_subset 0 hsub]

/-- Convexity of $\gamma \mapsto H_\gamma(P_X, Q_X)$ in $\mathbb{R}_{\ge 0}^\infty$ on
$[0, \infty)$. -/
theorem focalEntropy_convex_gamma_ennreal {X : Type*} (P Q : PMF X) {γ₁ γ₂ a b : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    focalEntropy (a * γ₁ + b * γ₂) P Q ≤
      ENNReal.ofReal a * focalEntropy γ₁ P Q + ENNReal.ofReal b * focalEntropy γ₂ P Q := by
  by_cases hsub : P.support ⊆ Q.support
  · rw [focalEntropy_eq_tsum_of_support_subset _ hsub,
      focalEntropy_eq_tsum_of_support_subset γ₁ hsub,
      focalEntropy_eq_tsum_of_support_subset γ₂ hsub,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hpx : P x = 0
    · simp [hpx]
    · have hqx : Q x ≠ 0 := hsub ((P.mem_support_iff x).mpr hpx)
      have hq_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hqx (Q.apply_ne_top x)
      have hq_le1 := pmf_toReal_le_one Q x
      have hconv := (focalLoss_convexOn_gamma hq_pos hq_le1).2 (mem_Ici.mpr hγ₁)
        (mem_Ici.mpr hγ₂) ha hb hab
      simp only [smul_eq_mul] at hconv
      have hof : ENNReal.ofReal (focalLoss (a * γ₁ + b * γ₂) (Q x).toReal) ≤
          ENNReal.ofReal a * ENNReal.ofReal (focalLoss γ₁ (Q x).toReal) +
            ENNReal.ofReal b * ENNReal.ofReal (focalLoss γ₂ (Q x).toReal) :=
        (ENNReal.ofReal_le_ofReal hconv).trans_eq (by
          rw [ENNReal.ofReal_add (mul_nonneg ha (focalLoss_nonneg hq_pos hq_le1))
            (mul_nonneg hb (focalLoss_nonneg hq_pos hq_le1)),
            ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb])
      calc P x * ENNReal.ofReal (focalLoss (a * γ₁ + b * γ₂) (Q x).toReal)
          ≤ P x * (ENNReal.ofReal a * ENNReal.ofReal (focalLoss γ₁ (Q x).toReal) +
              ENNReal.ofReal b * ENNReal.ofReal (focalLoss γ₂ (Q x).toReal)) :=
            mul_le_mul_of_nonneg_left hof zero_le
        _ = ENNReal.ofReal a * (P x * ENNReal.ofReal (focalLoss γ₁ (Q x).toReal)) +
              ENNReal.ofReal b * (P x * ENNReal.ofReal (focalLoss γ₂ (Q x).toReal)) := by ring
  · rw [focalEntropy_eq_top_of_not_support_subset _ hsub,
      focalEntropy_eq_top_of_not_support_subset γ₁ hsub,
      focalEntropy_eq_top_of_not_support_subset γ₂ hsub]
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne', top_add]
    · have hb1 : b = 1 := by linarith
      subst hb1; simp

/-- When $H(P_X, Q_X) < \infty$, the real-valued function $\gamma \mapsto H_\gamma(P_X, Q_X)$
is convex on $[0, \infty)$. -/
theorem focalEntropy_convexOn_gamma {X : Type*} {P Q : PMF X}
    (hce : InformationTheory.pmfCrossEntropy P Q < ⊤) :
    ConvexOn ℝ (Ici 0) (fun γ ↦ (focalEntropy γ P Q).toReal) := by
  refine ⟨convex_Ici 0, fun γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hfin₁ := (focalEntropy_le_crossEntropy hγ₁ P Q).trans_lt hce
  have hfin₂ := (focalEntropy_le_crossEntropy hγ₂ P Q).trans_lt hce
  have hrhs_ne_top :
      ENNReal.ofReal a * focalEntropy γ₁ P Q + ENNReal.ofReal b * focalEntropy γ₂ P Q ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₂.ne⟩
  have htoReal := ENNReal.toReal_mono hrhs_ne_top
    (focalEntropy_convex_gamma_ennreal P Q hγ₁ hγ₂ ha hb hab)
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₂.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] at htoReal

/-! ### Asymptotics as $\gamma \to \infty$ and Finiteness Equivalence -/

/-- Large-$\gamma$ supremum limit: whenever $P_X \ll Q_X$ and $H(P_X, Q_X) < \infty$,
$\lim_{\gamma \to \infty} H_\gamma(P_X, Q_X)^{1/\gamma} = \sup_{x \in \mathcal{S}} (1 - Q_X(x))$. -/
theorem tendsto_focalEntropy_rpow_inv_sSup {X : Type*} {P Q : PMF X}
    (hsub : P.support ⊆ Q.support) (hce : InformationTheory.pmfCrossEntropy P Q < ⊤) :
    Tendsto (fun γ : ℝ ↦ (focalEntropy γ P Q).toReal ^ (1 / γ)) atTop
      (𝓝 (sSup ((fun x ↦ 1 - (Q x).toReal) '' P.support))) := by
  set S_img : Set ℝ := (fun x ↦ 1 - (Q x).toReal) '' P.support
  set M : ℝ := sSup S_img
  have hne : S_img.Nonempty := P.support_nonempty.image _
  have hbdd : BddAbove S_img :=
    ⟨1, by rintro _ ⟨x, _, rfl⟩; linarith [ENNReal.toReal_nonneg (a := Q x)]⟩
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := P.support_nonempty
    exact le_trans (sub_nonneg.mpr (pmf_toReal_le_one Q x₀)) (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  have hfin_γ : ∀ γ : ℝ, 0 ≤ γ → focalEntropy γ P Q < ⊤ :=
    fun γ hγ ↦ (focalEntropy_le_crossEntropy hγ P Q).trans_lt hce
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hzero : (focalEntropy γ P Q).toReal = 0 := by
      rw [toReal_focalEntropy_of_lt_top (hfin_γ γ hγ.le), focalEntropyReal_def]
      have hall0 : ∀ x : X, (P x).toReal * focalLoss γ (Q x).toReal = 0 := fun x ↦ by
        by_cases hx : x ∈ P.support
        · have hle : 1 - (Q x).toReal ≤ M := le_csSup hbdd ⟨x, hx, rfl⟩
          have hge : 0 ≤ 1 - (Q x).toReal := sub_nonneg.mpr (pmf_toReal_le_one Q x)
          have hq1 : (Q x).toReal = 1 := by linarith
          simp [hq1, focalLoss_one]
        · rw [(P.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero, zero_mul]
      simp_rw [hall0]; exact tsum_zero
    rw [hzero, Real.zero_rpow (one_div_pos.mpr hγ).ne', ← hM0]
  · set C : ℝ := (InformationTheory.pmfCrossEntropy P Q).toReal
    have hce0 : focalEntropy 0 P Q < ⊤ := by rwa [focalEntropy_zero]
    have hsumm0 : Summable (fun x : X ↦ (P x).toReal * logLoss (Q x).toReal) := by
      simpa only [focalLoss_zero] using (focalEntropy_lt_top_iff P Q).mp hce0 |>.2
    have hC_eq : C = ∑' x : X, (P x).toReal * logLoss (Q x).toReal := by
      dsimp only [C]; rw [← focalEntropy_zero, toReal_focalEntropy_of_lt_top hce0,
        focalEntropyReal_def]; simp_rw [focalLoss_zero]
    have hC_pos : 0 < C := by
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := exists_lt_of_lt_csSup hne hM_pos
      have hterm_pos : 0 < (P x₀).toReal * logLoss (Q x₀).toReal := mul_pos
        (pmf_toReal_pos_of_mem_support hx₀)
        (logLoss_pos (ENNReal.toReal_pos (hsub hx₀) (Q.apply_ne_top x₀)) (by linarith))
      rw [hC_eq]; exact hterm_pos.trans_le (hsumm0.le_tsum x₀ fun x _ ↦ by
        simpa only [focalLoss_zero] using focalEntropy_term_real_nonneg 0 P Q x)
    have h_ub : ∀ {γ : ℝ}, 0 < γ → (focalEntropy γ P Q).toReal ≤ C * M ^ γ := by
      intro γ hγ
      rw [toReal_focalEntropy_of_lt_top (hfin_γ γ hγ.le), focalEntropyReal_def, hC_eq,
        ← tsum_mul_right]
      refine ((focalEntropy_lt_top_iff P Q).mp (hfin_γ γ hγ.le)).2.tsum_le_tsum
        (fun x ↦ ?_) (hsumm0.mul_right (M ^ γ))
      by_cases hx : x ∈ P.support
      · have hqx_pos := ENNReal.toReal_pos (hsub hx) (Q.apply_ne_top x)
        have hqx_le1 := pmf_toReal_le_one Q x
        have hrpow := Real.rpow_le_rpow (sub_nonneg.mpr hqx_le1) (le_csSup hbdd ⟨x, hx, rfl⟩) hγ.le
        rw [focalLoss_def, ← logLoss_def]
        calc (P x).toReal * ((1 - (Q x).toReal) ^ γ * logLoss (Q x).toReal)
            ≤ (P x).toReal * (M ^ γ * logLoss (Q x).toReal) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hrpow (logLoss_nonneg hqx_pos hqx_le1))
              ENNReal.toReal_nonneg
          _ = (P x).toReal * logLoss (Q x).toReal * M ^ γ := by ring
      · rw [(P.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul]
    have h_one_div : Tendsto (fun γ : ℝ ↦ 1 / γ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · set r : ℝ := (max a 0 + M) / 2
      have hr_pos : 0 < r := by dsimp only [r]; linarith [le_max_right a 0, hM_pos]
      have hr_lt_M : r < M := by dsimp only [r]; linarith [max_lt ha hM_pos]
      obtain ⟨_, ⟨x_r, hx_r, rfl⟩, hx_r_gt⟩ := exists_lt_of_lt_csSup hne hr_lt_M
      set c_r : ℝ := (P x_r).toReal * logLoss (Q x_r).toReal
      have hc_r_pos : 0 < c_r := mul_pos (pmf_toReal_pos_of_mem_support hx_r)
        (logLoss_pos (ENNReal.toReal_pos (hsub hx_r) (Q.apply_ne_top x_r)) (by linarith))
      have hlim_lo : Tendsto (fun γ : ℝ ↦ c_r ^ (1 / γ) * r) atTop (𝓝 r) := by
        simpa using ((Real.continuousAt_const_rpow hc_r_pos.ne').tendsto.comp h_one_div).mul_const r
      have ha_lt_r : a < r := by dsimp only [r]; linarith [le_max_left a 0, hM_pos]
      filter_upwards [eventually_gt_atTop (0 : ℝ), hlim_lo.eventually (Ioi_mem_nhds ha_lt_r)]
        with γ hγ hγ_a
      have hterm_le :
          (P x_r).toReal * focalLoss γ (Q x_r).toReal ≤ (focalEntropy γ P Q).toReal := by
        rw [toReal_focalEntropy_of_lt_top (hfin_γ γ hγ.le), focalEntropyReal_def]
        exact ((focalEntropy_lt_top_iff P Q).mp (hfin_γ γ hγ.le)).2.le_tsum x_r
          fun x _ ↦ focalEntropy_term_real_nonneg γ P Q x
      have hrpow_le : c_r * r ^ γ ≤ (focalEntropy γ P Q).toReal := by
        calc c_r * r ^ γ
            ≤ c_r * (1 - (Q x_r).toReal) ^ γ := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hr_pos.le hx_r_gt.le hγ.le) hc_r_pos.le
          _ = (P x_r).toReal * focalLoss γ (Q x_r).toReal := by
              dsimp only [c_r]; rw [focalLoss_def, logLoss_def]; ring
          _ ≤ (focalEntropy γ P Q).toReal := hterm_le
      have hpow_inv : c_r ^ (1 / γ) * r ≤ (focalEntropy γ P Q).toReal ^ (1 / γ) := by
        calc c_r ^ (1 / γ) * r = (c_r * r ^ γ) ^ (1 / γ) := by
              rw [Real.mul_rpow hc_r_pos.le (Real.rpow_nonneg hr_pos.le γ),
                ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hγ.ne', Real.rpow_one]
          _ ≤ (focalEntropy γ P Q).toReal ^ (1 / γ) := Real.rpow_le_rpow
              (mul_nonneg hc_r_pos.le (Real.rpow_nonneg hr_pos.le γ)) hrpow_le
              (one_div_pos.mpr hγ).le
      exact hγ_a.trans_le hpow_inv
    · have hlim_hi : Tendsto (fun γ : ℝ ↦ C ^ (1 / γ) * M) atTop (𝓝 M) := by
        simpa using ((Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp h_one_div).mul_const M
      filter_upwards [eventually_gt_atTop (0 : ℝ), hlim_hi.eventually (Iio_mem_nhds hb)]
        with γ hγ hγ_b
      have hpow_inv : (focalEntropy γ P Q).toReal ^ (1 / γ) ≤ C ^ (1 / γ) * M := by
        calc (focalEntropy γ P Q).toReal ^ (1 / γ)
            ≤ (C * M ^ γ) ^ (1 / γ) :=
              Real.rpow_le_rpow ENNReal.toReal_nonneg (h_ub hγ) (one_div_pos.mpr hγ).le
          _ = C ^ (1 / γ) * M := by
              rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hM_nonneg γ),
                ← Real.rpow_mul hM_nonneg, mul_one_div_cancel hγ.ne', Real.rpow_one]
      exact hpow_inv.trans_lt hγ_b

/-- Large-$\gamma$ limit on finite support expressed as a finite maximum `Finset.sup'` over
`hS.toFinset` (Proposition 5, finite-support case). -/
theorem tendsto_focalEntropy_rpow_inv_finset_sup' {X : Type*} {P Q : PMF X}
    (hsub : P.support ⊆ Q.support) (hce : InformationTheory.pmfCrossEntropy P Q < ⊤)
    (hS : P.support.Finite) :
    Tendsto (fun γ : ℝ ↦ (focalEntropy γ P Q).toReal ^ (1 / γ)) atTop
      (𝓝 (hS.toFinset.sup' (hS.toFinset_nonempty.mpr P.support_nonempty)
        (fun x ↦ 1 - (Q x).toReal))) := by
  have heq : sSup ((fun x ↦ 1 - (Q x).toReal) '' P.support) =
      hS.toFinset.sup' (hS.toFinset_nonempty.mpr P.support_nonempty)
        (fun x ↦ 1 - (Q x).toReal) := by
    have hbdd : BddAbove ((fun x ↦ 1 - (Q x).toReal) '' P.support) := ⟨1, by
      rintro _ ⟨x, _, rfl⟩; linarith [ENNReal.toReal_nonneg (a := Q x)]⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (P.support_nonempty.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.le_sup' (fun x ↦ 1 - (Q x).toReal) (hS.mem_toFinset.mpr hx)
    · refine Finset.sup'_le _ _ fun x hx ↦ ?_
      exact le_csSup hbdd ⟨x, hS.mem_toFinset.mp hx, rfl⟩
  simpa only [← heq] using tendsto_focalEntropy_rpow_inv_sSup hsub hce

/-- Large-$\gamma$ limit on countably infinite support: when $P_X \ll Q_X$,
$H(P_X, Q_X) < \infty$, and $|\mathcal{S}| = \infty$,
$\lim_{\gamma \to \infty} H_\gamma(P_X, Q_X)^{1/\gamma} = 1$. -/
theorem tendsto_focalEntropy_rpow_inv_infinite {X : Type*} {P Q : PMF X}
    (hsub : P.support ⊆ Q.support) (hce : InformationTheory.pmfCrossEntropy P Q < ⊤)
    (hS : P.support.Infinite) :
    Tendsto (fun γ : ℝ ↦ (focalEntropy γ P Q).toReal ^ (1 / γ)) atTop (𝓝 1) := by
  have hlim := tendsto_focalEntropy_rpow_inv_sSup hsub hce
  suffices hM1 : sSup ((fun x ↦ 1 - (Q x).toReal) '' P.support) = 1 by rwa [hM1] at hlim
  set S_img : Set ℝ := (fun x ↦ 1 - (Q x).toReal) '' P.support
  have hne : S_img.Nonempty := P.support_nonempty.image _
  have hle1 : sSup S_img ≤ 1 := csSup_le hne (by
    rintro _ ⟨x, _, rfl⟩; linarith [ENNReal.toReal_nonneg (a := Q x)])
  refine le_antisymm hle1 ?_
  by_contra! hlt
  set δ : ℝ := (1 - sSup S_img) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hsub_fin : P.support ⊆ {x : X | δ ≤ |(Q x).toReal|} := by
    intro x hx
    have hbdd : BddAbove S_img := ⟨1, by
      rintro _ ⟨y, _, rfl⟩; linarith [ENNReal.toReal_nonneg (a := Q y)]⟩
    have hx_le : 1 - (Q x).toReal ≤ sSup S_img := le_csSup hbdd ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, abs_of_nonneg ENNReal.toReal_nonneg]
    dsimp only [δ]; linarith
  have hfin_set : {x : X | δ ≤ |(Q x).toReal|}.Finite := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (pmf_summable_toReal Q).tendsto_cofinite_zero.eventually (eventually_lt_nhds hδ)
  exact hS (hfin_set.subset hsub_fin)

/-- Finiteness equivalence: for $\gamma \ge 0$, $H_\gamma(P_X, Q_X) < \infty$ if and only if
$H(P_X, Q_X) < \infty$. -/
theorem focalEntropy_lt_top_iff_crossEntropy_lt_top {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    (P Q : PMF X) :
    focalEntropy γ P Q < ⊤ ↔ InformationTheory.pmfCrossEntropy P Q < ⊤ := by
  refine ⟨fun hfin ↦ ?_, fun hce ↦ (focalEntropy_le_crossEntropy hγ P Q).trans_lt hce⟩
  rw [← focalEntropy_zero P Q, focalEntropy_lt_top_iff P Q]
  obtain ⟨hsub, hsummγ⟩ := (focalEntropy_lt_top_iff P Q).mp hfin
  refine ⟨hsub, Summable.of_nonneg_of_le (focalEntropy_term_real_nonneg 0 P Q) (fun x ↦ ?_)
    ((hsummγ.mul_left ((2 : ℝ) ^ γ)).add ((pmf_summable_toReal P).mul_left (Real.log 2)))⟩
  by_cases hpx : P x = 0
  · simp [hpx]
  · have hqx : Q x ≠ 0 := hsub ((P.mem_support_iff x).mpr hpx)
    have hq_pos := ENNReal.toReal_pos hqx (Q.apply_ne_top x)
    have hq_le1 := pmf_toReal_le_one Q x
    have hp_nn : 0 ≤ (P x).toReal := ENNReal.toReal_nonneg
    rcases le_or_gt (Q x).toReal (1 / 2) with hq_half | hq_half
    · have hrpow_ge : (1 / 2 : ℝ) ^ γ ≤ (1 - (Q x).toReal) ^ γ :=
        Real.rpow_le_rpow (by norm_num) (by linarith) hγ
      have hpow_inv : (2 : ℝ) ^ γ * (1 / 2 : ℝ) ^ γ = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hfl : focalLoss 0 (Q x).toReal ≤ 2 ^ γ * focalLoss γ (Q x).toReal := by
        rw [focalLoss_zero, focalLoss_def, ← logLoss_def]
        calc logLoss (Q x).toReal
            = (2 : ℝ) ^ γ * ((1 / 2 : ℝ) ^ γ * logLoss (Q x).toReal) := by
              rw [← mul_assoc, hpow_inv, one_mul]
          _ ≤ (2 : ℝ) ^ γ * ((1 - (Q x).toReal) ^ γ * logLoss (Q x).toReal) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hrpow_ge (logLoss_nonneg hq_pos hq_le1))
                (Real.rpow_nonneg (by norm_num) γ)
      have h1 : (P x).toReal * focalLoss 0 (Q x).toReal ≤
          2 ^ γ * ((P x).toReal * focalLoss γ (Q x).toReal) := by
        calc (P x).toReal * focalLoss 0 (Q x).toReal
            ≤ (P x).toReal * (2 ^ γ * focalLoss γ (Q x).toReal) :=
              mul_le_mul_of_nonneg_left hfl hp_nn
          _ = 2 ^ γ * ((P x).toReal * focalLoss γ (Q x).toReal) := by ring
      linarith [mul_nonneg (Real.log_nonneg one_le_two) hp_nn]
    · have hlog_le : focalLoss 0 (Q x).toReal ≤ Real.log 2 := by
        rw [focalLoss_zero, logLoss_def]
        exact Real.log_le_log (one_div_pos.mpr hq_pos)
          ((one_div_le hq_pos (by norm_num)).mpr hq_half.le)
      have h1 : 0 ≤ 2 ^ γ * ((P x).toReal * focalLoss γ (Q x).toReal) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) γ)
          (mul_nonneg hp_nn (focalLoss_nonneg hq_pos hq_le1))
      have h2 : (P x).toReal * focalLoss 0 (Q x).toReal ≤ Real.log 2 * (P x).toReal := by
        calc (P x).toReal * focalLoss 0 (Q x).toReal
            ≤ (P x).toReal * Real.log 2 := mul_le_mul_of_nonneg_left hlog_le hp_nn
          _ = Real.log 2 * (P x).toReal := mul_comm _ _
      linarith

/-- Self focal-entropy finiteness equivalence: for $\gamma \ge 0$, $H_\gamma(P_X, P_X) < \infty$
if and only if $H(P_X) < \infty$. -/
theorem focalEntropy_self_lt_top_iff {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    focalEntropy γ P P < ⊤ ↔ InformationTheory.pmfShannonEntropy P < ⊤ := by
  rw [focalEntropy_lt_top_iff_crossEntropy_lt_top hγ P P, InformationTheory.pmfCrossEntropy_self]

/-! ### Derivatives in $\gamma$ (Appendix B.1) -/

private lemma hasDerivAt_focalLoss_gamma {p : ℝ} (hp1 : p < 1) (γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ focalLoss t p) (Real.log (1 - p) * focalLoss γ p) γ := by
  have hsub : 0 < 1 - p := sub_pos.mpr hp1
  have hrpow : HasDerivAt (fun t : ℝ ↦ (1 - p) ^ t) ((1 - p) ^ γ * Real.log (1 - p)) γ := by
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log (1 - p)) (Real.log (1 - p)) γ := by
      simpa using (hasDerivAt_id γ).mul_const (Real.log (1 - p))
    refine (hd.exp.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t; rw [Real.rpow_def_of_pos hsub, mul_comm]
    · rw [Real.rpow_def_of_pos hsub, mul_comm (Real.log (1 - p)) γ]
  refine (hrpow.mul_const (Real.log (1 / p))).congr_deriv ?_
  rw [focalLoss_def]; ring

private lemma pmf_toReal_eq_one_of_subsingleton {X : Type*} {Q : PMF X}
    (hss : Q.support.Subsingleton) {x : X} (hx : x ∈ Q.support) : (Q x).toReal = 1 := by
  have h1 := pmf_tsum_toReal Q
  rw [tsum_eq_single x fun y hy ↦ by
    have hny : y ∉ Q.support := fun hy' ↦ hy (hss hy' hx)
    rw [(Q.apply_eq_zero_iff y).mpr hny, ENNReal.toReal_zero]] at h1
  exact h1

private lemma pmf_one_sub_ge_pos_of_nontrivial {X : Type*} {Q : PMF X}
    (hnt : Q.support.Nontrivial) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x : X, δ ≤ 1 - (Q x).toReal := by
  have htend : Tendsto (fun x : X ↦ (Q x).toReal) cofinite (𝓝 0) :=
    (pmf_summable_toReal Q).tendsto_cofinite_zero
  have hfin : {x : X | (1 : ℝ) / 2 ≤ (Q x).toReal}.Finite := by
    have hev : ∀ᶠ x : X in cofinite, (Q x).toReal < 1 / 2 :=
      htend.eventually (Iio_mem_nhds (by norm_num))
    simpa only [Filter.eventually_cofinite, not_lt] using hev
  let F : Finset X := hfin.toFinset
  by_cases hF : F.Nonempty
  · let m : ℝ := F.inf' hF (fun x ↦ 1 - (Q x).toReal)
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff hF).mpr fun x _ ↦ sub_pos.mpr (pmf_toReal_lt_one_of_nontrivial hnt x)
    refine ⟨min (1 / 2) m, lt_min (by norm_num) hm_pos, (min_le_left _ _).trans (by norm_num),
      fun x ↦ ?_⟩
    by_cases hx : x ∈ F
    · exact (min_le_right _ _).trans (Finset.inf'_le _ hx)
    · have hlt : (Q x).toReal < 1 / 2 := by
        have hnot : ¬ (1 : ℝ) / 2 ≤ (Q x).toReal := by simpa [F] using hx
        linarith
      exact (min_le_left _ _).trans (by linarith)
  · refine ⟨1 / 2, by norm_num, by norm_num, fun x ↦ ?_⟩
    have hx : x ∉ F := fun hmem ↦ hF ⟨x, hmem⟩
    have hnot : ¬ (1 : ℝ) / 2 ≤ (Q x).toReal := by simpa [F] using hx
    linarith

private lemma hasDerivAt_focalEntropyReal_iter_gamma {X : Type*} {P Q : PMF X}
    (hce : InformationTheory.pmfCrossEntropy P Q < ⊤) (k : ℕ) (γ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' x : X,
        (P x).toReal * (Real.log (1 - (Q x).toReal)) ^ k * focalLoss t (Q x).toReal)
      (∑' x : X,
        (P x).toReal * (Real.log (1 - (Q x).toReal)) ^ (k + 1) * focalLoss γ (Q x).toReal) γ := by
  have hce0 : focalEntropy 0 P Q < ⊤ := by rwa [focalEntropy_zero]
  obtain ⟨hsub, hsumm0⟩ := (focalEntropy_lt_top_iff P Q).mp hce0
  rcases Q.support.subsingleton_or_nontrivial with hss | hnt
  · have hzero : ∀ (m : ℕ) (t : ℝ) (x : X),
        (P x).toReal * (Real.log (1 - (Q x).toReal)) ^ m * focalLoss t (Q x).toReal = 0 := by
      intro m t x
      by_cases hpx : P x = 0
      · simp [hpx]
      · have hq1 := pmf_toReal_eq_one_of_subsingleton hss (hsub ((P.mem_support_iff x).mpr hpx))
        rw [hq1, focalLoss_one, mul_zero]
    simpa [hzero] using hasDerivAt_const γ (0 : ℝ)
  · obtain ⟨δ, hδ_pos, hδ_le1, hδ_le⟩ := pmf_one_sub_ge_pos_of_nontrivial hnt
    let C : ℝ := max 1 (δ ^ (γ - 1))
    let L : ℝ := -Real.log δ
    have hL_nonneg : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos hδ_pos.le hδ_le1)
    have hbound : ∀ (m : ℕ) (x : X) {t : ℝ}, t ∈ Metric.ball γ 1 →
        ‖(P x).toReal * (Real.log (1 - (Q x).toReal)) ^ m * focalLoss t (Q x).toReal‖ ≤
          (L ^ m * C) * ((P x).toReal * focalLoss 0 (Q x).toReal) := by
      intro m x t ht
      by_cases hpx : P x = 0
      · simp [hpx]
      · have hxp : x ∈ P.support := (P.mem_support_iff x).mpr hpx
        have hq_pos : 0 < (Q x).toReal := ENNReal.toReal_pos (hsub hxp) (Q.apply_ne_top x)
        have hq_lt1 : (Q x).toReal < 1 := pmf_toReal_lt_one_of_nontrivial hnt x
        have h1sub_pos : 0 < 1 - (Q x).toReal := sub_pos.mpr hq_lt1
        have h1sub_le1 : 1 - (Q x).toReal ≤ 1 := by linarith
        have hγt : γ - 1 ≤ t := by
          have habs : |t - γ| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          linarith [(abs_lt.mp habs).1]
        have hrpow_le : (1 - (Q x).toReal) ^ t ≤ C := by
          rcases le_or_gt 0 t with ht0 | ht0
          · exact (Real.rpow_le_one h1sub_pos.le h1sub_le1 ht0).trans (le_max_left _ _)
          · exact ((Real.rpow_le_rpow_of_nonpos hδ_pos (hδ_le x) ht0.le).trans
              (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hγt)).trans (le_max_right _ _)
        have hlog_abs : |Real.log (1 - (Q x).toReal)| ≤ L := by
          rw [abs_of_nonpos (Real.log_nonpos h1sub_pos.le h1sub_le1)]
          exact neg_le_neg (Real.log_le_log hδ_pos (hδ_le x))
        have hfl0_nonneg : 0 ≤ focalLoss 0 (Q x).toReal := focalLoss_nonneg hq_pos hq_lt1.le
        have hfl_nonneg : 0 ≤ focalLoss t (Q x).toReal := focalLoss_nonneg hq_pos hq_lt1.le
        have hfl_le : focalLoss t (Q x).toReal ≤ C * focalLoss 0 (Q x).toReal := by
          rw [focalLoss_def, focalLoss_zero, logLoss_def]
          exact mul_le_mul_of_nonneg_right hrpow_le
            (by simpa [focalLoss_zero, logLoss_def] using hfl0_nonneg)
        have hpow_le : |Real.log (1 - (Q x).toReal)| ^ m ≤ L ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) hlog_abs m
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg hfl_nonneg]
        calc (P x).toReal * |Real.log (1 - (Q x).toReal)| ^ m * focalLoss t (Q x).toReal
            ≤ (P x).toReal * L ^ m * (C * focalLoss 0 (Q x).toReal) := by
              refine mul_le_mul ?_ hfl_le hfl_nonneg
                (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hL_nonneg m))
              exact mul_le_mul_of_nonneg_left hpow_le ENNReal.toReal_nonneg
          _ = (L ^ m * C) * ((P x).toReal * focalLoss 0 (Q x).toReal) := by ring
    refine hasDerivAt_tsum_of_isPreconnected (u := fun x : X ↦
        (L ^ (k + 1) * C) * ((P x).toReal * focalLoss 0 (Q x).toReal))
      (hsumm0.mul_left _) Metric.isOpen_ball (convex_ball γ 1).isPreconnected
      (fun x t _ ↦ ?_) (fun x t ht ↦ hbound (k + 1) x ht)
      (Metric.mem_ball_self zero_lt_one) ?_ (Metric.mem_ball_self zero_lt_one)
    · have hq_lt1 := pmf_toReal_lt_one_of_nontrivial hnt x
      refine ((hasDerivAt_focalLoss_gamma hq_lt1 t).const_mul
        ((P x).toReal * (Real.log (1 - (Q x).toReal)) ^ k)).congr_deriv ?_
      ring
    · exact Summable.of_norm_bounded (hsumm0.mul_left (L ^ k * C))
        fun x ↦ hbound k x (Metric.mem_ball_self zero_lt_one)

/-- First derivative of $\gamma \mapsto H_{\gamma,\mathbb{R}}(P_X, Q_X)$ under finite
cross-entropy $H(P_X, Q_X) < \infty$: $\frac{\mathrm{d}}{\mathrm{d}\gamma}
H_{\gamma,\mathbb{R}}(P_X, Q_X) = \sum_{x} P_X(x) \log(1 - Q_X(x)) \mathsf{L}_\gamma(Q_X(x))$. -/
theorem hasDerivAt_focalEntropyReal_gamma {X : Type*} {P Q : PMF X}
    (hce : InformationTheory.pmfCrossEntropy P Q < ⊤) (γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ focalEntropyReal t P Q)
      (∑' x : X, (P x).toReal * Real.log (1 - (Q x).toReal) * focalLoss γ (Q x).toReal) γ := by
  simpa [focalEntropyReal_def] using hasDerivAt_focalEntropyReal_iter_gamma hce 0 γ

/-- Nonpositivity of the first $\gamma$-derivative of focal-entropy. -/
theorem focalEntropyRealDeriv_gamma_nonpos {X : Type*} {P Q : PMF X}
    (hsub : P.support ⊆ Q.support) (γ : ℝ) :
    (∑' x : X, (P x).toReal * Real.log (1 - (Q x).toReal) * focalLoss γ (Q x).toReal) ≤ 0 := by
  by_cases hsumm : Summable (fun x : X ↦
      (P x).toReal * Real.log (1 - (Q x).toReal) * focalLoss γ (Q x).toReal)
  · rw [← tsum_zero]
    refine hsumm.tsum_le_tsum (fun x ↦ ?_) summable_zero
    by_cases hpx : P x = 0
    · simp [hpx]
    · have hxp : x ∈ P.support := (P.mem_support_iff x).mpr hpx
      have hqx_pos := ENNReal.toReal_pos (hsub hxp) (Q.apply_ne_top x)
      have hqx_le1 := pmf_toReal_le_one Q x
      have hlog : Real.log (1 - (Q x).toReal) ≤ 0 :=
        Real.log_nonpos (sub_nonneg.mpr hqx_le1) (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hlog)
        (focalLoss_nonneg hqx_pos hqx_le1)
  · rw [tsum_eq_zero_of_not_summable hsumm]

/-- Second derivative of $\gamma \mapsto H_{\gamma,\mathbb{R}}(P_X, Q_X)$ under finite
cross-entropy $H(P_X, Q_X) < \infty$: $\frac{\mathrm{d}^2}{\mathrm{d}\gamma^2}
H_{\gamma,\mathbb{R}}(P_X, Q_X) =
\sum_{x} P_X(x) (\log(1 - Q_X(x)))^2 \mathsf{L}_\gamma(Q_X(x))$. -/
theorem hasDerivAt_focalEntropyRealDeriv_gamma {X : Type*} {P Q : PMF X}
    (hce : InformationTheory.pmfCrossEntropy P Q < ⊤) (γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        ∑' x : X, (P x).toReal * Real.log (1 - (Q x).toReal) * focalLoss t (Q x).toReal)
      (∑' x : X,
        (P x).toReal * (Real.log (1 - (Q x).toReal)) ^ 2 * focalLoss γ (Q x).toReal) γ := by
  simpa using hasDerivAt_focalEntropyReal_iter_gamma hce 1 γ

/-- Nonnegativity of the second $\gamma$-derivative of focal-entropy. -/
theorem focalEntropyRealSecondDeriv_gamma_nonneg {X : Type*} {P Q : PMF X}
    (hsub : P.support ⊆ Q.support) (γ : ℝ) :
    0 ≤ (∑' x : X,
      (P x).toReal * (Real.log (1 - (Q x).toReal)) ^ 2 * focalLoss γ (Q x).toReal) := by
  refine tsum_nonneg fun x ↦ ?_
  by_cases hpx : P x = 0
  · simp [hpx]
  · have hxp : x ∈ P.support := (P.mem_support_iff x).mpr hpx
    have hqx_pos := ENNReal.toReal_pos (hsub hxp) (Q.apply_ne_top x)
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (focalLoss_nonneg hqx_pos (pmf_toReal_le_one Q x))

/-! ### Weak Lower Semicontinuity and Convexity in $Q$ (Proposition 7 & Remark 1) -/

private lemma focalLoss_liminf_le_of_tendsto {γ p : ℝ} (hγ : 0 ≤ γ) (hp : 0 < p) (hp1 : p ≤ 1)
    {u : ℕ → ℝ} (hu_le : ∀ n, u n ≤ 1) (hu_lim : Tendsto u atTop (𝓝 p)) :
    ENNReal.ofReal (focalLoss γ p) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (focalLoss γ (u n))) atTop := by
  have hev : ∀ᶠ n in atTop, 0 < u n := hu_lim.eventually (Ioi_mem_nhds hp)
  have hcont : ContinuousWithinAt (fun q : ℝ ↦ ENNReal.ofReal (focalLoss γ q)) (Ioc 0 1) p :=
    (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((continuousOn_focalLoss hγ) p ⟨hp, hp1⟩))
  have hmem : ∀ᶠ n in atTop, u n ∈ Ioc 0 1 := by
    filter_upwards [hev] with n hn; exact ⟨hn, hu_le n⟩
  have htend : Tendsto (fun n ↦ ENNReal.ofReal (focalLoss γ (u n))) atTop
      (𝓝 (ENNReal.ofReal (focalLoss γ p))) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim hmem)
  exact htend.liminf_eq.ge

/-- Weak lower semicontinuity of $Q \mapsto H_\gamma(P_X, Q)$ under pointwise convergence
$Q_n(x) \to Q(x)$ for all $x \in \mathcal{X}$. -/
theorem focalEntropy_liminf_le {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P Q : PMF X)
    (Qn : ℕ → PMF X) (hconv : ∀ x : X, Tendsto (fun n ↦ Qn n x) atTop (𝓝 (Q x))) :
    focalEntropy γ P Q ≤ Filter.liminf (fun n ↦ focalEntropy γ P (Qn n)) atTop := by
  by_cases hsub : P.support ⊆ Q.support
  · rw [focalEntropy_eq_tsum_of_support_subset γ hsub]
    let g : ℕ → X → ℝ≥0∞ := fun n x ↦ P x * ENNReal.ofReal (focalLoss γ (Qn n x).toReal)
    calc ∑' x : X, P x * ENNReal.ofReal (focalLoss γ (Q x).toReal)
        ≤ ∑' x : X, Filter.liminf (fun n ↦ g n x) atTop := by
          refine tsum_le_tsum fun x ↦ ?_
          by_cases hpx : P x = 0
          · simp [g, hpx]
          · have hxp : x ∈ P.support := (P.mem_support_iff x).mpr hpx
            have hqx : Q x ≠ 0 := hsub hxp
            have hqx_pos := ENNReal.toReal_pos hqx (Q.apply_ne_top x)
            have hqx_le1 := pmf_toReal_le_one Q x
            have htoReal : Tendsto (fun n ↦ (Qn n x).toReal) atTop (𝓝 (Q x).toReal) :=
              (ENNReal.continuousAt_toReal (Q.apply_ne_top x)).tendsto.comp (hconv x)
            have hterm := focalLoss_liminf_le_of_tendsto hγ hqx_pos hqx_le1
              (fun n ↦ pmf_toReal_le_one (Qn n) x) htoReal
            have hlim_mul := ENNReal.le_liminf_mul (f := atTop)
              (u := fun _ : ℕ ↦ P x) (v := fun n ↦ ENNReal.ofReal (focalLoss γ (Qn n x).toReal))
            rw [Filter.liminf_const] at hlim_mul
            exact (mul_le_mul_of_nonneg_left hterm zero_le).trans hlim_mul
      _ ≤ Filter.liminf (fun n ↦ ∑' x : X, g n x) atTop := ennreal_tsum_liminf_le g
      _ ≤ Filter.liminf (fun n ↦ focalEntropy γ P (Qn n)) atTop := by
          refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
          by_cases hsub_n : P.support ⊆ (Qn n).support
          · rw [focalEntropy_eq_tsum_of_support_subset γ hsub_n]
          · rw [focalEntropy_eq_top_of_not_support_subset γ hsub_n]; exact le_top
  · obtain ⟨x₀, hx₀p, hx₀q⟩ := Set.not_subset.mp hsub
    have hpx₀ : P x₀ ≠ 0 := (P.mem_support_iff x₀).mp hx₀p
    have hpx₀_pos : 0 < (P x₀).toReal := pmf_toReal_pos_of_mem_support hx₀p
    have hqx₀ : Q x₀ = 0 := (Q.apply_eq_zero_iff x₀).mpr hx₀q
    have htoReal : Tendsto (fun n ↦ (Qn n x₀).toReal) atTop (𝓝 0) := by
      have h0_ne : (0 : ℝ≥0∞) ≠ ⊤ := ENNReal.zero_ne_top
      have hconv₀ : Tendsto (fun n ↦ Qn n x₀) atTop (𝓝 0) := hqx₀ ▸ hconv x₀
      have hcomp : Tendsto (fun n ↦ (Qn n x₀).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
        (ENNReal.continuousAt_toReal h0_ne).tendsto.comp hconv₀
      simpa using hcomp
    have htop_ent : Tendsto (fun n ↦ focalEntropy γ P (Qn n)) atTop (𝓝 ⊤) := by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]; intro B
      let M : ℝ := (B : ℝ) / (P x₀).toReal + 1
      have hM_nn : 0 ≤ M :=
        add_nonneg (div_nonneg B.2 hpx₀_pos.le) zero_le_one
      have hhalf : ∀ᶠ n in atTop, (Qn n x₀).toReal ≤ 1 / 2 :=
        htoReal.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hsmall : ∀ᶠ n in atTop, (Qn n x₀).toReal < Real.exp (-M * 2 ^ γ) :=
        htoReal.eventually (Iio_mem_nhds (Real.exp_pos _))
      filter_upwards [hhalf, hsmall] with n hn_half hn_exp
      by_cases hqn0 : Qn n x₀ = 0
      · have hnot_sub : ¬ P.support ⊆ (Qn n).support := fun hsub_n ↦
          ((Qn n).mem_support_iff x₀).mp (hsub_n hx₀p) hqn0
        rw [focalEntropy_eq_top_of_not_support_subset γ hnot_sub]
        exact ENNReal.coe_lt_top
      · have hn_pos : 0 < (Qn n x₀).toReal :=
          ENNReal.toReal_pos hqn0 ((Qn n).apply_ne_top x₀)
        have hlog_gt : M * 2 ^ γ < Real.log (1 / (Qn n x₀).toReal) := by
          rw [one_div, Real.log_inv, lt_neg]
          exact (Real.log_lt_iff_lt_exp hn_pos).mpr (by convert hn_exp using 2; ring)
        have hrpow : (1 / 2 : ℝ) ^ γ ≤ (1 - (Qn n x₀).toReal) ^ γ :=
          Real.rpow_le_rpow (by norm_num) (by linarith) hγ
        have hpow_inv : (2 : ℝ) ^ γ * (1 / 2 : ℝ) ^ γ = 1 := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have hfl_gt : (B : ℝ) / (P x₀).toReal < focalLoss γ (Qn n x₀).toReal := by
          rw [focalLoss_def]
          have h1 : M = M * 2 ^ γ * (1 / 2 : ℝ) ^ γ := by
            rw [mul_assoc, hpow_inv, mul_one]
          have h2 : M * 2 ^ γ * (1 / 2 : ℝ) ^ γ <
              (1 - (Qn n x₀).toReal) ^ γ * Real.log (1 / (Qn n x₀).toReal) := by
            calc M * 2 ^ γ * (1 / 2 : ℝ) ^ γ
                ≤ M * 2 ^ γ * (1 - (Qn n x₀).toReal) ^ γ :=
                  mul_le_mul_of_nonneg_left hrpow
                    (mul_nonneg hM_nn (Real.rpow_nonneg (by norm_num) γ))
              _ < Real.log (1 / (Qn n x₀).toReal) * (1 - (Qn n x₀).toReal) ^ γ :=
                  mul_lt_mul_of_pos_right hlog_gt (Real.rpow_pos_of_pos (by linarith) γ)
              _ = (1 - (Qn n x₀).toReal) ^ γ * Real.log (1 / (Qn n x₀).toReal) := mul_comm _ _
          dsimp only [M] at h1
          linarith
        have hprod_gt : (B : ℝ) < (P x₀).toReal * focalLoss γ (Qn n x₀).toReal := by
          have := (div_lt_iff₀ hpx₀_pos).mp hfl_gt
          linarith
        have hterm_gt : (B : ℝ≥0∞) < P x₀ * ENNReal.ofReal (focalLoss γ (Qn n x₀).toReal) := by
          have hcoe : (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := ENNReal.ofReal_coe_nnreal.symm
          have hmul : P x₀ * ENNReal.ofReal (focalLoss γ (Qn n x₀).toReal) =
              ENNReal.ofReal ((P x₀).toReal * focalLoss γ (Qn n x₀).toReal) := by
            have hpx₀_ne : P x₀ ≠ ⊤ := P.apply_ne_top x₀
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hpx₀_ne]
          rw [hcoe, hmul]
          exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg B.2 |>.mpr hprod_gt
        by_cases hsub_n : P.support ⊆ (Qn n).support
        · rw [focalEntropy_eq_tsum_of_support_subset γ hsub_n]
          exact hterm_gt.trans_le
            (le_tsum (fun x ↦ P x * ENNReal.ofReal (focalLoss γ (Qn n x).toReal)) x₀)
        · rw [focalEntropy_eq_top_of_not_support_subset γ hsub_n]
          exact ENNReal.coe_lt_top
    rw [focalEntropy_eq_top_of_not_support_subset γ hsub, htop_ent.liminf_eq]

/-- Canonical `ProbabilityMeasure` associated to a `PMF`. -/
def pmfProbabilityMeasure {X : Type*} [MeasurableSpace X] (P : PMF X) : ProbabilityMeasure X :=
  ⟨P.toMeasure, inferInstance⟩

/-- Weak lower semicontinuity of $Q \mapsto H_\gamma(P_X, Q)$ under weak convergence of
`ProbabilityMeasure`s on a discrete topological space. -/
theorem focalEntropy_liminf_le_of_tendsto_measure {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] {γ : ℝ} (hγ : 0 ≤ γ)
    (P Q : PMF X) (Qn : ℕ → PMF X)
    (hweak : Tendsto (fun n ↦ pmfProbabilityMeasure (Qn n))
      atTop (𝓝 (pmfProbabilityMeasure Q))) :
    focalEntropy γ P Q ≤ Filter.liminf (fun n ↦ focalEntropy γ P (Qn n)) atTop := by
  refine focalEntropy_liminf_le hγ P Q Qn fun x ↦ ?_
  let f : X →ᵇ ℝ≥0 :=
    ⟨⟨Set.indicator {x} (fun _ ↦ (1 : ℝ≥0)), continuous_of_discreteTopology⟩, 1, fun y z ↦ by
      classical
      by_cases hy : y = x <;> by_cases hz : z = x <;> simp [NNReal.dist_eq, hy, hz]⟩
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hweak) f
  have hlin_eq : ∀ R : PMF X,
      (∫⁻ y, (f y : ℝ≥0∞) ∂(pmfProbabilityMeasure R : Measure X)) = R x := by
    intro R
    have hcoe : (fun y : X ↦ (f y : ℝ≥0∞)) = Set.indicator {x} (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext y; classical by_cases hy : y = x <;> simp [f, hy]
    change (∫⁻ y, (f y : ℝ≥0∞) ∂R.toMeasure) = R x
    rw [hcoe, lintegral_indicator_const (measurableSet_singleton x) (1 : ℝ≥0∞), one_mul,
      R.toMeasure_apply_singleton x (measurableSet_singleton x)]
  simpa only [hlin_eq] using hlim

/-- Convexity of $Q \mapsto H_\gamma(P_X, Q)$ in $\mathbb{R}_{\ge 0}^\infty$ for all
$\gamma \ge 0$. -/
theorem focalEntropy_convex_right {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P Q₁ Q₂ : PMF X)
    {a b : ℝ≥0} (hab : a + b = 1) :
    focalEntropy γ P (Q₁.mix hab Q₂) ≤
      (a : ℝ≥0∞) * focalEntropy γ P Q₁ + (b : ℝ≥0∞) * focalEntropy γ P Q₂ := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ a) with rfl | ha_pos
  · have hb1 : b = 1 := by simpa using hab
    subst hb1
    have hmix : Q₁.mix hab Q₂ = Q₂ := by ext x; simp
    simp [hmix]
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ b) with rfl | hb_pos
    · have ha1 : a = 1 := by simpa using hab
      subst ha1
      have hmix : Q₁.mix hab Q₂ = Q₁ := by ext x; simp
      simp [hmix]
    · by_cases hsub₁ : P.support ⊆ Q₁.support
      · by_cases hsub₂ : P.support ⊆ Q₂.support
        · have hsub_mix : P.support ⊆ (Q₁.mix hab Q₂).support := by
            rw [PMF.support_mix ha_pos hb_pos hab]; exact hsub₁.trans subset_union_left
          rw [focalEntropy_eq_tsum_of_support_subset γ hsub_mix,
            focalEntropy_eq_tsum_of_support_subset γ hsub₁,
            focalEntropy_eq_tsum_of_support_subset γ hsub₂,
            ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
          refine tsum_le_tsum fun x ↦ ?_
          by_cases hpx : P x = 0
          · simp [hpx]
          · have hxp : x ∈ P.support := (P.mem_support_iff x).mpr hpx
            have hq₁_pos := ENNReal.toReal_pos (hsub₁ hxp) (Q₁.apply_ne_top x)
            have hq₂_pos := ENNReal.toReal_pos (hsub₂ hxp) (Q₂.apply_ne_top x)
            have hq₁_le1 := pmf_toReal_le_one Q₁ x
            have hq₂_le1 := pmf_toReal_le_one Q₂ x
            have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
            have hconv := (focalLoss_strictConvexOn hγ).convexOn.2
              ⟨hq₁_pos, hq₁_le1⟩ ⟨hq₂_pos, hq₂_le1⟩ (NNReal.coe_nonneg a)
              (NNReal.coe_nonneg b) hab_real
            simp only [smul_eq_mul] at hconv
            have hmix_toReal : (Q₁.mix hab Q₂ x).toReal =
                (a : ℝ) * (Q₁ x).toReal + (b : ℝ) * (Q₂ x).toReal := by
              rw [PMF.mix_apply, ENNReal.toReal_add
                (ENNReal.mul_ne_top ENNReal.coe_ne_top (Q₁.apply_ne_top x))
                (ENNReal.mul_ne_top ENNReal.coe_ne_top (Q₂.apply_ne_top x)),
                ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
            have hof : ENNReal.ofReal (focalLoss γ (Q₁.mix hab Q₂ x).toReal) ≤
                (a : ℝ≥0∞) * ENNReal.ofReal (focalLoss γ (Q₁ x).toReal) +
                  (b : ℝ≥0∞) * ENNReal.ofReal (focalLoss γ (Q₂ x).toReal) := by
              rw [hmix_toReal]
              refine (ENNReal.ofReal_le_ofReal hconv).trans_eq ?_
              rw [ENNReal.ofReal_add
                (mul_nonneg (NNReal.coe_nonneg a) (focalLoss_nonneg hq₁_pos hq₁_le1))
                (mul_nonneg (NNReal.coe_nonneg b) (focalLoss_nonneg hq₂_pos hq₂_le1)),
                ENNReal.ofReal_mul (NNReal.coe_nonneg a), ENNReal.ofReal_mul (NNReal.coe_nonneg b),
                ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
            calc P x * ENNReal.ofReal (focalLoss γ (Q₁.mix hab Q₂ x).toReal)
                ≤ P x * ((a : ℝ≥0∞) * ENNReal.ofReal (focalLoss γ (Q₁ x).toReal) +
                    (b : ℝ≥0∞) * ENNReal.ofReal (focalLoss γ (Q₂ x).toReal)) :=
                  mul_le_mul_of_nonneg_left hof zero_le
              _ = (a : ℝ≥0∞) * (P x * ENNReal.ofReal (focalLoss γ (Q₁ x).toReal)) +
                    (b : ℝ≥0∞) * (P x * ENNReal.ofReal (focalLoss γ (Q₂ x).toReal)) := by ring
        · rw [focalEntropy_eq_top_of_not_support_subset γ hsub₂,
            ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb_pos.ne'), add_top]
          exact le_top
      · rw [focalEntropy_eq_top_of_not_support_subset γ hsub₁,
          ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha_pos.ne'), top_add]
        exact le_top

/-- Convexity of $Q \mapsto H_{\gamma,\mathbb{R}}(P_X, Q)$ when $H_\gamma(P_X, Q_1) < \infty$
and $H_\gamma(P_X, Q_2) < \infty$. -/
theorem focalEntropyReal_convex_right {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P Q₁ Q₂ : PMF X)
    {a b : ℝ≥0} (hab : a + b = 1) (hfin₁ : focalEntropy γ P Q₁ < ⊤)
    (hfin₂ : focalEntropy γ P Q₂ < ⊤) :
    focalEntropyReal γ P (Q₁.mix hab Q₂) ≤
      (a : ℝ) * focalEntropyReal γ P Q₁ + (b : ℝ) * focalEntropyReal γ P Q₂ := by
  have hrhs_ne_top :
      (a : ℝ≥0∞) * focalEntropy γ P Q₁ + (b : ℝ≥0∞) * focalEntropy γ P Q₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁.ne,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂.ne⟩
  have hfin_mix : focalEntropy γ P (Q₁.mix hab Q₂) < ⊤ :=
    (focalEntropy_convex_right hγ P Q₁ Q₂ hab).trans_lt (lt_top_iff_ne_top.mpr hrhs_ne_top)
  have htoReal := ENNReal.toReal_mono hrhs_ne_top (focalEntropy_convex_right hγ P Q₁ Q₂ hab)
  rwa [toReal_focalEntropy_of_lt_top hfin_mix,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁.ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    toReal_focalEntropy_of_lt_top hfin₁, toReal_focalEntropy_of_lt_top hfin₂] at htoReal

/-- Strict convexity of $Q \mapsto H_{\gamma,\mathbb{R}}(P_X, Q)$ over distributions supported on
$\mathcal{S}$ with finite focal-entropy. -/
theorem focalEntropyReal_strictConvex_right {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P Q₁ Q₂ : PMF X)
    (hsupp₁ : Q₁.support ⊆ P.support) (hsupp₂ : Q₂.support ⊆ P.support) (hne : Q₁ ≠ Q₂)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hfin₁ : focalEntropy γ P Q₁ < ⊤) (hfin₂ : focalEntropy γ P Q₂ < ⊤) :
    focalEntropyReal γ P (Q₁.mix hab Q₂) <
      (a : ℝ) * focalEntropyReal γ P Q₁ + (b : ℝ) * focalEntropyReal γ P Q₂ := by
  obtain ⟨hsub₁, hsumm₁⟩ := (focalEntropy_lt_top_iff P Q₁).mp hfin₁
  obtain ⟨hsub₂, hsumm₂⟩ := (focalEntropy_lt_top_iff P Q₂).mp hfin₂
  have hsub_mix : P.support ⊆ (Q₁.mix hab Q₂).support := by
    rw [PMF.support_mix ha hb hab]; exact hsub₁.trans subset_union_left
  have hfin_mix : focalEntropy γ P (Q₁.mix hab Q₂) < ⊤ := by
    have hrhs_ne_top :
        (a : ℝ≥0∞) * focalEntropy γ P Q₁ + (b : ℝ≥0∞) * focalEntropy γ P Q₂ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁.ne,
        ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂.ne⟩
    exact (focalEntropy_convex_right hγ P Q₁ Q₂ hab).trans_lt (lt_top_iff_ne_top.mpr hrhs_ne_top)
  obtain ⟨_, hsumm_mix⟩ := (focalEntropy_lt_top_iff P (Q₁.mix hab Q₂)).mp hfin_mix
  have hex : ∃ x₀ ∈ P.support, (Q₁ x₀).toReal ≠ (Q₂ x₀).toReal := by
    by_contra! hall
    apply hne; ext x
    by_cases hxp : x ∈ P.support
    · exact (ENNReal.toReal_eq_toReal_iff' (Q₁.apply_ne_top x) (Q₂.apply_ne_top x)).mp (hall x hxp)
    · have h1 : Q₁ x = 0 := (Q₁.apply_eq_zero_iff x).mpr fun hx ↦ hxp (hsupp₁ hx)
      have h2 : Q₂ x = 0 := (Q₂.apply_eq_zero_iff x).mpr fun hx ↦ hxp (hsupp₂ hx)
      rw [h1, h2]
  obtain ⟨x₀, hx₀p, hx₀_ne⟩ := hex
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hterm_le : ∀ x : X,
      (P x).toReal * focalLoss γ (Q₁.mix hab Q₂ x).toReal ≤
        (a : ℝ) * ((P x).toReal * focalLoss γ (Q₁ x).toReal) +
          (b : ℝ) * ((P x).toReal * focalLoss γ (Q₂ x).toReal) := fun x ↦ by
    by_cases hpx : P x = 0
    · simp [hpx]
    · have hxp : x ∈ P.support := (P.mem_support_iff x).mpr hpx
      have hconv := (focalLoss_strictConvexOn hγ).convexOn.2
        ⟨ENNReal.toReal_pos (hsub₁ hxp) (Q₁.apply_ne_top x), pmf_toReal_le_one Q₁ x⟩
        ⟨ENNReal.toReal_pos (hsub₂ hxp) (Q₂.apply_ne_top x), pmf_toReal_le_one Q₂ x⟩
        a.2 b.2 hab_real
      simp only [smul_eq_mul] at hconv
      have hmix_toReal : (Q₁.mix hab Q₂ x).toReal =
          (a : ℝ) * (Q₁ x).toReal + (b : ℝ) * (Q₂ x).toReal := by
        rw [PMF.mix_apply, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (Q₁.apply_ne_top x))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (Q₂.apply_ne_top x)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
      rw [hmix_toReal]
      calc (P x).toReal * focalLoss γ ((a : ℝ) * (Q₁ x).toReal + (b : ℝ) * (Q₂ x).toReal)
          ≤ (P x).toReal * ((a : ℝ) * focalLoss γ (Q₁ x).toReal +
              (b : ℝ) * focalLoss γ (Q₂ x).toReal) :=
            mul_le_mul_of_nonneg_left hconv ENNReal.toReal_nonneg
        _ = (a : ℝ) * ((P x).toReal * focalLoss γ (Q₁ x).toReal) +
              (b : ℝ) * ((P x).toReal * focalLoss γ (Q₂ x).toReal) := by ring
  have hterm_lt :
      (P x₀).toReal * focalLoss γ (Q₁.mix hab Q₂ x₀).toReal <
        (a : ℝ) * ((P x₀).toReal * focalLoss γ (Q₁ x₀).toReal) +
          (b : ℝ) * ((P x₀).toReal * focalLoss γ (Q₂ x₀).toReal) := by
    have hconv := (focalLoss_strictConvexOn hγ).2
      ⟨ENNReal.toReal_pos (hsub₁ hx₀p) (Q₁.apply_ne_top x₀), pmf_toReal_le_one Q₁ x₀⟩
      ⟨ENNReal.toReal_pos (hsub₂ hx₀p) (Q₂.apply_ne_top x₀), pmf_toReal_le_one Q₂ x₀⟩
      hx₀_ne (NNReal.coe_pos.mpr ha) (NNReal.coe_pos.mpr hb) hab_real
    simp only [smul_eq_mul] at hconv
    have hmix_toReal : (Q₁.mix hab Q₂ x₀).toReal =
        (a : ℝ) * (Q₁ x₀).toReal + (b : ℝ) * (Q₂ x₀).toReal := by
      rw [PMF.mix_apply, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Q₁.apply_ne_top x₀))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Q₂.apply_ne_top x₀)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    rw [hmix_toReal]
    calc (P x₀).toReal * focalLoss γ ((a : ℝ) * (Q₁ x₀).toReal + (b : ℝ) * (Q₂ x₀).toReal)
        < (P x₀).toReal * ((a : ℝ) * focalLoss γ (Q₁ x₀).toReal +
            (b : ℝ) * focalLoss γ (Q₂ x₀).toReal) :=
          mul_lt_mul_of_pos_left hconv (pmf_toReal_pos_of_mem_support hx₀p)
      _ = (a : ℝ) * ((P x₀).toReal * focalLoss γ (Q₁ x₀).toReal) +
            (b : ℝ) * ((P x₀).toReal * focalLoss γ (Q₂ x₀).toReal) := by ring
  rw [focalEntropyReal_def, focalEntropyReal_def, focalEntropyReal_def]
  exact (hsumm_mix.tsum_lt_tsum hterm_le hterm_lt
    ((hsumm₁.mul_left _).add (hsumm₂.mul_left _))).trans_eq
    (by rw [(hsumm₁.mul_left _).tsum_add (hsumm₂.mul_left _), tsum_mul_left, tsum_mul_left])

/-- Strict convexity of $Q \mapsto H_\gamma(P_X, Q)$ in $\mathbb{R}_{\ge 0}^\infty$ over
distributions supported on $\mathcal{S}$ with finite focal-entropy. -/
theorem focalEntropy_strictConvex_right {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P Q₁ Q₂ : PMF X)
    (hsupp₁ : Q₁.support ⊆ P.support) (hsupp₂ : Q₂.support ⊆ P.support) (hne : Q₁ ≠ Q₂)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hfin₁ : focalEntropy γ P Q₁ < ⊤) (hfin₂ : focalEntropy γ P Q₂ < ⊤) :
    focalEntropy γ P (Q₁.mix hab Q₂) <
      (a : ℝ≥0∞) * focalEntropy γ P Q₁ + (b : ℝ≥0∞) * focalEntropy γ P Q₂ := by
  have hrhs_ne_top :
      (a : ℝ≥0∞) * focalEntropy γ P Q₁ + (b : ℝ≥0∞) * focalEntropy γ P Q₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁.ne,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂.ne⟩
  have hfin_mix : focalEntropy γ P (Q₁.mix hab Q₂) < ⊤ :=
    (focalEntropy_convex_right hγ P Q₁ Q₂ hab).trans_lt (lt_top_iff_ne_top.mpr hrhs_ne_top)
  have hlt :=
    focalEntropyReal_strictConvex_right hγ P Q₁ Q₂ hsupp₁ hsupp₂ hne ha hb hab hfin₁ hfin₂
  rw [focalEntropy_eq_ofReal_of_lt_top hfin_mix, focalEntropy_eq_ofReal_of_lt_top hfin₁,
    focalEntropy_eq_ofReal_of_lt_top hfin₂, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg a),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg b),
    ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg a) (focalEntropyReal_nonneg γ P Q₁))
      (mul_nonneg (NNReal.coe_nonneg b) (focalEntropyReal_nonneg γ P Q₂))]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (focalEntropyReal_nonneg γ P (Q₁.mix hab Q₂))).mpr hlt

end Papers.arxiv_2603_02533

end

end

public section

noncomputable section

open Filter Set MeasureTheory BoundedContinuousFunction
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_02533

private lemma hasSum_geomTwo : HasSum (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) 1 := by
  have hsum : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
    have h1 : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) =
        (2 : ℝ≥0∞)⁻¹ * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := by
      rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ by ring
    rw [h1, ENNReal.tsum_geometric,
      show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
        rw [← ENNReal.coe_one, ← ENNReal.coe_ofNat, ← ENNReal.coe_inv (by norm_num),
          ← ENNReal.coe_sub]; norm_num,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  exact hsum ▸ CompleteLattice.summable.hasSum

private lemma sum_geomTwoTrunc (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (if k < n then (2 : ℝ≥0∞)⁻¹ ^ (k + 1) else if k = n then (2 : ℝ≥0∞)⁻¹ ^ n else 0)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        (if k < n + 1 then (2 : ℝ≥0∞)⁻¹ ^ (k + 1)
         else if k = n + 1 then (2 : ℝ≥0∞)⁻¹ ^ (n + 1) else 0)) =
        (∑ k ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) + (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        simp [Nat.lt_succ_of_lt hkn]
      · simp
    have hsplit_ih : (∑ k ∈ Finset.range (n + 1),
        (if k < n then (2 : ℝ≥0∞)⁻¹ ^ (k + 1) else if k = n then (2 : ℝ≥0∞)⁻¹ ^ n else 0)) =
        (∑ k ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) + (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [Finset.mem_range.mp hk]
      · simp
    have hhalf : (2 : ℝ≥0∞)⁻¹ ^ (n + 1) + (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = (2 : ℝ≥0∞)⁻¹ ^ n := by
      have h2 : (1 : ℝ≥0∞) + 1 = 2 := one_add_one_eq_two
      calc (2 : ℝ≥0∞)⁻¹ ^ (n + 1) + (2 : ℝ≥0∞)⁻¹ ^ (n + 1)
          = (2 : ℝ≥0∞)⁻¹ ^ n * ((2 : ℝ≥0∞)⁻¹ * (1 + 1)) := by ring
        _ = (2 : ℝ≥0∞)⁻¹ ^ n * ((2 : ℝ≥0∞)⁻¹ * 2) := by rw [h2]
        _ = (2 : ℝ≥0∞)⁻¹ ^ n := by
            rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    simp only [lt_irrefl, ↓reduceIte]
    rw [hsplit, add_assoc, hhalf, ← hsplit_ih, ih]

/-- Geometric distribution $P_X(k) = 2^{-(k+1)}$ on $\mathbb{N}$ (Remark 1). -/
def geomTwoPMF : PMF ℕ := ⟨fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1), hasSum_geomTwo⟩

/-- Truncated geometric distribution $Q_n$ on $\mathbb{N}$ (Remark 1): agrees with $P_X$ for
$k < n$, places tail mass $2^{-n}$ at $k = n$, and vanishes for $k > n$. -/
def geomTwoTruncPMF (n : ℕ) : PMF ℕ :=
  ⟨fun k ↦ if k < n then (2 : ℝ≥0∞)⁻¹ ^ (k + 1) else if k = n then (2 : ℝ≥0∞)⁻¹ ^ n else 0, by
    have hsum : (∑' k : ℕ,
        if k < n then (2 : ℝ≥0∞)⁻¹ ^ (k + 1) else if k = n then (2 : ℝ≥0∞)⁻¹ ^ n else 0) = 1 := by
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · exact sum_geomTwoTrunc n
      · intro k hk
        have hge : n + 1 ≤ k := by simpa [Finset.mem_range] using hk
        have h1 : ¬ k < n := by omega
        have h2 : k ≠ n := by omega
        simp [h1, h2]
    exact hsum ▸ CompleteLattice.summable.hasSum⟩

/-- Failure of weak continuity of $Q \mapsto H_\gamma(P_X, Q)$ on $\mathbb{N}$ (Remark 1):
$Q_n \to P_X$ weakly (and pointwise), $H_\gamma(P_X, P_X) < \infty$, yet
$H_\gamma(P_X, Q_n) = \infty$ for every $n \in \mathbb{N}$. -/
theorem focalEntropy_not_weakly_continuous_nat {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ k : ℕ, Tendsto (fun n ↦ geomTwoTruncPMF n k) atTop (𝓝 (geomTwoPMF k))) ∧
    Tendsto (fun n ↦ pmfProbabilityMeasure (geomTwoTruncPMF n))
      atTop (𝓝 (pmfProbabilityMeasure geomTwoPMF)) ∧
    (∀ n : ℕ, focalEntropy γ geomTwoPMF (geomTwoTruncPMF n) = ⊤) ∧
    focalEntropy γ geomTwoPMF geomTwoPMF < ⊤ := by
  have hpt : ∀ k : ℕ, Tendsto (fun n ↦ geomTwoTruncPMF n k) atTop (𝓝 (geomTwoPMF k)) := by
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hkn : k < n := by omega
    dsimp only [geomTwoTruncPMF, geomTwoPMF, DFunLike.coe]
    simp [hkn]
  have hweak : Tendsto
      (fun n ↦ pmfProbabilityMeasure (geomTwoTruncPMF n))
      atTop (𝓝 (pmfProbabilityMeasure geomTwoPMF)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
    intro f
    have hlin : ∀ R : PMF ℕ,
        (∫⁻ k, (f k : ℝ≥0∞) ∂(pmfProbabilityMeasure R : Measure ℕ)) =
          ∑' k : ℕ, R k * (f k : ℝ≥0∞) := by
      intro R
      change (∫⁻ k, (f k : ℝ≥0∞) ∂R.toMeasure) = ∑' k : ℕ, R k * (f k : ℝ≥0∞)
      rw [← R.restrict_toMeasure_support,
        lintegral_countable (fun k : ℕ ↦ (f k : ℝ≥0∞)) R.support_countable]
      have h1 : (∑' k : R.support, (f k : ℝ≥0∞) * R.toMeasure {k.1}) =
          ∑' k : R.support, R k.1 * (f k.1 : ℝ≥0∞) :=
        tsum_congr fun k ↦ by
          rw [R.toMeasure_apply_singleton k.1 (measurableSet_singleton k.1), mul_comm]
      rw [h1]
      exact tsum_subtype_eq_of_support_subset (f := fun k ↦ R k * (f k : ℝ≥0∞)) fun k hk ↦ by
        rw [Function.mem_support] at hk
        exact (R.mem_support_iff k).2 fun hqk ↦ hk (by rw [hqk, zero_mul])
    simp_rw [hlin]
    let C : ℝ := dist f 0
    have hC_nn : 0 ≤ C := dist_nonneg
    have hfk_le : ∀ k : ℕ, (f k : ℝ≥0∞) ≤ ENNReal.ofReal C := fun k ↦ by
      have hd : dist (f k) ((0 : ℕ →ᵇ ℝ≥0) k) ≤ dist f 0 := f.dist_coe_le_dist k
      rw [FunLike.coe_zero, Pi.zero_apply, NNReal.dist_eq] at hd
      have hle : (f k : ℝ) ≤ C := by
        simpa [C, abs_of_nonneg (NNReal.coe_nonneg (f k))] using hd
      simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle
    have hpow_ne : ∀ k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k ≠ ⊤ := fun k ↦ ENNReal.pow_ne_top (by norm_num)
    have hdom : Summable (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ k * ENNReal.ofReal C).toReal) := by
      have h1 : (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ k * ENNReal.ofReal C).toReal) =
          fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ k := by
        ext k
        rw [ENNReal.toReal_mul, mul_comm, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC_nn]
        norm_num
      rw [h1]
      exact (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left C
    have htend_real : Tendsto (fun n ↦ ∑' k : ℕ, (geomTwoTruncPMF n k * (f k : ℝ≥0∞)).toReal) atTop
        (𝓝 (∑' k : ℕ, (geomTwoPMF k * (f k : ℝ≥0∞)).toReal)) := by
      refine tendsto_tsum_of_dominated_convergence hdom (fun k ↦ ?_)
        (Filter.Eventually.of_forall fun n k ↦ ?_)
      · have heq_ne : geomTwoPMF k * (f k : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.mul_ne_top (geomTwoPMF.apply_ne_top k) ENNReal.coe_ne_top
        exact (ENNReal.continuousAt_toReal heq_ne).tendsto.comp
          (ENNReal.Tendsto.mul_const (hpt k) (Or.inr ENNReal.coe_ne_top))
      · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have htrunc_le : geomTwoTruncPMF n k ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
          dsimp only [geomTwoTruncPMF, DFunLike.coe]
          split_ifs with h1 h2
          · rw [pow_succ]
            exact mul_le_of_le_one_right' (by norm_num)
          · rw [h2]
          · exact zero_le
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hpow_ne k) ENNReal.ofReal_ne_top)
          (mul_le_mul' htrunc_le (hfk_le k))
    have hofReal_tsum : ∀ R : PMF ℕ,
        ENNReal.ofReal (∑' k : ℕ, (R k * (f k : ℝ≥0∞)).toReal) = ∑' k : ℕ, R k * (f k : ℝ≥0∞) := by
      intro R
      have hsumm_R : Summable (fun k : ℕ ↦ (R k * (f k : ℝ≥0∞)).toReal) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
          ((pmf_summable_toReal R).mul_left C)
        rw [mul_comm C, ← ENNReal.toReal_ofReal hC_nn, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top (R.apply_ne_top k) ENNReal.ofReal_ne_top)
          (mul_le_mul_of_nonneg_left (hfk_le k) zero_le)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsumm_R]
      exact tsum_congr fun k ↦
        ENNReal.ofReal_toReal (ENNReal.mul_ne_top (R.apply_ne_top k) ENNReal.coe_ne_top)
    have htend_enn := ENNReal.tendsto_ofReal htend_real
    simpa only [hofReal_tsum] using htend_enn
  refine ⟨hpt, hweak, fun n ↦ ?_, ?_⟩
  · refine focalEntropy_eq_top_of_not_support_subset γ fun hsub ↦ ?_
    have hmem : n + 1 ∈ geomTwoPMF.support := by
      rw [PMF.mem_support_iff]
      dsimp only [geomTwoPMF, DFunLike.coe]
      simp
    have hnot : n + 1 ∉ (geomTwoTruncPMF n).support := by
      rw [PMF.mem_support_iff, not_not]
      have h1 : ¬ n + 1 < n := by omega
      have h2 : n + 1 ≠ n := by omega
      dsimp only [geomTwoTruncPMF, DFunLike.coe]
      simp [h1]
    exact hnot (hsub hmem)
  · refine (focalEntropy_le_crossEntropy hγ geomTwoPMF geomTwoPMF).trans_lt ?_
    rw [← focalEntropy_zero geomTwoPMF geomTwoPMF, focalEntropy_lt_top_iff _ _]
    refine ⟨subset_rfl, ?_⟩
    have hsumm_geom : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
      refine ((summable_pow_mul_geometric_of_norm_lt_one (r := 1 / 2) 1
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).add
        (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))).congr fun k ↦ ?_
      ring
    refine (hsumm_geom.mul_left ((1 / 2 : ℝ) * Real.log 2)).congr fun k ↦ ?_
    have hval : (geomTwoPMF k).toReal = (1 / 2 : ℝ) ^ (k + 1) := by
      dsimp only [geomTwoPMF, DFunLike.coe]
      rw [ENNReal.toReal_pow]
      norm_num
    have hlog : Real.log (1 / (1 / 2 : ℝ) ^ (k + 1)) = ((k : ℝ) + 1) * Real.log 2 := by
      rw [one_div, ← inv_pow, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [hval, focalLoss_zero, logLoss_def, hlog, pow_succ]
    ring

end Papers.arxiv_2603_02533

end

end
