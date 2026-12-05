module

/- Source paper attribution (adapted work):
   Adapted from: Hibiki Kato, Tamotsu Onozaki, Yoshitaka Saiki, and Yasumasa Sugita,
   "Finite Invariant Sets with Bridging Points in Logistic IFS", arXiv:2604.13124 (v2),
   https://arxiv.org/abs/2604.13124. Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13124.MarkovLyapunov

/-!
# Logistic-Tent Iterated Function Systems: Toss-and-Catch, Stationary Measures, and Stability

This module formalizes the $1$-, $2$-, and $3$-point toss-and-catch structures, nontrivial map
intersections, stationary probability distributions, and expected Lyapunov exponents of the
two-map logistic-tent iterated function system $\{L_\gamma, T_\mu\}$ where
$L_\gamma(x) = \gamma x (1 - x)$ and $T_\mu(x) = \mu \min(x, 1 - x)$ for $\mu > 1$:

1. **Tent map periodic orbits**: nontrivial fixed point `tentFixedPt μ = μ / (1 + μ)` and
   minimal-period-$2$ orbit `{tentPeriodTwoMinus μ, tentPeriodTwoPlus μ}` with
   `tentPeriodTwoMinus μ = μ / (1 + μ ^ 2)` and `tentPeriodTwoPlus μ = μ ^ 2 / (1 + μ ^ 2)`.
2. **$1$-point logistic-tent toss-and-catch (`LogisticTentCondC1`)**: characterization
   $\gamma = 1 + \mu$, absence of bridging points, expected Lyapunov exponent
   $p \ln(\mu - 1) + (1 - p) \ln \mu$, positivity threshold $\mu > (1 + \sqrt{5}) / 2$ at
   $p = 1/2$, and benchmark at $(\mu, \gamma) = (7/5, 12/5)$.
3. **$2$-point logistic-tent toss-and-catch (`LogisticTentCondC2`)**: characterization
   $\gamma = (1 + \mu) / \mu$ on $\{x_\gamma^*, x_\mu^T\}$, absence of bridging points, expected
   Lyapunov exponent $p \ln((\mu - 1)/\mu) + (1 - p) \ln \mu$, positivity threshold $\mu > 2$ at
   $p = 1/2$, and benchmark at $(\mu, \gamma) = (7/5, 12/7)$.
4. **$3$-point logistic-tent toss-and-catch (`LogisticTentCondC3`)**: parameter curve
   $\gamma = (1 + \mu^2) / \mu$, nontrivial intersections of $L_\gamma$ and $T_\mu$ inside
   $(0, 1)$, bridging-point-free $3$-point toss-and-catch realization on
   `logisticTentThreePointSet μ`, benchmark at $(\mu, \gamma) = (7/5, 74/35)$, unique stationary
   distribution `logisticTentThreePointStationary p` for $p \in (0, 1)$, exact expected Lyapunov
   exponent, and sign change at $p = 1/2$ between $\mu = 1.81$ and $\mu = 1.82$.

## Main declarations

- `Papers.arxiv_2604_13124.tentFixedPt`,
  `Papers.arxiv_2604_13124.isFixedPt_tentMapFamily_tentFixedPt`,
  `Papers.arxiv_2604_13124.tentMapFamily_eq_self_iff`,
  `Papers.arxiv_2604_13124.tentPeriodTwoMinus`, `Papers.arxiv_2604_13124.tentPeriodTwoPlus`,
  `Papers.arxiv_2604_13124.minimalPeriod_tentMapFamily_tentPeriodTwoMinus`,
  `Papers.arxiv_2604_13124.minimalPeriod_tentMapFamily_tentPeriodTwoPlus`.
- `Papers.arxiv_2604_13124.LogisticTentCondC1`,
  `Papers.arxiv_2604_13124.isNPointTossAndCatch_one_logisticTent_iff`,
  `Papers.arxiv_2604_13124.twoMapLyapunov_logisticTent_onePoint`,
  `Papers.arxiv_2604_13124.twoMapLyapunov_logisticTent_onePoint_half_pos_iff`.
- `Papers.arxiv_2604_13124.LogisticTentCondC2`,
  `Papers.arxiv_2604_13124.isNPointTossAndCatch_two_logisticTent_iff`,
  `Papers.arxiv_2604_13124.twoMapLyapunov_logisticTent_twoPoint`,
  `Papers.arxiv_2604_13124.twoMapLyapunov_logisticTent_twoPoint_half_pos_iff`.
- `Papers.arxiv_2604_13124.LogisticTentCondC3`,
  `Papers.arxiv_2604_13124.logisticTentThreePointTuple`,
  `Papers.arxiv_2604_13124.logisticTentThreePointSet`,
  `Papers.arxiv_2604_13124.logisticTent_nontrivial_intersections`,
  `Papers.arxiv_2604_13124.isNPointTossAndCatch_three_logisticTent`,
  `Papers.arxiv_2604_13124.bridgingPoints_logisticTentThreePointSet_eq_empty`,
  `Papers.arxiv_2604_13124.logisticTentThreePointStationary`,
  `Papers.arxiv_2604_13124.eq_logisticTentThreePointStationary_of_isStationaryMeasure`,
  `Papers.arxiv_2604_13124.twoMapLyapunov_logisticTent_threePoint`.

## Source correspondence

- Preprint version: `arXiv:2604.13124v2`.
- `main.tex`, Section IV (`sec:logistic-tent`, `(Cond. 1')`–`(Cond. 3')`, `fig:bif-lgs-tent`,
  `fig:returnmap-lt`, `fig:network-lgs-tent`) and `SI.tex`, Sections I.B.1–I.B.3:
  `tentFixedPt`, `isFixedPt_tentMapFamily_tentFixedPt`, `tentMapFamily_eq_self_iff`,
  `tentPeriodTwoMinus`, `tentPeriodTwoPlus`, `tentMapFamily_tentPeriodTwoMinus`,
  `tentMapFamily_tentPeriodTwoPlus`, `minimalPeriod_tentMapFamily_tentPeriodTwoMinus`,
  `minimalPeriod_tentMapFamily_tentPeriodTwoPlus`, `LogisticTentCondC1`,
  `logisticFixedPt_eq_tentFixedPt_iff`, `isNPointTossAndCatch_one_logisticTent_iff`,
  `bridgingPoints_logisticTent_onePoint_eq_empty`, `twoMapLyapunov_logisticTent_onePoint`,
  `twoMapLyapunov_logisticTent_onePoint_half_pos_iff`,
  `isNPointTossAndCatch_one_logisticTent_benchmark`, `LogisticTentCondC2`,
  `isNPointTossAndCatch_two_logisticTent_iff`, `bridgingPoints_logisticTent_twoPoint_eq_empty`,
  `twoMapLyapunov_logisticTent_twoPoint`, `twoMapLyapunov_logisticTent_twoPoint_half_pos_iff`,
  `isNPointTossAndCatch_two_logisticTent_benchmark`, `LogisticTentCondC3`,
  `logisticTentThreePointTuple`, `logisticTentThreePointSet`,
  `strictMono_logisticTentThreePointTuple`, `logisticTentThreePointSet_subset_Ioo`,
  `logisticTent_nontrivial_intersections`, `isNPointTossAndCatch_three_logisticTent`,
  `bridgingPoints_logisticTentThreePointSet_eq_empty`,
  `isNPointTossAndCatch_three_logisticTent_benchmark`, `logisticTentThreePointStationary`,
  `isProbDist_logisticTentThreePointStationary`,
  `isStationaryMeasure_logisticTentThreePointStationary`,
  `eq_logisticTentThreePointStationary_of_isStationaryMeasure`,
  `twoMapLyapunov_logisticTent_threePoint`,
  `twoMapLyapunov_logisticTent_threePoint_half_pos_of_ge`,
  `twoMapLyapunov_logisticTent_threePoint_half_neg_of_le`.
-/

@[expose] public section

namespace Papers.arxiv_2604_13124

open Dynamics Set Function ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Tent map nontrivial fixed point and minimal-period-2 orbit -/

section TentFixedAndPeriodTwo

/-- The nontrivial fixed point $x_\mu^T = \mu / (1 + \mu)$ of $T_\mu(x) = \mu \min(x, 1 - x)$. -/
noncomputable def tentFixedPt (μ : ℝ) : ℝ := μ / (1 + μ)

/-- Definitional equality for `tentFixedPt`. -/
theorem tentFixedPt_def : tentFixedPt = fun μ : ℝ ↦ μ / (1 + μ) := rfl

@[simp, grind =]
theorem tentFixedPt_apply (μ : ℝ) : tentFixedPt μ = μ / (1 + μ) := rfl

private lemma half_lt_tentFixedPt {μ : ℝ} (hμ : 1 < μ) : 1 / 2 < tentFixedPt μ := by
  rw [tentFixedPt_apply, div_lt_div_iff₀ two_pos (by linarith)]; linarith

private lemma tentFixedPt_pos {μ : ℝ} (hμ : 1 < μ) : 0 < tentFixedPt μ := by
  rw [tentFixedPt_apply]; exact div_pos (by linarith) (by linarith)

/-- For $\mu > 1$, `tentFixedPt μ` is a fixed point of `Dynamics.tentMapFamily μ`. -/
theorem isFixedPt_tentMapFamily_tentFixedPt {μ : ℝ} (hμ : 1 < μ) :
    IsFixedPt (tentMapFamily μ) (tentFixedPt μ) := by
  rw [IsFixedPt, tentMapFamily_of_half_le (half_lt_tentFixedPt hμ).le, tentFixedPt_apply]
  field_simp; ring

/-- For $\mu > 1$, the fixed points of $T_\mu$ in $\mathbb{R}$ are $0$ and $\mu / (1 + \mu)$. -/
theorem tentMapFamily_eq_self_iff {μ x : ℝ} (hμ : 1 < μ) :
    tentMapFamily μ x = x ↔ x = 0 ∨ x = tentFixedPt μ := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases le_total x (1 / 2) with hle | hge
    · rw [tentMapFamily_of_le_half hle] at hx
      exact Or.inl ((mul_eq_zero.mp (by linarith : (μ - 1) * x = 0)).resolve_left (by linarith))
    · rw [tentMapFamily_of_half_le hge] at hx
      rw [tentFixedPt_apply]
      exact Or.inr ((eq_div_iff (by linarith)).mpr (by linarith))
  · rintro (rfl | rfl)
    · exact tentMapFamily_zero μ
    · exact isFixedPt_tentMapFamily_tentFixedPt hμ

/-- Lower endpoint $y_-(\mu) = \mu / (1 + \mu^2)$ of the period-$2$ orbit of $T_\mu$. -/
noncomputable def tentPeriodTwoMinus (μ : ℝ) : ℝ := μ / (1 + μ ^ 2)

/-- Definitional equality for `tentPeriodTwoMinus`. -/
theorem tentPeriodTwoMinus_def : tentPeriodTwoMinus = fun μ : ℝ ↦ μ / (1 + μ ^ 2) := rfl

@[simp, grind =]
theorem tentPeriodTwoMinus_apply (μ : ℝ) : tentPeriodTwoMinus μ = μ / (1 + μ ^ 2) := rfl

/-- Upper endpoint $y_+(\mu) = \mu^2 / (1 + \mu^2)$ of the period-$2$ orbit of $T_\mu$. -/
noncomputable def tentPeriodTwoPlus (μ : ℝ) : ℝ := μ ^ 2 / (1 + μ ^ 2)

/-- Definitional equality for `tentPeriodTwoPlus`. -/
theorem tentPeriodTwoPlus_def : tentPeriodTwoPlus = fun μ : ℝ ↦ μ ^ 2 / (1 + μ ^ 2) := rfl

@[simp, grind =]
theorem tentPeriodTwoPlus_apply (μ : ℝ) : tentPeriodTwoPlus μ = μ ^ 2 / (1 + μ ^ 2) := rfl

private lemma tentPeriodTwoMinus_pos {μ : ℝ} (hμ : 1 < μ) : 0 < tentPeriodTwoMinus μ := by
  rw [tentPeriodTwoMinus_apply]; exact div_pos (by linarith) (by positivity)

private lemma tentPeriodTwoMinus_lt_half {μ : ℝ} (hμ : 1 < μ) : tentPeriodTwoMinus μ < 1 / 2 := by
  rw [tentPeriodTwoMinus_apply, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith

private lemma half_lt_tentPeriodTwoPlus {μ : ℝ} (hμ : 1 < μ) : 1 / 2 < tentPeriodTwoPlus μ := by
  rw [tentPeriodTwoPlus_apply, div_lt_div_iff₀ two_pos (by positivity)]; nlinarith

private lemma tentPeriodTwoPlus_lt_one {μ : ℝ} (hμ : 1 < μ) : tentPeriodTwoPlus μ < 1 := by
  rw [tentPeriodTwoPlus_apply, div_lt_one (by positivity)]; linarith

/-- For $\mu > 1$, $T_\mu$ maps `tentPeriodTwoMinus μ` to `tentPeriodTwoPlus μ`. -/
theorem tentMapFamily_tentPeriodTwoMinus {μ : ℝ} (hμ : 1 < μ) :
    tentMapFamily μ (tentPeriodTwoMinus μ) = tentPeriodTwoPlus μ := by
  rw [tentMapFamily_of_le_half (tentPeriodTwoMinus_lt_half hμ).le, tentPeriodTwoMinus_apply,
    tentPeriodTwoPlus_apply]; ring

/-- For $\mu > 1$, $T_\mu$ maps `tentPeriodTwoPlus μ` to `tentPeriodTwoMinus μ`. -/
theorem tentMapFamily_tentPeriodTwoPlus {μ : ℝ} (hμ : 1 < μ) :
    tentMapFamily μ (tentPeriodTwoPlus μ) = tentPeriodTwoMinus μ := by
  rw [tentMapFamily_of_half_le (half_lt_tentPeriodTwoPlus hμ).le, tentPeriodTwoPlus_apply,
    tentPeriodTwoMinus_apply]; field_simp; ring

/-- For $\mu > 1$, `tentPeriodTwoMinus μ` has minimal period $2$ under $T_\mu$. -/
theorem minimalPeriod_tentMapFamily_tentPeriodTwoMinus {μ : ℝ} (hμ : 1 < μ) :
    minimalPeriod (tentMapFamily μ) (tentPeriodTwoMinus μ) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine minimalPeriod_eq_prime ?_ ?_
  · change tentMapFamily μ (tentMapFamily μ (tentPeriodTwoMinus μ)) = tentPeriodTwoMinus μ
    rw [tentMapFamily_tentPeriodTwoMinus hμ, tentMapFamily_tentPeriodTwoPlus hμ]
  · rw [IsFixedPt, tentMapFamily_tentPeriodTwoMinus hμ]
    exact ((tentPeriodTwoMinus_lt_half hμ).trans (half_lt_tentPeriodTwoPlus hμ)).ne'

/-- For $\mu > 1$, `tentPeriodTwoPlus μ` has minimal period $2$ under $T_\mu$. -/
theorem minimalPeriod_tentMapFamily_tentPeriodTwoPlus {μ : ℝ} (hμ : 1 < μ) :
    minimalPeriod (tentMapFamily μ) (tentPeriodTwoPlus μ) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine minimalPeriod_eq_prime ?_ ?_
  · change tentMapFamily μ (tentMapFamily μ (tentPeriodTwoPlus μ)) = tentPeriodTwoPlus μ
    rw [tentMapFamily_tentPeriodTwoPlus hμ, tentMapFamily_tentPeriodTwoMinus hμ]
  · rw [IsFixedPt, tentMapFamily_tentPeriodTwoPlus hμ]
    exact ((tentPeriodTwoMinus_lt_half hμ).trans (half_lt_tentPeriodTwoPlus hμ)).ne

end TentFixedAndPeriodTwo

/-! ### 2. One-point logistic-tent toss-and-catch (`LogisticTentCondC1`) -/

section OnePointLogisticTent

/-- Parameter relation $\gamma = 1 + \mu$ for $1$-point logistic-tent toss-and-catch. -/
def LogisticTentCondC1 (μ γ : ℝ) : Prop := γ = 1 + μ

/-- Definitional equality for `LogisticTentCondC1`. -/
theorem logisticTentCondC1_def (μ γ : ℝ) : LogisticTentCondC1 μ γ = (γ = 1 + μ) := rfl

@[simp, grind =]
theorem logisticTentCondC1_iff {μ γ : ℝ} : LogisticTentCondC1 μ γ ↔ γ = 1 + μ := Iff.rfl

/-- For $\mu > 1$ and $\gamma \ne 0$, `logisticFixedPt γ` equals `tentFixedPt μ` if and only if
$\gamma = 1 + \mu$. -/
theorem logisticFixedPt_eq_tentFixedPt_iff {μ γ : ℝ} (hμ : 1 < μ) (hγ : γ ≠ 0) :
    logisticFixedPt γ = tentFixedPt μ ↔ LogisticTentCondC1 μ γ := by
  rw [logisticFixedPt_apply, tentFixedPt_apply, logisticTentCondC1_iff,
    div_eq_div_iff hγ (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; ring⟩

/-- **Necessary and sufficient condition for $1$-point logistic-tent toss-and-catch**: for
$\mu > 1$ and $\gamma \ne 0$, $\{x_\mu^T\}$ is a $1$-point toss-and-catch structure of
$\{L_\gamma, T_\mu\}$ if and only if $\gamma = 1 + \mu$. -/
theorem isNPointTossAndCatch_one_logisticTent_iff {μ γ : ℝ} (hμ : 1 < μ) (hγ : γ ≠ 0) :
    IsNPointTossAndCatch (logisticMap γ) (tentMapFamily μ) 1 {tentFixedPt μ} ↔
      LogisticTentCondC1 μ γ := by
  refine ⟨fun htc ↦ ?_, fun hC1 ↦ ?_⟩
  · rw [isNPointTossAndCatch_iff, isTossAndCatch_iff] at htc
    have hg_fix : logisticMap γ (tentFixedPt μ) = tentFixedPt μ :=
      mem_singleton_iff.mp (htc.1.2.2.1.mapsTo_left (mem_singleton _))
    rcases (logisticMap_eq_self_iff hγ).mp hg_fix with h0 | heq
    · exact absurd h0 (tentFixedPt_pos hμ).ne'
    · exact (logisticFixedPt_eq_tentFixedPt_iff hμ hγ).mp heq.symm
  · rw [logisticTentCondC1_iff] at hC1
    have hg_fix : logisticMap γ (tentFixedPt μ) = tentFixedPt μ := by
      rw [← (logisticFixedPt_eq_tentFixedPt_iff hμ hγ).mpr hC1]
      exact isFixedPt_logisticMap_logisticFixedPt hγ
    have hh_fix : tentMapFamily μ (tentFixedPt μ) = tentFixedPt μ :=
      isFixedPt_tentMapFamily_tentFixedPt hμ
    rw [isNPointTossAndCatch_iff, isTossAndCatch_iff]
    refine ⟨⟨singleton_nonempty _, finite_singleton _, ?_, ?_⟩, ncard_singleton _⟩
    · rw [isTwoMapIFSInvariant_iff, image_singleton, image_singleton, hg_fix, hh_fix, union_self]
    · rw [isTwoMapStronglyConnected_iff]
      rintro x rfl y rfl; exact Relation.TransGen.single (Or.inl hg_fix.symm)

/-- At $\gamma = 1 + \mu$ ($\mu > 1$), $\{x_\mu^T\}$ has no bridging points under
$\{L_{1 + \mu}, T_\mu\}$. -/
theorem bridgingPoints_logisticTent_onePoint_eq_empty {μ : ℝ} (hμ : 1 < μ) :
    bridgingPoints (logisticMap (1 + μ)) (tentMapFamily μ) {tentFixedPt μ} = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx; rw [mem_bridgingPoints_iff, mem_singleton_iff] at hx
  rcases hx with ⟨rfl, _, hnh⟩
  exact hnh (mem_periodicPts_of_isFixedPt (isFixedPt_tentMapFamily_tentFixedPt hμ))

/-- Exact expected Lyapunov exponent along $\gamma = 1 + \mu$ ($\mu > 1$):
$E[\lambda_p] = p \ln(\mu - 1) + (1 - p) \ln \mu$. -/
theorem twoMapLyapunov_logisticTent_onePoint {μ : ℝ} (hμ : 1 < μ) (p : ℝ) :
    twoMapLyapunov (logisticMap (1 + μ)) (tentMapFamily μ) ![tentFixedPt μ] ![1] p =
      p * Real.log (μ - 1) + (1 - p) * Real.log μ := by
  have hdh : |deriv (tentMapFamily μ) (tentFixedPt μ)| = μ := by
    rw [abs_deriv_tentMapFamily_of_ne_half (half_lt_tentFixedPt hμ).ne', abs_of_pos (by linarith)]
  rw [twoMapLyapunov_def, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, one_mul, deriv_logisticMap, hdh]
  rw [tentFixedPt_apply]
  have hdg : |(1 + μ) * (1 - 2 * (μ / (1 + μ)))| = μ - 1 := by
    have heq : (1 + μ) * (1 - 2 * (μ / (1 + μ))) = -(μ - 1) := by field_simp; ring
    rw [heq, abs_neg, abs_of_pos (by linarith)]
  rw [hdg]

/-- At $p = 1/2$ along $\gamma = 1 + \mu$ ($\mu > 1$), the $1$-point logistic-tent expected
Lyapunov exponent is strictly positive if and only if $\mu > (1 + \sqrt{5}) / 2$. -/
theorem twoMapLyapunov_logisticTent_onePoint_half_pos_iff {μ : ℝ} (hμ : 1 < μ) :
    0 < twoMapLyapunov (logisticMap (1 + μ)) (tentMapFamily μ) ![tentFixedPt μ] ![1] (1 / 2) ↔
      (1 + √5) / 2 < μ := by
  rw [twoMapLyapunov_logisticTent_onePoint hμ (1 / 2)]
  have hmul_pos : 0 < (μ - 1) * μ := mul_pos (by linarith) (by linarith)
  have hcomb : (1 / 2 : ℝ) * Real.log (μ - 1) + (1 - 1 / 2) * Real.log μ =
      (1 / 2 : ℝ) * Real.log ((μ - 1) * μ) := by
    rw [Real.log_mul (by linarith) (by linarith)]; ring
  rw [hcomb, mul_pos_iff_of_pos_left (by norm_num), Real.log_pos_iff hmul_pos.le]
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn5 : 0 ≤ √5 := Real.sqrt_nonneg 5
  constructor <;> intro h <;> nlinarith

/-- Benchmark $1$-point logistic-tent toss-and-catch at $\mu = 7/5$ and $\gamma = 12/5$ on
$\{7/12\}$. -/
theorem isNPointTossAndCatch_one_logisticTent_benchmark :
    IsNPointTossAndCatch (logisticMap (12 / 5)) (tentMapFamily (7 / 5)) 1 {7 / 12} := by
  have hpt : (7 / 12 : ℝ) = tentFixedPt (7 / 5) := by rw [tentFixedPt_apply]; norm_num
  rw [hpt]
  exact (isNPointTossAndCatch_one_logisticTent_iff (by norm_num) (by norm_num)).mpr
    (by rw [logisticTentCondC1_iff]; norm_num)

end OnePointLogisticTent

/-! ### 3. Two-point logistic-tent toss-and-catch (`LogisticTentCondC2`) -/

section TwoPointLogisticTent

/-- Parameter relation $\gamma = (1 + \mu) / \mu$ for $2$-point logistic-tent toss-and-catch. -/
def LogisticTentCondC2 (μ γ : ℝ) : Prop := γ = (1 + μ) / μ

/-- Definitional equality for `LogisticTentCondC2`. -/
theorem logisticTentCondC2_def (μ γ : ℝ) : LogisticTentCondC2 μ γ = (γ = (1 + μ) / μ) := rfl

@[simp, grind =]
theorem logisticTentCondC2_iff {μ γ : ℝ} : LogisticTentCondC2 μ γ ↔ γ = (1 + μ) / μ := Iff.rfl

private lemma logisticFixedPt_condC2 {μ : ℝ} (hμ : 1 < μ) :
    logisticFixedPt ((1 + μ) / μ) = 1 / (1 + μ) := by
  rw [logisticFixedPt_apply]; field_simp; ring

private lemma logisticFixedPt_ne_tentFixedPt_of_condC2 {μ : ℝ} (hμ : 1 < μ) :
    logisticFixedPt ((1 + μ) / μ) ≠ tentFixedPt μ := by
  rw [logisticFixedPt_condC2 hμ, tentFixedPt_apply, Ne, div_eq_div_iff (by linarith) (by linarith)]
  nlinarith

/-- **Necessary and sufficient condition for $2$-point logistic-tent toss-and-catch**: for
$\mu > 1$ and $\gamma \ne 0$, $\{x_\gamma^*, x_\mu^T\}$ is a $2$-point toss-and-catch structure of
$\{L_\gamma, T_\mu\}$ if and only if $\gamma = (1 + \mu) / \mu$. -/
theorem isNPointTossAndCatch_two_logisticTent_iff {μ γ : ℝ} (hμ : 1 < μ) (hγ : γ ≠ 0) :
    IsNPointTossAndCatch (logisticMap γ) (tentMapFamily μ) 2
      {logisticFixedPt γ, tentFixedPt μ} ↔ LogisticTentCondC2 μ γ := by
  refine ⟨fun htc ↦ ?_, fun hC2 ↦ ?_⟩
  · rw [isNPointTossAndCatch_iff, isTossAndCatch_iff] at htc
    rcases htc with ⟨⟨_, _, hinv, _⟩, hcard⟩
    have hne : logisticFixedPt γ ≠ tentFixedPt μ := fun heq ↦ by
      rw [heq, insert_eq_of_mem (mem_singleton _), ncard_singleton] at hcard; omega
    have hnot_self : logisticMap γ (tentFixedPt μ) ≠ tentFixedPt μ := by
      rw [Ne, logisticMap_eq_self_iff hγ]
      rintro (h0 | heq)
      · exact (tentFixedPt_pos hμ).ne' h0
      · exact hne heq.symm
    have hg_xt : logisticMap γ (tentFixedPt μ) = logisticFixedPt γ :=
      (hinv.mapsTo_left (Or.inr (mem_singleton _))).resolve_right hnot_self
    have hxt_inv : tentFixedPt μ = 1 / γ :=
      ((logisticMap_eq_logisticFixedPt_iff hγ).mp hg_xt).resolve_right fun h ↦ hne h.symm
    rw [tentFixedPt_apply, div_eq_div_iff (by linarith) hγ] at hxt_inv
    rw [logisticTentCondC2_iff, eq_div_iff (by linarith)]; linarith
  · rw [logisticTentCondC2_iff] at hC2; subst hC2
    have hne := logisticFixedPt_ne_tentFixedPt_of_condC2 hμ
    have hg_xl : logisticMap ((1 + μ) / μ) (logisticFixedPt ((1 + μ) / μ)) =
        logisticFixedPt ((1 + μ) / μ) := isFixedPt_logisticMap_logisticFixedPt hγ
    have hg_xt : logisticMap ((1 + μ) / μ) (tentFixedPt μ) = logisticFixedPt ((1 + μ) / μ) := by
      rw [logisticMap_apply, tentFixedPt_apply, logisticFixedPt_condC2 hμ]; field_simp; ring
    have hh_xt : tentMapFamily μ (tentFixedPt μ) = tentFixedPt μ :=
      isFixedPt_tentMapFamily_tentFixedPt hμ
    have hh_xl : tentMapFamily μ (logisticFixedPt ((1 + μ) / μ)) = tentFixedPt μ := by
      rw [logisticFixedPt_condC2 hμ]
      have hle : 1 / (1 + μ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
      rw [tentMapFamily_of_le_half hle, tentFixedPt_apply]; ring
    rw [isNPointTossAndCatch_iff, isTossAndCatch_iff]
    refine ⟨⟨⟨logisticFixedPt ((1 + μ) / μ), Or.inl rfl⟩,
      (finite_singleton _).insert _, ?_, ?_⟩, ncard_pair hne⟩
    · rw [isTwoMapIFSInvariant_iff]; ext z
      simp only [mem_insert_iff, mem_singleton_iff, mem_union, mem_image]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl) <;>
          [exact Or.inl ⟨_, Or.inl rfl, hg_xl⟩; exact Or.inr ⟨_, Or.inr rfl, hh_xt⟩]
      · rintro (⟨_, rfl | rfl, rfl⟩ | ⟨_, rfl | rfl, rfl⟩) <;>
          [exact Or.inl hg_xl; exact Or.inl hg_xt; exact Or.inr hh_xl; exact Or.inr hh_xt]
    · rw [isTwoMapStronglyConnected_iff]
      rintro x (rfl | rfl) y (rfl | rfl) <;>
        [exact Relation.TransGen.single (Or.inl hg_xl.symm);
         exact Relation.TransGen.single (Or.inr hh_xl.symm);
         exact Relation.TransGen.single (Or.inl hg_xt.symm);
         exact Relation.TransGen.single (Or.inr hh_xt.symm)]

/-- For $\mu > 1$ and $\gamma \ne 0$, $\{x_\gamma^*, x_\mu^T\}$ contains no bridging points
under $\{L_\gamma, T_\mu\}$. -/
theorem bridgingPoints_logisticTent_twoPoint_eq_empty {μ γ : ℝ} (hμ : 1 < μ) (hγ : γ ≠ 0) :
    bridgingPoints (logisticMap γ) (tentMapFamily μ) {logisticFixedPt γ, tentFixedPt μ} = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx
  rw [mem_bridgingPoints_iff, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with ⟨rfl | rfl, hng, hnh⟩
  · exact hng (mem_periodicPts_of_isFixedPt (isFixedPt_logisticMap_logisticFixedPt hγ))
  · exact hnh (mem_periodicPts_of_isFixedPt (isFixedPt_tentMapFamily_tentFixedPt hμ))

/-- Exact expected Lyapunov exponent along $\gamma = (1 + \mu) / \mu$ ($\mu > 1$) with stationary
weights $(p, 1 - p)$: $E[\lambda_p] = p \ln((\mu - 1)/\mu) + (1 - p) \ln \mu$. -/
theorem twoMapLyapunov_logisticTent_twoPoint {μ : ℝ} (hμ : 1 < μ) (p : ℝ) :
    twoMapLyapunov (logisticMap ((1 + μ) / μ)) (tentMapFamily μ)
        ![logisticFixedPt ((1 + μ) / μ), tentFixedPt μ] ![p, 1 - p] p =
      p * Real.log ((μ - 1) / μ) + (1 - p) * Real.log μ := by
  have hdh1 : |deriv (tentMapFamily μ) (tentFixedPt μ)| = μ := by
    rw [abs_deriv_tentMapFamily_of_ne_half (half_lt_tentFixedPt hμ).ne', abs_of_pos (by linarith)]
  rw [twoMapLyapunov_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, deriv_logisticMap, hdh1,
    logisticFixedPt_condC2 hμ]
  rw [tentFixedPt_apply]
  have hdg0 : |((1 + μ) / μ) * (1 - 2 * (1 / (1 + μ)))| = (μ - 1) / μ := by
    have heq : ((1 + μ) / μ) * (1 - 2 * (1 / (1 + μ))) = (μ - 1) / μ := by field_simp; ring
    rw [heq, abs_of_pos (div_pos (by linarith) (by linarith))]
  have hdg1 : |((1 + μ) / μ) * (1 - 2 * (μ / (1 + μ)))| = (μ - 1) / μ := by
    have heq : ((1 + μ) / μ) * (1 - 2 * (μ / (1 + μ))) = -((μ - 1) / μ) := by field_simp; ring
    rw [heq, abs_neg, abs_of_pos (div_pos (by linarith) (by linarith))]
  have hlt0 : 1 / (1 + μ) < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
  have hdh0 : |deriv (tentMapFamily μ) (1 / (1 + μ))| = μ := by
    rw [abs_deriv_tentMapFamily_of_ne_half hlt0.ne, abs_of_pos (by linarith)]
  rw [hdg0, hdg1, hdh0]; ring

/-- At $p = 1/2$ along $\gamma = (1 + \mu) / \mu$ ($\mu > 1$), the $2$-point logistic-tent
expected Lyapunov exponent is strictly positive if and only if $\mu > 2$. -/
theorem twoMapLyapunov_logisticTent_twoPoint_half_pos_iff {μ : ℝ} (hμ : 1 < μ) :
    0 < twoMapLyapunov (logisticMap ((1 + μ) / μ)) (tentMapFamily μ)
        ![logisticFixedPt ((1 + μ) / μ), tentFixedPt μ] ![1 / 2, 1 / 2] (1 / 2) ↔
      2 < μ := by
  have hvec : (![1 / 2, 1 / 2] : Fin 2 → ℝ) = ![1 / 2, 1 - 1 / 2] := by
    ext i; fin_cases i <;> norm_num
  rw [hvec, twoMapLyapunov_logisticTent_twoPoint hμ (1 / 2)]
  have hcomb : (1 / 2 : ℝ) * Real.log ((μ - 1) / μ) + (1 - 1 / 2) * Real.log μ =
      (1 / 2 : ℝ) * Real.log (μ - 1) := by
    rw [Real.log_div (by linarith) (by linarith)]; ring
  rw [hcomb, mul_pos_iff_of_pos_left (by norm_num), Real.log_pos_iff (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Benchmark $2$-point logistic-tent toss-and-catch at $\mu = 7/5$ and $\gamma = 12/7$ on
$\{5/12, 7/12\}$. -/
theorem isNPointTossAndCatch_two_logisticTent_benchmark :
    IsNPointTossAndCatch (logisticMap (12 / 7)) (tentMapFamily (7 / 5)) 2 {5 / 12, 7 / 12} := by
  have hset : ({5 / 12, 7 / 12} : Set ℝ) =
      {logisticFixedPt (12 / 7), tentFixedPt (7 / 5)} := by
    rw [logisticFixedPt_apply, tentFixedPt_apply]; norm_num
  rw [hset]
  exact (isNPointTossAndCatch_two_logisticTent_iff (by norm_num) (by norm_num)).mpr
    (by rw [logisticTentCondC2_iff]; norm_num)

end TwoPointLogisticTent

/-! ### 4. Three-point logistic-tent toss-and-catch, stationary measure, and Lyapunov exponent -/

section ThreePointLogisticTent

/-- Parameter relation $\gamma = (1 + \mu^2) / \mu$ for $3$-point logistic-tent toss-and-catch. -/
def LogisticTentCondC3 (μ γ : ℝ) : Prop := γ = (1 + μ ^ 2) / μ

/-- Definitional equality for `LogisticTentCondC3`. -/
theorem logisticTentCondC3_def (μ γ : ℝ) : LogisticTentCondC3 μ γ = (γ = (1 + μ ^ 2) / μ) := rfl

@[simp, grind =]
theorem logisticTentCondC3_iff {μ γ : ℝ} : LogisticTentCondC3 μ γ ↔ γ = (1 + μ ^ 2) / μ := Iff.rfl

/-- Ordered $3$-tuple $\bigl(y_-(\mu),\; x_\gamma^*,\; y_+(\mu)\bigr)$ with
$\gamma = (1 + \mu^2) / \mu$ indexing the $3$-point logistic-tent toss-and-catch invariant set. -/
noncomputable def logisticTentThreePointTuple (μ : ℝ) : Fin 3 → ℝ :=
  ![tentPeriodTwoMinus μ, logisticFixedPt ((1 + μ ^ 2) / μ), tentPeriodTwoPlus μ]

/-- Definitional equality for `logisticTentThreePointTuple`. -/
theorem logisticTentThreePointTuple_def (μ : ℝ) :
    logisticTentThreePointTuple μ =
      ![tentPeriodTwoMinus μ, logisticFixedPt ((1 + μ ^ 2) / μ), tentPeriodTwoPlus μ] := rfl

@[simp, grind =]
theorem logisticTentThreePointTuple_zero (μ : ℝ) :
    logisticTentThreePointTuple μ 0 = tentPeriodTwoMinus μ := rfl

@[simp, grind =]
theorem logisticTentThreePointTuple_one (μ : ℝ) :
    logisticTentThreePointTuple μ 1 = logisticFixedPt ((1 + μ ^ 2) / μ) := rfl

@[simp, grind =]
theorem logisticTentThreePointTuple_two (μ : ℝ) :
    logisticTentThreePointTuple μ 2 = tentPeriodTwoPlus μ := rfl

/-- The $3$-point logistic-tent toss-and-catch invariant set $\{y_-(\mu), x_\gamma^*, y_+(\mu)\}$
at $\gamma = (1 + \mu^2) / \mu$. -/
noncomputable def logisticTentThreePointSet (μ : ℝ) : Set ℝ :=
  range (logisticTentThreePointTuple μ)

/-- Definitional equality for `logisticTentThreePointSet`. -/
theorem logisticTentThreePointSet_def (μ : ℝ) :
    logisticTentThreePointSet μ = range (logisticTentThreePointTuple μ) := rfl

@[simp, grind =]
theorem mem_logisticTentThreePointSet_iff {μ x : ℝ} :
    x ∈ logisticTentThreePointSet μ ↔
      x = tentPeriodTwoMinus μ ∨ x = logisticFixedPt ((1 + μ ^ 2) / μ) ∨
        x = tentPeriodTwoPlus μ := by
  rw [logisticTentThreePointSet_def, mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hi
    fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  · rcases hx with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

private lemma logisticFixedPt_condC3 {μ : ℝ} (hμ : 1 < μ) :
    logisticFixedPt ((1 + μ ^ 2) / μ) = (1 - μ + μ ^ 2) / (1 + μ ^ 2) := by
  rw [logisticFixedPt_apply]; field_simp; ring

private lemma half_lt_logisticFixedPt_condC3 {μ : ℝ} (hμ : 1 < μ) :
    1 / 2 < logisticFixedPt ((1 + μ ^ 2) / μ) := by
  rw [logisticFixedPt_condC3 hμ, div_lt_div_iff₀ two_pos (by positivity)]; nlinarith

/-- For $\mu > 1$, `logisticTentThreePointTuple μ` is strictly increasing:
$y_-(\mu) < x_\gamma^* < y_+(\mu)$. -/
theorem strictMono_logisticTentThreePointTuple {μ : ℝ} (hμ : 1 < μ) :
    StrictMono (logisticTentThreePointTuple μ) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i
  · change logisticTentThreePointTuple μ 0 < logisticTentThreePointTuple μ 1
    rw [logisticTentThreePointTuple_zero, logisticTentThreePointTuple_one, tentPeriodTwoMinus_apply,
      logisticFixedPt_condC3 hμ]
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  · change logisticTentThreePointTuple μ 1 < logisticTentThreePointTuple μ 2
    rw [logisticTentThreePointTuple_one, logisticTentThreePointTuple_two,
      logisticFixedPt_condC3 hμ, tentPeriodTwoPlus_apply]
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)

/-- For $\mu > 1$, `logisticTentThreePointTuple μ` is injective. -/
theorem injective_logisticTentThreePointTuple {μ : ℝ} (hμ : 1 < μ) :
    Injective (logisticTentThreePointTuple μ) :=
  (strictMono_logisticTentThreePointTuple hμ).injective

/-- For $\mu > 1$, every point of `logisticTentThreePointSet μ` lies strictly inside $(0, 1)$. -/
theorem logisticTentThreePointSet_subset_Ioo {μ : ℝ} (hμ : 1 < μ) :
    logisticTentThreePointSet μ ⊆ Ioo 0 1 :=
  subset_Ioo_of_strictMono (strictMono_logisticTentThreePointTuple hμ)
    (tentPeriodTwoMinus_pos hμ) (tentPeriodTwoPlus_lt_one hμ)

/-- **Nontrivial intersections of $L_{(1 + \mu^2)/\mu}$ and $T_\mu$**: for $\mu > 1$, both
$y_+(\mu) = \mu^2 / (1 + \mu^2) \in (0, 1)$ and $1 / (1 + \mu^2) \in (0, 1)$ are interior
intersection points of $L_{(1 + \mu^2)/\mu}$ and $T_\mu$. -/
theorem logisticTent_nontrivial_intersections {μ : ℝ} (hμ : 1 < μ) :
    (tentPeriodTwoPlus μ ∈ Ioo (0 : ℝ) 1 ∧
      logisticMap ((1 + μ ^ 2) / μ) (tentPeriodTwoPlus μ) =
        tentMapFamily μ (tentPeriodTwoPlus μ)) ∧
    (1 / (1 + μ ^ 2) ∈ Ioo (0 : ℝ) 1 ∧
      logisticMap ((1 + μ ^ 2) / μ) (1 / (1 + μ ^ 2)) =
        tentMapFamily μ (1 / (1 + μ ^ 2))) := by
  refine ⟨⟨⟨(tentPeriodTwoMinus_pos hμ).trans
      ((tentPeriodTwoMinus_lt_half hμ).trans (half_lt_tentPeriodTwoPlus hμ)),
      tentPeriodTwoPlus_lt_one hμ⟩, ?_⟩, ⟨⟨div_pos one_pos (by positivity), ?_⟩, ?_⟩⟩
  · rw [tentMapFamily_tentPeriodTwoPlus hμ, logisticMap_apply, tentPeriodTwoPlus_apply,
      tentPeriodTwoMinus_apply]; field_simp; ring
  · rw [div_lt_one (by positivity)]; nlinarith
  · have hle : 1 / (1 + μ ^ 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    rw [tentMapFamily_of_le_half hle, logisticMap_apply]; field_simp; ring

private lemma logisticMap_condC3_threePointTuple {μ : ℝ} (hμ : 1 < μ) :
    logisticMap ((1 + μ ^ 2) / μ) (logisticTentThreePointTuple μ 0) =
        logisticTentThreePointTuple μ 1 ∧
      logisticMap ((1 + μ ^ 2) / μ) (logisticTentThreePointTuple μ 1) =
        logisticTentThreePointTuple μ 1 ∧
      logisticMap ((1 + μ ^ 2) / μ) (logisticTentThreePointTuple μ 2) =
        logisticTentThreePointTuple μ 0 := by
  have hγ : (1 + μ ^ 2) / μ ≠ 0 := div_ne_zero (by positivity) (by linarith)
  refine ⟨?_, isFixedPt_logisticMap_logisticFixedPt hγ, ?_⟩
  · rw [logisticTentThreePointTuple_zero, logisticTentThreePointTuple_one, tentPeriodTwoMinus_apply]
    have hinv : μ / (1 + μ ^ 2) = 1 / ((1 + μ ^ 2) / μ) := by field_simp
    rw [hinv]; exact (logisticMap_eq_logisticFixedPt_iff hγ).mpr (Or.inl rfl)
  · rw [logisticTentThreePointTuple_two, logisticTentThreePointTuple_zero,
      (logisticTent_nontrivial_intersections hμ).1.2, tentMapFamily_tentPeriodTwoPlus hμ]

private lemma tentMapFamily_condC3_threePointTuple {μ : ℝ} (hμ : 1 < μ) :
    tentMapFamily μ (logisticTentThreePointTuple μ 0) = logisticTentThreePointTuple μ 2 ∧
      tentMapFamily μ (logisticTentThreePointTuple μ 1) = logisticTentThreePointTuple μ 2 ∧
      tentMapFamily μ (logisticTentThreePointTuple μ 2) = logisticTentThreePointTuple μ 0 := by
  refine ⟨tentMapFamily_tentPeriodTwoMinus hμ, ?_, tentMapFamily_tentPeriodTwoPlus hμ⟩
  rw [logisticTentThreePointTuple_one, logisticTentThreePointTuple_two,
    tentMapFamily_of_half_le (half_lt_logisticFixedPt_condC3 hμ).le, logisticFixedPt_condC3 hμ,
    tentPeriodTwoPlus_apply]; field_simp; ring

/-- **Three-point logistic-tent toss-and-catch realization**: for $\mu > 1$,
`logisticTentThreePointSet μ` is a $3$-point toss-and-catch structure of
$\{L_{(1 + \mu^2)/\mu}, T_\mu\}$. -/
theorem isNPointTossAndCatch_three_logisticTent {μ : ℝ} (hμ : 1 < μ) :
    IsNPointTossAndCatch (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ) 3
      (logisticTentThreePointSet μ) := by
  obtain ⟨hg0, hg1, hg2⟩ := logisticMap_condC3_threePointTuple hμ
  obtain ⟨hh0, hh1, hh2⟩ := tentMapFamily_condC3_threePointTuple hμ
  rw [logisticTentThreePointSet_def]
  refine isNPointTossAndCatch_range_of_cycle (by decide) (logisticTentThreePointTuple μ)
    (injective_logisticTentThreePointTuple hμ) ?_ ?_ ?_ id surjective_id ?_
  · intro i; fin_cases i <;> [exact ⟨1, hg0.symm⟩; exact ⟨1, hg1.symm⟩; exact ⟨0, hg2.symm⟩]
  · intro i; fin_cases i <;> [exact ⟨2, hh0.symm⟩; exact ⟨2, hh1.symm⟩; exact ⟨0, hh2.symm⟩]
  · intro i; fin_cases i <;> [exact ⟨2, Or.inl hg2⟩; exact ⟨0, Or.inl hg0⟩; exact ⟨0, Or.inr hh0⟩]
  · intro i; rw [twoMapStep_iff]; fin_cases i <;>
      [exact Or.inl hg0.symm; exact Or.inr hh1.symm; exact Or.inl hg2.symm]

/-- **Absence of bridging points in the $3$-point logistic-tent toss-and-catch**: for $\mu > 1$,
`bridgingPoints (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ) (logisticTentThreePointSet μ)`
is empty. -/
theorem bridgingPoints_logisticTentThreePointSet_eq_empty {μ : ℝ} (hμ : 1 < μ) :
    bridgingPoints (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
      (logisticTentThreePointSet μ) = ∅ := by
  have hγ : (1 + μ ^ 2) / μ ≠ 0 := div_ne_zero (by positivity) (by linarith)
  rw [eq_empty_iff_forall_notMem]; intro x hx
  rw [mem_bridgingPoints_iff, mem_logisticTentThreePointSet_iff] at hx
  rcases hx with ⟨rfl | rfl | rfl, hng, hnh⟩
  · exact hnh (mem_periodicPts_of_minimalPeriod_pos
      (by rw [minimalPeriod_tentMapFamily_tentPeriodTwoMinus hμ]; decide))
  · exact hng (mem_periodicPts_of_isFixedPt (isFixedPt_logisticMap_logisticFixedPt hγ))
  · exact hnh (mem_periodicPts_of_minimalPeriod_pos
      (by rw [minimalPeriod_tentMapFamily_tentPeriodTwoPlus hμ]; decide))

/-- Benchmark $3$-point logistic-tent toss-and-catch at $\mu = 7/5$ and $\gamma = 74/35$ on
$\{35/74, 39/74, 49/74\}$. -/
theorem isNPointTossAndCatch_three_logisticTent_benchmark :
    IsNPointTossAndCatch (logisticMap (74 / 35)) (tentMapFamily (7 / 5)) 3
      {35 / 74, 39 / 74, 49 / 74} := by
  have hγ : (74 / 35 : ℝ) = (1 + (7 / 5 : ℝ) ^ 2) / (7 / 5) := by norm_num
  have hset : ({35 / 74, 39 / 74, 49 / 74} : Set ℝ) = logisticTentThreePointSet (7 / 5) := by
    ext x
    rw [mem_logisticTentThreePointSet_iff, tentPeriodTwoMinus_apply, logisticFixedPt_apply,
      tentPeriodTwoPlus_apply, mem_insert_iff, mem_insert_iff, mem_singleton_iff]; norm_num
  rw [hγ, hset]; exact isNPointTossAndCatch_three_logisticTent (by norm_num)

/-- Stationary probability distribution $\pi = \bigl(\frac{1 - p}{2 - p},\; \frac{p}{2 - p},\;
\frac{1 - p}{2 - p}\bigr)$ on `logisticTentThreePointTuple μ`. -/
noncomputable def logisticTentThreePointStationary (p : ℝ) : Fin 3 → ℝ :=
  ![(1 - p) / (2 - p), p / (2 - p), (1 - p) / (2 - p)]

/-- Definitional equality for `logisticTentThreePointStationary`. -/
theorem logisticTentThreePointStationary_def (p : ℝ) :
    logisticTentThreePointStationary p = ![(1 - p) / (2 - p), p / (2 - p), (1 - p) / (2 - p)] :=
  rfl

@[simp, grind =]
theorem logisticTentThreePointStationary_zero (p : ℝ) :
    logisticTentThreePointStationary p 0 = (1 - p) / (2 - p) := rfl

@[simp, grind =]
theorem logisticTentThreePointStationary_one (p : ℝ) :
    logisticTentThreePointStationary p 1 = p / (2 - p) := rfl

@[simp, grind =]
theorem logisticTentThreePointStationary_two (p : ℝ) :
    logisticTentThreePointStationary p 2 = (1 - p) / (2 - p) := rfl

/-- For $p \in [0, 1]$, `logisticTentThreePointStationary p` is a probability distribution. -/
theorem isProbDist_logisticTentThreePointStationary {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbDist (logisticTentThreePointStationary p) := by
  rw [isProbDist_iff]
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hden : 0 < 2 - p := by linarith
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact div_nonneg hp1 hden.le
    · exact div_nonneg hp0 hden.le
    · exact div_nonneg hp1 hden.le
  · rw [Fin.sum_univ_three, logisticTentThreePointStationary_zero,
      logisticTentThreePointStationary_one, logisticTentThreePointStationary_two]
    field_simp; ring

/-- For $\mu > 1$, `logisticTentThreePointStationary p` is stationary for the Markov transition
matrix of $\{L_{(1 + \mu^2)/\mu}, T_\mu\}$ on `logisticTentThreePointTuple μ`. -/
theorem isStationaryMeasure_logisticTentThreePointStationary {μ p : ℝ} (hμ : 1 < μ) :
    IsStationaryMeasure
      (twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
        (logisticTentThreePointTuple μ) p)
      (logisticTentThreePointStationary p) := by
  obtain ⟨hg0, hg1, hg2⟩ := logisticMap_condC3_threePointTuple hμ
  obtain ⟨hh0, hh1, hh2⟩ := tentMapFamily_condC3_threePointTuple hμ
  have hinj := injective_logisticTentThreePointTuple hμ
  have h01 : logisticTentThreePointTuple μ 0 ≠ logisticTentThreePointTuple μ 1 :=
    hinj.ne (by decide)
  have h02 : logisticTentThreePointTuple μ 0 ≠ logisticTentThreePointTuple μ 2 :=
    hinj.ne (by decide)
  have h12 : logisticTentThreePointTuple μ 1 ≠ logisticTentThreePointTuple μ 2 :=
    hinj.ne (by decide)
  rw [isStationaryMeasure_iff]; ext j
  have hcol : ∀ k : Fin 3,
      (logisticTentThreePointStationary p ᵥ*
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p) k =
      logisticTentThreePointStationary p 0 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 0 k +
      logisticTentThreePointStationary p 1 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 1 k +
      logisticTentThreePointStationary p 2 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 2 k := fun k ↦ by
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  rw [hcol]
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · change logisticTentThreePointStationary p 0 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 0 0 +
      logisticTentThreePointStationary p 1 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 1 0 +
      logisticTentThreePointStationary p 2 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 2 0 = logisticTentThreePointStationary p 0
    simp only [twoMapTransitionMatrix_apply, logisticTentThreePointStationary_zero,
      logisticTentThreePointStationary_one, logisticTentThreePointStationary_two,
      hg0, hg1, hg2, hh0, hh1, hh2, ↓reduceIte, h01.symm, h02.symm]; ring
  · change logisticTentThreePointStationary p 0 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 0 1 +
      logisticTentThreePointStationary p 1 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 1 1 +
      logisticTentThreePointStationary p 2 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 2 1 = logisticTentThreePointStationary p 1
    simp only [twoMapTransitionMatrix_apply, logisticTentThreePointStationary_zero,
      logisticTentThreePointStationary_one, logisticTentThreePointStationary_two,
      hg0, hg1, hg2, hh0, hh1, hh2, ↓reduceIte, h01, h12.symm]; ring
  · change logisticTentThreePointStationary p 0 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 0 2 +
      logisticTentThreePointStationary p 1 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 1 2 +
      logisticTentThreePointStationary p 2 *
        twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
          (logisticTentThreePointTuple μ) p 2 2 = logisticTentThreePointStationary p 2
    simp only [twoMapTransitionMatrix_apply, logisticTentThreePointStationary_zero,
      logisticTentThreePointStationary_one, logisticTentThreePointStationary_two,
      hg0, hg1, hg2, hh0, hh1, hh2, ↓reduceIte, h02, h12]; ring
  · omega

/-- **Uniqueness of the $3$-point logistic-tent stationary distribution**: for $\mu > 1$ and
$p \in (0, 1)$, `logisticTentThreePointStationary p` is the unique stationary probability
distribution on `logisticTentThreePointTuple μ`. -/
theorem eq_logisticTentThreePointStationary_of_isStationaryMeasure {μ p : ℝ} (hμ : 1 < μ)
    (hp : p ∈ Ioo (0 : ℝ) 1) {π : Fin 3 → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure
      (twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
        (logisticTentThreePointTuple μ) p) π) :
    π = logisticTentThreePointStationary p := by
  obtain ⟨hg0, hg1, hg2⟩ := logisticMap_condC3_threePointTuple hμ
  obtain ⟨hh0, hh1, hh2⟩ := tentMapFamily_condC3_threePointTuple hμ
  have hg_mem : ∀ i, logisticMap ((1 + μ ^ 2) / μ) (logisticTentThreePointTuple μ i) ∈
      range (logisticTentThreePointTuple μ) := fun i ↦ by
    fin_cases i <;> [exact ⟨1, hg0.symm⟩; exact ⟨1, hg1.symm⟩; exact ⟨0, hg2.symm⟩]
  have hh_mem : ∀ i, tentMapFamily μ (logisticTentThreePointTuple μ i) ∈
      range (logisticTentThreePointTuple μ) := fun i ↦ by
    fin_cases i <;> [exact ⟨2, hh0.symm⟩; exact ⟨2, hh1.symm⟩; exact ⟨0, hh2.symm⟩]
  have hIrr : (twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
      (logisticTentThreePointTuple μ) p).IsIrreducible :=
    (isIrreducible_twoMapTransitionMatrix_iff hg_mem hh_mem hp).mpr
      (isNPointTossAndCatch_three_logisticTent hμ).1.2.2.2
  have hdiag : 0 < twoMapTransitionMatrix (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
      (logisticTentThreePointTuple μ) p 1 1 := by
    simp only [twoMapTransitionMatrix_apply, hg1, ↓reduceIte]
    have hnn : 0 ≤ (if tentMapFamily μ (logisticTentThreePointTuple μ 1) =
        logisticTentThreePointTuple μ 1 then 1 - p else 0) := by
      split_ifs <;> linarith [hp.2]
    linarith [hp.1]
  have hPrim := isPrimitive_of_isIrreducible_of_diag_pos hIrr hdiag
  have hstoch := twoMapTransitionMatrix_mem_rowStochastic
    (injective_logisticTentThreePointTuple hμ) hg_mem hh_mem ⟨hp.1.le, hp.2.le⟩
  exact eq_of_isStationaryMeasure_of_isPrimitive hstoch hPrim hπ_prob
    (isProbDist_logisticTentThreePointStationary ⟨hp.1.le, hp.2.le⟩) hπ_stat
    (isStationaryMeasure_logisticTentThreePointStationary hμ)

/-- **Exact expected Lyapunov exponent for the $3$-point logistic-tent toss-and-catch**: for
$\mu > 1$ and $p \ne 2$,
$E[\lambda_p] = \frac{p(3 - p)}{2 - p} \ln(\mu - 1) + \frac{p(1 - p)}{2 - p} \ln(\mu + 1) +
(1 - 2p) \ln \mu$. -/
theorem twoMapLyapunov_logisticTent_threePoint {μ p : ℝ} (hμ : 1 < μ) (hp : p ≠ 2) :
    twoMapLyapunov (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
        (logisticTentThreePointTuple μ) (logisticTentThreePointStationary p) p =
      (p * (3 - p) / (2 - p)) * Real.log (μ - 1) +
        (p * (1 - p) / (2 - p)) * Real.log (μ + 1) + (1 - 2 * p) * Real.log μ := by
  have hμ0 : μ ≠ 0 := by linarith
  have hμ1 : 0 < μ - 1 := by linarith
  have hμp : 0 < μ + 1 := by linarith
  have hp2 : 2 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [twoMapLyapunov_def, Fin.sum_univ_three]
  simp only [logisticTentThreePointStationary_zero, logisticTentThreePointStationary_one,
    logisticTentThreePointStationary_two, logisticTentThreePointTuple_zero,
    logisticTentThreePointTuple_one, logisticTentThreePointTuple_two, deriv_logisticMap]
  have hdh0 : |deriv (tentMapFamily μ) (tentPeriodTwoMinus μ)| = μ := by
    rw [abs_deriv_tentMapFamily_of_ne_half (tentPeriodTwoMinus_lt_half hμ).ne,
      abs_of_pos (by linarith)]
  have hdh1 : |deriv (tentMapFamily μ) (logisticFixedPt ((1 + μ ^ 2) / μ))| = μ := by
    rw [abs_deriv_tentMapFamily_of_ne_half (half_lt_logisticFixedPt_condC3 hμ).ne',
      abs_of_pos (by linarith)]
  have hdh2 : |deriv (tentMapFamily μ) (tentPeriodTwoPlus μ)| = μ := by
    rw [abs_deriv_tentMapFamily_of_ne_half (half_lt_tentPeriodTwoPlus hμ).ne',
      abs_of_pos (by linarith)]
  have hdg0 : |((1 + μ ^ 2) / μ) * (1 - 2 * tentPeriodTwoMinus μ)| = (μ - 1) ^ 2 / μ := by
    rw [tentPeriodTwoMinus_apply]
    have heq : ((1 + μ ^ 2) / μ) * (1 - 2 * (μ / (1 + μ ^ 2))) = (μ - 1) ^ 2 / μ := by
      field_simp; ring
    rw [heq, abs_of_pos (div_pos (sq_pos_of_pos hμ1) (by linarith))]
  have hdg1 : |((1 + μ ^ 2) / μ) * (1 - 2 * logisticFixedPt ((1 + μ ^ 2) / μ))| =
      (μ - 1) ^ 2 / μ := by
    rw [logisticFixedPt_condC3 hμ]
    have heq : ((1 + μ ^ 2) / μ) * (1 - 2 * ((1 - μ + μ ^ 2) / (1 + μ ^ 2))) =
        -((μ - 1) ^ 2 / μ) := by field_simp; ring
    rw [heq, abs_neg, abs_of_pos (div_pos (sq_pos_of_pos hμ1) (by linarith))]
  have hdg2 : |((1 + μ ^ 2) / μ) * (1 - 2 * tentPeriodTwoPlus μ)| =
      (μ - 1) * (μ + 1) / μ := by
    rw [tentPeriodTwoPlus_apply]
    have heq : ((1 + μ ^ 2) / μ) * (1 - 2 * (μ ^ 2 / (1 + μ ^ 2))) =
        -((μ - 1) * (μ + 1) / μ) := by field_simp; ring
    rw [heq, abs_neg, abs_of_pos (div_pos (mul_pos hμ1 hμp) (by linarith))]
  rw [hdh0, hdh1, hdh2, hdg0, hdg1, hdg2,
    Real.log_div (sq_pos_of_pos hμ1).ne' hμ0, Real.log_pow,
    Real.log_div (mul_pos hμ1 hμp).ne' hμ0, Real.log_mul hμ1.ne' hμp.ne']
  push_cast; field_simp; ring

private lemma twoMapLyapunov_logisticTent_threePoint_half {μ : ℝ} (hμ : 1 < μ) :
    twoMapLyapunov (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
        (logisticTentThreePointTuple μ) (logisticTentThreePointStationary (1 / 2)) (1 / 2) =
      (1 / 6 : ℝ) * Real.log ((μ - 1) ^ 5 * (μ + 1)) := by
  rw [twoMapLyapunov_logisticTent_threePoint hμ (by norm_num),
    Real.log_mul (pow_ne_zero 5 (by linarith)) (by linarith), Real.log_pow]
  push_cast; ring

/-- At $p = 1/2$, the $3$-point logistic-tent expected Lyapunov exponent is strictly positive for
all $\mu \ge 1.82$. -/
theorem twoMapLyapunov_logisticTent_threePoint_half_pos_of_ge {μ : ℝ} (hμ : 182 / 100 ≤ μ) :
    0 < twoMapLyapunov (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
      (logisticTentThreePointTuple μ) (logisticTentThreePointStationary (1 / 2)) (1 / 2) := by
  have hμ1 : 1 < μ := by linarith
  have hpow : (82 / 100 : ℝ) ^ 5 ≤ (μ - 1) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have hmul : (82 / 100 : ℝ) ^ 5 * (282 / 100) ≤ (μ - 1) ^ 5 * (μ + 1) :=
    mul_le_mul hpow (by linarith) (by norm_num) (pow_nonneg (by linarith) 5)
  have hgt1 : 1 < (μ - 1) ^ 5 * (μ + 1) := by
    linarith [show (1 : ℝ) < (82 / 100 : ℝ) ^ 5 * (282 / 100) by norm_num]
  rw [twoMapLyapunov_logisticTent_threePoint_half hμ1]
  exact mul_pos (by norm_num) (Real.log_pos hgt1)

/-- At $p = 1/2$, the $3$-point logistic-tent expected Lyapunov exponent is strictly negative for
all $1 < \mu \le 1.81$. -/
theorem twoMapLyapunov_logisticTent_threePoint_half_neg_of_le {μ : ℝ}
    (hμ1 : 1 < μ) (hμ2 : μ ≤ 181 / 100) :
    twoMapLyapunov (logisticMap ((1 + μ ^ 2) / μ)) (tentMapFamily μ)
      (logisticTentThreePointTuple μ) (logisticTentThreePointStationary (1 / 2)) (1 / 2) < 0 := by
  have hpow : (μ - 1) ^ 5 ≤ (81 / 100 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 5
  have hmul : (μ - 1) ^ 5 * (μ + 1) ≤ (81 / 100 : ℝ) ^ 5 * (281 / 100) :=
    mul_le_mul hpow (by linarith) (by linarith) (by norm_num)
  have hlt1 : (μ - 1) ^ 5 * (μ + 1) < 1 := by
    linarith [show (81 / 100 : ℝ) ^ 5 * (281 / 100) < 1 by norm_num]
  rw [twoMapLyapunov_logisticTent_threePoint_half hμ1]
  exact mul_neg_of_pos_of_neg (by norm_num)
    (Real.log_neg (mul_pos (pow_pos (by linarith) 5) (by linarith)) hlt1)

end ThreePointLogisticTent

end Papers.arxiv_2604_13124
