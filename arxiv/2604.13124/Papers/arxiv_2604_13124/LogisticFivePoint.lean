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

public import Papers.arxiv_2604_13124.Defs

/-!
# Five-Point Toss-and-Catch and Bridging Point in Logistic IFS

This module formalizes the $5$-point toss-and-catch structure and its unique bridging point in a
two-map logistic iterated function system $\{L_\alpha, L_\beta\}$ where
$L_\gamma(x) = \gamma x (1 - x)$:

1. **Cardano parameter pair (`logisticAlphaC5`, `logisticBetaC5`)**: affine relation
   $\beta = 2\alpha - 1$, minimal cubic equation $2(\alpha - 1)^3 - 2(\alpha - 1) - 1 = 0$, root
   uniqueness, and four-decimal rational enclosures
   $\alpha \in (2.1914, 2.1915)$ and $\beta \in (3.3829, 3.3830)$.
2. **Exact parameter system (`Papers.arxiv_2604_13124.LogisticCondC5`)**: unique solvability of
   the five transition equations `(Cond. 5a)`–`(Cond. 5e)` for $\alpha \ne 0$ and $\beta > 3$.
3. **Five-point toss-and-catch realization and bridging point (`logisticFivePointSet`)**: strict
   monotonicity of `logisticFivePointTuple`, $5$-point toss-and-catch invariance and strong
   connectivity, and identification of the unique bridging point $\{1 / \beta\}$.

## Main declarations

- `Papers.arxiv_2604_13124.logisticAlphaC5`, `Papers.arxiv_2604_13124.logisticBetaC5`,
  `Papers.arxiv_2604_13124.logisticBetaC5_eq_two_mul_sub_one`,
  `Papers.arxiv_2604_13124.two_mul_logisticAlphaC5_sub_one_cubed`,
  `Papers.arxiv_2604_13124.two_mul_cubed_sub_two_mul_sub_one_eq_zero_iff`,
  `Papers.arxiv_2604_13124.logisticAlphaC5_bounds`,
  `Papers.arxiv_2604_13124.logisticBetaC5_bounds`.
- `Papers.arxiv_2604_13124.LogisticCondC5`, `Papers.arxiv_2604_13124.logisticCondC5_iff_eq`,
  `Papers.arxiv_2604_13124.logisticFivePointTuple`,
  `Papers.arxiv_2604_13124.logisticFivePointSet`,
  `Papers.arxiv_2604_13124.strictMono_logisticFivePointTuple`,
  `Papers.arxiv_2604_13124.isNPointTossAndCatch_five_logisticC5`,
  `Papers.arxiv_2604_13124.bridgingPoints_logisticFivePointSet`,
  `Papers.arxiv_2604_13124.nonempty_bridgingPoints_logisticFivePointSet`.

## Source correspondence

- Preprint version: `arXiv:2604.13124v2`.
- `main.tex`, Section II (`fig:5points`, `fig:5p-tac`, `(Cond. 5)`, `(Cond. 5a)`–`(Cond. 5e)`):
  `logisticAlphaC5`, `logisticBetaC5`, `logisticBetaC5_eq_two_mul_sub_one`,
  `two_mul_logisticAlphaC5_sub_one_cubed`, `two_mul_cubed_sub_two_mul_sub_one_eq_zero_iff`,
  `logisticAlphaC5_bounds`, `logisticBetaC5_bounds`, `LogisticCondC5`, `logisticCondC5_iff_eq`,
  `logisticFivePointTuple`, `logisticFivePointSet`, `strictMono_logisticFivePointTuple`,
  `isNPointTossAndCatch_five_logisticC5`, `bridgingPoints_logisticFivePointSet`,
  `nonempty_bridgingPoints_logisticFivePointSet`.
-/

@[expose] public section

namespace Papers.arxiv_2604_13124

open Dynamics Set Function

section FivePointLogistic

/-- Exact Cardano parameter $\alpha = 1 + \frac{1}{6}\bigl(\sqrt[3]{54 - 6\sqrt{33}} +
\sqrt[3]{54 + 6\sqrt{33}}\bigr)$ for the $5$-point logistic toss-and-catch structure. -/
noncomputable def logisticAlphaC5 : ℝ :=
  1 + (1 / 6 : ℝ) * ((54 - 6 * √33) ^ (1 / 3 : ℝ) + (54 + 6 * √33) ^ (1 / 3 : ℝ))

/-- Definitional equality for `logisticAlphaC5`. -/
theorem logisticAlphaC5_def :
    logisticAlphaC5 =
      1 + (1 / 6 : ℝ) * ((54 - 6 * √33) ^ (1 / 3 : ℝ) + (54 + 6 * √33) ^ (1 / 3 : ℝ)) := rfl

/-- Exact Cardano parameter $\beta = 1 + \frac{1}{3}\bigl(\sqrt[3]{54 - 6\sqrt{33}} +
\sqrt[3]{54 + 6\sqrt{33}}\bigr)$ for the $5$-point logistic toss-and-catch structure. -/
noncomputable def logisticBetaC5 : ℝ :=
  1 + (1 / 3 : ℝ) * ((54 - 6 * √33) ^ (1 / 3 : ℝ) + (54 + 6 * √33) ^ (1 / 3 : ℝ))

/-- Definitional equality for `logisticBetaC5`. -/
theorem logisticBetaC5_def :
    logisticBetaC5 =
      1 + (1 / 3 : ℝ) * ((54 - 6 * √33) ^ (1 / 3 : ℝ) + (54 + 6 * √33) ^ (1 / 3 : ℝ)) := rfl

/-- Exact affine relation `logisticBetaC5 = 2 * logisticAlphaC5 - 1`. -/
theorem logisticBetaC5_eq_two_mul_sub_one :
    logisticBetaC5 = 2 * logisticAlphaC5 - 1 := by
  rw [logisticAlphaC5_def, logisticBetaC5_def]; ring

private lemma six_mul_sqrt_33_bounds : 34 < 6 * √33 ∧ 6 * √33 < 35 := by
  have hsq : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √33 := Real.sqrt_nonneg 33
  constructor <;> nlinarith

/-- Minimal cubic equation $2(\alpha - 1)^3 - 2(\alpha - 1) - 1 = 0$ satisfied by
`logisticAlphaC5`. -/
theorem two_mul_logisticAlphaC5_sub_one_cubed :
    2 * (logisticAlphaC5 - 1) ^ 3 - 2 * (logisticAlphaC5 - 1) - 1 = 0 := by
  obtain ⟨_, hlt⟩ := six_mul_sqrt_33_bounds
  have hnn : 0 ≤ √33 := Real.sqrt_nonneg 33
  have hsq : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hc := add_rpow_one_third_cubed (a := 54 - 6 * √33) (b := 54 + 6 * √33)
    (p := 12) (by linarith) (by linarith) (by norm_num) (by nlinarith)
  rw [logisticAlphaC5_def]; linear_combination (1 / 108 : ℝ) * hc

private lemma two_lt_logisticAlphaC5 : 2 < logisticAlphaC5 := by
  obtain ⟨hgt, hlt⟩ := six_mul_sqrt_33_bounds
  have hu : 2 < (54 - 6 * √33) ^ (1 / 3 : ℝ) :=
    lt_of_pow_three_lt (by norm_num) (Real.rpow_nonneg (by linarith) _)
      (by rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by linarith)]; norm_num; linarith)
  have hv : 4 < (54 + 6 * √33) ^ (1 / 3 : ℝ) :=
    lt_of_pow_three_lt (by norm_num) (Real.rpow_nonneg (by linarith) _)
      (by rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by linarith)]; norm_num; linarith)
  rw [logisticAlphaC5_def]; linarith

private lemma logisticAlphaC5_tight_bounds :
    219145 / 100000 < logisticAlphaC5 ∧ logisticAlphaC5 < 21915 / 10000 := by
  have htgt : 1 < logisticAlphaC5 - 1 := by linarith [two_lt_logisticAlphaC5]
  have hb := depressed_cubic_bounds (c := 1) (d := 1 / 2)
    (a := 119145 / 100000) (b := 11915 / 10000) (t := logisticAlphaC5 - 1)
    (by nlinarith) (by nlinarith)
    (by linear_combination (1 / 2 : ℝ) * two_mul_logisticAlphaC5_sub_one_cubed)
    (by norm_num) (by norm_num)
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Tight four-decimal rational enclosure $2.1914 < \alpha < 2.1915$ for `logisticAlphaC5`. -/
theorem logisticAlphaC5_bounds :
    21914 / 10000 < logisticAlphaC5 ∧ logisticAlphaC5 < 21915 / 10000 :=
  ⟨by linarith [logisticAlphaC5_tight_bounds.1], logisticAlphaC5_tight_bounds.2⟩

/-- Tight four-decimal rational enclosure $3.3829 < \beta < 3.3830$ for `logisticBetaC5`. -/
theorem logisticBetaC5_bounds :
    33829 / 10000 < logisticBetaC5 ∧ logisticBetaC5 < 33830 / 10000 := by
  obtain ⟨hlo, hhi⟩ := logisticAlphaC5_tight_bounds
  rw [logisticBetaC5_eq_two_mul_sub_one]; exact ⟨by linarith, by linarith⟩

/-- Ordering `logisticAlphaC5 < logisticBetaC5`. -/
theorem logisticAlphaC5_lt_logisticBetaC5 : logisticAlphaC5 < logisticBetaC5 := by
  linarith [logisticAlphaC5_bounds.2, logisticBetaC5_bounds.1]

/-- Lower period-$2$ threshold $3 < \beta$ for `logisticBetaC5`. -/
theorem three_lt_logisticBetaC5 : 3 < logisticBetaC5 := by linarith [logisticBetaC5_bounds.1]

/-- Upper unit-interval invariance bound $\beta < 4$ for `logisticBetaC5`. -/
theorem logisticBetaC5_lt_four : logisticBetaC5 < 4 := by linarith [logisticBetaC5_bounds.2]

/-- Uniqueness of the real root of $2 t^3 - 2 t - 1 = 0$: the unique real solution is
`logisticAlphaC5 - 1`. -/
theorem two_mul_cubed_sub_two_mul_sub_one_eq_zero_iff {t : ℝ} :
    2 * t ^ 3 - 2 * t - 1 = 0 ↔ t = logisticAlphaC5 - 1 :=
  ⟨fun ht ↦ eq_of_depressed_cubic_eq (c := 1) (d := 1 / 2)
      (by nlinarith [logisticAlphaC5_bounds.1]) (by linarith)
      (by linarith [two_mul_logisticAlphaC5_sub_one_cubed]),
    fun h ↦ h ▸ two_mul_logisticAlphaC5_sub_one_cubed⟩

/-- At `logisticBetaC5`, the lower period-$2$ endpoint equals $1 / \alpha$ where
$\alpha =$ `logisticAlphaC5`. -/
theorem logisticPeriodTwoMinus_logisticBetaC5 :
    logisticPeriodTwoMinus logisticBetaC5 = 1 / logisticAlphaC5 := by
  obtain ⟨hα_lo, _⟩ := logisticAlphaC5_bounds
  have hβ : 3 < logisticBetaC5 := three_lt_logisticBetaC5
  have hα0 : logisticAlphaC5 ≠ 0 := by linarith
  have hquad : logisticBetaC5 ^ 2 * (1 / logisticAlphaC5) ^ 2 -
      logisticBetaC5 * (logisticBetaC5 + 1) * (1 / logisticAlphaC5) +
      (logisticBetaC5 + 1) = 0 := by
    field_simp; rw [logisticBetaC5_eq_two_mul_sub_one]
    linear_combination -two_mul_logisticAlphaC5_sub_one_cubed
  rcases eq_periodTwoMinus_or_plus_of_quad hβ hquad with hm | hp
  · exact hm.symm
  · exfalso
    have hlt_half : 1 / logisticAlphaC5 < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
    have hhalf_lt : 1 / 2 < logisticPeriodTwoPlus logisticBetaC5 := by
      rw [logisticPeriodTwoPlus_apply, div_lt_div_iff₀ two_pos (by linarith)]
      linarith [Real.sqrt_nonneg ((logisticBetaC5 + 1) * (logisticBetaC5 - 3))]
    linarith [hp]

/-- At `logisticBetaC5`, the upper period-$2$ endpoint simplifies rationally to $1 / (\alpha - 1)$
where $\alpha =$ `logisticAlphaC5`. -/
theorem logisticPeriodTwoPlus_logisticBetaC5 :
    logisticPeriodTwoPlus logisticBetaC5 = 1 / (logisticAlphaC5 - 1) := by
  have hβ0 : logisticBetaC5 ≠ 0 := by linarith [three_lt_logisticBetaC5]
  have hα0 : logisticAlphaC5 ≠ 0 := by linarith [logisticAlphaC5_bounds.1]
  have hα1 : logisticAlphaC5 - 1 ≠ 0 := by linarith [logisticAlphaC5_bounds.1]
  have hsum := logisticPeriodTwo_sum hβ0
  rw [logisticPeriodTwoMinus_logisticBetaC5] at hsum
  rw [show logisticPeriodTwoPlus logisticBetaC5 =
      (logisticBetaC5 + 1) / logisticBetaC5 - 1 / logisticAlphaC5 by linarith]
  field_simp; rw [logisticBetaC5_eq_two_mul_sub_one]
  linear_combination two_mul_logisticAlphaC5_sub_one_cubed

/-- System of five transition equations characterizing the $5$-point logistic toss-and-catch
structure: $L_\beta(x_\alpha^*) = x_+(\beta)$, $L_\alpha(x_-(\beta)) = x_\alpha^*$,
$L_\alpha(x_\beta^*) = x_-(\beta)$, $L_\alpha(1 / \beta) = x_-(\beta)$, and
$L_\alpha(x_+(\beta)) = 1 / \beta$. -/
def LogisticCondC5 (α β : ℝ) : Prop :=
  logisticMap β (logisticFixedPt α) = logisticPeriodTwoPlus β ∧
    logisticMap α (logisticPeriodTwoMinus β) = logisticFixedPt α ∧
    logisticMap α (logisticFixedPt β) = logisticPeriodTwoMinus β ∧
    logisticMap α (1 / β) = logisticPeriodTwoMinus β ∧
    logisticMap α (logisticPeriodTwoPlus β) = 1 / β

/-- Definitional equality for `LogisticCondC5`. -/
theorem logisticCondC5_def (α β : ℝ) :
    LogisticCondC5 α β =
      (logisticMap β (logisticFixedPt α) = logisticPeriodTwoPlus β ∧
        logisticMap α (logisticPeriodTwoMinus β) = logisticFixedPt α ∧
        logisticMap α (logisticFixedPt β) = logisticPeriodTwoMinus β ∧
        logisticMap α (1 / β) = logisticPeriodTwoMinus β ∧
        logisticMap α (logisticPeriodTwoPlus β) = 1 / β) := rfl

@[simp, grind =]
theorem logisticCondC5_iff {α β : ℝ} :
    LogisticCondC5 α β ↔
      logisticMap β (logisticFixedPt α) = logisticPeriodTwoPlus β ∧
        logisticMap α (logisticPeriodTwoMinus β) = logisticFixedPt α ∧
        logisticMap α (logisticFixedPt β) = logisticPeriodTwoMinus β ∧
        logisticMap α (1 / β) = logisticPeriodTwoMinus β ∧
        logisticMap α (logisticPeriodTwoPlus β) = 1 / β := Iff.rfl

/-- The Cardano pair `(logisticAlphaC5, logisticBetaC5)` satisfies `LogisticCondC5`. -/
theorem logisticCondC5_logisticAlphaC5_logisticBetaC5 :
    LogisticCondC5 logisticAlphaC5 logisticBetaC5 := by
  have hα0 : logisticAlphaC5 ≠ 0 := by linarith [logisticAlphaC5_bounds.1]
  have hα1 : logisticAlphaC5 - 1 ≠ 0 := by linarith [logisticAlphaC5_bounds.1]
  have hβ0 : logisticBetaC5 ≠ 0 := by linarith [three_lt_logisticBetaC5]
  have hcub := two_mul_logisticAlphaC5_sub_one_cubed
  have hd : logisticMap logisticAlphaC5 (1 / logisticBetaC5) =
      logisticPeriodTwoMinus logisticBetaC5 := by
    rw [logisticPeriodTwoMinus_logisticBetaC5, logisticMap_apply]; field_simp
    rw [logisticBetaC5_eq_two_mul_sub_one]; linear_combination hcub
  rw [logisticCondC5_iff]; refine ⟨?_, ?_, ?_, hd, ?_⟩
  · rw [logisticFixedPt_apply, logisticPeriodTwoPlus_logisticBetaC5, logisticMap_apply]
    field_simp; rw [logisticBetaC5_eq_two_mul_sub_one]; linear_combination hcub
  · rw [logisticPeriodTwoMinus_logisticBetaC5]
    exact (logisticMap_eq_logisticFixedPt_iff hα0).mpr (Or.inl rfl)
  · rwa [← one_sub_logisticFixedPt hβ0, logisticMap_one_sub] at hd
  · rw [logisticPeriodTwoPlus_logisticBetaC5, logisticMap_apply]
    field_simp; rw [logisticBetaC5_eq_two_mul_sub_one]; linear_combination hcub

/-- **Exact solution and uniqueness of `LogisticCondC5`**: for $\alpha \ne 0$ and $\beta > 3$,
`LogisticCondC5 α β` holds if and only if $\alpha =$ `logisticAlphaC5` and
$\beta =$ `logisticBetaC5`. -/
theorem logisticCondC5_iff_eq {α β : ℝ} (hα : α ≠ 0) (hβ : 3 < β) :
    LogisticCondC5 α β ↔ α = logisticAlphaC5 ∧ β = logisticBetaC5 := by
  refine ⟨fun hC5 ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ logisticCondC5_logisticAlphaC5_logisticBetaC5⟩
  rw [logisticCondC5_iff] at hC5; rcases hC5 with ⟨_, hb, _, hd, _⟩
  have hβ0 : β ≠ 0 := by linarith
  have hquad := logisticPeriodTwoMinus_quad hβ
  rcases (logisticMap_eq_logisticFixedPt_iff hα).mp hb with hxmin_inv | hxmin_fix
  · rw [hxmin_inv] at hquad hd
    have heqA : β ^ 2 - α * β * (β + 1) + α ^ 2 * (β + 1) = 0 := by
      have hid : α ^ 2 * (β ^ 2 * (1 / α) ^ 2 - β * (β + 1) * (1 / α) + (β + 1)) =
          β ^ 2 - α * β * (β + 1) + α ^ 2 * (β + 1) := by field_simp
      rw [hquad, mul_zero] at hid; exact hid.symm
    have heqB : α ^ 2 * (β - 1) - β ^ 2 = 0 := by
      rw [logisticMap_apply] at hd
      have hsub : α * (1 / β) * (1 - 1 / β) - 1 / α = 0 := sub_eq_zero.mpr hd
      have hid : α * β ^ 2 * (α * (1 / β) * (1 - 1 / β) - 1 / α) =
          α ^ 2 * (β - 1) - β ^ 2 := by field_simp
      rw [hsub, mul_zero] at hid; exact hid.symm
    have hβ_rel : β = 2 * α - 1 := by
      have hsum : α * β * (2 * α - β - 1) = 0 := by linear_combination heqA + heqB
      linarith [(mul_eq_zero.mp hsum).resolve_left (mul_ne_zero hα hβ0)]
    have hcub : 2 * (α - 1) ^ 3 - 2 * (α - 1) - 1 = 0 := by
      rw [hβ_rel] at heqB; linear_combination heqB
    have hα_eq : α = logisticAlphaC5 := by
      linarith [two_mul_cubed_sub_two_mul_sub_one_eq_zero_iff.mp hcub]
    exact ⟨hα_eq, by rw [hβ_rel, hα_eq, logisticBetaC5_eq_two_mul_sub_one]⟩
  · exfalso; rw [hxmin_fix, logisticFixedPt_apply] at hquad hd
    have heq1 : (α - 1) * β ^ 2 - α * β - α ^ 2 = 0 := by
      have hid : α ^ 2 * (β ^ 2 * ((α - 1) / α) ^ 2 -
          β * (β + 1) * ((α - 1) / α) + (β + 1)) = -((α - 1) * β ^ 2 - α * β - α ^ 2) := by
        field_simp; ring
      rw [hquad, mul_zero] at hid; linarith
    have heq2 : α ^ 2 * (β - 1) - (α - 1) * β ^ 2 = 0 := by
      rw [logisticMap_apply] at hd
      have hsub : α * (1 / β) * (1 - 1 / β) - (α - 1) / α = 0 := sub_eq_zero.mpr hd
      have hid : α * β ^ 2 * (α * (1 / β) * (1 - 1 / β) - (α - 1) / α) =
          α ^ 2 * (β - 1) - (α - 1) * β ^ 2 := by field_simp
      rw [hsub, mul_zero] at hid; exact hid.symm
    have hlin : (α - 1) * β - 2 * α = 0 := by
      have hsum : α * ((α - 1) * β - 2 * α) = 0 := by linear_combination heq1 + heq2
      exact (mul_eq_zero.mp hsum).resolve_left hα
    have hα3 : α = 3 := by
      have hcomb : α ^ 2 * (3 - α) = 0 := by
        linear_combination (α - 1) * heq1 - ((α - 1) * β + α) * hlin
      linarith [(mul_eq_zero.mp hcomb).resolve_left (pow_ne_zero 2 hα)]
    rw [hα3] at hlin; linarith

/-- Ordered $5$-tuple $\bigl(1 / \beta,\; x_-(\beta),\; x_\alpha^*,\; x_\beta^*,\; x_+(\beta)\bigr)$
indexing the $5$-point logistic toss-and-catch invariant set at
`(logisticAlphaC5, logisticBetaC5)`. -/
noncomputable def logisticFivePointTuple : Fin 5 → ℝ :=
  ![1 / logisticBetaC5, logisticPeriodTwoMinus logisticBetaC5, logisticFixedPt logisticAlphaC5,
    logisticFixedPt logisticBetaC5, logisticPeriodTwoPlus logisticBetaC5]

/-- Definitional equality for `logisticFivePointTuple`. -/
theorem logisticFivePointTuple_def :
    logisticFivePointTuple =
      ![1 / logisticBetaC5, logisticPeriodTwoMinus logisticBetaC5,
        logisticFixedPt logisticAlphaC5, logisticFixedPt logisticBetaC5,
        logisticPeriodTwoPlus logisticBetaC5] := rfl

@[simp, grind =]
theorem logisticFivePointTuple_zero : logisticFivePointTuple 0 = 1 / logisticBetaC5 := rfl

@[simp, grind =]
theorem logisticFivePointTuple_one :
    logisticFivePointTuple 1 = logisticPeriodTwoMinus logisticBetaC5 := rfl

@[simp, grind =]
theorem logisticFivePointTuple_two :
    logisticFivePointTuple 2 = logisticFixedPt logisticAlphaC5 := rfl

@[simp, grind =]
theorem logisticFivePointTuple_three :
    logisticFivePointTuple 3 = logisticFixedPt logisticBetaC5 := rfl

@[simp, grind =]
theorem logisticFivePointTuple_four :
    logisticFivePointTuple 4 = logisticPeriodTwoPlus logisticBetaC5 := rfl

/-- The $5$-point logistic toss-and-catch set `Set.range logisticFivePointTuple` at
`(logisticAlphaC5, logisticBetaC5)`. -/
noncomputable def logisticFivePointSet : Set ℝ := range logisticFivePointTuple

/-- Definitional equality for `logisticFivePointSet`. -/
theorem logisticFivePointSet_def : logisticFivePointSet = range logisticFivePointTuple := rfl

/-- The range of `logisticFivePointTuple` is `logisticFivePointSet`. -/
theorem range_logisticFivePointTuple : range logisticFivePointTuple = logisticFivePointSet := rfl

@[simp, grind =]
theorem mem_logisticFivePointSet_iff {x : ℝ} :
    x ∈ logisticFivePointSet ↔
      x = 1 / logisticBetaC5 ∨ x = logisticPeriodTwoMinus logisticBetaC5 ∨
        x = logisticFixedPt logisticAlphaC5 ∨ x = logisticFixedPt logisticBetaC5 ∨
        x = logisticPeriodTwoPlus logisticBetaC5 := by
  rw [logisticFivePointSet_def, mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hi; fin_cases i <;>
      [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl));
       exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))]
  · rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩]

/-- The $5$-tuple `logisticFivePointTuple` is strictly increasing:
$1 / \beta < x_-(\beta) < x_\alpha^* < x_\beta^* < x_+(\beta)$. -/
theorem strictMono_logisticFivePointTuple : StrictMono logisticFivePointTuple := by
  obtain ⟨hα_lo, hα_hi⟩ := logisticAlphaC5_bounds
  obtain ⟨hβ_lo, hβ_hi⟩ := logisticBetaC5_bounds
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i
  · change logisticFivePointTuple 0 < logisticFivePointTuple 1
    rw [logisticFivePointTuple_zero, logisticFivePointTuple_one,
      logisticPeriodTwoMinus_logisticBetaC5, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  · change logisticFivePointTuple 1 < logisticFivePointTuple 2
    rw [logisticFivePointTuple_one, logisticFivePointTuple_two,
      logisticPeriodTwoMinus_logisticBetaC5, logisticFixedPt_apply]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · change logisticFivePointTuple 2 < logisticFivePointTuple 3
    rw [logisticFivePointTuple_two, logisticFivePointTuple_three, logisticFixedPt_apply,
      logisticFixedPt_apply, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · change logisticFivePointTuple 3 < logisticFivePointTuple 4
    rw [logisticFivePointTuple_three, logisticFivePointTuple_four, logisticFixedPt_apply,
      logisticPeriodTwoPlus_logisticBetaC5, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Injectivity of `logisticFivePointTuple`. -/
theorem injective_logisticFivePointTuple : Injective logisticFivePointTuple :=
  strictMono_logisticFivePointTuple.injective

/-- Every point of `logisticFivePointSet` lies strictly inside $(0, 1)$. -/
theorem logisticFivePointSet_subset_Ioo : logisticFivePointSet ⊆ Ioo 0 1 := by
  obtain ⟨hα_lo, _⟩ := logisticAlphaC5_bounds
  obtain ⟨hβ_lo, _⟩ := logisticBetaC5_bounds
  refine subset_Ioo_of_strictMono strictMono_logisticFivePointTuple
    (div_pos one_pos (by linarith)) ?_
  change logisticPeriodTwoPlus logisticBetaC5 < 1
  rw [logisticPeriodTwoPlus_logisticBetaC5, div_lt_one (by linarith)]; linarith

/-- One-step transitions of $L_\alpha$ on `logisticFivePointTuple`. -/
theorem logisticMap_alphaC5_fivePointTuple :
    logisticMap logisticAlphaC5 (logisticFivePointTuple 0) = logisticFivePointTuple 1 ∧
      logisticMap logisticAlphaC5 (logisticFivePointTuple 1) = logisticFivePointTuple 2 ∧
      logisticMap logisticAlphaC5 (logisticFivePointTuple 2) = logisticFivePointTuple 2 ∧
      logisticMap logisticAlphaC5 (logisticFivePointTuple 3) = logisticFivePointTuple 1 ∧
      logisticMap logisticAlphaC5 (logisticFivePointTuple 4) = logisticFivePointTuple 0 := by
  obtain ⟨_, hb, hc, hd, he⟩ := logisticCondC5_iff.mp logisticCondC5_logisticAlphaC5_logisticBetaC5
  exact ⟨hd, hb, isFixedPt_logisticMap_logisticFixedPt (by linarith [logisticAlphaC5_bounds.1]),
    hc, he⟩

/-- One-step transitions of $L_\beta$ on `logisticFivePointTuple`. -/
theorem logisticMap_betaC5_fivePointTuple :
    logisticMap logisticBetaC5 (logisticFivePointTuple 0) = logisticFivePointTuple 3 ∧
      logisticMap logisticBetaC5 (logisticFivePointTuple 1) = logisticFivePointTuple 4 ∧
      logisticMap logisticBetaC5 (logisticFivePointTuple 2) = logisticFivePointTuple 4 ∧
      logisticMap logisticBetaC5 (logisticFivePointTuple 3) = logisticFivePointTuple 3 ∧
      logisticMap logisticBetaC5 (logisticFivePointTuple 4) = logisticFivePointTuple 1 :=
  ⟨(logisticMap_eq_logisticFixedPt_iff (by linarith [three_lt_logisticBetaC5])).mpr (Or.inl rfl),
    logisticMap_logisticPeriodTwoMinus three_lt_logisticBetaC5,
    (logisticCondC5_iff.mp logisticCondC5_logisticAlphaC5_logisticBetaC5).1,
    isFixedPt_logisticMap_logisticFixedPt (by linarith [three_lt_logisticBetaC5]),
    logisticMap_logisticPeriodTwoPlus three_lt_logisticBetaC5⟩

/-- **Five-point toss-and-catch realization**: `logisticFivePointSet` is a $5$-point
toss-and-catch structure of $\{L_\alpha, L_\beta\}$ at `(logisticAlphaC5, logisticBetaC5)`. -/
theorem isNPointTossAndCatch_five_logisticC5 :
    IsNPointTossAndCatch (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5) 5
      logisticFivePointSet := by
  obtain ⟨hg0, hg1, hg2, hg3, hg4⟩ := logisticMap_alphaC5_fivePointTuple
  obtain ⟨hh0, hh1, hh2, hh3, hh4⟩ := logisticMap_betaC5_fivePointTuple
  rw [logisticFivePointSet_def]
  let perm : Fin 5 → Fin 5 := ![0, 3, 1, 2, 4]
  have hperm : Surjective perm := fun i ↦ by
    fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨1, rfl⟩; exact ⟨4, rfl⟩]
  refine isNPointTossAndCatch_range_of_cycle (by decide) logisticFivePointTuple
    injective_logisticFivePointTuple ?_ ?_ ?_ perm hperm ?_
  · intro i; fin_cases i <;>
      [exact ⟨1, hg0.symm⟩; exact ⟨2, hg1.symm⟩; exact ⟨2, hg2.symm⟩;
       exact ⟨1, hg3.symm⟩; exact ⟨0, hg4.symm⟩]
  · intro i; fin_cases i <;>
      [exact ⟨3, hh0.symm⟩; exact ⟨4, hh1.symm⟩; exact ⟨4, hh2.symm⟩;
       exact ⟨3, hh3.symm⟩; exact ⟨1, hh4.symm⟩]
  · intro i; fin_cases i <;>
      [exact ⟨4, Or.inl hg4⟩; exact ⟨0, Or.inl hg0⟩; exact ⟨2, Or.inl hg2⟩;
       exact ⟨3, Or.inr hh3⟩; exact ⟨1, Or.inr hh1⟩]
  · intro i; rw [twoMapStep_iff]; fin_cases i <;>
      [exact Or.inr hh0.symm; exact Or.inl hg3.symm; exact Or.inl hg1.symm;
       exact Or.inr hh2.symm; exact Or.inl hg4.symm]

/-- **Exact bridging-point set in the $5$-point logistic toss-and-catch**: the unique bridging
point of `logisticFivePointSet` under `{logisticMap logisticAlphaC5, logisticMap logisticBetaC5}`
is $1 / \beta$. -/
theorem bridgingPoints_logisticFivePointSet :
    bridgingPoints (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
      logisticFivePointSet = {1 / logisticBetaC5} := by
  obtain ⟨hg0, hg1, hg2, _, _⟩ := logisticMap_alphaC5_fivePointTuple
  obtain ⟨hh0, _, _, hh3, _⟩ := logisticMap_betaC5_fivePointTuple
  have h1_h : logisticFivePointTuple 1 ∈ periodicPts (logisticMap logisticBetaC5) := by
    rw [logisticFivePointTuple_one]
    exact mem_periodicPts_of_minimalPeriod_pos
      (by rw [minimalPeriod_logisticMap_logisticPeriodTwoMinus three_lt_logisticBetaC5]; decide)
  have h2_g : logisticFivePointTuple 2 ∈ periodicPts (logisticMap logisticAlphaC5) :=
    mem_periodicPts_of_isFixedPt hg2
  have h3_h : logisticFivePointTuple 3 ∈ periodicPts (logisticMap logisticBetaC5) :=
    mem_periodicPts_of_isFixedPt hh3
  have h4_h : logisticFivePointTuple 4 ∈ periodicPts (logisticMap logisticBetaC5) := by
    rw [logisticFivePointTuple_four]
    exact mem_periodicPts_of_minimalPeriod_pos
      (by rw [minimalPeriod_logisticMap_logisticPeriodTwoPlus three_lt_logisticBetaC5]; decide)
  have h02_ne : logisticFivePointTuple 0 ≠ logisticFivePointTuple 2 :=
    injective_logisticFivePointTuple.ne (by decide)
  have h03_ne : logisticFivePointTuple 0 ≠ logisticFivePointTuple 3 :=
    injective_logisticFivePointTuple.ne (by decide)
  have h0_ng : logisticFivePointTuple 0 ∉ periodicPts (logisticMap logisticAlphaC5) :=
    notMem_periodicPts_of_iterate_eq h02_ne h2_g (r := 2) <| by
      change logisticMap logisticAlphaC5
          (logisticMap logisticAlphaC5 (logisticFivePointTuple 0)) =
        logisticMap logisticAlphaC5 (logisticMap logisticAlphaC5 (logisticFivePointTuple 2))
      rw [hg0, hg1, hg2, hg2]
  have h0_nh : logisticFivePointTuple 0 ∉ periodicPts (logisticMap logisticBetaC5) :=
    notMem_periodicPts_of_iterate_eq h03_ne h3_h (r := 1)
      (by change logisticMap logisticBetaC5 (logisticFivePointTuple 0) =
            logisticMap logisticBetaC5 (logisticFivePointTuple 3); rw [hh0, hh3])
  ext x
  rw [mem_bridgingPoints_iff, logisticFivePointSet_def, mem_singleton_iff,
    ← logisticFivePointTuple_zero]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, rfl⟩, h0_ng, h0_nh⟩⟩
  rintro ⟨⟨i, rfl⟩, hng, hnh⟩; fin_cases i <;>
    [rfl; exact absurd h1_h hnh; exact absurd h2_g hng; exact absurd h3_h hnh;
     exact absurd h4_h hnh]

/-- `logisticFivePointSet` possesses at least one bridging point under
`{logisticMap logisticAlphaC5, logisticMap logisticBetaC5}`. -/
theorem nonempty_bridgingPoints_logisticFivePointSet :
    (bridgingPoints (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
      logisticFivePointSet).Nonempty := by
  rw [bridgingPoints_logisticFivePointSet]; exact singleton_nonempty _

end FivePointLogistic

end Papers.arxiv_2604_13124
