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
public import Papers.arxiv_2604_13124.LogisticTwoThreePoint
public import Papers.arxiv_2604_13124.LogisticFivePoint

/-!
# Stationary Distributions and Expected Lyapunov Exponents for Logistic Toss-and-Catch

This module formalizes the $p$-dependent Markov transition matrices, unique stationary probability
distributions, and expected Lyapunov exponents $E[\lambda_p]$ for the $2$-point, $3$-point, and
$5$-point toss-and-catch structures of the two-map logistic iterated function system
$\{L_\alpha, L_\beta\}$ under standard Lean axioms:

1. **Two-point logistic toss-and-catch (`(Cond. 2)`)**: explicit rank-$1$ transition matrix
   `![![p, 1 - p], ![p, 1 - p]]` on `logisticTwoPointTuple α β`, unique stationary probability
   distribution `logisticTwoPointStationary p = ![p, 1 - p]` for $p \in (0, 1)$, closed-form
   expected Lyapunov exponent
   $E[\lambda_p] = p \ln |2 - \alpha| + (1 - p) \ln |(\alpha - 2) / (\alpha - 1)|$, and the
   symmetric ($p = 1/2$) instability threshold $\alpha > (5 + \sqrt{5}) / 2$ for $\alpha > 2$.
2. **Three-point logistic toss-and-catch (`(Cond. 3)`)**: unique stationary probability distribution
   `logisticThreePointStationary p` on `logisticThreePointTuple` for $p \in (0, 1)$ and strict
   negativity $E[\lambda_p] < 0$ across the entire probability interval $p \in [0, 1]$.
3. **Five-point logistic toss-and-catch (`(Cond. 5)`)**: unique stationary probability distribution
   `logisticFivePointStationary p` on `logisticFivePointTuple` for $p \in (0, 1)$ and strict
   negativity $E[\lambda_p] < 0$ across the entire probability interval $p \in [0, 1]$.

## Main declarations

- `Papers.arxiv_2604_13124.logisticTwoPointTuple`,
  `Papers.arxiv_2604_13124.logisticTwoPointStationary`,
  `Papers.arxiv_2604_13124.twoMapTransitionMatrix_logisticTwoPoint`,
  `Papers.arxiv_2604_13124.isProbDist_logisticTwoPointStationary`,
  `Papers.arxiv_2604_13124.isStationaryMeasure_logisticTwoPointStationary`,
  `Papers.arxiv_2604_13124.eq_logisticTwoPointStationary_of_isStationaryMeasure`,
  `Papers.arxiv_2604_13124.twoMapLyapunov_logisticTwoPoint`,
  `Papers.arxiv_2604_13124.twoMapLyapunov_logisticTwoPoint_half_pos_iff`.
- `Papers.arxiv_2604_13124.logisticThreePointStationary`,
  `Papers.arxiv_2604_13124.isProbDist_logisticThreePointStationary`,
  `Papers.arxiv_2604_13124.isStationaryMeasure_logisticThreePointStationary`,
  `Papers.arxiv_2604_13124.eq_logisticThreePointStationary_of_isStationaryMeasure`,
  `Papers.arxiv_2604_13124.twoMapLyapunov_logisticThreePoint_neg`.
- `Papers.arxiv_2604_13124.logisticFivePointStationary`,
  `Papers.arxiv_2604_13124.isProbDist_logisticFivePointStationary`,
  `Papers.arxiv_2604_13124.isStationaryMeasure_logisticFivePointStationary`,
  `Papers.arxiv_2604_13124.eq_logisticFivePointStationary_of_isStationaryMeasure`,
  `Papers.arxiv_2604_13124.twoMapLyapunov_logisticFivePoint_neg`.

## Source correspondence

- Preprint version: `arXiv:2604.13124v2`.
- `main.tex`, Section II (`(Cond. 2)`, `(Cond. 3)`, `(Cond. 5)`), Section III (2-point transition
  matrix, stationary distribution, and expected Lyapunov exponent), and `SI.tex`, Sections
  I.A.1–I.A.2
  (3-point and 5-point transition matrices, stationary distributions, and negativity of
  $E[\lambda_p]$): `logisticTwoPointTuple`, `logisticTwoPointStationary`,
  `twoMapTransitionMatrix_logisticTwoPoint`, `isProbDist_logisticTwoPointStationary`,
  `isStationaryMeasure_logisticTwoPointStationary`,
  `eq_logisticTwoPointStationary_of_isStationaryMeasure`, `twoMapLyapunov_logisticTwoPoint`,
  `twoMapLyapunov_logisticTwoPoint_half_pos_iff`, `logisticThreePointStationary`,
  `isProbDist_logisticThreePointStationary`, `isStationaryMeasure_logisticThreePointStationary`,
  `eq_logisticThreePointStationary_of_isStationaryMeasure`,
  `twoMapLyapunov_logisticThreePoint_neg`, `logisticFivePointStationary`,
  `isProbDist_logisticFivePointStationary`, `isStationaryMeasure_logisticFivePointStationary`,
  `eq_logisticFivePointStationary_of_isStationaryMeasure`,
  `twoMapLyapunov_logisticFivePoint_neg`.
-/

@[expose] public section

namespace Papers.arxiv_2604_13124

open Dynamics Set Function ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Two-point logistic toss-and-catch stationary measure and Lyapunov exponent (`(C2)`) -/

section TwoPointLogisticLyapunov

/-- Ordered $2$-tuple `(logisticFixedPt α, logisticFixedPt β)` indexing the nontrivial fixed
points of `{logisticMap α, logisticMap β}`. -/
noncomputable def logisticTwoPointTuple (α β : ℝ) : Fin 2 → ℝ :=
  ![logisticFixedPt α, logisticFixedPt β]

/-- Definitional equality for `logisticTwoPointTuple`. -/
theorem logisticTwoPointTuple_def (α β : ℝ) :
    logisticTwoPointTuple α β = ![logisticFixedPt α, logisticFixedPt β] := rfl

@[simp, grind =]
theorem logisticTwoPointTuple_zero (α β : ℝ) :
    logisticTwoPointTuple α β 0 = logisticFixedPt α := rfl

@[simp, grind =]
theorem logisticTwoPointTuple_one (α β : ℝ) :
    logisticTwoPointTuple α β 1 = logisticFixedPt β := rfl

/-- For nonzero distinct parameters $\alpha \ne \beta$, `logisticTwoPointTuple α β` is injective. -/
theorem injective_logisticTwoPointTuple {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) :
    Injective (logisticTwoPointTuple α β) := by
  have hne : logisticFixedPt α ≠ logisticFixedPt β := by
    rw [logisticFixedPt_apply, logisticFixedPt_apply, ne_eq, div_eq_div_iff hα hβ]
    intro h; exact hαβ (by linarith)
  intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne |
    exact absurd hij.symm hne

/-- The stationary probability distribution `![p, 1 - p]` on the $2$-point logistic
toss-and-catch orbit. -/
noncomputable def logisticTwoPointStationary (p : ℝ) : Fin 2 → ℝ := ![p, 1 - p]

/-- Definitional equality for `logisticTwoPointStationary`. -/
theorem logisticTwoPointStationary_def (p : ℝ) :
    logisticTwoPointStationary p = ![p, 1 - p] := rfl

@[simp, grind =]
theorem logisticTwoPointStationary_zero (p : ℝ) :
    logisticTwoPointStationary p 0 = p := rfl

@[simp, grind =]
theorem logisticTwoPointStationary_one (p : ℝ) :
    logisticTwoPointStationary p 1 = 1 - p := rfl

private lemma logisticTwoPointTuple_transitions {α β : ℝ}
    (hC2 : LogisticCondC2 α β) (hα : α ≠ 0) (hβ : β ≠ 0) :
    logisticMap α (logisticTwoPointTuple α β 0) = logisticTwoPointTuple α β 0 ∧
      logisticMap α (logisticTwoPointTuple α β 1) = logisticTwoPointTuple α β 0 ∧
      logisticMap β (logisticTwoPointTuple α β 0) = logisticTwoPointTuple α β 1 ∧
      logisticMap β (logisticTwoPointTuple α β 1) = logisticTwoPointTuple α β 1 := by
  refine ⟨isFixedPt_logisticMap_logisticFixedPt hα, ?_, ?_,
    isFixedPt_logisticMap_logisticFixedPt hβ⟩
  · rw [logisticTwoPointTuple_one, logisticTwoPointTuple_zero,
      logisticFixedPt_right_of_logisticCondC2 hC2 hβ]
    exact (logisticMap_eq_logisticFixedPt_iff hα).mpr (Or.inl rfl)
  · rw [logisticTwoPointTuple_zero, logisticTwoPointTuple_one,
      logisticFixedPt_right_of_logisticCondC2 hC2.symm hα]
    exact (logisticMap_eq_logisticFixedPt_iff hβ).mpr (Or.inl rfl)

/-- Under `LogisticCondC2 α β` with $\alpha, \beta \ne 0$ and $\alpha \ne \beta$, the two-map
Markov transition matrix on `logisticTwoPointTuple α β` is the rank-$1$ matrix
`![![p, 1 - p], ![p, 1 - p]]`. -/
theorem twoMapTransitionMatrix_logisticTwoPoint {α β : ℝ}
    (hC2 : LogisticCondC2 α β) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (p : ℝ) :
    twoMapTransitionMatrix (logisticMap α) (logisticMap β) (logisticTwoPointTuple α β) p =
      !![p, 1 - p; p, 1 - p] := by
  obtain ⟨hg0, hg1, hh0, hh1⟩ := logisticTwoPointTuple_transitions hC2 hα hβ
  have hinj := injective_logisticTwoPointTuple hα hβ hαβ
  ext i j
  fin_cases i
  · change twoMapTransitionMatrix (logisticMap α) (logisticMap β)
        (logisticTwoPointTuple α β) p 0 j = _
    simp only [twoMapTransitionMatrix_apply, hg0, hh0, hinj.eq_iff]
    fin_cases j <;> simp
  · change twoMapTransitionMatrix (logisticMap α) (logisticMap β)
        (logisticTwoPointTuple α β) p 1 j = _
    simp only [twoMapTransitionMatrix_apply, hg1, hh1, hinj.eq_iff]
    fin_cases j <;> simp

/-- For $p \in [0, 1]$, `logisticTwoPointStationary p` is a discrete probability distribution. -/
theorem isProbDist_logisticTwoPointStationary {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbDist (logisticTwoPointStationary p) := by
  rw [isProbDist_iff, Fin.sum_univ_two]
  refine ⟨fun i ↦ ?_, by simp⟩
  fin_cases i
  · exact hp.1
  · exact sub_nonneg.mpr hp.2

/-- Under `LogisticCondC2 α β` with $\alpha, \beta \ne 0$ and $\alpha \ne \beta$,
`logisticTwoPointStationary p` is a stationary measure of the $2$-point transition matrix. -/
theorem isStationaryMeasure_logisticTwoPointStationary {α β : ℝ}
    (hC2 : LogisticCondC2 α β) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (p : ℝ) :
    IsStationaryMeasure
      (twoMapTransitionMatrix (logisticMap α) (logisticMap β) (logisticTwoPointTuple α β) p)
      (logisticTwoPointStationary p) := by
  rw [isStationaryMeasure_iff, twoMapTransitionMatrix_logisticTwoPoint hC2 hα hβ hαβ]
  ext j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  simp only [logisticTwoPointStationary_zero, logisticTwoPointStationary_one]
  rcases j with ⟨_ | _ | j, hj⟩
  · change p * p + (1 - p) * p = p; ring
  · change p * (1 - p) + (1 - p) * (1 - p) = 1 - p; ring
  · omega

/-- For $p \in (0, 1)$, `logisticTwoPointStationary p` is the unique stationary probability
distribution of the $2$-point logistic transition matrix. -/
theorem eq_logisticTwoPointStationary_of_isStationaryMeasure {α β p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hC2 : LogisticCondC2 α β) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β)
    {π : Fin 2 → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure
      (twoMapTransitionMatrix (logisticMap α) (logisticMap β) (logisticTwoPointTuple α β) p) π) :
    π = logisticTwoPointStationary p := by
  have hP := twoMapTransitionMatrix_logisticTwoPoint hC2 hα hβ hαβ p
  have hp_icc : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hrow : twoMapTransitionMatrix (logisticMap α) (logisticMap β)
      (logisticTwoPointTuple α β) p ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [hP, Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [hp.1.le, sub_nonneg.mpr hp.2.le]
    · fin_cases i <;> simp [Fin.sum_univ_two]
  have hirr : (twoMapTransitionMatrix (logisticMap α) (logisticMap β)
      (logisticTwoPointTuple α β) p).IsIrreducible := by
    rw [hP, Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hp.1.le, sub_nonneg.mpr hp.2.le])]
    intro i j; refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one]; fin_cases i <;> fin_cases j <;> simp [hp.1, sub_pos.mpr hp.2]
  have hdiag : 0 < twoMapTransitionMatrix (logisticMap α) (logisticMap β)
      (logisticTwoPointTuple α β) p 0 0 := by rw [hP]; simpa using hp.1
  exact eq_of_isStationaryMeasure_of_isPrimitive hrow
    (isPrimitive_of_isIrreducible_of_diag_pos hirr hdiag) hπ_prob
    (isProbDist_logisticTwoPointStationary hp_icc) hπ_stat
    (isStationaryMeasure_logisticTwoPointStationary hC2 hα hβ hαβ p)

/-- Closed-form expected Lyapunov exponent $E[\lambda_p]$ for the $2$-point logistic
toss-and-catch structure under `LogisticCondC2 α β`:
$$E[\lambda_p] = p \ln |2 - \alpha| + (1 - p) \ln \left|\frac{\alpha - 2}{\alpha - 1}\right|.$$ -/
theorem twoMapLyapunov_logisticTwoPoint {α β : ℝ}
    (hC2 : LogisticCondC2 α β) (hα : α ≠ 0) (hβ : β ≠ 0) (hα1 : α ≠ 1) (p : ℝ) :
    twoMapLyapunov (logisticMap α) (logisticMap β) (logisticTwoPointTuple α β)
      (logisticTwoPointStationary p) p =
      p * Real.log |2 - α| + (1 - p) * Real.log |(α - 2) / (α - 1)| := by
  have hβ_eq : β = α / (α - 1) := (logisticCondC2_iff.mp hC2.symm).2
  have h1 : deriv (logisticMap α) (logisticTwoPointTuple α β 0) = 2 - α := by
    rw [logisticTwoPointTuple_zero, deriv_logisticMap, logisticFixedPt_apply]; field_simp; ring
  have h2 : deriv (logisticMap α) (logisticTwoPointTuple α β 1) = -(2 - α) := by
    rw [logisticTwoPointTuple_one, deriv_logisticMap,
      logisticFixedPt_right_of_logisticCondC2 hC2 hβ]; field_simp; ring
  have h3 : deriv (logisticMap β) (logisticTwoPointTuple α β 0) = -((α - 2) / (α - 1)) := by
    rw [logisticTwoPointTuple_zero, deriv_logisticMap,
      logisticFixedPt_right_of_logisticCondC2 hC2.symm hα]
    have : β * (1 - 2 * (1 / β)) = β - 2 := by field_simp
    rw [this, hβ_eq]; field_simp; ring
  have h4 : deriv (logisticMap β) (logisticTwoPointTuple α β 1) = (α - 2) / (α - 1) := by
    rw [logisticTwoPointTuple_one, deriv_logisticMap, logisticFixedPt_apply]
    have : β * (1 - 2 * ((β - 1) / β)) = 2 - β := by field_simp; ring
    rw [this, hβ_eq]; field_simp; ring
  rw [twoMapLyapunov_def, Fin.sum_univ_two]
  simp only [logisticTwoPointStationary_zero, logisticTwoPointStationary_one, h1, h2, h3, h4,
    abs_neg]
  ring

/-- For $\alpha > 2$ under `LogisticCondC2 α β`, the symmetric ($p = 1/2$) expected Lyapunov
exponent is strictly positive if and only if $\alpha > (5 + \sqrt{5}) / 2$. -/
theorem twoMapLyapunov_logisticTwoPoint_half_pos_iff {α β : ℝ}
    (hC2 : LogisticCondC2 α β) (hβ : β ≠ 0) (hα : 2 < α) :
    0 < twoMapLyapunov (logisticMap α) (logisticMap β) (logisticTwoPointTuple α β)
      (logisticTwoPointStationary (1 / 2)) (1 / 2) ↔ (5 + √5) / 2 < α := by
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α ≠ 1 := by linarith
  rw [twoMapLyapunov_logisticTwoPoint hC2 hα0 hβ hα1 (1 / 2)]
  have habs1 : |2 - α| = α - 2 := by rw [abs_of_neg (by linarith)]; ring
  have hdiv_pos : 0 < (α - 2) / (α - 1) := div_pos (by linarith) (by linarith)
  have habs2 : |(α - 2) / (α - 1)| = (α - 2) / (α - 1) := abs_of_pos hdiv_pos
  have hcomb : (1 / 2 : ℝ) * Real.log |2 - α| + (1 - 1 / 2) * Real.log |(α - 2) / (α - 1)| =
      (1 / 2 : ℝ) * Real.log ((α - 2) ^ 2 / (α - 1)) := by
    rw [habs1, habs2, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← mul_add,
      ← Real.log_mul (by linarith) hdiv_pos.ne']
    ring_nf
  rw [hcomb]
  have hquot_pos : 0 < (α - 2) ^ 2 / (α - 1) := div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hsqrt5_gt : 2 < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : α ^ 2 - 5 * α + 5 = (α - (5 + √5) / 2) * (α - (5 - √5) / 2) := by
    linear_combination (1 / 4 : ℝ) * hsqrt5_sq
  have hother_pos : 0 < α - (5 - √5) / 2 := by linarith
  calc 0 < (1 / 2 : ℝ) * Real.log ((α - 2) ^ 2 / (α - 1))
      ↔ 0 < Real.log ((α - 2) ^ 2 / (α - 1)) := by
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ 1 < (α - 2) ^ 2 / (α - 1) := Real.log_pos_iff hquot_pos.le
    _ ↔ α - 1 < (α - 2) ^ 2 := one_lt_div (by linarith)
    _ ↔ 0 < α ^ 2 - 5 * α + 5 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ 0 < (α - (5 + √5) / 2) * (α - (5 - √5) / 2) := by rw [hfac]
    _ ↔ 0 < α - (5 + √5) / 2 :=
        ⟨fun h ↦ pos_of_mul_pos_left h hother_pos.le, fun h ↦ mul_pos h hother_pos⟩
    _ ↔ (5 + √5) / 2 < α := sub_pos

end TwoPointLogisticLyapunov

/-! ### 2. Three-point logistic toss-and-catch stationary measure and Lyapunov exponent (`(C3)`) -/

section ThreePointLogisticLyapunov

/-- The stationary probability distribution
$\pi(p) = \frac{1}{2 - p}\bigl(p(1 - p),\; 1 - p(1 - p),\; 1 - p\bigr)$ on
`logisticThreePointTuple`. -/
noncomputable def logisticThreePointStationary (p : ℝ) : Fin 3 → ℝ :=
  ![(p * (1 - p)) / (2 - p), (1 - p * (1 - p)) / (2 - p), (1 - p) / (2 - p)]

/-- Definitional equality for `logisticThreePointStationary`. -/
theorem logisticThreePointStationary_def (p : ℝ) :
    logisticThreePointStationary p =
      ![(p * (1 - p)) / (2 - p), (1 - p * (1 - p)) / (2 - p), (1 - p) / (2 - p)] := rfl

@[simp, grind =]
theorem logisticThreePointStationary_zero (p : ℝ) :
    logisticThreePointStationary p 0 = (p * (1 - p)) / (2 - p) := rfl

@[simp, grind =]
theorem logisticThreePointStationary_one (p : ℝ) :
    logisticThreePointStationary p 1 = (1 - p * (1 - p)) / (2 - p) := rfl

@[simp, grind =]
theorem logisticThreePointStationary_two (p : ℝ) :
    logisticThreePointStationary p 2 = (1 - p) / (2 - p) := rfl

/-- Explicit $3 \times 3$ Markov transition matrix on `logisticThreePointTuple` at
`(logisticAlphaC3, logisticBetaC3)`. -/
theorem twoMapTransitionMatrix_logisticThreePoint (p : ℝ) :
    twoMapTransitionMatrix (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
      logisticThreePointTuple p =
      !![0, p, 1 - p; 0, p, 1 - p; p, 1 - p, 0] := by
  obtain ⟨hg0, hg1, hg2⟩ := logisticMap_alphaC3_threePointTuple
  obtain ⟨hh0, hh1, hh2⟩ := logisticMap_betaC3_threePointTuple
  have hinj := injective_logisticThreePointTuple
  ext i j
  fin_cases i
  · change twoMapTransitionMatrix (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
        logisticThreePointTuple p 0 j = _
    simp only [twoMapTransitionMatrix_apply, hg0, hh0, hinj.eq_iff]
    fin_cases j <;> simp
  · change twoMapTransitionMatrix (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
        logisticThreePointTuple p 1 j = _
    simp only [twoMapTransitionMatrix_apply, hg1, hh1, hinj.eq_iff]
    fin_cases j <;> simp
  · change twoMapTransitionMatrix (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
        logisticThreePointTuple p 2 j = _
    simp only [twoMapTransitionMatrix_apply, hg2, hh2, hinj.eq_iff]
    fin_cases j <;> simp

/-- For $p \in [0, 1]$, `logisticThreePointStationary p` is a discrete probability distribution. -/
theorem isProbDist_logisticThreePointStationary {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbDist (logisticThreePointStationary p) := by
  have hden : 0 < 2 - p := by linarith [hp.2]
  rw [isProbDist_iff, Fin.sum_univ_three]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact div_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) hden.le
    · have hle : p * (1 - p) ≤ 1 := by nlinarith [hp.1, hp.2]
      exact div_nonneg (sub_nonneg.mpr hle) hden.le
    · exact div_nonneg (sub_nonneg.mpr hp.2) hden.le
  · simp only [logisticThreePointStationary_zero, logisticThreePointStationary_one,
      logisticThreePointStationary_two]
    have hden' : 2 - p ≠ 0 := hden.ne'
    field_simp; ring

/-- `logisticThreePointStationary p` is a stationary measure of the $3$-point logistic transition
matrix. -/
theorem isStationaryMeasure_logisticThreePointStationary (p : ℝ) :
    IsStationaryMeasure
      (twoMapTransitionMatrix (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
        logisticThreePointTuple p)
      (logisticThreePointStationary p) := by
  rw [isStationaryMeasure_iff, twoMapTransitionMatrix_logisticThreePoint]
  ext j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  simp only [logisticThreePointStationary_zero, logisticThreePointStationary_one,
    logisticThreePointStationary_two]
  by_cases hden : 2 - p = 0
  · have hp : p = 2 := by linarith
    subst hp
    fin_cases j <;> simp
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · change (p * (1 - p)) / (2 - p) * 0 + (1 - p * (1 - p)) / (2 - p) * 0 +
        (1 - p) / (2 - p) * p = (p * (1 - p)) / (2 - p)
      field_simp; ring
    · change (p * (1 - p)) / (2 - p) * p + (1 - p * (1 - p)) / (2 - p) * p +
        (1 - p) / (2 - p) * (1 - p) = (1 - p * (1 - p)) / (2 - p)
      field_simp; ring
    · change (p * (1 - p)) / (2 - p) * (1 - p) + (1 - p * (1 - p)) / (2 - p) * (1 - p) +
        (1 - p) / (2 - p) * 0 = (1 - p) / (2 - p)
      field_simp; ring
    · omega

/-- For $p \in (0, 1)$, `logisticThreePointStationary p` is the unique stationary probability
distribution of the $3$-point logistic transition matrix. -/
theorem eq_logisticThreePointStationary_of_isStationaryMeasure {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) {π : Fin 3 → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure
      (twoMapTransitionMatrix (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
        logisticThreePointTuple p) π) :
    π = logisticThreePointStationary p := by
  obtain ⟨hg0, hg1, hg2⟩ := logisticMap_alphaC3_threePointTuple
  obtain ⟨hh0, hh1, hh2⟩ := logisticMap_betaC3_threePointTuple
  have hg_mem : ∀ i, logisticMap logisticAlphaC3 (logisticThreePointTuple i) ∈
      range logisticThreePointTuple := fun i ↦ by
    fin_cases i <;> [exact ⟨1, hg0.symm⟩; exact ⟨1, hg1.symm⟩; exact ⟨0, hg2.symm⟩]
  have hh_mem : ∀ i, logisticMap logisticBetaC3 (logisticThreePointTuple i) ∈
      range logisticThreePointTuple := fun i ↦ by
    fin_cases i <;> [exact ⟨2, hh0.symm⟩; exact ⟨2, hh1.symm⟩; exact ⟨1, hh2.symm⟩]
  have hp_icc : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hrow := twoMapTransitionMatrix_mem_rowStochastic
    injective_logisticThreePointTuple hg_mem hh_mem hp_icc
  have hirr : (twoMapTransitionMatrix (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
      logisticThreePointTuple p).IsIrreducible := by
    rw [isIrreducible_twoMapTransitionMatrix_iff hg_mem hh_mem hp, range_logisticThreePointTuple]
    exact isNPointTossAndCatch_three_logisticC3.1.2.2.2
  have hdiag : 0 < twoMapTransitionMatrix (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
      logisticThreePointTuple p 1 1 := by
    rw [twoMapTransitionMatrix_logisticThreePoint]; simpa using hp.1
  exact eq_of_isStationaryMeasure_of_isPrimitive hrow
    (isPrimitive_of_isIrreducible_of_diag_pos hirr hdiag) hπ_prob
    (isProbDist_logisticThreePointStationary hp_icc) hπ_stat
    (isStationaryMeasure_logisticThreePointStationary p)

private lemma abs_deriv_logisticC3_bounds :
    (0 < |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 0)| ∧
      |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 0)| < 1 / 2) ∧
    (0 < |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 0)| ∧
      |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 0)| < 1 / 2) ∧
    (0 < |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 1)| ∧
      |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 1)| < 1 / 2) ∧
    (0 < |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 1)| ∧
      |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 1)| < 1 / 2) ∧
    (0 < |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 2)| ∧
      |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 2)| < 8 / 5) ∧
    (0 < |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 2)| ∧
      |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 2)| < 8 / 5) := by
  obtain ⟨hα_lo, hα_hi⟩ := logisticAlphaC3_bounds
  have hα0 : logisticAlphaC3 ≠ 0 := by linarith
  have hα1 : logisticAlphaC3 - 1 ≠ 0 := by linarith
  have hβ_rel := logisticBetaC3_eq_mul_sub_one
  have hg0 : deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 0) =
      logisticAlphaC3 - 2 := by
    rw [logisticThreePointTuple_zero, deriv_logisticMap]; field_simp
  have hh0 : deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 0) =
      (logisticAlphaC3 - 1) * (logisticAlphaC3 - 2) := by
    rw [logisticThreePointTuple_zero, deriv_logisticMap, hβ_rel]; field_simp
  have hg1 : deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 1) =
      2 - logisticAlphaC3 := by
    rw [logisticThreePointTuple_one, deriv_logisticMap, logisticFixedPt_apply]; field_simp; ring
  have hh1 : deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 1) =
      (logisticAlphaC3 - 1) * (2 - logisticAlphaC3) := by
    rw [logisticThreePointTuple_one, deriv_logisticMap, logisticFixedPt_apply, hβ_rel]
    field_simp; ring
  have hg2 : deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 2) =
      logisticAlphaC3 * (logisticAlphaC3 - 3) / (logisticAlphaC3 - 1) := by
    rw [logisticThreePointTuple_two, deriv_logisticMap, logisticPeriodTwoPlus_logisticBetaC3]
    field_simp; ring
  have hh2 : deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 2) =
      logisticAlphaC3 * (logisticAlphaC3 - 3) := by
    rw [logisticThreePointTuple_two, deriv_logisticMap, logisticPeriodTwoPlus_logisticBetaC3,
      hβ_rel]
    field_simp; ring
  rw [hg0, hh0, hg1, hh1, hg2, hh2]
  refine ⟨⟨abs_pos.mpr (by linarith), abs_lt.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨abs_pos.mpr (by nlinarith), abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩,
    ⟨abs_pos.mpr (by linarith), abs_lt.mpr ⟨by linarith, by linarith⟩⟩,
    ⟨abs_pos.mpr (by nlinarith), abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩,
    ⟨abs_pos.mpr (div_ne_zero (by nlinarith) hα1), abs_lt.mpr ⟨?_, ?_⟩⟩,
    ⟨abs_pos.mpr (by nlinarith), abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩⟩
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- For every selection probability $p \in [0, 1]$, the $3$-point logistic toss-and-catch
structure is linearly stable: $E[\lambda_p] < 0$. -/
theorem twoMapLyapunov_logisticThreePoint_neg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    twoMapLyapunov (logisticMap logisticAlphaC3) (logisticMap logisticBetaC3)
      logisticThreePointTuple (logisticThreePointStationary p) p < 0 := by
  obtain ⟨⟨hg0_pos, hg0_lt⟩, ⟨hh0_pos, hh0_lt⟩, ⟨hg1_pos, hg1_lt⟩, ⟨hh1_pos, hh1_lt⟩,
    ⟨hg2_pos, hg2_lt⟩, ⟨hh2_pos, hh2_lt⟩⟩ := abs_deriv_logisticC3_bounds
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hden : 0 < 2 - p := by linarith [hp.2]
  have hw0 : p * Real.log |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 0)| +
      (1 - p) * Real.log |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 0)| ≤
      Real.log (1 / 2) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hg0_pos hg0_lt.le) hp0
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hh0_pos hh0_lt.le) hp1
    linarith
  have hw1 : p * Real.log |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 1)| +
      (1 - p) * Real.log |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 1)| ≤
      Real.log (1 / 2) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hg1_pos hg1_lt.le) hp0
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hh1_pos hh1_lt.le) hp1
    linarith
  have hw2 : p * Real.log |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 2)| +
      (1 - p) * Real.log |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 2)| ≤
      Real.log (8 / 5) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hg2_pos hg2_lt.le) hp0
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hh2_pos hh2_lt.le) hp1
    linarith
  have hprob := (isProbDist_iff.mp (isProbDist_logisticThreePointStationary hp)).1
  rw [twoMapLyapunov_def, Fin.sum_univ_three]
  have hsum_le :
      logisticThreePointStationary p 0 *
        (p * Real.log |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 0)| +
          (1 - p) * Real.log |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 0)|) +
      logisticThreePointStationary p 1 *
        (p * Real.log |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 1)| +
          (1 - p) * Real.log |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 1)|) +
      logisticThreePointStationary p 2 *
        (p * Real.log |deriv (logisticMap logisticAlphaC3) (logisticThreePointTuple 2)| +
          (1 - p) * Real.log |deriv (logisticMap logisticBetaC3) (logisticThreePointTuple 2)|) ≤
      (logisticThreePointStationary p 0 + logisticThreePointStationary p 1) * Real.log (1 / 2) +
        logisticThreePointStationary p 2 * Real.log (8 / 5) := by
    have h0 := mul_le_mul_of_nonneg_left hw0 (hprob 0)
    have h1 := mul_le_mul_of_nonneg_left hw1 (hprob 1)
    have h2 := mul_le_mul_of_nonneg_left hw2 (hprob 2)
    linarith
  have hπ01 : logisticThreePointStationary p 0 + logisticThreePointStationary p 1 =
      1 / (2 - p) := by
    simp only [logisticThreePointStationary_zero, logisticThreePointStationary_one]
    field_simp [hden.ne']; ring
  have hπ2 : logisticThreePointStationary p 2 = 1 - 1 / (2 - p) := by
    simp only [logisticThreePointStationary_two]
    field_simp [hden.ne']; ring
  have hhalf_le : 1 / 2 ≤ 1 / (2 - p) :=
    div_le_div_of_nonneg_left zero_le_one hden (by linarith [hp.1])
  have hlog_diff : 0 ≤ Real.log (8 / 5) - Real.log (1 / 2) :=
    sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num))
  have hlog_four_fifths : Real.log (1 / 2) + Real.log (8 / 5) = Real.log (4 / 5) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog_neg : Real.log (4 / 5) < 0 := Real.log_neg (by norm_num) (by norm_num)
  rw [hπ01, hπ2] at hsum_le
  nlinarith

end ThreePointLogisticLyapunov

/-! ### 3. Five-point logistic toss-and-catch stationary measure and Lyapunov exponent (`(C5)`) -/

section FivePointLogisticLyapunov

/-- The stationary probability distribution
$\pi(p) = \frac{1}{3 - 2p}\bigl(p(1 - p),\; 1 - p,\; p,\; (1 - p)^2,\; 1 - p\bigr)$ on
`logisticFivePointTuple`. -/
noncomputable def logisticFivePointStationary (p : ℝ) : Fin 5 → ℝ :=
  ![(p * (1 - p)) / (3 - 2 * p), (1 - p) / (3 - 2 * p), p / (3 - 2 * p),
    (1 - p) ^ 2 / (3 - 2 * p), (1 - p) / (3 - 2 * p)]

/-- Definitional equality for `logisticFivePointStationary`. -/
theorem logisticFivePointStationary_def (p : ℝ) :
    logisticFivePointStationary p =
      ![(p * (1 - p)) / (3 - 2 * p), (1 - p) / (3 - 2 * p), p / (3 - 2 * p),
        (1 - p) ^ 2 / (3 - 2 * p), (1 - p) / (3 - 2 * p)] := rfl

@[simp, grind =]
theorem logisticFivePointStationary_zero (p : ℝ) :
    logisticFivePointStationary p 0 = (p * (1 - p)) / (3 - 2 * p) := rfl

@[simp, grind =]
theorem logisticFivePointStationary_one (p : ℝ) :
    logisticFivePointStationary p 1 = (1 - p) / (3 - 2 * p) := rfl

@[simp, grind =]
theorem logisticFivePointStationary_two (p : ℝ) :
    logisticFivePointStationary p 2 = p / (3 - 2 * p) := rfl

@[simp, grind =]
theorem logisticFivePointStationary_three (p : ℝ) :
    logisticFivePointStationary p 3 = (1 - p) ^ 2 / (3 - 2 * p) := rfl

@[simp, grind =]
theorem logisticFivePointStationary_four (p : ℝ) :
    logisticFivePointStationary p 4 = (1 - p) / (3 - 2 * p) := rfl

/-- Explicit $5 \times 5$ Markov transition matrix on `logisticFivePointTuple` at
`(logisticAlphaC5, logisticBetaC5)`. -/
theorem twoMapTransitionMatrix_logisticFivePoint (p : ℝ) :
    twoMapTransitionMatrix (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
      logisticFivePointTuple p =
      !![0, p, 0, 1 - p, 0;
         0, 0, p, 0, 1 - p;
         0, 0, p, 0, 1 - p;
         0, p, 0, 1 - p, 0;
         p, 1 - p, 0, 0, 0] := by
  obtain ⟨hg0, hg1, hg2, hg3, hg4⟩ := logisticMap_alphaC5_fivePointTuple
  obtain ⟨hh0, hh1, hh2, hh3, hh4⟩ := logisticMap_betaC5_fivePointTuple
  have hinj := injective_logisticFivePointTuple
  ext i j
  fin_cases i
  · change twoMapTransitionMatrix (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
        logisticFivePointTuple p 0 j = _
    simp only [twoMapTransitionMatrix_apply, hg0, hh0, hinj.eq_iff]
    fin_cases j <;> simp
  · change twoMapTransitionMatrix (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
        logisticFivePointTuple p 1 j = _
    simp only [twoMapTransitionMatrix_apply, hg1, hh1, hinj.eq_iff]
    fin_cases j <;> simp
  · change twoMapTransitionMatrix (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
        logisticFivePointTuple p 2 j = _
    simp only [twoMapTransitionMatrix_apply, hg2, hh2, hinj.eq_iff]
    fin_cases j <;> simp
  · change twoMapTransitionMatrix (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
        logisticFivePointTuple p 3 j = _
    simp only [twoMapTransitionMatrix_apply, hg3, hh3, hinj.eq_iff]
    fin_cases j <;> simp
  · change twoMapTransitionMatrix (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
        logisticFivePointTuple p 4 j = _
    simp only [twoMapTransitionMatrix_apply, hg4, hh4, hinj.eq_iff]
    fin_cases j <;> simp

/-- For $p \in [0, 1]$, `logisticFivePointStationary p` is a discrete probability distribution. -/
theorem isProbDist_logisticFivePointStationary {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbDist (logisticFivePointStationary p) := by
  have hden : 0 < 3 - 2 * p := by linarith [hp.2]
  rw [isProbDist_iff, Fin.sum_univ_five]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact div_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) hden.le
    · exact div_nonneg (sub_nonneg.mpr hp.2) hden.le
    · exact div_nonneg hp.1 hden.le
    · exact div_nonneg (sq_nonneg _) hden.le
    · exact div_nonneg (sub_nonneg.mpr hp.2) hden.le
  · simp only [logisticFivePointStationary_zero, logisticFivePointStationary_one,
      logisticFivePointStationary_two, logisticFivePointStationary_three,
      logisticFivePointStationary_four]
    calc p * (1 - p) / (3 - 2 * p) + (1 - p) / (3 - 2 * p) + p / (3 - 2 * p) +
          (1 - p) ^ 2 / (3 - 2 * p) + (1 - p) / (3 - 2 * p)
        = (p * (1 - p) + (1 - p) + p + (1 - p) ^ 2 + (1 - p)) / (3 - 2 * p) := by ring
      _ = (3 - 2 * p) / (3 - 2 * p) := by ring
      _ = 1 := div_self hden.ne'

/-- `logisticFivePointStationary p` is a stationary measure of the $5$-point logistic transition
matrix. -/
theorem isStationaryMeasure_logisticFivePointStationary (p : ℝ) :
    IsStationaryMeasure
      (twoMapTransitionMatrix (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
        logisticFivePointTuple p)
      (logisticFivePointStationary p) := by
  rw [isStationaryMeasure_iff, twoMapTransitionMatrix_logisticFivePoint]
  ext j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_five]
  simp only [logisticFivePointStationary_zero, logisticFivePointStationary_one,
    logisticFivePointStationary_two, logisticFivePointStationary_three,
    logisticFivePointStationary_four]
  by_cases hden : 3 - 2 * p = 0
  · have hp : p = 3 / 2 := by linarith
    subst hp
    fin_cases j <;> simp <;> norm_num
  · rcases j with ⟨_ | _ | _ | _ | _ | j, hj⟩
    · change (p * (1 - p)) / (3 - 2 * p) * 0 + (1 - p) / (3 - 2 * p) * 0 +
        p / (3 - 2 * p) * 0 + (1 - p) ^ 2 / (3 - 2 * p) * 0 +
        (1 - p) / (3 - 2 * p) * p = (p * (1 - p)) / (3 - 2 * p)
      field_simp; ring
    · change (p * (1 - p)) / (3 - 2 * p) * p + (1 - p) / (3 - 2 * p) * 0 +
        p / (3 - 2 * p) * 0 + (1 - p) ^ 2 / (3 - 2 * p) * p +
        (1 - p) / (3 - 2 * p) * (1 - p) = (1 - p) / (3 - 2 * p)
      field_simp; ring
    · change (p * (1 - p)) / (3 - 2 * p) * 0 + (1 - p) / (3 - 2 * p) * p +
        p / (3 - 2 * p) * p + (1 - p) ^ 2 / (3 - 2 * p) * 0 +
        (1 - p) / (3 - 2 * p) * 0 = p / (3 - 2 * p)
      field_simp; ring
    · change (p * (1 - p)) / (3 - 2 * p) * (1 - p) + (1 - p) / (3 - 2 * p) * 0 +
        p / (3 - 2 * p) * 0 + (1 - p) ^ 2 / (3 - 2 * p) * (1 - p) +
        (1 - p) / (3 - 2 * p) * 0 = (1 - p) ^ 2 / (3 - 2 * p)
      field_simp; ring
    · change (p * (1 - p)) / (3 - 2 * p) * 0 + (1 - p) / (3 - 2 * p) * (1 - p) +
        p / (3 - 2 * p) * (1 - p) + (1 - p) ^ 2 / (3 - 2 * p) * 0 +
        (1 - p) / (3 - 2 * p) * 0 = (1 - p) / (3 - 2 * p)
      field_simp; ring
    · omega

/-- For $p \in (0, 1)$, `logisticFivePointStationary p` is the unique stationary probability
distribution of the $5$-point logistic transition matrix. -/
theorem eq_logisticFivePointStationary_of_isStationaryMeasure {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) {π : Fin 5 → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure
      (twoMapTransitionMatrix (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
        logisticFivePointTuple p) π) :
    π = logisticFivePointStationary p := by
  obtain ⟨hg0, hg1, hg2, hg3, hg4⟩ := logisticMap_alphaC5_fivePointTuple
  obtain ⟨hh0, hh1, hh2, hh3, hh4⟩ := logisticMap_betaC5_fivePointTuple
  have hg_mem : ∀ i, logisticMap logisticAlphaC5 (logisticFivePointTuple i) ∈
      range logisticFivePointTuple := fun i ↦ by
    fin_cases i <;>
      [exact ⟨1, hg0.symm⟩; exact ⟨2, hg1.symm⟩; exact ⟨2, hg2.symm⟩;
       exact ⟨1, hg3.symm⟩; exact ⟨0, hg4.symm⟩]
  have hh_mem : ∀ i, logisticMap logisticBetaC5 (logisticFivePointTuple i) ∈
      range logisticFivePointTuple := fun i ↦ by
    fin_cases i <;>
      [exact ⟨3, hh0.symm⟩; exact ⟨4, hh1.symm⟩; exact ⟨4, hh2.symm⟩;
       exact ⟨3, hh3.symm⟩; exact ⟨1, hh4.symm⟩]
  have hp_icc : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hrow := twoMapTransitionMatrix_mem_rowStochastic
    injective_logisticFivePointTuple hg_mem hh_mem hp_icc
  have hirr : (twoMapTransitionMatrix (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
      logisticFivePointTuple p).IsIrreducible := by
    rw [isIrreducible_twoMapTransitionMatrix_iff hg_mem hh_mem hp, range_logisticFivePointTuple]
    exact isNPointTossAndCatch_five_logisticC5.1.2.2.2
  have hdiag : 0 < twoMapTransitionMatrix (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
      logisticFivePointTuple p 2 2 := by
    rw [twoMapTransitionMatrix_logisticFivePoint]; simpa using hp.1
  exact eq_of_isStationaryMeasure_of_isPrimitive hrow
    (isPrimitive_of_isIrreducible_of_diag_pos hirr hdiag) hπ_prob
    (isProbDist_logisticFivePointStationary hp_icc) hπ_stat
    (isStationaryMeasure_logisticFivePointStationary p)

private lemma abs_deriv_logisticC5_bounds :
    (0 < |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 0)| ∧
      |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 0)| < 9 / 10) ∧
    (0 < |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 0)| ∧
      |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 0)| < 7 / 5) ∧
    (0 < |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 1)| ∧
      |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 1)| < 1 / 5) ∧
    (0 < |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 1)| ∧
      |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 1)| < 3 / 10) ∧
    (0 < |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 2)| ∧
      |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 2)| < 1 / 5) ∧
    (0 < |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 2)| ∧
      |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 2)| < 3 / 10) ∧
    (0 < |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 3)| ∧
      |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 3)| < 9 / 10) ∧
    (0 < |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 3)| ∧
      |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 3)| < 7 / 5) ∧
    (0 < |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 4)| ∧
      |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 4)| < 3 / 2) ∧
    (0 < |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 4)| ∧
      |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 4)| < 23 / 10) := by
  obtain ⟨hα_lo, hα_hi⟩ := logisticAlphaC5_bounds
  obtain ⟨hβ_lo, hβ_hi⟩ := logisticBetaC5_bounds
  have hα0 : logisticAlphaC5 ≠ 0 := by linarith
  have hα1 : logisticAlphaC5 - 1 ≠ 0 := by linarith
  have hβ0 : logisticBetaC5 ≠ 0 := by linarith
  have hg0 : deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 0) =
      logisticAlphaC5 * (logisticBetaC5 - 2) / logisticBetaC5 := by
    rw [logisticFivePointTuple_zero, deriv_logisticMap]; field_simp
  have hh0 : deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 0) =
      logisticBetaC5 - 2 := by
    rw [logisticFivePointTuple_zero, deriv_logisticMap]; field_simp
  have hg1 : deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 1) =
      logisticAlphaC5 - 2 := by
    rw [logisticFivePointTuple_one, logisticPeriodTwoMinus_logisticBetaC5, deriv_logisticMap]
    field_simp
  have hh1 : deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 1) =
      logisticBetaC5 * (logisticAlphaC5 - 2) / logisticAlphaC5 := by
    rw [logisticFivePointTuple_one, logisticPeriodTwoMinus_logisticBetaC5, deriv_logisticMap]
    field_simp
  have hg2 : deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 2) =
      -(logisticAlphaC5 - 2) := by
    rw [logisticFivePointTuple_two, deriv_logisticMap, logisticFixedPt_apply]; field_simp; ring
  have hh2 : deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 2) =
      -(logisticBetaC5 * (logisticAlphaC5 - 2) / logisticAlphaC5) := by
    rw [logisticFivePointTuple_two, deriv_logisticMap, logisticFixedPt_apply]; field_simp; ring
  have hg3 : deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 3) =
      -(logisticAlphaC5 * (logisticBetaC5 - 2) / logisticBetaC5) := by
    rw [logisticFivePointTuple_three, deriv_logisticMap, logisticFixedPt_apply]; field_simp; ring
  have hh3 : deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 3) =
      -(logisticBetaC5 - 2) := by
    rw [logisticFivePointTuple_three, deriv_logisticMap, logisticFixedPt_apply]; field_simp; ring
  have hg4 : deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 4) =
      logisticAlphaC5 * (logisticAlphaC5 - 3) / (logisticAlphaC5 - 1) := by
    rw [logisticFivePointTuple_four, logisticPeriodTwoPlus_logisticBetaC5, deriv_logisticMap]
    field_simp; ring
  have hh4 : deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 4) =
      logisticBetaC5 * (logisticAlphaC5 - 3) / (logisticAlphaC5 - 1) := by
    rw [logisticFivePointTuple_four, logisticPeriodTwoPlus_logisticBetaC5, deriv_logisticMap]
    field_simp; ring
  rw [hg0, hh0, hg1, hh1, hg2, hh2, hg3, hh3, hg4, hh4]
  simp only [abs_neg]
  have h0g_pos : 0 < logisticAlphaC5 * (logisticBetaC5 - 2) / logisticBetaC5 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h0g_lt : logisticAlphaC5 * (logisticBetaC5 - 2) / logisticBetaC5 < 9 / 10 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have h0h_pos : 0 < logisticBetaC5 - 2 := by linarith
  have h0h_lt : logisticBetaC5 - 2 < 7 / 5 := by linarith
  have h1g_pos : 0 < logisticAlphaC5 - 2 := by linarith
  have h1g_lt : logisticAlphaC5 - 2 < 1 / 5 := by linarith
  have h1h_pos : 0 < logisticBetaC5 * (logisticAlphaC5 - 2) / logisticAlphaC5 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h1h_lt : logisticBetaC5 * (logisticAlphaC5 - 2) / logisticAlphaC5 < 3 / 10 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have h4g_ne : logisticAlphaC5 * (logisticAlphaC5 - 3) / (logisticAlphaC5 - 1) ≠ 0 :=
    div_ne_zero (by nlinarith) hα1
  have h4g_abs : |logisticAlphaC5 * (logisticAlphaC5 - 3) / (logisticAlphaC5 - 1)| < 3 / 2 := by
    rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    exact ⟨by nlinarith, by nlinarith⟩
  have h4h_ne : logisticBetaC5 * (logisticAlphaC5 - 3) / (logisticAlphaC5 - 1) ≠ 0 :=
    div_ne_zero (by nlinarith) hα1
  have h4h_abs : |logisticBetaC5 * (logisticAlphaC5 - 3) / (logisticAlphaC5 - 1)| < 23 / 10 := by
    rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨⟨abs_pos.mpr h0g_pos.ne', by rwa [abs_of_pos h0g_pos]⟩,
    ⟨abs_pos.mpr h0h_pos.ne', by rwa [abs_of_pos h0h_pos]⟩,
    ⟨abs_pos.mpr h1g_pos.ne', by rwa [abs_of_pos h1g_pos]⟩,
    ⟨abs_pos.mpr h1h_pos.ne', by rwa [abs_of_pos h1h_pos]⟩,
    ⟨abs_pos.mpr h1g_pos.ne', by rwa [abs_of_pos h1g_pos]⟩,
    ⟨abs_pos.mpr h1h_pos.ne', by rwa [abs_of_pos h1h_pos]⟩,
    ⟨abs_pos.mpr h0g_pos.ne', by rwa [abs_of_pos h0g_pos]⟩,
    ⟨abs_pos.mpr h0h_pos.ne', by rwa [abs_of_pos h0h_pos]⟩,
    ⟨abs_pos.mpr h4g_ne, h4g_abs⟩, ⟨abs_pos.mpr h4h_ne, h4h_abs⟩⟩

/-- For every selection probability $p \in [0, 1]$, the $5$-point logistic toss-and-catch
structure is linearly stable: $E[\lambda_p] < 0$. -/
theorem twoMapLyapunov_logisticFivePoint_neg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    twoMapLyapunov (logisticMap logisticAlphaC5) (logisticMap logisticBetaC5)
      logisticFivePointTuple (logisticFivePointStationary p) p < 0 := by
  obtain ⟨⟨hg0_pos, hg0_lt⟩, ⟨hh0_pos, hh0_lt⟩, ⟨hg1_pos, hg1_lt⟩, ⟨hh1_pos, hh1_lt⟩,
    ⟨hg2_pos, hg2_lt⟩, ⟨hh2_pos, hh2_lt⟩, ⟨hg3_pos, hg3_lt⟩, ⟨hh3_pos, hh3_lt⟩,
    ⟨hg4_pos, hg4_lt⟩, ⟨hh4_pos, hh4_lt⟩⟩ := abs_deriv_logisticC5_bounds
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hden : 0 < 3 - 2 * p := by linarith [hp.2]
  have hw0 : p * Real.log |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 0)| +
      (1 - p) * Real.log |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 0)| ≤
      p * Real.log (9 / 10) + (1 - p) * Real.log (7 / 5) :=
    add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hg0_pos hg0_lt.le) hp0)
      (mul_le_mul_of_nonneg_left (Real.log_le_log hh0_pos hh0_lt.le) hp1)
  have hw1 : p * Real.log |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 1)| +
      (1 - p) * Real.log |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 1)| ≤
      p * Real.log (1 / 5) + (1 - p) * Real.log (3 / 10) :=
    add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hg1_pos hg1_lt.le) hp0)
      (mul_le_mul_of_nonneg_left (Real.log_le_log hh1_pos hh1_lt.le) hp1)
  have hw2 : p * Real.log |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 2)| +
      (1 - p) * Real.log |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 2)| ≤
      p * Real.log (1 / 5) + (1 - p) * Real.log (3 / 10) :=
    add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hg2_pos hg2_lt.le) hp0)
      (mul_le_mul_of_nonneg_left (Real.log_le_log hh2_pos hh2_lt.le) hp1)
  have hw3 : p * Real.log |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 3)| +
      (1 - p) * Real.log |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 3)| ≤
      p * Real.log (9 / 10) + (1 - p) * Real.log (7 / 5) :=
    add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hg3_pos hg3_lt.le) hp0)
      (mul_le_mul_of_nonneg_left (Real.log_le_log hh3_pos hh3_lt.le) hp1)
  have hw4 : p * Real.log |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple 4)| +
      (1 - p) * Real.log |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple 4)| ≤
      p * Real.log (3 / 2) + (1 - p) * Real.log (23 / 10) :=
    add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hg4_pos hg4_lt.le) hp0)
      (mul_le_mul_of_nonneg_left (Real.log_le_log hh4_pos hh4_lt.le) hp1)
  have hprob := (isProbDist_iff.mp (isProbDist_logisticFivePointStationary hp)).1
  have hπ03 : logisticFivePointStationary p 0 + logisticFivePointStationary p 3 =
      (1 - p) / (3 - 2 * p) := by
    simp only [logisticFivePointStationary_zero, logisticFivePointStationary_three]
    field_simp [hden.ne']; ring
  have hπ12 : logisticFivePointStationary p 1 + logisticFivePointStationary p 2 =
      1 / (3 - 2 * p) := by
    simp only [logisticFivePointStationary_one, logisticFivePointStationary_two]
    field_simp [hden.ne']; ring
  have hsum_le :
      ∑ i : Fin 5, logisticFivePointStationary p i *
        (p * Real.log |deriv (logisticMap logisticAlphaC5) (logisticFivePointTuple i)| +
          (1 - p) * Real.log |deriv (logisticMap logisticBetaC5) (logisticFivePointTuple i)|) ≤
      (1 / (3 - 2 * p)) *
        (p * ((1 - p) * (Real.log (9 / 10) + Real.log (3 / 2)) + Real.log (1 / 5)) +
          (1 - p) * ((1 - p) * (Real.log (7 / 5) + Real.log (23 / 10)) + Real.log (3 / 10))) := by
    rw [Fin.sum_univ_five]
    have h0 := mul_le_mul_of_nonneg_left hw0 (hprob 0)
    have h1 := mul_le_mul_of_nonneg_left hw1 (hprob 1)
    have h2 := mul_le_mul_of_nonneg_left hw2 (hprob 2)
    have h3 := mul_le_mul_of_nonneg_left hw3 (hprob 3)
    have h4 := mul_le_mul_of_nonneg_left hw4 (hprob 4)
    have hcomb :
        (logisticFivePointStationary p 0 + logisticFivePointStationary p 3) *
          (p * Real.log (9 / 10) + (1 - p) * Real.log (7 / 5)) +
        (logisticFivePointStationary p 1 + logisticFivePointStationary p 2) *
          (p * Real.log (1 / 5) + (1 - p) * Real.log (3 / 10)) +
        logisticFivePointStationary p 4 *
          (p * Real.log (3 / 2) + (1 - p) * Real.log (23 / 10)) =
        (1 / (3 - 2 * p)) *
          (p * ((1 - p) * (Real.log (9 / 10) + Real.log (3 / 2)) + Real.log (1 / 5)) +
            (1 - p) * ((1 - p) * (Real.log (7 / 5) + Real.log (23 / 10)) +
              Real.log (3 / 10))) := by
      rw [hπ03, hπ12, logisticFivePointStationary_four]; ring
    linarith
  have hlogA_pos : 0 < Real.log (9 / 10) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_pos (by norm_num)
  have hlogA_neg : (1 - p) * (Real.log (9 / 10) + Real.log (3 / 2)) + Real.log (1 / 5) < 0 := by
    have h1 : (1 - p) * (Real.log (9 / 10) + Real.log (3 / 2)) ≤
        1 * (Real.log (9 / 10) + Real.log (3 / 2)) :=
      mul_le_mul_of_nonneg_right (by linarith [hp.1]) hlogA_pos.le
    have h2 : Real.log (9 / 10) + Real.log (3 / 2) + Real.log (1 / 5) = Real.log (27 / 100) := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 27 / 100) (by norm_num)]
  have hlogB_pos : 0 < Real.log (7 / 5) + Real.log (23 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_pos (by norm_num)
  have hlogB_neg : (1 - p) * (Real.log (7 / 5) + Real.log (23 / 10)) + Real.log (3 / 10) < 0 := by
    have h1 : (1 - p) * (Real.log (7 / 5) + Real.log (23 / 10)) ≤
        1 * (Real.log (7 / 5) + Real.log (23 / 10)) :=
      mul_le_mul_of_nonneg_right (by linarith [hp.1]) hlogB_pos.le
    have h2 : Real.log (7 / 5) + Real.log (23 / 10) + Real.log (3 / 10) = Real.log (483 / 500) := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 483 / 500) (by norm_num)]
  have hterm1 : p * ((1 - p) * (Real.log (9 / 10) + Real.log (3 / 2)) + Real.log (1 / 5)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp0 hlogA_neg.le
  have hterm2 :
      (1 - p) * ((1 - p) * (Real.log (7 / 5) + Real.log (23 / 10)) + Real.log (3 / 10)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp1 hlogB_neg.le
  have hinner_neg :
      p * ((1 - p) * (Real.log (9 / 10) + Real.log (3 / 2)) + Real.log (1 / 5)) +
        (1 - p) * ((1 - p) * (Real.log (7 / 5) + Real.log (23 / 10)) + Real.log (3 / 10)) < 0 := by
    rcases lt_or_eq_of_le hp0 with hp_pos | rfl
    · linarith [mul_neg_of_pos_of_neg hp_pos hlogA_neg]
    · have hp1_pos : (0 : ℝ) < 1 - 0 := by norm_num
      linarith [mul_neg_of_pos_of_neg hp1_pos hlogB_neg]
  rw [twoMapLyapunov_def]
  exact lt_of_le_of_lt hsum_le (mul_neg_of_pos_of_neg (one_div_pos.mpr hden) hinner_neg)

end FivePointLogisticLyapunov

end Papers.arxiv_2604_13124
