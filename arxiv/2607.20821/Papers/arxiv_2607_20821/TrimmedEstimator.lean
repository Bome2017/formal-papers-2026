module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20821.InverseStability

import PaperLib.Statistics.Asymptotic.UStatistic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2607_20821.VFunctionalCLT
import TauCeti.Probability.Moments.Variance

/-!
# Trimmed Ball-Codifference Functional, Empirical Estimator, and Sufficient-Rate Consistency

Lean 4 formalization (under standard Lean axioms) of the trimmed local codifference weight,
trimmed population and empirical Ball-codifference functionals, quantitative $L^1$ concentration
bounds, and consistency in probability under $(a_n)^{-3} / \sqrt{n} \to 0$ for Mohsen Rezapour and
Vahed Maroufy, *Ball-Codifference Screening for Heavy-Tailed Predictors* (`arXiv:2607.20821v1`),
inside `namespace Papers.arxiv_2607_20821`.

## Main declarations

* `Papers.arxiv_2607_20821.trimmedLocalCodiffWeight`,
  `Papers.arxiv_2607_20821.trimmedLocalCodiffWeight_zero`,
  `Papers.arxiv_2607_20821.trimmedLocalCodiffWeight_of_pos`,
  `Papers.arxiv_2607_20821.measurable_trimmedLocalCodiffWeight`,
  `Papers.arxiv_2607_20821.abs_trimmedLocalCodiffWeight_le_two`,
  `Papers.arxiv_2607_20821.trimmedBallCodiffSq`,
  `Papers.arxiv_2607_20821.trimmedBallCodiffSq_zero`,
  `Papers.arxiv_2607_20821.abs_trimmedBallCodiffSq_le_two`,
  `Papers.arxiv_2607_20821.tendsto_trimmedBallCodiffSq_ballCodiffSq`: trimmed population local
  weight and Ball-codifference functional with uniform boundedness and dominated convergence.
* `Papers.arxiv_2607_20821.trimmedEmpBallCodiffSq`,
  `Papers.arxiv_2607_20821.trimmedEmpBallCodiffSq_zero`,
  `Papers.arxiv_2607_20821.trimmedEmpBallCodiffSq_eq_trimmedBallCodiffSq_empMeasureXY`,
  `Papers.arxiv_2607_20821.abs_trimmedEmpBallCodiffSq_le_two`: trimmed empirical estimator and
  plug-in identity at `empMeasureXY`.
* `Papers.arxiv_2607_20821.integral_abs_trimmedEmpBallCodiffSq_sub_trimmedBallCodiffSq_le`,
  `Papers.arxiv_2607_20821.integral_abs_trimmedEmpBallCodiffSq_sub_le`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_trimmedEmpBallCodiffSq_sub_ballCodiffSq_ge`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_trimmedEmpBallCodiffSq_sub_ge_of_iIndepFun`:
  quantitative $L^1$ concentration bounds and consistency in probability when
  $(a_n)^{-3} / \sqrt{n} \to 0$.

## Source correspondence

* `ball_codifference.tex`: Section `\label{sec:asymptotic}`
  (`\label{ass:main}`(iii)), Appendix `\label{app:proof_clt}` (`\eqref{eq:kappa_G_app}`,
  `\eqref{eq:Phi_functional}`), and Appendix `\label{app:local}`.

## Formalization Notes

Under `\label{ass:main}`(iii), `tendsto_measureReal_trimmedEmpBallCodiffSq_sub_ge_of_iIndepFun`
establishes consistency in probability under $(a_n)^{-3} / \sqrt{n} \to 0$, whereas
`Papers/arxiv_2607_20821/TrimmingDivergence.lean` shows that bare $a_n \downarrow 0$ and
$n a_n \to \infty$ alone allow $\sqrt{n}$-scaled trimming bias to diverge.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_20821

/-! ### 1. Trimmed Population and Empirical Ball-Codifference Functionals -/

section TrimmedBallCodiff

/-- Trimmed local codifference weight at threshold `t`, replacing `θ.real A` by
`max (θ.real A) t` in `\eqref{eq:kappa_G_app}` (with `0` when the trimmed denominator is
nonpositive). -/
noncomputable def trimmedLocalCodiffWeight (t : ℝ) (θ : Measure (ℝ × ℝ))
    (w₁ w₂ : ℝ × ℝ) : ℝ :=
  let d := max (θ.real (prodMetricBall w₁ w₂)) t
  if d ≤ 0 then 0
  else (∫ w in prodMetricBall w₁ w₂, Real.cos (w.1 - w.2) ∂θ) / d -
    ((∫ w in prodMetricBall w₁ w₂, Real.cos w.1 ∂θ) *
      (∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂θ)) / d ^ 2

lemma trimmedLocalCodiffWeight_def (t : ℝ) (θ : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    trimmedLocalCodiffWeight t θ w₁ w₂ =
      let d := max (θ.real (prodMetricBall w₁ w₂)) t
      if d ≤ 0 then 0
      else (∫ w in prodMetricBall w₁ w₂, Real.cos (w.1 - w.2) ∂θ) / d -
        ((∫ w in prodMetricBall w₁ w₂, Real.cos w.1 ∂θ) *
          (∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂θ)) / d ^ 2 := rfl

/-- At threshold `t = 0`, `trimmedLocalCodiffWeight 0` coincides with `localCodiffWeight`. -/
@[simp]
theorem trimmedLocalCodiffWeight_zero (θ : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    trimmedLocalCodiffWeight 0 θ w₁ w₂ = localCodiffWeight θ w₁ w₂ := by
  rw [trimmedLocalCodiffWeight_def, localCodiffWeight_def]
  have hnn : 0 ≤ θ.real (prodMetricBall w₁ w₂) := measureReal_nonneg
  dsimp only; rw [max_eq_left hnn]
  by_cases h0 : θ.real (prodMetricBall w₁ w₂) = 0
  · rw [ite_eq_left h0.le, ite_eq_left h0]
  · rw [ite_eq_right (not_le.mpr (hnn.lt_of_ne' h0)), ite_eq_right h0]; ring

/-- Explicit formula for `trimmedLocalCodiffWeight t` when `0 < t`. -/
theorem trimmedLocalCodiffWeight_of_pos {t : ℝ} (ht : 0 < t) (θ : Measure (ℝ × ℝ))
    (w₁ w₂ : ℝ × ℝ) :
    trimmedLocalCodiffWeight t θ w₁ w₂ =
      (∫ w in prodMetricBall w₁ w₂, Real.cos (w.1 - w.2) ∂θ) /
          max (θ.real (prodMetricBall w₁ w₂)) t -
        ((∫ w in prodMetricBall w₁ w₂, Real.cos w.1 ∂θ) *
          (∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂θ)) /
            (max (θ.real (prodMetricBall w₁ w₂)) t) ^ 2 :=
  ite_eq_right (not_le.mpr (lt_of_lt_of_le ht (le_max_right _ _)))

private lemma measurable_setIntegral_prodBall (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ]
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ∫ w in prodMetricBall p.1 p.2, f w ∂θ := by
  have hind : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦
      (prodMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 :=
    (measurable_prodMetricBall_indicator (𝓧 := ℝ) (𝓨 := ℝ)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ∫ w in prodMetricBall p.1 p.2, f w ∂θ) =
      fun p ↦ ∫ w, (prodMetricBall p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) w * f w ∂θ := by
    funext p; rw [← integral_indicator (measurableSet_prodMetricBall p.1 p.2)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    classical
    by_cases hw : w ∈ prodMetricBall p.1 p.2 <;> simp [hw]
  rw [heq]
  exact (hind.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-- Joint Borel measurability of `(w₁, w₂) ↦ trimmedLocalCodiffWeight t θ w₁ w₂`. -/
theorem measurable_trimmedLocalCodiffWeight (t : ℝ) (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ] :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ trimmedLocalCodiffWeight t θ p.1 p.2 := by
  simp_rw [trimmedLocalCodiffWeight_def]
  have hd := (measurable_measureReal_prodMetricBall θ).max (measurable_const (a := t))
  exact Measurable.ite (measurableSet_le hd measurable_const) measurable_const
    (((measurable_setIntegral_prodBall θ (by fun_prop)).div hd).sub
      (((measurable_setIntegral_prodBall θ (by fun_prop)).mul
        (measurable_setIntegral_prodBall θ (by fun_prop))).div (hd.pow_const 2)))

private lemma abs_setIntegral_le_measureReal (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ]
    (A : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (hf : ∀ w, |f w| ≤ 1) :
    |∫ w in A, f w ∂θ| ≤ θ.real A := by
  have hnorm : ‖∫ w in A, f w ∂θ‖ ≤ 1 * θ.real A :=
    norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top θ A)
      (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using hf w)
  simpa only [Real.norm_eq_abs, one_mul] using hnorm

/-- The trimmed local codifference weight is uniformly bounded by `2` for every finite measure. -/
theorem abs_trimmedLocalCodiffWeight_le_two (t : ℝ) (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ]
    (w₁ w₂ : ℝ × ℝ) : |trimmedLocalCodiffWeight t θ w₁ w₂| ≤ 2 := by
  rw [trimmedLocalCodiffWeight_def]
  set d := max (θ.real (prodMetricBall w₁ w₂)) t
  by_cases hd : d ≤ 0
  · rw [ite_eq_left hd]; norm_num
  · rw [ite_eq_right hd]
    have hd_pos : 0 < d := not_le.mp hd
    have hcos (f : ℝ × ℝ → ℝ) (hf : ∀ w, |f w| ≤ 1) :
        |∫ w in prodMetricBall w₁ w₂, f w ∂θ| ≤ d :=
      (abs_setIntegral_le_measureReal θ _ f hf).trans (le_max_left _ _)
    have hq1 : |(∫ w in prodMetricBall w₁ w₂, Real.cos (w.1 - w.2) ∂θ) / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]; exact hcos _ fun _ ↦ Real.abs_cos_le_one _
    have hq2 : |((∫ w in prodMetricBall w₁ w₂, Real.cos w.1 ∂θ) *
        (∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂θ)) / d ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hd_pos),
        div_le_one (sq_pos_of_pos hd_pos), sq]
      exact mul_le_mul (hcos _ fun _ ↦ Real.abs_cos_le_one _)
        (hcos _ fun _ ↦ Real.abs_cos_le_one _) (abs_nonneg _) hd_pos.le
    exact (abs_sub _ _).trans (by linarith)

/-- Trimmed population Ball-codifference functional at threshold `t`. -/
noncomputable def trimmedBallCodiffSq (t : ℝ) (θ : Measure (ℝ × ℝ)) : ℝ :=
  ∫ p, (ballDiscrepancy θ p.1 p.2) ^ 2 * trimmedLocalCodiffWeight t θ p.1 p.2 ∂(θ.prod θ)

lemma trimmedBallCodiffSq_def (t : ℝ) (θ : Measure (ℝ × ℝ)) :
    trimmedBallCodiffSq t θ =
      ∫ p, (ballDiscrepancy θ p.1 p.2) ^ 2 * trimmedLocalCodiffWeight t θ p.1 p.2 ∂(θ.prod θ) :=
  rfl

/-- At threshold `t = 0`, `trimmedBallCodiffSq 0` coincides with `ballCodiffSq`. -/
@[simp]
theorem trimmedBallCodiffSq_zero (θ : Measure (ℝ × ℝ)) :
    trimmedBallCodiffSq 0 θ = ballCodiffSq θ := by
  rw [trimmedBallCodiffSq_def, ballCodiffSq_def]; simp_rw [trimmedLocalCodiffWeight_zero]

/-- Pointwise bound `|(ballDiscrepancy θ p.1 p.2)^2 * trimmedLocalCodiffWeight t θ p.1 p.2| ≤ 2`. -/
theorem abs_ballDiscrepancy_sq_mul_trimmedLocalCodiffWeight_le_two (t : ℝ) (θ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure θ] (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    |(ballDiscrepancy θ p.1 p.2) ^ 2 * trimmedLocalCodiffWeight t θ p.1 p.2| ≤ 2 := by
  rw [abs_mul, abs_pow]
  have hd : |ballDiscrepancy θ p.1 p.2| ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_ballDiscrepancy_le_one θ p.1 p.2) 2
  nlinarith [sq_nonneg |ballDiscrepancy θ p.1 p.2|,
    abs_nonneg (trimmedLocalCodiffWeight t θ p.1 p.2),
    abs_trimmedLocalCodiffWeight_le_two t θ p.1 p.2]

/-- For every probability measure `θ` on `ℝ × ℝ` and every `t`, `|trimmedBallCodiffSq t θ| ≤ 2`. -/
theorem abs_trimmedBallCodiffSq_le_two (t : ℝ) (θ : Measure (ℝ × ℝ)) [IsProbabilityMeasure θ] :
    |trimmedBallCodiffSq t θ| ≤ 2 := by
  rw [trimmedBallCodiffSq_def]
  have hnorm : ‖∫ p, (ballDiscrepancy θ p.1 p.2) ^ 2 *
      trimmedLocalCodiffWeight t θ p.1 p.2 ∂(θ.prod θ)‖ ≤ 2 := by
    simpa using norm_integral_le_of_norm_le_const (μ := θ.prod θ)
      (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (ballDiscrepancy θ p.1 p.2) ^ 2 * trimmedLocalCodiffWeight t θ p.1 p.2)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]
        exact abs_ballDiscrepancy_sq_mul_trimmedLocalCodiffWeight_le_two t θ p)
  simpa only [Real.norm_eq_abs] using hnorm

/-- Dominated convergence for trimmed population Ball-codifference: for every probability measure
`F` on `ℝ × ℝ` and every positive trimming sequence `a n → 0`, `trimmedBallCodiffSq (a n) F`
converges to `ballCodiffSq F`. -/
theorem tendsto_trimmedBallCodiffSq_ballCodiffSq (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ trimmedBallCodiffSq (a n) F) atTop (𝓝 (ballCodiffSq F)) := by
  simp_rw [trimmedBallCodiffSq_def]; rw [ballCodiffSq_def]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
    (fun n ↦ (((measurable_ballDiscrepancy F).pow_const 2).mul
      (measurable_trimmedLocalCodiffWeight (a n) F)).aestronglyMeasurable) (integrable_const 2)
    (fun n ↦ ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]
      exact abs_ballDiscrepancy_sq_mul_trimmedLocalCodiffWeight_le_two (a n) F p)
    (ae_of_all _ fun p ↦ ?_)
  by_cases hp : F.real (prodMetricBall p.1 p.2) = 0
  · have hzero (n : ℕ) : trimmedLocalCodiffWeight (a n) F p.1 p.2 = 0 := by
      rw [trimmedLocalCodiffWeight_of_pos (ha_pos n)]
      have hz (f : ℝ × ℝ → ℝ) (hf : ∀ w, |f w| ≤ 1) : ∫ w in prodMetricBall p.1 p.2, f w ∂F = 0 :=
        abs_eq_zero.mp (le_antisymm
          ((abs_setIntegral_le_measureReal F _ f hf).trans_eq hp) (abs_nonneg _))
      simp [hz _ fun _ ↦ Real.abs_cos_le_one _]
    have hloc0 : localCodiffWeight F p.1 p.2 = 0 := by rw [localCodiffWeight_def, ite_eq_left hp]
    simp_rw [hzero, hloc0, mul_zero]; exact tendsto_const_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha_zero.eventually (gt_mem_nhds (measureReal_nonneg.lt_of_ne' hp))] with n hn
    congr 1
    rw [localCodiffWeight_def, ite_eq_right hp, trimmedLocalCodiffWeight_of_pos (ha_pos n),
      max_eq_left hn.le]
    ring

/-- Trimmed empirical Ball-codifference estimator at threshold `t`. -/
noncomputable def trimmedEmpBallCodiffSq (t : ℝ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
    (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 *
      (empC1 x y i j / max (empDeltaXY x y i j) t -
        (empC2 x y i j * empC3 x y i j) / (max (empDeltaXY x y i j) t) ^ 2)

lemma trimmedEmpBallCodiffSq_def (t : ℝ) {n : ℕ} (x y : Fin n → ℝ) :
    trimmedEmpBallCodiffSq t x y =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 *
          (empC1 x y i j / max (empDeltaXY x y i j) t -
            (empC2 x y i j * empC3 x y i j) / (max (empDeltaXY x y i j) t) ^ 2) := rfl

/-- At threshold `t = 0`, `trimmedEmpBallCodiffSq 0` coincides with `empBallCodiffSq`. -/
@[simp]
theorem trimmedEmpBallCodiffSq_zero {n : ℕ} (x y : Fin n → ℝ) :
    trimmedEmpBallCodiffSq 0 x y = empBallCodiffSq x y := by
  rw [trimmedEmpBallCodiffSq_def, empBallCodiffSq_eq_denominator_expanded]
  refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [max_eq_left (zero_lt_empDeltaXY x y i j).le]

private lemma empAvg_ind_mem_Icc {α : Type*} {n : ℕ} (hn : 0 < n) (s : Set α) (z : Fin n → α) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, s.indicator (fun _ ↦ (1 : ℝ)) (z k) ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf (k : Fin n) : s.indicator (fun _ ↦ (1 : ℝ)) (z k) ∈ Set.Icc (0 : ℝ) 1 := by
    classical
    by_cases h : z k ∈ s <;> simp [h]
  refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k _ ↦ (hf k).1), ?_⟩
  exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ ↦ (hf k).2).trans_eq (by simp))
    (inv_nonneg.mpr hn_pos.le)).trans_eq (inv_mul_cancel₀ hn_pos.ne')

private lemma empDeltaXY_mem_Icc {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) (i j : Fin n) :
    empDeltaXY x y i j ∈ Set.Icc (0 : ℝ) 1 := by
  simpa only [empDeltaXY_def, deltaXY_eq_indicator] using
    empAvg_ind_mem_Icc hn (prodMetricBall (x i, y i) (x j, y j)) (fun k ↦ (x k, y k))

private lemma empDeltaX_mem_Icc {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i j : Fin n) :
    empDeltaX x i j ∈ Set.Icc (0 : ℝ) 1 :=
  empAvg_ind_mem_Icc hn (closedMetricBall (x i) (x j)) x

private lemma empDeltaY_mem_Icc {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (i j : Fin n) :
    empDeltaY y i j ∈ Set.Icc (0 : ℝ) 1 :=
  empAvg_ind_mem_Icc hn (closedMetricBall (y i) (y j)) y

/-- For `1 ≤ n`, the trimmed empirical Ball-codifference equals the trimmed population functional
evaluated at `empMeasureXY x y`. -/
theorem trimmedEmpBallCodiffSq_eq_trimmedBallCodiffSq_empMeasureXY (t : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    trimmedEmpBallCodiffSq t x y = trimmedBallCodiffSq t (empMeasureXY x y) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hprob : IsProbabilityMeasure (empMeasureXY x y) := by
    change IsProbabilityMeasure
      (TauCeti.Probability.empiricalFiniteMeasure (fun k : Fin n ↦ (x k, y k)) : Measure (ℝ × ℝ))
    infer_instance
  have hint : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (ballDiscrepancy (empMeasureXY x y) p.1 p.2) ^ 2 *
        trimmedLocalCodiffWeight t (empMeasureXY x y) p.1 p.2)
      ((empMeasureXY x y).prod (empMeasureXY x y)) :=
    Integrable.of_bound ((((measurable_ballDiscrepancy _).pow_const 2).mul
      (measurable_trimmedLocalCodiffWeight t _)).aestronglyMeasurable) 2
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]
        exact abs_ballDiscrepancy_sq_mul_trimmedLocalCodiffWeight_le_two t _ p)
  have hemp_int (f : ℝ × ℝ → ℝ) : ∫ w, f w ∂(empMeasureXY x y) =
      (n : ℝ)⁻¹ * ∑ k : Fin n, f (x k, y k) := by
    simpa [empMeasureXY_def, Fintype.card_fin] using
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass
        (x := fun k : Fin n ↦ (x k, y k)) f
  have hreal_emp {α : Type} [MeasurableSpace α] (z : Fin n → α) {s : Set α}
      (hs : MeasurableSet s) :
      (TauCeti.Probability.empiricalFiniteMeasure z : Measure α).real s =
        (n : ℝ)⁻¹ * ∑ k : Fin n, s.indicator (fun _ ↦ (1 : ℝ)) (z k) := by
    rw [measureReal_def, TauCeti.Probability.empiricalFiniteMeasure_apply hs, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
    · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        classical
        by_cases hk : z k ∈ s <;> simp [hk]
    · intro k _
      classical
      by_cases hk : z k ∈ s <;> simp [hk]
  rw [trimmedBallCodiffSq_def, integral_prod _ hint]
  simp_rw [hemp_int]; rw [← Finset.mul_sum, ← mul_assoc, ← sq, trimmedEmpBallCodiffSq_def]
  refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_)
  have hA : (empMeasureXY x y).real (prodMetricBall (x i, y i) (x j, y j)) =
      empDeltaXY x y i j := by
    rw [empMeasureXY_def, hreal_emp _ (measurableSet_prodMetricBall _ _), empDeltaXY_def]
    exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ (deltaXY_eq_indicator ..).symm)
  have hX : (empMeasureXY x y).fst.real (closedMetricBall (x i) (x j)) = empDeltaX x i j := by
    have hfst : (empMeasureXY x y).fst =
        (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ) := by
      rw [Measure.fst, empMeasureXY_def, ← FiniteMeasure.toMeasure_map,
        TauCeti.Probability.map_empiricalFiniteMeasure measurable_fst]; rfl
    rw [hfst, hreal_emp _ (measurableSet_closedMetricBall _ _), empDeltaX_def]; rfl
  have hY : (empMeasureXY x y).snd.real (closedMetricBall (y i) (y j)) = empDeltaY y i j := by
    have hsnd : (empMeasureXY x y).snd =
        (TauCeti.Probability.empiricalFiniteMeasure y : Measure ℝ) := by
      rw [Measure.snd, empMeasureXY_def, ← FiniteMeasure.toMeasure_map,
        TauCeti.Probability.map_empiricalFiniteMeasure measurable_snd]; rfl
    rw [hsnd, hreal_emp _ (measurableSet_closedMetricBall _ _), empDeltaY_def]; rfl
  have hset (g : ℝ × ℝ → ℝ) : ∫ w in prodMetricBall (x i, y i) (x j, y j), g w ∂(empMeasureXY x y) =
      (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * g (x k, y k) := by
    rw [← integral_indicator (measurableSet_prodMetricBall _ _), hemp_int]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [deltaXY_eq_indicator]
    classical
    by_cases hk : (x k, y k) ∈ prodMetricBall (x i, y i) (x j, y j) <;> simp [hk]
  have hd_pos : 0 < max (empDeltaXY x y i j) t :=
    lt_of_lt_of_le (zero_lt_empDeltaXY x y i j) (le_max_left _ _)
  rw [ballDiscrepancy_def, hA, hX, hY, trimmedLocalCodiffWeight_def]; dsimp only
  rw [hA, ite_eq_right (not_le.mpr hd_pos), hset (fun w ↦ Real.cos (w.1 - w.2)),
    hset (fun w ↦ Real.cos w.1), hset (fun w ↦ Real.cos w.2),
    ← empC1_def, ← empC2_def, ← empC3_def]

/-- For every `t : ℝ` and every finite sample `(x, y)`, `|trimmedEmpBallCodiffSq t x y| ≤ 2`. -/
theorem abs_trimmedEmpBallCodiffSq_le_two (t : ℝ) {n : ℕ} (x y : Fin n → ℝ) :
    |trimmedEmpBallCodiffSq t x y| ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trimmedEmpBallCodiffSq_def]
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hprob : IsProbabilityMeasure (empMeasureXY x y) := by
    change IsProbabilityMeasure
      (TauCeti.Probability.empiricalFiniteMeasure (fun k : Fin n ↦ (x k, y k)) : Measure (ℝ × ℝ))
    infer_instance
  rw [trimmedEmpBallCodiffSq_eq_trimmedBallCodiffSq_empMeasureXY t hn]
  exact abs_trimmedBallCodiffSq_le_two t (empMeasureXY x y)

/-! ### 2. Quantitative $L^1$ Fluctuation Bound and Sufficient-Rate Trimmed Consistency -/

private lemma abs_trimmedTerm_sub_le {t : ℝ} (ht : 0 < t)
    {u u' ux ux' uy uy' c1 c1' c2 c2' c3 c3' : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hu' : u' ∈ Set.Icc (0 : ℝ) 1)
    (hux : ux ∈ Set.Icc (0 : ℝ) 1) (hux' : ux' ∈ Set.Icc (0 : ℝ) 1)
    (huy : uy ∈ Set.Icc (0 : ℝ) 1) (huy' : uy' ∈ Set.Icc (0 : ℝ) 1)
    (hc1 : |c1| ≤ u) (hc2 : |c2| ≤ u) (hc3 : |c3| ≤ u)
    (hc1' : |c1'| ≤ u') (hc2' : |c2'| ≤ u') (hc3' : |c3'| ≤ u') :
    |(u - ux * uy) ^ 2 * (c1 / max u t - (c2 * c3) / (max u t) ^ 2) -
        (u' - ux' * uy') ^ 2 * (c1' / max u' t - (c2' * c3') / (max u' t) ^ 2)| ≤
      (4 + t⁻¹ ^ 2 + 2 * t⁻¹ ^ 3) * |u - u'| + 4 * |ux - ux'| + 4 * |uy - uy'| +
        t⁻¹ * |c1 - c1'| + t⁻¹ ^ 2 * |c2 - c2'| + t⁻¹ ^ 2 * |c3 - c3'| := by
  set d := max u t; set d' := max u' t
  have hd_pos : 0 < d := lt_of_lt_of_le ht (le_max_right u t)
  have hD : |u - ux * uy| ≤ 1 := abs_le.mpr ⟨by nlinarith [hu.1, hu.2, hux.1, hux.2, huy.1, huy.2],
    by nlinarith [hu.1, hu.2, hux.1, hux.2, huy.1, huy.2]⟩
  have hD' : |u' - ux' * uy'| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [hu'.1, hu'.2, hux'.1, hux'.2, huy'.1, huy'.2],
      by nlinarith [hu'.1, hu'.2, hux'.1, hux'.2, huy'.1, huy'.2]⟩
  have hD'_sq : (u' - ux' * uy') ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hD' 2
  have hK : |c1 / d - (c2 * c3) / d ^ 2| ≤ 2 := by
    have hq1 : |c1 / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]; exact hc1.trans (le_max_left u t)
    have hq2 : |(c2 * c3) / d ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hd_pos),
        div_le_one (sq_pos_of_pos hd_pos), sq]
      exact mul_le_mul (hc2.trans (le_max_left u t)) (hc3.trans (le_max_left u t))
        (abs_nonneg _) hd_pos.le
    exact (abs_sub _ _).trans (by linarith)
  have hmul_sub (a a' b b' : ℝ) (ha' : |a'| ≤ 1) (hb : |b| ≤ 1) :
      |a * b - a' * b'| ≤ |a - a'| + |b - b'| := by
    rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
      (mul_le_of_le_one_left (abs_nonneg _) ha')
  have hD_diff : |(u - ux * uy) ^ 2 - (u' - ux' * uy') ^ 2| ≤
      2 * (|u - u'| + |ux - ux'| + |uy - uy'|) := by
    have hprod := hmul_sub ux ux' uy uy' (by rw [abs_of_nonneg hux'.1]; exact hux'.2)
      (by rw [abs_of_nonneg huy.1]; exact huy.2)
    have hlin : |(u - ux * uy) - (u' - ux' * uy')| ≤ |u - u'| + |ux - ux'| + |uy - uy'| := by
      rw [show (u - ux * uy) - (u' - ux' * uy') = (u - u') - (ux * uy - ux' * uy') by ring]
      exact (abs_sub _ _).trans (by linarith)
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hlin (abs_nonneg _) zero_le_two
  have hinv1 : |d⁻¹ - d'⁻¹| ≤ t⁻¹ ^ 2 * |u - u'| := by simpa using abs_inv_pow_max_sub_le 1 ht u u'
  have hinv2 : |(d ^ 2)⁻¹ - (d' ^ 2)⁻¹| ≤ 2 * t⁻¹ ^ 3 * |u - u'| := by
    simpa using abs_inv_pow_max_sub_le 2 ht u u'
  have hK1 : |c1 / d - c1' / d'| ≤ t⁻¹ * |c1 - c1'| + t⁻¹ ^ 2 * |u - u'| := by
    rw [show c1 / d - c1' / d' = (c1 - c1') * d⁻¹ + c1' * (d⁻¹ - d'⁻¹) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
    have h1 : |c1 - c1'| * d⁻¹ ≤ t⁻¹ * |c1 - c1'| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ht (le_max_right u t)) (abs_nonneg _)
    exact add_le_add h1 ((mul_le_of_le_one_left (abs_nonneg _) (hc1'.trans hu'.2)).trans hinv1)
  have hK2 : |(c2 * c3) / d ^ 2 - (c2' * c3') / d' ^ 2| ≤
      t⁻¹ ^ 2 * |c2 - c2'| + t⁻¹ ^ 2 * |c3 - c3'| + 2 * t⁻¹ ^ 3 * |u - u'| := by
    rw [show (c2 * c3) / d ^ 2 - (c2' * c3') / d' ^ 2 =
      (c2 * c3 - c2' * c3') * (d ^ 2)⁻¹ + (c2' * c3') * ((d ^ 2)⁻¹ - (d' ^ 2)⁻¹) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd_pos))]
    have hd_inv2 : (d ^ 2)⁻¹ ≤ t⁻¹ ^ 2 := by
      rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos ht) (pow_le_pow_left₀ ht.le (le_max_right u t) 2)
    have h1 : |c2 * c3 - c2' * c3'| * (d ^ 2)⁻¹ ≤ t⁻¹ ^ 2 * |c2 - c2'| + t⁻¹ ^ 2 * |c3 - c3'| :=
      (mul_le_mul (hmul_sub c2 c2' c3 c3' (hc2'.trans hu'.2) (hc3.trans hu.2)) hd_inv2
        (inv_nonneg.mpr (sq_nonneg d)) (by positivity)).trans_eq (by ring)
    have hc23' : |c2' * c3'| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul (hc2'.trans hu'.2) (hc3'.trans hu'.2)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    linarith [(mul_le_of_le_one_left (abs_nonneg _) hc23').trans hinv2]
  have hK_diff : |(c1 / d - (c2 * c3) / d ^ 2) - (c1' / d' - (c2' * c3') / d' ^ 2)| ≤
      (t⁻¹ ^ 2 + 2 * t⁻¹ ^ 3) * |u - u'| + t⁻¹ * |c1 - c1'| +
        t⁻¹ ^ 2 * |c2 - c2'| + t⁻¹ ^ 2 * |c3 - c3'| := by
    rw [show (c1 / d - (c2 * c3) / d ^ 2) - (c1' / d' - (c2' * c3') / d' ^ 2) =
      (c1 / d - c1' / d') - ((c2 * c3) / d ^ 2 - (c2' * c3') / d' ^ 2) by ring]
    exact (abs_sub _ _).trans (by linarith)
  rw [show (u - ux * uy) ^ 2 * (c1 / d - (c2 * c3) / d ^ 2) -
        (u' - ux' * uy') ^ 2 * (c1' / d' - (c2' * c3') / d' ^ 2) =
      ((u - ux * uy) ^ 2 - (u' - ux' * uy') ^ 2) * (c1 / d - (c2 * c3) / d ^ 2) +
        (u' - ux' * uy') ^ 2 *
          ((c1 / d - (c2 * c3) / d ^ 2) - (c1' / d' - (c2' * c3') / d' ^ 2)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (u' - ux' * uy'))]
  have hA : |(u - ux * uy) ^ 2 - (u' - ux' * uy') ^ 2| * |c1 / d - (c2 * c3) / d ^ 2| ≤
      4 * (|u - u'| + |ux - ux'| + |uy - uy'|) :=
    (mul_le_mul hD_diff hK (abs_nonneg _) (by positivity)).trans_eq (by ring)
  linarith [(mul_le_of_le_one_left (abs_nonneg _) hD'_sq).trans hK_diff]

private lemma measurable_closedBall_indicator :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦
      (closedMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 := by
  let S : Set ((ℝ × ℝ) × ℝ) := {q | dist q.2 q.1.1 ≤ dist q.1.2 q.1.1}
  have hS : MeasurableSet S := measurableSet_le
    (continuous_dist.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).measurable
    (continuous_dist.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_fst))).measurable
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦
        (closedMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    funext q
    classical
    by_cases hq : q ∈ S
    · simp [hq, show q.2 ∈ closedMetricBall q.1.1 q.1.2 by simpa [S, mem_closedMetricBall] using hq]
    · simp [hq, show q.2 ∉ closedMetricBall q.1.1 q.1.2 by simpa [S, mem_closedMetricBall] using hq]
  rw [heq]; exact measurable_const.indicator hS

private lemma measurable_deltaXY_pi (n : ℕ) (i j k : Fin n) :
    Measurable fun z : Fin n → ℝ × ℝ ↦ deltaXY (fun r ↦ (z r).1) (fun r ↦ (z r).2) i j k := by
  have heq : (fun z : Fin n → ℝ × ℝ ↦ deltaXY (fun r ↦ (z r).1) (fun r ↦ (z r).2) i j k) =
      (fun p : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
        (prodMetricBall p.1 p.2.1).indicator (fun _ ↦ (1 : ℝ)) p.2.2) ∘
        (fun z : Fin n → ℝ × ℝ ↦ (z i, (z j, z k))) := by
    funext z; exact deltaXY_eq_indicator (fun r ↦ (z r).1) (fun r ↦ (z r).2) i j k
  rw [heq]
  exact (measurable_prodMetricBall_indicator (𝓧 := ℝ) (𝓨 := ℝ)).comp
    ((measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k)))

private lemma measurable_empDeltaXY_pi (n : ℕ) (i j : Fin n) :
    Measurable fun z : Fin n → ℝ × ℝ ↦ empDeltaXY (fun r ↦ (z r).1) (fun r ↦ (z r).2) i j :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_deltaXY_pi n i j k)

private lemma measurable_empDeltaCoord_pi (n : ℕ) (i j : Fin n) {proj : ℝ × ℝ → ℝ}
    (hp : Measurable proj) :
    Measurable fun z : Fin n → ℝ × ℝ ↦
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        (closedMetricBall (proj (z i)) (proj (z j))).indicator (fun _ ↦ (1 : ℝ)) (proj (z k)) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_closedBall_indicator.comp
      (((hp.comp (measurable_pi_apply i)).prodMk (hp.comp (measurable_pi_apply j))).prodMk
        (hp.comp (measurable_pi_apply k))))

private lemma measurable_empC_pi (n : ℕ) (i j : Fin n) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable fun z : Fin n → ℝ × ℝ ↦
      (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY (fun r ↦ (z r).1) (fun r ↦ (z r).2) i j k * g (z k) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_deltaXY_pi n i j k).mul (hg.comp (measurable_pi_apply k)))

private lemma measurable_trimmedEmpBallCodiffSq_pi (t : ℝ) (n : ℕ) :
    Measurable fun z : Fin n → ℝ × ℝ ↦
      trimmedEmpBallCodiffSq t (fun k ↦ (z k).1) (fun k ↦ (z k).2) := by
  simp_rw [trimmedEmpBallCodiffSq_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  have hm_XY := measurable_empDeltaXY_pi n i j
  have hm_X : Measurable fun z : Fin n → ℝ × ℝ ↦ empDeltaX (fun r ↦ (z r).1) i j :=
    measurable_empDeltaCoord_pi n i j measurable_fst
  have hm_Y : Measurable fun z : Fin n → ℝ × ℝ ↦ empDeltaY (fun r ↦ (z r).2) i j :=
    measurable_empDeltaCoord_pi n i j measurable_snd
  have hm_C1 : Measurable fun z : Fin n → ℝ × ℝ ↦ empC1 (fun r ↦ (z r).1) (fun r ↦ (z r).2) i j :=
    measurable_empC_pi n i j (g := fun w : ℝ × ℝ ↦ Real.cos (w.1 - w.2)) (by fun_prop)
  have hm_C2 : Measurable fun z : Fin n → ℝ × ℝ ↦ empC2 (fun r ↦ (z r).1) (fun r ↦ (z r).2) i j :=
    measurable_empC_pi n i j (g := fun w : ℝ × ℝ ↦ Real.cos w.1) (by fun_prop)
  have hm_C3 : Measurable fun z : Fin n → ℝ × ℝ ↦ empC3 (fun r ↦ (z r).1) (fun r ↦ (z r).2) i j :=
    measurable_empC_pi n i j (g := fun w : ℝ × ℝ ↦ Real.cos w.2) (by fun_prop)
  exact ((hm_XY.sub (hm_X.mul hm_Y)).pow_const 2).mul
    ((hm_C1.div (hm_XY.max measurable_const)).sub
      ((hm_C2.mul hm_C3).div ((hm_XY.max measurable_const).pow_const 2)))

private lemma integral_abs_empV2_sub_vFunctional_le {α : Type*} [MeasurableSpace α]
    (F : Measure α) [IsProbabilityMeasure F] {n : ℕ} (hn : 3 ≤ n)
    {g : α × α → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ p, |g p| ≤ M) :
    ∫ z : Fin n → α, |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, g (z i, z j) -
        ∫ p, g p ∂(F.prod F)| ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      (4 * M) / √(n : ℝ) + (8 * M) / (n : ℝ) := by
  have hM : 0 ≤ M := by
    have ⟨a₀⟩ : Nonempty α := by
      by_contra h; rw [not_nonempty_iff] at h
      have hu := IsProbabilityMeasure.measure_univ (μ := F)
      simp [Set.univ_eq_empty_iff.mpr h] at hu
    exact (abs_nonneg _).trans (hg_bd (a₀, a₀))
  let πn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ F
  let k : (Fin 2 → α) → ℝ := fun u ↦ g (u 0, u 1)
  have hk_meas : Measurable k :=
    hg_meas.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hk_bd : ∀ u, |k u| ≤ M := fun u ↦ hg_bd (u 0, u 1)
  let h : (Fin 2 → α) → ℝ := symmetrizeKernel k
  have hh_sym : IsSymmetricKernel h := isSymmetricKernel_symmetrizeKernel k
  have hh_bd : ∀ u, |h u| ≤ M := abs_symmetrizeKernel_le hk_bd
  have hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ F) :=
    MemLp.of_bound (measurable_symmetrizeKernel hk_meas).aestronglyMeasurable M
      (ae_of_all _ fun u ↦ by simpa only [Real.norm_eq_abs] using hh_bd u)
  have hmean_eq : ∫ p, g p ∂(F.prod F) = uStatMean F h := by
    have h1 : ∫ p, g p ∂(F.prod F) = vFunctional 2 k F :=
      ((measurePreserving_piFinTwo (fun _ : Fin 2 ↦ F)).integral_comp' (g := g)).symm
    rw [h1, ← vFunctional_symmetrizeKernel (Integrable.of_bound hk_meas.aestronglyMeasurable M
      (ae_of_all _ fun u ↦ by simpa only [Real.norm_eq_abs] using hk_bd u)),
      uStatMean_def, vFunctional_def]
  have hemp_eq (z : Fin n → α) :
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, g (z i, z j) = empVFunctional 2 n k z := by
    rw [empVFunctional_def, inv_pow]; congr 1; rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (finTwoArrowEquiv (Fin n))
      (fun p : Fin n × Fin n ↦ g (z p.1, z p.2))).symm
  have hvar_h : Var[h; Measure.pi fun _ : Fin 2 ↦ F] ≤ M ^ 2 :=
    (variance_le_expectation_sq hh2.aestronglyMeasurable).trans
      ((integral_mono hh2.integrable_sq (integrable_const (M ^ 2)) fun u ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh_bd u) 2).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hU2 : MemLp (orderedUStatistic h) 2 πn := memLp_two_orderedUStatistic_pi F hh2
  have hU_sub : MemLp (fun z : Fin n → α ↦ |orderedUStatistic h z - uStatMean F h|) 2 πn :=
    (hU2.sub (memLp_const _)).abs
  have hvar_U : ∫ z, |orderedUStatistic h z - uStatMean F h| ^ 2 ∂πn ≤ 16 * M ^ 2 / (n : ℝ) := by
    simp_rw [sq_abs]
    have hU_mean : ∫ z, orderedUStatistic h z ∂πn = uStatMean F h := by
      simpa [uStatMean_def] using integral_orderedUStatistic_pi
        ⟨⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩⟩ F (hh2.integrable one_le_two)
    have hvar_eq : ∫ z, (orderedUStatistic h z - uStatMean F h) ^ 2 ∂πn =
        Var[orderedUStatistic h; πn] := by rw [variance_eq_integral hU2.aemeasurable, hU_mean]
    have hpyth := integral_sub_uStatHajekProj_sq_eq_variance_sub F (by omega : 2 ≤ n) hh_sym hh2
    change ∫ z, (orderedUStatistic h z - uStatMean F h - uStatHajekProj F h z) ^ 2 ∂πn =
      Var[orderedUStatistic h; πn] - Var[uStatHajekProj (n := n) F h; πn] at hpyth
    have hrem : ∫ z, (orderedUStatistic h z - uStatMean F h - uStatHajekProj F h z) ^ 2 ∂πn ≤
        8 * M ^ 2 / (n : ℝ) := by
      have hn1 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
        have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      refine (integral_sub_uStatHajekProj_sq_le F (by omega) (by omega) hh_sym hh2).trans ?_
      calc (((1 : ℕ) : ℝ) + 1) ^ 4 * Var[h; Measure.pi fun _ : Fin 2 ↦ F] /
            ((n : ℝ) * ((n : ℝ) - 1))
          ≤ (16 * M ^ 2) / ((n : ℝ) * 2) :=
            div_le_div₀ (by positivity) (by norm_num; nlinarith) (by positivity)
              (mul_le_mul_of_nonneg_left hn1 hn_pos.le)
        _ = 8 * M ^ 2 / (n : ℝ) := by ring
    have hH : Var[uStatHajekProj (n := n) F h; πn] ≤ 4 * M ^ 2 / (n : ℝ) := by
      rw [variance_uStatHajekProj_pi F (by omega : 1 ≤ n) hh2]
      exact div_le_div_of_nonneg_right (by norm_num; nlinarith [variance_uStatProj1_le F hh2])
        hn_pos.le
    rw [hvar_eq]
    have hnn : 0 ≤ M ^ 2 / (n : ℝ) := by positivity
    linarith [show 8 * M ^ 2 / (n : ℝ) = 8 * (M ^ 2 / (n : ℝ)) by ring,
      show 4 * M ^ 2 / (n : ℝ) = 4 * (M ^ 2 / (n : ℝ)) by ring,
      show 16 * M ^ 2 / (n : ℝ) = 16 * (M ^ 2 / (n : ℝ)) by ring]
  have hL1_U : ∫ z, |orderedUStatistic h z - uStatMean F h| ∂πn ≤ (4 * M) / √(n : ℝ) := by
    refine (MeasureTheory.integral_le_sqrt_integral_sq hU_sub).trans
      ((Real.sqrt_le_sqrt hvar_U).trans_eq ?_)
    rw [Real.sqrt_div (by positivity), show 16 * M ^ 2 = (4 * M) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hpt (z : Fin n → α) : |empVFunctional 2 n k z - uStatMean F h| ≤
      |orderedUStatistic h z - uStatMean F h| + (8 * M) / (n : ℝ) := by
    have hcoupl := abs_empVFunctional_sub_orderedUStatistic_symmetrizeKernel_le (r := 1)
      (by omega : 1 + 1 ≤ n) hk_bd z
    rw [show (2 * M * (((1 : ℕ) : ℝ) + 1) ^ 2) / (n : ℝ) = (8 * M) / (n : ℝ) by norm_num; ring]
      at hcoupl
    exact (abs_sub_le _ (orderedUStatistic h z) _).trans (by linarith)
  have hV_int : Integrable (fun z : Fin n → α ↦ |empVFunctional 2 n k z - uStatMean F h|) πn := by
    have hm_V : Measurable fun z : Fin n → α ↦ empVFunctional 2 n k z := by
      simp_rw [empVFunctional_def]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun ι _ ↦
        hk_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ι i)))
    refine Integrable.of_bound
      (continuous_abs.measurable.comp (hm_V.sub measurable_const)).aestronglyMeasurable (2 * M)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have hv_bd : |empVFunctional 2 n k z| ≤ M := by
      rw [← hemp_eq z, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hsum : |∑ i : Fin n, ∑ j : Fin n, g (z i, z j)| ≤ (n : ℝ) ^ 2 * M :=
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ hg_bd _))).trans_eq
          (by simp; ring)
      exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])
    have hm_bd : |uStatMean F h| ≤ M := by
      simpa only [uStatMean_def, Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin 2 ↦ F) (f := h) (C := M)
          (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hh_bd u)
    exact (abs_sub _ _).trans (by linarith)
  simp_rw [hemp_eq, hmean_eq]
  calc ∫ z, |empVFunctional 2 n k z - uStatMean F h| ∂πn
      ≤ ∫ z, (|orderedUStatistic h z - uStatMean F h| + (8 * M) / (n : ℝ)) ∂πn :=
        integral_mono hV_int ((hU_sub.integrable one_le_two).add (integrable_const _)) hpt
    _ = (∫ z, |orderedUStatistic h z - uStatMean F h| ∂πn) + (8 * M) / (n : ℝ) := by
        rw [integral_add (hU_sub.integrable one_le_two) (integrable_const _),
          integral_const, probReal_univ, one_smul]
    _ ≤ (4 * M) / √(n : ℝ) + (8 * M) / (n : ℝ) := add_le_add hL1_U le_rfl

private lemma integrable_avg_abs_pi (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F] {n : ℕ}
    (hn : 0 < n) (f : Fin n → Fin n → (Fin n → ℝ × ℝ) → ℝ) (hfm : ∀ i j, Measurable (f i j))
    (hfb : ∀ i j z, |f i j z| ≤ 2) :
    Integrable (fun z : Fin n → ℝ × ℝ ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, |f i j z|)
      (Measure.pi fun _ : Fin n ↦ F) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Integrable.of_bound (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ continuous_abs.measurable.comp
      (hfm i j))).aestronglyMeasurable 2 (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
  have hs : ∑ i : Fin n, ∑ j : Fin n, |f i j z| ≤ (n : ℝ) ^ 2 * 2 :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hfb i j z).trans_eq (by simp; ring)
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])

/-- Integrability of `|trimmedEmpBallCodiffSq t (z ·).1 (z ·).2 - c|` under `F^{\otimes n}` for
`|c| ≤ 2`. -/
theorem integrable_abs_trimmedEmpBallCodiffSq_sub_const (F : Measure (ℝ × ℝ))
    [IsProbabilityMeasure F] (t c : ℝ) (hc : |c| ≤ 2) (n : ℕ) :
    Integrable (fun z : Fin n → ℝ × ℝ ↦
        |trimmedEmpBallCodiffSq t (fun k ↦ (z k).1) (fun k ↦ (z k).2) - c|)
      (Measure.pi fun _ : Fin n ↦ F) :=
  Integrable.of_bound (continuous_abs.measurable.comp
    ((measurable_trimmedEmpBallCodiffSq_pi t n).sub measurable_const)).aestronglyMeasurable 4
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by
        linarith [abs_trimmedEmpBallCodiffSq_le_two t (fun k ↦ (z k).1) (fun k ↦ (z k).2), hc]))

private lemma abs_trimmedEmp_sub_trimmedPop_ptwise (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ × ℝ) :
    |trimmedEmpBallCodiffSq t (fun k ↦ (z k).1) (fun k ↦ (z k).2) - trimmedBallCodiffSq t F| ≤
      (4 + t⁻¹ ^ 2 + 2 * t⁻¹ ^ 3) * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          |empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j - piBall F (z i) (z j)|) +
        4 * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          |empDeltaX (fun k ↦ (z k).1) i j - piBallX F (z i).1 (z j).1|) +
        4 * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          |empDeltaY (fun k ↦ (z k).2) i j - piBallY F (z i).2 (z j).2|) +
        t⁻¹ * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          |empC1 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
            ∫ w in prodMetricBall (z i) (z j), Real.cos (w.1 - w.2) ∂F|) +
        t⁻¹ ^ 2 * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          |empC2 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
            ∫ w in prodMetricBall (z i) (z j), Real.cos w.1 ∂F|) +
        t⁻¹ ^ 2 * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          |empC3 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
            ∫ w in prodMetricBall (z i) (z j), Real.cos w.2 ∂F|) +
        |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          ((ballDiscrepancy F (z i) (z j)) ^ 2 * trimmedLocalCodiffWeight t F (z i) (z j)) -
            trimmedBallCodiffSq t F| := by
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    (ballDiscrepancy F p.1 p.2) ^ 2 * trimmedLocalCodiffWeight t F p.1 p.2
  refine (abs_sub_le _ ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, g (z i, z j)) _).trans
    (add_le_add ?_ le_rfl)
  rw [trimmedEmpBallCodiffSq_def, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hdiff_sum : |∑ i : Fin n, ∑ j : Fin n,
        ((empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
          empDeltaX (fun k ↦ (z k).1) i j * empDeltaY (fun k ↦ (z k).2) i j) ^ 2 *
          (empC1 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j /
              max (empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j) t -
            (empC2 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j *
              empC3 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j) /
              (max (empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j) t) ^ 2) - g (z i, z j))| ≤
      ∑ i : Fin n, ∑ j : Fin n,
        ((4 + t⁻¹ ^ 2 + 2 * t⁻¹ ^ 3) *
            |empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j - piBall F (z i) (z j)| +
          4 * |empDeltaX (fun k ↦ (z k).1) i j - piBallX F (z i).1 (z j).1| +
          4 * |empDeltaY (fun k ↦ (z k).2) i j - piBallY F (z i).2 (z j).2| +
          t⁻¹ * |empC1 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
            ∫ w in prodMetricBall (z i) (z j), Real.cos (w.1 - w.2) ∂F| +
          t⁻¹ ^ 2 * |empC2 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
            ∫ w in prodMetricBall (z i) (z j), Real.cos w.1 ∂F| +
          t⁻¹ ^ 2 * |empC3 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
            ∫ w in prodMetricBall (z i) (z j), Real.cos w.2 ∂F|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    dsimp only [g]
    rw [ballDiscrepancy_def, ← piBall_def, ← piBallX_def, ← piBallY_def,
      trimmedLocalCodiffWeight_of_pos ht, piBall_def]
    exact abs_trimmedTerm_sub_le ht
      (empDeltaXY_mem_Icc hn _ _ i j) ⟨piBall_nonneg _ _ _, piBall_le_one _ _ _⟩
      (empDeltaX_mem_Icc hn _ i j) ⟨piBallX_nonneg _ _ _, piBallX_le_one _ _ _⟩
      (empDeltaY_mem_Icc hn _ i j) ⟨piBallY_nonneg _ _ _, piBallY_le_one _ _ _⟩
      (abs_empC1_le_empDeltaXY _ _ i j) (abs_empC2_le_empDeltaXY _ _ i j)
      (abs_empC3_le_empDeltaXY _ _ i j)
      (abs_setIntegral_le_measureReal F _ _ fun _ ↦ Real.abs_cos_le_one _)
      (abs_setIntegral_le_measureReal F _ _ fun _ ↦ Real.abs_cos_le_one _)
      (abs_setIntegral_le_measureReal F _ _ fun _ ↦ Real.abs_cos_le_one _)
  simp_rw [← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left hdiff_sum (sq_nonneg _)).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma integral_lincomb7_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g1 g2 g3 g4 g5 g6 g7 : α → ℝ) {c1 c2 c3 c4 c5 c6 b1 b2 b3 b4 b5 b6 b7 : ℝ}
    (hf : Integrable f μ) (h1 : Integrable g1 μ) (h2 : Integrable g2 μ) (h3 : Integrable g3 μ)
    (h4 : Integrable g4 μ) (h5 : Integrable g5 μ) (h6 : Integrable g6 μ) (h7 : Integrable g7 μ)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5) (hc6 : 0 ≤ c6)
    (hpt : ∀ x, f x ≤ c1 * g1 x + c2 * g2 x + c3 * g3 x + c4 * g4 x + c5 * g5 x + c6 * g6 x + g7 x)
    (hb1 : ∫ x, g1 x ∂μ ≤ b1) (hb2 : ∫ x, g2 x ∂μ ≤ b2) (hb3 : ∫ x, g3 x ∂μ ≤ b3)
    (hb4 : ∫ x, g4 x ∂μ ≤ b4) (hb5 : ∫ x, g5 x ∂μ ≤ b5) (hb6 : ∫ x, g6 x ∂μ ≤ b6)
    (hb7 : ∫ x, g7 x ∂μ ≤ b7) :
    ∫ x, f x ∂μ ≤ c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 + c6 * b6 + b7 := by
  have s1 : Integrable (fun x ↦ c1 * g1 x) μ := h1.const_mul c1
  have s2 : Integrable (fun x ↦ c1 * g1 x + c2 * g2 x) μ := s1.add (h2.const_mul c2)
  have s3 : Integrable (fun x ↦ c1 * g1 x + c2 * g2 x + c3 * g3 x) μ := s2.add (h3.const_mul c3)
  have s4 : Integrable (fun x ↦ c1 * g1 x + c2 * g2 x + c3 * g3 x + c4 * g4 x) μ :=
    s3.add (h4.const_mul c4)
  have s5 : Integrable (fun x ↦ c1 * g1 x + c2 * g2 x + c3 * g3 x + c4 * g4 x + c5 * g5 x) μ :=
    s4.add (h5.const_mul c5)
  have s6 : Integrable (fun x ↦
      c1 * g1 x + c2 * g2 x + c3 * g3 x + c4 * g4 x + c5 * g5 x + c6 * g6 x) μ :=
    s5.add (h6.const_mul c6)
  have s7 : Integrable (fun x ↦
      c1 * g1 x + c2 * g2 x + c3 * g3 x + c4 * g4 x + c5 * g5 x + c6 * g6 x + g7 x) μ :=
    s6.add h7
  have hm := integral_mono hf s7 hpt
  rw [integral_add s6 h7, integral_add s5 (h6.const_mul c6), integral_add s4 (h5.const_mul c5),
    integral_add s3 (h4.const_mul c4), integral_add s2 (h3.const_mul c3),
    integral_add s1 (h2.const_mul c2)] at hm
  simp only [integral_const_mul] at hm
  exact hm.trans (by gcongr)

private lemma integrable_avg_cos_diff (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F] {n : ℕ}
    (hn : 0 < n) {φ : ℝ × ℝ → ℝ} (hφm : Measurable φ) (hφb : ∀ w, |φ w| ≤ 1)
    {empC : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (hemp : ∀ x y i j, empC x y i j = (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * φ (x k, y k))
    (hemp_b : ∀ x y i j, |empC x y i j| ≤ 1) :
    Integrable (fun z : Fin n → ℝ × ℝ ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      |empC (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
        ∫ w in prodMetricBall (z i) (z j), φ w ∂F|) (Measure.pi fun _ : Fin n ↦ F) :=
  integrable_avg_abs_pi F hn
    (fun i j z ↦ empC (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
      ∫ w in prodMetricBall (z i) (z j), φ w ∂F)
    (fun i j ↦ by
      have hm1 : Measurable fun z : Fin n → ℝ × ℝ ↦
          empC (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j := by
        simp_rw [hemp]; exact measurable_empC_pi n i j hφm
      have hm2 : Measurable ((fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          ∫ w in prodMetricBall p.1 p.2, φ w ∂F) ∘ fun z : Fin n → ℝ × ℝ ↦ (z i, z j)) :=
        (measurable_setIntegral_prodBall F hφm).comp
          ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
      exact hm1.sub hm2)
    fun i j z ↦ (abs_sub _ _).trans (by
      linarith [hemp_b (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j,
        (abs_setIntegral_le_measureReal F (prodMetricBall (z i) (z j)) φ hφb).trans
          measureReal_le_one])

private lemma integrable_Z1_pi (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F] {n : ℕ}
    (hn : 0 < n) :
    Integrable (fun z : Fin n → ℝ × ℝ ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      |empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j - piBall F (z i) (z j)|)
      (Measure.pi fun _ : Fin n ↦ F) :=
  integrable_avg_abs_pi F hn
    (fun i j z ↦ empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j - piBall F (z i) (z j))
    (fun i j ↦ by
      have hm2 : Measurable ((fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ piBall F p.1 p.2) ∘
          fun z : Fin n → ℝ × ℝ ↦ (z i, z j)) :=
        (measurable_piBall F).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
      exact (measurable_empDeltaXY_pi n i j).sub hm2)
    fun i j z ↦ (abs_sub _ _).trans (by
      have h1 := empDeltaXY_mem_Icc hn (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j
      rw [abs_of_nonneg h1.1, abs_of_nonneg (piBall_nonneg _ _ _)]
      linarith [h1.2, piBall_le_one F (z i) (z j)])

private lemma integrable_Z2_pi (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F] {n : ℕ}
    (hn : 0 < n) :
    Integrable (fun z : Fin n → ℝ × ℝ ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      |empDeltaX (fun k ↦ (z k).1) i j - piBallX F (z i).1 (z j).1|)
      (Measure.pi fun _ : Fin n ↦ F) :=
  integrable_avg_abs_pi F hn
    (fun i j z ↦ empDeltaX (fun k ↦ (z k).1) i j - piBallX F (z i).1 (z j).1)
    (fun i j ↦ by
      have hm1 : Measurable fun z : Fin n → ℝ × ℝ ↦ empDeltaX (fun k ↦ (z k).1) i j := by
        simp_rw [empDeltaX_def, deltaX_def]
        exact measurable_empDeltaCoord_pi n i j measurable_fst
      have hm2 : Measurable ((fun p : ℝ × ℝ ↦ piBallX F p.1 p.2) ∘
          fun z : Fin n → ℝ × ℝ ↦ ((z i).1, (z j).1)) :=
        (measurable_piBallX F).comp ((measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_fst.comp (measurable_pi_apply j)))
      exact hm1.sub hm2)
    fun i j z ↦ (abs_sub _ _).trans (by
      have h1 := empDeltaX_mem_Icc hn (fun k ↦ (z k).1) i j
      rw [abs_of_nonneg h1.1, abs_of_nonneg (piBallX_nonneg _ _ _)]
      linarith [h1.2, piBallX_le_one F (z i).1 (z j).1])

private lemma integrable_Z3_pi (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F] {n : ℕ}
    (hn : 0 < n) :
    Integrable (fun z : Fin n → ℝ × ℝ ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      |empDeltaY (fun k ↦ (z k).2) i j - piBallY F (z i).2 (z j).2|)
      (Measure.pi fun _ : Fin n ↦ F) :=
  integrable_avg_abs_pi F hn
    (fun i j z ↦ empDeltaY (fun k ↦ (z k).2) i j - piBallY F (z i).2 (z j).2)
    (fun i j ↦ by
      have hm1 : Measurable fun z : Fin n → ℝ × ℝ ↦ empDeltaY (fun k ↦ (z k).2) i j := by
        simp_rw [empDeltaY_def, deltaY_def]
        exact measurable_empDeltaCoord_pi n i j measurable_snd
      have hm2 : Measurable ((fun p : ℝ × ℝ ↦ piBallY F p.1 p.2) ∘
          fun z : Fin n → ℝ × ℝ ↦ ((z i).2, (z j).2)) :=
        (measurable_piBallY F).comp ((measurable_snd.comp (measurable_pi_apply i)).prodMk
          (measurable_snd.comp (measurable_pi_apply j)))
      exact hm1.sub hm2)
    fun i j z ↦ (abs_sub _ _).trans (by
      have h1 := empDeltaY_mem_Icc hn (fun k ↦ (z k).2) i j
      rw [abs_of_nonneg h1.1, abs_of_nonneg (piBallY_nonneg _ _ _)]
      linarith [h1.2, piBallY_le_one F (z i).2 (z j).2])

private lemma integrable_empV2_sub_const_pi {α : Type*} [MeasurableSpace α]
    (F : Measure α) [IsProbabilityMeasure F] {n : ℕ} (hn : 0 < n)
    {g : α × α → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ p, |g p| ≤ 2)
    (c : ℝ) (hc : |c| ≤ 2) :
    Integrable (fun z : Fin n → α ↦
      |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, g (z i, z j) - c|)
      (Measure.pi fun _ : Fin n ↦ F) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_g (i j : Fin n) : Measurable fun z : Fin n → α ↦ g (z i, z j) :=
    hg_meas.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  exact Integrable.of_bound (continuous_abs.measurable.comp ((measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      hm_g i j)).sub measurable_const)).aestronglyMeasurable 4 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      have havg : |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, g (z i, z j)| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hs : |∑ i : Fin n, ∑ j : Fin n, g (z i, z j)| ≤ (n : ℝ) ^ 2 * 2 :=
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              hg_bd _))).trans_eq (by simp; ring)
        exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])
      exact (abs_sub _ _).trans (by linarith))

/-- Quantitative $L^1$ concentration bound for the trimmed empirical Ball-codifference estimator
around its trimmed population target `trimmedBallCodiffSq t F` under $F^{\otimes n}$ for `0 < t`
and `3 ≤ n`. -/
theorem integral_abs_trimmedEmpBallCodiffSq_sub_trimmedBallCodiffSq_le
    (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F] {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 3 ≤ n) :
    ∫ z : Fin n → ℝ × ℝ,
        |trimmedEmpBallCodiffSq t (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
          trimmedBallCodiffSq t F| ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      (6 + t⁻¹ + (5 / 2) * t⁻¹ ^ 2 + t⁻¹ ^ 3) / √((n - 2 : ℕ) : ℝ) +
        (24 + 4 * t⁻¹ + 10 * t⁻¹ ^ 2 + 4 * t⁻¹ ^ 3) / (n : ℝ) +
        8 / √(n : ℝ) + 16 / (n : ℝ) := by
  have hn0 : 0 < n := by omega
  have hW_indep : iIndepFun (fun (k : Fin n) (z : Fin n → ℝ × ℝ) ↦ ((z k).1, (z k).2))
      (Measure.pi fun _ : Fin n ↦ F) :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ F) (X := fun _ w ↦ w) fun _ ↦ aemeasurable_id
  have hW_law (k : Fin n) : HasLaw (fun z : Fin n → ℝ × ℝ ↦ ((z k).1, (z k).2)) F
      (Measure.pi fun _ : Fin n ↦ F) :=
    ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval (fun _ : Fin n ↦ F) k).map_eq⟩
  have hXm (k : Fin n) : Measurable fun z : Fin n → ℝ × ℝ ↦ (z k).1 :=
    measurable_fst.comp (measurable_pi_apply k)
  have hYm (k : Fin n) : Measurable fun z : Fin n → ℝ × ℝ ↦ (z k).2 :=
    measurable_snd.comp (measurable_pi_apply k)
  have hX_law (k : Fin n) : HasLaw (fun z : Fin n → ℝ × ℝ ↦ (z k).1) F.fst
      (Measure.pi fun _ : Fin n ↦ F) :=
    ⟨(hXm k).aemeasurable, by
      change Measure.map (Prod.fst ∘ fun z : Fin n → ℝ × ℝ ↦ z k) _ = F.fst
      rw [← Measure.map_map measurable_fst (measurable_pi_apply k),
        (measurePreserving_eval (fun _ : Fin n ↦ F) k).map_eq, Measure.fst]⟩
  have hY_law (k : Fin n) : HasLaw (fun z : Fin n → ℝ × ℝ ↦ (z k).2) F.snd
      (Measure.pi fun _ : Fin n ↦ F) :=
    ⟨(hYm k).aemeasurable, by
      change Measure.map (Prod.snd ∘ fun z : Fin n → ℝ × ℝ ↦ z k) _ = F.snd
      rw [← Measure.map_map measurable_snd (measurable_pi_apply k),
        (measurePreserving_eval (fun _ : Fin n ↦ F) k).map_eq, Measure.snd]⟩
  have hg_meas : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (ballDiscrepancy F p.1 p.2) ^ 2 * trimmedLocalCodiffWeight t F p.1 p.2 :=
    ((measurable_ballDiscrepancy F).pow_const 2).mul (measurable_trimmedLocalCodiffWeight t F)
  have hB7 : ∫ z : Fin n → ℝ × ℝ, |(n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((ballDiscrepancy F (z i) (z j)) ^ 2 * trimmedLocalCodiffWeight t F (z i) (z j)) -
        trimmedBallCodiffSq t F| ∂(Measure.pi fun _ : Fin n ↦ F) ≤ 8 / √(n : ℝ) + 16 / (n : ℝ) := by
    have hraw := integral_abs_empV2_sub_vFunctional_le F hn hg_meas
      (abs_ballDiscrepancy_sq_mul_trimmedLocalCodiffWeight_le_two t F)
    rw [← trimmedBallCodiffSq_def, show (4 : ℝ) * 2 = 8 by norm_num,
      show (8 : ℝ) * 2 = 16 by norm_num] at hraw
    exact hraw
  have hlin := integral_lincomb7_le _ _ _ _ _ _ _ _
    (integrable_abs_trimmedEmpBallCodiffSq_sub_const F t _ (abs_trimmedBallCodiffSq_le_two t F) n)
    (integrable_Z1_pi F hn0) (integrable_Z2_pi F hn0) (integrable_Z3_pi F hn0)
    (integrable_avg_cos_diff F hn0 (φ := fun w : ℝ × ℝ ↦ Real.cos (w.1 - w.2))
      (Real.continuous_cos.comp (continuous_fst.sub continuous_snd)).measurable
      (fun _ ↦ Real.abs_cos_le_one _) empC1_def abs_empC1_le_one)
    (integrable_avg_cos_diff F hn0 (φ := fun w : ℝ × ℝ ↦ Real.cos w.1)
      (Real.continuous_cos.comp continuous_fst).measurable
      (fun _ ↦ Real.abs_cos_le_one _) empC2_def abs_empC2_le_one)
    (integrable_avg_cos_diff F hn0 (φ := fun w : ℝ × ℝ ↦ Real.cos w.2)
      (Real.continuous_cos.comp continuous_snd).measurable
      (fun _ ↦ Real.abs_cos_le_one _) empC3_def abs_empC3_le_one)
    (integrable_empV2_sub_const_pi F hn0 hg_meas
      (abs_ballDiscrepancy_sq_mul_trimmedLocalCodiffWeight_le_two t F)
      (trimmedBallCodiffSq t F) (abs_trimmedBallCodiffSq_le_two t F))
    (by positivity) (by norm_num) (by norm_num) (by positivity) (by positivity) (by positivity)
    (abs_trimmedEmp_sub_trimmedPop_ptwise F ht hn0)
    (integral_avg_abs_empDeltaXY_sub_piBall_le hn hW_indep hW_law)
    (integral_avg_abs_empDeltaX_sub_piBallX_le hn
      (hW_indep.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst) hX_law)
    (integral_avg_abs_empDeltaY_sub_piBallY_le hn
      (hW_indep.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd) hY_law)
    (integral_avg_abs_empC1_sub_le hn hW_indep hW_law)
    (integral_avg_abs_empC2_sub_le hn hW_indep hW_law)
    (integral_avg_abs_empC3_sub_le hn hW_indep hW_law)
    hB7
  have halg (t0 r u v w : ℝ) :
      (4 + t0 ^ 2 + 2 * t0 ^ 3) * (1 / (2 * r) + 2 / u) + 4 * (1 / (2 * r) + 2 / u) +
        4 * (1 / (2 * r) + 2 / u) + t0 * (1 / r + 4 / u) + t0 ^ 2 * (1 / r + 4 / u) +
        t0 ^ 2 * (1 / r + 4 / u) + (8 / v + 16 / w) =
      (6 + t0 + (5 / 2) * t0 ^ 2 + t0 ^ 3) / r +
        (24 + 4 * t0 + 10 * t0 ^ 2 + 4 * t0 ^ 3) / u + 8 / v + 16 / w := by ring
  exact hlin.trans_eq (halg t⁻¹ √((n - 2 : ℕ) : ℝ) (n : ℝ) √(n : ℝ) (n : ℝ))

/-- Simplified $O(t^{-3} n^{-1/2})$ $L^1$ fluctuation bound for `0 < t ≤ 1` and `4 ≤ n`. -/
theorem integral_abs_trimmedEmpBallCodiffSq_sub_le (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) {n : ℕ} (hn4 : 4 ≤ n) :
    ∫ z : Fin n → ℝ × ℝ,
        |trimmedEmpBallCodiffSq t (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
          trimmedBallCodiffSq t F| ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      100 * (t⁻¹ ^ 3 / √(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1_le_inv : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht_le
  have hinv2_ge : t⁻¹ ≤ t⁻¹ ^ 2 := by nlinarith
  have hinv3_ge2 : t⁻¹ ^ 2 ≤ t⁻¹ ^ 3 := by nlinarith
  have h1_le3 : 1 ≤ t⁻¹ ^ 3 := by linarith
  have hrt_den : 1 / √((n - 2 : ℕ) : ℝ) ≤ 2 / √(n : ℝ) := by
    have hden_pos : 0 < √((n - 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hn2 : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      have h4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    rw [div_le_div_iff₀ hden_pos hsqrt_pos, one_mul]
    calc √(n : ℝ) ≤ √(2 * ((n - 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hn2
      _ = √2 * √((n - 2 : ℕ) : ℝ) := Real.sqrt_mul zero_le_two _
      _ ≤ 2 * √((n - 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩) hden_pos.le
  have hinv_n : 1 / (n : ℝ) ≤ 1 / √(n : ℝ) := by
    rw [div_le_div_iff₀ hn_pos hsqrt_pos, one_mul, one_mul, Real.sqrt_le_iff]
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact ⟨hn_pos.le, by nlinarith⟩
  refine (integral_abs_trimmedEmpBallCodiffSq_sub_trimmedBallCodiffSq_le F ht_pos
    (by omega : 3 ≤ n)).trans ?_
  have hA : (6 + t⁻¹ + (5 / 2) * t⁻¹ ^ 2 + t⁻¹ ^ 3) / √((n - 2 : ℕ) : ℝ) ≤
      (11 * t⁻¹ ^ 3) * (2 / √(n : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul (by linarith) hrt_den (by positivity) (by positivity)
  have hB : (24 + 4 * t⁻¹ + 10 * t⁻¹ ^ 2 + 4 * t⁻¹ ^ 3) / (n : ℝ) ≤
      (42 * t⁻¹ ^ 3) * (1 / √(n : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul (by linarith) hinv_n (by positivity) (by positivity)
  have hC : 8 / √(n : ℝ) ≤ 8 * (t⁻¹ ^ 3 / √(n : ℝ)) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
  have hD : 16 / (n : ℝ) ≤ 16 * (t⁻¹ ^ 3 * (1 / √(n : ℝ))) := by
    rw [show 16 / (n : ℝ) = 16 * (1 * (1 / (n : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1_le3 hinv_n (by positivity) (by positivity))
      (by norm_num)
  have hnn : 0 ≤ t⁻¹ ^ 3 / √(n : ℝ) := by positivity
  linarith [show (11 * t⁻¹ ^ 3) * (2 / √(n : ℝ)) + (42 * t⁻¹ ^ 3) * (1 / √(n : ℝ)) +
    8 * (t⁻¹ ^ 3 / √(n : ℝ)) + 16 * (t⁻¹ ^ 3 * (1 / √(n : ℝ))) = 88 * (t⁻¹ ^ 3 / √(n : ℝ)) by ring]

/-- **Sufficient-rate consistency of trimmed Ball-codifference (product law)**: for any
probability measure `F` on `ℝ × ℝ` and any positive trimming sequence `a n → 0` satisfying
`(a n)⁻¹ ^ 3 / √n → 0`, the trimmed estimator `trimmedEmpBallCodiffSq (a n)` converges in
probability to `ballCodiffSq F` under $F^{\otimes n}$. -/
theorem tendsto_measureReal_trimmedEmpBallCodiffSq_sub_ballCodiffSq_ge
    (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0))
    (ha_rate : Tendsto (fun n : ℕ ↦ (a n)⁻¹ ^ 3 / √(n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ F).real
        {z : Fin n → ℝ × ℝ |
          ε ≤ |trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
            ballCodiffSq F|})
      atTop (𝓝 0) := by
  have hL1_tend : Tendsto (fun n : ℕ ↦ ∫ z : Fin n → ℝ × ℝ,
        |trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
          trimmedBallCodiffSq (a n) F| ∂(Measure.pi fun _ : Fin n ↦ F)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using ha_rate.const_mul (100 : ℝ))
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 4,
      (ha_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le] with n hn4 ha1
    exact integral_abs_trimmedEmpBallCodiffSq_sub_le F (ha_pos n) ha1 hn4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_div] using hL1_tend.div_const (ε / 2))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hbias_ev : ∀ᶠ n : ℕ in atTop, |trimmedBallCodiffSq (a n) F - ballCodiffSq F| < ε / 2 :=
    ((tendsto_trimmedBallCodiffSq_ballCodiffSq F ha_pos ha_zero).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))).mono fun _ h ↦ by
        simpa [Metric.mem_ball, Real.dist_eq] using h
  filter_upwards [hbias_ev] with n hn_bias
  let πn := Measure.pi fun _ : Fin n ↦ F
  let f : (Fin n → ℝ × ℝ) → ℝ := fun z ↦
    |trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) - trimmedBallCodiffSq (a n) F|
  have hsub : {z : Fin n → ℝ × ℝ |
        ε ≤ |trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) -
          ballCodiffSq F|} ⊆ {z : Fin n → ℝ × ℝ | ε / 2 ≤ f z} := fun z hz ↦ by
    have htri := abs_sub_le (trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2))
      (trimmedBallCodiffSq (a n) F) (ballCodiffSq F)
    dsimp only [Set.mem_ofPred_eq, f] at hz ⊢; linarith
  refine (measureReal_mono hsub).trans ?_
  rw [le_div_iff₀' (half_pos hε)]
  simpa [measureReal_def, Measure.real] using
    mul_meas_ge_le_integral_of_nonneg (ae_of_all πn fun _ ↦ abs_nonneg _)
      (integrable_abs_trimmedEmpBallCodiffSq_sub_const F (a n) _
        (abs_trimmedBallCodiffSq_le_two (a n) F) n)
      (ε / 2)

/-- **Sufficient-rate consistency of trimmed Ball-codifference (general sample spaces)**: for any
sequence of i.i.d. samples `(X n, Y n)` with common law `F` on `ℝ × ℝ` and positive trimming
sequence `a n → 0` with `(a n)⁻¹ ^ 3 / √n → 0`, `trimmedEmpBallCodiffSq (a n) (X n) (Y n)`
converges in probability to `ballCodiffSq F`. -/
theorem tendsto_measureReal_trimmedEmpBallCodiffSq_sub_ge_of_iIndepFun
    (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0))
    (ha_rate : Tendsto (fun n : ℕ ↦ (a n)⁻¹ ^ 3 / √(n : ℝ)) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX : ∀ n k, Measurable (X n k)) (hY : ∀ n k, Measurable (Y n k))
    (hW_indep : ∀ n, iIndepFun (fun k ω ↦ (X n k ω, Y n k ω)) (P n))
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (X n k ω, Y n k ω)) F (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω : Ω n |
        ε ≤ |trimmedEmpBallCodiffSq (a n) (fun k ↦ X n k ω) (fun k ↦ Y n k ω) -
          ballCodiffSq F|})
      atTop (𝓝 0) := by
  refine (tendsto_measureReal_trimmedEmpBallCodiffSq_sub_ballCodiffSq_ge F ha_pos ha_zero
    ha_rate hε).congr fun n ↦ ?_
  let W : Ω n → Fin n → ℝ × ℝ := fun ω k ↦ (X n k ω, Y n k ω)
  have hW_meas : Measurable W := measurable_pi_iff.mpr fun k ↦ (hX n k).prodMk (hY n k)
  have hpi_law : HasLaw W (Measure.pi fun _ : Fin n ↦ F) (P n) :=
    (hW_indep n).hasLaw_pi (hW_law n)
  let Ev : Set (Fin n → ℝ × ℝ) := {z |
    ε ≤ |trimmedEmpBallCodiffSq (a n) (fun k ↦ (z k).1) (fun k ↦ (z k).2) - ballCodiffSq F|}
  have hEv_meas : MeasurableSet Ev := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_trimmedEmpBallCodiffSq_pi (a n) n).sub
      measurable_const))
  rw [measureReal_def, measureReal_def, ← hpi_law.map_eq, Measure.map_apply hW_meas hEv_meas]; rfl

end TrimmedBallCodiff

end Papers.arxiv_2607_20821
