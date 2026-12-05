module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Soleymani, Georgios Piliouras,
   "Multiplicative Optimism for Constant Regret in Games", arXiv:2609.21976 (v1),
   https://arxiv.org/abs/2609.21976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21976.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Response Stability, Square-Root Strategy Movement, and Potential-Level RVU Inequality

This module formalizes the normalization compensation estimate, square-root strategy movement
along normalized Lipschitz paths, single-round strategy movement bounds, and the potential-level
Regret Bounded by Variation in Utilities (`RVU`) inequality for **Multiplicatively Optimistic
Regret Matching** (`MORM`) under standard Lean axioms:

- **Asymptotic weight decay and optimistic correction sign**:
  `Papers.arxiv_2609_21976.tendsto_weightFn_atBot`,
  `Papers.arxiv_2609_21976.one_lt_optimisticCorrection_iff`, and
  `Papers.arxiv_2609_21976.optimisticCorrection_lt_one_iff`.
- **Normalization compensation**:
  `Papers.arxiv_2609_21976.sum_gradPotential_ge_one_third_min`,
  `Papers.arxiv_2609_21976.weightLogDeriv_sq_le_min`,
  `Papers.arxiv_2609_21976.deriv_weightFn_div_sq_le_min`,
  `Papers.arxiv_2609_21976.compensation_bound`, and
  `Papers.arxiv_2609_21976.compensation_bound_weightLogDeriv`.
- **Normalized paths and square-root movement**:
  `Papers.arxiv_2609_21976.ae_norm_deriv_sqrtSimplex_sq_eq` and
  `Papers.arxiv_2609_21976.norm_sqrtSimplex_sub_sq_le_integral`.
- **Optimistic-correction and cumulative-input path bounds**:
  `Papers.arxiv_2609_21976.correctionPath`,
  `Papers.arxiv_2609_21976.norm_sqrtSimplex_correctionPath_sub_sq_le`,
  `Papers.arxiv_2609_21976.openLoop_correction_change`,
  `Papers.arxiv_2609_21976.inputPath`,
  `Papers.arxiv_2609_21976.norm_sqrtSimplex_inputPath_sub_sq_le`, and
  `Papers.arxiv_2609_21976.openLoop_input_change`.
- **Strategy movement and potential-level RVU inequality**:
  `Papers.arxiv_2609_21976.mormResponse_movement_bound`,
  `Papers.arxiv_2609_21976.openLoop_movement_bound`, and
  `Papers.arxiv_2609_21976.potential_rvu_inequality`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21976v1`):
- Section 2.2: Remark 2.3 (asymptotic decay of $a_c(z)$ as $z \to -\infty$ and sign of the
  optimistic correction $1 + 4\eta u$).
- Section 4.3: Lemma `\label{lem:movement}`
  (`\eqref{eq:movement}`).
- Section 4.4: Proposition `\label{prop:rvu}`.
- Appendix C.1–C.5: Lemma `\label{lem:compensation}`
  (`\eqref{eq:mass-lower}`, `\eqref{eq:sensitivity}`, `\eqref{eq:compensation}`), Lemma
  `\label{lem:normalized-path}` (`\eqref{eq:normalized-speed}`, `\eqref{eq:path-integral}`),
  Lemma `\label{lem:correction-change}` (`\eqref{eq:correction-movement}`), Lemma
  `\label{lem:input-change}` (`\eqref{eq:score-movement}`), and Section C.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21976

open Finset Real MeasureTheory
open scoped NNReal

/-! ### Asymptotic Decay of Power Weights and Optimistic Factor Properties -/

section WeightAndCorrectionRemarks

/-- As $z \to -\infty$, the asymmetric power weight $a_c(z) = (1 - z / c)^{-c}$ decays to $0$
whenever $c > 0$. -/
theorem tendsto_weightFn_atBot {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (weightFn c) Filter.atBot (nhds 0) := by
  have h1 : Filter.Tendsto (fun z : ℝ ↦ (-z) / c) Filter.atBot Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.atTop_div_const hc
  have h2 : Filter.Tendsto (fun z : ℝ ↦ 1 + (-z) / c) Filter.atBot Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 h1
  have h3 : Filter.Tendsto (fun z : ℝ ↦ (1 + (-z) / c) ^ (-c)) Filter.atBot (nhds 0) :=
    (tendsto_rpow_neg_atTop hc).comp h2
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with z hz
  rw [weightFn_of_nonpos hz, show 1 + (-z) / c = 1 - z / c by ring]

/-- The optimistic correction factor $1 + 4\eta u$ exceeds $1$ if and only if $u > 0$,
for $\eta > 0$. -/
theorem one_lt_optimisticCorrection_iff {η u : ℝ} (hη : 0 < η) :
    1 < 1 + 4 * η * u ↔ 0 < u := by
  constructor <;> intro h <;> nlinarith

/-- The optimistic correction factor $1 + 4\eta u$ is strictly below $1$ if and only if $u < 0$,
for $\eta > 0$. -/
theorem optimisticCorrection_lt_one_iff {η u : ℝ} (hη : 0 < η) :
    1 + 4 * η * u < 1 ↔ u < 0 := by
  constructor <;> intro h <;> nlinarith

end WeightAndCorrectionRemarks

/-! ### Compensation for Normalization -/

section Compensation

/-- Lower bound on total derivative mass:
$\sum_a \partial_a \Psi(\vec{U}) \ge \frac{1}{3} \min\{(\Psi(\vec{U}) / c)^2, 1\}$ for
$c = 2 + \log d$, $d \ge 2$, and $1 \le |\mathcal{A}| \le d$. -/
theorem sum_gradPotential_ge_one_third_min {d : ℕ} (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d) (U : A → ℝ) :
    let c := mormScale d
    (1 / 3 : ℝ) * min ((potential c U / c) ^ 2) 1 ≤ ∑ a, gradPotential c U a := by
  intro c
  have hc2 : 2 < c := two_lt_mormScale hd
  have hc1 : 1 < c := by linarith
  have hc_pos : 0 < c := by linarith
  have hc1_pos : 0 < c - 1 := by linarith
  let Ψc : ℝ := potential c U / c
  have hΨc_pos : 0 < Ψc := div_pos (potential_pos hc1 U) hc_pos
  let f : A → ℝ := fun a ↦ scalarPotential (U a / c)
  have hf_pos : ∀ a, 0 < f a := fun a ↦ scalarPotential_pos _
  have hf_le : ∀ a, f a ≤ Ψc := fun a ↦ scalarPotential_le_potential_div hc1 U a
  have hmin_coord : ∀ a : A,
      f a ^ 2 * min 1 ((Ψc ^ 2)⁻¹) ≤ min (f a ^ 2) 1 := by
    intro a
    rcases le_or_gt Ψc 1 with hΨ1 | hΨ1
    · have hfa1 : f a ≤ 1 := (hf_le a).trans hΨ1
      have hfa_sq : f a ^ 2 ≤ 1 := by nlinarith [hf_pos a]
      have hΨ_sq : Ψc ^ 2 ≤ 1 := by nlinarith
      have hinv : 1 ≤ (Ψc ^ 2)⁻¹ :=
        (one_le_inv₀ (sq_pos_of_pos hΨc_pos)).mpr hΨ_sq
      rw [min_eq_left hinv, min_eq_left hfa_sq, mul_one]
    · have hΨ_sq : 1 ≤ Ψc ^ 2 := by nlinarith
      have hinv : (Ψc ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΨ_sq
      rw [min_eq_right hinv]
      refine le_min (mul_le_of_le_one_right (sq_nonneg _) hinv) ?_
      have hle_sq : f a ^ 2 ≤ Ψc ^ 2 := by nlinarith [hf_pos a, hf_le a]
      calc
        f a ^ 2 * (Ψc ^ 2)⁻¹ ≤ Ψc ^ 2 * (Ψc ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hle_sq (inv_nonneg.mpr (sq_nonneg _))
        _ = 1 := mul_inv_cancel₀ (sq_pos_of_pos hΨc_pos).ne'
  have hsum_gp :
      Ψc ^ (2 - c) * min 1 ((Ψc ^ 2)⁻¹) * (∑ a, f a ^ c) ≤ ∑ a, gradPotential c U a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [gradPotential_def, show potential c U / c = Ψc from rfl,
      ← scalarPotential_rpow_mul_deriv hc_pos (U a), scalarPotentialDeriv_eq_min,
      show scalarPotential (U a / c) = f a from rfl]
    have hpow : f a ^ (c - 2) * f a ^ 2 = f a ^ c := by
      rw [show f a ^ (2 : ℕ) = f a ^ (2 : ℝ) by norm_cast, ← Real.rpow_add (hf_pos a),
        show c - 2 + 2 = c by ring]
    calc
      Ψc ^ (2 - c) * min 1 ((Ψc ^ 2)⁻¹) * f a ^ c
        = Ψc ^ (2 - c) * (f a ^ (c - 2) * (f a ^ 2 * min 1 ((Ψc ^ 2)⁻¹))) := by
            rw [← hpow]; ring
      _ ≤ Ψc ^ (2 - c) * (f a ^ (c - 2) * min (f a ^ 2) 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hmin_coord a) (Real.rpow_nonneg (hf_pos a).le _))
              (Real.rpow_nonneg hΨc_pos.le _)
  let p : ℝ := c / (c - 1)
  let q : ℝ := c
  have hp : 1 < p := by
    dsimp [p]
    rw [one_lt_div hc1_pos]
    linarith
  have hpq : Real.HolderConjugate p q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [p, q]
    field_simp [hc_pos.ne', hc1_pos.ne']
    ring
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ (fun a ↦ f a ^ (c - 1)) (fun _ ↦ (1 : ℝ)) hpq
  have hΨ_pow : Ψc ^ (c - 1) = ∑ a, f a ^ (c - 1) := by
    dsimp [Ψc, f]
    rw [potential_def, mul_div_cancel_left₀ _ hc_pos.ne',
      ← Real.rpow_mul (Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (scalarPotential_pos _).le _),
      one_div_mul_cancel hc1_pos.ne', Real.rpow_one]
  have hholder_simp :
      Ψc ^ (c - 1) ≤ (∑ a, f a ^ c) ^ (1 / p) * (Fintype.card A : ℝ) ^ (1 / c) := by
    have hlhs : ∑ a, f a ^ (c - 1) * 1 = Ψc ^ (c - 1) := by simp [hΨ_pow]
    have hrhs1 : ∀ a : A, |f a ^ (c - 1)| ^ p = f a ^ c := by
      intro a
      rw [abs_of_nonneg (Real.rpow_nonneg (hf_pos a).le _), ← Real.rpow_mul (hf_pos a).le]
      congr 1
      dsimp [p]
      field_simp [hc1_pos.ne']
    rw [hlhs] at hholder
    simpa [hrhs1, q] using hholder
  have hp_pos : 0 < p := by linarith
  have hrpow_p := Real.rpow_le_rpow (Real.rpow_nonneg hΨc_pos.le _) hholder_simp hp_pos.le
  have hsum_fc_nn : 0 ≤ ∑ a, f a ^ c :=
    Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (hf_pos a).le _
  have hfc_lower : (1 / 3 : ℝ) * Ψc ^ c ≤ ∑ a, f a ^ c := by
    have hlhs : (Ψc ^ (c - 1)) ^ p = Ψc ^ c := by
      rw [← Real.rpow_mul hΨc_pos.le]
      congr 1
      dsimp [p]
      field_simp [hc1_pos.ne']
    have hrhs :
        ((∑ a, f a ^ c) ^ (1 / p) * (Fintype.card A : ℝ) ^ (1 / c)) ^ p =
          (∑ a, f a ^ c) * (Fintype.card A : ℝ) ^ (1 / (c - 1)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hsum_fc_nn _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_mul hsum_fc_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2
      dsimp [p]
      field_simp [hc_pos.ne', hc1_pos.ne']
    rw [hlhs, hrhs] at hrpow_p
    have hcard3 : (Fintype.card A : ℝ) ^ (1 / (c - 1)) ≤ 3 :=
      (card_rpow_inv_mormScale_lt_three hd Fintype.card_pos hcard).le
    have hle3 : (∑ a, f a ^ c) * (Fintype.card A : ℝ) ^ (1 / (c - 1)) ≤ 3 * ∑ a, f a ^ c := by
      nlinarith
    linarith
  have hmin_id : Ψc ^ (2 - c) * min 1 ((Ψc ^ 2)⁻¹) * Ψc ^ c = min (Ψc ^ 2) 1 := by
    have hpow_c : Ψc ^ (2 - c) * Ψc ^ c = Ψc ^ 2 := by
      rw [← Real.rpow_add hΨc_pos, show 2 - c + c = (2 : ℝ) by ring]
      norm_cast
    calc
      Ψc ^ (2 - c) * min 1 ((Ψc ^ 2)⁻¹) * Ψc ^ c
        = (Ψc ^ (2 - c) * Ψc ^ c) * min 1 ((Ψc ^ 2)⁻¹) := by ring
      _ = Ψc ^ 2 * min 1 ((Ψc ^ 2)⁻¹) := by rw [hpow_c]
      _ = min (Ψc ^ 2) 1 := by
          rcases le_or_gt Ψc 1 with hΨ1 | hΨ1
          · have hΨ_sq : Ψc ^ 2 ≤ 1 := by nlinarith
            have hinv : 1 ≤ (Ψc ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hΨc_pos)).mpr hΨ_sq
            rw [min_eq_left hinv, min_eq_left hΨ_sq, mul_one]
          · have hΨ_sq : 1 ≤ Ψc ^ 2 := by nlinarith
            have hinv : (Ψc ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΨ_sq
            rw [min_eq_right hinv, min_eq_right hΨ_sq,
              mul_inv_cancel₀ (sq_pos_of_pos hΨc_pos).ne']
  have hfac_nn : 0 ≤ Ψc ^ (2 - c) * min 1 ((Ψc ^ 2)⁻¹) :=
    mul_nonneg (Real.rpow_nonneg hΨc_pos.le _)
      (le_min zero_le_one (inv_nonneg.mpr (sq_nonneg _)))
  calc
    (1 / 3 : ℝ) * min (Ψc ^ 2) 1
      = Ψc ^ (2 - c) * min 1 ((Ψc ^ 2)⁻¹) * ((1 / 3 : ℝ) * Ψc ^ c) := by
          rw [← hmin_id]; ring
    _ ≤ Ψc ^ (2 - c) * min 1 ((Ψc ^ 2)⁻¹) * ∑ a, f a ^ c :=
          mul_le_mul_of_nonneg_left hfc_lower hfac_nn
    _ ≤ ∑ a, gradPotential c U a := hsum_gp

/-- Sensitivity bound for `weightLogDeriv`:
$(a_c'(\vec{U}[a]) / a_c(\vec{U}[a]))^2 \le \min\{(\Psi(\vec{U}) / c)^2, 1\}$ for $c \ge 2$ and
all $a \in \mathcal{A}$ (including the left-branch convention at $\vec{U}[a] = 0$). -/
theorem weightLogDeriv_sq_le_min {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A]
    (U : A → ℝ) (a : A) :
    weightLogDeriv c (U a) ^ 2 ≤ min ((potential c U / c) ^ 2) 1 := by
  have hc1 : 1 < c := by linarith
  have hc_pos : 0 < c := by linarith
  obtain ⟨hnn, hle1⟩ := weightLogDeriv_nonneg_le_one hc (U a)
  have hsq1 : weightLogDeriv c (U a) ^ 2 ≤ 1 := by nlinarith
  refine le_min ?_ hsq1
  rcases le_or_gt (U a) 0 with ha | ha
  · have hzc : U a / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hc_pos.le
    have heq : weightLogDeriv c (U a) = scalarPotential (U a / c) := by
      rw [weightLogDeriv_of_nonpos ha, scalarPotential_of_nonpos hzc]
    have hdom := scalarPotential_le_potential_div hc1 U a
    rw [heq]
    nlinarith [scalarPotential_pos (U a / c)]
  · have hzc : 0 < U a / c := div_pos ha hc_pos
    have h1lt : 1 < potential c U / c :=
      (one_lt_scalarPotential_of_pos hzc).trans_le (scalarPotential_le_potential_div hc1 U a)
    nlinarith

/-- Classical derivative sensitivity bound at any nonzero coordinate $\vec{U}[a] \ne 0$:
$(a_c'(\vec{U}[a]) / a_c(\vec{U}[a]))^2 \le \min\{(\Psi(\vec{U}) / c)^2, 1\}$ for $c \ge 2$. -/
theorem deriv_weightFn_div_sq_le_min {c : ℝ} (hc : 2 ≤ c) {A : Type*} [Fintype A]
    (U : A → ℝ) {a : A} (ha : U a ≠ 0) :
    (deriv (weightFn c) (U a) / weightFn c (U a)) ^ 2 ≤ min ((potential c U / c) ^ 2) 1 := by
  have hc_pos : 0 < c := by linarith
  rw [(hasDerivAt_weightFn_of_ne_zero hc_pos ha).deriv,
    mul_div_cancel_left₀ _ (weightFn_pos hc_pos (U a)).ne']
  exact weightLogDeriv_sq_le_min hc U a

/-- Unconditional normalization compensation bound in terms of `weightLogDeriv`:
$(a_c'(\vec{U}[a]) / a_c(\vec{U}[a]))^2 / \sum_b \partial_b \Psi(\vec{U}) \le 3$ for all
$a \in \mathcal{A}$ when $c = 2 + \log d$, $d \ge 2$, and $1 \le |\mathcal{A}| \le d$. -/
theorem compensation_bound_weightLogDeriv {d : ℕ} (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d) (U : A → ℝ) (a : A) :
    weightLogDeriv (mormScale d) (U a) ^ 2 /
      (∑ b, gradPotential (mormScale d) U b) ≤ 3 := by
  let c := mormScale d
  have hc2 : 2 ≤ c := (two_lt_mormScale hd).le
  have hc1 : 1 < c := by linarith
  have hsum_pos : 0 < ∑ b, gradPotential c U b :=
    Finset.sum_pos (fun b _ ↦ gradPotential_pos hc1 U b) Finset.univ_nonempty
  rw [div_le_iff₀ hsum_pos]
  have hnum := weightLogDeriv_sq_le_min hc2 U a
  have hden := sum_gradPotential_ge_one_third_min hd hcard U
  linarith

/-- Classical derivative normalization compensation bound at any nonzero coordinate
$\vec{U}[a] \ne 0$:
$(a_c'(\vec{U}[a]) / a_c(\vec{U}[a]))^2 / \sum_b \partial_b \Psi(\vec{U}) \le 3$. -/
theorem compensation_bound {d : ℕ} (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d) (U : A → ℝ)
    {a : A} (ha : U a ≠ 0) :
    (deriv (weightFn (mormScale d)) (U a) / weightFn (mormScale d) (U a)) ^ 2 /
      (∑ b, gradPotential (mormScale d) U b) ≤ 3 := by
  have hc_pos : 0 < mormScale d := by linarith [two_lt_mormScale hd]
  rw [(hasDerivAt_weightFn_of_ne_zero hc_pos ha).deriv,
    mul_div_cancel_left₀ _ (weightFn_pos hc_pos (U a)).ne']
  exact compensation_bound_weightLogDeriv hd hcard U a

end Compensation

/-! ### Normalized Paths and Square-Root Movement -/

section NormalizedPaths

/-- Helper: a Lipschitz strictly positive probability path on $[0, 1]$ has coordinates uniformly
bounded below by some $\delta > 0$, making $\theta \mapsto \sqrt{\vec{x}(\theta)}$ Lipschitz on
$[0, 1]$. -/
private lemma exists_lipschitzOnWith_sqrtSimplex {A : Type*} [Fintype A]
    {x : ℝ → Convexity.StdSimplex ℝ A} {K : ℝ≥0}
    (hx_lip : LipschitzOnWith K (fun θ ↦ (⇑(x θ).weights : A → ℝ)) (Set.Icc 0 1))
    (hx_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a, 0 < (x θ).weights a) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun θ ↦ sqrtSimplex (x θ)) (Set.Icc 0 1) := by
  have hne : Nonempty A := by
    by_contra h
    have htot := (x 0).total_of_fintype
    simp [not_nonempty_iff.mp h] at htot
  have hmin_coord : ∀ a : A, ∃ δ > 0, ∀ θ ∈ Set.Icc (0 : ℝ) 1, δ ≤ (x θ).weights a := by
    intro a
    have hcont : ContinuousOn (fun θ ↦ (x θ).weights a) (Set.Icc 0 1) :=
      (continuous_apply a).comp_continuousOn hx_lip.continuousOn
    obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont
    exact ⟨(x θ₀).weights a, hx_pos θ₀ hθ₀_mem a, fun θ hθ ↦ hθ₀_min hθ⟩
  choose δa hδa_pos hδa_le using hmin_coord
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δa
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hδa_pos a
  have hδ_le : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a, δ ≤ (x θ).weights a :=
    fun θ hθ a ↦ (Finset.inf'_le δa (Finset.mem_univ a)).trans (hδa_le a θ hθ)
  let C : ℝ := Real.sqrt (Fintype.card A) * (K : ℝ) / (2 * Real.sqrt δ)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨⟨C, hC_nn⟩, LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  rw [dist_eq_norm]
  have hd_nn : 0 ≤ (⟨C, hC_nn⟩ : ℝ≥0) * dist θ₁ θ₂ := by positivity
  have hsq : ‖sqrtSimplex (x θ₁) - sqrtSimplex (x θ₂)‖ ^ 2 ≤ (C * dist θ₁ θ₂) ^ 2 := by
    rw [norm_sqrtSimplex_sub_sq]
    have hcoord : ∀ a : A,
        (Real.sqrt ((x θ₁).weights a) - Real.sqrt ((x θ₂).weights a)) ^ 2 ≤
          ((K : ℝ) / (2 * Real.sqrt δ) * dist θ₁ θ₂) ^ 2 := by
      intro a
      have hw₁ := hδ_le θ₁ hθ₁ a
      have hw₂ := hδ_le θ₂ hθ₂ a
      have hsum_sqrt : 2 * Real.sqrt δ ≤
          Real.sqrt ((x θ₁).weights a) + Real.sqrt ((x θ₂).weights a) := by
        linarith [Real.sqrt_le_sqrt hw₁, Real.sqrt_le_sqrt hw₂]
      have hsum_pos : 0 < Real.sqrt ((x θ₁).weights a) + Real.sqrt ((x θ₂).weights a) := by
        linarith [Real.sqrt_pos.mpr hδ_pos]
      have hdiff_eq :
          Real.sqrt ((x θ₁).weights a) - Real.sqrt ((x θ₂).weights a) =
            ((x θ₁).weights a - (x θ₂).weights a) /
              (Real.sqrt ((x θ₁).weights a) + Real.sqrt ((x θ₂).weights a)) := by
        rw [eq_div_iff hsum_pos.ne']
        nlinarith [Real.sq_sqrt (hδ_pos.le.trans hw₁), Real.sq_sqrt (hδ_pos.le.trans hw₂)]
      have hw_dist : |(x θ₁).weights a - (x θ₂).weights a| ≤ (K : ℝ) * dist θ₁ θ₂ := by
        calc
          |(x θ₁).weights a - (x θ₂).weights a|
            ≤ ‖(⇑(x θ₁).weights : A → ℝ) - (⇑(x θ₂).weights : A → ℝ)‖ := by
                simpa [Real.norm_eq_abs] using
                  norm_le_pi_norm ((⇑(x θ₁).weights : A → ℝ) - (⇑(x θ₂).weights : A → ℝ)) a
          _ = dist (⇑(x θ₁).weights : A → ℝ) (⇑(x θ₂).weights : A → ℝ) := (dist_eq_norm _ _).symm
          _ ≤ (K : ℝ) * dist θ₁ θ₂ := hx_lip.dist_le_mul θ₁ hθ₁ θ₂ hθ₂
      have habs_le :
          |Real.sqrt ((x θ₁).weights a) - Real.sqrt ((x θ₂).weights a)| ≤
            (K : ℝ) / (2 * Real.sqrt δ) * dist θ₁ θ₂ := by
        rw [hdiff_eq, abs_div, abs_of_pos hsum_pos]
        calc
          |(x θ₁).weights a - (x θ₂).weights a| /
              (Real.sqrt ((x θ₁).weights a) + Real.sqrt ((x θ₂).weights a))
            ≤ ((K : ℝ) * dist θ₁ θ₂) / (2 * Real.sqrt δ) :=
              div_le_div₀ (by positivity) hw_dist (by positivity) hsum_sqrt
          _ = (K : ℝ) / (2 * Real.sqrt δ) * dist θ₁ θ₂ := by ring
      nlinarith [sq_abs (Real.sqrt ((x θ₁).weights a) - Real.sqrt ((x θ₂).weights a)),
        abs_nonneg (Real.sqrt ((x θ₁).weights a) - Real.sqrt ((x θ₂).weights a))]
    calc
      ∑ a, (Real.sqrt ((x θ₁).weights a) - Real.sqrt ((x θ₂).weights a)) ^ 2
        ≤ ∑ _a : A, ((K : ℝ) / (2 * Real.sqrt δ) * dist θ₁ θ₂) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ hcoord a
      _ = (Fintype.card A : ℝ) * ((K : ℝ) / (2 * Real.sqrt δ) * dist θ₁ θ₂) ^ 2 := by
          simp
      _ = (C * dist θ₁ θ₂) ^ 2 := by
          dsimp [C]
          simp only [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  have h1 : 0 ≤ ‖sqrtSimplex (x θ₁) - sqrtSimplex (x θ₂)‖ := norm_nonneg _
  have h2 : 0 ≤ C * dist θ₁ θ₂ := mul_nonneg hC_nn dist_nonneg
  change ‖sqrtSimplex (x θ₁) - sqrtSimplex (x θ₂)‖ ≤ C * dist θ₁ θ₂
  nlinarith

/-- Helper: every singleton in `ℝ` has Lebesgue measure zero. -/
private lemma ae_ne_real (r : ℝ) : ∀ᵐ θ : ℝ ∂volume, θ ≠ r := by
  rw [ae_iff]
  simp

/-- Square-root speed identity along a Lipschitz strictly positive probability path on $[0, 1]$:
for almost every $\theta \in [0, 1]$, the squared $\ell_2$ speed
$\|\frac{d}{d\theta} \sqrt{\vec{x}(\theta)}\|_2^2$ equals one quarter of both the second moment
and the variance of $\frac{d}{d\theta} \log \vec{x}(\theta)[a]$ under $\vec{x}(\theta)$. -/
theorem ae_norm_deriv_sqrtSimplex_sq_eq {A : Type*} [Fintype A]
    {x : ℝ → Convexity.StdSimplex ℝ A} {K : ℝ≥0}
    (hx_lip : LipschitzOnWith K (fun θ ↦ (⇑(x θ).weights : A → ℝ)) (Set.Icc 0 1))
    (hx_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a, 0 < (x θ).weights a) :
    ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.Icc (0 : ℝ) 1 →
      ‖deriv (fun t ↦ sqrtSimplex (x t)) θ‖ ^ 2 =
        (1 / 4 : ℝ) * ∑ a, (x θ).weights a *
          (deriv (fun t ↦ Real.log ((x t).weights a)) θ) ^ 2 ∧
      (1 / 4 : ℝ) * ∑ a, (x θ).weights a *
          (deriv (fun t ↦ Real.log ((x t).weights a)) θ) ^ 2 =
        (1 / 4 : ℝ) * ∑ a, (x θ).weights a *
          (deriv (fun t ↦ Real.log ((x t).weights a)) θ -
            ∑ b, (x θ).weights b * deriv (fun t ↦ Real.log ((x t).weights b)) θ) ^ 2 := by
  have hae_diff := hx_lip.ae_differentiableWithinAt_of_mem_pi (μ := volume)
  filter_upwards [hae_diff, ae_ne_real 0, ae_ne_real 1] with θ hdiff hne0 hne1 hθ
  have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hθ.1 hne0.symm, lt_of_le_of_ne hθ.2 hne1⟩
  have hdiff_at : DifferentiableAt ℝ (fun t ↦ (⇑(x t).weights : A → ℝ)) θ :=
    (hdiff hθ).differentiableAt (Icc_mem_nhds hθ_ioo.1 hθ_ioo.2)
  have hda : ∀ a : A, HasDerivAt (fun t ↦ (x t).weights a)
      (deriv (fun t ↦ (x t).weights a) θ) θ :=
    fun a ↦ ((differentiableAt_pi.mp hdiff_at) a).hasDerivAt
  have hlog : ∀ a : A, deriv (fun t ↦ Real.log ((x t).weights a)) θ =
      deriv (fun t ↦ (x t).weights a) θ / (x θ).weights a :=
    fun a ↦ ((hda a).log (hx_pos θ hθ a).ne').deriv
  let L : (A → ℝ) →L[ℝ] EuclideanSpace ℝ A :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A ↦ ℝ)).symm.toContinuousLinearMap
  have hsqrt_pi : HasDerivAt (fun t : ℝ ↦ fun a : A ↦ Real.sqrt ((x t).weights a))
      (fun a ↦ (1 / (2 * Real.sqrt ((x θ).weights a))) *
        deriv (fun t ↦ (x t).weights a) θ) θ :=
    hasDerivAt_pi.mpr fun a ↦ (Real.hasDerivAt_sqrt (hx_pos θ hθ a).ne').comp θ (hda a)
  have hsqrt_lp : HasDerivAt (fun t ↦ sqrtSimplex (x t))
      (L fun a ↦ (1 / (2 * Real.sqrt ((x θ).weights a))) *
        deriv (fun t ↦ (x t).weights a) θ) θ := by
    have hcomp := L.hasFDerivAt.comp_hasDerivAt θ hsqrt_pi
    simpa [Function.comp_def, L, sqrtSimplex_def] using hcomp
  have hspeed :
      ‖deriv (fun t ↦ sqrtSimplex (x t)) θ‖ ^ 2 =
        (1 / 4 : ℝ) * ∑ a, (x θ).weights a *
          (deriv (fun t ↦ Real.log ((x t).weights a)) θ) ^ 2 := by
    rw [hsqrt_lp.deriv, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hw_pos := hx_pos θ hθ a
    have hsqrt_pos := Real.sqrt_pos.mpr hw_pos
    change ‖(1 / (2 * Real.sqrt ((x θ).weights a))) *
        deriv (fun t ↦ (x t).weights a) θ‖ ^ 2 =
      (1 / 4 : ℝ) * ((x θ).weights a * (deriv (fun t ↦ Real.log ((x t).weights a)) θ) ^ 2)
    rw [Real.norm_eq_abs, sq_abs, hlog a]
    field_simp [hw_pos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hw_pos.le]
    ring
  have hsum_deriv_zero : ∑ a, deriv (fun t ↦ (x t).weights a) θ = 0 := by
    have hsum1 : HasDerivAt (fun t ↦ ∑ a, (x t).weights a)
        (∑ a, deriv (fun t ↦ (x t).weights a) θ) θ :=
      HasDerivAt.fun_sum fun a _ ↦ hda a
    have hsum2 : HasDerivAt (fun t ↦ ∑ a, (x t).weights a) 0 θ := by
      simpa only [(x _).total_of_fintype] using hasDerivAt_const θ (1 : ℝ)
    exact hsum1.unique hsum2
  have hmean_zero :
      ∑ b, (x θ).weights b * deriv (fun t ↦ Real.log ((x t).weights b)) θ = 0 := by
    calc
      ∑ b, (x θ).weights b * deriv (fun t ↦ Real.log ((x t).weights b)) θ
        = ∑ b, deriv (fun t ↦ (x t).weights b) θ := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hlog b, mul_div_cancel₀ _ (hx_pos θ hθ b).ne']
      _ = 0 := hsum_deriv_zero
  refine ⟨hspeed, ?_⟩
  simp [hmean_zero]

/-- Helper: square-integrability of `‖deriv (fun t ↦ sqrtSimplex (x t))‖` on `[0, 1]` for a
Lipschitz positive probability path. -/
private lemma intervalIntegrable_norm_deriv_sqrtSimplex_sq {A : Type*} [Fintype A]
    {x : ℝ → Convexity.StdSimplex ℝ A} {K : ℝ≥0}
    (hx_lip : LipschitzOnWith K (fun θ ↦ (⇑(x θ).weights : A → ℝ)) (Set.Icc 0 1))
    (hx_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a, 0 < (x θ).weights a) :
    IntervalIntegrable (fun θ ↦ ‖deriv (fun t ↦ sqrtSimplex (x t)) θ‖ ^ 2) volume 0 1 := by
  let γ : ℝ → EuclideanSpace ℝ A := fun θ ↦ sqrtSimplex (x θ)
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_sqrtSimplex hx_lip hx_pos
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hAC : AbsolutelyContinuousOnInterval γ 0 1 := by
    rw [← huIcc] at hL
    exact hL.absolutelyContinuousOnInterval
  have hint_deriv := hAC.intervalIntegrable_deriv_of_finiteDimensional
  have haesm : AEStronglyMeasurable (fun θ ↦ ‖deriv γ θ‖ ^ 2)
      (volume.restrict (Set.uIoc 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact hint_deriv.1.norm.aestronglyMeasurable.pow 2
  have hae_bound : ∀ᵐ θ : ℝ ∂(volume.restrict (Set.uIoc 0 1)),
      ‖‖deriv γ θ‖ ^ 2‖ ≤ ((L : ℝ) ^ 2) := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_ne_real 1] with θ hne1 hθ
    rw [Set.uIoc_of_le zero_le_one] at hθ
    have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ.1, lt_of_le_of_ne hθ.2 hne1⟩
    have hle : ‖deriv γ θ‖ ≤ L :=
      norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hθ_ioo.1 hθ_ioo.2) hL
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (deriv γ θ)]
  exact (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1)
    (c := (L : ℝ) ^ 2)).mono_fun' haesm hae_bound

/-- Endpoint movement bound along a Lipschitz strictly positive probability path on $[0, 1]$:
$\|\sqrt{\vec{x}(1)} - \sqrt{\vec{x}(0)}\|_2^2 \le
\int_0^1 \|\frac{d}{d\theta} \sqrt{\vec{x}(\theta)}\|_2^2 \, d\theta$. -/
theorem norm_sqrtSimplex_sub_sq_le_integral {A : Type*} [Fintype A]
    {x : ℝ → Convexity.StdSimplex ℝ A} {K : ℝ≥0}
    (hx_lip : LipschitzOnWith K (fun θ ↦ (⇑(x θ).weights : A → ℝ)) (Set.Icc 0 1))
    (hx_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a, 0 < (x θ).weights a) :
    ‖sqrtSimplex (x 1) - sqrtSimplex (x 0)‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..1, ‖deriv (fun t ↦ sqrtSimplex (x t)) θ‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ A := fun θ ↦ sqrtSimplex (x θ)
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_sqrtSimplex hx_lip hx_pos
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hAC : AbsolutelyContinuousOnInterval γ 0 1 := by
    rw [← huIcc] at hL
    exact hL.absolutelyContinuousOnInterval
  have hftc : ∫ θ in (0 : ℝ)..1, deriv γ θ = γ 1 - γ 0 :=
    hAC.integral_deriv_eq_sub_of_finiteDimensional
  have hint_norm : IntervalIntegrable (fun θ ↦ ‖deriv γ θ‖) volume 0 1 :=
    hAC.intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint_sq : IntervalIntegrable (fun θ ↦ ‖deriv γ θ‖ ^ 2) volume 0 1 :=
    intervalIntegrable_norm_deriv_sqrtSimplex_sq hx_lip hx_pos
  let I : ℝ := ∫ θ in (0 : ℝ)..1, ‖deriv γ θ‖
  have hnorm_le_I : ‖γ 1 - γ 0‖ ≤ I := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hsq_le_I : ‖γ 1 - γ 0‖ ^ 2 ≤ I ^ 2 := by
    nlinarith [norm_nonneg (γ 1 - γ 0)]
  have hI_sq_le : I ^ 2 ≤ ∫ θ in (0 : ℝ)..1, ‖deriv γ θ‖ ^ 2 := by
    have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..1, (‖deriv γ θ‖ - I) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun θ _ ↦ sq_nonneg _
    have hexpand : (fun θ : ℝ ↦ (‖deriv γ θ‖ - I) ^ 2) =
        fun θ ↦ ‖deriv γ θ‖ ^ 2 - (2 * I * ‖deriv γ θ‖ - I ^ 2) := by
      ext θ; ring
    have hint_aff : IntervalIntegrable (fun θ ↦ 2 * I * ‖deriv γ θ‖ - I ^ 2) volume 0 1 :=
      (hint_norm.const_mul (2 * I)).sub intervalIntegrable_const
    rw [hexpand, intervalIntegral.integral_sub hint_sq hint_aff,
      intervalIntegral.integral_sub (hint_norm.const_mul (2 * I)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
    change 0 ≤ (∫ θ in (0 : ℝ)..1, ‖deriv γ θ‖ ^ 2) - (2 * I * I - (1 - 0) • I ^ 2) at hnonneg
    simp only [sub_zero, one_smul] at hnonneg
    linarith
  exact hsq_le_I.trans hI_sq_le

/-- Helper for paths of normalized positive weights
$\vec{x}(\theta) = \mathrm{normalize}(q(\theta))$: bounds endpoint square-root movement by
$\frac{1}{4}$ of the integrated second moment of the unnormalized logarithmic derivative
$\ell(\theta)$. -/
private lemma norm_sqrtSimplex_normalizePositiveWeights_sub_sq_le {A : Type*} [Fintype A]
    [Nonempty A] {q : ℝ → A → ℝ} {K : ℝ≥0}
    (hq_lip : LipschitzOnWith K q (Set.Icc 0 1))
    (hq_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a, 0 < q θ a)
    {ℓ : ℝ → A → ℝ}
    (hq_deriv : ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ a, HasDerivAt (fun t ↦ q t a) (q θ a * ℓ θ a) θ)
    {B : ℝ}
    (hB : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      (1 / 4 : ℝ) * (∑ a, (normalizePositiveWeights (q θ)).weights a * (ℓ θ a) ^ 2) ≤ B) :
    ‖sqrtSimplex (normalizePositiveWeights (q 1)) -
        sqrtSimplex (normalizePositiveWeights (q 0))‖ ^ 2 ≤ B := by
  let x : ℝ → Convexity.StdSimplex ℝ A := fun θ ↦ normalizePositiveWeights (q θ)
  let S : ℝ → ℝ := fun θ ↦ ∑ b, q θ b
  have hS_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < S θ :=
    fun θ hθ ↦ Finset.sum_pos (fun b _ ↦ hq_pos θ hθ b) Finset.univ_nonempty
  have hS_cont : ContinuousOn S (Set.Icc 0 1) := by
    dsimp [S]
    classical
    refine Finset.univ.induction_on (by simpa using continuousOn_const) fun b s hb ih ↦ ?_
    simp_rw [Finset.sum_insert hb]
    exact ((continuous_apply b).comp_continuousOn hq_lip.continuousOn).add ih
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hS_cont
  let m : ℝ := S θ₀
  have hm_pos : 0 < m := hS_pos θ₀ hθ₀_mem
  have hm_le : ∀ θ ∈ Set.Icc (0 : ℝ) 1, m ≤ S θ := fun θ hθ ↦ hθ₀_min hθ
  let Kw : ℝ≥0 := ⟨(1 + Fintype.card A) * (K : ℝ) / m, by positivity⟩
  have hx_lip : LipschitzOnWith Kw
      (fun θ ↦ (⇑(x θ).weights : A → ℝ)) (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg Kw.coe_nonneg dist_nonneg)]
    intro a
    rw [Pi.sub_apply, Real.norm_eq_abs,
      weights_normalizePositiveWeights_of_pos (hq_pos θ₁ hθ₁) a,
      weights_normalizePositiveWeights_of_pos (hq_pos θ₂ hθ₂) a]
    have hS₁ := hS_pos θ₁ hθ₁
    have hS₂ := hS_pos θ₂ hθ₂
    have hq₂_le_S₂ : q θ₂ a ≤ S θ₂ :=
      Finset.single_le_sum (fun b _ ↦ (hq_pos θ₂ hθ₂ b).le) (Finset.mem_univ a)
    have hratio₂ : q θ₂ a / S θ₂ ≤ 1 := (div_le_one hS₂).mpr hq₂_le_S₂
    have hdecomp :
        q θ₁ a / S θ₁ - q θ₂ a / S θ₂ =
          (q θ₁ a - q θ₂ a) / S θ₁ + (q θ₂ a / S θ₂) * ((S θ₂ - S θ₁) / S θ₁) := by
      field_simp [hS₁.ne', hS₂.ne']
      ring
    have hqa_diff : ∀ b : A, |q θ₁ b - q θ₂ b| ≤ (K : ℝ) * dist θ₁ θ₂ := by
      intro b
      calc
        |q θ₁ b - q θ₂ b| ≤ ‖q θ₁ - q θ₂‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (q θ₁ - q θ₂) b
        _ = dist (q θ₁) (q θ₂) := (dist_eq_norm _ _).symm
        _ ≤ (K : ℝ) * dist θ₁ θ₂ := hq_lip.dist_le_mul θ₁ hθ₁ θ₂ hθ₂
    have hS_diff : |S θ₂ - S θ₁| ≤ (Fintype.card A : ℝ) * ((K : ℝ) * dist θ₁ θ₂) := by
      calc
        |S θ₂ - S θ₁| = |∑ b, (q θ₂ b - q θ₁ b)| := by
          dsimp [S]; rw [Finset.sum_sub_distrib]
        _ ≤ ∑ b, |q θ₂ b - q θ₁ b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : A, (K : ℝ) * dist θ₁ θ₂ :=
            Finset.sum_le_sum fun b _ ↦ by rw [abs_sub_comm]; exact hqa_diff b
        _ = (Fintype.card A : ℝ) * ((K : ℝ) * dist θ₁ θ₂) := by simp
    rw [hdecomp]
    calc
      |(q θ₁ a - q θ₂ a) / S θ₁ + (q θ₂ a / S θ₂) * ((S θ₂ - S θ₁) / S θ₁)|
        ≤ |(q θ₁ a - q θ₂ a) / S θ₁| + |(q θ₂ a / S θ₂) * ((S θ₂ - S θ₁) / S θ₁)| :=
          abs_add_le _ _
      _ = (|q θ₁ a - q θ₂ a| + (q θ₂ a / S θ₂) * |S θ₂ - S θ₁|) / S θ₁ := by
          rw [abs_div, abs_mul, abs_of_pos (div_pos (hq_pos θ₂ hθ₂ a) hS₂), abs_div,
            abs_of_pos hS₁, add_div, mul_div_assoc]
      _ ≤ ((K : ℝ) * dist θ₁ θ₂ + 1 * ((Fintype.card A : ℝ) * ((K : ℝ) * dist θ₁ θ₂))) / m :=
          div_le_div₀ (by positivity)
            (add_le_add (hqa_diff a)
              (mul_le_mul hratio₂ hS_diff (abs_nonneg _) zero_le_one))
            hm_pos (hm_le θ₁ hθ₁)
      _ = (Kw : ℝ) * dist θ₁ θ₂ := by
          change _ = ((1 + Fintype.card A) * (K : ℝ) / m) * dist θ₁ θ₂
          ring
  have hx_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a, 0 < (x θ).weights a :=
    fun θ hθ a ↦ weights_normalizePositiveWeights_pos (hq_pos θ hθ) a
  have hae_speed := ae_norm_deriv_sqrtSimplex_sq_eq hx_lip hx_pos
  have hae_le_B :
      (fun θ ↦ ‖deriv (fun t ↦ sqrtSimplex (x t)) θ‖ ^ 2) ≤ᵐ[volume.restrict (Set.Icc 0 1)]
        fun _ ↦ B := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_speed, hq_deriv, ae_ne_real 0, ae_ne_real 1] with θ hsp hqd hne0 hne1 hθ_icc
    have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hθ_icc.1 hne0.symm, lt_of_le_of_ne hθ_icc.2 hne1⟩
    have hd_all := hqd hθ_ioo
    have hS_deriv : HasDerivAt S (∑ b, q θ b * ℓ θ b) θ :=
      HasDerivAt.fun_sum fun b _ ↦ hd_all b
    have hlog_x : ∀ a : A,
        deriv (fun t ↦ Real.log ((x t).weights a)) θ =
          ℓ θ a - ∑ b, (x θ).weights b * ℓ θ b := by
      intro a
      have hlog_q : HasDerivAt (fun t ↦ Real.log (q t a)) (ℓ θ a) θ := by
        have h1 := (hd_all a).log (hq_pos θ hθ_icc a).ne'
        rwa [mul_div_cancel_left₀ _ (hq_pos θ hθ_icc a).ne'] at h1
      have hlog_S : HasDerivAt (fun t ↦ Real.log (S t))
          (∑ b, (x θ).weights b * ℓ θ b) θ := by
        have h1 := hS_deriv.log (hS_pos θ hθ_icc).ne'
        have hsum_eq : (∑ b, q θ b * ℓ θ b) / S θ = ∑ b, (x θ).weights b * ℓ θ b := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [show (x θ).weights b = q θ b / S θ from
            weights_normalizePositiveWeights_of_pos (hq_pos θ hθ_icc) b]
          ring
        rwa [hsum_eq] at h1
      have hev : (fun t ↦ Real.log ((x t).weights a)) =ᶠ[nhds θ]
          fun t ↦ Real.log (q t a) - Real.log (S t) := by
        filter_upwards [Icc_mem_nhds hθ_ioo.1 hθ_ioo.2] with t ht
        rw [show (x t).weights a = q t a / S t from
          weights_normalizePositiveWeights_of_pos (hq_pos t ht) a,
          Real.log_div (hq_pos t ht a).ne' (hS_pos t ht).ne']
      exact ((hlog_q.sub hlog_S).congr_of_eventuallyEq hev).deriv
    let μ : ℝ := ∑ b, (x θ).weights b * ℓ θ b
    have hvar_le :
        ∑ a, (x θ).weights a * (ℓ θ a - μ) ^ 2 ≤ ∑ a, (x θ).weights a * (ℓ θ a) ^ 2 := by
      have hexp :
          ∑ a, (x θ).weights a * (ℓ θ a - μ) ^ 2 =
            (∑ a, (x θ).weights a * (ℓ θ a) ^ 2) - μ ^ 2 := by
        calc
          ∑ a, (x θ).weights a * (ℓ θ a - μ) ^ 2
            = (∑ a, (x θ).weights a * (ℓ θ a) ^ 2) -
                2 * μ * (∑ a, (x θ).weights a * ℓ θ a) +
                μ ^ 2 * (∑ a, (x θ).weights a) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              ring
          _ = (∑ a, (x θ).weights a * (ℓ θ a) ^ 2) - μ ^ 2 := by
              rw [(x θ).total_of_fintype]
              change _ - 2 * μ * μ + μ ^ 2 * 1 = _
              ring
      linarith [sq_nonneg μ]
    rw [(hsp hθ_icc).1]
    simp_rw [hlog_x]
    exact (mul_le_mul_of_nonneg_left hvar_le (by norm_num)).trans (hB θ hθ_ioo)
  have hint_sq := intervalIntegrable_norm_deriv_sqrtSimplex_sq hx_lip hx_pos
  calc
    ‖sqrtSimplex (x 1) - sqrtSimplex (x 0)‖ ^ 2
      ≤ ∫ θ in (0 : ℝ)..1, ‖deriv (fun t ↦ sqrtSimplex (x t)) θ‖ ^ 2 :=
        norm_sqrtSimplex_sub_sq_le_integral hx_lip hx_pos
    _ ≤ ∫ _θ in (0 : ℝ)..1, B :=
        intervalIntegral.integral_mono_ae_restrict zero_le_one hint_sq intervalIntegrable_const
          hae_le_B
    _ = B := by simp

end NormalizedPaths

/-! ### Changing the Optimistic Correction -/

section CorrectionChange

/-- Normalized path interpolating the optimistic correction from $\vec{u}_{\mathrm{prev}}$ to
$\vec{u}$ at fixed cumulative utility $\vec{U}$. -/
noncomputable def correctionPath (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U uPrev u : A → ℝ) (θ : ℝ) : Convexity.StdSimplex ℝ A :=
  normalizePositiveWeights
    (fun a ↦ weightFn c (η * U a) * (1 + 4 * η * ((1 - θ) * uPrev a + θ * u a)))

/-- Definitional equation for `correctionPath`. -/
theorem correctionPath_def (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U uPrev u : A → ℝ) (θ : ℝ) :
    correctionPath c η U uPrev u θ =
      normalizePositiveWeights
        (fun a ↦ weightFn c (η * U a) * (1 + 4 * η * ((1 - θ) * uPrev a + θ * u a))) := by
  rfl

/-- Starting point $\vec{x}(0) = \mathrm{mormResponse}\,c\,\eta\,\vec{U}\,\vec{u}_{\mathrm{prev}}$
of `correctionPath`. -/
@[simp]
theorem correctionPath_zero (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U uPrev u : A → ℝ) :
    correctionPath c η U uPrev u 0 = mormResponse c η U uPrev := by
  rw [correctionPath_def, mormResponse_def]
  congr 1 with a
  ring

/-- Endpoint $\vec{x}(1) = \mathrm{mormResponse}\,c\,\eta\,\vec{U}\,\vec{u}$ of
`correctionPath`. -/
@[simp]
theorem correctionPath_one (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U uPrev u : A → ℝ) :
    correctionPath c η U uPrev u 1 = mormResponse c η U u := by
  rw [correctionPath_def, mormResponse_def]
  congr 1 with a
  ring

/-- Squared square-root movement along `correctionPath`:
$\|\sqrt{\vec{x}(1)} - \sqrt{\vec{x}(0)}\|_2^2 \le
8\eta^2 \|\vec{u} - \vec{u}_{\mathrm{prev}}\|_\infty^2$ for $c > 0$, $0 < \eta \le 1 / 16$, and
$\|\vec{u}_{\mathrm{prev}}\|_\infty, \|\vec{u}\|_\infty \le 1$. -/
theorem norm_sqrtSimplex_correctionPath_sub_sq_le {c η : ℝ} (hc : 0 < c)
    (hη0 : 0 < η) (hη16 : η ≤ 1 / 16) {A : Type*} [Fintype A] [Nonempty A]
    (U : A → ℝ) {uPrev u : A → ℝ} (huPrev : ‖uPrev‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ‖sqrtSimplex (correctionPath c η U uPrev u 1) -
        sqrtSimplex (correctionPath c η U uPrev u 0)‖ ^ 2 ≤
      8 * η ^ 2 * ‖u - uPrev‖ ^ 2 := by
  let corr : ℝ → A → ℝ := fun θ a ↦ 1 + 4 * η * ((1 - θ) * uPrev a + θ * u a)
  let q : ℝ → A → ℝ := fun θ a ↦ weightFn c (η * U a) * corr θ a
  have hcorr_lo : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a : A, 3 / 4 ≤ corr θ a := by
    intro θ hθ a
    have huP_a : -1 ≤ uPrev a :=
      (abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm uPrev a).trans huPrev)).1
    have hu_a : -1 ≤ u a :=
      (abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm u a).trans hu)).1
    have hcomb : -1 ≤ (1 - θ) * uPrev a + θ * u a := by
      have h1 : -(1 - θ) ≤ (1 - θ) * uPrev a := by nlinarith [hθ.2]
      have h2 : -θ ≤ θ * u a := by nlinarith [hθ.1]
      linarith
    dsimp [corr]
    nlinarith
  have hq_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a, 0 < q θ a :=
    fun θ hθ a ↦ mul_pos (weightFn_pos hc _) (lt_of_lt_of_le (by norm_num) (hcorr_lo θ hθ a))
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun a ↦ |weightFn c (η * U a) * (4 * η * (u a - uPrev a))|
  have hM_nn : 0 ≤ M :=
    (abs_nonneg _).trans (Finset.le_sup'
      (fun a ↦ |weightFn c (η * U a) * (4 * η * (u a - uPrev a))|)
      (Finset.mem_univ (Classical.arbitrary A)))
  let MNN : ℝ≥0 := ⟨M, hM_nn⟩
  have hq_lip : LipschitzOnWith MNN q (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun θ₁ _ θ₂ _ ↦ ?_
    rw [dist_eq_norm, Real.dist_eq,
      pi_norm_le_iff_of_nonneg (mul_nonneg MNN.coe_nonneg (abs_nonneg _))]
    intro a
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hdiff : q θ₁ a - q θ₂ a =
        (weightFn c (η * U a) * (4 * η * (u a - uPrev a))) * (θ₁ - θ₂) := by
      dsimp [q, corr]; ring
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun b ↦ |weightFn c (η * U b) * (4 * η * (u b - uPrev b))|)
        (Finset.mem_univ a)) (abs_nonneg _)
  let ℓ : ℝ → A → ℝ := fun θ a ↦ 4 * η * (u a - uPrev a) / corr θ a
  have hq_deriv : ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ a, HasDerivAt (fun t ↦ q t a) (q θ a * ℓ θ a) θ := by
    refine Filter.Eventually.of_forall fun θ hθ a ↦ ?_
    have hcorr_pos : 0 < corr θ a :=
      lt_of_lt_of_le (by norm_num) (hcorr_lo θ (Set.Ioo_subset_Icc_self hθ) a)
    have hlin : HasDerivAt (fun t : ℝ ↦ corr t a) (4 * η * (u a - uPrev a)) θ := by
      have heq : (fun t : ℝ ↦ corr t a) =
          fun t ↦ (1 + 4 * η * uPrev a) + t * (4 * η * (u a - uPrev a)) := by
        ext t; dsimp [corr]; ring
      rw [heq]
      simpa using
        ((hasDerivAt_id θ).mul_const (4 * η * (u a - uPrev a))).const_add (1 + 4 * η * uPrev a)
    have h1 := hlin.const_mul (weightFn c (η * U a))
    have hrhs : weightFn c (η * U a) * (4 * η * (u a - uPrev a)) = q θ a * ℓ θ a := by
      dsimp [q, ℓ]
      field_simp [hcorr_pos.ne']
    rwa [hrhs] at h1
  have hB : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      (1 / 4 : ℝ) * (∑ a, (normalizePositiveWeights (q θ)).weights a * (ℓ θ a) ^ 2) ≤
        8 * η ^ 2 * ‖u - uPrev‖ ^ 2 := by
    intro θ hθ
    have hℓ_sq : ∀ a : A, (ℓ θ a) ^ 2 ≤ (256 / 9 : ℝ) * η ^ 2 * ‖u - uPrev‖ ^ 2 := by
      intro a
      have hlo := hcorr_lo θ (Set.Ioo_subset_Icc_self hθ) a
      have hpos : 0 < corr θ a := lt_of_lt_of_le (by norm_num) hlo
      have hnum : |4 * η * (u a - uPrev a)| ≤ 4 * η * ‖u - uPrev‖ := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * η)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - uPrev) a) (by positivity)
      have habs : |ℓ θ a| ≤ (16 / 3 : ℝ) * η * ‖u - uPrev‖ := by
        dsimp [ℓ]
        rw [abs_div, abs_of_pos hpos]
        calc
          |4 * η * (u a - uPrev a)| / corr θ a
            ≤ (4 * η * ‖u - uPrev‖) / (3 / 4) :=
              div_le_div₀ (by positivity) hnum (by norm_num) hlo
          _ = (16 / 3 : ℝ) * η * ‖u - uPrev‖ := by ring
      calc
        (ℓ θ a) ^ 2 = |ℓ θ a| ^ 2 := (sq_abs _).symm
        _ ≤ ((16 / 3 : ℝ) * η * ‖u - uPrev‖) ^ 2 := by
            nlinarith [abs_nonneg (ℓ θ a)]
        _ = (256 / 9 : ℝ) * η ^ 2 * ‖u - uPrev‖ ^ 2 := by ring
    calc
      (1 / 4 : ℝ) * (∑ a, (normalizePositiveWeights (q θ)).weights a * (ℓ θ a) ^ 2)
        ≤ (1 / 4 : ℝ) * ∑ a, (normalizePositiveWeights (q θ)).weights a *
            ((256 / 9 : ℝ) * η ^ 2 * ‖u - uPrev‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (hℓ_sq a)
                ((normalizePositiveWeights (q θ)).weights_nonneg a))
            (by norm_num)
      _ = (64 / 9 : ℝ) * η ^ 2 * ‖u - uPrev‖ ^ 2 := by
          rw [← Finset.sum_mul, (normalizePositiveWeights (q θ)).total_of_fintype]
          ring
      _ ≤ 8 * η ^ 2 * ‖u - uPrev‖ ^ 2 := by
          nlinarith [sq_nonneg η, sq_nonneg ‖u - uPrev‖]
  exact norm_sqrtSimplex_normalizePositiveWeights_sub_sq_le hq_lip hq_pos hq_deriv hB

/-- Specialization of `norm_sqrtSimplex_correctionPath_sub_sq_le` to round $t \ge 1$ of an
open-loop fixed-rate MORM trajectory. -/
theorem openLoop_correction_change {c η : ℝ} (hc : 0 < c) (hη0 : 0 < η)
    (hη16 : η ≤ 1 / 16) {A : Type*} [Fintype A] [Nonempty A]
    {ν : ℕ → A → ℝ} (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖sqrtSimplex (mormResponse c η (openLoopCumUtil c η ν t)
          (openLoopCenteredUtil c η ν t)) -
        sqrtSimplex (openLoopStrategy c η ν t)‖ ^ 2 ≤
      8 * η ^ 2 *
        ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2 := by
  have hu_t : ‖openLoopCenteredUtil c η ν t‖ ≤ 1 := by
    rw [openLoopCenteredUtil_eq c η ν ht]
    exact norm_centeredUtility_le_one _ (hν t ht)
  rw [openLoopStrategy_def, ← correctionPath_one, ← correctionPath_zero]
  exact norm_sqrtSimplex_correctionPath_sub_sq_le hc hη0 hη16
    (openLoopCumUtil c η ν t)
    (norm_openLoopCenteredUtil_le_one c η hν (t - 1)) hu_t

end CorrectionChange

/-! ### Changing the Cumulative Input -/

section InputChange

/-- Normalized path interpolating the cumulative utility input from $\eta \vec{U}$ to
$\eta (\vec{U} + \vec{u})$ at fixed optimistic correction $\vec{u}$. -/
noncomputable def inputPath (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U u : A → ℝ) (θ : ℝ) : Convexity.StdSimplex ℝ A :=
  normalizePositiveWeights
    (fun a ↦ weightFn c (η * U a + θ * η * u a) * (1 + 4 * η * u a))

/-- Definitional equation for `inputPath`. -/
theorem inputPath_def (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U u : A → ℝ) (θ : ℝ) :
    inputPath c η U u θ =
      normalizePositiveWeights
        (fun a ↦ weightFn c (η * U a + θ * η * u a) * (1 + 4 * η * u a)) := by
  rfl

/-- Starting point $\vec{x}(0) = \mathrm{mormResponse}\,c\,\eta\,\vec{U}\,\vec{u}$ of
`inputPath`. -/
@[simp]
theorem inputPath_zero (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U u : A → ℝ) :
    inputPath c η U u 0 = mormResponse c η U u := by
  rw [inputPath_def, mormResponse_def]
  congr 1 with a
  ring

/-- Endpoint $\vec{x}(1) = \mathrm{mormResponse}\,c\,\eta\,(\vec{U} + \vec{u})\,\vec{u}$ of
`inputPath`. -/
@[simp]
theorem inputPath_one (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U u : A → ℝ) :
    inputPath c η U u 1 = mormResponse c η (U + u) u := by
  rw [inputPath_def, mormResponse_def]
  congr 1 with a
  simp only [Pi.add_apply]
  ring

/-- Squared square-root movement along `inputPath`:
$\|\sqrt{\vec{x}(1)} - \sqrt{\vec{x}(0)}\|_2^2 \le 2\eta^2 \sum_a \partial_a \Psi(\eta \vec{U})
\vec{u}[a]^2$ for $c = 2 + \log d$, $d \ge 2$, $1 \le |\mathcal{A}| \le d$,
$0 < \eta \le 1 / 16$, and $\|\vec{u}\|_\infty \le 1$. -/
theorem norm_sqrtSimplex_inputPath_sub_sq_le {d : ℕ} (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {η : ℝ} (hη0 : 0 < η) (hη16 : η ≤ 1 / 16) (U : A → ℝ)
    {u : A → ℝ} (hu : ‖u‖ ≤ 1) :
    let c := mormScale d
    ‖sqrtSimplex (inputPath c η U u 1) - sqrtSimplex (inputPath c η U u 0)‖ ^ 2 ≤
      2 * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := by
  intro c
  have hc2_lt : 2 < c := two_lt_mormScale hd
  have hc2 : 2 ≤ c := hc2_lt.le
  have hc1 : 1 < c := by linarith
  have hc_pos : 0 < c := by linarith
  have hη8 : η ≤ 1 / 8 := by linarith
  have hu_coord : ∀ a : A, |u a| ≤ 1 :=
    fun a ↦ by simpa [Real.norm_eq_abs] using (norm_le_pi_norm u a).trans hu
  have hcorr_bounds : ∀ a : A, 3 / 4 ≤ 1 + 4 * η * u a ∧ 1 + 4 * η * u a ≤ 5 / 4 := by
    intro a
    rcases abs_le.mp (hu_coord a) with ⟨hlo, hhi⟩
    exact ⟨by nlinarith, by nlinarith⟩
  let q : ℝ → A → ℝ := fun θ a ↦ weightFn c (η * U a + θ * η * u a) * (1 + 4 * η * u a)
  have hq_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a, 0 < q θ a :=
    fun θ _ a ↦ mul_pos (weightFn_pos hc_pos _)
      (lt_of_lt_of_le (by norm_num) (hcorr_bounds a).1)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun a ↦ 2 * weightFn c (η * |U a| + 1) * Real.exp 1
  have hM_nn : 0 ≤ M := by
    have ha := Classical.arbitrary A
    have h0 : 0 ≤ 2 * weightFn c (η * |U ha| + 1) * Real.exp 1 :=
      mul_nonneg (mul_nonneg zero_le_two (weightFn_pos hc_pos _).le) (Real.exp_pos 1).le
    exact h0.trans (Finset.le_sup'
      (fun a ↦ 2 * weightFn c (η * |U a| + 1) * Real.exp 1) (Finset.mem_univ ha))
  let MNN : ℝ≥0 := ⟨M, hM_nn⟩
  have hq_lip : LipschitzOnWith MNN q (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
    rw [dist_eq_norm, Real.dist_eq,
      pi_norm_le_iff_of_nonneg (mul_nonneg MNN.coe_nonneg (abs_nonneg _))]
    intro a
    rw [Pi.sub_apply, Real.norm_eq_abs]
    let z₁ : ℝ := η * U a + θ₁ * η * u a
    let z₂ : ℝ := η * U a + θ₂ * η * u a
    have hz_diff : |z₁ - z₂| ≤ |θ₁ - θ₂| := by
      have heq : z₁ - z₂ = (η * u a) * (θ₁ - θ₂) := by dsimp [z₁, z₂]; ring
      rw [heq, abs_mul, abs_mul, abs_of_pos hη0]
      have hηu : η * |u a| ≤ 1 := by nlinarith [hu_coord a]
      exact mul_le_of_le_one_left (abs_nonneg _) hηu
    have hθ_le1 : |θ₁ - θ₂| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₁.2, hθ₂.1]⟩
    let t : ℝ := Real.log (weightFn c z₁ / weightFn c z₂)
    have ht : |t| ≤ |z₁ - z₂| := abs_log_weightFn_div_le hc2 z₁ z₂
    have ht1 : |t| ≤ 1 := (ht.trans hz_diff).trans hθ_le1
    have hw₁ := weightFn_pos hc_pos z₁
    have hw₂ := weightFn_pos hc_pos z₂
    have hexp_sub : |Real.exp t - 1| ≤ Real.exp |t| * |t| := by
      have hd_exp : ∀ s ∈ Set.Icc (-|t|) |t|,
          HasDerivWithinAt (fun x : ℝ ↦ Real.exp x - 1) (Real.exp s) (Set.Icc (-|t|) |t|) s :=
        fun s _ ↦ ((Real.hasDerivAt_exp s).sub_const 1).hasDerivWithinAt
      have hn_exp : ∀ s ∈ Set.Icc (-|t|) |t|, ‖Real.exp s‖ ≤ Real.exp |t| := by
        intro s hs
        rw [Real.norm_of_nonneg (Real.exp_pos s).le]
        exact Real.exp_le_exp.mpr hs.2
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x : ℝ ↦ Real.exp x - 1) hd_exp hn_exp (convex_Icc (-|t|) |t|)
        ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩
      simpa [Real.norm_eq_abs] using hmvt
    have hw_diff : |weightFn c z₁ - weightFn c z₂| ≤
        weightFn c (η * |U a| + 1) * Real.exp 1 * |θ₁ - θ₂| := by
      have hrew : weightFn c z₁ - weightFn c z₂ = weightFn c z₂ * (Real.exp t - 1) := by
        dsimp [t]
        rw [Real.exp_log (div_pos hw₁ hw₂)]
        field_simp [hw₂.ne']
      have hz₂_hi : z₂ ≤ η * |U a| + 1 := by
        have h1 : U a ≤ |U a| := le_abs_self (U a)
        have h2 : θ₂ * η * u a ≤ θ₂ * η * |u a| :=
          mul_le_mul_of_nonneg_left (le_abs_self (u a)) (mul_nonneg hθ₂.1 hη0.le)
        have hθη : θ₂ * η ≤ 1 := by nlinarith [hθ₂.1, hθ₂.2]
        have h3 : θ₂ * η * |u a| ≤ 1 :=
          (mul_le_of_le_one_left (abs_nonneg _) hθη).trans (hu_coord a)
        nlinarith
      have hw₂_le : weightFn c z₂ ≤ weightFn c (η * |U a| + 1) :=
        (strictMono_weightFn hc2_lt).monotone hz₂_hi
      rw [hrew, abs_mul, abs_of_pos hw₂]
      calc
        weightFn c z₂ * |Real.exp t - 1|
          ≤ weightFn c (η * |U a| + 1) * (Real.exp |t| * |t|) :=
            mul_le_mul hw₂_le hexp_sub (abs_nonneg _)
              (weightFn_pos hc_pos (η * |U a| + 1)).le
        _ ≤ weightFn c (η * |U a| + 1) * (Real.exp 1 * |θ₁ - θ₂|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.exp_le_exp.mpr ht1) (ht.trans hz_diff)
                (abs_nonneg _) (Real.exp_pos _).le)
              (weightFn_pos hc_pos (η * |U a| + 1)).le
        _ = weightFn c (η * |U a| + 1) * Real.exp 1 * |θ₁ - θ₂| := by ring
    have hcorr_abs : |1 + 4 * η * u a| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(hcorr_bounds a).1], by linarith [(hcorr_bounds a).2]⟩
    have hq_sub : q θ₁ a - q θ₂ a = (weightFn c z₁ - weightFn c z₂) * (1 + 4 * η * u a) := by
      dsimp [q, z₁, z₂]; ring
    rw [hq_sub, abs_mul]
    calc
      |weightFn c z₁ - weightFn c z₂| * |1 + 4 * η * u a|
        ≤ (weightFn c (η * |U a| + 1) * Real.exp 1 * |θ₁ - θ₂|) * 2 :=
          mul_le_mul hw_diff hcorr_abs (abs_nonneg _)
            (mul_nonneg (mul_nonneg (weightFn_pos hc_pos _).le (Real.exp_pos 1).le)
              (abs_nonneg _))
      _ = (2 * weightFn c (η * |U a| + 1) * Real.exp 1) * |θ₁ - θ₂| := by ring
      _ ≤ (MNN : ℝ) * |θ₁ - θ₂| :=
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun b ↦ 2 * weightFn c (η * |U b| + 1) * Real.exp 1)
              (Finset.mem_univ a)) (abs_nonneg _)
  let ℓ : ℝ → A → ℝ := fun θ a ↦ η * u a * weightLogDeriv c (η * U a + θ * η * u a)
  let E : Set ℝ := ⋃ a : A, {θ : ℝ | u a ≠ 0 ∧ η * U a + θ * η * u a = 0}
  have hE_cnt : E.Countable := by
    refine Set.countable_iUnion fun a ↦ ?_
    refine (Set.countable_singleton (-U a / u a)).mono fun θ hθ ↦ ?_
    rcases hθ with ⟨hua, hz⟩
    rw [Set.mem_singleton_iff, eq_div_iff hua]
    have hηu : η * (u a * θ + U a) = 0 := by linarith
    have hsum0 : u a * θ + U a = 0 := (mul_eq_zero.mp hηu).resolve_left hη0.ne'
    linarith
  have hae_not_E : ∀ᵐ θ : ℝ ∂volume, θ ∉ E := by
    rw [ae_iff]
    simp only [Classical.not_not, Set.ofPred_mem_eq]
    exact hE_cnt.measure_zero volume
  have hq_deriv : ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ a, HasDerivAt (fun t ↦ q t a) (q θ a * ℓ θ a) θ := by
    filter_upwards [hae_not_E] with θ hθ_not_E _ a
    by_cases hua : u a = 0
    · have hconst : (fun t ↦ q t a) = fun _ ↦ weightFn c (η * U a) := by
        ext t; simp [q, hua]
      have hrhs : q θ a * ℓ θ a = 0 := by simp [ℓ, hua]
      rw [hconst, hrhs]
      exact hasDerivAt_const θ _
    · have hz : η * U a + θ * η * u a ≠ 0 :=
        fun hz0 ↦ hθ_not_E (Set.mem_iUnion.mpr ⟨a, hua, hz0⟩)
      have hlin : HasDerivAt (fun t : ℝ ↦ η * U a + t * η * u a) (η * u a) θ := by
        have heq : (fun t : ℝ ↦ η * U a + t * η * u a) =
            fun t ↦ η * U a + t * (η * u a) := by ext t; ring
        rw [heq]
        simpa using ((hasDerivAt_id θ).mul_const (η * u a)).const_add (η * U a)
      have hw := (hasDerivAt_weightFn_of_ne_zero hc_pos hz).comp θ hlin
      have hmul := hw.mul_const (1 + 4 * η * u a)
      convert hmul using 1
      · ext t; rfl
      · dsimp [q, ℓ]; ring
  have hB : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      (1 / 4 : ℝ) * (∑ a, (normalizePositiveWeights (q θ)).weights a * (ℓ θ a) ^ 2) ≤
        2 * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := by
    intro θ hθ
    have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ
    let V : A → ℝ := η • U + (θ * η) • u
    have hV_apply : ∀ b : A, V b = η * U b + θ * η * u b := by
      intro b; simp [V, mul_assoc]
    have hx_le_grad : ∀ a : A,
        (normalizePositiveWeights (q θ)).weights a ≤
          (5 / 3 : ℝ) * (gradPotential c V a / ∑ b, gradPotential c V b) := by
      intro a
      rw [weights_normalizePositiveWeights_of_pos (hq_pos θ hθ_icc) a]
      have hnum : q θ a ≤ (5 / 4 : ℝ) * weightFn c (V a) := by
        dsimp [q]
        rw [← hV_apply a, mul_comm]
        exact mul_le_mul_of_nonneg_right (hcorr_bounds a).2 (weightFn_pos hc_pos _).le
      have hden_pos : 0 < ∑ b, weightFn c (V b) :=
        Finset.sum_pos (fun b _ ↦ weightFn_pos hc_pos _) Finset.univ_nonempty
      have hden : (3 / 4 : ℝ) * (∑ b, weightFn c (V b)) ≤ ∑ b, q θ b := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        dsimp [q]
        rw [← hV_apply b, mul_comm _ (1 + 4 * η * u b)]
        exact mul_le_mul_of_nonneg_right (hcorr_bounds b).1 (weightFn_pos hc_pos _).le
      have hnorm_gp : weightFn c (V a) / (∑ b, weightFn c (V b)) =
          gradPotential c V a / ∑ b, gradPotential c V b := by
        have hfac_pos : 0 < (potential c V / c) ^ (2 - c) :=
          Real.rpow_pos_of_pos (div_pos (potential_pos hc1 V) hc_pos) (2 - c)
        simp_rw [gradPotential_def, ← Finset.mul_sum]
        exact (mul_div_mul_left _ _ hfac_pos.ne').symm
      calc
        q θ a / (∑ b, q θ b)
          ≤ ((5 / 4 : ℝ) * weightFn c (V a)) / ((3 / 4 : ℝ) * ∑ b, weightFn c (V b)) :=
            div_le_div₀ (mul_nonneg (by norm_num) (weightFn_pos hc_pos _).le) hnum
              (mul_pos (by norm_num) hden_pos) hden
        _ = (5 / 3 : ℝ) * (weightFn c (V a) / ∑ b, weightFn c (V b)) := by ring
        _ = (5 / 3 : ℝ) * (gradPotential c V a / ∑ b, gradPotential c V b) := by rw [hnorm_gp]
    have hterm : ∀ a : A,
        (normalizePositiveWeights (q θ)).weights a * (ℓ θ a) ^ 2 ≤
          (20 / 3 : ℝ) * η ^ 2 * (gradPotential c (η • U) a * u a ^ 2) := by
      intro a
      have hcomp := compensation_bound_weightLogDeriv hd hcard V a
      have hseg := gradPotential_add_smul_le_four_thirds hc2 (η • U) hu hη0.le hη8
        hθ.1.le hθ.2.le a
      have hgpV_pos := gradPotential_pos hc1 V a
      calc
        (normalizePositiveWeights (q θ)).weights a * (ℓ θ a) ^ 2
          ≤ ((5 / 3 : ℝ) * (gradPotential c V a / ∑ b, gradPotential c V b)) *
              (η * u a * weightLogDeriv c (V a)) ^ 2 := by
            rw [show ℓ θ a = η * u a * weightLogDeriv c (V a) by dsimp [ℓ]; rw [hV_apply]]
            exact mul_le_mul_of_nonneg_right (hx_le_grad a) (sq_nonneg _)
        _ = (5 / 3 : ℝ) * η ^ 2 * gradPotential c V a * u a ^ 2 *
              (weightLogDeriv c (V a) ^ 2 / ∑ b, gradPotential c V b) := by ring
        _ ≤ (5 / 3 : ℝ) * η ^ 2 * gradPotential c V a * u a ^ 2 * 3 :=
            mul_le_mul_of_nonneg_left hcomp (by positivity)
        _ = 5 * η ^ 2 * u a ^ 2 * gradPotential c V a := by ring
        _ ≤ 5 * η ^ 2 * u a ^ 2 * ((4 / 3 : ℝ) * gradPotential c (η • U) a) :=
            mul_le_mul_of_nonneg_left hseg (by positivity)
        _ = (20 / 3 : ℝ) * η ^ 2 * (gradPotential c (η • U) a * u a ^ 2) := by ring
    have hsum_nn : 0 ≤ ∑ a, gradPotential c (η • U) a * u a ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (gradPotential_pos hc1 _ a).le (sq_nonneg _)
    calc
      (1 / 4 : ℝ) * (∑ a, (normalizePositiveWeights (q θ)).weights a * (ℓ θ a) ^ 2)
        ≤ (1 / 4 : ℝ) * ∑ a, (20 / 3 : ℝ) * η ^ 2 * (gradPotential c (η • U) a * u a ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hterm a) (by norm_num)
      _ = (5 / 3 : ℝ) * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 2 * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := by
          nlinarith [sq_nonneg η]
  exact norm_sqrtSimplex_normalizePositiveWeights_sub_sq_le hq_lip hq_pos hq_deriv hB

/-- Specialization of `norm_sqrtSimplex_inputPath_sub_sq_le` to round $t \ge 1$ of an
open-loop fixed-rate MORM trajectory. -/
theorem openLoop_input_change {d : ℕ} (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {η : ℝ} (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    {ν : ℕ → A → ℝ} (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let c := mormScale d
    ‖sqrtSimplex (openLoopStrategy c η ν (t + 1)) -
        sqrtSimplex (mormResponse c η (openLoopCumUtil c η ν t)
          (openLoopCenteredUtil c η ν t))‖ ^ 2 ≤
      2 * η ^ 2 * ∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a *
        openLoopCenteredUtil c η ν t a ^ 2 := by
  intro c
  rw [openLoopStrategy_def c η ν (t + 1), Nat.add_sub_cancel, openLoopCumUtil_succ c η ν ht,
    ← inputPath_one, ← inputPath_zero]
  exact norm_sqrtSimplex_inputPath_sub_sq_le hd hcard hη0 hη16
    (openLoopCumUtil c η ν t) (norm_openLoopCenteredUtil_le_one c η hν t)

end InputChange

/-! ### Strategy Movement Bound and Potential-Level RVU Inequality -/

section MovementAndRVU

/-- Single-step square-root strategy movement bound for `mormResponse`:
$\|\sqrt{\vec{x}'} - \sqrt{\vec{x}}\|_2^2 \le 4\eta^2 \sum_a \partial_a \Psi(\eta \vec{U})
\vec{u}[a]^2 + 16\eta^2 \|\vec{u} - \vec{u}_{\mathrm{prev}}\|_\infty^2$. -/
theorem mormResponse_movement_bound {d : ℕ} (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {η : ℝ} (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    (U : A → ℝ) {uPrev u : A → ℝ} (huPrev : ‖uPrev‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    let c := mormScale d
    ‖sqrtSimplex (mormResponse c η (U + u) u) -
        sqrtSimplex (mormResponse c η U uPrev)‖ ^ 2 ≤
      4 * η ^ 2 * (∑ a, gradPotential c (η • U) a * u a ^ 2) +
        16 * η ^ 2 * ‖u - uPrev‖ ^ 2 := by
  intro c
  have hc_pos : 0 < c := by linarith [two_lt_mormScale hd]
  let x₀ := sqrtSimplex (mormResponse c η U uPrev)
  let xMid := sqrtSimplex (mormResponse c η U u)
  let x₁ := sqrtSimplex (mormResponse c η (U + u) u)
  have htri : ‖x₁ - x₀‖ ≤ ‖x₁ - xMid‖ + ‖xMid - x₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub x₁ xMid x₀
  have hsq_two : ‖x₁ - x₀‖ ^ 2 ≤ 2 * ‖x₁ - xMid‖ ^ 2 + 2 * ‖xMid - x₀‖ ^ 2 := by
    have h1 : ‖x₁ - x₀‖ ^ 2 ≤ (‖x₁ - xMid‖ + ‖xMid - x₀‖) ^ 2 := by
      nlinarith [norm_nonneg (x₁ - x₀)]
    nlinarith [sq_nonneg (‖x₁ - xMid‖ - ‖xMid - x₀‖)]
  have hin : ‖x₁ - xMid‖ ^ 2 ≤ 2 * η ^ 2 * ∑ a, gradPotential c (η • U) a * u a ^ 2 := by
    simpa only [x₁, xMid, inputPath_one, inputPath_zero] using
      norm_sqrtSimplex_inputPath_sub_sq_le hd hcard hη0 hη16 U hu
  have hcorr : ‖xMid - x₀‖ ^ 2 ≤ 8 * η ^ 2 * ‖u - uPrev‖ ^ 2 := by
    simpa only [xMid, x₀, correctionPath_one, correctionPath_zero] using
      norm_sqrtSimplex_correctionPath_sub_sq_le hc_pos hη0 hη16 U huPrev hu
  linarith

/-- Trajectory-level square-root strategy movement bound for fixed-rate MORM ($0 < \eta \le 1/16$,
$c = 2 + \log d$, $d \ge 2$, $1 \le |\mathcal{A}| \le d$) against any sequence of utility vectors
in $[0, 1]^A$. -/
theorem openLoop_movement_bound {d : ℕ} (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {η : ℝ} (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    {ν : ℕ → A → ℝ} (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let c := mormScale d
    ‖sqrtSimplex (openLoopStrategy c η ν (t + 1)) -
        sqrtSimplex (openLoopStrategy c η ν t)‖ ^ 2 ≤
      4 * η ^ 2 * (∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a *
          openLoopCenteredUtil c η ν t a ^ 2) +
        16 * η ^ 2 *
          ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2 := by
  intro c
  rw [openLoopStrategy_def c η ν (t + 1), openLoopStrategy_def c η ν t,
    Nat.add_sub_cancel, openLoopCumUtil_succ c η ν ht]
  exact mormResponse_movement_bound hd hcard hη0 hη16
    (openLoopCumUtil c η ν t)
    (norm_openLoopCenteredUtil_le_one c η hν (t - 1))
    (norm_openLoopCenteredUtil_le_one c η hν t)

/-- Potential-level Regret Bounded by Variation in Utilities (`RVU`) inequality for fixed-rate
MORM ($0 < \eta \le 1 / 16$, $c = 2 + \log d$, $d \ge 2$, $1 \le |\mathcal{A}| \le d$, $T \ge 1$):
$\Psi(\eta \vec{U}^{(T+1)}) \le
3c + 10\eta^2 \sum_{t=1}^T \|\vec{u}^{(t)} - \vec{u}^{(t-1)}\|_\infty^2 -
\frac{1}{4} \sum_{t=2}^T \|\sqrt{\vec{x}^{(t)}} - \sqrt{\vec{x}^{(t-1)}}\|_2^2$. -/
theorem potential_rvu_inequality {d : ℕ} (hd : 2 ≤ d)
    {A : Type*} [Fintype A] [Nonempty A] (hcard : Fintype.card A ≤ d)
    {η : ℝ} (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    {ν : ℕ → A → ℝ} (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) :
    let c := mormScale d
    potential c (η • openLoopCumUtil c η ν (T + 1)) ≤
      3 * c +
        10 * η ^ 2 * (∑ t ∈ Finset.Ico 1 (T + 1),
          ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2) -
        (1 / 4 : ℝ) * ∑ t ∈ Finset.Ico 2 (T + 1),
          ‖sqrtSimplex (openLoopStrategy c η ν t) -
            sqrtSimplex (openLoopStrategy c η ν (t - 1))‖ ^ 2 := by
  intro c
  have hc1 : 1 < c := by linarith [two_lt_mormScale hd]
  have htele := potential_telescope_bound hd hcard hη0 hη16 hν T
  have hw_nn : 0 ≤ ∑ t ∈ Finset.Ico 1 (T + 1),
      ∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a *
        openLoopCenteredUtil c η ν t a ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (gradPotential_pos hc1 _ a).le (sq_nonneg _)
  have hvar_nn : 0 ≤ ∑ t ∈ Finset.Ico 1 (T + 1),
      ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hT with rfl | hT2
  · simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]
    nlinarith [sq_nonneg η]
  · have hshift :
        ∑ t ∈ Finset.Ico 2 (T + 1),
            ‖sqrtSimplex (openLoopStrategy c η ν t) -
              sqrtSimplex (openLoopStrategy c η ν (t - 1))‖ ^ 2 =
          ∑ s ∈ Finset.Ico 1 T,
            ‖sqrtSimplex (openLoopStrategy c η ν (s + 1)) -
              sqrtSimplex (openLoopStrategy c η ν s)‖ ^ 2 := by
      have h := Finset.sum_Ico_add
        (fun t ↦ ‖sqrtSimplex (openLoopStrategy c η ν t) -
          sqrtSimplex (openLoopStrategy c η ν (t - 1))‖ ^ 2) 1 T 1
      simpa [Nat.add_comm] using h.symm
    have h1 :
        ∑ s ∈ Finset.Ico 1 T,
            ‖sqrtSimplex (openLoopStrategy c η ν (s + 1)) -
              sqrtSimplex (openLoopStrategy c η ν s)‖ ^ 2 ≤
          ∑ s ∈ Finset.Ico 1 T,
            (4 * η ^ 2 * (∑ a, gradPotential c (η • openLoopCumUtil c η ν s) a *
                openLoopCenteredUtil c η ν s a ^ 2) +
              16 * η ^ 2 *
                ‖openLoopCenteredUtil c η ν s - openLoopCenteredUtil c η ν (s - 1)‖ ^ 2) :=
      Finset.sum_le_sum fun s hs ↦ openLoop_movement_bound hd hcard hη0 hη16 hν
        (Finset.mem_Ico.mp hs).1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hsub : Finset.Ico 1 T ⊆ Finset.Ico 1 (T + 1) :=
      Finset.Ico_subset_Ico_right (by omega : T ≤ T + 1)
    have hmono1 :
        ∑ s ∈ Finset.Ico 1 T,
            ∑ a, gradPotential c (η • openLoopCumUtil c η ν s) a *
              openLoopCenteredUtil c η ν s a ^ 2 ≤
          ∑ t ∈ Finset.Ico 1 (T + 1),
            ∑ a, gradPotential c (η • openLoopCumUtil c η ν t) a *
              openLoopCenteredUtil c η ν t a ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
        Finset.sum_nonneg fun a _ ↦ mul_nonneg (gradPotential_pos hc1 _ a).le (sq_nonneg _)
    have hmono2 :
        ∑ s ∈ Finset.Ico 1 T,
            ‖openLoopCenteredUtil c η ν s - openLoopCenteredUtil c η ν (s - 1)‖ ^ 2 ≤
          ∑ t ∈ Finset.Ico 1 (T + 1),
            ‖openLoopCenteredUtil c η ν t - openLoopCenteredUtil c η ν (t - 1)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ sq_nonneg _
    rw [hshift]
    linarith [mul_le_mul_of_nonneg_left hmono1 (by positivity : 0 ≤ 4 * η ^ 2),
      mul_le_mul_of_nonneg_left hmono2 (by positivity : 0 ≤ 16 * η ^ 2)]

end MovementAndRVU

end Papers.arxiv_2609_21976
