module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyu Zhou, Patrick Vossler, Venkatesh
   Sivaraman, Yifan Mai, Jean Feng, "Adaptive auditing of AI systems with anytime-valid
   guarantees", arXiv:2605.07002 (v1), https://arxiv.org/abs/2605.07002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.EProcess

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Process.HittingTime
import TauCeti.Probability.Process.StoppedValue

/-!
# Dual Safe Anytime-Valid E-Processes and EWAF Predictors

This module formalizes the Bernoulli likelihood-ratio e-processes for testing the model's null
$H_0^{\mathrm{mod}}$ and the simplified auditor's null $H_0^{\mathrm{aud}, m}$, their
Shiryaev-Roberts changepoint mixtures, and the Exponentially Weighted Averaging Forecaster
(EWAF) adaptive alternative estimators from Section 3.2 and Appendix C of `arXiv:2605.07002v1`.

## Main declarations

- `Papers.arxiv_2605_07002.bernoulliLikelihood`,
  `Papers.arxiv_2605_07002.bernoulliStepLR`: Bernoulli likelihood and single-step likelihood
  ratio against null threshold $q$.
- `Papers.arxiv_2605_07002.lrWindowProcess`,
  `Papers.arxiv_2605_07002.isTestSupermartingale_lrWindowProcess`,
  `Papers.arxiv_2605_07002.isEProcess_lrWindowProcess`: sequential product likelihood-ratio
  process $E_{j:t}$ and its test-supermartingale / e-process validity.
- `Papers.arxiv_2605_07002.srMixtureProcess`,
  `Papers.arxiv_2605_07002.isEProcess_srMixtureProcess`: Shiryaev-Roberts weighted changepoint
  mixture $E_t^{\mathrm{SR}} = \sum_{j=1}^t w_j E_{j:t}$ and its e-process validity.
- `Papers.arxiv_2605_07002.modelLRProcess`, `Papers.arxiv_2605_07002.modelLRUIProcess`,
  `Papers.arxiv_2605_07002.modelSRLRProcess`, `Papers.arxiv_2605_07002.modelSRLRUIProcess`:
  the four model-null test statistics (`LR`, `LR-UI`, `SR-LR`, `SR-LR-UI`) and their e-process
  guarantees under $H_0^{\mathrm{mod}}$.
- `Papers.arxiv_2605_07002.auditorLRProcess`, `Papers.arxiv_2605_07002.auditorLRUIProcess`:
  the two auditor-null test statistics (`LR`, `LR-UI`) starting at budget time $m$ and their
  e-process guarantees under $H_0^{\mathrm{aud}, m}$.
- `Papers.arxiv_2605_07002.ewafWeights`, `Papers.arxiv_2605_07002.ewafPredictor`:
  Exponentially Weighted Averaging Forecaster (EWAF) adaptive probability estimator and its
  predictability and range bounds.

## Source correspondence

From `neurips_2026.tex` and `appendix.tex` (`arXiv:2605.07002v1`):

- Equation `\ref{eq:M_LR_model}` (`neurips_2026.tex:282-284`): `modelLRProcess`,
  `isEProcess_modelLRProcess`.
- Equation `\ref{eq:M_LR_a_model}` (`neurips_2026.tex:294-296`): `modelLRUIProcess`,
  `isEProcess_modelLRUIProcess`.
- Section 3.2.1 (`neurips_2026.tex:303-315`): `srMixtureProcess`, `modelSRLRProcess`,
  `modelSRLRUIProcess`, `isEProcess_modelSRLRProcess`, `isEProcess_modelSRLRUIProcess`.
- Equation `\ref{eq:M_LR_auditor}` (`neurips_2026.tex:357-364`): `auditorLRProcess`,
  `isEProcess_auditorLRProcess`.
- Section 3.2.2 (`neurips_2026.tex:372-379`): `auditorLRUIProcess`,
  `isEProcess_auditorLRUIProcess`.
- Appendix C (`appendix.tex:347-354`): `ewafWeights`, `ewafPredictor`,
  `isEProcess_modelLRUIProcess_ewaf`, `isEProcess_modelSRLRUIProcess_ewaf`,
  `isEProcess_auditorLRUIProcess_ewaf`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_07002

/-! ### Bernoulli likelihood and single-step likelihood ratio -/

section BernoulliLR

/-- Bernoulli likelihood $p(y; \gamma) = y \gamma + (1 - y)(1 - \gamma)$ for $y \in \{0, 1\}$. -/
noncomputable def bernoulliLikelihood (y γ : ℝ) : ℝ :=
  y * γ + (1 - y) * (1 - γ)

/-- Definitional expansion of `bernoulliLikelihood`. -/
lemma bernoulliLikelihood_def (y γ : ℝ) :
    bernoulliLikelihood y γ = y * γ + (1 - y) * (1 - γ) :=
  rfl

/-- Evaluation of `bernoulliLikelihood` at `y = 1`. -/
@[simp]
lemma bernoulliLikelihood_one (γ : ℝ) : bernoulliLikelihood 1 γ = γ := by
  simp [bernoulliLikelihood]

/-- Evaluation of `bernoulliLikelihood` at `y = 0`. -/
@[simp]
lemma bernoulliLikelihood_zero (γ : ℝ) : bernoulliLikelihood 0 γ = 1 - γ := by
  simp [bernoulliLikelihood]

/-- `bernoulliLikelihood y γ` is strictly positive for $y \in \{0, 1\}$ and $\gamma \in (0, 1)$. -/
lemma bernoulliLikelihood_pos {y γ : ℝ} (hy : y = 0 ∨ y = 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < bernoulliLikelihood y γ := by
  rcases hy with rfl | rfl <;> simp <;> linarith

/-- Single-step Bernoulli likelihood ratio $p(y; \gamma) / p(y; q)$ written in affine form
$y (\gamma / q) + (1 - y)((1 - \gamma) / (1 - q))$ for $y \in \{0, 1\}$. -/
noncomputable def bernoulliStepLR (y γ q : ℝ) : ℝ :=
  y * (γ / q) + (1 - y) * ((1 - γ) / (1 - q))

/-- Definitional expansion of `bernoulliStepLR`. -/
lemma bernoulliStepLR_def (y γ q : ℝ) :
    bernoulliStepLR y γ q = y * (γ / q) + (1 - y) * ((1 - γ) / (1 - q)) :=
  rfl

/-- Evaluation of `bernoulliStepLR` at `y = 1`. -/
@[simp]
lemma bernoulliStepLR_one (γ q : ℝ) : bernoulliStepLR 1 γ q = γ / q := by
  simp [bernoulliStepLR]

/-- Evaluation of `bernoulliStepLR` at `y = 0`. -/
@[simp]
lemma bernoulliStepLR_zero (γ q : ℝ) : bernoulliStepLR 0 γ q = (1 - γ) / (1 - q) := by
  simp [bernoulliStepLR]

/-- For $y \in \{0, 1\}$, `bernoulliStepLR y γ q` equals the quotient
`bernoulliLikelihood y γ / bernoulliLikelihood y q`. -/
lemma bernoulliStepLR_eq_div_likelihood {y : ℝ} (hy : y = 0 ∨ y = 1) (γ q : ℝ) :
    bernoulliStepLR y γ q = bernoulliLikelihood y γ / bernoulliLikelihood y q := by
  rcases hy with rfl | rfl <;> simp [bernoulliStepLR, bernoulliLikelihood]

/-- Nonnegativity of `bernoulliStepLR` for $y \in \{0, 1\}$, $\gamma \in [0, 1]$, and
$q \in (0, 1)$. -/
lemma bernoulliStepLR_nonneg {y γ q : ℝ} (hy : y = 0 ∨ y = 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) : 0 ≤ bernoulliStepLR y γ q := by
  rcases hy with rfl | rfl
  · simp only [bernoulliStepLR_zero]
    exact div_nonneg (sub_nonneg.mpr hγ1) (sub_pos.mpr hq1).le
  · simp only [bernoulliStepLR_one]
    exact div_nonneg hγ0 hq0.le

/-- Upper bound on `bernoulliStepLR` for $y \in \{0, 1\}$, $\gamma \in [0, 1]$, and
$q \in (0, 1)$. -/
lemma bernoulliStepLR_le_max_inv {y γ q : ℝ} (hy : y = 0 ∨ y = 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    bernoulliStepLR y γ q ≤ max q⁻¹ (1 - q)⁻¹ := by
  rcases hy with rfl | rfl
  · simp only [bernoulliStepLR_zero]
    have hle : (1 - γ) / (1 - q) ≤ (1 - q)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hq1).le) (by linarith)
    exact hle.trans (le_max_right _ _)
  · simp only [bernoulliStepLR_one]
    have hle : γ / q ≤ q⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hq0.le) hγ1
    exact hle.trans (le_max_left _ _)

/-- Exact algebraic drift identity for the expected Bernoulli likelihood ratio:
$$p \frac{\gamma}{q} + (1 - p) \frac{1 - \gamma}{1 - q} =
1 + \frac{(p - q)(\gamma - q)}{q(1 - q)}.$$ -/
lemma bernoulliStepLR_expectation_eq {p γ q : ℝ} (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0) :
    p * (γ / q) + (1 - p) * ((1 - γ) / (1 - q)) =
      1 + (p - q) * (γ - q) / (q * (1 - q)) := by
  field_simp [hq0, hq1]
  ring

/-- When $(p - q)(\gamma - q) \leq 0$ and $q \in (0, 1)$, the expected single-step likelihood
ratio is at most $1$. -/
lemma bernoulliStepLR_expectation_le_one {p γ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hdrift : (p - q) * (γ - q) ≤ 0) :
    p * (γ / q) + (1 - p) * ((1 - γ) / (1 - q)) ≤ 1 := by
  rw [bernoulliStepLR_expectation_eq hq0.ne' (sub_pos.mpr hq1).ne']
  have hden : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
  have hdiv : (p - q) * (γ - q) / (q * (1 - q)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hdrift hden.le
  linarith

end BernoulliLR

/-! ### Windowed likelihood-ratio processes and test-supermartingale property -/

section WindowProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Sequential Bernoulli likelihood-ratio product process starting at time $j$:
$$E_{j:t}(\omega) = \prod_{k = j}^{t}
\frac{p(Y_k(\omega); \gamma_{k-1}(\omega))}{p(Y_k(\omega); q)},$$
which equals $1$ whenever $t < j$. -/
noncomputable def lrWindowProcess (Y γ : ℕ → Ω → ℝ) (q : ℝ) (j t : ℕ)
    (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.Icc j t, bernoulliStepLR (Y k ω) (γ (k - 1) ω) q

/-- Definitional expansion of `lrWindowProcess`. -/
lemma lrWindowProcess_def (Y γ : ℕ → Ω → ℝ) (q : ℝ) (j t : ℕ) (ω : Ω) :
    lrWindowProcess Y γ q j t ω =
      ∏ k ∈ Finset.Icc j t, bernoulliStepLR (Y k ω) (γ (k - 1) ω) q :=
  rfl

/-- Before the start index `j`, `lrWindowProcess` equals `1`. -/
lemma lrWindowProcess_of_lt (Y γ : ℕ → Ω → ℝ) (q : ℝ) {j t : ℕ} (ht : t < j) (ω : Ω) :
    lrWindowProcess Y γ q j t ω = 1 := by
  simp [lrWindowProcess, Finset.Icc_eq_empty_of_lt ht]

/-- At `t = 0`, `lrWindowProcess` equals `1` whenever `1 ≤ j`. -/
@[simp]
lemma lrWindowProcess_zero (Y γ : ℕ → Ω → ℝ) (q : ℝ) {j : ℕ} (hj : 1 ≤ j) (ω : Ω) :
    lrWindowProcess Y γ q j 0 ω = 1 :=
  lrWindowProcess_of_lt Y γ q (Nat.lt_of_lt_of_le Nat.zero_lt_one hj) ω

/-- One-step multiplicative recurrence for `lrWindowProcess`. -/
lemma lrWindowProcess_succ (Y γ : ℕ → Ω → ℝ) (q : ℝ) (j t : ℕ) (ω : Ω) :
    lrWindowProcess Y γ q j (t + 1) ω =
      lrWindowProcess Y γ q j t ω *
        (if j ≤ t + 1 then bernoulliStepLR (Y (t + 1) ω) (γ t ω) q else 1) := by
  by_cases hjt : j ≤ t + 1
  · simp only [hjt, ↓reduceIte, lrWindowProcess]
    have hIcc : Finset.Icc j (t + 1) = insert (t + 1) (Finset.Icc j t) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : t + 1 ∉ Finset.Icc j t := by simp
    rw [hIcc, Finset.prod_insert hnotMem, mul_comm, Nat.add_sub_cancel]
  · simp only [hjt, ↓reduceIte, mul_one]
    have hlt1 : t + 1 < j := Nat.lt_of_not_ge hjt
    have hlt0 : t < j := Nat.lt_of_succ_lt hlt1
    rw [lrWindowProcess_of_lt Y γ q hlt1, lrWindowProcess_of_lt Y γ q hlt0]

/-- Pointwise nonnegativity of `lrWindowProcess`. -/
lemma lrWindowProcess_nonneg {Y γ : ℕ → Ω → ℝ} {q : ℝ} {j t : ℕ} {ω : Ω}
    (hj : 1 ≤ j) (hq0 : 0 < q) (hq1 : q < 1)
    (hY : ∀ k ≥ 1, Y k ω = 0 ∨ Y k ω = 1)
    (hγ : ∀ s, 0 ≤ γ s ω ∧ γ s ω ≤ 1) :
    0 ≤ lrWindowProcess Y γ q j t ω := by
  refine Finset.prod_nonneg fun k hk ↦ ?_
  have hk1 : 1 ≤ k := hj.trans (Finset.mem_Icc.mp hk).1
  exact bernoulliStepLR_nonneg (hY k hk1) (hγ (k - 1)).1 (hγ (k - 1)).2 hq0 hq1

/-- Pointwise exponential upper bound on `lrWindowProcess`. -/
lemma lrWindowProcess_le_pow {Y γ : ℕ → Ω → ℝ} {q : ℝ} {j : ℕ} (hj : 1 ≤ j) (t : ℕ) {ω : Ω}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hY : ∀ k ≥ 1, Y k ω = 0 ∨ Y k ω = 1)
    (hγ : ∀ s, 0 ≤ γ s ω ∧ γ s ω ≤ 1) :
    lrWindowProcess Y γ q j t ω ≤ (max q⁻¹ (1 - q)⁻¹) ^ t := by
  induction t with
  | zero => simp [lrWindowProcess_zero Y γ q hj]
  | succ t ih =>
    rw [lrWindowProcess_succ, pow_succ]
    have hM0 : 0 ≤ lrWindowProcess Y γ q j t ω := lrWindowProcess_nonneg hj hq0 hq1 hY hγ
    have hC0 : 0 ≤ max q⁻¹ (1 - q)⁻¹ := (inv_nonneg.mpr hq0.le).trans (le_max_left _ _)
    have hstep_nn :
        0 ≤ if j ≤ t + 1 then bernoulliStepLR (Y (t + 1) ω) (γ t ω) q else 1 := by
      split_ifs
      · exact bernoulliStepLR_nonneg (hY (t + 1) (Nat.succ_pos t)) (hγ t).1 (hγ t).2 hq0 hq1
      · exact zero_le_one
    have hstep : (if j ≤ t + 1 then bernoulliStepLR (Y (t + 1) ω) (γ t ω) q else 1) ≤
        max q⁻¹ (1 - q)⁻¹ := by
      split_ifs with hjt
      · exact bernoulliStepLR_le_max_inv (hY (t + 1) (Nat.succ_pos t))
          (hγ t).1 (hγ t).2 hq0 hq1
      · have h1 : (1 : ℝ) ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le
        exact h1.trans (le_max_left _ _)
    exact mul_le_mul ih hstep hstep_nn (pow_nonneg hC0 t)

/-- `lrWindowProcess` is strongly adapted to the filtration `ℱ` whenever `Y k` is
`ℱ k`-strongly measurable and `γ t` is `ℱ t`-strongly measurable. -/
theorem stronglyAdapted_lrWindowProcess {ℱ : Filtration ℕ mΩ} {Y γ : ℕ → Ω → ℝ}
    (q : ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hγ_meas : ∀ t, StronglyMeasurable[ℱ t] (γ t)) :
    StronglyAdapted ℱ (lrWindowProcess Y γ q j) := by
  intro t
  have hterm : ∀ k ∈ Finset.Icc j t,
      StronglyMeasurable[ℱ t] (fun ω ↦ bernoulliStepLR (Y k ω) (γ (k - 1) ω) q) := by
    intro k hk
    obtain ⟨hjk, hkt⟩ := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := hj.trans hjk
    have hkm : k - 1 ≤ t := by omega
    have hYk : StronglyMeasurable[ℱ t] (Y k) := (hY_meas k hk1).mono (ℱ.mono hkt)
    have hγk : StronglyMeasurable[ℱ t] (γ (k - 1)) := (hγ_meas (k - 1)).mono (ℱ.mono hkm)
    have h1 : StronglyMeasurable[ℱ t] (fun ω ↦ Y k ω * (γ (k - 1) ω * q⁻¹)) :=
      hYk.mul (hγk.mul_const q⁻¹)
    have h2 : StronglyMeasurable[ℱ t]
        (fun ω ↦ (1 - Y k ω) * ((1 - γ (k - 1) ω) * (1 - q)⁻¹)) :=
      (stronglyMeasurable_const.sub hYk).mul
        ((stronglyMeasurable_const.sub hγk).mul_const (1 - q)⁻¹)
    have hsum : StronglyMeasurable[ℱ t]
        (fun ω ↦ Y k ω * (γ (k - 1) ω * q⁻¹) + (1 - Y k ω) * ((1 - γ (k - 1) ω) * (1 - q)⁻¹)) :=
      h1.add h2
    simpa only [bernoulliStepLR, div_eq_mul_inv] using hsum
  exact Finset.stronglyMeasurable_fun_prod (Finset.Icc j t) hterm

/-- `lrWindowProcess` is integrable at every time `t` under a finite measure `P`. -/
theorem integrable_lrWindowProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {Y γ : ℕ → Ω → ℝ} {q : ℝ} {j : ℕ} (hj : 1 ≤ j) (hq0 : 0 < q) (hq1 : q < 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hγ_meas : ∀ t, StronglyMeasurable[ℱ t] (γ t))
    (hγ_mem : ∀ t, ∀ᵐ ω ∂P, 0 ≤ γ t ω ∧ γ t ω ≤ 1) (t : ℕ) :
    Integrable (lrWindowProcess Y γ q j t) P := by
  have hae_Y : ∀ᵐ ω ∂P, ∀ k ≥ 1, Y k ω = 0 ∨ Y k ω = 1 := by
    rw [ae_all_iff]
    intro k
    by_cases hk : 1 ≤ k
    · filter_upwards [hY_bin k hk] with ω hω _ using hω
    · exact Eventually.of_forall fun _ h ↦ absurd h hk
  have hae_γ : ∀ᵐ ω ∂P, ∀ s, 0 ≤ γ s ω ∧ γ s ω ≤ 1 := ae_all_iff.mpr hγ_mem
  refine Integrable.of_bound
    ((stronglyAdapted_lrWindowProcess q hj hY_meas hγ_meas t).mono (ℱ.le t)).aestronglyMeasurable
    ((max q⁻¹ (1 - q)⁻¹) ^ t) ?_
  filter_upwards [hae_Y, hae_γ] with ω hYω hγω
  rw [Real.norm_eq_abs, abs_of_nonneg (lrWindowProcess_nonneg hj hq0 hq1 hYω hγω)]
  exact lrWindowProcess_le_pow hj t hq0 hq1 hYω hγω

/-- **Core test-supermartingale theorem for sequential Bernoulli likelihood ratios**:
if $q \in (0, 1)$, $(Y_k)_{k \geq 1}$ are adapted $\{0, 1\}$-valued variables,
$(\gamma_t)_{t \geq 0}$ are predictable $[0, 1]$-valued parameters, and
$(\mathbb{E}[Y_k \mid \mathcal{F}_{k-1}] - q)(\gamma_{k-1} - q) \leq 0$ $P$-a.s. for all
$k \geq j$ ($j \geq 1$), then `lrWindowProcess Y γ q j` is a test supermartingale under `P`. -/
theorem isTestSupermartingale_lrWindowProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y γ : ℕ → Ω → ℝ} {q : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hγ_meas : ∀ t, StronglyMeasurable[ℱ t] (γ t))
    (hγ_mem : ∀ t, ∀ᵐ ω ∂P, 0 ≤ γ t ω ∧ γ t ω ≤ 1)
    (hdrift : ∀ k ≥ j, ∀ᵐ ω ∂P, (P[Y k | ℱ (k - 1)] ω - q) * (γ (k - 1) ω - q) ≤ 0) :
    IsTestSupermartingale (lrWindowProcess Y γ q j) ℱ P := by
  have hadp := stronglyAdapted_lrWindowProcess q hj hY_meas hγ_meas
  have hint : ∀ t, Integrable (lrWindowProcess Y γ q j t) P :=
    integrable_lrWindowProcess hj hq0 hq1 hY_meas hY_bin hγ_meas hγ_mem
  have hae_Y : ∀ᵐ ω ∂P, ∀ k ≥ 1, Y k ω = 0 ∨ Y k ω = 1 := by
    rw [ae_all_iff]
    intro k
    by_cases hk : 1 ≤ k
    · filter_upwards [hY_bin k hk] with ω hω _ using hω
    · exact Eventually.of_forall fun _ h ↦ absurd h hk
  have hae_γ : ∀ᵐ ω ∂P, ∀ s, 0 ≤ γ s ω ∧ γ s ω ≤ 1 := ae_all_iff.mpr hγ_mem
  have hnn : ∀ t, 0 ≤ᵐ[P] lrWindowProcess Y γ q j t := by
    intro t
    filter_upwards [hae_Y, hae_γ] with ω hYω hγω
    exact lrWindowProcess_nonneg hj hq0 hq1 hYω hγω
  refine ⟨supermartingale_nat hadp hint fun t ↦ ?_, hnn, ?_⟩
  · by_cases hjt : j ≤ t + 1
    · have hY1_int : Integrable (Y (t + 1)) P := by
        refine Integrable.of_bound
          ((hY_meas (t + 1) (Nat.succ_pos t)).mono (ℱ.le _)).aestronglyMeasurable 1 ?_
        filter_upwards [hY_bin (t + 1) (Nat.succ_pos t)] with ω hω
        rcases hω with h0 | h1
        · simp [h0]
        · simp [h1]
      let A : Ω → ℝ := fun ω ↦ γ t ω / q
      let B : Ω → ℝ := fun ω ↦ (1 - γ t ω) / (1 - q)
      have hA_meas : StronglyMeasurable[ℱ t] A := by
        simpa only [A, div_eq_mul_inv] using (hγ_meas t).mul_const q⁻¹
      have hB_meas : StronglyMeasurable[ℱ t] B := by
        have hsub : StronglyMeasurable[ℱ t] (fun ω ↦ 1 - γ t ω) :=
          stronglyMeasurable_const.sub (hγ_meas t)
        simpa only [B, div_eq_mul_inv] using hsub.mul_const (1 - q)⁻¹
      have hA_bdd : ∀ᵐ ω ∂P, ‖A ω‖ ≤ max q⁻¹ (1 - q)⁻¹ := by
        filter_upwards [hγ_mem t] with ω hγt
        have hA0 : 0 ≤ A ω := div_nonneg hγt.1 hq0.le
        rw [Real.norm_eq_abs, abs_of_nonneg hA0]
        have hle : γ t ω / q ≤ q⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr hq0.le) hγt.2
        exact hle.trans (le_max_left _ _)
      have hB_bdd : ∀ᵐ ω ∂P, ‖B ω‖ ≤ max q⁻¹ (1 - q)⁻¹ := by
        filter_upwards [hγ_mem t] with ω hγt
        have hB0 : 0 ≤ B ω := div_nonneg (sub_nonneg.mpr hγt.2) (sub_pos.mpr hq1).le
        rw [Real.norm_eq_abs, abs_of_nonneg hB0]
        have hle : (1 - γ t ω) / (1 - q) ≤ (1 - q)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hq1).le) (by linarith [hγt.1])
        exact hle.trans (le_max_right _ _)
      have hA_int : Integrable A P :=
        Integrable.of_bound (hA_meas.mono (ℱ.le t)).aestronglyMeasurable _ hA_bdd
      have hB_int : Integrable B P :=
        Integrable.of_bound (hB_meas.mono (ℱ.le t)).aestronglyMeasurable _ hB_bdd
      have hAY_int : Integrable (A * Y (t + 1)) P :=
        hY1_int.bdd_mul (hA_meas.mono (ℱ.le t)).aestronglyMeasurable hA_bdd
      have hBY_int : Integrable (B * Y (t + 1)) P :=
        hY1_int.bdd_mul (hB_meas.mono (ℱ.le t)).aestronglyMeasurable hB_bdd
      let L : Ω → ℝ := fun ω ↦ bernoulliStepLR (Y (t + 1) ω) (γ t ω) q
      have hL_eq : L = A * Y (t + 1) + (B - B * Y (t + 1)) := by
        ext ω
        simp only [L, bernoulliStepLR, A, B, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
      have hL_int : Integrable L P := by
        rw [hL_eq]
        exact hAY_int.add (hB_int.sub hBY_int)
      have hL_meas : StronglyMeasurable[ℱ (t + 1)] L := by
        have hY1 : StronglyMeasurable[ℱ (t + 1)] (Y (t + 1)) := hY_meas (t + 1) (Nat.succ_pos t)
        have hγt : StronglyMeasurable[ℱ (t + 1)] (γ t) :=
          (hγ_meas t).mono (ℱ.mono (Nat.le_succ t))
        have h1 : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Y (t + 1) ω * (γ t ω * q⁻¹)) :=
          hY1.mul (hγt.mul_const q⁻¹)
        have h2 : StronglyMeasurable[ℱ (t + 1)]
            (fun ω ↦ (1 - Y (t + 1) ω) * ((1 - γ t ω) * (1 - q)⁻¹)) :=
          (stronglyMeasurable_const.sub hY1).mul
            ((stronglyMeasurable_const.sub hγt).mul_const (1 - q)⁻¹)
        have hsum : StronglyMeasurable[ℱ (t + 1)]
            (fun ω ↦ Y (t + 1) ω * (γ t ω * q⁻¹) +
              (1 - Y (t + 1) ω) * ((1 - γ t ω) * (1 - q)⁻¹)) :=
          h1.add h2
        simpa only [L, bernoulliStepLR, div_eq_mul_inv] using hsum
      have hL_bdd : ∀ᵐ ω ∂P, ‖L ω‖ ≤ max q⁻¹ (1 - q)⁻¹ := by
        filter_upwards [hY_bin (t + 1) (Nat.succ_pos t), hγ_mem t] with ω hYω ⟨h0, h1⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (bernoulliStepLR_nonneg hYω h0 h1 hq0 hq1)]
        exact bernoulliStepLR_le_max_inv hYω h0 h1 hq0 hq1
      have hML_eq : lrWindowProcess Y γ q j (t + 1) = lrWindowProcess Y γ q j t * L := by
        ext ω
        simp only [lrWindowProcess_succ, hjt, ↓reduceIte, Pi.mul_apply, L]
      have hML_int : Integrable (lrWindowProcess Y γ q j t * L) P := by
        rw [mul_comm]
        exact (hint t).bdd_mul (hL_meas.mono (ℱ.le (t + 1))).aestronglyMeasurable hL_bdd
      have hpull_M := condExp_mul_of_stronglyMeasurable_left (hadp t) hML_int hL_int
      have hcond_L : P[L | ℱ t] ≤ᵐ[P] fun _ ↦ 1 := by
        have h1 : P[L | ℱ t] =ᵐ[P] P[A * Y (t + 1) + (B - B * Y (t + 1)) | ℱ t] := by
          rw [hL_eq]
        have h2 := condExp_add hAY_int (hB_int.sub hBY_int) (ℱ t)
        have h3 := condExp_sub hB_int hBY_int (ℱ t)
        have h4 := condExp_mul_of_stronglyMeasurable_left hA_meas hAY_int hY1_int
        have h5 := condExp_mul_of_stronglyMeasurable_left hB_meas hBY_int hY1_int
        have h6 : P[B | ℱ t] = B := condExp_of_stronglyMeasurable (ℱ.le t) hB_meas hB_int
        filter_upwards [h1, h2, h3, h4, h5, hdrift (t + 1) hjt] with ω e1 e2 e3 e4 e5 hd
        simp only [Nat.add_sub_cancel] at hd
        have heval : P[L | ℱ t] ω =
            P[Y (t + 1) | ℱ t] ω * (γ t ω / q) +
              (1 - P[Y (t + 1) | ℱ t] ω) * ((1 - γ t ω) / (1 - q)) := by
          rw [e1, e2]
          simp only [Pi.add_apply, e3, Pi.sub_apply, e4, e5, Pi.mul_apply, h6]
          simp only [A, B]
          ring
        rw [heval]
        exact bernoulliStepLR_expectation_le_one hq0 hq1 hd
      filter_upwards [hpull_M, hcond_L, hnn t] with ω hm hl hM0
      rw [hML_eq, hm, Pi.mul_apply]
      calc lrWindowProcess Y γ q j t ω * P[L | ℱ t] ω
          ≤ lrWindowProcess Y γ q j t ω * 1 := mul_le_mul_of_nonneg_left hl hM0
        _ = lrWindowProcess Y γ q j t ω := mul_one _
    · have heq : lrWindowProcess Y γ q j (t + 1) = lrWindowProcess Y γ q j t := by
        ext ω
        simp only [lrWindowProcess_succ, hjt, ↓reduceIte, mul_one]
      rw [heq]
      exact EventuallyEq.le (EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (ℱ.le t) (hadp t) (hint t)))
  · simp [lrWindowProcess_zero Y γ q hj]

/-- Corollary: `lrWindowProcess Y γ q j` is an e-process (`IsEProcess`) under the hypotheses of
`isTestSupermartingale_lrWindowProcess`. -/
theorem isEProcess_lrWindowProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y γ : ℕ → Ω → ℝ} {q : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hγ_meas : ∀ t, StronglyMeasurable[ℱ t] (γ t))
    (hγ_mem : ∀ t, ∀ᵐ ω ∂P, 0 ≤ γ t ω ∧ γ t ω ≤ 1)
    (hdrift : ∀ k ≥ j, ∀ᵐ ω ∂P, (P[Y k | ℱ (k - 1)] ω - q) * (γ (k - 1) ω - q) ≤ 0) :
    IsEProcess (lrWindowProcess Y γ q j) ℱ P :=
  (isTestSupermartingale_lrWindowProcess hj hq0 hq1 hY_meas hY_bin hγ_meas hγ_mem hdrift).isEProcess

end WindowProcess

/-! ### Shiryaev-Roberts mixture e-processes -/

section ShiryaevRobertsMixture

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Shiryaev-Roberts changepoint mixture of windowed likelihood-ratio processes:
$$E_t^{\mathrm{SR}}(\omega) = \sum_{j = 1}^{t} w_j E_{j:t}(\omega).$$ -/
noncomputable def srMixtureProcess (Y γ : ℕ → Ω → ℝ) (q : ℝ) (w : ℕ → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc 1 t, w j * lrWindowProcess Y γ q j t ω

/-- Definitional expansion of `srMixtureProcess`. -/
lemma srMixtureProcess_def (Y γ : ℕ → Ω → ℝ) (q : ℝ) (w : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    srMixtureProcess Y γ q w t ω = ∑ j ∈ Finset.Icc 1 t, w j * lrWindowProcess Y γ q j t ω :=
  rfl

/-- At `t = 0`, `srMixtureProcess` equals `0`. -/
@[simp]
lemma srMixtureProcess_zero (Y γ : ℕ → Ω → ℝ) (q : ℝ) (w : ℕ → ℝ) (ω : Ω) :
    srMixtureProcess Y γ q w 0 ω = 0 := by
  simp [srMixtureProcess]

/-- One-step update recurrence for `srMixtureProcess`:
$$E_{t+1}^{\mathrm{SR}}(\omega) = \big(E_t^{\mathrm{SR}}(\omega) + w_{t+1}\big)
\frac{p(Y_{t+1}(\omega); \gamma_t(\omega))}{p(Y_{t+1}(\omega); q)}.$$ -/
lemma srMixtureProcess_succ (Y γ : ℕ → Ω → ℝ) (q : ℝ) (w : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    srMixtureProcess Y γ q w (t + 1) ω =
      (srMixtureProcess Y γ q w t ω + w (t + 1)) *
        bernoulliStepLR (Y (t + 1) ω) (γ t ω) q := by
  rw [srMixtureProcess, srMixtureProcess]
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : t + 1 ∉ Finset.Icc 1 t := by simp
  rw [hIcc, Finset.sum_insert hnotMem]
  have htop : lrWindowProcess Y γ q (t + 1) (t + 1) ω =
      bernoulliStepLR (Y (t + 1) ω) (γ t ω) q := by
    simp only [lrWindowProcess_succ, le_rfl, ↓reduceIte,
      lrWindowProcess_of_lt Y γ q (Nat.lt_succ_self t) ω, one_mul]
  have hrest : ∑ j ∈ Finset.Icc 1 t, w j * lrWindowProcess Y γ q j (t + 1) ω =
      (∑ j ∈ Finset.Icc 1 t, w j * lrWindowProcess Y γ q j t ω) *
        bernoulliStepLR (Y (t + 1) ω) (γ t ω) q := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨_, hjt⟩ := Finset.mem_Icc.mp hj
    have hle : j ≤ t + 1 := hjt.trans (Nat.le_succ t)
    simp only [lrWindowProcess_succ, hle, ↓reduceIte, mul_assoc]
  rw [htop, hrest]
  ring

/-- **Shiryaev-Roberts weighted sum theorem (`Section 3.2.1`)**: if each windowed process
$E_{j:\cdot}$ ($j \geq 1$) is an e-process under `P` and the weights $(w_j)_{j \geq 1}$ are
nonnegative with partial sums at most $1$, then $E_t^{\mathrm{SR}} = \sum_{j=1}^t w_j E_{j:t}$
is an e-process (`IsEProcess`) under `P`. -/
theorem isEProcess_srMixtureProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {Y γ : ℕ → Ω → ℝ} {q : ℝ} {w : ℕ → ℝ}
    (hw_nn : ∀ j ≥ 1, 0 ≤ w j)
    (hw_sum : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, w j ≤ 1)
    (hE : ∀ j ≥ 1, IsEProcess (lrWindowProcess Y γ q j) ℱ P) :
    IsEProcess (srMixtureProcess Y γ q w) ℱ P := by
  have hadp : StronglyAdapted ℱ (srMixtureProcess Y γ q w) := fun t ↦ by
    refine Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 t) fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    exact ((hE j hj1).stronglyAdapted t).const_mul (w j)
  have hnn : ∀ t, 0 ≤ᵐ[P] srMixtureProcess Y γ q w t := fun t ↦ by
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 t, 0 ≤ w j * lrWindowProcess Y γ q j t ω := by
      rw [ae_all_iff]
      intro j
      by_cases hj : j ∈ Finset.Icc 1 t
      · have hj1 := (Finset.mem_Icc.mp hj).1
        filter_upwards [(hE j hj1).ae_nonneg t] with ω hω _
        exact mul_nonneg (hw_nn j hj1) hω
      · exact Eventually.of_forall fun _ h ↦ absurd h hj
    filter_upwards [hall] with ω hω
    exact Finset.sum_nonneg hω
  refine ⟨hadp, hnn, fun τ hτ ↦ ?_⟩
  let E_inf : Ω → ℝ := {x | τ x ≠ ⊤}.indicator (stoppedValue (srMixtureProcess Y γ q w) τ)
  let F : ℕ → Ω → ℝ := fun N ω ↦
    ∑ j ∈ Finset.Icc 1 N, w j * ({x | τ x ≠ ⊤}.indicator
      (stoppedValue (lrWindowProcess Y γ q j) τ) ω)
  have hE_meas : Measurable E_inf :=
    (measurable_stoppedValue_of_countable
      (fun n ↦ (hadp n).measurable.mono (ℱ.le n) le_rfl) hτ.measurable').indicator
      hτ.measurableSet_eq_top.compl
  have hae_nonneg_all : ∀ᵐ ω ∂P, ∀ j ≥ 1, ∀ n : ℕ, 0 ≤ lrWindowProcess Y γ q j n ω := by
    rw [ae_all_iff]; intro j
    by_cases hj1 : 1 ≤ j
    · have hae_j : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 ≤ lrWindowProcess Y γ q j n ω :=
        ae_all_iff.mpr fun n ↦ (hE j hj1).ae_nonneg n
      filter_upwards [hae_j] with ω hω _ n using hω n
    · exact Eventually.of_forall fun _ h ↦ absurd h hj1
  have hE_nn : 0 ≤ᵐ[P] E_inf := by
    filter_upwards [hae_nonneg_all] with ω hω
    by_cases htop : τ ω = ⊤
    · simp [E_inf, htop]
    · have hmem : ω ∈ {x | τ x ≠ ⊤} := htop
      lift τ ω to ℕ using htop with n hn
      simp only [E_inf, Set.indicator_of_mem hmem, stoppedValue_of_eq hn.symm]
      exact Finset.sum_nonneg fun j hj ↦
        mul_nonneg (hw_nn j (Finset.mem_Icc.mp hj).1) (hω j (Finset.mem_Icc.mp hj).1 n)
  have hF_evar : ∀ N : ℕ, IsEVariable (F N) P := fun N ↦
    IsEVariable.sum_mul (fun j hj ↦ hw_nn j (Finset.mem_Icc.mp hj).1) (hw_sum N)
      (fun j hj ↦ (hE j (Finset.mem_Icc.mp hj).1).isEVariable_stoppedValue_indicator hτ)
  have hF_mono : ∀ᵐ ω ∂P, Monotone (fun N ↦ ENNReal.ofReal (F N ω)) := by
    filter_upwards [hae_nonneg_all] with ω hω N₁ N₂ hN
    refine ENNReal.ofReal_le_ofReal ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hN) fun j hj _ ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    by_cases htop : τ ω = ⊤
    · simp [htop]
    · have hmem : ω ∈ {x | τ x ≠ ⊤} := htop
      lift τ ω to ℕ using htop with n hn
      simp only [Set.indicator_of_mem hmem, stoppedValue_of_eq hn.symm]
      exact mul_nonneg (hw_nn j hj1) (hω j hj1 n)
  have hE_le_sup : ∀ᵐ ω ∂P, ENNReal.ofReal (E_inf ω) ≤ ⨆ N : ℕ, ENNReal.ofReal (F N ω) := by
    filter_upwards [hae_nonneg_all] with ω hω
    by_cases htop : τ ω = ⊤
    · simp [E_inf, htop]
    · have hmem : ω ∈ {x | τ x ≠ ⊤} := htop
      lift τ ω to ℕ using htop with n hn
      have hle_Fn : E_inf ω ≤ F n ω := by
        simp only [E_inf, F, Set.indicator_of_mem hmem, stoppedValue_of_eq hn.symm]
        exact le_rfl
      exact (ENNReal.ofReal_le_ofReal hle_Fn).trans (le_iSup (fun N ↦ ENNReal.ofReal (F N ω)) n)
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (E_inf ω) ∂P ≤ 1 := by
    calc ∫⁻ ω, ENNReal.ofReal (E_inf ω) ∂P
        ≤ ∫⁻ ω, ⨆ N : ℕ, ENNReal.ofReal (F N ω) ∂P := lintegral_mono_ae hE_le_sup
      _ = ⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal (F N ω) ∂P :=
          lintegral_iSup' (fun N ↦ (hF_evar N).integrable.aemeasurable.ennreal_ofReal) hF_mono
      _ ≤ 1 := by
          refine iSup_le fun N ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hF_evar N).integrable (hF_evar N).ae_nonneg]
          exact ENNReal.ofReal_le_one.mpr (hF_evar N).integral_le_one
  have hE_int : Integrable E_inf P := by
    refine ⟨hE_meas.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    have hnorm : ∀ᵐ ω ∂P, (‖E_inf ω‖ₑ : ℝ≥0∞) = ENNReal.ofReal (E_inf ω) := by
      filter_upwards [hE_nn] with ω hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω]
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hnorm]
    exact hlint_le.trans_lt ENNReal.one_lt_top
  have hE_int_le : ∫ ω, E_inf ω ∂P ≤ 1 := by
    have h1 : ENNReal.ofReal (∫ ω, E_inf ω ∂P) ≤ ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hE_int hE_nn, ENNReal.ofReal_one]
      exact hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
  exact ⟨hE_int, hE_nn, hE_int_le⟩

end ShiryaevRobertsMixture

/-! ### Testing the model's null and the auditor's null (LR, LR-UI, SR-LR, SR-LR-UI) -/

section ConcreteEProcesses

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Option 1 for testing $H_0^{\mathrm{mod}}$ (`\ref{eq:M_LR_model}`): fixed-alternative
Bernoulli likelihood-ratio process $E_t^{\mathrm{LR}, \mathrm{mod}} = \prod_{k=1}^t
\frac{p(Y_k; q - \delta)}{p(Y_k; q)}$. -/
noncomputable def modelLRProcess (Y : ℕ → Ω → ℝ) (q δ : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  lrWindowProcess Y (fun _ _ ↦ q - δ) q 1 t ω

/-- Definitional expansion of `modelLRProcess`. -/
lemma modelLRProcess_def (Y : ℕ → Ω → ℝ) (q δ : ℝ) (t : ℕ) (ω : Ω) :
    modelLRProcess Y q δ t ω = lrWindowProcess Y (fun _ _ ↦ q - δ) q 1 t ω :=
  rfl

/-- `modelLRProcess` is a test supermartingale under $H_0^{\mathrm{mod}}$. -/
theorem isTestSupermartingale_modelLRProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {q δ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ) (hδq : δ ≤ q)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hnull : ∀ k ≥ 1, ∀ᵐ ω ∂P, q ≤ P[Y k | ℱ (k - 1)] ω) :
    IsTestSupermartingale (modelLRProcess Y q δ) ℱ P := by
  refine isTestSupermartingale_lrWindowProcess le_rfl hq0 hq1 hY_meas hY_bin
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨by linarith, by linarith⟩)
    (fun k hk ↦ ?_)
  filter_upwards [hnull k hk] with ω hω
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hω) (by linarith)

/-- `modelLRProcess` is an e-process (`IsEProcess`) under $H_0^{\mathrm{mod}}$. -/
theorem isEProcess_modelLRProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {q δ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ) (hδq : δ ≤ q)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hnull : ∀ k ≥ 1, ∀ᵐ ω ∂P, q ≤ P[Y k | ℱ (k - 1)] ω) :
    IsEProcess (modelLRProcess Y q δ) ℱ P :=
  (isTestSupermartingale_modelLRProcess hq0 hq1 hδ0 hδq hY_meas hY_bin hnull).isEProcess

/-- Option 2 for testing $H_0^{\mathrm{mod}}$ (`\ref{eq:M_LR_a_model}`): Universal Inference
likelihood-ratio process $E_t^{\mathrm{LR\text{-}UI}, \mathrm{mod}} = \prod_{k=1}^t
\frac{p(Y_k; \hat{\gamma}_{k-1}^{\mathrm{mod}})}{p(Y_k; q)}$. -/
noncomputable def modelLRUIProcess (Y γHatMod : ℕ → Ω → ℝ) (q : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  lrWindowProcess Y γHatMod q 1 t ω

/-- Definitional expansion of `modelLRUIProcess`. -/
lemma modelLRUIProcess_def (Y γHatMod : ℕ → Ω → ℝ) (q : ℝ) (t : ℕ) (ω : Ω) :
    modelLRUIProcess Y γHatMod q t ω = lrWindowProcess Y γHatMod q 1 t ω :=
  rfl

/-- `modelLRUIProcess` is a test supermartingale under $H_0^{\mathrm{mod}}$ whenever
$\hat{\gamma}_{t}^{\mathrm{mod}} \in [0, q]$ is $\mathcal{F}_t$-measurable. -/
theorem isTestSupermartingale_modelLRUIProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y γHatMod : ℕ → Ω → ℝ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hγ_meas : ∀ t, StronglyMeasurable[ℱ t] (γHatMod t))
    (hγ_mem : ∀ t, ∀ᵐ ω ∂P, 0 ≤ γHatMod t ω ∧ γHatMod t ω ≤ q)
    (hnull : ∀ k ≥ 1, ∀ᵐ ω ∂P, q ≤ P[Y k | ℱ (k - 1)] ω) :
    IsTestSupermartingale (modelLRUIProcess Y γHatMod q) ℱ P := by
  refine isTestSupermartingale_lrWindowProcess le_rfl hq0 hq1 hY_meas hY_bin hγ_meas
    (fun t ↦ by
      filter_upwards [hγ_mem t] with ω ⟨h0, hq⟩
      exact ⟨h0, hq.trans hq1.le⟩)
    (fun k hk ↦ ?_)
  filter_upwards [hnull k hk, hγ_mem (k - 1)] with ω hp ⟨_, hγq⟩
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (sub_nonpos.mpr hγq)

/-- `modelLRUIProcess` is an e-process (`IsEProcess`) under $H_0^{\mathrm{mod}}$. -/
theorem isEProcess_modelLRUIProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y γHatMod : ℕ → Ω → ℝ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hγ_meas : ∀ t, StronglyMeasurable[ℱ t] (γHatMod t))
    (hγ_mem : ∀ t, ∀ᵐ ω ∂P, 0 ≤ γHatMod t ω ∧ γHatMod t ω ≤ q)
    (hnull : ∀ k ≥ 1, ∀ᵐ ω ∂P, q ≤ P[Y k | ℱ (k - 1)] ω) :
    IsEProcess (modelLRUIProcess Y γHatMod q) ℱ P :=
  (isTestSupermartingale_modelLRUIProcess hq0 hq1 hY_meas hY_bin hγ_meas hγ_mem hnull).isEProcess

/-- Option 3 for testing $H_0^{\mathrm{mod}}$ (`Section 3.2.1`): Shiryaev-Roberts fixed-alternative
likelihood-ratio e-process $E_t^{\mathrm{SR\text{-}LR}, \mathrm{mod}} =
\sum_{j=1}^t w_j E_{j:t}^{\mathrm{LR}, \mathrm{mod}}$. -/
noncomputable def modelSRLRProcess (Y : ℕ → Ω → ℝ) (q δ : ℝ) (w : ℕ → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  srMixtureProcess Y (fun _ _ ↦ q - δ) q w t ω

/-- Definitional expansion of `modelSRLRProcess`. -/
lemma modelSRLRProcess_def (Y : ℕ → Ω → ℝ) (q δ : ℝ) (w : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    modelSRLRProcess Y q δ w t ω = srMixtureProcess Y (fun _ _ ↦ q - δ) q w t ω :=
  rfl

/-- `modelSRLRProcess` is an e-process (`IsEProcess`) under $H_0^{\mathrm{mod}}$. -/
theorem isEProcess_modelSRLRProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {q δ : ℝ} {w : ℕ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ) (hδq : δ ≤ q)
    (hw_nn : ∀ j ≥ 1, 0 ≤ w j)
    (hw_sum : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, w j ≤ 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hnull : ∀ k ≥ 1, ∀ᵐ ω ∂P, q ≤ P[Y k | ℱ (k - 1)] ω) :
    IsEProcess (modelSRLRProcess Y q δ w) ℱ P := by
  refine isEProcess_srMixtureProcess hw_nn hw_sum fun j hj ↦ ?_
  refine isEProcess_lrWindowProcess hj hq0 hq1 hY_meas hY_bin
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨by linarith, by linarith⟩)
    (fun k hk ↦ ?_)
  filter_upwards [hnull k (hj.trans hk)] with ω hω
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hω) (by linarith)

/-- Option 4 for testing $H_0^{\mathrm{mod}}$ (`Section 3.2.1`): Shiryaev-Roberts Universal
Inference e-process $E_t^{\mathrm{SR\text{-}LR\text{-}UI}, \mathrm{mod}} =
\sum_{j=1}^t w_j E_{j:t}^{\mathrm{LR\text{-}UI}, \mathrm{mod}}$. -/
noncomputable def modelSRLRUIProcess (Y γHatMod : ℕ → Ω → ℝ) (q : ℝ) (w : ℕ → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  srMixtureProcess Y γHatMod q w t ω

/-- Definitional expansion of `modelSRLRUIProcess`. -/
lemma modelSRLRUIProcess_def (Y γHatMod : ℕ → Ω → ℝ) (q : ℝ) (w : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    modelSRLRUIProcess Y γHatMod q w t ω = srMixtureProcess Y γHatMod q w t ω :=
  rfl

/-- `modelSRLRUIProcess` is an e-process (`IsEProcess`) under $H_0^{\mathrm{mod}}$. -/
theorem isEProcess_modelSRLRUIProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y γHatMod : ℕ → Ω → ℝ} {q : ℝ} {w : ℕ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hw_nn : ∀ j ≥ 1, 0 ≤ w j)
    (hw_sum : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, w j ≤ 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hγ_meas : ∀ t, StronglyMeasurable[ℱ t] (γHatMod t))
    (hγ_mem : ∀ t, ∀ᵐ ω ∂P, 0 ≤ γHatMod t ω ∧ γHatMod t ω ≤ q)
    (hnull : ∀ k ≥ 1, ∀ᵐ ω ∂P, q ≤ P[Y k | ℱ (k - 1)] ω) :
    IsEProcess (modelSRLRUIProcess Y γHatMod q w) ℱ P := by
  refine isEProcess_srMixtureProcess hw_nn hw_sum fun j hj ↦ ?_
  refine isEProcess_lrWindowProcess hj hq0 hq1 hY_meas hY_bin hγ_meas
    (fun t ↦ by
      filter_upwards [hγ_mem t] with ω ⟨h0, hq⟩
      exact ⟨h0, hq.trans hq1.le⟩)
    (fun k hk ↦ ?_)
  filter_upwards [hnull k (hj.trans hk), hγ_mem (k - 1)] with ω hp ⟨_, hγq⟩
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (sub_nonpos.mpr hγq)

/-- Option 1 for testing $H_0^{\mathrm{aud}, m}$ (`\ref{eq:M_LR_auditor}`): fixed-alternative
Bernoulli likelihood-ratio process starting at budget time $m$, equal to $1$ for $t < m$ and
$\prod_{k=m}^t \frac{p(Y_k; q + \delta')}{p(Y_k; q)}$ for $t \geq m$. -/
noncomputable def auditorLRProcess (Y : ℕ → Ω → ℝ) (q δ' : ℝ) (m t : ℕ) (ω : Ω) : ℝ :=
  lrWindowProcess Y (fun _ _ ↦ q + δ') q m t ω

/-- Definitional expansion of `auditorLRProcess`. -/
lemma auditorLRProcess_def (Y : ℕ → Ω → ℝ) (q δ' : ℝ) (m t : ℕ) (ω : Ω) :
    auditorLRProcess Y q δ' m t ω = lrWindowProcess Y (fun _ _ ↦ q + δ') q m t ω :=
  rfl

/-- Before budget time `m`, `auditorLRProcess` equals `1`. -/
lemma auditorLRProcess_of_lt (Y : ℕ → Ω → ℝ) (q δ' : ℝ) {m t : ℕ} (ht : t < m) (ω : Ω) :
    auditorLRProcess Y q δ' m t ω = 1 :=
  lrWindowProcess_of_lt Y _ q ht ω

/-- `auditorLRProcess` is a test supermartingale under $H_0^{\mathrm{aud}, m}$. -/
theorem isTestSupermartingale_auditorLRProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {q δ' : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ') (hδ1 : q + δ' ≤ 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hnull : ∀ k ≥ m, ∀ᵐ ω ∂P, P[Y k | ℱ (k - 1)] ω ≤ q) :
    IsTestSupermartingale (auditorLRProcess Y q δ' m) ℱ P := by
  refine isTestSupermartingale_lrWindowProcess hm hq0 hq1 hY_meas hY_bin
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨by linarith, hδ1⟩)
    (fun k hk ↦ ?_)
  filter_upwards [hnull k hk] with ω hω
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hω) (by linarith)

/-- `auditorLRProcess` is an e-process (`IsEProcess`) under $H_0^{\mathrm{aud}, m}$. -/
theorem isEProcess_auditorLRProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {q δ' : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ') (hδ1 : q + δ' ≤ 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hnull : ∀ k ≥ m, ∀ᵐ ω ∂P, P[Y k | ℱ (k - 1)] ω ≤ q) :
    IsEProcess (auditorLRProcess Y q δ' m) ℱ P :=
  (isTestSupermartingale_auditorLRProcess hm hq0 hq1 hδ0 hδ1 hY_meas hY_bin hnull).isEProcess

/-- Option 2 for testing $H_0^{\mathrm{aud}, m}$ (`Section 3.2.2`): Universal Inference
likelihood-ratio process starting at budget time $m$, equal to $1$ for $t < m$ and
$\prod_{k=m}^t \frac{p(Y_k; \hat{\gamma}_{k-1}^{\mathrm{aud}})}{p(Y_k; q)}$ for $t \geq m$. -/
noncomputable def auditorLRUIProcess (Y γHatAud : ℕ → Ω → ℝ) (q : ℝ) (m t : ℕ) (ω : Ω) : ℝ :=
  lrWindowProcess Y γHatAud q m t ω

/-- Definitional expansion of `auditorLRUIProcess`. -/
lemma auditorLRUIProcess_def (Y γHatAud : ℕ → Ω → ℝ) (q : ℝ) (m t : ℕ) (ω : Ω) :
    auditorLRUIProcess Y γHatAud q m t ω = lrWindowProcess Y γHatAud q m t ω :=
  rfl

/-- Before budget time `m`, `auditorLRUIProcess` equals `1`. -/
lemma auditorLRUIProcess_of_lt (Y γHatAud : ℕ → Ω → ℝ) (q : ℝ) {m t : ℕ} (ht : t < m) (ω : Ω) :
    auditorLRUIProcess Y γHatAud q m t ω = 1 :=
  lrWindowProcess_of_lt Y _ q ht ω

/-- `auditorLRUIProcess` is a test supermartingale under $H_0^{\mathrm{aud}, m}$ whenever
$\hat{\gamma}_{t}^{\mathrm{aud}} \in [q, 1]$ is $\mathcal{F}_t$-measurable. -/
theorem isTestSupermartingale_auditorLRUIProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y γHatAud : ℕ → Ω → ℝ} {q : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hγ_meas : ∀ t, StronglyMeasurable[ℱ t] (γHatAud t))
    (hγ_mem : ∀ t, ∀ᵐ ω ∂P, q ≤ γHatAud t ω ∧ γHatAud t ω ≤ 1)
    (hnull : ∀ k ≥ m, ∀ᵐ ω ∂P, P[Y k | ℱ (k - 1)] ω ≤ q) :
    IsTestSupermartingale (auditorLRUIProcess Y γHatAud q m) ℱ P := by
  refine isTestSupermartingale_lrWindowProcess hm hq0 hq1 hY_meas hY_bin hγ_meas
    (fun t ↦ by
      filter_upwards [hγ_mem t] with ω ⟨hq, h1⟩
      exact ⟨hq0.le.trans hq, h1⟩)
    (fun k hk ↦ ?_)
  filter_upwards [hnull k hk, hγ_mem (k - 1)] with ω hp ⟨hqγ, _⟩
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (sub_nonneg.mpr hqγ)

/-- `auditorLRUIProcess` is an e-process (`IsEProcess`) under $H_0^{\mathrm{aud}, m}$. -/
theorem isEProcess_auditorLRUIProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y γHatAud : ℕ → Ω → ℝ} {q : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hγ_meas : ∀ t, StronglyMeasurable[ℱ t] (γHatAud t))
    (hγ_mem : ∀ t, ∀ᵐ ω ∂P, q ≤ γHatAud t ω ∧ γHatAud t ω ≤ 1)
    (hnull : ∀ k ≥ m, ∀ᵐ ω ∂P, P[Y k | ℱ (k - 1)] ω ≤ q) :
    IsEProcess (auditorLRUIProcess Y γHatAud q m) ℱ P :=
  (isTestSupermartingale_auditorLRUIProcess hm hq0 hq1 hY_meas hY_bin hγ_meas hγ_mem
    hnull).isEProcess

end ConcreteEProcesses

/-! ### Exponentially Weighted Averaging Forecaster (EWAF) adaptive predictor -/

section EWAF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Unnormalized multiplicative weight factor
$u_{t-1, b} \exp(\lambda \log (p(y; q_b) / p(y; q)))$ in the EWAF update (`Appendix C`). -/
noncomputable def ewafUnnormWeight {B : ℕ} (grid : Fin B → ℝ) (q lam y : ℝ)
    (u : Fin B → ℝ) (b : Fin B) : ℝ :=
  u b * Real.exp (lam * Real.log (bernoulliStepLR y (grid b) q))

/-- Normalized EWAF weight vector at step `t` given previous weights `u` and outcome `y`. -/
noncomputable def ewafStepWeights {B : ℕ} (grid : Fin B → ℝ) (q lam y : ℝ)
    (u : Fin B → ℝ) (b : Fin B) : ℝ :=
  ewafUnnormWeight grid q lam y u b / ∑ b' : Fin B, ewafUnnormWeight grid q lam y u b'

/-- Sequential EWAF weight trajectory $(u_{t, b})_{t \geq 0}$ starting from initial probability
weights $u_0$ on `Fin B`. -/
noncomputable def ewafWeights {B : ℕ} (grid : Fin B → ℝ) (q lam : ℝ) (u₀ : Fin B → ℝ)
    (Y : ℕ → Ω → ℝ) : ℕ → Ω → Fin B → ℝ
  | 0, _ => u₀
  | t + 1, ω => ewafStepWeights grid q lam (Y (t + 1) ω) (ewafWeights grid q lam u₀ Y t ω)

/-- EWAF adaptive probability estimator $\hat{\gamma}_t = \sum_{b=1}^B u_{t, b} q_b$
(`Appendix C`). -/
noncomputable def ewafPredictor {B : ℕ} (grid : Fin B → ℝ) (q lam : ℝ) (u₀ : Fin B → ℝ)
    (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ b : Fin B, ewafWeights grid q lam u₀ Y t ω b * grid b

/-- Every EWAF weight `ewafWeights grid q lam u₀ Y t ω b` is nonnegative whenever `u₀` has
nonnegative entries. -/
lemma ewafWeights_nonneg {B : ℕ} (grid : Fin B → ℝ) (q lam : ℝ) {u₀ : Fin B → ℝ}
    (hu₀ : ∀ b, 0 ≤ u₀ b) (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (b : Fin B) :
    0 ≤ ewafWeights grid q lam u₀ Y t ω b := by
  induction t generalizing b with
  | zero => exact hu₀ b
  | succ t ih =>
    simp only [ewafWeights, ewafStepWeights, ewafUnnormWeight]
    refine div_nonneg (mul_nonneg (ih b) (Real.exp_pos _).le) ?_
    exact Finset.sum_nonneg fun b' _ ↦ mul_nonneg (ih b') (Real.exp_pos _).le

/-- The EWAF weights at every step `t` sum to `1` whenever `u₀` is a probability vector on
`Fin B`. -/
lemma ewafWeights_sum_eq_one {B : ℕ} (grid : Fin B → ℝ) (q lam : ℝ) {u₀ : Fin B → ℝ}
    (hu₀_nn : ∀ b, 0 ≤ u₀ b) (hu₀_sum : ∑ b : Fin B, u₀ b = 1)
    (Y : ℕ → Ω → ℝ) (ω : Ω) (t : ℕ) :
    ∑ b : Fin B, ewafWeights grid q lam u₀ Y t ω b = 1 := by
  induction t with
  | zero => exact hu₀_sum
  | succ t ih =>
    have hden_pos : 0 < ∑ b' : Fin B,
        ewafUnnormWeight grid q lam (Y (t + 1) ω) (ewafWeights grid q lam u₀ Y t ω) b' := by
      have hex : ∃ b₀ : Fin B, 0 < ewafWeights grid q lam u₀ Y t ω b₀ := by
        by_contra! hall
        have hle : ∑ b : Fin B, ewafWeights grid q lam u₀ Y t ω b ≤ 0 :=
          Finset.sum_nonpos fun b _ ↦ hall b
        linarith
      obtain ⟨b₀, hb₀⟩ := hex
      simp only [ewafUnnormWeight]
      have hterm_pos : 0 < ewafWeights grid q lam u₀ Y t ω b₀ *
          Real.exp (lam * Real.log (bernoulliStepLR (Y (t + 1) ω) (grid b₀) q)) :=
        mul_pos hb₀ (Real.exp_pos _)
      exact hterm_pos.trans_le (Finset.single_le_sum
        (f := fun b' ↦ ewafWeights grid q lam u₀ Y t ω b' *
          Real.exp (lam * Real.log (bernoulliStepLR (Y (t + 1) ω) (grid b') q)))
        (fun b' _ ↦ mul_nonneg (ewafWeights_nonneg grid q lam hu₀_nn Y t ω b')
          (Real.exp_pos _).le)
        (Finset.mem_univ b₀))
    simp only [ewafWeights, ewafStepWeights, ← Finset.sum_div]
    exact div_self hden_pos.ne'

/-- When every grid point lies in `(a, b)`, the EWAF predictor lies in `(a, b)`. -/
theorem ewafPredictor_mem_Ioo {B : ℕ} {grid : Fin B → ℝ} {a b : ℝ} (q lam : ℝ) {u₀ : Fin B → ℝ}
    (hu₀_nn : ∀ i, 0 ≤ u₀ i) (hu₀_sum : ∑ i : Fin B, u₀ i = 1)
    (hgrid_a : ∀ i, a < grid i) (hgrid_b : ∀ i, grid i < b)
    (Y : ℕ → Ω → ℝ) (ω : Ω) (t : ℕ) :
    a < ewafPredictor grid q lam u₀ Y t ω ∧ ewafPredictor grid q lam u₀ Y t ω < b := by
  have hsum1 : ∑ i : Fin B, ewafWeights grid q lam u₀ Y t ω i = 1 :=
    ewafWeights_sum_eq_one grid q lam hu₀_nn hu₀_sum Y ω t
  have hex : ∃ i₀ : Fin B, 0 < ewafWeights grid q lam u₀ Y t ω i₀ := by
    by_contra! hall
    have hle : ∑ i : Fin B, ewafWeights grid q lam u₀ Y t ω i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨?_, ?_⟩
  · have hlt : ∑ i : Fin B, ewafWeights grid q lam u₀ Y t ω i * a <
        ∑ i : Fin B, ewafWeights grid q lam u₀ Y t ω i * grid i :=
      Finset.sum_lt_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_left (hgrid_a i).le
          (ewafWeights_nonneg grid q lam hu₀_nn Y t ω i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hgrid_a i₀) hi₀⟩
    rwa [← Finset.sum_mul, hsum1, one_mul] at hlt
  · have hlt : ∑ i : Fin B, ewafWeights grid q lam u₀ Y t ω i * grid i <
        ∑ i : Fin B, ewafWeights grid q lam u₀ Y t ω i * b :=
      Finset.sum_lt_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_left (hgrid_b i).le
          (ewafWeights_nonneg grid q lam hu₀_nn Y t ω i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hgrid_b i₀) hi₀⟩
    rwa [← Finset.sum_mul, hsum1, one_mul] at hlt

/-- Predictability of the EWAF predictor: `ewafPredictor grid q lam u₀ Y t` is
`ℱ t`-strongly measurable whenever `Y k` is `ℱ k`-strongly measurable for `1 ≤ k ≤ t`. -/
theorem stronglyMeasurable_ewafPredictor {ℱ : Filtration ℕ mΩ} {B : ℕ}
    (grid : Fin B → ℝ) (q lam : ℝ) (u₀ : Fin B → ℝ) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (ewafPredictor grid q lam u₀ Y t) := by
  have hw_meas : ∀ s b, StronglyMeasurable[ℱ s] (fun ω ↦ ewafWeights grid q lam u₀ Y s ω b) := by
    intro s
    induction s with
    | zero => intro b; exact stronglyMeasurable_const
    | succ s ih =>
      intro b
      have hYs : StronglyMeasurable[ℱ (s + 1)] (Y (s + 1)) := hY_meas (s + 1) (Nat.succ_pos s)
      have hunnorm : ∀ b', StronglyMeasurable[ℱ (s + 1)]
          (fun ω ↦ ewafUnnormWeight grid q lam (Y (s + 1) ω)
            (ewafWeights grid q lam u₀ Y s ω) b') := by
        intro b'
        have hw_s : StronglyMeasurable[ℱ (s + 1)]
            (fun ω ↦ ewafWeights grid q lam u₀ Y s ω b') :=
          (ih b').mono (ℱ.mono (Nat.le_succ s))
        have hstep : StronglyMeasurable[ℱ (s + 1)]
            (fun ω ↦ bernoulliStepLR (Y (s + 1) ω) (grid b') q) := by
          unfold bernoulliStepLR
          have h1 : StronglyMeasurable[ℱ (s + 1)]
              (fun ω ↦ Y (s + 1) ω * (grid b' / q)) := hYs.mul_const _
          have h2 : StronglyMeasurable[ℱ (s + 1)]
              (fun ω ↦ (1 - Y (s + 1) ω) * ((1 - grid b') / (1 - q))) :=
            (stronglyMeasurable_const.sub hYs).mul_const _
          exact h1.add h2
        have hlog : StronglyMeasurable[ℱ (s + 1)]
            (fun ω ↦ lam * Real.log (bernoulliStepLR (Y (s + 1) ω) (grid b') q)) :=
          ((Real.measurable_log.comp hstep.measurable).stronglyMeasurable).const_mul lam
        exact hw_s.mul (Real.continuous_exp.comp_stronglyMeasurable hlog)
      unfold ewafWeights ewafStepWeights
      exact (hunnorm b).div (Finset.stronglyMeasurable_fun_sum Finset.univ fun b' _ ↦ hunnorm b')
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦ (hw_meas t b).mul_const (grid b)

/-- End-to-end guarantee (`Appendix C`): `modelLRUIProcess` driven by the EWAF forecaster over a
grid $\mathcal{Q}_1^{\mathrm{mod}} \subset (0, q)$ is an e-process under $H_0^{\mathrm{mod}}$. -/
theorem isEProcess_modelLRUIProcess_ewaf {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ} {grid : Fin B → ℝ} {q lam : ℝ} {u₀ : Fin B → ℝ}
    {Y : ℕ → Ω → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hu₀_nn : ∀ b, 0 ≤ u₀ b) (hu₀_sum : ∑ b : Fin B, u₀ b = 1)
    (hgrid0 : ∀ b, 0 < grid b) (hgridq : ∀ b, grid b < q)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hnull : ∀ k ≥ 1, ∀ᵐ ω ∂P, q ≤ P[Y k | ℱ (k - 1)] ω) :
    IsEProcess (modelLRUIProcess Y (ewafPredictor grid q lam u₀ Y) q) ℱ P := by
  refine isEProcess_modelLRUIProcess hq0 hq1 hY_meas hY_bin
    (stronglyMeasurable_ewafPredictor grid q lam u₀ hY_meas)
    (fun t ↦ Eventually.of_forall fun ω ↦ ?_) hnull
  have hmem := ewafPredictor_mem_Ioo q lam hu₀_nn hu₀_sum hgrid0 hgridq Y ω t
  exact ⟨hmem.1.le, hmem.2.le⟩

/-- End-to-end guarantee (`Appendix C`): `modelSRLRUIProcess` driven by the EWAF forecaster over a
grid $\mathcal{Q}_1^{\mathrm{mod}} \subset (0, q)$ is an e-process under $H_0^{\mathrm{mod}}$. -/
theorem isEProcess_modelSRLRUIProcess_ewaf {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ} {grid : Fin B → ℝ} {q lam : ℝ} {u₀ : Fin B → ℝ}
    {w : ℕ → ℝ} {Y : ℕ → Ω → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hw_nn : ∀ j ≥ 1, 0 ≤ w j)
    (hw_sum : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, w j ≤ 1)
    (hu₀_nn : ∀ b, 0 ≤ u₀ b) (hu₀_sum : ∑ b : Fin B, u₀ b = 1)
    (hgrid0 : ∀ b, 0 < grid b) (hgridq : ∀ b, grid b < q)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hnull : ∀ k ≥ 1, ∀ᵐ ω ∂P, q ≤ P[Y k | ℱ (k - 1)] ω) :
    IsEProcess (modelSRLRUIProcess Y (ewafPredictor grid q lam u₀ Y) q w) ℱ P := by
  refine isEProcess_modelSRLRUIProcess hq0 hq1 hw_nn hw_sum hY_meas hY_bin
    (stronglyMeasurable_ewafPredictor grid q lam u₀ hY_meas)
    (fun t ↦ Eventually.of_forall fun ω ↦ ?_) hnull
  have hmem := ewafPredictor_mem_Ioo q lam hu₀_nn hu₀_sum hgrid0 hgridq Y ω t
  exact ⟨hmem.1.le, hmem.2.le⟩

/-- End-to-end guarantee (`Appendix C`): `auditorLRUIProcess` driven by the EWAF forecaster over a
grid $\mathcal{Q}_1^{\mathrm{aud}} \subset (q, 1)$ is an e-process under $H_0^{\mathrm{aud}, m}$. -/
theorem isEProcess_auditorLRUIProcess_ewaf {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ} {grid : Fin B → ℝ} {q lam : ℝ} {u₀ : Fin B → ℝ}
    {Y : ℕ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hu₀_nn : ∀ b, 0 ≤ u₀ b) (hu₀_sum : ∑ b : Fin B, u₀ b = 1)
    (hgridq : ∀ b, q < grid b) (hgrid1 : ∀ b, grid b < 1)
    (hY_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k))
    (hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂P, Y k ω = 0 ∨ Y k ω = 1)
    (hnull : ∀ k ≥ m, ∀ᵐ ω ∂P, P[Y k | ℱ (k - 1)] ω ≤ q) :
    IsEProcess (auditorLRUIProcess Y (ewafPredictor grid q lam u₀ Y) q m) ℱ P := by
  refine isEProcess_auditorLRUIProcess hm hq0 hq1 hY_meas hY_bin
    (stronglyMeasurable_ewafPredictor grid q lam u₀ hY_meas)
    (fun t ↦ Eventually.of_forall fun ω ↦ ?_) hnull
  have hmem := ewafPredictor_mem_Ioo q lam hu₀_nn hu₀_sum hgridq hgrid1 Y ω t
  exact ⟨hmem.1.le, hmem.2.le⟩

end EWAF

end Papers.arxiv_2605_07002
