module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Erkao Bao, Linqi Song, "A UCB
   Bandit Algorithm for General ML-Based Estimators", arXiv:2601.01061 (v1),
   https://arxiv.org/abs/2601.01061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01061.BanditAlgorithm

/-!
# Regret Analysis of ML-UCB and $\psi$-UCB and Concrete Gaussian Bandit Instantiation

This module formalizes Section 6 (Theorem 6.1, `\label{thm: main}` and all steps of its proof),
Section 4 (Theorem 4.5, $\psi$-UCB regret bound), and a concrete non-degenerate two-armed Gaussian
bandit instantiation from Yajing Liu, Erkao Bao, and Linqi Song, *"A UCB Bandit Algorithm for
General ML-Based Estimators"* (`arXiv:2601.01061v1`):

1. **Section 6 proof steps and main regret bound (Theorem 6.1)** (`ml_ucb.tex`, Section 6):
   - *Three Conditions Lemma* (lines 390–405): `ucb_lt_best_of_three_conditions`,
     `not_selected_of_three_conditions`.
   - *Bounding Condition (1)* (lines 408–412): `condition_one_fail_prob_le_exp`,
     `condition_one_fail_prob_le_inv_cube`.
   - *Bounding Condition (2)* (lines 413–417): `condition_two_fail_prob_le_exp`,
     `condition_two_fail_prob_le_inv_cube`.
   - *Bounding Condition (3)* (lines 418–432): `mlUCBThreshold`, `rpow_ge_of_ge_mlUCBThreshold`,
     `rpow_gt_of_gt_mlUCBThreshold`, `three_mul_log_le_fenchelLegendre_of_ge_mlUCBThreshold`,
     `three_mul_log_lt_fenchelLegendre_of_gt_mlUCBThreshold`,
     `mlUCBBuffer_le_half_gap`, `mlUCBBuffer_lt_half_gap`.
   - *Expected pull-count and pseudo-regret bounds* (lines 366–370, 433–438):
     `expected_pullCount_le_mlUCBThreshold`, `mlUCB_pseudoRegret_le`,
     `mlUCB_pseudoRegret_le_add_five_mul`.
2. **Theorem 4.5 ($\psi$-UCB regret bound)** (`ml_ucb.tex`, Section 4, lines 293–297):
   `psiUCB_pseudoRegret_le` and `psiUCB_pseudoRegret_le_add_five_mul`.
3. **Intended-domain non-vacuity on a genuine Gaussian multi-armed bandit**:
   `gaussianBandit_mlUCB_pseudoRegret_le`.

## Main declarations

* `Papers.arxiv_2601_01061.ucb_lt_best_of_three_conditions`
* `Papers.arxiv_2601_01061.not_selected_of_three_conditions`
* `Papers.arxiv_2601_01061.condition_one_fail_prob_le_exp`
* `Papers.arxiv_2601_01061.condition_one_fail_prob_le_inv_cube`
* `Papers.arxiv_2601_01061.condition_two_fail_prob_le_exp`
* `Papers.arxiv_2601_01061.condition_two_fail_prob_le_inv_cube`
* `Papers.arxiv_2601_01061.mlUCBThreshold`
* `Papers.arxiv_2601_01061.rpow_gt_of_gt_mlUCBThreshold`
* `Papers.arxiv_2601_01061.mlUCBBuffer_le_half_gap`
* `Papers.arxiv_2601_01061.mlUCBBuffer_lt_half_gap`
* `Papers.arxiv_2601_01061.expected_pullCount_le_mlUCBThreshold`
* `Papers.arxiv_2601_01061.mlUCB_pseudoRegret_le`
* `Papers.arxiv_2601_01061.mlUCB_pseudoRegret_le_add_five_mul`
* `Papers.arxiv_2601_01061.psiUCB_pseudoRegret_le`
* `Papers.arxiv_2601_01061.psiUCB_pseudoRegret_le_add_five_mul`
* `Papers.arxiv_2601_01061.gaussianBandit_mlUCB_pseudoRegret_le`

## Source correspondence

* `ml_ucb.tex` (`arXiv:2601.01061v1`):
  - Section 4, Theorem 4.5 (lines 293–297): `psiUCB_pseudoRegret_le`,
    `psiUCB_pseudoRegret_le_add_five_mul`.
  - Section 6, Theorem 6.1 (`\label{thm: main}`, lines 366–438):
    `ucb_lt_best_of_three_conditions`, `not_selected_of_three_conditions`,
    `condition_one_fail_prob_le_exp`, `condition_one_fail_prob_le_inv_cube`,
    `condition_two_fail_prob_le_exp`, `condition_two_fail_prob_le_inv_cube`,
    `mlUCBThreshold`, `rpow_gt_of_gt_mlUCBThreshold`,
    `three_mul_log_le_fenchelLegendre_of_ge_mlUCBThreshold`,
    `mlUCBBuffer_le_half_gap`, `mlUCBBuffer_lt_half_gap`,
    `expected_pullCount_le_mlUCBThreshold`, `mlUCB_pseudoRegret_le`,
    `mlUCB_pseudoRegret_le_add_five_mul`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01061

/-! ### 1. Section 6: Proof of Theorem 6.1 (Three Conditions and Regret Bound) -/

section RegretProof

variable {A Ω : Type*}

/-- **Three Conditions Lemma — Score Inequality** (`ml_ucb.tex`, Section 6, lines 390–404):
If at step $t$ and state $\omega$:
1. $\hat{E}_{j_0, T_{j_0}(t-1)}(\omega) > \mu_{j_0} - \epsilon_{j_0, t}(\omega)$ (best arm is not
   underestimated),
2. $\hat{E}_{j, T_j(t-1)}(\omega) < \mu_j + \epsilon_{j, t}(\omega)$ ($j$-th arm is not
   overestimated), and
3. $\Delta_j \ge 2 \epsilon_{j, t}(\omega)$ (in particular when $\Delta_j > 2 \epsilon_{j, t}$),
then $\mathrm{UCB}_{j, t}(\omega) < \mathrm{UCB}_{j_0, t}(\omega)$. -/
theorem ucb_lt_best_of_three_conditions [DecidableEq A]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {I : ℕ → Ω → A}
    {j₀ j : A} {t : ℕ} {ω : Ω}
    (h1 : μ j₀ - mlUCBBuffer ψ j₀ (pullCount (I · ω) j₀ (t - 1)) t <
      E j₀ (pullCount (I · ω) j₀ (t - 1)) ω)
    (h2 : E j (pullCount (I · ω) j (t - 1)) ω <
      μ j + mlUCBBuffer ψ j (pullCount (I · ω) j (t - 1)) t)
    (h3 : 2 * mlUCBBuffer ψ j (pullCount (I · ω) j (t - 1)) t ≤ suboptimalityGap μ j₀ j) :
    mlUCBScore E ψ I j t ω < mlUCBScore E ψ I j₀ t ω := by
  rw [mlUCBScore_def, mlUCBScore_def]
  rw [suboptimalityGap_def] at h3
  linarith

/-- **Three Conditions Lemma — Arm Exclusion** (`ml_ucb.tex`, Section 6, lines 390–405):
Under an ML-UCB policy, if Conditions (1), (2), and (3) hold at step $t \in \{1, \dots, n\}$,
then arm $j$ is not selected at step $t$ ($I_t(\omega) \ne j$). -/
theorem not_selected_of_three_conditions [DecidableEq A]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {I : ℕ → Ω → A}
    {j₀ j : A} {t n : ℕ} {ω : Ω}
    (hpol : IsMLUCBPolicy E ψ I n) (ht : t ∈ Finset.Icc 1 n)
    (h1 : μ j₀ - mlUCBBuffer ψ j₀ (pullCount (I · ω) j₀ (t - 1)) t <
      E j₀ (pullCount (I · ω) j₀ (t - 1)) ω)
    (h2 : E j (pullCount (I · ω) j (t - 1)) ω <
      μ j + mlUCBBuffer ψ j (pullCount (I · ω) j (t - 1)) t)
    (h3 : 2 * mlUCBBuffer ψ j (pullCount (I · ω) j (t - 1)) t ≤ suboptimalityGap μ j₀ j) :
    I t ω ≠ j := by
  intro hEq
  have hlt := ucb_lt_best_of_three_conditions h1 h2 h3
  have hle := hpol t ht ω j₀
  rw [hEq] at hle
  exact lt_irrefl _ (hlt.trans_le hle)

variable [MeasurableSpace Ω]

/-- **Bounding Condition (1), Exponential Form** (`ml_ucb.tex`, Section 6, lines 408–411):
For any sample count $u \in \mathbb{N}$, if $\hat{E}_{j_0, u}$ has mean $\mu_{j_0}$ and CGF upper
bound $\psi_{j_0, u}$, then
$\mathbb{P}(\hat{E}_{j_0, u} \le \mu_{j_0} - \epsilon_{j_0, u, t}) \le
\exp(-\psi_{j_0, u}^*(\epsilon_{j_0, u, t}))$. -/
theorem condition_one_fail_prob_le_exp {P : Measure Ω} [IsFiniteMeasure P]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {j₀ : A} (u t : ℕ)
    (hmean : P[E j₀ u] = μ j₀)
    (hcgf : HasCGFUpperBound (E j₀ u) (ψ j₀ u) P) :
    P.real {ω | E j₀ u ω ≤ μ j₀ - mlUCBBuffer ψ j₀ u t} ≤
      exp (-fenchelLegendre (ψ j₀ u) (mlUCBBuffer ψ j₀ u t)) := by
  rw [← hmean]
  exact hcgf.measureReal_le_sub_le (mlUCBBuffer_nonneg ψ j₀ u t)

/-- **Bounding Condition (1), $t^{-3}$ Rate Form** (`ml_ucb.tex`, Section 6, lines 408–411):
When $\psi_{j_0, u}^*$ is a regular rate function and $t \ge 1$,
$\mathbb{P}(\hat{E}_{j_0, u} \le \mu_{j_0} - \epsilon_{j_0, u, t}) \le (t : \mathbb{R})^{-3}$. -/
theorem condition_one_fail_prob_le_inv_cube {P : Measure Ω} [IsFiniteMeasure P]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {j₀ : A} (u : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hmean : P[E j₀ u] = μ j₀)
    (hcgf : HasCGFUpperBound (E j₀ u) (ψ j₀ u) P)
    (hreg : IsRegularRateFunction (fenchelLegendre (ψ j₀ u))) :
    P.real {ω | E j₀ u ω ≤ μ j₀ - mlUCBBuffer ψ j₀ u t} ≤ 1 / (t : ℝ) ^ 3 := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hatt := hreg.le_apply_rateInv (3 * log (t : ℝ))
  calc P.real {ω | E j₀ u ω ≤ μ j₀ - mlUCBBuffer ψ j₀ u t}
      ≤ exp (-fenchelLegendre (ψ j₀ u) (mlUCBBuffer ψ j₀ u t)) :=
        condition_one_fail_prob_le_exp u t hmean hcgf
    _ ≤ exp (-(3 * log (t : ℝ))) := by
        rw [mlUCBBuffer_def]
        gcongr
    _ = 1 / (t : ℝ) ^ 3 := by
        rw [exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log ht_pos,
          one_div]

/-- **Bounding Condition (2), Exponential Form** (`ml_ucb.tex`, Section 6, lines 413–416):
For any sample count $u \in \mathbb{N}$, if $\hat{E}_{j, u}$ has mean $\mu_j$ and CGF upper bound
$\psi_{j, u}$, then
$\mathbb{P}(\hat{E}_{j, u} \ge \mu_j + \epsilon_{j, u, t}) \le
\exp(-\psi_{j, u}^*(\epsilon_{j, u, t}))$. -/
theorem condition_two_fail_prob_le_exp {P : Measure Ω} [IsFiniteMeasure P]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {j : A} (u t : ℕ)
    (hmean : P[E j u] = μ j)
    (hcgf : HasCGFUpperBound (E j u) (ψ j u) P) :
    P.real {ω | μ j + mlUCBBuffer ψ j u t ≤ E j u ω} ≤
      exp (-fenchelLegendre (ψ j u) (mlUCBBuffer ψ j u t)) := by
  rw [← hmean]
  exact hcgf.measureReal_ge_add_le (mlUCBBuffer_nonneg ψ j u t)

/-- **Bounding Condition (2), $t^{-3}$ Rate Form** (`ml_ucb.tex`, Section 6, lines 413–416):
When $\psi_{j, u}^*$ is a regular rate function and $t \ge 1$,
$\mathbb{P}(\hat{E}_{j, u} \ge \mu_j + \epsilon_{j, u, t}) \le (t : \mathbb{R})^{-3}$. -/
theorem condition_two_fail_prob_le_inv_cube {P : Measure Ω} [IsFiniteMeasure P]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {j : A} (u : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hmean : P[E j u] = μ j)
    (hcgf : HasCGFUpperBound (E j u) (ψ j u) P)
    (hreg : IsRegularRateFunction (fenchelLegendre (ψ j u))) :
    P.real {ω | μ j + mlUCBBuffer ψ j u t ≤ E j u ω} ≤ 1 / (t : ℝ) ^ 3 := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hatt := hreg.le_apply_rateInv (3 * log (t : ℝ))
  calc P.real {ω | μ j + mlUCBBuffer ψ j u t ≤ E j u ω}
      ≤ exp (-fenchelLegendre (ψ j u) (mlUCBBuffer ψ j u t)) :=
        condition_two_fail_prob_le_exp u t hmean hcgf
    _ ≤ exp (-(3 * log (t : ℝ))) := by
        rw [mlUCBBuffer_def]
        gcongr
    _ = 1 / (t : ℝ) ^ 3 := by
        rw [exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log ht_pos,
          one_div]

/-- The arm-specific exploration threshold
$m_j = \left(\frac{3 \log n}{\psi_{\hat{E}_{j, 1}}^*(\Delta_j / 2)}\right)^{1/s}$
above which Condition (3) ($\Delta_j \ge 2 \epsilon_{j, t}$) is guaranteed to hold
(`ml_ucb.tex`, Section 6, line 420). -/
def mlUCBThreshold (μ : A → ℝ) (ψ : A → ℕ → ℝ → ℝ) (s : ℝ) (j₀ j : A) (n : ℕ) : ℝ :=
  (3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2)) ^ (1 / s)

/-- Definitional unfolding of `mlUCBThreshold`. -/
lemma mlUCBThreshold_def (μ : A → ℝ) (ψ : A → ℕ → ℝ → ℝ) (s : ℝ) (j₀ j : A) (n : ℕ) :
    mlUCBThreshold μ ψ s j₀ j n =
      (3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2)) ^ (1 / s) := rfl

/-- Nonnegativity of `mlUCBThreshold`. -/
lemma mlUCBThreshold_nonneg (μ : A → ℝ) (ψ : A → ℕ → ℝ → ℝ) (s : ℝ) (j₀ j : A) (n : ℕ)
    (hn : 1 ≤ n) (hψ : 0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2)) :
    0 ≤ mlUCBThreshold μ ψ s j₀ j n := by
  rw [mlUCBThreshold_def]
  have hlog : 0 ≤ log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  exact Real.rpow_nonneg (div_nonneg (by linarith) hψ.le) _

/-- **Bounding Condition (3), Step 1** (`ml_ucb.tex`, Section 6, lines 422–423):
If $u \ge m_j$ (resp. $u > m_j$), $s > 0$, $n \ge 1$, and $\psi_{j, 1}^*(\Delta_j / 2) > 0$, then
$u^s \ge \frac{3 \log n}{\psi_{j, 1}^*(\Delta_j / 2)}$ (resp. strict inequality $>$). -/
theorem rpow_ge_of_ge_mlUCBThreshold {μ : A → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ} {j₀ j : A}
    {n u : ℕ} (hs : 0 < s) (hn : 1 ≤ n)
    (hψ : 0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2))
    (hu : mlUCBThreshold μ ψ s j₀ j n ≤ (u : ℝ)) :
    3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2) ≤ (u : ℝ) ^ s := by
  have hlog : 0 ≤ log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hbase : 0 ≤ 3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2) :=
    div_nonneg (by linarith) hψ.le
  calc 3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2)
      = (mlUCBThreshold μ ψ s j₀ j n) ^ s := by
        rw [mlUCBThreshold_def, ← Real.rpow_mul hbase, one_div_mul_cancel hs.ne', Real.rpow_one]
    _ ≤ (u : ℝ) ^ s := Real.rpow_le_rpow (mlUCBThreshold_nonneg μ ψ s j₀ j n hn hψ) hu hs.le

/-- Strict inequality version of `rpow_ge_of_ge_mlUCBThreshold` (`ml_ucb.tex`, Section 6,
lines 422–423): if $u > m_j$, then $u^s > \frac{3 \log n}{\psi_{j, 1}^*(\Delta_j / 2)}$. -/
theorem rpow_gt_of_gt_mlUCBThreshold {μ : A → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ} {j₀ j : A}
    {n u : ℕ} (hs : 0 < s) (hn : 1 ≤ n)
    (hψ : 0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2))
    (hu : mlUCBThreshold μ ψ s j₀ j n < (u : ℝ)) :
    3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2) < (u : ℝ) ^ s := by
  have hlog : 0 ≤ log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hbase : 0 ≤ 3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2) :=
    div_nonneg (by linarith) hψ.le
  calc 3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2)
      = (mlUCBThreshold μ ψ s j₀ j n) ^ s := by
        rw [mlUCBThreshold_def, ← Real.rpow_mul hbase, one_div_mul_cancel hs.ne', Real.rpow_one]
    _ < (u : ℝ) ^ s := Real.rpow_lt_rpow (mlUCBThreshold_nonneg μ ψ s j₀ j n hn hψ) hu hs

/-- **Bounding Condition (3), Step 2** (`ml_ucb.tex`, Section 6, lines 424–428):
Under `HasGeneralizedPsiDecay (ψ j) s`, if $u \ge 1$, $u \ge m_j$, and $1 \le t \le n$, then
$3 \log t \le \psi_{j, u}^*(\Delta_j / 2)$. -/
theorem three_mul_log_le_fenchelLegendre_of_ge_mlUCBThreshold
    {μ : A → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ} {j₀ j : A} {n t u : ℕ}
    (hs : 0 < s) (ht : t ∈ Finset.Icc 1 n) (hu1 : 1 ≤ u) (hΔ : 0 ≤ suboptimalityGap μ j₀ j)
    (hψ : 0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2))
    (hdecay : HasGeneralizedPsiDecay (ψ j) s) (hu : mlUCBThreshold μ ψ s j₀ j n ≤ (u : ℝ)) :
    3 * log (t : ℝ) ≤ fenchelLegendre (ψ j u) (suboptimalityGap μ j₀ j / 2) := by
  have ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlog_le := Real.log_le_log ht_pos (Nat.cast_le.mpr htn)
  have hmul := (div_le_iff₀ hψ).mp (rpow_ge_of_ge_mlUCBThreshold hs (ht1.trans htn) hψ hu)
  calc 3 * log (t : ℝ) ≤ 3 * log (n : ℝ) := by linarith
    _ ≤ (u : ℝ) ^ s * fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2) := hmul
    _ ≤ fenchelLegendre (ψ j u) (suboptimalityGap μ j₀ j / 2) :=
        hdecay hu1 (div_nonneg hΔ zero_le_two)

/-- Strict inequality version of `three_mul_log_le_fenchelLegendre_of_ge_mlUCBThreshold`:
if $u > m_j$, then $3 \log t < \psi_{j, u}^*(\Delta_j / 2)$. -/
theorem three_mul_log_lt_fenchelLegendre_of_gt_mlUCBThreshold
    {μ : A → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ} {j₀ j : A} {n t u : ℕ}
    (hs : 0 < s) (ht : t ∈ Finset.Icc 1 n) (hu1 : 1 ≤ u) (hΔ : 0 ≤ suboptimalityGap μ j₀ j)
    (hψ : 0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2))
    (hdecay : HasGeneralizedPsiDecay (ψ j) s) (hu : mlUCBThreshold μ ψ s j₀ j n < (u : ℝ)) :
    3 * log (t : ℝ) < fenchelLegendre (ψ j u) (suboptimalityGap μ j₀ j / 2) := by
  have ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlog_le := Real.log_le_log ht_pos (Nat.cast_le.mpr htn)
  have hmul := (div_lt_iff₀ hψ).mp (rpow_gt_of_gt_mlUCBThreshold hs (ht1.trans htn) hψ hu)
  calc 3 * log (t : ℝ) ≤ 3 * log (n : ℝ) := by linarith
    _ < (u : ℝ) ^ s * fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2) := hmul
    _ ≤ fenchelLegendre (ψ j u) (suboptimalityGap μ j₀ j / 2) :=
        hdecay hu1 (div_nonneg hΔ zero_le_two)

/-- **Bounding Condition (3), Step 3** (`ml_ucb.tex`, Section 6, lines 430–431):
When $u \ge 1$, $u \ge m_j$, and $1 \le t \le n$, the exploration bonus satisfies
$\epsilon_{j, u, t} = (\psi_{j, u}^*)^{-1}(3 \log t) \le \Delta_j / 2$, so
$2 \epsilon_{j, u, t} \le \Delta_j$. -/
theorem mlUCBBuffer_le_half_gap
    {μ : A → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ} {j₀ j : A} {n t u : ℕ}
    (hs : 0 < s) (ht : t ∈ Finset.Icc 1 n) (hu1 : 1 ≤ u) (hΔ : 0 ≤ suboptimalityGap μ j₀ j)
    (hψ : 0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2))
    (hdecay : HasGeneralizedPsiDecay (ψ j) s) (hu : mlUCBThreshold μ ψ s j₀ j n ≤ (u : ℝ)) :
    mlUCBBuffer ψ j u t ≤ suboptimalityGap μ j₀ j / 2 :=
  rateInv_le (div_nonneg hΔ zero_le_two)
    (three_mul_log_le_fenchelLegendre_of_ge_mlUCBThreshold hs ht hu1 hΔ hψ hdecay hu)

/-- Strict inequality version of `mlUCBBuffer_le_half_gap` (`ml_ucb.tex`, Section 6,
lines 397 and 430–431):
When $\psi_{j, u}^*$ is a regular rate function, $\Delta_j > 0$, $u \ge 1$, $u > m_j$, and
$1 \le t \le n$, the exploration bonus satisfies $\epsilon_{j, u, t} < \Delta_j / 2$, i.e.
$2 \epsilon_{j, u, t} < \Delta_j$. -/
theorem mlUCBBuffer_lt_half_gap
    {μ : A → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ} {j₀ j : A} {n t u : ℕ}
    (hs : 0 < s) (ht : t ∈ Finset.Icc 1 n) (hu1 : 1 ≤ u) (hΔ : 0 < suboptimalityGap μ j₀ j)
    (hψ : 0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2))
    (hdecay : HasGeneralizedPsiDecay (ψ j) s)
    (hreg : IsRegularRateFunction (fenchelLegendre (ψ j u)))
    (hu : mlUCBThreshold μ ψ s j₀ j n < (u : ℝ)) :
    mlUCBBuffer ψ j u t < suboptimalityGap μ j₀ j / 2 :=
  hreg.rateInv_lt_of_lt (half_pos hΔ)
    (three_mul_log_lt_fenchelLegendre_of_gt_mlUCBThreshold hs ht hu1 hΔ.le hψ hdecay hu)

/-- Telescoping upper bound $\sum_{t=1}^{m+1} \frac{1}{t^2} \le 2 - \frac{1}{m+1}$ for all
$m \in \mathbb{N}$. -/
private lemma sum_inv_sq_Icc_succ_le (m : ℕ) :
    (∑ t ∈ Finset.Icc 1 (m + 1), (1 / (t : ℝ) ^ 2)) ≤ 2 - 1 / ((m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotMem]
    have ha : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hdiff : 0 ≤ (2 - 1 / ((m + 2 : ℕ) : ℝ)) -
        (2 - 1 / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2) := by
      rw [hcast]
      have hpos : 0 ≤ 1 / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by positivity
      convert hpos using 1; field_simp; ring
    linarith

/-- Uniform constant bound $\sum_{t=1}^n \frac{1}{t^2} \le 2$ for every horizon
$n \in \mathbb{N}$. -/
lemma sum_inv_sq_Icc_le_two (n : ℕ) :
    (∑ t ∈ Finset.Icc 1 n, (1 / (t : ℝ) ^ 2)) ≤ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have h := sum_inv_sq_Icc_succ_le m
    have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

omit [MeasurableSpace Ω] in
/-- At step $t \in \{1, \dots, n\}$, if an ML-UCB policy selects arm $j$ ($I_t(\omega) = j$)
after at least $k = \lfloor m_j \rfloor + 1$ previous pulls of arm $j$, then either Condition (1)
fails for some sample count $u_0 \in \{0, \dots, t - 1\}$ or Condition (2) fails for some sample
count $u \in \{0, \dots, t - 1\}$. -/
lemma mem_union_fail_of_selected_above_threshold [DecidableEq A]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ}
    {I : ℕ → Ω → A} {j₀ j : A} {n t : ℕ} {ω : Ω}
    (hs : 0 < s) (hpol : IsMLUCBPolicy E ψ I n) (ht : t ∈ Finset.Icc 1 n)
    (hΔ : 0 < suboptimalityGap μ j₀ j)
    (hψ : 0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2))
    (hdecay : HasGeneralizedPsiDecay (ψ j) s) (hIt : I t ω = j)
    (hk : ⌊mlUCBThreshold μ ψ s j₀ j n⌋₊ + 1 ≤ pullCount (I · ω) j (t - 1)) :
    ω ∈ (⋃ u₀ ∈ Finset.range t, {ω' | E j₀ u₀ ω' ≤ μ j₀ - mlUCBBuffer ψ j₀ u₀ t}) ∪
        (⋃ u ∈ Finset.range t, {ω' | μ j + mlUCBBuffer ψ j u t ≤ E j u ω'}) := by
  have ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht
  let u₀ := pullCount (I · ω) j₀ (t - 1)
  let u := pullCount (I · ω) j (t - 1)
  have hu₀_mem : u₀ ∈ Finset.range t :=
    Finset.mem_range.mpr ((pullCount_le (I · ω) j₀ (t - 1)).trans_lt (Nat.sub_lt ht1 zero_lt_one))
  have hu_mem : u ∈ Finset.range t :=
    Finset.mem_range.mpr ((pullCount_le (I · ω) j (t - 1)).trans_lt (Nat.sub_lt ht1 zero_lt_one))
  have hu_ge : mlUCBThreshold μ ψ s j₀ j n ≤ (u : ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hk)
  have h3 : 2 * mlUCBBuffer ψ j u t ≤ suboptimalityGap μ j₀ j := by
    linarith [mlUCBBuffer_le_half_gap hs ht ((Nat.le_add_left 1 _).trans hk) hΔ.le hψ hdecay hu_ge]
  by_contra hnot
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_le] at hnot
  exact not_selected_of_three_conditions hpol ht (hnot.1 u₀ hu₀_mem) (hnot.2 u hu_mem) h3 hIt

/-- Probability bound at step $t \in \{1, \dots, n\}$ for selecting a suboptimal arm $j$ when
$T_j(t - 1) \ge \lfloor m_j \rfloor + 1$:
$\mathbb{P}(I_t = j \land T_j(t - 1) \ge \lfloor m_j \rfloor + 1) \le \frac{2}{t^2}$. -/
lemma step_selected_above_threshold_prob_le [DecidableEq A]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ}
    {I : ℕ → Ω → A} {j₀ j : A} {n t : ℕ}
    (hs : 0 < s) (hpol : IsMLUCBPolicy E ψ I n) (ht : t ∈ Finset.Icc 1 n)
    (hΔ : 0 < suboptimalityGap μ j₀ j)
    (hψ : 0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2))
    (hdecay : HasGeneralizedPsiDecay (ψ j) s)
    (hmean₀ : ∀ u : ℕ, P[E j₀ u] = μ j₀) (hmean : ∀ u : ℕ, P[E j u] = μ j)
    (hcgf₀ : ∀ u : ℕ, HasCGFUpperBound (E j₀ u) (ψ j₀ u) P)
    (hcgf : ∀ u : ℕ, HasCGFUpperBound (E j u) (ψ j u) P)
    (hreg₀ : ∀ u : ℕ, IsRegularRateFunction (fenchelLegendre (ψ j₀ u)))
    (hreg : ∀ u : ℕ, IsRegularRateFunction (fenchelLegendre (ψ j u))) :
    P.real {ω | I t ω = j ∧
        ⌊mlUCBThreshold μ ψ s j₀ j n⌋₊ + 1 ≤ pullCount (I · ω) j (t - 1)} ≤
      2 * (1 / (t : ℝ) ^ 2) := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsub : {ω | I t ω = j ∧
      ⌊mlUCBThreshold μ ψ s j₀ j n⌋₊ + 1 ≤ pullCount (I · ω) j (t - 1)} ⊆
      (⋃ u₀ ∈ Finset.range t, {ω' | E j₀ u₀ ω' ≤ μ j₀ - mlUCBBuffer ψ j₀ u₀ t}) ∪
      (⋃ u ∈ Finset.range t, {ω' | μ j + mlUCBBuffer ψ j u t ≤ E j u ω'}) :=
    fun _ ⟨hIt, hk⟩ ↦ mem_union_fail_of_selected_above_threshold hs hpol ht hΔ hψ hdecay hIt hk
  calc P.real {ω | I t ω = j ∧
          ⌊mlUCBThreshold μ ψ s j₀ j n⌋₊ + 1 ≤ pullCount (I · ω) j (t - 1)}
      ≤ P.real (⋃ u₀ ∈ Finset.range t, {ω' | E j₀ u₀ ω' ≤ μ j₀ - mlUCBBuffer ψ j₀ u₀ t}) +
        P.real (⋃ u ∈ Finset.range t, {ω' | μ j + mlUCBBuffer ψ j u t ≤ E j u ω'}) :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ (∑ u₀ ∈ Finset.range t, P.real {ω' | E j₀ u₀ ω' ≤ μ j₀ - mlUCBBuffer ψ j₀ u₀ t}) +
        (∑ u ∈ Finset.range t, P.real {ω' | μ j + mlUCBBuffer ψ j u t ≤ E j u ω'}) :=
        add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
    _ ≤ (∑ _u₀ ∈ Finset.range t, (1 / (t : ℝ) ^ 3)) +
        (∑ _u ∈ Finset.range t, (1 / (t : ℝ) ^ 3)) :=
        add_le_add (Finset.sum_le_sum fun u₀ _ ↦
          condition_one_fail_prob_le_inv_cube u₀ ht1 (hmean₀ u₀) (hcgf₀ u₀) (hreg₀ u₀))
          (Finset.sum_le_sum fun u _ ↦
          condition_two_fail_prob_le_inv_cube u ht1 (hmean u) (hcgf u) (hreg u))
    _ = 2 * (1 / (t : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp; ring

/-- **Expected pull-count bound for a suboptimal arm under ML-UCB** (`ml_ucb.tex`, Section 6,
lines 418–435):
For any arm $j$ with $\Delta_j > 0$, if the estimators satisfy CGF upper bounds and the
generalized $\psi$-decay condition with rate $s > 0$, then
$\mathbb{E}[T_j(n)] \le \left(\frac{3 \log n}{\psi_{j, 1}^*(\Delta_j / 2)}\right)^{1/s} + 1 +
2 \sum_{t=1}^n \frac{1}{t^2}$. -/
theorem expected_pullCount_le_mlUCBThreshold [DecidableEq A]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ}
    {I : ℕ → Ω → A} {j₀ j : A} {n : ℕ}
    (hs : 0 < s) (hn : 1 ≤ n) (hpol : IsMLUCBPolicy E ψ I n)
    (hmeas : ∀ t ∈ Finset.Icc 1 n, ∀ i : A, MeasurableSet {ω | I t ω = i})
    (hΔ : 0 < suboptimalityGap μ j₀ j)
    (hψ : 0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2))
    (hdecay : HasGeneralizedPsiDecay (ψ j) s)
    (hmean₀ : ∀ u : ℕ, P[E j₀ u] = μ j₀) (hmean : ∀ u : ℕ, P[E j u] = μ j)
    (hcgf₀ : ∀ u : ℕ, HasCGFUpperBound (E j₀ u) (ψ j₀ u) P)
    (hcgf : ∀ u : ℕ, HasCGFUpperBound (E j u) (ψ j u) P)
    (hreg₀ : ∀ u : ℕ, IsRegularRateFunction (fenchelLegendre (ψ j₀ u)))
    (hreg : ∀ u : ℕ, IsRegularRateFunction (fenchelLegendre (ψ j u))) :
    (∫ ω, (pullCount (I · ω) j n : ℝ) ∂P) ≤
      mlUCBThreshold μ ψ s j₀ j n + 1 + 2 * ∑ t ∈ Finset.Icc 1 n, (1 / (t : ℝ) ^ 2) := by
  let k : ℕ := ⌊mlUCBThreshold μ ψ s j₀ j n⌋₊ + 1
  let A_t : ℕ → Set Ω := fun t ↦ {ω | I t ω = j ∧ k ≤ pullCount (I · ω) j (t - 1)}
  have hmeas_At : ∀ t ∈ Finset.Icc 1 n, MeasurableSet (A_t t) := by
    intro t ht
    have htn : t - 1 ≤ n := (Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2
    have hge_eq : {ω | k ≤ pullCount (I · ω) j (t - 1)} =
        (⋃ u ∈ Finset.range k, {ω | pullCount (I · ω) j (t - 1) = u})ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, Finset.mem_range, not_exists]
      exact ⟨fun hle u hu hEq ↦ by omega, fun h ↦ not_lt.mp fun hlt ↦ h _ hlt rfl⟩
    change MeasurableSet ({ω | I t ω = j} ∩ {ω | k ≤ pullCount (I · ω) j (t - 1)})
    rw [hge_eq]
    exact (hmeas t ht j).inter
      (Finset.measurableSet_biUnion _ fun u _ ↦ measurableSet_pullCount_eq hmeas htn j u).compl
  have hint_pull : Integrable (fun ω ↦ (pullCount (I · ω) j n : ℝ)) P := by
    have hfun : (fun ω ↦ (pullCount (I · ω) j n : ℝ)) = fun ω ↦ ∑ t ∈ Finset.Icc 1 n,
        ({ω' | I t ω' = j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      simp only [pullCount_def, Finset.card_filter, Nat.cast_sum, Set.indicator_apply,
        mem_ofPred_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hfun]
    exact integrable_finsetSum _ fun t ht ↦ (integrable_const (1 : ℝ)).indicator (hmeas t ht j)
  have hint_rhs : Integrable (fun ω ↦ (k : ℝ) +
      ∑ t ∈ Finset.Icc 1 n, (A_t t).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (integrable_const (k : ℝ)).add (integrable_finsetSum _ fun t ht ↦
      (integrable_const (1 : ℝ)).indicator (hmeas_At t ht))
  have hpt : ∀ ω : Ω, (pullCount (I · ω) j n : ℝ) ≤ (k : ℝ) +
      ∑ t ∈ Finset.Icc 1 n, (A_t t).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    have hcast : ((k + ((Finset.Icc 1 n).filter fun t ↦
        I t ω = j ∧ k ≤ pullCount (I · ω) j (t - 1)).card : ℕ) : ℝ) =
        (k : ℝ) + ∑ t ∈ Finset.Icc 1 n, (A_t t).indicator (fun _ ↦ (1 : ℝ)) ω := by
      simp only [A_t, Finset.card_filter, Nat.cast_add, Nat.cast_sum, Set.indicator_apply,
        mem_ofPred_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← hcast]
    exact Nat.cast_le.mpr (pullCount_le_add_card_filter_ge (I · ω) j n k)
  have hint_le := integral_mono hint_pull hint_rhs hpt
  have hrhs_eq : (∫ ω, ((k : ℝ) +
      ∑ t ∈ Finset.Icc 1 n, (A_t t).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P) =
      (k : ℝ) + ∑ t ∈ Finset.Icc 1 n, P.real (A_t t) := by
    rw [integral_add (integrable_const (k : ℝ)) (integrable_finsetSum _ fun t ht ↦
      (integrable_const (1 : ℝ)).indicator (hmeas_At t ht)),
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    congr 1
    rw [integral_finsetSum (Finset.Icc 1 n)
      (fun t ht ↦ (integrable_const (1 : ℝ)).indicator (hmeas_At t ht))]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [integral_indicator (hmeas_At t ht), setIntegral_const, smul_eq_mul, mul_one]
  have hk_le : (k : ℝ) ≤ mlUCBThreshold μ ψ s j₀ j n + 1 := by
    dsimp [k]; push_cast
    linarith [Nat.floor_le (mlUCBThreshold_nonneg μ ψ s j₀ j n hn hψ)]
  have hsum_le : (∑ t ∈ Finset.Icc 1 n, P.real (A_t t)) ≤
      2 * ∑ t ∈ Finset.Icc 1 n, (1 / (t : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ step_selected_above_threshold_prob_le hs hpol ht hΔ hψ
      hdecay hmean₀ hmean hcgf₀ hcgf hreg₀ hreg
  linarith

/-- **Main Regret Bound for ML-UCB — Theorem 6.1** (`ml_ucb.tex`, Section 6, Theorem 6.1, lines
366–370 and 433–438):
Assume each arm's estimator satisfies a CGF upper bound and the generalized $\psi$-decay condition
with rate $s > 0$. Then the pseudo-regret $R_n$ of ML-UCB over horizon $n \ge 1$ satisfies
$$R_n \le \sum_{j : \Delta_j > 0} \Delta_j \left(\frac{3 \log n}{\psi_{j, 1}^*(\Delta_j /
2)}\right)^{1/s} + \sum_{j : \Delta_j > 0} \Delta_j \left(1 + 2 \sum_{t=1}^n \frac{1}{t^2}\right).$$
-/
theorem mlUCB_pseudoRegret_le [Fintype A] [DecidableEq A]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ}
    {I : ℕ → Ω → A} {j₀ : A} {n : ℕ}
    (hs : 0 < s) (hn : 1 ≤ n) (hbest : ∀ i : A, μ i ≤ μ j₀) (hpol : IsMLUCBPolicy E ψ I n)
    (hmeas : ∀ t ∈ Finset.Icc 1 n, ∀ i : A, MeasurableSet {ω | I t ω = i})
    (hmean : ∀ i : A, ∀ u : ℕ, P[E i u] = μ i)
    (hcgf : ∀ i : A, ∀ u : ℕ, HasCGFUpperBound (E i u) (ψ i u) P)
    (hreg : ∀ i : A, ∀ u : ℕ, IsRegularRateFunction (fenchelLegendre (ψ i u)))
    (hdecay : ∀ j : A, 0 < suboptimalityGap μ j₀ j → HasGeneralizedPsiDecay (ψ j) s)
    (hψ : ∀ j : A, 0 < suboptimalityGap μ j₀ j →
      0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2)) :
    pseudoRegret μ j₀ I P n ≤
      (∑ j ∈ Finset.univ.filter (fun j : A ↦ 0 < suboptimalityGap μ j₀ j),
        suboptimalityGap μ j₀ j *
          (3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2)) ^ (1 / s)) +
      (∑ j ∈ Finset.univ.filter (fun j : A ↦ 0 < suboptimalityGap μ j₀ j),
        suboptimalityGap μ j₀ j * (1 + 2 * ∑ t ∈ Finset.Icc 1 n, (1 / (t : ℝ) ^ 2))) := by
  rw [pseudoRegret_eq_sum_gap_mul_expected_pullCount μ j₀ hbest I n hmeas, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hΔ : 0 < suboptimalityGap μ j₀ j := (Finset.mem_filter.mp hj).2
  have hpull := expected_pullCount_le_mlUCBThreshold hs hn hpol hmeas hΔ (hψ j hΔ) (hdecay j hΔ)
    (hmean j₀) (hmean j) (hcgf j₀) (hcgf j) (hreg j₀) (hreg j)
  rw [← mul_add, ← mlUCBThreshold_def, ← add_assoc]
  exact mul_le_mul_of_nonneg_left hpull hΔ.le

/-- **Main Regret Bound for ML-UCB with Uniform $O(1)$ Constant** (`ml_ucb.tex`, Section 6,
Theorem 6.1, lines 366–370):
Using $\sum_{t=1}^n t^{-2} \le 2$, the $O(1)$ remainder in Theorem 6.1 is uniformly bounded by
$5 \sum_{j : \Delta_j > 0} \Delta_j$:
$$R_n \le \sum_{j : \Delta_j > 0} \Delta_j \left(\frac{3 \log n}{\psi_{j, 1}^*(\Delta_j /
2)}\right)^{1/s} + 5 \sum_{j : \Delta_j > 0} \Delta_j.$$ -/
theorem mlUCB_pseudoRegret_le_add_five_mul [Fintype A] [DecidableEq A]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ : A → ℕ → ℝ → ℝ} {s : ℝ}
    {I : ℕ → Ω → A} {j₀ : A} {n : ℕ}
    (hs : 0 < s) (hn : 1 ≤ n) (hbest : ∀ i : A, μ i ≤ μ j₀) (hpol : IsMLUCBPolicy E ψ I n)
    (hmeas : ∀ t ∈ Finset.Icc 1 n, ∀ i : A, MeasurableSet {ω | I t ω = i})
    (hmean : ∀ i : A, ∀ u : ℕ, P[E i u] = μ i)
    (hcgf : ∀ i : A, ∀ u : ℕ, HasCGFUpperBound (E i u) (ψ i u) P)
    (hreg : ∀ i : A, ∀ u : ℕ, IsRegularRateFunction (fenchelLegendre (ψ i u)))
    (hdecay : ∀ j : A, 0 < suboptimalityGap μ j₀ j → HasGeneralizedPsiDecay (ψ j) s)
    (hψ : ∀ j : A, 0 < suboptimalityGap μ j₀ j →
      0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2)) :
    pseudoRegret μ j₀ I P n ≤
      (∑ j ∈ Finset.univ.filter (fun j : A ↦ 0 < suboptimalityGap μ j₀ j),
        suboptimalityGap μ j₀ j *
          (3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2)) ^ (1 / s)) +
      5 * (∑ j ∈ Finset.univ.filter (fun j : A ↦ 0 < suboptimalityGap μ j₀ j),
        suboptimalityGap μ j₀ j) := by
  refine (mlUCB_pseudoRegret_le hs hn hbest hpol hmeas hmean hcgf hreg hdecay hψ).trans ?_
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum (Finset.univ.filter _)]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hΔ : 0 ≤ suboptimalityGap μ j₀ j := (Finset.mem_filter.mp hj).2.le
  have hsum := sum_inv_sq_Icc_le_two n
  nlinarith

/-! ### 2. Theorem 4.5: $\psi$-UCB Regret Bound ($s = 1$ Sample-Mean Specialization) -/

/-- **$\psi$-UCB Regret Bound — Theorem 4.5** (`ml_ucb.tex`, Section 4, Theorem 4.5,
lines 293–297):
When all reward distributions share a common CGF upper bound $\psi_1$ and the $u$-sample mean
estimator has CGF upper bound $\psi_{j, u}(\lambda) = u \cdot \psi_1(\lambda / u)$ for $u \ge 1$
(satisfying `HasGeneralizedPsiDecay` with rate $s = 1$ by Theorem 4.3), $\psi$-UCB achieves
$$R_n \le \sum_{j : \Delta_j > 0} \frac{3 \Delta_j \log n}{\psi_1^*(\Delta_j / 2)} +
\sum_{j : \Delta_j > 0} \Delta_j \left(1 + 2 \sum_{t=1}^n \frac{1}{t^2}\right).$$ -/
theorem psiUCB_pseudoRegret_le [Fintype A] [DecidableEq A]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ₀ ψ₁ : ℝ → ℝ} {I : ℕ → Ω → A} {j₀ : A} {n : ℕ}
    (hn : 1 ≤ n) (hbest : ∀ i : A, μ i ≤ μ j₀)
    (hpol : IsMLUCBPolicy E
      (fun _ u t ↦ if u = 0 then ψ₀ t else (u : ℝ) * ψ₁ (t / (u : ℝ))) I n)
    (hmeas : ∀ t ∈ Finset.Icc 1 n, ∀ i : A, MeasurableSet {ω | I t ω = i})
    (hmean : ∀ i : A, ∀ u : ℕ, P[E i u] = μ i)
    (hcgf : ∀ i : A, ∀ u : ℕ, HasCGFUpperBound (E i u)
      (if u = 0 then ψ₀ else fun t ↦ (u : ℝ) * ψ₁ (t / (u : ℝ))) P)
    (hreg₀ : IsRegularRateFunction (fenchelLegendre ψ₀))
    (hreg₁ : IsRegularRateFunction (fenchelLegendre ψ₁))
    (hψ₁ : ∀ j : A, 0 < suboptimalityGap μ j₀ j →
      0 < fenchelLegendre ψ₁ (suboptimalityGap μ j₀ j / 2)) :
    pseudoRegret μ j₀ I P n ≤
      (∑ j ∈ Finset.univ.filter (fun j : A ↦ 0 < suboptimalityGap μ j₀ j),
        3 * suboptimalityGap μ j₀ j * log (n : ℝ) /
          fenchelLegendre ψ₁ (suboptimalityGap μ j₀ j / 2)) +
      (∑ j ∈ Finset.univ.filter (fun j : A ↦ 0 < suboptimalityGap μ j₀ j),
        suboptimalityGap μ j₀ j * (1 + 2 * ∑ t ∈ Finset.Icc 1 n, (1 / (t : ℝ) ^ 2))) := by
  let ψ : A → ℕ → ℝ → ℝ := fun _ u t ↦ if u = 0 then ψ₀ t else (u : ℝ) * ψ₁ (t / (u : ℝ))
  have hψ_one : ∀ j : A, ψ j 1 = ψ₁ := fun _ ↦ by ext t; simp [ψ]
  have hreg : ∀ i : A, ∀ u : ℕ, IsRegularRateFunction (fenchelLegendre (ψ i u)) := by
    intro i u
    by_cases hu : u = 0
    · subst hu
      have h0 : ψ i 0 = ψ₀ := by ext t; simp [ψ]
      rwa [h0]
    · have hpos : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu)
      have hu_eq : fenchelLegendre (ψ i u) = fun ε ↦ (u : ℝ) * fenchelLegendre ψ₁ ε := by
        ext ε
        have hfun : ψ i u = fun t ↦ (u : ℝ) * ψ₁ (t / (u : ℝ)) := by ext t; simp [ψ, hu]
        rw [hfun, fenchelLegendre_perspective hpos]
      rw [hu_eq]
      exact hreg₁.const_mul hpos
  have hdecay : ∀ j : A, 0 < suboptimalityGap μ j₀ j → HasGeneralizedPsiDecay (ψ j) 1 := by
    intro j _ u hu ε _
    have hu0 : u ≠ 0 := by omega
    have hpos : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0)
    have hfun : ψ j u = fun t ↦ (u : ℝ) * ψ₁ (t / (u : ℝ)) := by ext t; simp [ψ, hu0]
    rw [hψ_one j, hfun, rpow_one, fenchelLegendre_perspective hpos]
  have hcgf' : ∀ i : A, ∀ u : ℕ, HasCGFUpperBound (E i u) (ψ i u) P := fun i u ↦ by
    convert hcgf i u using 2
    ext t; by_cases hu : u = 0 <;> simp [ψ, hu]
  have hmain := mlUCB_pseudoRegret_le (s := 1) zero_lt_one hn hbest hpol hmeas hmean hcgf' hreg
    hdecay (fun j hΔ ↦ by change 0 < fenchelLegendre (ψ j 1) _; rw [hψ_one j]; exact hψ₁ j hΔ)
  refine hmain.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change suboptimalityGap μ j₀ j *
      (3 * log (n : ℝ) / fenchelLegendre (ψ j 1) (suboptimalityGap μ j₀ j / 2)) ^ ((1 : ℝ) / 1) = _
  rw [hψ_one j, div_one, Real.rpow_one]; ring

/-- Uniform $O(1)$ corollary of Theorem 4.5 (`ml_ucb.tex`, Section 4, Theorem 4.5):
$$R_n \le \sum_{j : \Delta_j > 0} \frac{3 \Delta_j \log n}{\psi_1^*(\Delta_j / 2)} +
5 \sum_{j : \Delta_j > 0} \Delta_j.$$ -/
theorem psiUCB_pseudoRegret_le_add_five_mul [Fintype A] [DecidableEq A]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : A → ℝ} {E : A → ℕ → Ω → ℝ} {ψ₀ ψ₁ : ℝ → ℝ} {I : ℕ → Ω → A} {j₀ : A} {n : ℕ}
    (hn : 1 ≤ n) (hbest : ∀ i : A, μ i ≤ μ j₀)
    (hpol : IsMLUCBPolicy E
      (fun _ u t ↦ if u = 0 then ψ₀ t else (u : ℝ) * ψ₁ (t / (u : ℝ))) I n)
    (hmeas : ∀ t ∈ Finset.Icc 1 n, ∀ i : A, MeasurableSet {ω | I t ω = i})
    (hmean : ∀ i : A, ∀ u : ℕ, P[E i u] = μ i)
    (hcgf : ∀ i : A, ∀ u : ℕ, HasCGFUpperBound (E i u)
      (if u = 0 then ψ₀ else fun t ↦ (u : ℝ) * ψ₁ (t / (u : ℝ))) P)
    (hreg₀ : IsRegularRateFunction (fenchelLegendre ψ₀))
    (hreg₁ : IsRegularRateFunction (fenchelLegendre ψ₁))
    (hψ₁ : ∀ j : A, 0 < suboptimalityGap μ j₀ j →
      0 < fenchelLegendre ψ₁ (suboptimalityGap μ j₀ j / 2)) :
    pseudoRegret μ j₀ I P n ≤
      (∑ j ∈ Finset.univ.filter (fun j : A ↦ 0 < suboptimalityGap μ j₀ j),
        3 * suboptimalityGap μ j₀ j * log (n : ℝ) /
          fenchelLegendre ψ₁ (suboptimalityGap μ j₀ j / 2)) +
      5 * (∑ j ∈ Finset.univ.filter (fun j : A ↦ 0 < suboptimalityGap μ j₀ j),
        suboptimalityGap μ j₀ j) := by
  refine (psiUCB_pseudoRegret_le hn hbest hpol hmeas hmean hcgf hreg₀ hreg₁ hψ₁).trans ?_
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum (Finset.univ.filter _)]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hΔ : 0 ≤ suboptimalityGap μ j₀ j := (Finset.mem_filter.mp hj).2.le
  have hsum := sum_inv_sq_Icc_le_two n
  nlinarith

end RegretProof

/-! ### 3. Intended-Domain Non-Vacuity: Concrete Two-Armed Gaussian Bandit -/

section ConcreteGaussianBandit

/-- **Concrete Intended-Domain Non-Vacuity Theorem**:
On a non-degenerate two-armed Gaussian bandit (`A = Fin 2`) with probability space
$(\mathbb{R}, \mathcal{N}(0, 1))$ (`gaussianReal 0 1`), distinct true arm means $\mu_0 = 0 <
\mu_1 = 1$ (optimal arm $j_0 = 1$, suboptimal gap $\Delta_0 = 1 > 0$), rate-$s$ Gaussian estimators
$\hat{E}_{i, u}(x) = \mu_i + \max(u, 1)^{-s / 2} x$ with CGF upper bounds $\psi_{i, u} =
\mathrm{gaussianCGF}(\max(u, 1)^{-s / 2})$, and the constructive greedy ML-UCB policy
`greedyMLUCBPolicy`, all hypotheses of Theorem 6.1 are jointly satisfied for every convergence rate
$s > 0$ and horizon $n \ge 1$, yielding the explicit sublinear regret bound
$R_n \le (24 \log n)^{1/s} + 5$. -/
theorem gaussianBandit_mlUCB_pseudoRegret_le {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    let P : Measure ℝ := gaussianReal 0 1
    let μ : Fin 2 → ℝ := ![0, 1]
    let σ_u : ℕ → ℝ := fun u ↦ ((max u 1 : ℕ) : ℝ) ^ (-s / 2)
    let E : Fin 2 → ℕ → ℝ → ℝ := fun i u x ↦ μ i + σ_u u * x
    let ψ : Fin 2 → ℕ → ℝ → ℝ := fun _ u ↦ gaussianCGF (σ_u u)
    let I : ℕ → ℝ → Fin 2 := greedyMLUCBPolicy E ψ
    pseudoRegret μ 1 I P n ≤ (24 * log (n : ℝ)) ^ (1 / s) + 5 := by
  intro P μ σ_u E ψ I
  have hσ_pos : ∀ u : ℕ, 0 < σ_u u := fun u ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.le_max_right u 1)) _
  have hσ1 : σ_u 1 = 1 := by dsimp [σ_u]; simp
  have hbest : ∀ i : Fin 2, μ i ≤ μ 1 := fun i ↦ by fin_cases i <;> simp [μ]
  have hpol : IsMLUCBPolicy E ψ I n := isMLUCBPolicy_greedyMLUCBPolicy E ψ n
  have hE_meas : ∀ i : Fin 2, ∀ u : ℕ, Measurable (E i u) := fun i u ↦ by dsimp [E]; fun_prop
  have hmeas : ∀ t ∈ Finset.Icc 1 n, ∀ i : Fin 2, MeasurableSet {x : ℝ | I t x = i} :=
    fun t _ i ↦ measurableSet_greedyMLUCBPolicy_eq hE_meas ψ t i
  have hlaw : ∀ i : Fin 2, ∀ u : ℕ,
      HasLaw (E i u) (gaussianReal (μ i) ⟨(σ_u u) ^ 2, sq_nonneg (σ_u u)⟩) P := fun i u ↦ by
    have hid : HasLaw (fun x : ℝ ↦ x) (gaussianReal 0 1) P :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hadd := gaussianReal_const_add (gaussianReal_const_mul hid (σ_u u)) (μ i)
    have hmean_eq : σ_u u * 0 + μ i = μ i := by ring
    have hvar_eq : (NNReal.mk (σ_u u ^ 2) (sq_nonneg (σ_u u)) * 1 : ℝ≥0) =
        ⟨(σ_u u) ^ 2, sq_nonneg (σ_u u)⟩ := mul_one _
    rwa [hmean_eq, hvar_eq] at hadd
  have hmean : ∀ i : Fin 2, ∀ u : ℕ, P[E i u] = μ i := fun i u ↦ by
    have h := hlaw i u
    calc P[E i u] = ∫ x, x ∂(P.map (E i u)) :=
          (integral_map h.aemeasurable measurable_id'.aestronglyMeasurable).symm
      _ = ∫ x, x ∂(gaussianReal (μ i) ⟨(σ_u u) ^ 2, sq_nonneg (σ_u u)⟩) := by rw [h.map_eq]
      _ = μ i := integral_id_gaussianReal
  have hcgf : ∀ i : Fin 2, ∀ u : ℕ, HasCGFUpperBound (E i u) (ψ i u) P :=
    fun i u ↦ hasCGFUpperBound_of_hasLaw_gaussianReal (hlaw i u)
  have hreg : ∀ i : Fin 2, ∀ u : ℕ, IsRegularRateFunction (fenchelLegendre (ψ i u)) := fun i u ↦ by
    dsimp [ψ]
    have hfun : fenchelLegendre (gaussianCGF (σ_u u)) = gaussianDual (σ_u u) := by
      ext ε; exact fenchelLegendre_gaussianCGF (hσ_pos u) ε
    rw [hfun]; exact isRegularRateFunction_gaussianDual (hσ_pos u)
  have hdecay : ∀ j : Fin 2, 0 < suboptimalityGap μ 1 j → HasGeneralizedPsiDecay (ψ j) s := by
    intro j _ u hu ε _
    have hu_max : max u 1 = u := Nat.max_eq_left hu
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    dsimp [ψ]
    rw [fenchelLegendre_gaussianCGF (hσ_pos 1), fenchelLegendre_gaussianCGF (hσ_pos u), hσ1,
      gaussianDual_def, gaussianDual_def]
    dsimp [σ_u]
    rw [hu_max, ← Real.rpow_natCast ((u : ℝ) ^ (-s / 2)) 2, ← Real.rpow_mul hu_pos.le]
    have hexp : -s / 2 * ((2 : ℕ) : ℝ) = -s := by norm_num
    rw [hexp, Real.rpow_neg hu_pos.le]
    have hupow : (u : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hu_pos s).ne'
    field_simp; linarith
  have hψ : ∀ j : Fin 2, 0 < suboptimalityGap μ 1 j →
      0 < fenchelLegendre (ψ j 1) (suboptimalityGap μ 1 j / 2) := fun j hΔ ↦ by
    dsimp [ψ]; rw [fenchelLegendre_gaussianCGF (hσ_pos 1), hσ1, gaussianDual_def]; positivity
  have hbound := mlUCB_pseudoRegret_le_add_five_mul hs hn hbest hpol hmeas hmean hcgf hreg hdecay hψ
  have hfilter : Finset.univ.filter (fun j : Fin 2 ↦ 0 < suboptimalityGap μ 1 j) = {0} := by
    ext j; fin_cases j <;> simp [suboptimalityGap_def, μ]
  rw [hfilter, Finset.sum_singleton, Finset.sum_singleton] at hbound
  have hΔ0 : suboptimalityGap μ 1 0 = 1 := by simp [suboptimalityGap_def, μ]
  have hψ0 : fenchelLegendre (ψ 0 1) (1 / 2) = 1 / 8 := by
    dsimp [ψ]; rw [fenchelLegendre_gaussianCGF (hσ_pos 1), hσ1, gaussianDual_def]; norm_num
  rw [hΔ0, hψ0] at hbound
  have hsimpl : (3 * log (n : ℝ) / (1 / 8 : ℝ)) = 24 * log (n : ℝ) := by ring
  linarith [hbound, show 1 * (3 * log (n : ℝ) / (1 / 8 : ℝ)) ^ (1 / s) + 5 * 1 =
    (24 * log (n : ℝ)) ^ (1 / s) + 5 by rw [hsimpl]; ring]

end ConcreteGaussianBandit

end Papers.arxiv_2601_01061
