module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Siddik Cadirci, Martin Singull,
   "Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix
   Changes", arXiv:2609.14506 (v1), https://arxiv.org/abs/2609.14506. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14506.BootstrapCalibration

/-!
# Family-Wise Error Control, Window Selection, and Online Detector (`arXiv:2609.14506v1`)

This module formalizes Sections 3.2–3.3 and Algorithm 1 of Mehmet Sıddık Çadırcı and
Martin Singull, *Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance
Matrix Changes* (`arXiv:2609.14506v1`, `main.tex` lines 384–471),
under standard Lean axioms:

* **Family-wise false-alarm control (`\label{eq:alpha-k}`, `\label{thm:fwer}`)**:
  `windowBlockCount`, `bonferroniLevel`, `natCast_mul_bonferroniLevel_le`, `fwer_control`,
  `fwer_control_monitoring`, `fwer_control_bootstrap`, `GaussianChangeProcess.fwer_control`, and
  concrete non-vacuity witnesses `exists_fwer_control_witness`, `exists_bootstrap_fwer_witness`.
* **Power-driven window selection (`\label{eq:pi-k}`–`\label{eq:kopt}`)**: `windowPower`,
  `requiredWindows`, `one_sub_pow_ge_iff_requiredWindows_le`,
  `prob_exists_alert_independent_windows`, and `optimalWindow`.
* **Online monitoring detector (`\label{alg:detector}`)**: `monitoringStepAlarm`,
  `monitoringHorizonAlarm`, Borel measurability, and `fwer_control_algorithm`.

## Main declarations

* `Papers.«arxiv-2609.14506».windowBlockCount`, `Papers.«arxiv-2609.14506».bonferroniLevel`,
  `Papers.«arxiv-2609.14506».fwer_control`, `Papers.«arxiv-2609.14506».fwer_control_monitoring`,
  `Papers.«arxiv-2609.14506».fwer_control_bootstrap`,
  `Papers.«arxiv-2609.14506».GaussianChangeProcess.fwer_control`,
  `Papers.«arxiv-2609.14506».exists_fwer_control_witness`,
  `Papers.«arxiv-2609.14506».exists_bootstrap_fwer_witness`.
* `Papers.«arxiv-2609.14506».windowPower`, `Papers.«arxiv-2609.14506».requiredWindows`,
  `Papers.«arxiv-2609.14506».one_sub_pow_ge_iff_requiredWindows_le`,
  `Papers.«arxiv-2609.14506».prob_exists_alert_independent_windows`,
  `Papers.«arxiv-2609.14506».optimalWindow`, `Papers.«arxiv-2609.14506».optimalWindow_mem`,
  `Papers.«arxiv-2609.14506».optimalWindow_min`.
* `Papers.«arxiv-2609.14506».monitoringStepAlarm`,
  `Papers.«arxiv-2609.14506».monitoringHorizonAlarm`,
  `Papers.«arxiv-2609.14506».measurableSet_monitoringStepAlarm`,
  `Papers.«arxiv-2609.14506».measurableSet_monitoringHorizonAlarm`,
  `Papers.«arxiv-2609.14506».fwer_control_algorithm`.

## Source correspondence

* Section 3.2 (`\label{eq:alpha-k}`, `\label{thm:fwer}`, lines 384–419): `windowBlockCount`,
  `bonferroniLevel`, `fwer_control`, `fwer_control_monitoring`, `fwer_control_bootstrap`,
  `GaussianChangeProcess.fwer_control`, `exists_fwer_control_witness`,
  `exists_bootstrap_fwer_witness`.
* Section 3.3 (`\label{eq:pi-k}`–`\label{eq:kopt}`, lines 421–446): `windowPower`,
  `requiredWindows`, `one_sub_pow_ge_iff_requiredWindows_le`,
  `prob_exists_alert_independent_windows`, `optimalWindow`.
* Algorithm 1 (`\label{alg:detector}`, lines 448–470): `monitoringStepAlarm`,
  `monitoringHorizonAlarm`, `measurableSet_monitoringStepAlarm`,
  `measurableSet_monitoringHorizonAlarm`, `fwer_control_algorithm`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal

namespace Papers.arxiv_2609_14506

/-! ### 1. Bonferroni Allocation and Family-Wise Error Rate Control -/

section FamilyWiseErrorControl

/-- Number of monitoring blocks $L_k = \lceil N_{\max} / k \rceil$ for candidate window size $k$
over monitoring horizon $N_{\max}$ (`\label{eq:alpha-k}`). -/
def windowBlockCount (N_max k : ℕ) : ℕ :=
  Nat.ceil ((N_max : ℝ) / k)

/-- Unfolding lemma for `windowBlockCount`. -/
theorem windowBlockCount_def (N_max k : ℕ) :
    windowBlockCount N_max k = Nat.ceil ((N_max : ℝ) / k) :=
  rfl

/-- Bonferroni scale-and-time local significance level (`\label{eq:alpha-k}`):
$\alpha_k = \frac{\alpha_{\mathrm{FWER}} \cdot \omega_k}{L_k}$. -/
def bonferroniLevel (α_fwer ω : ℝ) (L : ℕ) : ℝ :=
  α_fwer * ω / L

/-- Unfolding lemma for `bonferroniLevel`. -/
theorem bonferroniLevel_def (α_fwer ω : ℝ) (L : ℕ) :
    bonferroniLevel α_fwer ω L = α_fwer * ω / L :=
  rfl

/-- Product bound `(L : ℝ) * bonferroniLevel α_fwer ω L ≤ α_fwer * ω` whenever `0 ≤ α_fwer` and
`0 ≤ ω` (including the degenerate block-count case `L = 0`). -/
theorem natCast_mul_bonferroniLevel_le {α_fwer ω : ℝ} (hα : 0 ≤ α_fwer) (hω : 0 ≤ ω) (L : ℕ) :
    (L : ℝ) * bonferroniLevel α_fwer ω L ≤ α_fwer * ω := by
  by_cases hL : L = 0
  · subst hL; simp [bonferroniLevel_def, mul_nonneg hα hω]
  · have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    rw [bonferroniLevel_def, mul_div_cancel₀ _ hL_pos.ne']

/-- **Family-wise false-alarm control (`\label{thm:fwer}`)**:
if scale weights $\omega_k \ge 0$ sum to $1$ over $k \in \mathcal{K}$,
$\alpha_{\mathrm{FWER}} \ge 0$, and each pointwise null rejection probability satisfies
$\mathbb{P}_{H_0}(\delta_\ell(D;k) = 1) \le \alpha_k =
\frac{\alpha_{\mathrm{FWER}}\omega_k}{L_k}$ for all $k \in \mathcal{K}$ and $1 \le \ell \le L_k$,
then $\mathbb{P}_{H_0}\!\left(\bigcup_{k \in \mathcal{K}} \bigcup_{\ell = 1}^{L_k}
\{\delta_\ell(D;k) = 1\}\right) \le \alpha_{\mathrm{FWER}}$. -/
theorem fwer_control {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (K : Finset ℕ) (N_max : ℕ) (ω : ℕ → ℝ) (hω_nonneg : ∀ k ∈ K, 0 ≤ ω k)
    (hω_sum : ∑ k ∈ K, ω k = 1) {α_fwer : ℝ} (hα : 0 ≤ α_fwer) (δ : ℕ → ℕ → Ω → ℝ)
    (hcal : ∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
      P.real {x | δ k l x = 1} ≤ bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) :
    P.real (⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k), {x | δ k l x = 1}) ≤
      α_fwer := by
  have hterm : ∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
      P {x | δ k l x = 1} ≤
        ENNReal.ofReal (bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) := by
    intro k hk l hl
    calc P {x | δ k l x = 1}
        = ENNReal.ofReal (P.real {x | δ k l x = 1}) :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      _ ≤ ENNReal.ofReal (bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) :=
          ENNReal.ofReal_le_ofReal (hcal k hk l hl)
  have hreal_sum :
      (∑ k ∈ K, ∑ _l ∈ Finset.Icc 1 (windowBlockCount N_max k),
        bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) ≤ α_fwer := by
    calc (∑ k ∈ K, ∑ _l ∈ Finset.Icc 1 (windowBlockCount N_max k),
            bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k))
        = ∑ k ∈ K, (windowBlockCount N_max k : ℝ) *
            bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ∑ k ∈ K, α_fwer * ω k :=
          Finset.sum_le_sum fun k hk ↦ natCast_mul_bonferroniLevel_le hα (hω_nonneg k hk) _
      _ = α_fwer := by rw [← Finset.mul_sum, hω_sum, mul_one]
  have hP_union :
      P (⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k), {x | δ k l x = 1}) ≤
        ENNReal.ofReal α_fwer := by
    calc P (⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k), {x | δ k l x = 1})
        ≤ ∑ k ∈ K, P (⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k), {x | δ k l x = 1}) :=
          measure_biUnion_finset_le K _
      _ ≤ ∑ k ∈ K, ∑ l ∈ Finset.Icc 1 (windowBlockCount N_max k), P {x | δ k l x = 1} :=
          Finset.sum_le_sum fun k _ ↦
            measure_biUnion_finset_le (Finset.Icc 1 (windowBlockCount N_max k)) _
      _ ≤ ∑ k ∈ K, ∑ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
            ENNReal.ofReal (bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ hterm k hk l hl
      _ = ∑ k ∈ K, ENNReal.ofReal (∑ _l ∈ Finset.Icc 1 (windowBlockCount N_max k),
            bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          refine (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ?_).symm
          exact div_nonneg (mul_nonneg hα (hω_nonneg k hk)) (Nat.cast_nonneg _)
      _ = ENNReal.ofReal (∑ k ∈ K, ∑ _l ∈ Finset.Icc 1 (windowBlockCount N_max k),
            bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) := by
          refine (ENNReal.ofReal_sum_of_nonneg fun k hk ↦ ?_).symm
          exact Finset.sum_nonneg fun _ _ ↦
            div_nonneg (mul_nonneg hα (hω_nonneg k hk)) (Nat.cast_nonneg _)
      _ ≤ ENNReal.ofReal α_fwer := ENNReal.ofReal_le_ofReal hreal_sum
  exact ENNReal.toReal_le_of_le_ofReal hα hP_union

/-- **Family-wise false-alarm control for monitoring statistics and critical values**
(`\label{thm:fwer}`): if $\mathbb{P}_{H_0}(T_\ell(D;k) > c_{k,\alpha_k}^*(D)) \le \alpha_k$
for every $k \in \mathcal{K}$ and $1 \le \ell \le L_k$, then the global family-wise false-alarm
probability across all candidate windows and time blocks is at most $\alpha_{\mathrm{FWER}}$. -/
theorem fwer_control_monitoring {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : Finset ℕ) (N_max : ℕ) (ω : ℕ → ℝ)
    (hω_nonneg : ∀ k ∈ K, 0 ≤ ω k) (hω_sum : ∑ k ∈ K, ω k = 1) {α_fwer : ℝ} (hα : 0 ≤ α_fwer)
    (T : ℕ → ℕ → Ω → ℝ) (c : ℕ → Ω → ℝ)
    (hcal : ∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
      P.real {x | alertIndicator (T k l x) (c k x) = 1} ≤
        bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) :
    P.real (⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
        {x | alertIndicator (T k l x) (c k x) = 1}) ≤ α_fwer :=
  fwer_control K N_max ω hω_nonneg hω_sum hα (fun k l x ↦ alertIndicator (T k l x) (c k x)) hcal

/-- **Family-wise false-alarm control for bootstrap-calibrated spectral divergence monitoring**
(`\label{thm:fwer}`): specializes `fwer_control_monitoring` to the spectral monitoring statistics
`monitoringStat d k (relativeCov (S₀_hat x) (S_hat k l x))` and empirical bootstrap critical
values `bootstrapCriticalValue (fun b ↦ bootstrapStat d ρ (Xstar k b x) (Ystar k b x)) α_k` at
level `α_k = bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)`. -/
theorem fwer_control_bootstrap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n₀ B : ℕ} [NeZero B] (d : DivergenceKind) (ρ : ℝ)
    (K : Finset ℕ) (N_max : ℕ) (ω : ℕ → ℝ)
    (hω_nonneg : ∀ k ∈ K, 0 ≤ ω k) (hω_sum : ∑ k ∈ K, ω k = 1) {α_fwer : ℝ} (hα : 0 ≤ α_fwer)
    (S₀_hat : Ω → Matrix (Fin p) (Fin p) ℝ) (S_hat : ℕ → ℕ → Ω → Matrix (Fin p) (Fin p) ℝ)
    (Xstar : ℕ → Fin B → Ω → Fin n₀ → EuclideanSpace ℝ (Fin p))
    (Ystar : (k : ℕ) → Fin B → Ω → Fin k → EuclideanSpace ℝ (Fin p))
    (hcal : ∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
      P.real {x | alertIndicator
          (monitoringStat d k (relativeCov (S₀_hat x) (S_hat k l x)))
          (bootstrapCriticalValue (fun b ↦ bootstrapStat d ρ (Xstar k b x) (Ystar k b x))
            (bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k))) = 1} ≤
        bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) :
    P.real (⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
        {x | alertIndicator
          (monitoringStat d k (relativeCov (S₀_hat x) (S_hat k l x)))
          (bootstrapCriticalValue (fun b ↦ bootstrapStat d ρ (Xstar k b x) (Ystar k b x))
            (bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k))) = 1}) ≤ α_fwer :=
  fwer_control_monitoring K N_max ω hω_nonneg hω_sum hα
    (fun k l x ↦ monitoringStat d k (relativeCov (S₀_hat x) (S_hat k l x)))
    (fun k x ↦ bootstrapCriticalValue (fun b ↦ bootstrapStat d ρ (Xstar k b x) (Ystar k b x))
      (bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k))) hcal

/-- **Family-wise false-alarm control on `GaussianChangeProcess`** (`\label{thm:fwer}`):
for an online Gaussian monitoring process `G : GaussianChangeProcess Ω p`, historical window
`[1, n₀]`, block-start schedule `blockStart k l`, shrinkage weight `ρ`, and critical-value rule
`c k`, Bonferroni block calibration bounds the horizon-wide false-alarm probability under `G.P`
by `α_fwer`. -/
theorem GaussianChangeProcess.fwer_control {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (G : GaussianChangeProcess Ω p) (d : DivergenceKind) (ρ : ℝ) (n₀ : ℕ)
    (K : Finset ℕ) (N_max : ℕ) (blockStart : ℕ → ℕ → ℕ)
    (ω : ℕ → ℝ) (hω_nonneg : ∀ k ∈ K, 0 ≤ ω k) (hω_sum : ∑ k ∈ K, ω k = 1)
    {α_fwer : ℝ} (hα : 0 ≤ α_fwer) (c : ℕ → Ω → ℝ)
    (hcal : ∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
      G.P.real {x | alertIndicator
          (monitoringStat d k
            (relativeCov (shrinkageCov ρ (centeredWindowSampleCov G.X 1 n₀ x))
              (shrinkageCov ρ (centeredWindowSampleCov G.X (blockStart k l) k x))))
          (c k x) = 1} ≤
        bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) :
    G.P.real (⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
        {x | alertIndicator
          (monitoringStat d k
            (relativeCov (shrinkageCov ρ (centeredWindowSampleCov G.X 1 n₀ x))
              (shrinkageCov ρ (centeredWindowSampleCov G.X (blockStart k l) k x))))
          (c k x) = 1}) ≤ α_fwer :=
  fwer_control_monitoring K N_max ω hω_nonneg hω_sum hα
    (fun k l x ↦ monitoringStat d k
      (relativeCov (shrinkageCov ρ (centeredWindowSampleCov G.X 1 n₀ x))
        (shrinkageCov ρ (centeredWindowSampleCov G.X (blockStart k l) k x)))) c hcal

private def finUniformMeasure (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_finUniformMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (finUniformMeasure n) := by
  refine ⟨?_⟩
  simp only [finUniformMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

private lemma finUniformMeasure_real_singleton {n : ℕ} (x : Fin n) :
    (finUniformMeasure n).real ({x} : Set (Fin n)) = (n : ℝ)⁻¹ := by
  simp [finUniformMeasure, Measure.real, ENNReal.toReal_inv]

/-- **Non-vacuity witness for `fwer_control_monitoring`**:
explicit 20-state uniform probability space with candidate windows $\mathcal{K} = \{2, 5\}$,
horizon $N_{\max} = 10$ ($L_2 = 5$, $L_5 = 2$), equal weights $\omega_2 = \omega_5 = 1/2$,
budget $\alpha_{\mathrm{FWER}} = 1$, and nontrivial monitoring alarms satisfying every calibration
hypothesis. -/
theorem exists_fwer_control_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K : Finset ℕ) (N_max : ℕ) (ω : ℕ → ℝ) (α_fwer : ℝ)
      (T : ℕ → ℕ → Ω → ℝ) (c : ℕ → Ω → ℝ),
      (∀ k ∈ K, 0 ≤ ω k) ∧ (∑ k ∈ K, ω k = 1) ∧ 0 < α_fwer ∧
      (∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
        P.real {x | alertIndicator (T k l x) (c k x) = 1} ≤
          bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) ∧
      P.real (⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
          {x | alertIndicator (T k l x) (c k x) = 1}) ≤ α_fwer := by
  let Ω := Fin 20
  let P : Measure Ω := finUniformMeasure 20
  let instProb : IsProbabilityMeasure P := isProbabilityMeasure_finUniformMeasure 20
  let K : Finset ℕ := {2, 5}
  let N_max : ℕ := 10
  let ω : ℕ → ℝ := fun _ ↦ 1 / 2
  let α_fwer : ℝ := 1
  let T : ℕ → ℕ → Ω → ℝ := fun k l x ↦ if (k = 2 ∧ x.1 = l) ∨ (k = 5 ∧ x.1 < 5) then 2 else 0
  let c : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hω_nn : ∀ k ∈ K, 0 ≤ ω k := fun _ _ ↦ by norm_num [ω]
  have hω_sum : ∑ k ∈ K, ω k = 1 := by norm_num [K, ω]
  have hα_pos : 0 < α_fwer := by norm_num [α_fwer]
  have hcal : ∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
      P.real {x | alertIndicator (T k l x) (c k x) = 1} ≤
        bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k) := by
    intro k hk l hl
    fin_cases hk
    · have hL2 : windowBlockCount N_max 2 = 5 := by rw [windowBlockCount_def]; norm_num [N_max]
      rw [hL2] at hl ⊢
      have hsub : {x : Ω | alertIndicator (T 2 l x) (c 2 x) = 1} ⊆
          ({⟨l, by simp only [Finset.mem_Icc] at hl; omega⟩} : Set Ω) := by
        intro x hx
        simp only [Set.mem_ofPred_eq, alertIndicator_eq_one_iff, T, c] at hx
        split_ifs at hx with hcond
        · rcases hcond with ⟨_, hxl⟩ | ⟨h25, _⟩
          · exact Fin.ext hxl
          · norm_num at h25
        · norm_num at hx
      refine (measureReal_mono hsub).trans ?_
      rw [finUniformMeasure_real_singleton]; norm_num [bonferroniLevel_def, α_fwer, ω]
    · have hL5 : windowBlockCount N_max 5 = 2 := by rw [windowBlockCount_def]; norm_num [N_max]
      rw [hL5]
      have hsub : {x : Ω | alertIndicator (T 5 l x) (c 5 x) = 1} ⊆
          ((Finset.Iio (⟨5, by decide⟩ : Ω) : Finset Ω) : Set Ω) := by
        intro x hx
        simp only [Set.mem_ofPred_eq, alertIndicator_eq_one_iff, T, c] at hx
        split_ifs at hx with hcond
        · rcases hcond with ⟨h52, _⟩ | ⟨_, hx5⟩
          · norm_num at h52
          · exact Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr hx5)
        · norm_num at hx
      have hcard : (Finset.Iio (⟨5, by decide⟩ : Ω)).card = 5 := by decide
      refine (measureReal_mono hsub).trans ?_
      simp only [P, finUniformMeasure, Measure.real, smul_apply, smul_eq_mul,
        Measure.count_apply_finset, hcard, ENNReal.toReal_mul, ENNReal.toReal_inv]
      norm_num [bonferroniLevel_def, α_fwer, ω]
  exact ⟨Ω, inferInstance, P, instProb, K, N_max, ω, α_fwer, T, c, hω_nn, hω_sum, hα_pos, hcal,
    fwer_control_monitoring K N_max ω hω_nn hω_sum hα_pos.le T c hcal⟩

private def bootUnitVec (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if j % 2 = 0 then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![1, -1]

private lemma sampleCovOfSample_bootUnitVec_two :
    sampleCovOfSample (fun j : Fin 2 ↦ bootUnitVec j.1) = 1 := by
  ext i r; rw [sampleCovOfSample_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases r <;> norm_num [bootUnitVec]

private lemma sampleCovOfSample_bootUnitVec_four :
    sampleCovOfSample (fun j : Fin 4 ↦ bootUnitVec j.1) = 1 := by
  ext i r; rw [sampleCovOfSample_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases r <;> norm_num [bootUnitVec]

private lemma sampleCovOfSample_scaledBasis_two :
    sampleCovOfSample (![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 2]] :
      Fin 2 → EuclideanSpace ℝ (Fin 2)) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i r; rw [sampleCovOfSample_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases r <;> norm_num

/-- **Non-vacuity witness for `fwer_control_bootstrap` in dimension `p = 2`**:
for every `d : DivergenceKind`, constructs a 16-state probability space with multi-scale windows
$\mathcal{K} = \{2, 4\}$, horizon $N_{\max} = 4$, budget $\alpha_{\mathrm{FWER}} = 1/2 < 1$,
actual `Fin 2` sample covariances, `monitoringStat`, and `bootstrapCriticalValue` on
`bootstrapStat`, such that alarms fire with strictly positive probability while the family-wise
false-alarm probability is bounded by $\alpha_{\mathrm{FWER}}$. -/
theorem exists_bootstrap_fwer_witness (d : DivergenceKind) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K : Finset ℕ) (N_max : ℕ) (ω : ℕ → ℝ) (α_fwer : ℝ)
      (S₀_hat : Ω → Matrix (Fin 2) (Fin 2) ℝ)
      (S_hat : ℕ → ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ)
      (Xstar : ℕ → Fin 2 → Ω → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (Ystar : (k : ℕ) → Fin 2 → Ω → Fin k → EuclideanSpace ℝ (Fin 2)),
      let T : ℕ → ℕ → Ω → ℝ :=
        fun k l x ↦ monitoringStat d k (relativeCov (S₀_hat x) (S_hat k l x))
      let c : ℕ → Ω → ℝ := fun k x ↦
        bootstrapCriticalValue (fun b ↦ bootstrapStat d 0 (Xstar k b x) (Ystar k b x))
          (bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k))
      (∀ k ∈ K, 0 ≤ ω k) ∧ (∑ k ∈ K, ω k = 1) ∧ 0 < α_fwer ∧ α_fwer < 1 ∧
      (∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
        P.real {x | alertIndicator (T k l x) (c k x) = 1} ≤
          bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k)) ∧
      0 < P.real (⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
          {x | alertIndicator (T k l x) (c k x) = 1}) ∧
      P.real (⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
          {x | alertIndicator (T k l x) (c k x) = 1}) ≤ α_fwer := by
  let Ω := Fin 16
  let P : Measure Ω := finUniformMeasure 16
  let instProb : IsProbabilityMeasure P := isProbabilityMeasure_finUniformMeasure 16
  let K : Finset ℕ := {2, 4}
  let N_max : ℕ := 4
  let ω : ℕ → ℝ := fun _ ↦ 1 / 2
  let α_fwer : ℝ := 1 / 2
  let S_alt : Matrix (Fin 2) (Fin 2) ℝ :=
    sampleCovOfSample (![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 2]] :
      Fin 2 → EuclideanSpace ℝ (Fin 2))
  let S₀_hat : Ω → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ sampleCovOfSample (fun j : Fin 2 ↦ bootUnitVec j.1)
  let S_hat : ℕ → ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ := fun k l x ↦
    if k = 2 ∧ l = 1 ∧ x = 0 then S_alt else sampleCovOfSample (fun j : Fin 2 ↦ bootUnitVec j.1)
  let Xstar : ℕ → Fin 2 → Ω → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ _ j ↦ bootUnitVec j.1
  let Ystar : (k : ℕ) → Fin 2 → Ω → Fin k → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ j ↦ bootUnitVec j.1
  let c_crit : ℕ → Ω → ℝ := fun k x ↦
    bootstrapCriticalValue (fun b ↦ bootstrapStat d 0 (Xstar k b x) (Ystar k b x))
      (bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k))
  have hL2 : windowBlockCount N_max 2 = 2 := by rw [windowBlockCount_def]; norm_num [N_max]
  have hL4 : windowBlockCount N_max 4 = 1 := by rw [windowBlockCount_def]; norm_num [N_max]
  have hcrit_zero : ∀ k ∈ K, ∀ x : Ω, c_crit k x = 0 := by
    intro k hk x
    have hstat : ∀ b : Fin 2, bootstrapStat d 0 (Xstar k b x) (Ystar k b x) = 0 := fun b ↦ by
      fin_cases hk <;>
        simp only [bootstrapStat_def, bootstrapRelativeCov_zero, Xstar, Ystar,
          sampleCovOfSample_bootUnitVec_two, sampleCovOfSample_bootUnitVec_four,
          relativeCov_self Matrix.PosDef.one, monitoringStat_one]
    have hα_bounds : 0 ≤ bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k) ∧
        bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k) < 1 := by
      fin_cases hk
      · rw [hL2]; norm_num [bonferroniLevel_def, α_fwer, ω]
      · rw [hL4]; norm_num [bonferroniLevel_def, α_fwer, ω]
    change bootstrapCriticalValue _ _ = 0; simp_rw [hstat]
    refine le_antisymm ?_ (bootstrapCriticalValue_nonneg (fun _ ↦ le_rfl) hα_bounds.1 hα_bounds.2)
    simpa using bootstrapCriticalValue_le_sup (fun _ : Fin 2 ↦ (0 : ℝ)) hα_bounds.1 hα_bounds.2
  have hω_nn : ∀ k ∈ K, 0 ≤ ω k := fun _ _ ↦ by norm_num [ω]
  have hω_sum : ∑ k ∈ K, ω k = 1 := by norm_num [K, ω]
  have hcal : ∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
      P.real {x | alertIndicator
          (monitoringStat d k (relativeCov (S₀_hat x) (S_hat k l x))) (c_crit k x) = 1} ≤
        bonferroniLevel α_fwer (ω k) (windowBlockCount N_max k) := by
    intro k hk l _
    have hsub : {x : Ω | alertIndicator
        (monitoringStat d k (relativeCov (S₀_hat x) (S_hat k l x))) (c_crit k x) = 1} ⊆
        ({0} : Set Ω) := by
      intro x hx
      rw [Set.mem_ofPred_eq, hcrit_zero k hk x, alertIndicator_eq_one_iff] at hx
      by_contra hx0; rw [Set.mem_singleton_iff] at hx0
      have hsame : S_hat k l x = 1 := by simp [S_hat, hx0, sampleCovOfSample_bootUnitVec_two]
      have hS0 : S₀_hat x = 1 := sampleCovOfSample_bootUnitVec_two
      rw [hS0, hsame, relativeCov_self Matrix.PosDef.one, monitoringStat_one] at hx
      exact lt_irrefl 0 hx
    refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
    rw [finUniformMeasure_real_singleton]
    fin_cases hk
    · rw [hL2]; norm_num [bonferroniLevel_def, α_fwer, ω]
    · rw [hL4]; norm_num [bonferroniLevel_def, α_fwer, ω]
  have hpos_union : 0 < P.real (⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
      {x | alertIndicator
        (monitoringStat d k (relativeCov (S₀_hat x) (S_hat k l x))) (c_crit k x) = 1}) := by
    have hSalt_eq : S_alt = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      sampleCovOfSample_scaledBasis_two
    have hSalt_pd : S_alt.PosDef := hSalt_eq ▸ Matrix.PosDef.one.smul (by norm_num)
    have hSalt_ne : S_alt ≠ 1 := by
      rw [hSalt_eq]; intro h
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num at h00
    have h2K : 2 ∈ K := by simp [K]
    have h1L : 1 ∈ Finset.Icc 1 (windowBlockCount N_max 2) := by rw [hL2]; decide
    have h0_mem : ({0} : Set Ω) ⊆ ⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
        {x | alertIndicator
          (monitoringStat d k (relativeCov (S₀_hat x) (S_hat k l x))) (c_crit k x) = 1} := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
      refine Set.mem_biUnion h2K (Set.mem_biUnion h1L ?_)
      rw [Set.mem_ofPred_eq, hcrit_zero 2 h2K 0, alertIndicator_eq_one_iff]
      have hS0 : S₀_hat 0 = 1 := sampleCovOfSample_bootUnitVec_two
      have hS1 : S_hat 2 1 0 = S_alt := by simp [S_hat]
      rw [hS0, hS1, monitoringStat_def]
      exact mul_pos (by norm_num)
        (spectralDivergence_relativeCov_pos_of_ne d Matrix.PosDef.one hSalt_pd hSalt_ne)
    have hP0_pos : (0 : ℝ) < P.real ({0} : Set Ω) := by
      rw [finUniformMeasure_real_singleton]; norm_num
    exact hP0_pos.trans_le (measureReal_mono h0_mem (measure_ne_top P _))
  exact ⟨Ω, inferInstance, P, instProb, K, N_max, ω, α_fwer, S₀_hat, S_hat, Xstar, Ystar,
    hω_nn, hω_sum, by norm_num [α_fwer], by norm_num [α_fwer], hcal, hpos_union,
    fwer_control_bootstrap d 0 K N_max ω hω_nn hω_sum (by norm_num [α_fwer])
      S₀_hat S_hat Xstar Ystar hcal⟩

end FamilyWiseErrorControl

/-! ### 2. Power-Driven Window Selection -/

section WindowSelection

/-- Single-window post-change detection power (`\label{eq:pi-k}`):
$\pi_k(D; \Psi_\star) = \mathbb{P}_{\Psi_\star}\{T_t(D;k) > c_{k,\alpha_k}^*(D)\}$. -/
def windowPower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T c : Ω → ℝ) : ℝ :=
  P.real {ω | c ω < T ω}

/-- Unfolding lemma for `windowPower`. -/
theorem windowPower_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T c : Ω → ℝ) :
    windowPower P T c = P.real {ω | c ω < T ω} :=
  rfl

/-- Number of post-shift windows required to reach detection probability at least $\beta$
(`\label{eq:m-k}`):
$m_k(\beta, D; \Psi_\star) = \left\lceil \frac{\log(1 - \beta)}{\log(1 - \pi_k(D; \Psi_\star))}
\right\rceil$. -/
def requiredWindows (β pwr : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 - β) / Real.log (1 - pwr))

/-- Unfolding lemma for `requiredWindows`. -/
theorem requiredWindows_def (β pwr : ℝ) :
    requiredWindows β pwr = Nat.ceil (Real.log (1 - β) / Real.log (1 - pwr)) :=
  rfl

/-- **Detection-threshold equivalence (`\label{eq:m-k}`)**:
for target power $\beta < 1$ and per-window detection power $\pi \in (0, 1)$,
$1 - (1 - \pi)^m \ge \beta$ holds if and only if $m \ge \lceil \log(1-\beta)/\log(1-\pi) \rceil$. -/
theorem one_sub_pow_ge_iff_requiredWindows_le {β pwr : ℝ} (hβ1 : β < 1)
    (hpwr0 : 0 < pwr) (hpwr1 : pwr < 1) (m : ℕ) :
    β ≤ 1 - (1 - pwr) ^ m ↔ requiredWindows β pwr ≤ m := by
  have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have h1mpwr_pos : 0 < 1 - pwr := sub_pos.mpr hpwr1
  have h1mpwr_lt : 1 - pwr < 1 := sub_lt_self 1 hpwr0
  have hlog_neg : Real.log (1 - pwr) < 0 := Real.log_neg h1mpwr_pos h1mpwr_lt
  rw [requiredWindows_def, Nat.ceil_le, div_le_iff_of_neg hlog_neg,
    ← Real.log_rpow h1mpwr_pos, Real.rpow_natCast,
    Real.log_le_log_iff (pow_pos h1mpwr_pos m) h1mβ_pos]
  constructor <;> intro h <;> linarith

/-- **Independent post-shift window detection probability (`\label{eq:m-k}`)**:
if $m$ post-shift window alert events $A_0, \ldots, A_{m-1}$ arise from an independent sequence
under probability measure $P$ and each has probability $P(A_i) = \pi$, then
$P\!\left(\bigcup_{i=0}^{m-1} A_i\right) = 1 - (1 - \pi)^m$. -/
theorem prob_exists_alert_independent_windows {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hA_meas : ∀ i, MeasurableSet (A i)) (hA_indep : iIndepSet A P)
    {pwr : ℝ} (hprob : ∀ i, P.real (A i) = pwr) (m : ℕ) :
    P.real (⋃ i ∈ Finset.range m, A i) = 1 - (1 - pwr) ^ m := by
  have huniv : P.real Set.univ = 1 := by simp [Measure.real]
  have hpwr1 : pwr ≤ 1 := by
    rw [← hprob 0, ← huniv]; exact measureReal_mono (Set.subset_univ _)
  have hunion_meas : MeasurableSet (⋃ i ∈ Finset.range m, A i) :=
    Finset.measurableSet_biUnion (Finset.range m) fun i _ ↦ hA_meas i
  have hinter : (⋃ i ∈ Finset.range m, A i)ᶜ = ⋂ i ∈ Finset.range m, (A i)ᶜ := by ext x; simp
  have hprod : P (⋂ i ∈ Finset.range m, (A i)ᶜ) = ∏ i ∈ Finset.range m, P (A i)ᶜ :=
    (iIndepSet_iff A P).mp hA_indep (Finset.range m) fun i _ ↦
      (MeasurableSpace.GenerateMeasurable.basic (A i) (Set.mem_singleton (A i))).compl
  have hP_compl : ∀ i, P (A i)ᶜ = ENNReal.ofReal (1 - pwr) := fun i ↦ by
    have hpi : (P (A i)).toReal = pwr := hprob i
    rw [measure_compl (hA_meas i) (measure_ne_top P (A i)), measure_univ,
      ← ENNReal.ofReal_toReal (measure_ne_top P (A i)), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, hpi]
  have hP_compl_eq : P (⋃ i ∈ Finset.range m, A i)ᶜ = ENNReal.ofReal ((1 - pwr) ^ m) := by
    rw [hinter, hprod]; simp_rw [hP_compl]
    rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (sub_nonneg.mpr hpwr1)]
  have hcompl_eq : P.real (⋃ i ∈ Finset.range m, A i)ᶜ = (1 - pwr) ^ m := by
    rw [Measure.real, hP_compl_eq, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hpwr1) m)]
  rw [measureReal_compl hunion_meas, huniv] at hcompl_eq
  linarith

/-- **Optimal detection-delay window (`\label{eq:kopt}`)**:
$k_{\mathrm{opt}}(D; \Psi_\star) \in \arg\min_{k \in \mathcal{K}}\;
k \cdot m_k(\beta, D; \Psi_\star)$. -/
def optimalWindow (K : Finset ℕ) (hK : K.Nonempty) (β : ℝ) (pwr : ℕ → ℝ) : ℕ :=
  Classical.choose (K.exists_min_image (fun k ↦ k * requiredWindows β (pwr k)) hK)

/-- Membership of `optimalWindow` in the candidate window set `K`. -/
theorem optimalWindow_mem (K : Finset ℕ) (hK : K.Nonempty) (β : ℝ) (pwr : ℕ → ℝ) :
    optimalWindow K hK β pwr ∈ K :=
  (Classical.choose_spec (K.exists_min_image (fun k ↦ k * requiredWindows β (pwr k)) hK)).1

/-- Minimum expected-delay optimality of `optimalWindow` over `K` (`\label{eq:kopt}`). -/
theorem optimalWindow_min (K : Finset ℕ) (hK : K.Nonempty) (β : ℝ) (pwr : ℕ → ℝ) :
    ∀ k ∈ K,
      optimalWindow K hK β pwr * requiredWindows β (pwr (optimalWindow K hK β pwr)) ≤
        k * requiredWindows β (pwr k) :=
  (Classical.choose_spec (K.exists_min_image (fun k ↦ k * requiredWindows β (pwr k)) hK)).2

end WindowSelection

/-! ### 3. Bootstrap-Calibrated Online Monitoring System (`\label{alg:detector}`) -/

section OnlineDetectorAlgorithm

/-- **Single-step multi-scale alarm predicate** (`\label{alg:detector}`): triggers an alarm when
`alertIndicator (T k ω) (c k ω) = 1` for some candidate window `k ∈ K`. -/
def monitoringStepAlarm {Ω : Type*} (K : Finset ℕ) (T c : ℕ → Ω → ℝ) (ω : Ω) : Prop :=
  ∃ k ∈ K, alertIndicator (T k ω) (c k ω) = 1

/-- Definitional characterization of `monitoringStepAlarm`. -/
theorem monitoringStepAlarm_def {Ω : Type*} (K : Finset ℕ) (T c : ℕ → Ω → ℝ) (ω : Ω) :
    monitoringStepAlarm K T c ω ↔ ∃ k ∈ K, alertIndicator (T k ω) (c k ω) = 1 :=
  Iff.rfl

/-- Threshold-exceedance characterization `monitoringStepAlarm K T c ω ↔ ∃ k ∈ K, c k ω < T k ω`. -/
theorem monitoringStepAlarm_iff_lt {Ω : Type*} (K : Finset ℕ) (T c : ℕ → Ω → ℝ) (ω : Ω) :
    monitoringStepAlarm K T c ω ↔ ∃ k ∈ K, c k ω < T k ω := by
  simp only [monitoringStepAlarm_def, alertIndicator_eq_one_iff]

/-- Event representation of `monitoringStepAlarm` as a finite union over `k ∈ K`. -/
theorem setOf_monitoringStepAlarm {Ω : Type*} (K : Finset ℕ) (T c : ℕ → Ω → ℝ) :
    {ω | monitoringStepAlarm K T c ω} = ⋃ k ∈ K, {ω | alertIndicator (T k ω) (c k ω) = 1} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, monitoringStepAlarm_def]

/-- Borel measurability of the single-step alarm event `{ω | monitoringStepAlarm K T c ω}`. -/
theorem measurableSet_monitoringStepAlarm {Ω : Type*} [MeasurableSpace Ω] (K : Finset ℕ)
    {T c : ℕ → Ω → ℝ} (hT : ∀ k ∈ K, Measurable (T k)) (hc : ∀ k ∈ K, Measurable (c k)) :
    MeasurableSet {ω | monitoringStepAlarm K T c ω} := by
  rw [setOf_monitoringStepAlarm]
  refine Finset.measurableSet_biUnion K fun k hk ↦ ?_
  rw [setOf_alertIndicator_eq_one]
  exact measurableSet_lt (hc k hk) (hT k hk)

/-- **Horizon-wide multi-scale alarm predicate** (`\label{alg:detector}`): triggers an alarm over
monitoring horizon `N_max` iff for some `k ∈ K` and block `l ∈ [1, windowBlockCount N_max k]`,
`alertIndicator (T k l ω) (c k ω) = 1`. -/
def monitoringHorizonAlarm {Ω : Type*} (K : Finset ℕ) (N_max : ℕ)
    (T : ℕ → ℕ → Ω → ℝ) (c : ℕ → Ω → ℝ) (ω : Ω) : Prop :=
  ∃ k ∈ K, ∃ l ∈ Finset.Icc 1 (windowBlockCount N_max k), alertIndicator (T k l ω) (c k ω) = 1

/-- Definitional characterization of `monitoringHorizonAlarm`. -/
theorem monitoringHorizonAlarm_def {Ω : Type*} (K : Finset ℕ) (N_max : ℕ)
    (T : ℕ → ℕ → Ω → ℝ) (c : ℕ → Ω → ℝ) (ω : Ω) :
    monitoringHorizonAlarm K N_max T c ω ↔
      ∃ k ∈ K, ∃ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
        alertIndicator (T k l ω) (c k ω) = 1 :=
  Iff.rfl

/-- Threshold-exceedance characterization of `monitoringHorizonAlarm`. -/
theorem monitoringHorizonAlarm_iff_lt {Ω : Type*} (K : Finset ℕ) (N_max : ℕ)
    (T : ℕ → ℕ → Ω → ℝ) (c : ℕ → Ω → ℝ) (ω : Ω) :
    monitoringHorizonAlarm K N_max T c ω ↔
      ∃ k ∈ K, ∃ l ∈ Finset.Icc 1 (windowBlockCount N_max k), c k ω < T k l ω := by
  simp only [monitoringHorizonAlarm_def, alertIndicator_eq_one_iff]

/-- Event representation of `monitoringHorizonAlarm` as a double finite union over `k ∈ K` and
`l ∈ [1, windowBlockCount N_max k]`. -/
theorem setOf_monitoringHorizonAlarm {Ω : Type*} (K : Finset ℕ) (N_max : ℕ)
    (T : ℕ → ℕ → Ω → ℝ) (c : ℕ → Ω → ℝ) :
    {ω | monitoringHorizonAlarm K N_max T c ω} =
      ⋃ k ∈ K, ⋃ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
        {ω | alertIndicator (T k l ω) (c k ω) = 1} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, monitoringHorizonAlarm_def]

/-- Borel measurability of the horizon alarm event `{ω | monitoringHorizonAlarm K N_max T c ω}`. -/
theorem measurableSet_monitoringHorizonAlarm {Ω : Type*} [MeasurableSpace Ω]
    (K : Finset ℕ) (N_max : ℕ) {T : ℕ → ℕ → Ω → ℝ} {c : ℕ → Ω → ℝ}
    (hT : ∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k), Measurable (T k l))
    (hc : ∀ k ∈ K, Measurable (c k)) :
    MeasurableSet {ω | monitoringHorizonAlarm K N_max T c ω} := by
  rw [setOf_monitoringHorizonAlarm]
  refine Finset.measurableSet_biUnion K fun k hk ↦ ?_
  refine Finset.measurableSet_biUnion (Finset.Icc 1 (windowBlockCount N_max k)) fun l hl ↦ ?_
  rw [setOf_alertIndicator_eq_one]
  exact measurableSet_lt (hc k hk) (hT k hk l hl)

/-- **Family-wise false-alarm guarantee for the online monitoring detector (`\label{alg:detector}`,
`\label{thm:fwer}`)**: under Bonferroni block calibration, the probability that
`monitoringHorizonAlarm K N_max T c` triggers an alarm over `[1, L_k]` for any `k ∈ K` is at most
`α_fwer`. -/
theorem fwer_control_algorithm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : Finset ℕ) (N_max : ℕ) (ω_wt : ℕ → ℝ)
    (hω_nonneg : ∀ k ∈ K, 0 ≤ ω_wt k) (hω_sum : ∑ k ∈ K, ω_wt k = 1)
    {α_fwer : ℝ} (hα : 0 ≤ α_fwer) (T : ℕ → ℕ → Ω → ℝ) (c : ℕ → Ω → ℝ)
    (hcal : ∀ k ∈ K, ∀ l ∈ Finset.Icc 1 (windowBlockCount N_max k),
      P.real {ω | alertIndicator (T k l ω) (c k ω) = 1} ≤
        bonferroniLevel α_fwer (ω_wt k) (windowBlockCount N_max k)) :
    P.real {ω | monitoringHorizonAlarm K N_max T c ω} ≤ α_fwer := by
  rw [setOf_monitoringHorizonAlarm]
  exact fwer_control_monitoring K N_max ω_wt hω_nonneg hω_sum hα T c hcal

end OnlineDetectorAlgorithm

end Papers.arxiv_2609_14506

end
