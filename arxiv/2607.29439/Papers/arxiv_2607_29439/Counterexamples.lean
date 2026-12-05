module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Daniel Stiebel, "When does
   admission control reduce congestion? A stochastic ordering approach", arXiv:2607.29439,
   https://arxiv.org/abs/2607.29439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_29439.CounterexamplesSetup

/-!
# Counterexamples 1 & 2 and Busy-Period Ineffectiveness (`SyS.tex`, §§4.3–4.4, Remark 9)

Formalization of Counterexamples 1 and 2 of `arXiv:2607.29439` (`SyS.tex`, lines 998–1225,
1340–1342):
- Counterexample 1 (Theorem 1, `SyS.tex`, lines 998–1128), including upper bound eq. (1), lower
  bound eq. (2), and Remark 9 initial busy-period ineffectiveness (`counterexample_one`).
- Counterexample 2 (Theorem 2, `SyS.tex`, lines 1130–1225), including intermediate equations (3)
  and (4), and Remark 9 initial busy-period ineffectiveness (`counterexample_two`).

## Main declarations

- `counterexampleOneService`, `counterexampleOne_upperBound_eq7`,
  `counterexampleOne_lowerBound_eq8`, `counterexample_one`.
- `counterexampleTwoService`, `counterexampleTwo_eq11`, `counterexampleTwo_eq12`,
  `counterexample_two`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439v1`):
- Theorem 1 & eqs. (1)–(2) (`SyS.tex`, lines 998–1128, ,
  , ): `counterexampleOneService`,
  `counterexampleOne_upperBound_eq7`, `counterexampleOne_lowerBound_eq8`, `counterexample_one`.
- Theorem 2 & eqs. (3)–(4) (`SyS.tex`, lines 1130–1225, ,
  ): `counterexampleTwoService`, `counterexampleTwo_eq11`,
  `counterexampleTwo_eq12`, `counterexample_two`.
- Remark 9 (`SyS.tex`, lines 1340–1342): `¬ IsInitiallyBusyPeriodEffective` conclusions in
  `counterexample_one` and `counterexample_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Part 4: Counterexample 1 (`SyS.tex`, §4.3, Theorem 1, eqs. (1)–(2)) -/

/-- Counterexample 1 service map $\varphi_1(1) = 10$, $\varphi_1(y) = 1$ for $y \ne 1$
(`SyS.tex`, lines 999–1005). -/
noncomputable def counterexampleOneService (y : ℝ) : ℝ := if y = 1 then 10 else 1

theorem counterexampleOneService_def :
    counterexampleOneService = fun y : ℝ ↦ if y = 1 then 10 else 1 := by rfl

@[simp] theorem counterexampleOneService_one : counterexampleOneService 1 = 10 := by
  simp [counterexampleOneService]

@[simp] theorem counterexampleOneService_two : counterexampleOneService 2 = 1 := by
  norm_num [counterexampleOneService]

@[fun_prop] theorem measurable_counterexampleOneService : Measurable counterexampleOneService :=
  Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const

theorem counterexampleOneService_pos (y : ℝ) : 0 < counterexampleOneService y := by
  unfold counterexampleOneService; split_ifs <;> norm_num

section CounterexampleOneAndTwo

private lemma two_type_post_one_baseline {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    (hφ2 : φ 2 = 1) :
    let B := ceB lam_h hlam q hq φ hφ hφ_pos
    ∀ᵐ ω ∂ceP lam_h q φ hφ,
      ω ∈ (noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos)ᶜ →
        B.workload ω 2 ≤ 2 ∧
        ((∀ i < renewalCountNat impatientGap 1 (shiftAt 1 ω), ((shiftAt 1 ω).2.1 i).1 ≠ 2) →
          B.workload ω 2 = 1) ∧
        ((∃ i < renewalCountNat impatientGap 1 (shiftAt 1 ω), ((shiftAt 1 ω).2.1 i).1 = 2) →
          B.workload ω 2 = 2) := by
  let B := ceB lam_h hlam q hq φ hφ hφ_pos
  filter_upwards [ae_good_paths hlam hq hφ hφ_pos,
    baseline_before_one_characterization hlam hq hφ hφ_pos hφ2.ge] with ω hω hchar hEc
  rcases hω with ⟨hτ, hpos, hcount, hY, hS, _, _, hno2, hBS, hCS⟩
  have hBW1 : B.workload ω 1 = 2 := by
    have h1 := (hchar.2.2 (by
      simpa only [noEarlyJoinEvent_def, ceB_def, B, Set.mem_compl_iff,
        Set.mem_ofPred_eq] using hEc)).1
    rw [hφ2] at h1; linarith
  rcases post_one_model_dynamics hlam hq hφ hφ_pos hτ hpos hcount hS hBS hCS with
    ⟨hτ'_valid, hT_after, hB_dyn, _⟩
  rcases hB_dyn 2 (by norm_num) hBW1 with ⟨_, hW2_eq, hu'_eq⟩
  let N := renewalCountNat impatientGap 1 ω
  let τ' : ℕ → ℝ≥0 := fun k ↦ impatientArrival (N + k) ω - 1
  let u' : ℕ → ℝ := fun k ↦ B.jump (N + k) ω
  have h_lt1 : ∀ k, τ' k ≤ 1 ↔ k < renewalCountNat impatientGap 1 (shiftAt 1 ω) := fun k ↦ by
    rw [(shiftAt_arrival_and_count 1 1 hτ hpos hcount).2.2.2.1, lt_arrivalCountSeq_iff hτ'_valid]
  have hno_at1 : ∀ k, τ' k ≠ 1 := fun k heq ↦ hno2 (N + k) <| by
    have hgt1 := hT_after k
    rw [← NNReal.coe_inj, NNReal.coe_sub hgt1.le] at heq
    rw [← NNReal.coe_inj]; norm_num at heq ⊢; linarith
  have hwp := workloadPath_one_two_type hτ'_valid hno_at1 (fun k ↦ hY (N + k)) hφ_pos hφ2.ge
    (fun k ↦ B.jump_nonneg (N + k) ω) hu'_eq
  have hno2_case :
      (∀ i < renewalCountNat impatientGap 1 (shiftAt 1 ω), ((shiftAt 1 ω).2.1 i).1 ≠ 2) →
        B.workload ω 2 = 1 := fun hno2' ↦ by
    rw [hW2_eq]
    exact hwp.2.1 (hwp.1.mpr fun k hk ↦ by
      simpa only [shiftAt_def] using hno2' k ((h_lt1 k).mp hk))
  have hsome2_case :
      (∃ i < renewalCountNat impatientGap 1 (shiftAt 1 ω), ((shiftAt 1 ω).2.1 i).1 = 2) →
        B.workload ω 2 = 2 := fun hex ↦ by
    have hex' : ∃ k, τ' k ≤ 1 ∧ u' k ≠ 0 := by
      by_contra h0; push Not at h0; rcases hex with ⟨i, hi, hi2⟩
      exact hwp.1.mp h0 i ((h_lt1 i).mpr hi) (by simpa only [shiftAt_def] using hi2)
    rw [hW2_eq, hwp.2.2 hex', hφ2]; norm_num
  refine ⟨?_, hno2_case, hsome2_case⟩
  by_cases hex : ∃ i < renewalCountNat impatientGap 1 (shiftAt 1 ω), ((shiftAt 1 ω).2.1 i).1 = 2
  · exact (hsome2_case hex).le
  · push Not at hex; exact (hno2_case hex).le.trans (by norm_num)

private lemma measurableSet_first_in_interval_type (s : ℝ≥0) :
    MeasurableSet {ω : ImpatientSpace | ω.1 0 < s ∧ (ω.2.1 0).1 = 1} :=
  (measurableSet_lt ((measurable_pi_apply 0).comp measurable_fst) measurable_const).inter
    ((measurableSet_singleton (1 : ℝ)).preimage
      (measurable_fst.comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))))

private lemma post_one_controlled_first_join {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ_pos : ∀ y, 0 < φ y)
    (hφ2 : 1 ≤ φ 2) {s : ℝ≥0} (hs : s ≤ 1) :
    let P := ceP lam_h q φ hφ; let C := ceC lam_h hlam q hq φ hφ hφ_pos
    let E := noEarlyJoinEvent lam_h hlam q hq φ hφ hφ_pos
    ∀ᵐ ω ∂P, ω ∈ Eᶜ → (shiftAt 1 ω).1 0 < s → ((shiftAt 1 ω).2.1 0).1 = 1 →
      let N := renewalCountNat impatientGap 1 ω
      let τ' : ℕ → ℝ≥0 := fun k ↦ impatientArrival (N + k) ω - 1
      let u' : ℕ → ℝ := fun k ↦ C.jump (N + k) ω
      IsValidArrivalSeq τ' ∧ (∀ k, 0 < impatientGap k (shiftAt 1 ω)) ∧
        (∀ k, impatientArrival k (shiftAt 1 ω) = τ' k) ∧
        (∀ r, arrivalCountSeq (fun k ↦ impatientArrival k (shiftAt 1 ω)) r =
          renewalCountNat impatientGap r (shiftAt 1 ω)) ∧
        IsValidArrivalSeq (fun k ↦ impatientArrival k (shiftAt 1 ω)) ∧
        C.workload ω 2 = workloadPath 1 τ' u' 1 ∧ (∀ k, 0 ≤ u' k) ∧
        (∀ k, u' k = if decide (preJumpWorkload 1 τ' u' k ≤ (ω.2.1 (N + k)).1) then
          φ (ω.2.1 (N + k)).1 else 0) ∧
        τ' 0 < s ∧ preJumpWorkload 1 τ' u' 0 = 1 - (τ' 0 : ℝ) ∧ u' 0 = φ 1 := by
  let B := ceB lam_h hlam q hq φ hφ hφ_pos; let C := ceC lam_h hlam q hq φ hφ hφ_pos
  filter_upwards [ae_good_paths hlam hq hφ hφ_pos,
    baseline_before_one_characterization hlam hq hφ hφ_pos hφ2] with ω hω hchar hEc h_time h_type
  rcases hω with ⟨hτ, hpos, hcount, _, hS, _, _, _, hBS, hCS⟩
  rcases hchar.2.2 (by
      simpa only [noEarlyJoinEvent_def, ceB_def, B, Set.mem_compl_iff,
        Set.mem_ofPred_eq] using hEc) with ⟨_, hCW1, hCJ⟩
  rcases post_one_model_dynamics hlam hq hφ hφ_pos hτ hpos hcount hS hBS hCS with
    ⟨hτ'_valid, _, _, hC_dyn⟩
  rcases hC_dyn 1 zero_le_one hCW1 (fun k hk ↦ hCJ (renewalCountNat impatientGap 1 ω + k) hk) with
    ⟨_, hCW2, hu'_eq⟩
  have hsh := shiftAt_arrival_and_count 1 s hτ hpos hcount
  let N := renewalCountNat impatientGap 1 ω
  let τ' : ℕ → ℝ≥0 := fun k ↦ impatientArrival (N + k) ω - 1
  let u' : ℕ → ℝ := fun k ↦ C.jump (N + k) ω
  have hτ'0_lt : τ' 0 < s := by
    have hgap0 : (shiftAt 1 ω).1 0 = impatientArrival 0 (shiftAt 1 ω) := by
      rw [impatientArrival_def, arrival_succ, arrival_zero, zero_add, impatientGap_apply]
    rwa [hgap0, hsh.1 0, Nat.add_zero] at h_time
  have hpre_0 : preJumpWorkload 1 τ' u' 0 = 1 - (τ' 0 : ℝ) := by
    rw [preJumpWorkload_zero]
    exact max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ'0_lt.le.trans hs)))
  have hu'0 : u' 0 = φ 1 := by
    have hY_0 : (ω.2.1 N).1 = 1 := by simpa only [shiftAt_def, Nat.add_zero] using h_type
    have hτ0_nn : (0 : ℝ) ≤ (τ' 0 : ℝ) := NNReal.coe_nonneg _
    change C.jump (N + 0) ω = φ 1
    rw [hu'_eq 0, Nat.add_zero, hpre_0, hY_0, decide_eq_true (by linarith)]; simp
  exact ⟨hτ'_valid, hsh.2.2.2.2.2.1, hsh.1, hsh.2.2.2.2.2.2, hsh.2.2.2.2.1, hCW2,
    fun k ↦ C.jump_nonneg (N + k) ω, hu'_eq, hτ'0_lt, hpre_0, hu'0⟩

private lemma counterexampleOne_upperBound_helper {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let P := ceP lam_h q counterexampleOneService measurable_counterexampleOneService
    let B := ceB lam_h hlam q hq counterexampleOneService measurable_counterexampleOneService
      counterexampleOneService_pos
    let E := noEarlyJoinEvent lam_h hlam q hq counterexampleOneService
      measurable_counterexampleOneService counterexampleOneService_pos
    ∫ ω in Eᶜ, B.workload ω 2 ∂P ≤ 2 * P.real Eᶜ := by
  intro P B E
  rcases ce_probs hlam hq measurable_counterexampleOneService with ⟨_, _, _, _, _⟩
  have hB_int := (integrable_workload_at_two hlam hq measurable_counterexampleOneService
    counterexampleOneService_pos (by norm_num : counterexampleOneService 1 ≤ 10)
    (by norm_num : counterexampleOneService 2 ≤ 10)).1
  have hle : ∀ᵐ ω ∂P, ω ∈ Eᶜ → B.workload ω 2 ≤ 2 :=
    (two_type_post_one_baseline hlam hq measurable_counterexampleOneService
      counterexampleOneService_pos counterexampleOneService_two).mono fun ω hω hEc ↦ (hω hEc).1
  have hE_meas := measurableSet_noEarlyJoinEvent lam_h hlam q hq counterexampleOneService
    measurable_counterexampleOneService counterexampleOneService_pos
  have hmono := setIntegral_mono_ae_restrict hB_int.integrableOn
    (integrableOn_const (C := (2 : ℝ)) (hs := (measure_lt_top _ _).ne))
    (by
      filter_upwards [ae_restrict_mem hE_meas.compl, ae_restrict_of_ae hle] with _ h1 h2
      exact h2 h1)
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmono

private lemma counterexampleOne_lowerBound_helper {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let P := ceP lam_h q counterexampleOneService measurable_counterexampleOneService
    let C := ceC lam_h hlam q hq counterexampleOneService measurable_counterexampleOneService
      counterexampleOneService_pos
    let E := noEarlyJoinEvent lam_h hlam q hq counterexampleOneService
      measurable_counterexampleOneService counterexampleOneService_pos
    10 * (1 - Real.exp (-lam_h)) * (1 - q) * P.real Eᶜ ≤ ∫ ω in Eᶜ, C.workload ω 2 ∂P := by
  intro P C E
  rcases ce_probs hlam hq measurable_counterexampleOneService with ⟨_, _, _, _, _⟩
  let A₁ : Set ImpatientSpace := {ω | ω.1 0 < (1 : ℝ≥0) ∧ (ω.2.1 0).1 = 1}
  let E₀ : Set ImpatientSpace := Eᶜ ∩ shiftAt 1 ⁻¹' A₁
  rcases shiftAt_compl_event_prob hlam hq measurable_counterexampleOneService
      counterexampleOneService_pos (by simp) (measurableSet_first_in_interval_type 1)
    with ⟨hE₀_meas, hE₀_prob⟩
  have hP_E₀ : P.real E₀ = (1 - Real.exp (-lam_h)) * (1 - q) * P.real Eᶜ := by
    have hnn1 : 0 ≤ (1 - Real.exp (-lam_h)) * (1 - q) :=
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (sub_nonneg.mpr hq.2.le)
    rw [measureReal_def, hE₀_prob,
      prob_first_in_interval_type hlam hq measurable_counterexampleOneService 1,
      ENNReal.toReal_mul, NNReal.coe_one, mul_one, ENNReal.toReal_ofReal hnn1, ← measureReal_def]
    ring
  have hC_int := (integrable_workload_at_two hlam hq measurable_counterexampleOneService
    counterexampleOneService_pos (by norm_num : counterexampleOneService 1 ≤ 10)
    (by norm_num : counterexampleOneService 2 ≤ 10)).2
  have hC_nn : ∀ᵐ ω ∂P, 0 ≤ C.workload ω 2 := Eventually.of_forall fun ω ↦ by
    rw [ControlledModel.workload_apply]; exact workloadPath_nonneg two_pos.le _ _ _
  have hge10 : ∀ᵐ ω ∂P, ω ∈ E₀ → (10 : ℝ) ≤ C.workload ω 2 := by
    filter_upwards [post_one_controlled_first_join hlam hq measurable_counterexampleOneService
        counterexampleOneService_pos (by simp) le_rfl] with ω hpost hωE₀
    rcases hpost hωE₀.1 hωE₀.2.1 hωE₀.2.2 with ⟨hτ', _, _, _, _, hCW2, hu'_nn, _, hτ'0_lt, _, hu'0⟩
    rw [counterexampleOneService_one] at hu'0
    set N := renewalCountNat impatientGap 1 ω
    set τ' : ℕ → ℝ≥0 := fun k ↦ impatientArrival (N + k) ω - 1
    set u' : ℕ → ℝ := fun k ↦ C.jump (N + k) ω
    have hge := workloadPath_ge_add_jumps zero_le_one hτ' hu'_nn 1
    have hle_sum := Finset.single_le_sum (fun k _ ↦ hu'_nn k)
      (Finset.mem_range.mpr ((lt_arrivalCountSeq_iff hτ').mpr hτ'0_lt.le))
    norm_num at hge; linarith
  have hres :=
    setIntegral_ge_const_mul_prob_subset hE₀_meas hC_int hC_nn Set.inter_subset_left hge10
  change 10 * P.real E₀ ≤ _ at hres; rw [hP_E₀] at hres; linarith

/-- **Counterexample 1, eq. (1) (`SyS.tex`, lines 1068–1077, )**:
$\mathbb{E}[W^B_2 \mathbf{1}_{E^c}] \le 2\mathbb{P}(E^c)$. -/
theorem counterexampleOne_upperBound_eq7 {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let _ := isProbabilityMeasure_twoTypeMeasure hq
    let _ := isMarkovKernel_detServiceKernel _ measurable_counterexampleOneService
    let Ψ := detServiceKernel counterexampleOneService measurable_counterexampleOneService
    let P := impatientMeasure lam_h (twoTypeMeasure q) Ψ
    let B := impatientBaselineModel lam_h hlam (twoTypeMeasure q) Ψ
      (detServiceKernel_Iic_zero _ counterexampleOneService_pos) 2 two_pos
    let E := noEarlyJoinEvent lam_h hlam q hq _ measurable_counterexampleOneService
      counterexampleOneService_pos
    ∫ ω in Eᶜ, B.workload ω 2 ∂P ≤ 2 * P.real Eᶜ := by
  simpa only [ceP_def, ceB_def] using counterexampleOne_upperBound_helper hlam hq

/-- **Counterexample 1, eq. (2) (`SyS.tex`, lines 1104–1112, )**:
$10(1 - e^{-\lambda_h})(1 - q)\mathbb{P}(E^c) \le \mathbb{E}[W^C_2 \mathbf{1}_{E^c}]$. -/
theorem counterexampleOne_lowerBound_eq8 {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let _ := isProbabilityMeasure_twoTypeMeasure hq
    let _ := isMarkovKernel_detServiceKernel _ measurable_counterexampleOneService
    let Ψ := detServiceKernel counterexampleOneService measurable_counterexampleOneService
    let P := impatientMeasure lam_h (twoTypeMeasure q) Ψ
    let C := impatientControlledModel lam_h hlam (twoTypeMeasure q) Ψ
      (detServiceKernel_Iic_zero _ counterexampleOneService_pos)
      2 two_pos (measurable_cutoffRate lam_h)
    let E := noEarlyJoinEvent lam_h hlam q hq _ measurable_counterexampleOneService
      counterexampleOneService_pos
    10 * (1 - Real.exp (-lam_h)) * (1 - q) * P.real Eᶜ ≤ ∫ ω in Eᶜ, C.workload ω 2 ∂P := by
  simpa only [ceP_def, ceC_def] using counterexampleOne_lowerBound_helper hlam hq

/-- **Theorem 1 & Remark 9 (`SyS.tex`, lines 998–1128, 1340–1342,
)**: in the Counterexample 1 queue with `counterexampleOneService`
and `cutoffRate`, there exist $q \in (0, 1)$ and $\lambda_h > 0$ such that the admission-controlled
workload at $t = 2$ has strictly larger expectation than the uncontrolled baseline workload,
violating both `IsEffectivePolicy` and Remark 9's `IsInitiallyBusyPeriodEffective`. -/
theorem counterexample_one :
    ∃ (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (lam_h : ℝ) (hlam : 0 < lam_h),
      let _ := isProbabilityMeasure_twoTypeMeasure hq
      let _ := isMarkovKernel_detServiceKernel _ measurable_counterexampleOneService
      let Ψ := detServiceKernel counterexampleOneService measurable_counterexampleOneService
      let P := impatientMeasure lam_h (twoTypeMeasure q) Ψ
      let B := impatientBaselineModel lam_h hlam (twoTypeMeasure q) Ψ
        (detServiceKernel_Iic_zero _ counterexampleOneService_pos) 2 two_pos
      let C := impatientControlledModel lam_h hlam (twoTypeMeasure q) Ψ
        (detServiceKernel_Iic_zero _ counterexampleOneService_pos)
        2 two_pos (measurable_cutoffRate lam_h)
      ∫ ω, B.workload ω 2 ∂P < ∫ ω, C.workload ω 2 ∂P ∧
        ¬ IsEffectivePolicy B C ∧ ¬ IsInitiallyBusyPeriodEffective B C := by
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  have hub := counterexampleOne_upperBound_eq7 hlam hq
  have hlb := counterexampleOne_lowerBound_eq8 hlam hq
  have hE_pos := (measureReal_noEarlyJoinEvent_compl hlam hq measurable_counterexampleOneService
    counterexampleOneService_pos (by simp)).2
  dsimp only at hub hlb hE_pos
  have hexp : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hstrict := mul_lt_mul_of_pos_right
    (by linarith : (2 : ℝ) < 10 * (1 - Real.exp (-1)) * (1 - (1 / 2 : ℝ))) hE_pos
  refine ⟨(1 / 2 : ℝ), hq, (1 : ℝ), hlam, ?_⟩
  simpa only [ceP_def, ceB_def, ceC_def] using not_effective_of_compl_integral_lt hlam hq
    measurable_counterexampleOneService counterexampleOneService_pos (by simp)
    (by norm_num : counterexampleOneService 1 ≤ 10)
    (by norm_num : counterexampleOneService 2 ≤ 10)
    (by simpa only [ceP_def, ceB_def, ceC_def] using (hub.trans_lt hstrict).trans_le hlb)

/-! ### Part 5: Counterexample 2 (`SyS.tex`, §4.4, Theorem 2, eqs. (3)–(4)) -/

/-- Counterexample 2 service map $\varphi_2(1) = 9 / 10$, $\varphi_2(y) = 1$ for $y \ne 1$
(`SyS.tex`, lines 1131–1137). -/
noncomputable def counterexampleTwoService (y : ℝ) : ℝ := if y = 1 then (9 / 10 : ℝ) else 1

theorem counterexampleTwoService_def :
    counterexampleTwoService = fun y : ℝ ↦ if y = 1 then (9 / 10 : ℝ) else 1 := by rfl

@[simp] theorem counterexampleTwoService_one : counterexampleTwoService 1 = (9 / 10 : ℝ) := by
  simp [counterexampleTwoService]

@[simp] theorem counterexampleTwoService_two : counterexampleTwoService 2 = 1 := by
  norm_num [counterexampleTwoService]

@[fun_prop] theorem measurable_counterexampleTwoService : Measurable counterexampleTwoService :=
  Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const

theorem counterexampleTwoService_pos (y : ℝ) : 0 < counterexampleTwoService y := by
  unfold counterexampleTwoService; split_ifs <;> norm_num

private lemma counterexampleTwo_eq11_helper {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let P := ceP lam_h q counterexampleTwoService measurable_counterexampleTwoService
    let B := ceB lam_h hlam q hq counterexampleTwoService measurable_counterexampleTwoService
      counterexampleTwoService_pos
    let E := noEarlyJoinEvent lam_h hlam q hq counterexampleTwoService
      measurable_counterexampleTwoService counterexampleTwoService_pos
    ∫ ω in Eᶜ, B.workload ω 2 ∂P = (2 - Real.exp (-lam_h * q)) * P.real Eᶜ := by
  intro P B E
  rcases ce_probs hlam hq measurable_counterexampleTwoService with ⟨_, _, _, _, _⟩
  let F_post : Set ImpatientSpace :=
    {ω | ∀ n < renewalCountNat impatientGap 1 ω, (ω.2.1 n).1 ≠ 2}
  rcases shiftAt_compl_event_prob hlam hq measurable_counterexampleTwoService
      counterexampleTwoService_pos (by simp) (measurableSet_all_not_two_before 1) with
    ⟨hS₀_meas, hS₀_prob⟩
  have hE_meas := measurableSet_noEarlyJoinEvent lam_h hlam q hq counterexampleTwoService
    measurable_counterexampleTwoService counterexampleTwoService_pos
  let S₀ : Set ImpatientSpace := Eᶜ ∩ shiftAt 1 ⁻¹' F_post
  let S₁ : Set ImpatientSpace := Eᶜ ∩ (shiftAt 1 ⁻¹' F_post)ᶜ
  have hS₁_meas : MeasurableSet S₁ := by
    simpa only [S₁, show Eᶜ ∩ (shiftAt 1 ⁻¹' F_post)ᶜ = Eᶜ \ S₀ by ext ω; simp [S₀]] using
      hE_meas.compl.diff hS₀_meas
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun _ h0 h1 ↦ h1.2 h0.2
  have hunion : S₀ ∪ S₁ = Eᶜ := by ext ω; simp [S₀, S₁]
  have hB_int := (integrable_workload_at_two hlam hq measurable_counterexampleTwoService
    counterexampleTwoService_pos (by norm_num : counterexampleTwoService 1 ≤ 1)
    (by norm_num : counterexampleTwoService 2 ≤ 1)).1
  have hbase := two_type_post_one_baseline hlam hq measurable_counterexampleTwoService
    counterexampleTwoService_pos counterexampleTwoService_two
  have hI₀ : ∫ ω in S₀, B.workload ω 2 ∂P = P.real S₀ := by
    rw [setIntegral_congr_ae hS₀_meas (hbase.mono fun ω hω hS₀ ↦ (hω hS₀.1).2.1 hS₀.2),
      setIntegral_const, smul_eq_mul, mul_one]
  have hI₁ : ∫ ω in S₁, B.workload ω 2 ∂P = 2 * P.real S₁ := by
    rw [setIntegral_congr_ae hS₁_meas (hbase.mono fun ω hω hS₁ ↦ by
      have h2 := hS₁.2
      simp only [Set.mem_compl_iff, Set.mem_preimage, F_post, Set.mem_ofPred_eq,
        not_forall, not_not] at h2
      rcases h2 with ⟨i, hi, hi2⟩; exact (hω hS₁.1).2.2 ⟨i, hi, hi2⟩),
      setIntegral_const, smul_eq_mul, mul_comm]
  have hP_S₀ : P.real S₀ = Real.exp (-lam_h * q) * P.real Eᶜ := by
    rw [measureReal_def, hS₀_prob,
      prob_all_not_two_before hlam hq measurable_counterexampleTwoService 1,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def]
    simp only [NNReal.coe_one, mul_one, mul_comm]; rfl
  have hP_S₁ : P.real S₁ = (1 - Real.exp (-lam_h * q)) * P.real Eᶜ := by
    have hsplit : P.real S₀ + P.real S₁ = P.real Eᶜ := by
      rw [← measureReal_union hdisj hS₁_meas, hunion]
    linarith [hP_S₀]
  conv_lhs =>
    rw [← hunion, setIntegral_union hdisj hS₁_meas hB_int.integrableOn hB_int.integrableOn]
  rw [hI₀, hI₁, hP_S₀, hP_S₁]; ring

private lemma counterexampleTwo_eq12_helper {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let P := ceP lam_h q counterexampleTwoService measurable_counterexampleTwoService
    let C := ceC lam_h hlam q hq counterexampleTwoService measurable_counterexampleTwoService
      counterexampleTwoService_pos
    let E := noEarlyJoinEvent lam_h hlam q hq counterexampleTwoService
      measurable_counterexampleTwoService counterexampleTwoService_pos
    (9 / 5 : ℝ) * (1 - q) ^ 2 * (1 - Real.exp (-lam_h / 10)) ^ 2 * P.real Eᶜ ≤
      ∫ ω in Eᶜ, C.workload ω 2 ∂P := by
  intro P C E
  rcases ce_probs hlam hq measurable_counterexampleTwoService with ⟨_, _, _, _, _⟩
  let s1 : ℝ≥0 := 1 / 10; let s9 : ℝ≥0 := 9 / 10
  have hs1_le1 : s1 ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num [s1]
  let A₁ : Set ImpatientSpace := {ω | ω.1 0 < s1 ∧ (ω.2.1 0).1 = 1}
  let S_pre : Set ImpatientSpace := A₁ ∩ {ω | 0 < renewalCountNat impatientGap s9 ω}
  have hA₁_meas := measurableSet_first_in_interval_type s1
  have hSpre_slices : ∀ n : ℕ, ∃ (A_Δ : Set (Fin n → ℝ≥0)) (A_YS : Set (Fin n → ℝ × ℝ))
      (A_Z : Set (Fin n → ℝ)), MeasurableSet A_Δ ∧ MeasurableSet A_YS ∧ MeasurableSet A_Z ∧
        S_pre ∩ {ω | renewalCountNat impatientGap s9 ω = n} =
          {ω | (fun i : Fin n ↦ ω.1 i.1) ∈ A_Δ ∧ renewalCountNat impatientGap s9 ω = n ∧
            (fun i : Fin n ↦ ω.2.1 i.1) ∈ A_YS ∧ (fun i : Fin n ↦ ω.2.2 i.1) ∈ A_Z} := fun n ↦ by
    cases n with
    | zero =>
      refine ⟨∅, ∅, ∅, .empty, .empty, .empty, ?_⟩; ext ω
      simp only [S_pre, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        false_and, iff_false]
      rintro ⟨⟨_, h0⟩, hzero⟩; change renewalCountNat impatientGap s9 ω = 0 at hzero; omega
    | succ m =>
      refine ⟨{u | u 0 < s1}, {v | (v 0).1 = 1}, Set.univ,
        measurableSet_lt (measurable_pi_apply 0) measurable_const,
        (measurableSet_singleton (1 : ℝ)).preimage (measurable_fst.comp (measurable_pi_apply 0)),
        .univ, ?_⟩
      ext ω; simp only [S_pre, A₁, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true]
      exact ⟨fun ⟨⟨hA, _⟩, hN⟩ ↦ ⟨hA.1, hN, hA.2⟩, fun ⟨h1, hN, h2⟩ ↦ ⟨⟨⟨h1, h2⟩, by omega⟩, hN⟩⟩
  have hshift9 := indepFun_and_hasLaw_renewalRestart_shifted_of_slices lam_h hlam (twoTypeMeasure q)
    (detServiceKernel counterexampleTwoService measurable_counterexampleTwoService) s9 S_pre
    hSpre_slices
  let B_sub : Set ImpatientSpace := S_pre ∩ shiftAt s9 ⁻¹' A₁
  have hSpre_ae : S_pre =ᵐ[P] A₁ :=
    (ae_good_paths hlam hq measurable_counterexampleTwoService counterexampleTwoService_pos).mono
      fun ω hω ↦ ⟨fun h ↦ h.1, fun hA ↦ ⟨hA, by
        change 0 < renewalCountNat impatientGap s9 ω; rw [← hω.2.2.1 s9]
        refine (lt_arrivalCountSeq_iff hω.1).mpr ?_
        have hs19 : s1 ≤ s9 := by rw [← NNReal.coe_le_coe]; norm_num [s1, s9]
        exact (show impatientArrival 0 ω = ω.1 0 by simp) ▸ hA.1.le.trans hs19⟩⟩
  have hP_A₁ : P A₁ = ENNReal.ofReal ((1 - Real.exp (-lam_h / 10)) * (1 - q)) := by
    simpa [A₁, s1, div_eq_mul_inv, neg_mul] using
      prob_first_in_interval_type hlam hq measurable_counterexampleTwoService s1
  have hshift_eq : (fun ω : ImpatientSpace ↦ (fun k ↦ renewalRestart impatientGap s9 k ω,
      fun k ↦ ω.2.1 (renewalCountNat impatientGap s9 ω + k),
      fun k ↦ ω.2.2 (renewalCountNat impatientGap s9 ω + k))) = shiftAt s9 :=
    funext fun ω ↦ (shiftAt_def s9 ω).symm
  have hP_Bsub : P B_sub = ENNReal.ofReal (((1 - Real.exp (-lam_h / 10)) * (1 - q)) ^ 2) := by
    have hind9 : P (S_pre ∩ shiftAt s9 ⁻¹' A₁) = P S_pre * P A₁ := by
      have h := hshift9.2.2.2 hA₁_meas
      rwa [hshift_eq, ← ceP_def] at h
    rw [show B_sub = S_pre ∩ shiftAt s9 ⁻¹' A₁ from rfl, hind9, measure_congr hSpre_ae, hP_A₁, sq,
      ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
        (sub_nonneg.mpr hq.2.le))]
  let E₀ : Set ImpatientSpace := Eᶜ ∩ shiftAt 1 ⁻¹' B_sub
  rcases shiftAt_compl_event_prob hlam hq measurable_counterexampleTwoService
      counterexampleTwoService_pos (by simp)
      ((hA₁_meas.inter (measurableSet_lt (measurable_const : Measurable fun _ ↦ (0 : ℕ))
        (measurable_renewalCountNat measurable_impatientGap s9))).inter
          (hshift_eq ▸ hshift9.1 hA₁_meas))
    with ⟨hE₀_meas, hE₀_prob⟩
  have hE₀_meas' : MeasurableSet E₀ := hE₀_meas
  have hP_E₀ : P.real E₀ = (1 - q) ^ 2 * (1 - Real.exp (-lam_h / 10)) ^ 2 * P.real Eᶜ := by
    have hE₀_prob' : P (Eᶜ ∩ shiftAt 1 ⁻¹' B_sub) = P Eᶜ * P B_sub := hE₀_prob
    rw [measureReal_def, show E₀ = Eᶜ ∩ shiftAt 1 ⁻¹' B_sub from rfl, hE₀_prob',
      hP_Bsub, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def]
    ring
  have hC_int := (integrable_workload_at_two hlam hq measurable_counterexampleTwoService
    counterexampleTwoService_pos (by norm_num : counterexampleTwoService 1 ≤ 1)
    (by norm_num : counterexampleTwoService 2 ≤ 1)).2
  have hC_nn : ∀ᵐ ω ∂P, 0 ≤ C.workload ω 2 := Eventually.of_forall fun ω ↦ by
    rw [ControlledModel.workload_apply]; exact workloadPath_nonneg two_pos.le _ _ _
  have hge18 : ∀ᵐ ω ∂P, ω ∈ E₀ → (9 / 5 : ℝ) ≤ C.workload ω 2 := by
    filter_upwards [post_one_controlled_first_join hlam hq measurable_counterexampleTwoService
        counterexampleTwoService_pos (by simp) hs1_le1] with ω hpost hωE₀
    have hω₁ : shiftAt 1 ω ∈ B_sub := hωE₀.2
    rcases hpost hωE₀.1 hω₁.1.1.1 hω₁.1.1.2 with
      ⟨hτ'_valid, hpos1, harr1, hcnt1, hvalid1, hCW2, hu'_nn, hu'_eq, _, h_a_pre, hu_a⟩
    rw [counterexampleTwoService_one] at hu_a
    set N := renewalCountNat impatientGap 1 ω
    set τ' : ℕ → ℝ≥0 := fun k ↦ impatientArrival (N + k) ω - 1
    set u' : ℕ → ℝ := fun k ↦ C.jump (N + k) ω
    have hu'_ge : ∀ k, u' k ≠ 0 → (9 / 10 : ℝ) ≤ u' k := fun k hne ↦ by
      rw [hu'_eq k]; split_ifs with hd
      · unfold counterexampleTwoService; split_ifs <;> norm_num
      · exact False.elim (hne (by rw [hu'_eq k]; simp only [hd, Bool.false_eq_true, ↓reduceIte]))
    let K := renewalCountNat impatientGap s9 (shiftAt 1 ω); have hK_pos : 0 < K := hω₁.1.2
    have hsh9 := shiftAt_arrival_and_count s9 1 hvalid1 hpos1 hcnt1; have hA₁_b := hω₁.2
    change (shiftAt s9 (shiftAt 1 ω)).1 0 < s1 ∧
      ((shiftAt s9 (shiftAt 1 ω)).2.1 0).1 = 1 at hA₁_b
    have hτK_gt : s9 < τ' K := by
      have h0 := hsh9.2.1 0; rw [Nat.add_zero] at h0
      exact (show τ' K = impatientArrival K (shiftAt 1 ω) from (harr1 K).symm) ▸ h0
    have hτK_lt1 : τ' K < 1 := by
      have harr0 := hsh9.1 0; rw [Nat.add_zero, harr1 K] at harr0
      have hgap0 :
          (shiftAt s9 (shiftAt 1 ω)).1 0 = impatientArrival 0 (shiftAt s9 (shiftAt 1 ω)) := by
        rw [impatientArrival_def, arrival_succ, arrival_zero, zero_add, impatientGap_apply]
      have h_bt := hA₁_b.1; rw [hgap0, harr0, tsub_lt_iff_left hτK_gt.le] at h_bt
      exact h_bt.trans_eq (by norm_num [s1, s9])
    have hK_lt_cnt1 := (lt_arrivalCountSeq_iff hτ'_valid).mpr hτK_lt1.le
    have hpair_le : ∀ m, 0 < m → m < arrivalCountSeq τ' 1 →
        u' 0 + u' m ≤ ∑ k ∈ Finset.range (arrivalCountSeq τ' 1), u' k := fun m hm0 hm_lt ↦ by
      rw [← Finset.sum_singleton u' m, ← Finset.sum_insert (Finset.notMem_singleton.mpr hm0.ne)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun k _ _ ↦ hu'_nn k
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hjump_sum_ge : (9 / 5 : ℝ) ≤ ∑ k ∈ Finset.range (arrivalCountSeq τ' 1), u' k := by
      by_cases hex_mid : ∃ j, 0 < j ∧ j < K ∧ u' j ≠ 0
      · rcases hex_mid with ⟨j, hj0, hjK, hju⟩
        linarith [hu_a, hu'_ge j hju, hpair_le j hj0 (hjK.trans hK_lt_cnt1)]
      · push Not at hex_mid
        have hpre_m : ∀ k, 0 < k → k ≤ K →
            preJumpWorkload 1 τ' u' k = 1 - ((τ' k : ℝ) - 9 / 10) := fun k hk0 hkK ↦ by
          induction k with
          | zero => omega
          | succ m ih =>
            have hm1 : (τ' (m + 1) : ℝ) ≤ 1 := by
              have := NNReal.coe_le_coe.mpr ((hτ'_valid.strictMono.monotone hkK).trans hτK_lt1.le)
              norm_num at this; exact this
            rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
            · obtain rfl := hm0.symm
              rw [preJumpWorkload_succ, h_a_pre, hu_a,
                show 1 - (τ' 0 : ℝ) + 9 / 10 - ((τ' 1 : ℝ) - (τ' 0 : ℝ)) =
                  1 - ((τ' 1 : ℝ) - 9 / 10) by ring, max_eq_left (by linarith)]
            · rw [preJumpWorkload_succ, ih hm_pos (Nat.le_of_succ_le hkK),
                hex_mid m hm_pos (Nat.lt_of_succ_le hkK), add_zero,
                show 1 - ((τ' m : ℝ) - 9 / 10) - ((τ' (m + 1) : ℝ) - (τ' m : ℝ)) =
                  1 - ((τ' (m + 1) : ℝ) - 9 / 10) by ring, max_eq_left (by linarith)]
        have hτK_gt' : (9 / 10 : ℝ) < (τ' K : ℝ) := by
          have := NNReal.coe_lt_coe.mpr hτK_gt; norm_num [s9] at this; exact this
        have hYK : (ω.2.1 (N + K)).1 = 1 := by
          have h1 := hA₁_b.2
          rw [shiftAt_def] at h1
          change ((shiftAt 1 ω).2.1 K).1 = 1 at h1
          simpa [shiftAt_def, N] using h1
        have hu_K : u' K = (9 / 10 : ℝ) := by
          rw [hu'_eq K, hpre_m K hK_pos le_rfl, hYK, decide_eq_true (by linarith),
            counterexampleTwoService_one]; simp
        linarith [hu_a, hu_K, hpair_le K hK_pos hK_lt_cnt1]
    have hge := workloadPath_ge_add_jumps zero_le_one hτ'_valid hu'_nn 1; norm_num at hge; linarith
  have hres :=
    setIntegral_ge_const_mul_prob_subset hE₀_meas' hC_int hC_nn Set.inter_subset_left hge18
  change (9 / 5 : ℝ) * P.real E₀ ≤ _ at hres; rw [hP_E₀] at hres; linarith

/-- **Counterexample 2, eq. (3) (`SyS.tex`, lines 1171–1179, )**:
$\mathbb{E}[W^B_2 \mathbf{1}_{E^c}] = (2 - e^{-\lambda_h q})\mathbb{P}(E^c)$. -/
theorem counterexampleTwo_eq11 {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let _ := isProbabilityMeasure_twoTypeMeasure hq
    let _ := isMarkovKernel_detServiceKernel _ measurable_counterexampleTwoService
    let Ψ := detServiceKernel counterexampleTwoService measurable_counterexampleTwoService
    let P := impatientMeasure lam_h (twoTypeMeasure q) Ψ
    let B := impatientBaselineModel lam_h hlam (twoTypeMeasure q) Ψ
      (detServiceKernel_Iic_zero _ counterexampleTwoService_pos) 2 two_pos
    let E := noEarlyJoinEvent lam_h hlam q hq _ measurable_counterexampleTwoService
      counterexampleTwoService_pos
    ∫ ω in Eᶜ, B.workload ω 2 ∂P = (2 - Real.exp (-lam_h * q)) * P.real Eᶜ := by
  simpa only [ceP_def, ceB_def] using counterexampleTwo_eq11_helper hlam hq

/-- **Counterexample 2, eq. (4) (`SyS.tex`, lines 1201–1205, )**:
$(9 / 5)(1 - q)^2 (1 - e^{-\lambda_h / 10})^2 \mathbb{P}(E^c) \le
\mathbb{E}[W^C_2 \mathbf{1}_{E^c}]$. -/
theorem counterexampleTwo_eq12 {lam_h : ℝ} (hlam : 0 < lam_h) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let _ := isProbabilityMeasure_twoTypeMeasure hq
    let _ := isMarkovKernel_detServiceKernel _ measurable_counterexampleTwoService
    let Ψ := detServiceKernel counterexampleTwoService measurable_counterexampleTwoService
    let P := impatientMeasure lam_h (twoTypeMeasure q) Ψ
    let C := impatientControlledModel lam_h hlam (twoTypeMeasure q) Ψ
      (detServiceKernel_Iic_zero _ counterexampleTwoService_pos)
      2 two_pos (measurable_cutoffRate lam_h)
    let E := noEarlyJoinEvent lam_h hlam q hq _ measurable_counterexampleTwoService
      counterexampleTwoService_pos
    (9 / 5 : ℝ) * (1 - q) ^ 2 * (1 - Real.exp (-lam_h / 10)) ^ 2 * P.real Eᶜ ≤
      ∫ ω in Eᶜ, C.workload ω 2 ∂P := by
  simpa only [ceP_def, ceC_def] using counterexampleTwo_eq12_helper hlam hq

/-- **Theorem 2 & Remark 9 (`SyS.tex`, lines 1130–1225, 1340–1342)**:
In the Counterexample 2 queue with `counterexampleTwoService` (bounded by $1$, where
$W^B_{T_n-} \le y \implies S_n \le 1$) and `cutoffRate`, there exist $q \in (0, 1)$ and
$\lambda_h > 0$ such that the admission-controlled workload at $t = 2$ has strictly larger
expectation than the uncontrolled baseline workload, violating both `IsEffectivePolicy` and
Remark 9's `IsInitiallyBusyPeriodEffective`. -/
theorem counterexample_two :
    ∃ (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (lam_h : ℝ) (hlam : 0 < lam_h),
      let _ := isProbabilityMeasure_twoTypeMeasure hq
      let _ := isMarkovKernel_detServiceKernel _ measurable_counterexampleTwoService
      let Ψ := detServiceKernel counterexampleTwoService measurable_counterexampleTwoService
      let P := impatientMeasure lam_h (twoTypeMeasure q) Ψ
      let B := impatientBaselineModel lam_h hlam (twoTypeMeasure q) Ψ
        (detServiceKernel_Iic_zero _ counterexampleTwoService_pos) 2 two_pos
      let C := impatientControlledModel lam_h hlam (twoTypeMeasure q) Ψ
        (detServiceKernel_Iic_zero _ counterexampleTwoService_pos)
        2 two_pos (measurable_cutoffRate lam_h)
      ∫ ω, B.workload ω 2 ∂P < ∫ ω, C.workload ω 2 ∂P ∧
        ¬ IsEffectivePolicy B C ∧ ¬ IsInitiallyBusyPeriodEffective B C := by
  have hq : (1 / 1000 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlam : (0 : ℝ) < 30 := by norm_num
  have heq11 := counterexampleTwo_eq11 hlam hq
  have heq12 := counterexampleTwo_eq12 hlam hq
  have hE_pos := (measureReal_noEarlyJoinEvent_compl hlam hq measurable_counterexampleTwoService
    counterexampleTwoService_pos (by simp)).2
  dsimp only at heq11 heq12 hE_pos
  have hexp1 : 1 - (3 / 100 : ℝ) ≤ Real.exp (-30 * (1 / 1000 : ℝ)) := by
    have h := Real.add_one_le_exp (-30 * (1 / 1000 : ℝ)); linarith
  have hexp2 : Real.exp (-(30 : ℝ) / 10) < 1 / 8 := by
    have h1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h2 : Real.exp (-3 : ℝ) = ((Real.exp 1) ^ 3)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [show -(30 : ℝ) / 10 = -3 by norm_num, h2,
      inv_lt_comm₀ (pow_pos (Real.exp_pos 1) 3) (by norm_num)]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hcoef : (2 - Real.exp (-30 * (1 / 1000 : ℝ))) <
      (9 / 5 : ℝ) * (1 - (1 / 1000 : ℝ)) ^ 2 * (1 - Real.exp (-(30 : ℝ) / 10)) ^ 2 := by
    have hsq : (49 / 64 : ℝ) < (1 - Real.exp (-(30 : ℝ) / 10)) ^ 2 := by nlinarith [hexp2]
    nlinarith [hexp1, hsq]
  refine ⟨(1 / 1000 : ℝ), hq, (30 : ℝ), hlam, ?_⟩
  simpa only [ceP_def, ceB_def, ceC_def] using not_effective_of_compl_integral_lt hlam hq
    measurable_counterexampleTwoService counterexampleTwoService_pos (by simp)
    (by norm_num : counterexampleTwoService 1 ≤ 1)
    (by norm_num : counterexampleTwoService 2 ≤ 1)
    (by
      simpa only [ceP_def, ceB_def, ceC_def] using
        (heq11.trans_lt (mul_lt_mul_of_pos_right hcoef hE_pos)).trans_le heq12)

end CounterexampleOneAndTwo

end Papers.arxiv_2607_29439
