module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22946.Defs

/-!
# Value Function Dynamic Programming, Time-Lipschitz Regularity, and Hamiltonian Optimality

Dynamic programming principle, uniform cost bounds, and time-Lipschitz continuity of the
individual agent's value function `valueFunction`, together with the agent Hamiltonian
`hamiltonian` and its pointwise optimality inequalities across all three SIR compartments.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Cost integrability, bounds, and DPP**: `intervalIntegrable_costIntegrand`, `costFrom_nonneg`,
  `costFrom_le_horizon_mul_runningCostBound`, `costFrom_dpp`.
- **Value function bounds and time regularity**: `valueFunction_nonneg`,
  `valueFunction_le_costFrom`, `valueFunction_le`, `valueFunction_lipschitz_time`.
- **Hamiltonian and pointwise optimality**: `hamiltonian`, `hamiltonian_def`, `hamiltonian_S`,
  `hamiltonian_I`, `hamiltonian_R`, `hamiltonian_S_opt_le`, `hamiltonian_I_opt_le`,
  `hamiltonian_R_opt_le`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Section 2.3 (lines 293–302): `costFrom_nonneg`, `costFrom_le_horizon_mul_runningCostBound`,
  `costFrom_dpp`, `valueFunction_nonneg`, `valueFunction_le`, `valueFunction_lipschitz_time`.
- Theorem 2.2 (`\label{thm:full_characterization}`, lines 305–325): `hamiltonian`,
  `hamiltonian_S_opt_le`, `hamiltonian_I_opt_le`, `hamiltonian_R_opt_le`.

## Formalization Notes

None (the clamped optimality inequality `hamiltonian_S_opt_le` records the exact constrained
minimizer over `[0, 1] × [0, 1]`; see `UnclampedCounterexample.lean` for the unclamped formula
in Theorem 2.2).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_22946

private lemma sum_mul_matrix_mul_eq {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (v : ι → ℝ)
    (i : ι) : ∑ j, (A * B) i j * v j = ∑ k, A i k * ∑ j, B k j * v j := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

/-! ### Dynamic Programming Principle and Time-Lipschitz Regularity -/

section ValueFunctionDPP

private lemma aestronglyMeasurable_runningCost {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (u : MeasurableControl G.horizon) (e : EpidemicState) :
    AEStronglyMeasurable (fun s ↦ runningCost G k s e (u.social e s) (u.vaccine s))
      (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) := by
  have hsq := (((G.guideline_continuousOn k e).aestronglyMeasurable measurableSet_Icc).sub
    (u.social_measurable e)).pow 2
  cases e
  · simp only [runningCost_S]; exact (hsq.const_mul _).add (u.vaccine_measurable.const_mul _)
  · simp only [runningCost_I]; exact hsq.add aestronglyMeasurable_const
  · simp only [runningCost_R]; exact hsq

private lemma sum_markovEvolution_mul_runningCost_mem {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (u : MeasurableControl G.horizon) {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (ht₀s : t₀ ≤ s)
    (hsT : s ≤ G.horizon) (e₀ : EpidemicState) :
    0 ≤ ∑ e : EpidemicState, Matrix.markovEvolution (agentGenerator G k (Z k) u) t₀ s e₀ e *
      runningCost G k s e (u.social e s) (u.vaccine s) ∧
    ∑ e : EpidemicState, Matrix.markovEvolution (agentGenerator G k (Z k) u) t₀ s e₀ e *
      runningCost G k s e (u.social e s) (u.vaccine s) ≤ G.runningCostBound := by
  have hs : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht₀.trans ht₀s, hsT⟩
  have hstoc := Matrix.isStochasticMatrix_markovEvolution
    (isLocallyIntegrableGenerator_agentGenerator G k hZ u) ht₀ ht₀s
  refine ⟨Finset.sum_nonneg fun e _ ↦ mul_nonneg (hstoc.nonneg e₀ e)
      (runningCost_nonneg G k s e (u.social e s) (u.vaccine_mem_Icc s hs).1), ?_⟩
  refine (Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (runningCost_le_runningCostBound
    G k hs e (u.social_mem_Icc e s hs) (u.vaccine_mem_Icc s hs)) (hstoc.nonneg e₀ e)).trans_eq ?_
  rw [← Finset.sum_mul, hstoc.row_sum e₀, one_mul]

/-- The expected running-cost integrand under `Matrix.markovEvolution (agentGenerator G k (Z k) u)`
is interval-integrable on every subinterval `[a, b] ⊆ [t₀, G.horizon]`. -/
theorem intervalIntegrable_costIntegrand {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (u : MeasurableControl G.horizon) {t₀ a b : ℝ}
    (ht₀ : 0 ≤ t₀) (hta : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ G.horizon) (e₀ : EpidemicState) :
    IntervalIntegrable (fun s ↦ ∑ e : EpidemicState,
      Matrix.markovEvolution (agentGenerator G k (Z k) u) t₀ s e₀ e *
        runningCost G k s e (u.social e s) (u.vaccine s)) volume a b := by
  have hP := Matrix.continuousOn_markovEvolution
    (isLocallyIntegrableGenerator_agentGenerator G k hZ u) ht₀ (hta.trans hab)
  have hmeas : AEStronglyMeasurable (fun s ↦ ∑ e : EpidemicState,
      Matrix.markovEvolution (agentGenerator G k (Z k) u) t₀ s e₀ e *
        runningCost G k s e (u.social e s) (u.vaccine s)) (volume.restrict (Set.Icc a b)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun e _ ↦
      ((((continuous_apply_apply e₀ e).comp_continuousOn hP).mono
        (Set.Icc_subset_Icc_left hta)).aestronglyMeasurable measurableSet_Icc).mul
        ((aestronglyMeasurable_runningCost G k u e).mono_measure
          (Measure.restrict_mono (Set.Icc_subset_Icc (ht₀.trans hta) hb) le_rfl))
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((integrableOn_const (C := G.runningCostBound) (hs := measure_Icc_lt_top.ne)).mono' hmeas
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs ↦ ?_)))
  have hm := sum_markovEvolution_mul_runningCost_mem G k hZ u ht₀
    (hta.trans hs.1) (hs.2.trans hb) e₀
  rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2

private noncomputable def constEpidemicControl (T : ℝ) : EpidemicControl T :=
  EpidemicControl.ofContinuous (fun _ _ ↦ 1) (fun _ ↦ continuousOn_const)
    (fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ 0) continuousOn_const
    (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)

/-- Every expected cost-to-go `costFrom G k Z u t₀ e₀` is nonnegative when `t₀ ∈ [0, G.horizon]`.
-/
theorem costFrom_nonneg {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon)) (u : MeasurableControl G.horizon)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) G.horizon) (e₀ : EpidemicState) :
    0 ≤ costFrom G k Z u t₀ e₀ :=
  intervalIntegral.integral_nonneg ht₀.2 fun _ hs ↦
    (sum_markovEvolution_mul_runningCost_mem G k hZ u ht₀.1 hs.1 hs.2 e₀).1

/-- Every expected cost-to-go `costFrom G k Z u t₀ e₀` is bounded above by
`G.horizon * G.runningCostBound` for `t₀ ∈ [0, G.horizon]`. -/
theorem costFrom_le_horizon_mul_runningCostBound {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (u : MeasurableControl G.horizon) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) G.horizon)
    (e₀ : EpidemicState) : costFrom G k Z u t₀ e₀ ≤ G.horizon * G.runningCostBound :=
  (intervalIntegral.integral_mono_on ht₀.2
      (intervalIntegrable_costIntegrand G k hZ u ht₀.1 le_rfl ht₀.2 le_rfl e₀)
      intervalIntegrable_const fun _ hs ↦
      (sum_markovEvolution_mul_runningCost_mem G k hZ u ht₀.1 hs.1 hs.2 e₀).2).trans
    (by rw [intervalIntegral.integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (sub_le_self G.horizon ht₀.1) G.runningCostBound_pos.le)

/-- **Dynamic programming decomposition for `costFrom`**: for `0 ≤ t ≤ t' ≤ G.horizon`, the
expected cost-to-go from `t` splits into the running cost integral over `[t, t']` plus the Markov
transition expectation of the cost-to-go from `t'`. -/
theorem costFrom_dpp {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon)) (u : MeasurableControl G.horizon)
    {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ G.horizon) (e₀ : EpidemicState) :
    costFrom G k Z u t e₀ =
      (∫ s in t..t', ∑ e : EpidemicState,
        Matrix.markovEvolution (agentGenerator G k (Z k) u) t s e₀ e *
          runningCost G k s e (u.social e s) (u.vaccine s)) +
      ∑ e' : EpidemicState,
        Matrix.markovEvolution (agentGenerator G k (Z k) u) t t' e₀ e' *
          costFrom G k Z u t' e' := by
  have ha_gen := isLocallyIntegrableGenerator_agentGenerator G k hZ u
  change (∫ s in t..G.horizon, ∑ e : EpidemicState,
    Matrix.markovEvolution (agentGenerator G k (Z k) u) t s e₀ e *
      runningCost G k s e (u.social e s) (u.vaccine s)) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_costIntegrand G k hZ u ht le_rfl htt' ht' e₀)
    (intervalIntegrable_costIntegrand G k hZ u ht htt' ht' le_rfl e₀)]
  congr 1
  have hcongr : (∫ s in t'..G.horizon, ∑ e : EpidemicState,
      Matrix.markovEvolution (agentGenerator G k (Z k) u) t s e₀ e *
        runningCost G k s e (u.social e s) (u.vaccine s)) =
      ∫ s in t'..G.horizon, ∑ e' : EpidemicState,
        Matrix.markovEvolution (agentGenerator G k (Z k) u) t t' e₀ e' *
          (∑ e : EpidemicState, Matrix.markovEvolution (agentGenerator G k (Z k) u) t' s e' e *
            runningCost G k s e (u.social e s) (u.vaccine s)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [← Matrix.markovEvolution_comp ha_gen ht htt' (Set.uIcc_of_le ht' ▸ hs).1]
    exact sum_mul_matrix_mul_eq _ _ _ e₀
  rw [hcongr, intervalIntegral.integral_finsetSum fun e' _ ↦
    (intervalIntegrable_costIntegrand G k hZ u (ht.trans htt') le_rfl ht' le_rfl e').const_mul _]
  exact Finset.sum_congr rfl fun e' _ ↦ by rw [intervalIntegral.integral_const_mul]; rfl

/-- The value function `valueFunction G k Z t e` is nonnegative for `t ∈ [0, G.horizon]`. -/
theorem valueFunction_nonneg {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) (e : EpidemicState) :
    0 ≤ valueFunction G k Z t e :=
  le_csInf ⟨_, constEpidemicControl G.horizon, rfl⟩ fun _ ⟨_, hv⟩ ↦
    hv ▸ costFrom_nonneg G k hZ _ ht e

/-- The value function `valueFunction G k Z t e` is bounded above by the expected cost-to-go of
any admissible control `u : EpidemicControl G.horizon`. -/
theorem valueFunction_le_costFrom {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) (u : EpidemicControl G.horizon) (e : EpidemicState) :
    valueFunction G k Z t e ≤ costFrom G k Z (u.toMeasurableControl G.horizon_pos.le) t e :=
  csInf_le ⟨0, fun _ ⟨v, hv⟩ ↦
    hv ▸ costFrom_nonneg G k hZ (v.toMeasurableControl G.horizon_pos.le) ht e⟩ ⟨u, rfl⟩

/-- The value function `valueFunction G k Z t e` is bounded above by
`G.horizon * G.runningCostBound` for `t ∈ [0, G.horizon]`. -/
theorem valueFunction_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) (e : EpidemicState) :
    valueFunction G k Z t e ≤ G.horizon * G.runningCostBound :=
  (valueFunction_le_costFrom G k hZ ht (constEpidemicControl G.horizon) e).trans
    (costFrom_le_horizon_mul_runningCostBound G k hZ _ ht e)

private lemma one_sub_diag_markovEvolution_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ}
    (hZ_meas : AEStronglyMeasurable (Z k) (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    (hZ_le : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, Z k s ≤ G.maxAggregateBound)
    (hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (u : MeasurableControl G.horizon) {t t' : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) (htt' : t ≤ t') (ht' : t' ∈ Set.Icc (0 : ℝ) G.horizon)
    (e : EpidemicState) :
    1 - Matrix.markovEvolution (agentGenerator G k (Z k) u) t t' e e ≤
      G.maxDepartureRateBound * (t' - t) := by
  have ha_gen := isLocallyIntegrableGenerator_agentGenerator G k hZ_int u
  have hsub : Set.Icc t t' ⊆ Set.Icc (0 : ℝ) G.horizon := Set.Icc_subset_Icc ht.1 ht'.2
  have hdep_le : (∫ s in t..t', ∑ j ∈ Finset.univ.erase e, agentGenerator G k (Z k) u s e j) ≤
      G.maxDepartureRateBound * (t' - t) := by
    refine (intervalIntegral.integral_mono_ae_restrict htt'
        ((intervalIntegrable_iff_integrableOn_Icc_of_le htt').mpr
          (ha_gen.integrableOn_departureRate ht.1 htt' e))
        intervalIntegrable_const ?_).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (agentGenerator_ae_eq G k hZ_meas hZ_nn u),
      ae_restrict_mem measurableSet_Icc] with s hs_eq hs_tt'
    have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon := hsub hs_tt'
    have h1 := Matrix.departureRate_le_totalOffDiagRate
      (ha_gen.isMarkovGenerator (ht.1.trans hs_tt'.1)).isMetzler e
    rw [hs_eq, totalOffDiagRate_epidemicMatrix] at h1
    have hβZ := mul_le_mul (G.transmissionRate_le_max k) ((mul_le_of_le_one_left (hZ_nn s hs_T)
      (u.social_mem_Icc .S s hs_T).2).trans (hZ_le s hs_T))
      (mul_nonneg (u.social_mem_Icc .S s hs_T).1 (hZ_nn s hs_T)) G.maxTransmissionRate_pos.le
    have hκν := (mul_le_of_le_one_right (G.vaccineEfficacy_pos k).le
      (u.vaccine_mem_Icc s hs_T).2).trans (G.vaccineEfficacy_le_max k)
    change ∑ j ∈ Finset.univ.erase e, agentGenerator G k (Z k) u s e j ≤ G.maxDepartureRateBound
    rw [hs_eq]; change Matrix.departureRate _ e ≤ G.maxDepartureRateBound
    have hmax : G.maxDepartureRateBound = G.maxTransmissionRate * G.maxAggregateBound +
        G.maxVaccineEfficacy + G.maxRecoveryRate := rfl
    linarith [h1, hmax, G.recoveryRate_le_max k, show G.transmissionRate k * u.social .S s * Z k s =
      G.transmissionRate k * (u.social .S s * Z k s) by ring]
  linarith [Real.add_one_le_exp (-(G.maxDepartureRateBound * (t' - t))),
    (Real.exp_le_exp.mpr (neg_le_neg hdep_le)).trans
      (Matrix.markovEvolution_diag_ge_exp ha_gen ht.1 htt' e)]

private lemma abs_costFrom_sub_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ_meas : AEStronglyMeasurable (Z k) (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    (hZ_le : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, Z k s ≤ G.maxAggregateBound)
    (hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (u : EpidemicControl G.horizon) {t t' : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) (htt' : t ≤ t')
    (ht' : t' ∈ Set.Icc (0 : ℝ) G.horizon) (e : EpidemicState) :
    |costFrom G k Z (u.toMeasurableControl G.horizon_pos.le) t e -
        costFrom G k Z (u.toMeasurableControl G.horizon_pos.le) t' e| ≤
      G.runningCostBound * (1 + 2 * G.horizon * G.maxDepartureRateBound) * (t' - t) := by
  set uM := u.toMeasurableControl G.horizon_pos.le
  set P := Matrix.markovEvolution (agentGenerator G k (Z k) uM)
  set cf := costFrom G k Z uM t' e; set Tcf := G.horizon * G.runningCostBound
  have hstoc := Matrix.isStochasticMatrix_markovEvolution
    (isLocallyIntegrableGenerator_agentGenerator G k hZ_int uM) ht.1 htt'
  have hdpp := costFrom_dpp G k hZ_int uM ht.1 htt' ht'.2 e
  have hdiag := one_sub_diag_markovEvolution_le G k hZ_meas hZ_nn hZ_le hZ_int uM ht htt' ht' e
  have hwin_nn : 0 ≤ ∫ s in t..t', ∑ e₁ : EpidemicState,
      P t s e e₁ * runningCost G k s e₁ (uM.social e₁ s) (uM.vaccine s) :=
    intervalIntegral.integral_nonneg htt' fun _ hs ↦
      (sum_markovEvolution_mul_runningCost_mem G k hZ_int uM ht.1 hs.1 (hs.2.trans ht'.2) e).1
  have hwin_le : (∫ s in t..t', ∑ e₁ : EpidemicState,
      P t s e e₁ * runningCost G k s e₁ (uM.social e₁ s) (uM.vaccine s)) ≤
      G.runningCostBound * (t' - t) :=
    (intervalIntegral.integral_mono_on htt'
        (intervalIntegrable_costIntegrand G k hZ_int uM ht.1 le_rfl htt' ht'.2 e)
        intervalIntegrable_const fun _ hs ↦ (sum_markovEvolution_mul_runningCost_mem G k hZ_int
          uM ht.1 hs.1 (hs.2.trans ht'.2) e).2).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun e' ↦ P t t' e e' * costFrom G k Z uM t' e') (Finset.mem_univ e)).symm
  have htail_nn : 0 ≤ ∑ e' ∈ Finset.univ.erase e, P t t' e e' * costFrom G k Z uM t' e' :=
    Finset.sum_nonneg fun e' _ ↦
      mul_nonneg (hstoc.nonneg e e') (costFrom_nonneg G k hZ_int uM ht' e')
  have htail_le : (∑ e' ∈ Finset.univ.erase e, P t t' e e' * costFrom G k Z uM t' e') ≤
      (1 - P t t' e e) * Tcf :=
    (Finset.sum_le_sum fun e' _ ↦ mul_le_mul_of_nonneg_left
      (costFrom_le_horizon_mul_runningCostBound G k hZ_int uM ht' e') (hstoc.nonneg e e')).trans_eq
      (by have hs := Finset.add_sum_erase Finset.univ (fun j ↦ P t t' e j) (Finset.mem_univ e)
          rw [hstoc.row_sum e] at hs; rw [← Finset.sum_mul]; congr 1; linarith)
  have hdiag_nn : 0 ≤ 1 - P t t' e e := sub_nonneg.mpr
    ((hstoc.row_sum e) ▸ Finset.single_le_sum (fun j _ ↦ hstoc.nonneg e j) (Finset.mem_univ e))
  have hcf_nn := costFrom_nonneg G k hZ_int uM ht' e
  have hcf_le := costFrom_le_horizon_mul_runningCostBound G k hZ_int uM ht' e
  have hqT := mul_le_mul_of_nonneg_right hdiag
    (mul_nonneg G.horizon_pos.le G.runningCostBound_pos.le)
  nlinarith [abs_le.mpr (show -(G.runningCostBound * (1 + 2 * G.horizon * G.maxDepartureRateBound) *
      (t' - t)) ≤ costFrom G k Z uM t e - cf ∧ costFrom G k Z uM t e - cf ≤
      G.runningCostBound * (1 + 2 * G.horizon * G.maxDepartureRateBound) * (t' - t) from
    ⟨by nlinarith, by nlinarith⟩)]

/-- **Time-Lipschitz continuity of the value function**: when `Z k` is a.e. strongly measurable and
bounded in `[0, G.maxAggregateBound]` on `[0, G.horizon]`, `t ↦ valueFunction G k Z t e` is
Lipschitz on `[0, G.horizon]` with constant
`G.runningCostBound * (1 + 2 * G.horizon * G.maxDepartureRateBound)`. -/
theorem valueFunction_lipschitz_time {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ_meas : AEStronglyMeasurable (Z k) (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hZ_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k s)
    (hZ_le : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, Z k s ≤ G.maxAggregateBound)
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) (ht' : t' ∈ Set.Icc (0 : ℝ) G.horizon)
    (e : EpidemicState) :
    |valueFunction G k Z t e - valueFunction G k Z t' e| ≤
      G.runningCostBound * (1 + 2 * G.horizon * G.maxDepartureRateBound) * |t' - t| := by
  wlog htt' : t ≤ t'
  · rw [abs_sub_comm (valueFunction G k Z t e), abs_sub_comm t' t]
    exact this G k hZ_meas hZ_nn hZ_le ht' ht e (le_of_not_ge htt')
  have hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon) :=
    (integrableOn_const (C := G.maxAggregateBound) (hs := measure_Icc_lt_top.ne)).mono' hZ_meas
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn s hs)]; exact hZ_le s hs))
  rw [abs_of_nonneg (sub_nonneg.mpr htt')]
  set L : ℝ := G.runningCostBound * (1 + 2 * G.horizon * G.maxDepartureRateBound)
  have hb (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) G.horizon) (r : ℝ)
      (hdiff : ∀ u : EpidemicControl G.horizon,
        |costFrom G k Z (u.toMeasurableControl G.horizon_pos.le) s e -
            costFrom G k Z (u.toMeasurableControl G.horizon_pos.le) r e| ≤ L * (t' - t)) :
      valueFunction G k Z s e - L * (t' - t) ≤ valueFunction G k Z r e :=
    le_csInf ⟨_, constEpidemicControl G.horizon, rfl⟩ fun _ ⟨u, hu⟩ ↦ by
      have habs := abs_le.mp (hdiff u); linarith [hu, valueFunction_le_costFrom G k hZ_int hs u e]
  have h1 := hb t ht t' fun u ↦ abs_costFrom_sub_le G k hZ_meas hZ_nn hZ_le hZ_int u ht htt' ht' e
  have h2 := hb t' ht' t fun u ↦ by
    rw [abs_sub_comm]; exact abs_costFrom_sub_le G k hZ_meas hZ_nn hZ_le hZ_int u ht htt' ht' e
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ValueFunctionDPP

/-! ### Hamiltonian and Pointwise Optimality -/

section Hamiltonian

/-- Agent Hamiltonian `H^k(t, e, z, α, ν, u) = ∑_{e'} q(e, e', α, ν, z) u(e') + f^k(t, e, α, ν)`.
-/
@[expose] def hamiltonian {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t : ℝ) (e : EpidemicState)
    (z α ν : ℝ) (u : EpidemicState → ℝ) : ℝ :=
  ∑ e' : EpidemicState,
    epidemicMatrix (G.transmissionRate k) α (G.vaccineEfficacy k) ν (G.recoveryRate k) z e e' *
      u e' + runningCost G k t e α ν

/-- Definitional expansion of `hamiltonian`. -/
theorem hamiltonian_def {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t : ℝ) (e : EpidemicState)
    (z α ν : ℝ) (u : EpidemicState → ℝ) :
    hamiltonian G k t e z α ν u = ∑ e' : EpidemicState,
      epidemicMatrix (G.transmissionRate k) α (G.vaccineEfficacy k) ν (G.recoveryRate k) z e e' *
        u e' + runningCost G k t e α ν := rfl

/-- Explicit evaluation of `hamiltonian` in the susceptible state `S`. -/
@[simp] theorem hamiltonian_S {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t z α ν : ℝ)
    (u : EpidemicState → ℝ) :
    hamiltonian G k t .S z α ν u =
      G.transmissionRate k * α * z * (u .I - u .S) + G.vaccineEfficacy k * ν * (u .R - u .S) +
        G.socialCost k * (G.guideline k .S t - α) ^ 2 + G.vaccineCost k * ν := by
  simp only [hamiltonian_def, sum_epidemicState, epidemicMatrix_SS, epidemicMatrix_SI,
    epidemicMatrix_SR, runningCost_S]; ring

/-- Explicit evaluation of `hamiltonian` in the infected state `I`. -/
@[simp] theorem hamiltonian_I {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t z α ν : ℝ)
    (u : EpidemicState → ℝ) :
    hamiltonian G k t .I z α ν u =
      G.recoveryRate k * (u .R - u .I) + (G.guideline k .I t - α) ^ 2 + G.infectionCost k := by
  simp only [hamiltonian_def, sum_epidemicState, epidemicMatrix_IS, epidemicMatrix_II,
    epidemicMatrix_IR, runningCost_I]; ring

/-- Explicit evaluation of `hamiltonian` in the recovered state `R`. -/
@[simp] theorem hamiltonian_R {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t z α ν : ℝ)
    (u : EpidemicState → ℝ) :
    hamiltonian G k t .R z α ν u = (G.guideline k .R t - α) ^ 2 := by
  simp only [hamiltonian_def, sum_epidemicState, epidemicMatrix_RS, epidemicMatrix_RI,
    epidemicMatrix_RR, runningCost_R]; ring

private lemma sq_projIcc_sub_le (x : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ((Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) - x) ^ 2 ≤ (α - x) ^ 2 := by
  rcases le_total x 0 with hx0 | hx0
  · rw [Set.projIcc_of_le_left zero_le_one hx0, zero_sub, neg_sq]; nlinarith [hα.1]
  · rcases le_total x 1 with hx1 | hx1
    · rw [Set.projIcc_of_mem zero_le_one ⟨hx0, hx1⟩, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [Set.projIcc_of_right_le zero_le_one hx1]; nlinarith [hα.2]

/-- Clamped socialization `proj_{[0,1]}(λ_t^{k,S} + β^k z (u(S) - u(I)) / (2 c_λ^k))` and
bang-bang vaccination `1_{c_ν^k < κ^k (u(S) - u(R))}` minimize the susceptible Hamiltonian over
`(α, ν) ∈ [0, 1] × [0, 1]`. -/
theorem hamiltonian_S_opt_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t z : ℝ)
    (u : EpidemicState → ℝ) {α ν : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    hamiltonian G k t .S z
      (Set.projIcc (0 : ℝ) 1 zero_le_one
        (G.guideline k .S t + G.transmissionRate k * z * (u .S - u .I) /
          (2 * G.socialCost k)) : ℝ)
      (if G.vaccineCost k < G.vaccineEfficacy k * (u .S - u .R) then 1 else 0) u ≤
      hamiltonian G k t .S z α ν u := by
  set αs : ℝ := G.guideline k .S t + G.transmissionRate k * z * (u .S - u .I) / (2 * G.socialCost k)
  set aOpt : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one αs : ℝ)
  set vOpt : ℝ := if G.vaccineCost k < G.vaccineEfficacy k * (u .S - u .R) then 1 else 0
  have hc_lam := G.socialCost_pos k
  have hquad (a : ℝ) :
      G.transmissionRate k * a * z * (u .I - u .S) + G.socialCost k * (G.guideline k .S t - a) ^ 2 =
      G.socialCost k * (a - αs) ^ 2 +
        G.transmissionRate k * G.guideline k .S t * z * (u .I - u .S) -
        G.socialCost k * (αs - G.guideline k .S t) ^ 2 := by
    dsimp only [αs]; field_simp [hc_lam.ne']; ring
  have hα_le := mul_le_mul_of_nonneg_left (sq_projIcc_sub_le αs hα) hc_lam.le
  have hν_le : (G.vaccineCost k - G.vaccineEfficacy k * (u .S - u .R)) * vOpt ≤
      (G.vaccineCost k - G.vaccineEfficacy k * (u .S - u .R)) * ν := by
    dsimp only [vOpt]; split_ifs with hlt
    · simpa only [mul_one] using mul_le_mul_of_nonpos_left hν.2 (sub_nonpos.mpr hlt.le)
    · rw [mul_zero]; exact mul_nonneg (sub_nonneg.mpr (not_lt.mp hlt)) hν.1
  simp only [hamiltonian_S]
  have h_eq (a v : ℝ) :
      G.transmissionRate k * a * z * (u .I - u .S) + G.vaccineEfficacy k * v * (u .R - u .S) +
        G.socialCost k * (G.guideline k .S t - a) ^ 2 + G.vaccineCost k * v =
      (G.transmissionRate k * a * z * (u .I - u .S) +
          G.socialCost k * (G.guideline k .S t - a) ^ 2) +
        (G.vaccineCost k - G.vaccineEfficacy k * (u .S - u .R)) * v := by ring
  rw [h_eq aOpt vOpt, h_eq α ν, hquad aOpt, hquad α]; linarith

/-- Following `G.guideline k .I t` minimizes the infected Hamiltonian over all `(α, ν)`. -/
theorem hamiltonian_I_opt_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t z : ℝ)
    (u : EpidemicState → ℝ) (α ν : ℝ) :
    hamiltonian G k t .I z (G.guideline k .I t) 0 u ≤ hamiltonian G k t .I z α ν u := by
  rw [hamiltonian_I, hamiltonian_I]
  linarith [sq_nonneg (G.guideline k .I t - α),
    show (G.guideline k .I t - G.guideline k .I t) ^ 2 = 0 by ring]

/-- Following `G.guideline k .R t` minimizes the recovered Hamiltonian over all `(α, ν)`. -/
theorem hamiltonian_R_opt_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t z : ℝ)
    (u : EpidemicState → ℝ) (α ν : ℝ) :
    hamiltonian G k t .R z (G.guideline k .R t) 0 u ≤ hamiltonian G k t .R z α ν u := by
  rw [hamiltonian_R, hamiltonian_R, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _

end Hamiltonian

end Papers.arxiv_2604_22946
