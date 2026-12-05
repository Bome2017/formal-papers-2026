module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "Learning-Based Stochastic Optimal Control with Infinite-Horizon Probabilistic
   Constraints", arXiv:2608.01151v1, https://arxiv.org/abs/2608.01151v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_01151.ValueStructure

import Mathlib.Analysis.PSeries

/-!
# Counterexamples and Refutations for Propositions 2, 4, and 5

Formal disproofs on canonical carriers under all standing and local hypotheses of Cordiano, He,
and De Schutter (`arXiv:2608.01151`) for Proposition 2 (`\label{prop:continuity_iteration}`,
`root.tex:360–362`), Proposition 4 (`\label{prop:feasibility}`, `root.tex:476–479`), and
Proposition 5 (`\label{prop:cont_value}`, `root.tex:532–534`).
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_01151

section SharedHelpers

private abbrev R1 := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev optU (v : ℝ) : R1 := WithLp.toLp 2 fun _ : Fin 1 ↦ v
private noncomputable abbrev sOne (x : R1) : AugState 1 :=
    ⟨x, true, false, ⟨1, zero_le_one, le_rfl⟩⟩
private noncomputable abbrev constPi {U : Set R1} (u : R1) (hu : u ∈ U) : AugPolicy 1 1 U :=
  AugPolicy.ofStationaryMarkov (fun _ ↦ u) measurable_const (fun _ ↦ hu)
private noncomputable def zeroOrigPolicy {n : ℕ} {U : Set R1} (h0 : (0 : R1) ∈ U) :
    OrigPolicy n 1 U :=
  OrigPolicy.deterministic (fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ ↦ h0)

private lemma norm_euclidean_fin1 (x : R1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
private lemma norm_two_smul_fin1 (u : R1) : ‖(2 : ℝ) • u‖ = 2 * |u 0| := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_euclidean_fin1]

private lemma tendsto_scaled_half_pow (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (shift : ℕ) :
    Tendsto (fun k : ℕ ↦ optU (c * (1 / 2 : ℝ) ^ (k + shift))) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hle : (1 / 2 : ℝ) ^ (k + shift) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hkN := hN k hk; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hkN
  rw [dist_zero_right, norm_euclidean_fin1, PiLp.toLp_apply, abs_of_pos (by positivity)]; nlinarith

private lemma tendsto_augState_mk_const {xSeq : ℕ → R1} {x₀ : R1}
    (hlim : Tendsto xSeq atTop (nhds x₀)) (xi psi : Bool) (φ : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun k ↦ (⟨xSeq k, xi, psi, φ⟩ : AugState 1)) atTop (nhds ⟨x₀, xi, psi, φ⟩) :=
  ((continuous_augState_mk (continuous_id : Continuous (fun x : R1 ↦ x))
    continuous_const continuous_const continuous_const).tendsto x₀).comp hlim

private lemma lintegral_dirac_zero_eq_zero {α : Type*} [MeasurableSpace α] [Zero α]
    (f : α → ℝ≥0∞) (hf : Measurable f) (hf0 : f 0 = 0) :
    ∫⁻ x, f x ∂(Measure.dirac 0) = 0 := by rw [lintegral_dirac' 0 hf, hf0]

private lemma origRisk_zero_of_zeroOrigPolicy (ocp : ChanceConstrainedOCP 1 1 1)
    [IsDiscountedRiskOCP ocp] (hdirac : (ocp.distLaw : Measure R1) = Measure.dirac 0)
    (hdyn0 : ocp.dynamics 0 0 0 = 0) (h0_safe : (0 : R1) ∈ ocp.safeSet)
    (h0_in : (0 : R1) ∈ ocp.inputSet) : origRisk ocp 0 (zeroOrigPolicy h0_in) = 0 := by
  let π := zeroOrigPolicy (n := 1) h0_in; let E1 : Set (R1 × R1) := Prod.snd ⁻¹' {0}ᶜ
  have hE1 : MeasurableSet E1 := (measurableSet_singleton 0).compl.preimage measurable_snd
  have hzero : ∀ᵐ ω ∂(origTrajLaw ocp 0 π).toMeasure, ∀ t : ℕ, (ω t).1 = 0 ∧ (ω t).2 = 0 := by
    rw [ae_all_iff]; intro t; induction t with
    | zero =>
      have hu0 : ∀ᵐ ω ∂(origTrajLaw ocp 0 π).toMeasure, (ω 0).2 = 0 := by
        refine ae_iff.mpr ?_; change (origTrajLaw ocp 0 π).toMeasure ((fun ω ↦ ω 0) ⁻¹' E1) = 0
        rw [← Measure.map_apply (measurable_pi_apply 0) hE1, origTrajLaw_map_zero,
          origInitMeasure_def, Measure.prod_apply hE1,
          lintegral_dirac' _ (measurable_measure_prodMk_left hE1)]
        simp only [π, zeroOrigPolicy, OrigPolicy.deterministic_kernel_apply,
          Measure.dirac_apply' _ (measurable_prodMk_left hE1)]
        exact Set.indicator_of_notMem (by simp [E1]) 1
      filter_upwards [origTrajLaw_ae_first_state, hu0] with ω hx0 hu; exact ⟨hx0, hu⟩
    | succ k ih =>
      have hsucc : ∀ᵐ ω ∂(origTrajLaw ocp 0 π).toMeasure,
          (ω (k + 1)).1 = ocp.dynamics (ω k).1 (ω k).2 0 ∧ (ω (k + 1)).2 = 0 := by
        refine ae_iff.mpr ?_
        let T : Set ((Π _ : Finset.Iic k, R1 × R1) × (R1 × R1)) :=
          {p | ¬ (p.2.1 = ocp.dynamics (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
            (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 0 ∧ p.2.2 = 0)}
        have hT : MeasurableSet T := ((isClosed_diagonal.measurableSet.preimage
          ((measurable_fst.comp measurable_snd).prodMk (IsDiscountedRiskOCP.measurable_dynamics_comp
            ocp (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst))
            (measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst))
            measurable_const))).inter
          ((measurableSet_singleton 0).preimage (measurable_snd.comp measurable_snd))).compl
        have hpre : {ω : OrigTraj 1 1 | ¬ ((ω (k + 1)).1 = ocp.dynamics (ω k).1 (ω k).2 0 ∧
            (ω (k + 1)).2 = 0)} = (fun ω ↦ (frestrictLe k ω, ω (k + 1))) ⁻¹' T := by
          ext ω; simp only [T, mem_preimage, mem_ofPred_eq]; rfl
        change (origTrajLaw ocp 0 π).toMeasure {ω : OrigTraj 1 1 | ¬ _} = 0
        rw [hpre, ← Measure.map_apply ((measurable_frestrictLe (X := fun _ : ℕ ↦ R1 × R1)
          k).prodMk (measurable_pi_apply (k + 1))) hT, origTrajLaw_map_frestrictLe_succ k,
          Measure.compProd_apply hT]
        refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hT)).mpr ?_
        filter_upwards with ωPre
        rw [← lintegral_indicator_one (measurable_prodMk_left hT), lintegral_origStepKernel
          ocp π k ωPre (measurable_one.indicator (measurable_prodMk_left hT))]
        have hinner : ∀ d : R1, (∫⁻ u', (Prod.mk ωPre ⁻¹' T).indicator (1 : R1 × R1 → ℝ≥0∞)
              (ocp.dynamics (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
                (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
              ∂(π.kernel (k + 1) (origHistOfPrefix k ωPre (ocp.dynamics (ωPre ⟨k,
                Finset.mem_Iic.2 le_rfl⟩).1 (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d)))) =
            (Prod.mk ωPre ⁻¹' T).indicator 1 (ocp.dynamics (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
              (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d, 0) := fun d ↦ by
          simp only [π, zeroOrigPolicy, OrigPolicy.deterministic_kernel_apply]
          exact lintegral_dirac' 0
            ((measurable_one.indicator (measurable_prodMk_left hT)).comp measurable_prodMk_left)
        simp_rw [hinner, hdirac]
        exact lintegral_dirac_zero_eq_zero _ ((measurable_one.indicator
          (measurable_prodMk_left hT)).comp ((IsDiscountedRiskOCP.measurable_dynamics_comp ocp
          measurable_const measurable_const measurable_id).prodMk measurable_const))
          (Set.indicator_of_notMem (by simp [T]) 1)
      filter_upwards [ih, hsucc] with ω h1 h2; exact ⟨by rw [h2.1, h1.1, h1.2, hdyn0], h2.2⟩
  rw [origRisk_def]
  have hae : ∀ᵐ ω ∂(origTrajLaw ocp 0 π).toMeasure, ¬ ∃ t : ℕ, (ω t).1 ∉ ocp.safeSet := by
    filter_upwards [hzero] with ω hω; push Not; intro t; rw [(hω t).1]; exact h0_safe
  rw [show (origTrajLaw ocp 0 π).toMeasure {ω : OrigTraj 1 1 | ∃ t, (ω t).1 ∉ ocp.safeSet} = 0
    by simpa only [Set.compl_ofPred, not_not] using ae_iff.mp hae, ENNReal.toReal_zero]

private lemma augTrajLaw_ae_succ_prop {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet) (t : ℕ)
    (R : (AugState n × EuclideanSpace ℝ (Fin m)) → (AugState n × EuclideanSpace ℝ (Fin m)) → Prop)
    (hR : MeasurableSet {p : (AugState n × EuclideanSpace ℝ (Fin m)) ×
      (AugState n × EuclideanSpace ℝ (Fin m)) | R p.1 p.2})
    (hstep : ∀ ωPre : Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m),
      ∫⁻ d, ∫⁻ u', ({q | ¬ R (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩) q}).indicator
        (1 : (AugState n × EuclideanSpace ℝ (Fin m)) → ℝ≥0∞) (augStep ocp (ωPre ⟨t,
          Finset.mem_Iic.2 le_rfl⟩).1 (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
        ∂(π.kernel (t + 1) (augHistOfPrefix t ωPre (augStep ocp (ωPre ⟨t,
          Finset.mem_Iic.2 le_rfl⟩).1 (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d)))
        ∂(ocp.distLaw : Measure _) = 0) :
    ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, R (ω t) (ω (t + 1)) := by
  refine ae_iff.mpr ?_; let Q := AugState n × EuclideanSpace ℝ (Fin m)
  let T : Set ((Π _ : Finset.Iic t, Q) × Q) := {p | ¬ R (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩) p.2}
  have hT : MeasurableSet T := hR.compl.preimage (((measurable_pi_apply (X := fun _ : Finset.Iic t
    ↦ Q) ⟨t, Finset.mem_Iic.2 le_rfl⟩).comp measurable_fst).prodMk measurable_snd)
  have hpre : {ω : AugTraj n m | ¬ R (ω t) (ω (t + 1))} =
      (fun ω ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' T := by
    ext ω; simp only [T, mem_preimage, mem_ofPred_eq]; rfl
  change (augTrajLaw ocp s₀ π).toMeasure {ω : AugTraj n m | ¬ R (ω t) (ω (t + 1))} = 0
  rw [hpre, ← Measure.map_apply ((measurable_frestrictLe (X := fun _ : ℕ ↦ Q) t).prodMk
    (measurable_pi_apply (t + 1))) hT, augTrajLaw_map_frestrictLe_succ t, Measure.compProd_apply hT]
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hT)).mpr ?_
  filter_upwards with ωPre
  rw [← lintegral_indicator_one (measurable_prodMk_left hT), lintegral_augStepKernel ocp π t ωPre
    (measurable_one.indicator (measurable_prodMk_left hT))]
  exact hstep ωPre

private lemma augTrajLaw_ae_det_input {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (s₀ : AugState n) (κ : AugState n → EuclideanSpace ℝ (Fin m))
    (hκ : Measurable κ) (π : AugPolicy n m ocp.inputSet)
    (hker : ∀ t (h : AugHist n m t), π.kernel t h = Measure.dirac (κ h.2)) :
    ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, ∀ t : ℕ, (ω t).2 = κ (ω t).1 := by
  let D : Set (AugState n × EuclideanSpace ℝ (Fin m)) := {p | p.2 = κ p.1}
  have hD : MeasurableSet D :=
    isClosed_diagonal.measurableSet.preimage (measurable_snd.prodMk (hκ.comp measurable_fst))
  rw [ae_all_iff]; intro t; cases t with
  | zero =>
    refine ae_iff.mpr ?_
    change (augTrajLaw ocp s₀ π).toMeasure ((fun ω : AugTraj n m ↦ ω 0) ⁻¹' Dᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) hD.compl, augTrajLaw_map_zero,
      augInitMeasure_def, Measure.prod_apply hD.compl,
      lintegral_dirac' _ (measurable_measure_prodMk_left hD.compl),
      hker 0 (Fin.elim0, s₀), Measure.dirac_apply' _ (measurable_prodMk_left hD.compl)]
    exact Set.indicator_of_notMem (by simp [D]) 1
  | succ k =>
    refine augTrajLaw_ae_succ_prop ocp s₀ π k (fun _ q ↦ q.2 = κ q.1) (hD.preimage measurable_snd)
      fun ωPre ↦ ?_
    let step_d : EuclideanSpace ℝ (Fin q) → AugState n := fun d ↦
      augStep ocp (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
        (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d
    have hinner : ∀ d, ∫⁻ u', ({q : AugState n × EuclideanSpace ℝ (Fin m) | ¬ q.2 =
      κ q.1}).indicator (1 : AugState n × EuclideanSpace ℝ (Fin m) → ℝ≥0∞) (step_d d, u')
        ∂(π.kernel (k + 1) (augHistOfPrefix k ωPre (step_d d))) = 0 := fun d ↦ by
      have hm_u : Measurable (fun u' : EuclideanSpace ℝ (Fin m) ↦
          ({q : AugState n × EuclideanSpace ℝ (Fin m) | ¬ q.2 = κ q.1}).indicator
            (1 : AugState n × EuclideanSpace ℝ (Fin m) → ℝ≥0∞) (step_d d, u')) :=
        (measurable_one.indicator hD.compl).comp measurable_prodMk_left
      have h2 : (augHistOfPrefix k ωPre (step_d d)).2 = step_d d := by rw [augHistOfPrefix_def]
      rw [hker (k + 1) (augHistOfPrefix k ωPre (step_d d)), h2,
        lintegral_dirac' (κ (step_d d)) hm_u]
      exact Set.indicator_of_notMem (by simp) 1
    dsimp only [step_d] at hinner; simp_rw [hinner, lintegral_zero]

private lemma augTrajLaw_ae_next_x_dirac_zero {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp]
    (hdirac : (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))) = Measure.dirac 0)
    (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet) :
    ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure,
      ∀ t : ℕ, (ω (t + 1)).1.x = ocp.dynamics (ω t).1.x (ω t).2 0 := by
  rw [ae_all_iff]; intro t
  let R : (AugState n × EuclideanSpace ℝ (Fin m)) →
      (AugState n × EuclideanSpace ℝ (Fin m)) → Prop := fun a b ↦ b.1.x = ocp.dynamics a.1.x a.2 0
  have hR : MeasurableSet {p : (AugState n × EuclideanSpace ℝ (Fin m)) ×
      (AugState n × EuclideanSpace ℝ (Fin m)) | R p.1 p.2} :=
    isClosed_diagonal.measurableSet.preimage
      (((measurable_augState_x n).comp (measurable_fst.comp measurable_snd)).prodMk
        (IsDiscountedRiskOCP.measurable_dynamics_comp ocp ((measurable_augState_x n).comp
          (measurable_fst.comp measurable_fst)) (measurable_snd.comp measurable_fst)
          measurable_const))
  refine augTrajLaw_ae_succ_prop ocp s₀ π t R hR fun ωPre ↦ ?_
  let sPrev := ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩
  let T : Set (AugState n × EuclideanSpace ℝ (Fin m)) := {q | ¬ R sPrev q}
  have hT : MeasurableSet T := isClosed_diagonal.measurableSet.compl.preimage
    (((measurable_augState_x n).comp measurable_fst).prodMk measurable_const)
  have hm_s : Measurable (fun d : EuclideanSpace ℝ (Fin q) ↦ augStep ocp sPrev.1 sPrev.2 d) :=
    (measurable_augStep ocp).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let K : Kernel (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin m)) :=
    (π.kernel (t + 1)).comap (fun d ↦ augHistOfPrefix t ωPre (augStep ocp sPrev.1 sPrev.2 d))
      ((measurable_augHistOfPrefix t).comp (measurable_const.prodMk hm_s))
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ _
  change ∫⁻ d, ∫⁻ u', T.indicator (1 : (AugState n × EuclideanSpace ℝ (Fin m)) → ℝ≥0∞)
    (augStep ocp sPrev.1 sPrev.2 d, u') ∂K d ∂(ocp.distLaw : Measure _) = 0
  rw [hdirac]
  refine lintegral_dirac_zero_eq_zero _ (Measurable.lintegral_kernel_prod_right'
    ((measurable_one.indicator hT).comp ((hm_s.comp measurable_fst).prodMk measurable_snd))) ?_
  have hz0 : ∀ u', T.indicator (1 : (AugState n × EuclideanSpace ℝ (Fin m)) → ℝ≥0∞)
      (augStep ocp sPrev.1 sPrev.2 0, u') = 0 :=
    fun u' ↦ Set.indicator_of_notMem (by simp [T, R, augStep_x]) 1
  simp_rw [hz0, lintegral_zero]

private lemma augCost_eq_zero_of_ae_stageCost_zero {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet)
    (hae : ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, ∀ t : ℕ, ocp.stageCost (ω t).1.x (ω t).2 = 0) :
    augCost ocp s₀ π = 0 := by
  rw [augCost_def, augCostₑ_def, EReal.toReal_coe_ennreal]
  have hae' : (fun ω : AugTraj n m ↦ ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost
      (ω t).1.x (ω t).2)) =ᵐ[(augTrajLaw ocp s₀ π).toMeasure] fun _ ↦ 0 := by
    filter_upwards [hae] with ω hω
    rw [show (fun t : ℕ ↦ ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)) =
      fun _ ↦ 0 from funext fun t ↦ by rw [hω t, mul_zero, ENNReal.ofReal_zero], tsum_zero]
  rw [lintegral_congr_ae hae', lintegral_zero, ENNReal.toReal_zero]

private lemma augRisk_eq_zero_of_ae_safe {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] {s₀ : AugState n} (hpsi : s₀.psi = false)
    (π : AugPolicy n m ocp.inputSet)
    (hae : ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, ∀ t : ℕ, (ω (t + 1)).1.x ∈ ocp.safeSet) :
    augRisk ocp s₀ π = 0 := by
  rw [augRisk_def, augRiskENN_def]
  have hae' : (fun ω : AugTraj n m ↦ ∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)) =ᵐ[
      (augTrajLaw ocp s₀ π).toMeasure] fun _ ↦ 0 := by
    filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff, hae] with ω h0 hstep hx
    rw [show (fun t : ℕ ↦ if (ω t).1.psi then (1 : ℝ≥0∞) else 0) = fun _ ↦ 0 from
      funext fun t ↦ by cases t with
      | zero => simp [h0, hpsi]
      | succ k => simp [Bool.eq_false_iff.mpr fun ht ↦ (((hstep k).2.1).mp ht).2 (hx k)], tsum_zero]
  rw [lintegral_congr_ae hae', lintegral_zero, ENNReal.toReal_zero]

private lemma augTraj_xi_false_succ {n m q : ℕ} {ocp : ChanceConstrainedOCP n m q}
    [IsDiscountedRiskOCP ocp] {ω : AugTraj n m}
    (hstep : ∀ t, ((ω (t + 1)).1.xi = true ↔ (ω t).1.xi = true ∧ (ω (t + 1)).1.x ∈ ocp.safeSet) ∧
      ((ω (t + 1)).1.psi = true ↔ (ω t).1.xi = true ∧ (ω (t + 1)).1.x ∉ ocp.safeSet) ∧
      (ω (t + 1)).1.phi = gammaPhi ocp (ω t).1.phi)
    (hx1 : (ω 1).1.x ∉ ocp.safeSet) : ∀ j : ℕ, (ω (j + 1)).1.xi = false := fun j ↦ by
  induction j with
  | zero => exact Bool.eq_false_iff.mpr fun ht ↦ hx1 (((hstep 0).1).mp ht).2
  | succ q ihq =>
    exact Bool.eq_false_iff.mpr fun ht ↦ Bool.false_ne_true (ihq ▸ (((hstep (q + 1)).1).mp ht).1)

private lemma augRisk_eq_one_of_step1_unsafe {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] {s₀ : AugState n} (hxi : s₀.xi = true) (hpsi : s₀.psi = false)
    (π : AugPolicy n m ocp.inputSet)
    (hae : ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, (ω 1).1.x ∉ ocp.safeSet) :
    augRisk ocp s₀ π = 1 := by
  rw [augRisk_def, augRiskENN_def]
  have hae' : (fun ω : AugTraj n m ↦ ∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)) =ᵐ[
      (augTrajLaw ocp s₀ π).toMeasure] fun _ ↦ 1 := by
    filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff, hae] with ω h0 hstep hx1
    have hpsi1 : (ω 1).1.psi = true := ((hstep 0).2.1).mpr ⟨by rw [h0, hxi], hx1⟩
    have hpsi_succ : ∀ k : ℕ, (ω (k + 2)).1.psi = false := fun k ↦ Bool.eq_false_iff.mpr fun ht ↦
      Bool.false_ne_true ((augTraj_xi_false_succ hstep hx1 k) ▸ (((hstep (k + 1)).2.1).mp ht).1)
    rw [tsum_eq_zero_add' CompleteLattice.summable, tsum_eq_zero_add' CompleteLattice.summable,
      show (∑' k : ℕ, (if (ω (k + 2)).1.psi then (1 : ℝ≥0∞) else 0)) = 0 from by
        rw [show (fun k : ℕ ↦ if (ω (k + 2)).1.psi then (1 : ℝ≥0∞) else 0) = fun _ ↦ 0 from
          funext fun k ↦ by simp [hpsi_succ k], tsum_zero], h0, hpsi, hpsi1]; simp
  rw [lintegral_congr_ae hae', lintegral_const, measure_univ, one_mul, ENNReal.toReal_one]

private noncomputable def mkDiracZeroOCP (dyn : R1 → R1 → R1 → R1) (cost : R1 → R1 → ℝ) :
    ChanceConstrainedOCP 1 1 1 where
  dynamics := dyn; stageCost := cost; distLaw := ⟨Measure.dirac 0, inferInstance⟩
  distDomain := Set.univ; safeSet := Metric.closedBall 0 1; inputSet := Metric.closedBall 0 1
  gamma := 1 / 2; eps := 1 / 2

private lemma mkDiracZeroOCP_isDiscountedRisk {dyn : R1 → R1 → R1 → R1} {cost : R1 → R1 → ℝ}
    (hdyn : Measurable (fun p : R1 × R1 × R1 ↦ dyn p.1 p.2.1 p.2.2))
    (hcost : Measurable (fun p : R1 × R1 ↦ cost p.1 p.2)) (hcost0 : ∀ x u, 0 ≤ cost x u) :
    IsDiscountedRiskOCP (mkDiracZeroOCP dyn cost) where
  gamma_pos := by norm_num [mkDiracZeroOCP];
  gamma_lt_one := by norm_num [mkDiracZeroOCP]
  eps_nonneg := by norm_num [mkDiracZeroOCP];
  eps_lt_one := by norm_num [mkDiracZeroOCP]
  stageCost_nonneg := hcost0; measurable_dynamics := hdyn; measurable_stageCost := hcost
  measurableSet_safeSet := measurableSet_closedBall
  measurableSet_inputSet := measurableSet_closedBall
  measurableSet_distDomain := MeasurableSet.univ
  distLaw_compl_distDomain := by simp [mkDiracZeroOCP]

private lemma mkDiracZeroOCP_isContinuous {dyn : R1 → R1 → R1 → R1} {cost : R1 → R1 → ℝ}
    (hinst : IsDiscountedRiskOCP (mkDiracZeroOCP dyn cost))
    (hdyn : Continuous (fun p : R1 × R1 × R1 ↦ dyn p.1 p.2.1 p.2.2))
    (hcost : Continuous (fun p : R1 × R1 ↦ cost p.1 p.2)) (hdyn0 : dyn 0 0 0 = 0) :
    IsContinuousOCP (mkDiracZeroOCP dyn cost) where
  continuous_dynamics := hdyn; continuous_stageCost := hcost
  isCompact_safeSet := isCompact_closedBall 0 1; isCompact_inputSet := isCompact_closedBall 0 1
  nonempty_origFeasibleSet := by
    have _ := hinst; intro _; have h0 : (0 : R1) ∈ (mkDiracZeroOCP dyn cost).safeSet :=
      Metric.mem_closedBall_self zero_le_one
    refine ⟨0, (mem_origFeasibleSet_iff _ _).mpr ⟨h0, zeroOrigPolicy h0, ?_⟩⟩
    rw [mem_origFeasiblePolicies_iff,
      origRisk_zero_of_zeroOrigPolicy (mkDiracZeroOCP dyn cost) rfl hdyn0 h0 h0]
    norm_num [mkDiracZeroOCP]

end SharedHelpers

/-! ### 1. Proposition 2 Refutation (`\label{prop:continuity_iteration}`) -/

section Prop2Refutation

/-- One-dimensional doubling system $x_{t+1} = 2 x_t$ with $\mathcal{X} = \mathcal{U} = [-1, 1]$,
$\ell \equiv 0$, $d_t = 0$, $\gamma = 1/2$, $\varepsilon = 1/2$. -/
noncomputable def doublingOCP : ChanceConstrainedOCP 1 1 1 :=
  mkDiracZeroOCP (fun x _ _ ↦ (2 : ℝ) • x) (fun _ _ ↦ 0)

instance instIsDiscountedRiskOCPDoublingOCP : IsDiscountedRiskOCP doublingOCP :=
  mkDiracZeroOCP_isDiscountedRisk (by fun_prop) measurable_const (fun _ _ ↦ le_rfl)

instance : IsBoundedStageCost doublingOCP where exists_bound := ⟨0, le_rfl, fun _ _ ↦ le_rfl⟩

instance : IsContinuousOCP doublingOCP :=
  mkDiracZeroOCP_isContinuous instIsDiscountedRiskOCPDoublingOCP (by fun_prop) continuous_const
    (smul_zero _)

private lemma doublingOCP_two_smul_mem_iff (x : R1) :
    (2 : ℝ) • x ∈ doublingOCP.safeSet ↔ ‖x‖ ≤ 1 / 2 := by
  rw [doublingOCP, mkDiracZeroOCP, Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;> intro h <;> linarith

private lemma dpIter_doublingOCP_succ (m : ℕ) (s : AugState 1) (lam : ℝ) :
    dpIter doublingOCP (m + 1) s lam =
      lam * (if s.psi then 1 else 0) + dpIter doublingOCP m (augStep doublingOCP s 0 0) lam := by
  rw [dpIter_succ]
  have hconst : ∀ u : R1, s.phi.1 * doublingOCP.stageCost s.x u + lam * (if s.psi then 1 else 0) +
      ∫ d, dpIter doublingOCP m (augStep doublingOCP s u d) lam ∂(doublingOCP.distLaw : Measure _) =
      lam * (if s.psi then 1 else 0) + dpIter doublingOCP m (augStep doublingOCP s 0 0) lam :=
    fun u ↦ by
      have hint : (∫ d, dpIter doublingOCP m (augStep doublingOCP s u d) lam
          ∂(doublingOCP.distLaw : Measure _)) =
          dpIter doublingOCP m (augStep doublingOCP s 0 0) lam := by
        change ∫ d, dpIter doublingOCP m (augStep doublingOCP s u d) lam ∂Measure.dirac 0 = _
        rw [integral_dirac, show augStep doublingOCP s u 0 = augStep doublingOCP s 0 0 from by
          ext <;> simp [augStep_x, augStep_xi, augStep_psi, augStep_phi, doublingOCP,
            mkDiracZeroOCP]]
      rw [hint, show doublingOCP.stageCost s.x u = 0 from rfl, mul_zero, zero_add]
  rw [show ((fun u ↦ s.phi.1 * doublingOCP.stageCost s.x u + lam * (if s.psi then 1 else 0) +
      ∫ d, dpIter doublingOCP m (augStep doublingOCP s u d) lam
        ∂(doublingOCP.distLaw : Measure _)) '' doublingOCP.inputSet) =
      {lam * (if s.psi then 1 else 0) +
        dpIter doublingOCP m (augStep doublingOCP s 0 0) lam} from by
    ext y; simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨u, _, rfl⟩; exact hconst u,
      by rintro rfl; exact ⟨0, Metric.mem_closedBall_self zero_le_one, hconst 0⟩⟩, csInf_singleton]

private lemma augStep_doublingOCP_of_mem {x : R1} {phi : Set.Icc (0 : ℝ) 1}
    (hmem : (2 : ℝ) • x ∈ doublingOCP.safeSet) : augStep doublingOCP ⟨x, true, false, phi⟩ 0 0 =
      ⟨(2 : ℝ) • x, true, false, gammaPhi doublingOCP phi⟩ := by
  rw [augStep_def]; have h1 : @decide (doublingOCP.dynamics x 0 0 ∈ doublingOCP.safeSet)
      (Classical.propDecidable _) = true :=
    (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hmem
  simp only [Bool.true_and, h1, Bool.not_true]; rfl

private lemma augStep_doublingOCP_of_notMem {x : R1} {phi : Set.Icc (0 : ℝ) 1}
    (hnmem : (2 : ℝ) • x ∉ doublingOCP.safeSet) : augStep doublingOCP ⟨x, true, false, phi⟩ 0 0 =
      ⟨(2 : ℝ) • x, false, true, gammaPhi doublingOCP phi⟩ := by
  rw [augStep_def]; have h1 : @decide (doublingOCP.dynamics x 0 0 ∈ doublingOCP.safeSet)
      (Classical.propDecidable _) = false :=
    (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hnmem
  simp only [Bool.true_and, h1, Bool.not_false]; rfl

/-- Counterexample witness for Proposition 2 (`root.tex:360–362`) at horizon $h = 3$. -/
theorem prop2_counterexample_h3 :
    let barX : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 (1 / 2)
    BoundaryZeroMeasure doublingOCP barX ∧
    (let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 4 : ℝ)
     x₀ ∈ barX ∧ dpIter doublingOCP 3 ⟨x₀, true, false, ⟨1, zero_le_one, le_rfl⟩⟩ 1 = 0) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      let xδ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 4 + δ : ℝ)
      xδ ∈ barX ∧ dpIter doublingOCP 3 ⟨xδ, true, false, ⟨1, zero_le_one, le_rfl⟩⟩ 1 = 1) := by
  intro barX
  have hbm : BoundaryZeroMeasure doublingOCP barX := by
    refine ⟨Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
      (by norm_num)), fun x hx u _ ↦ ?_⟩
    change (Measure.dirac (0 : R1))
      {d | doublingOCP.dynamics x u d ∈ frontier (Metric.closedBall 0 1)} = 0
    rw [Measure.dirac_apply]; refine Set.indicator_of_notMem (fun hmem ↦ ?_) 1
    simp only [mem_ofPred_eq, doublingOCP, mkDiracZeroOCP,
      frontier_closedBall (0 : R1) one_ne_zero, Metric.mem_sphere, dist_zero_right,
      norm_two_smul_fin1] at hmem
    rw [Metric.mem_ball, dist_zero_right, norm_euclidean_fin1] at hx; linarith
  refine ⟨hbm, ?_, ?_⟩
  · intro x₀; have hx₀ : |x₀ 0| = 1 / 4 := by norm_num [x₀]
    refine ⟨by rw [Metric.mem_ball, dist_zero_right, norm_euclidean_fin1, hx₀]; norm_num, ?_⟩
    have h1 : (2 : ℝ) • x₀ ∈ doublingOCP.safeSet :=
      (doublingOCP_two_smul_mem_iff x₀).mpr (by rw [norm_euclidean_fin1, hx₀]; norm_num)
    have h2 : (2 : ℝ) • ((2 : ℝ) • x₀) ∈ doublingOCP.safeSet :=
      (doublingOCP_two_smul_mem_iff ((2 : ℝ) • x₀)).mpr
        (by rw [norm_two_smul_fin1, hx₀]; norm_num)
    rw [dpIter_doublingOCP_succ 2, augStep_doublingOCP_of_mem h1, dpIter_doublingOCP_succ 1,
      augStep_doublingOCP_of_mem h2, dpIter_doublingOCP_succ 0, dpIter_zero]; simp
  · intro δ hδ0 hδ4 xδ
    have hxδ : |xδ 0| = 1 / 4 + δ := by simp only [xδ]; exact abs_of_pos (by linarith)
    refine ⟨by rw [Metric.mem_ball, dist_zero_right, norm_euclidean_fin1, hxδ]; linarith, ?_⟩
    have h1 : (2 : ℝ) • xδ ∈ doublingOCP.safeSet :=
      (doublingOCP_two_smul_mem_iff xδ).mpr (by rw [norm_euclidean_fin1, hxδ]; linarith)
    have h2 : (2 : ℝ) • ((2 : ℝ) • xδ) ∉ doublingOCP.safeSet :=
      mt (doublingOCP_two_smul_mem_iff ((2 : ℝ) • xδ)).mp
        (by rw [norm_two_smul_fin1, hxδ]; linarith)
    rw [dpIter_doublingOCP_succ 2, augStep_doublingOCP_of_mem h1, dpIter_doublingOCP_succ 1,
      augStep_doublingOCP_of_notMem h2, dpIter_doublingOCP_succ 0, dpIter_zero]; simp

private lemma not_continuousOn_of_seq_jump {barX : Set R1} {S : Set ℝ} (h1S : (1 : ℝ) ∈ S)
    {f : AugState 1 → ℝ → ℝ} (hcont : ContinuousOn (fun p : AugState 1 × ℝ ↦ f p.1 p.2)
      (barAugStateSet barX ×ˢ S))
    {x₀ : R1} (hx₀ : x₀ ∈ barX) {xSeq : ℕ → R1} (hx_lim : Tendsto xSeq atTop (nhds x₀))
    (hx_mem : ∀ k, xSeq k ∈ barX) (hf0 : f (sOne x₀) 1 = 0)
    (hf1 : ∀ k, f (sOne (xSeq k)) 1 = 1) : False := by
  have hlim : Tendsto (fun k ↦ f (sOne (xSeq k)) 1) atTop (nhds (f (sOne x₀) 1)) :=
    (hcont.continuousWithinAt ⟨(mem_barAugStateSet_iff barX (sOne x₀)).mpr hx₀, h1S⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_augState_mk_const hx_lim true false ⟨1, zero_le_one, le_rfl⟩).prodMk_nhds
          tendsto_const_nhds)
        (Eventually.of_forall fun k ↦ ⟨(mem_barAugStateSet_iff barX (sOne (xSeq k))).mpr
          (hx_mem k), h1S⟩))
  rw [funext hf1, hf0] at hlim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim; norm_num at h10

/-- Formal disproof of Proposition 2 (`\label{prop:continuity_iteration}`, `root.tex:360–362`). -/
theorem prop2_disproof :
    ¬ (∀ (ocp : ChanceConstrainedOCP 1 1 1) [IsDiscountedRiskOCP ocp]
      [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
      (barX : Set (EuclideanSpace ℝ (Fin 1))) [BoundaryZeroMeasure ocp barX]
      (h : ℕ), ContinuousOn (fun p : AugState 1 × ℝ ↦ dpIter ocp h p.1 p.2)
        (barAugStateSet barX ×ˢ Set.Ici (0 : ℝ))) := by
  intro H; obtain ⟨hbm, ⟨hx₀_bar, hJ0⟩, hδ_spec⟩ := prop2_counterexample_h3
  let δ : ℕ → ℝ := fun k ↦ 1 / (2 : ℝ) ^ (k + 3)
  have hδ_lt : ∀ k, δ k < 1 / 4 := fun k ↦ by
    have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 3 ≤ k + 3)
      norm_num at this; exact this
    dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hx_lim : Tendsto (fun k ↦ optU (1 / 4 + δ k)) atTop (nhds (optU (1 / 4))) := by
    rw [show (fun k ↦ optU (1 / 4 + δ k)) = fun k ↦ optU (1 / 4) + optU (1 * (1 / 2) ^ (k + 3)) by
      funext k; ext i; simp [δ]]
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_scaled_half_pow 1 zero_lt_one le_rfl 3)
  exact not_continuousOn_of_seq_jump (Set.mem_Ici.mpr zero_le_one)
    (@H doublingOCP _ _ _ (Metric.ball 0 (1 / 2)) hbm 3) hx₀_bar hx_lim
    (fun k ↦ (hδ_spec (δ k) (by positivity) (hδ_lt k)).1) hJ0
    (fun k ↦ (hδ_spec (δ k) (by positivity) (hδ_lt k)).2)

end Prop2Refutation

/-! ### 2. Proposition 4 Refutation (`\label{prop:feasibility}`) -/

section Prop4Refutation

/-- One-dimensional two-action OCP (`root.tex:476–515`):
$x_{t+1} = 2 u_t$, $\mathcal{X} = \mathcal{U} = [-1, 1]$, $\ell(x, u) = \max(0, 1 - |u_0|)$,
$\gamma = 1/2$, $\varepsilon = 1/2$. -/
noncomputable def nonuniqueOptOCP : ChanceConstrainedOCP 1 1 1 :=
  mkDiracZeroOCP (fun _ u _ ↦ (2 : ℝ) • u) (fun _ u ↦ max 0 (1 - |u 0|))

private lemma continuous_nonuniqueOpt_stageCost :
    Continuous (fun p : R1 × R1 ↦ max (0 : ℝ) (1 - |p.2 0|)) :=
  continuous_const.max (continuous_const.sub (continuous_abs.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd)))

instance instIsDiscountedRiskOCPNonuniqueOptOCP : IsDiscountedRiskOCP nonuniqueOptOCP :=
  mkDiracZeroOCP_isDiscountedRisk (by fun_prop) continuous_nonuniqueOpt_stageCost.measurable
    (fun _ _ ↦ le_max_left _ _)

instance : IsBoundedStageCost nonuniqueOptOCP where
  exists_bound := ⟨1, zero_le_one, fun _ u ↦ max_le zero_le_one (by linarith [abs_nonneg (u 0)])⟩

instance : IsContinuousOCP nonuniqueOptOCP :=
  mkDiracZeroOCP_isContinuous instIsDiscountedRiskOCPNonuniqueOptOCP (by fun_prop)
    continuous_nonuniqueOpt_stageCost (smul_zero _)

private noncomputable def uSafeHalf : R1 := optU (1 / 2)
private noncomputable def uUnsafe : R1 := optU 1

private lemma nonuniqueOpt_mem_input_iff (u : R1) : u ∈ nonuniqueOptOCP.inputSet ↔ |u 0| ≤ 1 := by
  simp only [nonuniqueOptOCP, mkDiracZeroOCP, Metric.mem_closedBall, dist_zero_right,
    norm_euclidean_fin1]

private lemma nonuniqueOpt_two_smul_mem_iff (u : R1) :
    (2 : ℝ) • u ∈ nonuniqueOptOCP.safeSet ↔ |u 0| ≤ 1 / 2 := by
  rw [nonuniqueOptOCP, mkDiracZeroOCP, Metric.mem_closedBall, dist_zero_right, norm_two_smul_fin1]
  constructor <;> intro h <;> linarith

private lemma uSafeHalf_mem_inputSet : uSafeHalf ∈ nonuniqueOptOCP.inputSet :=
  (nonuniqueOpt_mem_input_iff uSafeHalf).mpr (by norm_num [uSafeHalf])
private lemma uUnsafe_mem_inputSet : uUnsafe ∈ nonuniqueOptOCP.inputSet :=
  (nonuniqueOpt_mem_input_iff uUnsafe).mpr (by norm_num [uUnsafe])
private lemma two_smul_uSafeHalf_mem : (2 : ℝ) • uSafeHalf ∈ nonuniqueOptOCP.safeSet :=
  (nonuniqueOpt_two_smul_mem_iff uSafeHalf).mpr (by norm_num [uSafeHalf])
private lemma two_smul_uUnsafe_notMem : (2 : ℝ) • uUnsafe ∉ nonuniqueOptOCP.safeSet :=
  mt (nonuniqueOpt_two_smul_mem_iff uUnsafe).mp (by norm_num [uUnsafe])
private lemma stageCost_uUnsafe (x : R1) : nonuniqueOptOCP.stageCost x uUnsafe = 0 := by
  simp [nonuniqueOptOCP, mkDiracZeroOCP, uUnsafe]
private lemma stageCost_uSafeHalf (x : R1) : nonuniqueOptOCP.stageCost x uSafeHalf = 1 / 2 := by
  simp [nonuniqueOptOCP, mkDiracZeroOCP, uSafeHalf]; norm_num

private lemma ennreal_tsum_half_pow :
    (∑' t : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ t)) = ENNReal.ofReal 2 := by
  rw [show (fun t : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ t)) = fun t : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ t from
    funext fun t ↦ by rw [ENNReal.ofReal_pow (by norm_num), one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
    ENNReal.tsum_geometric_two]; norm_num

private lemma augCost_const_uSafeHalf (x : R1) (psi : Bool) (φ : Set.Icc (0 : ℝ) 1) :
    augCost nonuniqueOptOCP ⟨x, true, psi, φ⟩ (constPi uSafeHalf uSafeHalf_mem_inputSet) = φ.1 := by
  let πSafe := constPi uSafeHalf uSafeHalf_mem_inputSet
  rw [augCost_def, augCostₑ_def, EReal.toReal_coe_ennreal]
  have hae_u := augTrajLaw_ae_det_input nonuniqueOptOCP ⟨x, true, psi, φ⟩ (fun _ ↦ uSafeHalf)
    measurable_const πSafe (fun t h ↦ AugPolicy.ofStationaryMarkov_kernel_apply _ _ _ t h)
  have hae : (fun ω : AugTraj 1 1 ↦ ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 *
      nonuniqueOptOCP.stageCost (ω t).1.x (ω t).2)) =ᵐ[(augTrajLaw nonuniqueOptOCP
      ⟨x, true, psi, φ⟩ πSafe).toMeasure] fun _ ↦ ENNReal.ofReal (φ.1 * (1 / 2)) *
      ∑' t : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ t) := by
    filter_upwards [augTrajLaw_ae_phi, hae_u] with ω hphi hu
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun t ↦ ?_
    rw [hphi t, hu t, stageCost_uSafeHalf, ← ENNReal.ofReal_mul (mul_nonneg φ.2.1 (by norm_num))]
    congr 1; dsimp only [nonuniqueOptOCP, mkDiracZeroOCP]; ring
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one, ennreal_tsum_half_pow,
    ← ENNReal.ofReal_mul (mul_nonneg φ.2.1 (by norm_num)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg φ.2.1 (by norm_num)) (by norm_num))]; ring

private lemma augRisk_const_uSafeHalf (x : R1) (φ : Set.Icc (0 : ℝ) 1) :
    augRisk nonuniqueOptOCP ⟨x, true, false, φ⟩ (constPi uSafeHalf uSafeHalf_mem_inputSet) = 0 := by
  let πSafe := constPi uSafeHalf uSafeHalf_mem_inputSet
  refine augRisk_eq_zero_of_ae_safe nonuniqueOptOCP rfl πSafe ?_
  have hae_u := augTrajLaw_ae_det_input nonuniqueOptOCP ⟨x, true, false, φ⟩ (fun _ ↦ uSafeHalf)
    measurable_const πSafe (fun t h ↦ AugPolicy.ofStationaryMarkov_kernel_apply _ _ _ t h)
  filter_upwards [hae_u, augTrajLaw_ae_next_x_dirac_zero nonuniqueOptOCP rfl _ πSafe] with
    ω hu hx t; rw [hx t, hu t]; exact two_smul_uSafeHalf_mem

private lemma augCost_and_risk_const_uUnsafe (s : AugState 1) (hxi : s.xi = true)
    (hpsi : s.psi = false) :
    augCost nonuniqueOptOCP s (constPi uUnsafe uUnsafe_mem_inputSet) = 0 ∧
      augRisk nonuniqueOptOCP s (constPi uUnsafe uUnsafe_mem_inputSet) = 1 := by
  let πUnsafe := constPi uUnsafe uUnsafe_mem_inputSet
  have hae_u := augTrajLaw_ae_det_input nonuniqueOptOCP s (fun _ ↦ uUnsafe)
    measurable_const πUnsafe (fun t h ↦ AugPolicy.ofStationaryMarkov_kernel_apply _ _ _ t h)
  refine ⟨augCost_eq_zero_of_ae_stageCost_zero nonuniqueOptOCP s πUnsafe
    (by filter_upwards [hae_u] with ω hu t; rw [hu t, stageCost_uUnsafe]),
    augRisk_eq_one_of_step1_unsafe nonuniqueOptOCP hxi hpsi πUnsafe (by
      filter_upwards [hae_u, augTrajLaw_ae_next_x_dirac_zero nonuniqueOptOCP rfl s πUnsafe] with
        ω hu hx; rw [hx 0, hu 0]; exact two_smul_uUnsafe_notMem)⟩

private lemma nonuniqueOpt_policy_split_bounds (s : AugState 1) (hxi : s.xi = true)
    (π : AugPolicy 1 1 nonuniqueOptOCP.inputSet) : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      s.phi.1 * p ≤ augCost nonuniqueOptOCP s π ∧ 1 - p ≤ augRisk nonuniqueOptOCP s π := by
  let μ : Measure (AugTraj 1 1) := (augTrajLaw nonuniqueOptOCP s π).toMeasure
  let Esafe : Set (AugTraj 1 1) := {ω | ∀ t : ℕ, |(ω t).2 0| ≤ 1 / 2}
  have hEsafe : MeasurableSet Esafe := by
    rw [show Esafe = ⋂ t : ℕ, (fun ω : AugTraj 1 1 ↦ |(ω t).2 0|) ⁻¹' Set.Iic (1 / 2) by
      ext; simp [Esafe]]
    exact MeasurableSet.iInter fun t ↦ measurableSet_Iic.preimage ((continuous_abs.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd)).measurable.comp
      (measurable_pi_apply t))
  refine ⟨μ.real Esafe, MeasureTheory.measureReal_nonneg, measureReal_le_one, ?_, ?_⟩
  · have hφ0 : 0 ≤ s.phi.1 := s.phi.2.1
    have hcost_enn : ENNReal.ofReal s.phi.1 * μ Esafe ≤ ∫⁻ ω, ∑' t : ℕ,
        ENNReal.ofReal ((ω t).1.phi.1 * nonuniqueOptOCP.stageCost (ω t).1.x (ω t).2) ∂μ := by
      rw [← setLIntegral_const (μ := μ) (s := Esafe) (ENNReal.ofReal s.phi.1)]
      refine (setLIntegral_mono_ae' hEsafe ?_).trans (setLIntegral_le_lintegral _ _)
      filter_upwards [augTrajLaw_ae_phi (ocp := nonuniqueOptOCP) (s₀ := s) (π := π)] with ω hphi hω
      have hsum : ENNReal.ofReal s.phi.1 =
          ∑' t : ℕ, ENNReal.ofReal (s.phi.1 * (1 / 2 : ℝ)) * ENNReal.ofReal ((1 / 2 : ℝ) ^ t) := by
        rw [ENNReal.tsum_mul_left, ennreal_tsum_half_pow,
          ← ENNReal.ofReal_mul (mul_nonneg hφ0 (by norm_num))]; ring_nf
      rw [hsum]; refine tsum_le_tsum fun t ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hφ0 (by norm_num)), hphi t]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsc : (1 / 2 : ℝ) ≤ nonuniqueOptOCP.stageCost (ω t).1.x (ω t).2 := by
        dsimp only [nonuniqueOptOCP, mkDiracZeroOCP]; exact le_max_of_le_right (by linarith [hω t])
      have hle := mul_le_mul_of_nonneg_left hsc (mul_nonneg (pow_nonneg (by norm_num
        [nonuniqueOptOCP, mkDiracZeroOCP] : (0 : ℝ) ≤ nonuniqueOptOCP.gamma) t) hφ0)
      dsimp only [nonuniqueOptOCP, mkDiracZeroOCP] at hle ⊢; linarith
    have hfin : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 *
        nonuniqueOptOCP.stageCost (ω t).1.x (ω t).2) ∂μ) ≠ ⊤ := by
      have hlt := augCostₑ_lt_top nonuniqueOptOCP s π; rw [augCostₑ_def] at hlt
      exact fun htop ↦ by rw [htop] at hlt; simp at hlt
    have hr := ENNReal.toReal_mono hfin hcost_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ0, ← Measure.real_def] at hr
    simpa [augCost_def, augCostₑ_def] using hr
  · have hrisk_enn : μ Esafeᶜ ≤ augRiskENN nonuniqueOptOCP s π := by
      rw [augRiskENN_def, ← one_mul (μ Esafeᶜ), ← setLIntegral_const (μ := μ) (s := Esafeᶜ) 1]
      refine (setLIntegral_mono_ae' hEsafe.compl ?_).trans (setLIntegral_le_lintegral _ _)
      filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff,
        augTrajLaw_ae_next_x_dirac_zero nonuniqueOptOCP rfl s π] with ω h0 hstep hx hω
      classical
      have hex : ∃ t : ℕ, 1 / 2 < |(ω t).2 0| := by by_contra hno; push Not at hno; exact hω hno
      let t₀ := Nat.find hex
      have hxi_all : ∀ k ≤ t₀, (ω k).1.xi = true := fun k hk ↦ by
        induction k with
        | zero => rw [h0, hxi]
        | succ m ihm =>
          rw [(hstep m).1]; refine ⟨ihm (Nat.le_of_succ_le hk), ?_⟩
          rw [hx m]; exact (nonuniqueOpt_two_smul_mem_iff _).mpr (not_lt.mp (Nat.find_min hex hk))
      have hpsi_t₀ : (ω (t₀ + 1)).1.psi = true := ((hstep t₀).2.1).mpr ⟨hxi_all t₀ le_rfl, by
        rw [hx t₀]; exact mt (nonuniqueOpt_two_smul_mem_iff _).mp (not_le.mpr (Nat.find_spec hex))⟩
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hpsi_t₀ h).symm.trans_le
        (le_tsum (fun t ↦ if (ω t).1.psi then (1 : ℝ≥0∞) else 0) (t₀ + 1))
    have hcomp : μ.real Esafe + μ.real Esafeᶜ = 1 := by
      rw [Measure.real_def, Measure.real_def, ← ENNReal.toReal_add (measure_ne_top μ Esafe)
        (measure_ne_top μ Esafeᶜ), measure_add_measure_compl hEsafe, measure_univ,
        ENNReal.toReal_one]
    have hle := ENNReal.toReal_mono (augRiskENN_ne_top nonuniqueOptOCP s π) hrisk_enn
    rw [← Measure.real_def, ← augRisk_def] at hle; linarith

private lemma dualFn_nonuniqueOptOCP {lam : ℝ} (hlam : 0 ≤ lam) :
    dualFn nonuniqueOptOCP (sOne 0) lam = 1 / 2 - |lam - 1| / 2 := by
  let s₀ := sOne 0; let πSafe := constPi uSafeHalf uSafeHalf_mem_inputSet
  let πUnsafe := constPi uUnsafe uUnsafe_mem_inputSet
  have hmin_eq : min (1 - lam / 2) (lam / 2) = 1 / 2 - |lam - 1| / 2 := by
    cases le_total lam 1 <;> [rw [abs_of_nonpos (sub_nonpos.mpr ‹_›), min_eq_right (by linarith)];
      rw [abs_of_nonneg (sub_nonneg.mpr ‹_›), min_eq_left (by linarith)]] <;> ring
  have hupper : dualFn nonuniqueOptOCP s₀ lam ≤ 1 / 2 - |lam - 1| / 2 := by
    have h1 := dualFn_le_lagrangian nonuniqueOptOCP s₀ πSafe hlam
    have h2 := dualFn_le_lagrangian nonuniqueOptOCP s₀ πUnsafe hlam
    rw [lagrangian_eq_augCost_add_mul_sub, augCost_const_uSafeHalf, augRisk_const_uSafeHalf] at h1
    obtain ⟨hc, hr⟩ := augCost_and_risk_const_uUnsafe s₀ rfl rfl
    rw [lagrangian_eq_augCost_add_mul_sub, hc, hr] at h2
    rw [show nonuniqueOptOCP.eps = 1 / 2 from rfl] at h1 h2
    rw [show s₀.phi.1 = 1 from rfl] at h1; rw [← hmin_eq]; exact le_min (by linarith) (by linarith)
  have hlower : 1 / 2 - |lam - 1| / 2 ≤ dualFn nonuniqueOptOCP s₀ lam := by
    rw [← hmin_eq]
    have hdual_lb :
        ((min (1 - lam / 2) (lam / 2) : ℝ) : EReal) ≤ dualFnₑ nonuniqueOptOCP s₀ lam := by
      rw [dualFnₑ_def]; refine le_iInf fun π ↦ ?_
      rw [lagrangianₑ_eq_coe nonuniqueOptOCP (augCostₑ_lt_top nonuniqueOptOCP s₀ π),
        EReal.coe_le_coe_iff]
      obtain ⟨p, hp0, hp1, hcost, hrisk⟩ := nonuniqueOpt_policy_split_bounds s₀ rfl π
      have hmin1 : min (1 - lam / 2) (lam / 2) ≤ p * (1 - lam / 2) + (1 - p) * (lam / 2) := by
        nlinarith [min_le_left (1 - lam / 2) (lam / 2), min_le_right (1 - lam / 2) (lam / 2)]
      have hmul : lam * ((1 - p) - 1 / 2) ≤
          lam * (augRisk nonuniqueOptOCP s₀ π - nonuniqueOptOCP.eps) :=
        mul_le_mul_of_nonneg_left (by rw [show nonuniqueOptOCP.eps = 1 / 2 from rfl]; linarith) hlam
      rw [show s₀.phi.1 = 1 from rfl, one_mul] at hcost; linarith
    have hne : dualFnₑ nonuniqueOptOCP s₀ lam ≠ ⊤ :=
      ((dualFnₑ_def nonuniqueOptOCP s₀ lam ▸ iInf_le _ πSafe).trans_lt (by
        rw [lagrangianₑ_eq_coe nonuniqueOptOCP (augCostₑ_lt_top nonuniqueOptOCP s₀ πSafe)]
        exact EReal.coe_lt_top _)).ne
    simpa [dualFn_def] using EReal.toReal_le_toReal hdual_lb (EReal.coe_ne_bot _) hne
  exact le_antisymm hupper hlower

private lemma perfValue_nonuniqueOptOCP (x : R1) (φ : Set.Icc (0 : ℝ) 1) :
    perfValue nonuniqueOptOCP x φ = 0 := by
  let πUnsafe := constPi uUnsafe uUnsafe_mem_inputSet
  have hae_u := augTrajLaw_ae_det_input nonuniqueOptOCP ⟨x, false, false, φ⟩ (fun _ ↦ uUnsafe)
    measurable_const πUnsafe (fun t h ↦ AugPolicy.ofStationaryMarkov_kernel_apply _ _ _ t h)
  have hcost0 := augCost_eq_zero_of_ae_stageCost_zero nonuniqueOptOCP ⟨x, false, false, φ⟩ πUnsafe
    (by filter_upwards [hae_u] with ω hu t; rw [hu t, stageCost_uUnsafe])
  have hle : perfValue nonuniqueOptOCP x φ ≤ 0 := by
    rw [perfValue_def]; have h1 := dpValue_le_augCost_add_mul_augRisk nonuniqueOptOCP
      ⟨x, false, false, φ⟩ le_rfl πUnsafe; rw [hcost0, zero_mul, add_zero] at h1; exact h1
  have hge : 0 ≤ perfValue nonuniqueOptOCP x φ := by
    rw [perfValue_def]; exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_dpIter_dpValue nonuniqueOptOCP ⟨x, false, false, φ⟩ le_rfl)
      (Eventually.of_forall fun h ↦ dpIter_nonneg nonuniqueOptOCP h _ le_rfl)
  exact le_antisymm hle hge

private lemma dpValue_nonuniqueOptOCP_true_false (x : R1) (φ : Set.Icc (0 : ℝ) 1) :
    dpValue nonuniqueOptOCP ⟨x, true, false, φ⟩ 1 = φ.1 := by
  let πSafe := constPi uSafeHalf uSafeHalf_mem_inputSet
  have hle : dpValue nonuniqueOptOCP ⟨x, true, false, φ⟩ 1 ≤ φ.1 := by
    have h1 := dpValue_le_augCost_add_mul_augRisk nonuniqueOptOCP ⟨x, true, false, φ⟩
      zero_le_one πSafe; rw [augCost_const_uSafeHalf, augRisk_const_uSafeHalf] at h1; linarith
  have hge : φ.1 ≤ dpValue nonuniqueOptOCP ⟨x, true, false, φ⟩ 1 := by
    rw [dpValue_def]
    have hinf_lb : ((φ.1 : ℝ) : EReal) ≤ ⨅ π : AugPolicy 1 1 nonuniqueOptOCP.inputSet,
        augCostₑ nonuniqueOptOCP ⟨x, true, false, φ⟩ π +
          ((1 * augRisk nonuniqueOptOCP ⟨x, true, false, φ⟩ π : ℝ) : EReal) := by
      refine le_iInf fun π ↦ ?_
      have hfin : augCostₑ nonuniqueOptOCP ⟨x, true, false, φ⟩ π +
          ((1 * augRisk nonuniqueOptOCP ⟨x, true, false, φ⟩ π : ℝ) : EReal) =
          ((augCost nonuniqueOptOCP ⟨x, true, false, φ⟩ π +
            augRisk nonuniqueOptOCP ⟨x, true, false, φ⟩ π : ℝ) : EReal) := by
        rw [← EReal.coe_toReal (augCostₑ_lt_top nonuniqueOptOCP _ π).ne
          (by rw [augCostₑ_def]; exact EReal.coe_ennreal_ne_bot _), ← EReal.coe_add, augCost_def]
        simp
      rw [hfin, EReal.coe_le_coe_iff]
      obtain ⟨p, hp0, hp1, hcost, hrisk⟩ :=
        nonuniqueOpt_policy_split_bounds ⟨x, true, false, φ⟩ rfl π; nlinarith [φ.2.2]
    have hne : (⨅ π : AugPolicy 1 1 nonuniqueOptOCP.inputSet, augCostₑ nonuniqueOptOCP
        ⟨x, true, false, φ⟩ π + ((1 * augRisk nonuniqueOptOCP ⟨x, true, false, φ⟩ π : ℝ) :
        EReal)) ≠ ⊤ := ((iInf_le (fun π ↦ augCostₑ nonuniqueOptOCP ⟨x, true, false, φ⟩ π +
      ((1 * augRisk nonuniqueOptOCP ⟨x, true, false, φ⟩ π : ℝ) : EReal)) πSafe).trans_lt
      (EReal.add_lt_top (augCostₑ_lt_top nonuniqueOptOCP _ πSafe).ne (EReal.coe_ne_top _))).ne
    simpa using EReal.toReal_le_toReal hinf_lb (EReal.coe_ne_bot _) hne
  exact le_antisymm hle hge

/-- Stationary policy map selecting $u \equiv 1$ when $\phi = 1$ or $\xi = \mathrm{false}$,
and $u \equiv 1/2$ otherwise. -/
noncomputable def nonuniqueOptBadPolicyMap (s : AugState 1) : EuclideanSpace ℝ (Fin 1) :=
  if s.phi.1 = 1 ∨ s.xi = false then uUnsafe else uSafeHalf

lemma measurable_nonuniqueOptBadPolicyMap : Measurable nonuniqueOptBadPolicyMap := by
  classical
  exact Measurable.ite (((measurableSet_singleton (1 : ℝ)).preimage
    (continuous_subtype_val.comp (continuous_augState_phi 1)).measurable).union
    ((measurableSet_singleton false).preimage (measurable_augState_xi 1)))
    measurable_const measurable_const

lemma nonuniqueOptBadPolicyMap_mem (s : AugState 1) :
    nonuniqueOptBadPolicyMap s ∈ nonuniqueOptOCP.inputSet := by
  unfold nonuniqueOptBadPolicyMap; split_ifs
  · exact uUnsafe_mem_inputSet
  · exact uSafeHalf_mem_inputSet

/-- Stationary Markov policy induced by `nonuniqueOptBadPolicyMap`. -/
noncomputable def nonuniqueOptBadPolicy : AugPolicy 1 1 nonuniqueOptOCP.inputSet :=
  AugPolicy.ofStationaryMarkov nonuniqueOptBadPolicyMap measurable_nonuniqueOptBadPolicyMap
    nonuniqueOptBadPolicyMap_mem

private lemma augStep_nonuniqueOpt_of_mem {s : AugState 1} (hxi : s.xi = true) {u : R1}
    (hmem : (2 : ℝ) • u ∈ nonuniqueOptOCP.safeSet) : augStep nonuniqueOptOCP s u 0 =
      ⟨(2 : ℝ) • u, true, false, gammaPhi nonuniqueOptOCP s.phi⟩ := by
  rw [augStep_def]; have h1 : @decide (nonuniqueOptOCP.dynamics s.x u 0 ∈ nonuniqueOptOCP.safeSet)
      (Classical.propDecidable _) = true :=
    (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hmem
  simp only [hxi, Bool.true_and, h1, Bool.not_true]; rfl

private lemma augStep_nonuniqueOpt_of_notMem {s : AugState 1} (hxi : s.xi = true) {u : R1}
    (hnmem : (2 : ℝ) • u ∉ nonuniqueOptOCP.safeSet) : augStep nonuniqueOptOCP s u 0 =
      ⟨(2 : ℝ) • u, false, true, gammaPhi nonuniqueOptOCP s.phi⟩ := by
  rw [augStep_def]; have h1 : @decide (nonuniqueOptOCP.dynamics s.x u 0 ∈ nonuniqueOptOCP.safeSet)
      (Classical.propDecidable _) = false :=
    (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hnmem
  simp only [hxi, Bool.true_and, h1, Bool.not_false]; rfl

private lemma nonuniqueOptBadPolicyMap_isMinOn (s : AugState 1) :
    IsMinOn (fun u ↦ s.phi.1 * nonuniqueOptOCP.stageCost s.x u +
      (1 : ℝ) * (if s.psi then 1 else 0) +
      ∫ d, dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s u d) 1
        ∂(nonuniqueOptOCP.distLaw : Measure _))
      nonuniqueOptOCP.inputSet (nonuniqueOptBadPolicyMap s) := by
  intro u hu
  have hint_eq : ∀ v : R1, (∫ d, dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s v d) 1
      ∂(nonuniqueOptOCP.distLaw : Measure _)) =
      dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s v 0) 1 := fun v ↦ by
    change ∫ d, dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s v d) 1 ∂Measure.dirac 0 = _
    exact integral_dirac _ _
  change (s.phi.1 * nonuniqueOptOCP.stageCost s.x (nonuniqueOptBadPolicyMap s) +
      (1 : ℝ) * (if s.psi then 1 else 0) + ∫ d, dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s
      (nonuniqueOptBadPolicyMap s) d) 1 ∂(nonuniqueOptOCP.distLaw : Measure _)) ≤
    s.phi.1 * nonuniqueOptOCP.stageCost s.x u + (1 : ℝ) * (if s.psi then 1 else 0) +
      ∫ d, dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s u d) 1
        ∂(nonuniqueOptOCP.distLaw : Measure _)
  rw [hint_eq (nonuniqueOptBadPolicyMap s), hint_eq u]
  cases hxi : s.xi with
  | false =>
    have hstep_v : ∀ v, dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s v 0) 1 = 0 := fun v ↦ by
      rw [dpValue_eq_perfValue_add_mul nonuniqueOptOCP (by simp [augStep_xi, hxi]) zero_le_one,
        show (augStep nonuniqueOptOCP s v 0).psi = false by simp [augStep_psi, hxi],
        perfValue_nonuniqueOptOCP]; simp
    rw [show nonuniqueOptBadPolicyMap s = uUnsafe by simp [nonuniqueOptBadPolicyMap, hxi],
      hstep_v uUnsafe, hstep_v u, stageCost_uUnsafe, mul_zero, zero_add, add_zero, add_zero]
    nlinarith [s.phi.2.1, IsDiscountedRiskOCP.stageCost_nonneg (ocp := nonuniqueOptOCP) s.x u]
  | true =>
    have hval_unsafe : s.phi.1 * nonuniqueOptOCP.stageCost s.x uUnsafe +
        (1 : ℝ) * (if s.psi then 1 else 0) + dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s
        uUnsafe 0) 1 = (if s.psi then (1 : ℝ) else 0) + 1 := by
      rw [augStep_nonuniqueOpt_of_notMem hxi two_smul_uUnsafe_notMem, dpValue_eq_perfValue_add_mul
        nonuniqueOptOCP rfl zero_le_one, perfValue_nonuniqueOptOCP, stageCost_uUnsafe]; simp
    have hval_safeHalf : s.phi.1 * nonuniqueOptOCP.stageCost s.x uSafeHalf +
        (1 : ℝ) * (if s.psi then 1 else 0) + dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s
        uSafeHalf 0) 1 = s.phi.1 + (if s.psi then (1 : ℝ) else 0) := by
      rw [augStep_nonuniqueOpt_of_mem hxi two_smul_uSafeHalf_mem,
        dpValue_nonuniqueOptOCP_true_false, gammaPhi_coe, stageCost_uSafeHalf,
        show nonuniqueOptOCP.gamma = 1 / 2 from rfl]; ring
    have hlb_u : min (s.phi.1 + (if s.psi then (1 : ℝ) else 0)) ((if s.psi then (1 : ℝ) else 0) + 1)
        ≤ s.phi.1 * nonuniqueOptOCP.stageCost s.x u + (1 : ℝ) * (if s.psi then 1 else 0) +
          dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s u 0) 1 := by
      by_cases hu_safe : |u 0| ≤ 1 / 2
      · rw [augStep_nonuniqueOpt_of_mem hxi ((nonuniqueOpt_two_smul_mem_iff u).mpr hu_safe),
          dpValue_nonuniqueOptOCP_true_false, gammaPhi_coe,
          show nonuniqueOptOCP.gamma = 1 / 2 from rfl]
        have hsc : 1 / 2 ≤ nonuniqueOptOCP.stageCost s.x u :=
          le_max_of_le_right (by dsimp only [nonuniqueOptOCP, mkDiracZeroOCP]; linarith)
        exact (min_le_left _ _).trans (by nlinarith [s.phi.2.1])
      · push Not at hu_safe
        rw [augStep_nonuniqueOpt_of_notMem hxi (mt (nonuniqueOpt_two_smul_mem_iff u).mp (by
          linarith)), dpValue_eq_perfValue_add_mul nonuniqueOptOCP rfl zero_le_one,
          perfValue_nonuniqueOptOCP]
        dsimp only; refine (min_le_right _ _).trans ?_; simp only [↓reduceIte, mul_one, zero_add]
        linarith [mul_nonneg s.phi.2.1 (IsDiscountedRiskOCP.stageCost_nonneg (ocp :=
          nonuniqueOptOCP) s.x u)]
    by_cases hphi1 : s.phi.1 = 1
    · rw [show nonuniqueOptBadPolicyMap s = uUnsafe by simp [nonuniqueOptBadPolicyMap, hphi1],
        hval_unsafe]
      linarith [min_eq_right (by linarith :
        (if s.psi then (1 : ℝ) else 0) + 1 ≤ s.phi.1 + (if s.psi then (1 : ℝ) else 0))]
    · rw [show nonuniqueOptBadPolicyMap s = uSafeHalf by
          simp [nonuniqueOptBadPolicyMap, hphi1, hxi], hval_safeHalf]
      linarith [min_eq_left (by linarith [s.phi.2.2] :
        s.phi.1 + (if s.psi then (1 : ℝ) else 0) ≤ (if s.psi then (1 : ℝ) else 0) + 1)]

/-- Counterexample witness for Proposition 4 (`root.tex:476–479`). -/
theorem prop4_counterexample_nonunique_opt :
    let s₀ : AugState 1 := ⟨0, true, false, ⟨1, zero_le_one, le_rfl⟩⟩
    let alpha : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let lamSeq : ℕ → ℝ := dualAscentLamSeq nonuniqueOptOCP s₀ alpha
    let piSeq : ℕ → AugPolicy 1 1 nonuniqueOptOCP.inputSet :=
      dualAscentPiSeq nonuniqueOptOCP s₀ alpha
    s₀ ∈ augFeasibleSet nonuniqueOptOCP ∧
    IsRobbinsMonroSteps alpha ∧
    DualAscentStep nonuniqueOptOCP s₀ alpha lamSeq piSeq ∧
    Tendsto lamSeq atTop (nhds 1) ∧
    IsMaxOn (dualFn nonuniqueOptOCP s₀) (Set.Ici 0) 1 ∧
    (∀ s : AugState 1, IsMinOn (fun u ↦ s.phi.1 * nonuniqueOptOCP.stageCost s.x u +
      (1 : ℝ) * (if s.psi then 1 else 0) +
      ∫ d, dpValue nonuniqueOptOCP (augStep nonuniqueOptOCP s u d) 1
        ∂(nonuniqueOptOCP.distLaw : Measure _))
      nonuniqueOptOCP.inputSet (nonuniqueOptBadPolicyMap s)) ∧
    lagrangian nonuniqueOptOCP s₀ nonuniqueOptBadPolicy 1 = dualFn nonuniqueOptOCP s₀ 1 ∧
    augRisk nonuniqueOptOCP s₀ nonuniqueOptBadPolicy = 1 ∧
    nonuniqueOptBadPolicy ∉ augFeasiblePolicies nonuniqueOptOCP s₀ := by
  intro s₀ alpha lamSeq piSeq
  have hfeas : s₀ ∈ augFeasibleSet nonuniqueOptOCP := (mem_augFeasibleSet_iff _ _).mpr
    ⟨constPi uSafeHalf uSafeHalf_mem_inputSet, by
      rw [mem_augFeasiblePolicies_iff, augRisk_const_uSafeHalf]; norm_num [nonuniqueOptOCP,
        mkDiracZeroOCP]⟩
  have hrm : IsRobbinsMonroSteps alpha :=
    ⟨fun k ↦ by positivity, Real.tendsto_sum_range_one_div_nat_succ_atTop,
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
        fun k ↦ by dsimp only [alpha]; push_cast; rw [one_div_pow]⟩
  have hstep : DualAscentStep nonuniqueOptOCP s₀ alpha lamSeq piSeq :=
    dualAscent_isStep nonuniqueOptOCP s₀ alpha
  have hmax : IsMaxOn (dualFn nonuniqueOptOCP s₀) (Set.Ici 0) 1 := fun lam hlam ↦ by
    change dualFn nonuniqueOptOCP s₀ lam ≤ dualFn nonuniqueOptOCP s₀ 1; dsimp only [s₀]
    rw [dualFn_nonuniqueOptOCP zero_le_one, dualFn_nonuniqueOptOCP hlam]
    simp only [sub_self, abs_zero, zero_div, sub_zero]; linarith [abs_nonneg (lam - 1)]
  have hlam_lim : Tendsto lamSeq atTop (nhds 1) := by
    have hdual_lim := tendsto_dualAscent_dualFn nonuniqueOptOCP hstep hrm zero_le_one hmax
    have hzero : Tendsto (fun k ↦ |lamSeq k - 1|) atTop (nhds 0) := by
      rw [show (fun k ↦ |lamSeq k - 1|) =
        fun k ↦ 2 * (1 / 2 - dualFn nonuniqueOptOCP s₀ (lamSeq k)) from
        funext fun k ↦ (by dsimp only [s₀]; rw [dualFn_nonuniqueOptOCP (hstep.nonneg k)]; ring)]
      have hsub : Tendsto (fun k ↦ 2 * (1 / 2 - dualFn nonuniqueOptOCP s₀ (lamSeq k)))
          atTop (nhds (2 * (1 / 2 - dualFn nonuniqueOptOCP s₀ 1))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hdual_lim)
      rw [show dualFn nonuniqueOptOCP s₀ 1 = 1 / 2 from by
        dsimp only [s₀]; rw [dualFn_nonuniqueOptOCP zero_le_one]; simp] at hsub
      convert hsub using 2; norm_num
    rw [tendsto_iff_norm_sub_tendsto_zero]; simpa only [Real.norm_eq_abs] using hzero
  have hbad_ae_all := augTrajLaw_ae_det_input nonuniqueOptOCP s₀ nonuniqueOptBadPolicyMap
    measurable_nonuniqueOptBadPolicyMap nonuniqueOptBadPolicy (fun t h ↦
      AugPolicy.ofStationaryMarkov_kernel_apply nonuniqueOptBadPolicyMap
        measurable_nonuniqueOptBadPolicyMap nonuniqueOptBadPolicyMap_mem t h)
  have hbad_ae_u : ∀ᵐ ω ∂(augTrajLaw nonuniqueOptOCP s₀ nonuniqueOptBadPolicy).toMeasure,
      ∀ t : ℕ, (ω t).2 = uUnsafe := by
    filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff, hbad_ae_all,
      augTrajLaw_ae_next_x_dirac_zero nonuniqueOptOCP rfl s₀ nonuniqueOptBadPolicy]
      with ω h0 hstep_ω hdet hx
    have hu0 : (ω 0).2 = uUnsafe := by rw [hdet 0, h0]; simp [nonuniqueOptBadPolicyMap, s₀]
    have hxi_succ :=
      augTraj_xi_false_succ hstep_ω (by rw [hx 0, hu0]; exact two_smul_uUnsafe_notMem)
    intro t; cases t with | zero => exact hu0 | succ k =>
      rw [hdet (k + 1)]; simp [nonuniqueOptBadPolicyMap, hxi_succ k]
  have hbad_cost : augCost nonuniqueOptOCP s₀ nonuniqueOptBadPolicy = 0 :=
    augCost_eq_zero_of_ae_stageCost_zero nonuniqueOptOCP s₀ nonuniqueOptBadPolicy
      (by filter_upwards [hbad_ae_u] with ω hu t; rw [hu t, stageCost_uUnsafe])
  have hbad_risk : augRisk nonuniqueOptOCP s₀ nonuniqueOptBadPolicy = 1 :=
    augRisk_eq_one_of_step1_unsafe nonuniqueOptOCP rfl rfl nonuniqueOptBadPolicy (by
      filter_upwards [hbad_ae_u, augTrajLaw_ae_next_x_dirac_zero nonuniqueOptOCP rfl s₀
        nonuniqueOptBadPolicy] with ω hu hx; rw [hx 0, hu 0]; exact two_smul_uUnsafe_notMem)
  refine ⟨hfeas, hrm, hstep, hlam_lim, hmax, nonuniqueOptBadPolicyMap_isMinOn, ?_, hbad_risk, ?_⟩
  · rw [lagrangian_eq_augCost_add_mul_sub, hbad_cost, hbad_risk]; dsimp only [s₀]
    rw [dualFn_nonuniqueOptOCP zero_le_one]; dsimp only [nonuniqueOptOCP, mkDiracZeroOCP]; norm_num
  · rw [mem_augFeasiblePolicies_iff, hbad_risk]; norm_num [nonuniqueOptOCP, mkDiracZeroOCP]

/-- Formal disproof of Proposition 4 (`\label{prop:feasibility}`, `root.tex:476–479`). -/
theorem prop4_disproof :
    ¬ (∀ (ocp : ChanceConstrainedOCP 1 1 1) [IsDiscountedRiskOCP ocp]
      [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
      (s₀ : AugState 1) (alpha lamSeq : ℕ → ℝ)
      (piSeq : ℕ → AugPolicy 1 1 ocp.inputSet)
      (lamStar : ℝ) (μStar : AugState 1 → EuclideanSpace ℝ (Fin 1))
      (hμStar_meas : Measurable μStar)
      (hμStar_mem : ∀ s, μStar s ∈ ocp.inputSet),
      s₀ ∈ augFeasibleSet ocp →
      IsRobbinsMonroSteps alpha →
      DualAscentStep ocp s₀ alpha lamSeq piSeq →
      0 ≤ lamStar →
      Tendsto lamSeq atTop (nhds lamStar) →
      IsMaxOn (dualFn ocp s₀) (Set.Ici 0) lamStar →
      (∀ s : AugState 1, IsMinOn (fun u ↦ s.phi.1 * ocp.stageCost s.x u +
        lamStar * (if s.psi then 1 else 0) +
        ∫ d, dpValue ocp (augStep ocp s u d) lamStar ∂(ocp.distLaw : Measure _))
        ocp.inputSet (μStar s)) →
      AugPolicy.ofStationaryMarkov μStar hμStar_meas hμStar_mem ∈
        augFeasiblePolicies ocp s₀) := by
  intro H; obtain ⟨hfeas, hrm, hstep, hlam_lim, hmax, hmin, _, _, hinfeas⟩ :=
    prop4_counterexample_nonunique_opt
  let s₀ := sOne 0; let alpha : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  exact hinfeas (H nonuniqueOptOCP s₀ alpha (dualAscentLamSeq nonuniqueOptOCP s₀ alpha)
    (dualAscentPiSeq nonuniqueOptOCP s₀ alpha) 1 nonuniqueOptBadPolicyMap
    measurable_nonuniqueOptBadPolicyMap nonuniqueOptBadPolicyMap_mem
    hfeas hrm hstep zero_le_one hlam_lim hmax hmin)

end Prop4Refutation

/-! ### 3. Proposition 5 Refutation (`\label{prop:cont_value}`) -/

section Prop5Refutation

private lemma doublingOCP_mem_safeSet_three_quarters (m : ℕ) :
    (2 : ℝ) • optU ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) ∈ doublingOCP.safeSet := by
  refine (doublingOCP_two_smul_mem_iff _).mpr ?_
  rw [norm_euclidean_fin1, PiLp.toLp_apply, abs_of_pos (by positivity), pow_succ']
  nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := m)]

private lemma doublingOCP_two_smul_three_quarters (m : ℕ) :
    (2 : ℝ) • optU ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) =
      optU ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ m) := by
  ext _; simp [pow_succ']; ring

private lemma dpIter_doublingOCP_three_quarters_zero (k : ℕ) (φ : Set.Icc (0 : ℝ) 1) :
    dpIter doublingOCP k ⟨optU ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k), true, false, φ⟩ 1 = 0 := by
  induction k generalizing φ with
  | zero => simp [dpIter_zero]
  | succ m ih =>
    rw [dpIter_doublingOCP_succ, augStep_doublingOCP_of_mem
      (doublingOCP_mem_safeSet_three_quarters m), doublingOCP_two_smul_three_quarters m]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    exact ih (gammaPhi doublingOCP φ)

private lemma dpIter_doublingOCP_three_quarters_one (k : ℕ) (φ : Set.Icc (0 : ℝ) 1) :
    dpIter doublingOCP (k + 2) ⟨optU ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k), true, false, φ⟩ 1 = 1 := by
  induction k generalizing φ with
  | zero =>
    have hnmem : (2 : ℝ) • optU ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ 0) ∉ doublingOCP.safeSet :=
      mt (doublingOCP_two_smul_mem_iff _).mp (by
        rw [norm_euclidean_fin1, PiLp.toLp_apply, abs_of_pos (by positivity)]; norm_num)
    rw [dpIter_doublingOCP_succ 1, augStep_doublingOCP_of_notMem hnmem, dpIter_doublingOCP_succ 0,
      dpIter_zero]; simp
  | succ m ih =>
    rw [dpIter_doublingOCP_succ, augStep_doublingOCP_of_mem
      (doublingOCP_mem_safeSet_three_quarters m), doublingOCP_two_smul_three_quarters m]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    exact ih (gammaPhi doublingOCP φ)

/-- Counterexample witness for Proposition 5 (`root.tex:532–534`). -/
theorem prop5_counterexample_nonuniform_tail :
    let barX : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ < 1 ∧ ∀ k : ℕ, ‖x‖ ≠ (1 / 2 : ℝ) ^ k}
    BoundaryZeroMeasure doublingOCP barX ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ barX ∧
    dpValue doublingOCP ⟨0, true, false, ⟨1, zero_le_one, le_rfl⟩⟩ 1 = 0 ∧
    (∀ h : ℕ, 1 ≤ h →
      let xh : EuclideanSpace ℝ (Fin 1) :=
        WithLp.toLp 2 fun _ : Fin 1 ↦ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ h
      let sh : AugState 1 := ⟨xh, true, false, ⟨1, zero_le_one, le_rfl⟩⟩
      xh ∈ barX ∧ dpIter doublingOCP h sh 1 = 0 ∧ dpValue doublingOCP sh 1 = 1 ∧
      1 ≤ sSup ((fun p : AugState 1 × ℝ ↦ |dpValue doublingOCP p.1 p.2 -
        dpIter doublingOCP h p.1 p.2|) '' (barAugStateSet barX ×ˢ Set.Icc (0 : ℝ) 1))) := by
  intro barX
  have hbm : BoundaryZeroMeasure doublingOCP barX := by
    refine ⟨fun x hx ↦ ?_, fun x hx u _ ↦ ?_⟩
    · dsimp only [doublingOCP, mkDiracZeroOCP]; rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.1.le
    · change (Measure.dirac (0 : R1))
        {d | doublingOCP.dynamics x u d ∈ frontier (Metric.closedBall 0 1)} = 0
      rw [Measure.dirac_apply]; refine Set.indicator_of_notMem (fun hmem ↦ ?_) 1
      simp only [mem_ofPred_eq, doublingOCP, mkDiracZeroOCP,
        frontier_closedBall (0 : R1) one_ne_zero, Metric.mem_sphere, dist_zero_right,
        norm_two_smul_fin1] at hmem
      have hne1 := hx.2 1; simp only [pow_one] at hne1
      rw [norm_euclidean_fin1] at hne1; exact hne1 (by linarith)
  have h0_bar : (0 : R1) ∈ barX :=
    ⟨by rw [norm_zero]; exact zero_lt_one,
      fun k ↦ by rw [norm_zero]; exact ne_of_lt (by positivity)⟩
  let π0 := constPi (0 : R1) (Metric.mem_closedBall_self zero_le_one)
  have hcost0 : ∀ s : AugState 1, augCost doublingOCP s π0 = 0 := fun s ↦
    augCost_eq_zero_of_ae_stageCost_zero doublingOCP s π0 (ae_of_all _ fun _ _ ↦ rfl)
  have hJ0 : dpValue doublingOCP (sOne 0) 1 = 0 := by
    have hrisk0 : augRisk doublingOCP (sOne 0) π0 = 0 := by
      refine augRisk_eq_zero_of_ae_safe doublingOCP rfl π0 ?_
      have hx0 : ∀ᵐ ω ∂(augTrajLaw doublingOCP (sOne 0) π0).toMeasure, ∀ t : ℕ, (ω t).1.x = 0 := by
        rw [ae_all_iff]; intro t; induction t with
        | zero => filter_upwards [augTrajLaw_ae_first_state] with ω h0; rw [h0]
        | succ k ih =>
          filter_upwards [ih, augTrajLaw_ae_next_x_dirac_zero doublingOCP rfl _ π0] with
            ω hxk hx
          rw [hx k]; simp [doublingOCP, mkDiracZeroOCP, hxk]
      filter_upwards [hx0] with ω hω t
      rw [hω (t + 1)]; exact Metric.mem_closedBall_self zero_le_one
    have hle := dpValue_le_augCost_add_mul_augRisk doublingOCP (sOne 0) zero_le_one π0
    rw [hcost0, hrisk0, mul_zero, add_zero] at hle
    exact le_antisymm hle (le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_dpIter_dpValue doublingOCP (sOne 0) zero_le_one)
      (Eventually.of_forall fun k ↦ dpIter_nonneg doublingOCP k _ zero_le_one))
  refine ⟨hbm, h0_bar, hJ0, fun h hh ↦ ?_⟩; intro xh sh
  have hxh_norm : ‖xh‖ = (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ h := by
    rw [norm_euclidean_fin1, PiLp.toLp_apply, abs_of_pos (by positivity)]
  have hxh_bar : xh ∈ barX := by
    have hp : (1 / 2 : ℝ) ^ h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨by rw [hxh_norm]; linarith, fun k ↦ ?_⟩
    rw [hxh_norm]; intro heq
    have hpow_ne : ∀ a b : ℕ, 3 * 2 ^ b ≠ 4 * 2 ^ a := fun a b ↦ by
      induction b generalizing a with
      | zero => simp; omega
      | succ b ih => cases a with
        | zero => simp; omega
        | succ a => simp only [pow_succ']; intro hmul; exact ih a (by omega)
    have h1 : (3 : ℝ) / (4 * (2 : ℝ) ^ h) = 1 / (2 : ℝ) ^ k := by
      have hdiv : (1 / 2 : ℝ) ^ h = 1 / (2 : ℝ) ^ h := one_div_pow 2 h
      have hdivk : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := one_div_pow 2 k
      rw [hdiv, hdivk] at heq; rw [← heq]; ring
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul] at h1
    exact hpow_ne h k (by exact_mod_cast h1)
  have hJh0 : dpIter doublingOCP h sh 1 = 0 := dpIter_doublingOCP_three_quarters_zero h _
  have hJ1 : dpValue doublingOCP sh 1 = 1 := by
    have hge1 : 1 ≤ dpValue doublingOCP sh 1 :=
      (dpIter_doublingOCP_three_quarters_one h ⟨1, zero_le_one, le_rfl⟩).symm.trans_le
        (dpIter_le_dpValue doublingOCP (h + 2) sh zero_le_one)
    have hle1 : dpValue doublingOCP sh 1 ≤ 1 := by
      have hle := dpValue_le_augCost_add_mul_augRisk doublingOCP sh zero_le_one π0
      rw [hcost0 sh] at hle
      linarith [augRisk_le_one_of_not_both doublingOCP (s₀ := sh) π0 (by simp)]
    exact le_antisymm hle1 hge1
  have hbdd : BddAbove ((fun p : AugState 1 × ℝ ↦ |dpValue doublingOCP p.1 p.2 -
      dpIter doublingOCP h p.1 p.2|) '' (barAugStateSet barX ×ˢ Set.Icc (0 : ℝ) 1)) := by
    refine ⟨2, ?_⟩; rintro _ ⟨⟨s, lam⟩, ⟨_, hlam⟩, rfl⟩; dsimp only
    have h1 := dpIter_le_dpValue doublingOCP h s hlam.1
    have h2 := dpIter_nonneg doublingOCP h s hlam.1
    have h3 : dpValue doublingOCP s lam ≤ 2 := by
      have hle := dpValue_le_augCost_add_mul_augRisk doublingOCP s hlam.1 π0
      rw [hcost0 s] at hle; nlinarith [hlam.1, hlam.2, augRisk_le_two doublingOCP s π0]
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  have hle_tau := le_csSup hbdd ⟨(sh, (1 : ℝ)),
    ⟨(mem_barAugStateSet_iff barX sh).mpr hxh_bar, Set.right_mem_Icc.mpr zero_le_one⟩, rfl⟩
  dsimp only at hle_tau; rw [hJ1, hJh0, sub_zero, abs_of_pos zero_lt_one] at hle_tau
  exact ⟨hxh_bar, hJh0, hJ1, hle_tau⟩

/-- Formal disproof of Proposition 5 (`\label{prop:cont_value}`, `root.tex:532–534`). -/
theorem prop5_disproof :
    ¬ (∀ (ocp : ChanceConstrainedOCP 1 1 1) [IsDiscountedRiskOCP ocp]
      [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
      (barX : Set (EuclideanSpace ℝ (Fin 1))) [BoundaryZeroMeasure ocp barX]
      (lamMax : ℝ), 0 ≤ lamMax →
      ContinuousOn (fun p : AugState 1 × ℝ ↦ dpValue ocp p.1 p.2)
        (barAugStateSet barX ×ˢ Set.Icc (0 : ℝ) lamMax)) := by
  intro H; obtain ⟨hbm, h0_bar, hJ0, h_spec⟩ := prop5_counterexample_nonuniform_tail
  let barX : Set R1 := {x : R1 | ‖x‖ < 1 ∧ ∀ k : ℕ, ‖x‖ ≠ (1 / 2 : ℝ) ^ k}
  exact not_continuousOn_of_seq_jump (Set.right_mem_Icc.mpr zero_le_one)
    (@H doublingOCP _ _ _ barX hbm 1 zero_le_one) h0_bar
    (tendsto_scaled_half_pow (3 / 4) (by norm_num) (by norm_num) 1)
    (fun k ↦ (h_spec (k + 1) (by omega)).1) hJ0 (fun k ↦ (h_spec (k + 1) (by omega)).2.2.1)

end Prop5Refutation

end Papers.arxiv_2608_01151
