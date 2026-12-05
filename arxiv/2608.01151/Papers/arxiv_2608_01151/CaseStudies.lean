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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import «Papers».arxiv_2608_01151.Equivalence

/-!
# Concrete Case Studies, Class Instantiations, and Non-Vacuity Witnesses

Formalization of the illustrative and numerical case studies in Sections 5.3 and 6 of Cordiano,
He, and De Schutter (`arXiv:2608.01151`), together with a simultaneous non-vacuity witness for
all standing hypotheses:

- **Section 5.3 2D deterministic-stochastic system (`root.tex:653–658`)**: `twoDimDetStochOCP`
  with $x_{t+1}^{(1)} = x_t^{(1)} + x_t^{(2)}$, $x_{t+1}^{(2)} = u_t + d_t$, continuous
  disturbance law admitting a density on $[-1/2, 1/2]$, $\mathcal{X} = [-2, 2]^2$, and
  $\bar{\mathcal{X}} = \{x \in \mathcal{X} \mid x_1 + x_2 \in (-2, 2)\}$, instantiating
  `IsDiscountedRiskOCP`, `IsContinuousOCP`, `IsBoundedStageCost`, and `BoundaryZeroMeasure`.
- **Section 6 Dubins unicycle case study (`\eqref{eq:dubin}`, `root.tex:768–818`)**:
  `dubinsUnicycleOCP` with polytopic safe-set union $\mathcal{X} = \mathcal{P}_1 \cup
  \mathcal{P}_2 \cup \mathcal{P}_3$, truncated Gaussian noise on $[-0.3, 0.3]^2$, constructive
  invariant-disk controller proving feasibility (`IsContinuousOCP`), `BoundaryZeroMeasure` on
  $\mathrm{int}(\mathcal{X})$, and empirical Monte Carlo cost/violation functionals
  $L_{\mathrm{cl}}$ and $R_{\mathrm{cl}}$.
- **Non-vacuity (`standing_hypotheses_nonvacuous`)**: simultaneous witness on `twoDimDetStochOCP`
  and `dubinsUnicycleOCP` showing joint satisfiability of all standing OCP assumptions,
  nonempty interior/feasible sets, positive stage-cost bounds, non-Dirac disturbance laws, and
  explicit Robbins–Monro step sizes.

## Main declarations

- `twoDimDetStochOCP`, `twoDimBarX`: Section 5.3 2D example and `BoundaryZeroMeasure` instance.
- `dubinsPolytope1`, `dubinsPolytope2`, `dubinsPolytope3`, `dubinsSafeSet`, `dubinsObstacle`,
  `dubinsSafeSet_eq_sdiff`, `dubinsUnicycleOCP`, `dubinsOriginHomingMap`,
  `empiricalClosedLoopCost`, `empiricalClosedLoopRisk`: Section 6 unicycle system, polytope
  decomposition, and Monte Carlo metrics.
- `standing_hypotheses_nonvacuous`: unconditional non-vacuity witness for all standing assumptions.

## Source correspondence

`root.tex`: `\label{sec:practical_implementation}` (lines 653–658),
`\label{sec:experiment}`, `\eqref{eq:dubin}`, lines 768–818.
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_01151

section Helpers

private noncomputable def zeroInputPolicy {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin 1))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U) : OrigPolicy n 1 U :=
  OrigPolicy.deterministic (fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ ↦ h0)

private lemma augTrajLaw_ae_det_input {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (s₀ : AugState n)
    (κ : AugState n → EuclideanSpace ℝ (Fin m)) (hκ : Measurable κ)
    (π : AugPolicy n m ocp.inputSet)
    (hker : ∀ t (h : AugHist n m t), π.kernel t h = Measure.dirac (κ h.2)) :
    ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, ∀ t : ℕ, (ω t).2 = κ (ω t).1 := by
  let D : Set (AugState n × EuclideanSpace ℝ (Fin m)) := {p | p.2 = κ p.1}
  have hDc : MeasurableSet Dᶜ :=
    (isClosed_diagonal.measurableSet.preimage
      (measurable_snd.prodMk (hκ.comp measurable_fst))).compl
  rw [ae_all_iff]; intro t; cases t with
  | zero =>
    refine ae_iff.mpr ?_
    have hpre : {ω : AugTraj n m | (ω 0).2 ≠ κ (ω 0).1} =
        (fun ω : AugTraj n m ↦ ω 0) ⁻¹' Dᶜ := rfl
    change (augTrajLaw ocp s₀ π).toMeasure {ω : AugTraj n m | (ω 0).2 ≠ κ (ω 0).1} = 0
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hDc, augTrajLaw_map_zero,
      augInitMeasure_def, Measure.prod_apply hDc,
      lintegral_dirac' _ (measurable_measure_prodMk_left hDc),
      hker 0 (Fin.elim0, s₀), Measure.dirac_apply' _ (measurable_prodMk_left hDc)]
    exact Set.indicator_of_notMem (by simp [D]) 1
  | succ k =>
    refine ae_iff.mpr ?_
    have hm : Measurable (fun ω : AugTraj n m ↦ (frestrictLe k ω, ω (k + 1))) :=
      (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
    let T : Set ((Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m)) ×
        (AugState n × EuclideanSpace ℝ (Fin m))) := Set.univ ×ˢ Dᶜ
    have hT : MeasurableSet T := MeasurableSet.univ.prod hDc
    have hpre : {ω : AugTraj n m | (ω (k + 1)).2 ≠ κ (ω (k + 1)).1} =
        (fun ω ↦ (frestrictLe k ω, ω (k + 1))) ⁻¹' T := by ext; simp [T, D]
    change (augTrajLaw ocp s₀ π).toMeasure {ω : AugTraj n m | (ω (k + 1)).2 ≠ κ (ω (k + 1)).1} = 0
    rw [hpre, ← Measure.map_apply hm hT, augTrajLaw_map_frestrictLe_succ k,
      Measure.compProd_apply hT]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hT)).mpr ?_
    filter_upwards with ωPre
    rw [← lintegral_indicator_one (measurable_prodMk_left hT),
      lintegral_augStepKernel ocp π k ωPre (measurable_one.indicator (measurable_prodMk_left hT))]
    let step_d : EuclideanSpace ℝ (Fin q) → AugState n := fun d ↦
      augStep ocp (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
        (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d
    have hinner : ∀ d, ∫⁻ u', (Prod.mk ωPre ⁻¹' T).indicator
        (1 : AugState n × EuclideanSpace ℝ (Fin m) → ℝ≥0∞) (step_d d, u')
        ∂(π.kernel (k + 1) (augHistOfPrefix k ωPre (step_d d))) = 0 := by
      intro d
      have hm_u : Measurable (fun u' : EuclideanSpace ℝ (Fin m) ↦
          (Prod.mk ωPre ⁻¹' T).indicator
            (1 : AugState n × EuclideanSpace ℝ (Fin m) → ℝ≥0∞) (step_d d, u')) :=
        (measurable_one.indicator (measurable_prodMk_left hT)).comp measurable_prodMk_left
      have h2 : (augHistOfPrefix k ωPre (step_d d)).2 = step_d d := by rw [augHistOfPrefix_def]
      rw [hker (k + 1) (augHistOfPrefix k ωPre (step_d d)), h2,
        lintegral_dirac' (κ (step_d d)) hm_u]
      exact Set.indicator_of_notMem (by simp [T, D]) 1
    dsimp only [step_d] at hinner; simp_rw [hinner, lintegral_zero]; rfl

private lemma augTrajLaw_ae_invariant_of_det {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (s₀ : AugState n)
    (κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hκ : Measurable κ)
    (π : AugPolicy n m ocp.inputSet)
    (hker : ∀ t (h : AugHist n m t), π.kernel t h = Measure.dirac (κ h.2.x))
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : MeasurableSet S) (hs₀ : s₀.x ∈ S)
    (hstep : ∀ x ∈ S, ∀ d ∈ ocp.distDomain, ocp.dynamics x (κ x) d ∈ S) :
    ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, ∀ t : ℕ, (ω t).1.x ∈ S := by
  let κ' : AugState n → EuclideanSpace ℝ (Fin m) := fun s ↦ κ s.x
  have hκ' : Measurable κ' := hκ.comp (measurable_augState_x n)
  have hdet := augTrajLaw_ae_det_input ocp s₀ κ' hκ' π hker
  have hd_dom : ∀ᵐ d ∂(ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))), d ∈ ocp.distDomain :=
    ae_iff.mpr (IsDiscountedRiskOCP.distLaw_compl_distDomain (ocp := ocp))
  rw [ae_all_iff]; intro t
  induction t with
  | zero => filter_upwards [augTrajLaw_ae_first_state] with ω h0; rwa [h0]
  | succ k ih =>
    let μ := (augTrajLaw ocp s₀ π).toMeasure
    have hm : Measurable (fun ω : AugTraj n m ↦ (frestrictLe k ω, ω (k + 1))) :=
      (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
    let T : Set ((Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m)) ×
        (AugState n × EuclideanSpace ℝ (Fin m))) := {q | q.2.1.x ∉ S}
    have hT : MeasurableSet T :=
      hS.compl.preimage ((measurable_augState_x n).comp (measurable_fst.comp measurable_snd))
    have hpre : {ω : AugTraj n m | (ω (k + 1)).1.x ∉ S} =
        (fun ω ↦ (frestrictLe k ω, ω (k + 1))) ⁻¹' T := rfl
    refine ae_iff.mpr ?_
    change μ {ω : AugTraj n m | (ω (k + 1)).1.x ∉ S} = 0
    rw [hpre, ← Measure.map_apply hm hT, augTrajLaw_map_frestrictLe_succ k,
      Measure.compProd_apply hT]
    have hm_S : MeasurableSet {ωPre : Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m) |
        (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x ∈ S} :=
      hS.preimage ((measurable_augState_x n).comp (measurable_fst.comp (measurable_pi_apply _)))
    have hae_S : ∀ᵐ ωPre ∂(μ.map (frestrictLe k)),
        (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x ∈ S :=
      (ae_map_iff (measurable_frestrictLe k).aemeasurable hm_S).mpr ih
    have hm_u : MeasurableSet {ωPre : Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m) |
        (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 = κ (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x} :=
      isClosed_diagonal.measurableSet.preimage
        ((measurable_snd.comp (measurable_pi_apply _)).prodMk
          (hκ'.comp (measurable_fst.comp (measurable_pi_apply _))))
    have hae_u' : ∀ᵐ ω ∂μ, (ω k).2 = κ (ω k).1.x := by
      filter_upwards [hdet] with ω hω; exact hω k
    have hae_u : ∀ᵐ ωPre ∂(μ.map (frestrictLe k)),
        (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 = κ (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1.x :=
      (ae_map_iff (measurable_frestrictLe k).aemeasurable hm_u).mpr hae_u'
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hT)).mpr ?_
    filter_upwards [hae_S, hae_u] with ωPre hSx hku
    rw [← lintegral_indicator_one (measurable_prodMk_left hT),
      lintegral_augStepKernel ocp π k ωPre (measurable_one.indicator (measurable_prodMk_left hT))]
    let step_d : EuclideanSpace ℝ (Fin q) → AugState n := fun d ↦
      augStep ocp (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
        (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · have hm_d : Measurable step_d := (measurable_augStep ocp).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      let ind : AugState n × EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
        (Prod.mk ωPre ⁻¹' T).indicator 1
      have hm_outer : Measurable (fun h : AugHist n m (k + 1) ↦
          ∫⁻ u', ind (h.2, u') ∂(π.kernel (k + 1) h)) :=
        Measurable.lintegral_kernel_prod_right' ((measurable_one.indicator
          (measurable_prodMk_left hT)).comp ((measurable_snd.comp measurable_fst).prodMk
            measurable_snd))
      have hfun : (fun d ↦ ∫⁻ u', ind (step_d d, u')
            ∂(π.kernel (k + 1) (augHistOfPrefix k ωPre (step_d d)))) =
          (fun h ↦ ∫⁻ u', ind (h.2, u') ∂(π.kernel (k + 1) h)) ∘
            (fun d ↦ augHistOfPrefix k ωPre (step_d d)) := by ext d; simp [augHistOfPrefix_def]
      exact hfun ▸ (hm_outer.comp ((measurable_augHistOfPrefix k).comp
        ((measurable_const (a := ωPre)).prodMk hm_d))).aemeasurable
    · filter_upwards [hd_dom] with d hd
      have hzero : ∀ u', (Prod.mk ωPre ⁻¹' T).indicator
          (1 : AugState n × EuclideanSpace ℝ (Fin m) → ℝ≥0∞) (step_d d, u') = 0 := fun u' ↦
        Set.indicator_of_notMem (by
          simp only [T, mem_preimage, mem_ofPred_eq, step_d, augStep_x, hku, not_not]
          exact hstep _ hSx d hd) 1
      dsimp only [step_d] at hzero; simp_rw [hzero, lintegral_zero]; rfl

private lemma origRisk_eq_zero_of_ae_safe {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ ocp.safeSet)
    (π : OrigPolicy n m ocp.inputSet)
    (hae_safe : ∀ᵐ ω ∂(augTrajLaw ocp (initAugState ocp x₀)
      (augPolicyOfOrig ocp π)).toMeasure, ∀ t : ℕ, (ω t).1.x ∈ ocp.safeSet) :
    origRisk ocp x₀ π = 0 := by
  rw [← augRisk_augPolicyOfOrig, augRisk_def, augRiskENN_def]
  have hae : (fun ω : AugTraj n m ↦ ∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)) =ᵐ[
      (augTrajLaw ocp (initAugState ocp x₀) (augPolicyOfOrig ocp π)).toMeasure] fun _ ↦ 0 := by
    filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff, hae_safe]
      with ω h0 hstep hsafe
    have hpsi : ∀ t : ℕ, (ω t).1.psi = false := fun t ↦ by
      cases t with
      | zero => rw [h0, initAugState_psi]; simp [hx₀]
      | succ k =>
        rw [Bool.eq_false_iff]; intro ht; exact (((hstep k).2.1).mp ht).2 (hsafe (k + 1))
    simp [hpsi]
  rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.toReal_zero]

private lemma cont_coord (k : ℕ) (i : Fin k) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) :=
  PiLp.continuous_apply (p := 2) (β := fun _ : Fin k ↦ ℝ) i

private lemma isOpen_rect2D (a b c d : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo c d} :=
  (isOpen_Ioo.preimage (cont_coord 2 0)).inter (isOpen_Ioo.preimage (cont_coord 2 1))

private lemma measurableSet_rect2D (a b c d : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} :=
  (measurableSet_Icc.preimage (cont_coord 2 0).measurable).inter
    (measurableSet_Icc.preimage (cont_coord 2 1).measurable)

private lemma measurableSet_interval1D (a b : ℝ) :
    MeasurableSet {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc a b} :=
  measurableSet_Icc.preimage (cont_coord 1 0).measurable

private lemma isCompact_interval1D (a b : ℝ) :
    IsCompact {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc a b} := by
  let e := (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph
  have heq : {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc a b} =
      e ⁻¹' Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc a b) := by
    ext u; simp [e, Pi.le_def, Fin.forall_fin_one]
  rw [heq, e.isCompact_preimage]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isCompact_rect2D (a b c d : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  have heq : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} =
      e ⁻¹' Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then Set.Icc a b else Set.Icc c d) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, e]
    exact ⟨fun h i ↦ by fin_cases i <;> simp [h.1, h.2],
      fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩⟩
  rw [heq, e.isCompact_preimage]
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

end Helpers

/-! ### 1. Section 5.3: Two-Dimensional Deterministic-Stochastic System -/

section TwoDimIllustrativeSystem

private noncomputable def r1OfReal (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ r

private lemma measurable_r1OfReal : Measurable r1OfReal :=
  (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (Measurable.of_eval fun _ ↦ measurable_id)

private noncomputable def truncNormalBase1D : Measure ℝ :=
  (gaussianReal 0 1).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))

private lemma truncNormalBase1D_univ_pos : 0 < truncNormalBase1D Set.univ := by
  rw [truncNormalBase1D, Measure.restrict_apply_univ]
  by_contra hle
  have hzero : gaussianReal 0 1 (Set.Icc (-1 / 2 : ℝ) (1 / 2)) = 0 :=
    le_antisymm (not_lt.mp hle) zero_le
  have hvol : volume (Set.Icc (-1 / 2 : ℝ) (1 / 2)) = 0 :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero) hzero
  rw [Real.volume_Icc] at hvol; norm_num at hvol

private noncomputable def truncNormalProb1D : ProbabilityMeasure ℝ :=
  ⟨(truncNormalBase1D Set.univ)⁻¹ • truncNormalBase1D, ⟨by
    have hne : truncNormalBase1D Set.univ ≠ ⊤ := by rw [truncNormalBase1D]; exact measure_ne_top _ _
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel truncNormalBase1D_univ_pos.ne' hne]⟩⟩

private lemma truncNormalProb1D_singleton (x : ℝ) : truncNormalProb1D.toMeasure {x} = 0 := by
  change ((truncNormalBase1D Set.univ)⁻¹ • truncNormalBase1D) {x} = 0
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hg0 : gaussianReal 0 1 {x} = 0 :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero) (measure_singleton x)
  have h0 : truncNormalBase1D {x} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hg0) zero_le
  rw [h0, mul_zero]

/-- Truncated $\mathcal{N}(0, 1)$ probability law on $[-1/2, 1/2] \subseteq \mathbb{R}^1$
admitting a continuous density and having no atoms. -/
noncomputable def truncNormalLaw1D : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  ⟨truncNormalProb1D.toMeasure.map r1OfReal,
    (Measure.isProbabilityMeasure_map_iff measurable_r1OfReal.aemeasurable).mpr inferInstance⟩

/-- Section 5.3 2D illustrative system (`root.tex:653–658`):
$x_{t+1}^{(1)} = x_t^{(1)} + x_t^{(2)}$, $x_{t+1}^{(2)} = u_t + d_t$ with continuous
disturbance density and $\mathcal{X} = [-2, 2]^2$. -/
noncomputable def twoDimDetStochOCP : ChanceConstrainedOCP 2 1 1 where
  dynamics x u d := WithLp.toLp 2 ![x 0 + x 1, u 0 + d 0]
  stageCost x u := min 10 (‖x‖ ^ 2 + ‖u‖ ^ 2)
  distLaw := truncNormalLaw1D
  distDomain := {d : EuclideanSpace ℝ (Fin 1) | d 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
  safeSet := {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2}
  inputSet := {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc (-2 : ℝ) 2}
  gamma := 1 / 2
  eps := 1 / 2

/-- Restricted set $\bar{\mathcal{X}} = \{x \in [-2, 2]^2 \mid x_1 + x_2 \in (-2, 2)\}$
(`root.tex:657`). -/
def twoDimBarX : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ twoDimDetStochOCP.safeSet | x 0 + x 1 ∈ Set.Ioo (-2 : ℝ) 2}

private lemma continuous_twoDimDynamics :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) ↦ twoDimDetStochOCP.dynamics p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((cont_coord 2 0).comp continuous_fst).add ((cont_coord 2 1).comp continuous_fst)
  · exact ((cont_coord 1 0).comp (continuous_fst.comp continuous_snd)).add
      ((cont_coord 1 0).comp (continuous_snd.comp continuous_snd))

private lemma continuous_twoDimStageCost :
    Continuous (Function.uncurry twoDimDetStochOCP.stageCost) :=
  continuous_const.min ((continuous_norm.comp continuous_fst).pow 2 |>.add
    ((continuous_norm.comp continuous_snd).pow 2))

instance : IsDiscountedRiskOCP twoDimDetStochOCP where
  gamma_pos := by norm_num [twoDimDetStochOCP]
  gamma_lt_one := by norm_num [twoDimDetStochOCP]
  eps_nonneg := by norm_num [twoDimDetStochOCP]
  eps_lt_one := by norm_num [twoDimDetStochOCP]
  stageCost_nonneg x u := le_min (by norm_num) (by positivity)
  measurable_dynamics := continuous_twoDimDynamics.measurable
  measurable_stageCost := continuous_twoDimStageCost.measurable
  measurableSet_safeSet := measurableSet_rect2D (-2) 2 (-2) 2
  measurableSet_inputSet := measurableSet_interval1D (-2) 2
  measurableSet_distDomain := measurableSet_interval1D (-1 / 2) (1 / 2)
  distLaw_compl_distDomain := by
    change (truncNormalProb1D.toMeasure.map r1OfReal) twoDimDetStochOCP.distDomainᶜ = 0
    have hm_dom : MeasurableSet twoDimDetStochOCP.distDomain :=
      measurableSet_interval1D (-1 / 2) (1 / 2)
    rw [Measure.map_apply measurable_r1OfReal hm_dom.compl]
    have hpre : r1OfReal ⁻¹' twoDimDetStochOCP.distDomainᶜ =
        (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ := by ext r; simp [twoDimDetStochOCP, r1OfReal]
    rw [hpre]
    change ((truncNormalBase1D Set.univ)⁻¹ • truncNormalBase1D) (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ = 0
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, truncNormalBase1D,
      Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty, mul_zero]

instance : IsBoundedStageCost twoDimDetStochOCP where
  exists_bound := ⟨10, by norm_num, fun _ _ ↦ min_le_left _ _⟩

private noncomputable def twoDimSafeFeedback (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![max (-2) (min 2 (-(x 0 + x 1)))]

private lemma twoDimSafeFeedback_mem (x : EuclideanSpace ℝ (Fin 2)) :
    twoDimSafeFeedback x ∈ twoDimDetStochOCP.inputSet := by
  simp only [twoDimDetStochOCP, twoDimSafeFeedback, mem_ofPred_eq, mem_Icc, Matrix.cons_val_zero]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma measurable_twoDimSafeFeedback : Measurable twoDimSafeFeedback := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (continuous_pi fun i ↦ by
      fin_cases i
      exact Continuous.max continuous_const (Continuous.min continuous_const
        (((cont_coord 2 0).add (cont_coord 2 1)).neg))).measurable

instance : IsContinuousOCP twoDimDetStochOCP where
  continuous_dynamics := continuous_twoDimDynamics
  continuous_stageCost := continuous_twoDimStageCost
  isCompact_safeSet := isCompact_rect2D (-2) 2 (-2) 2
  isCompact_inputSet := isCompact_interval1D (-2) 2
  nonempty_origFeasibleSet := by
    refine ⟨0, ?_⟩; rw [mem_origFeasibleSet_iff]
    have h0_safe : (0 : EuclideanSpace ℝ (Fin 2)) ∈ twoDimDetStochOCP.safeSet := by
      simp [twoDimDetStochOCP]
    let πSafe : OrigPolicy 2 1 twoDimDetStochOCP.inputSet :=
      OrigPolicy.deterministic (fun _ h ↦ twoDimSafeFeedback h.2)
        (fun _ ↦ measurable_twoDimSafeFeedback.comp measurable_snd)
        (fun _ h ↦ twoDimSafeFeedback_mem h.2)
    refine ⟨h0_safe, πSafe, ?_⟩; rw [mem_origFeasiblePolicies_iff]
    let Sbox : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
        x 0 + x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
    have hSbox : MeasurableSet Sbox :=
      (measurableSet_Icc.preimage (cont_coord 2 0).measurable).inter
      ((measurableSet_Icc.preimage (cont_coord 2 1).measurable).inter
        (measurableSet_Icc.preimage ((cont_coord 2 0).add (cont_coord 2 1)).measurable))
    have h0_box : (initAugState twoDimDetStochOCP 0).x ∈ Sbox := by
      rw [initAugState_x]; simp only [Sbox, mem_ofPred_eq, PiLp.zero_apply, add_zero, mem_Icc]
      norm_num
    have hae_x := augTrajLaw_ae_invariant_of_det twoDimDetStochOCP
      (initAugState twoDimDetStochOCP 0) twoDimSafeFeedback measurable_twoDimSafeFeedback
      (augPolicyOfOrig twoDimDetStochOCP πSafe) (fun t h ↦ by
        rw [augPolicyOfOrig_kernel_apply, origHistOfAugHist_def]
        exact OrigPolicy.deterministic_kernel_apply _ _ _ _ _)
      Sbox hSbox h0_box (fun x hx d hd ↦ by
        simp only [twoDimDetStochOCP, twoDimSafeFeedback, Sbox, mem_ofPred_eq, mem_Icc,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hx hd ⊢
        have hclamp : max (-2 : ℝ) (min 2 (-(x 0 + x 1))) = -(x 0 + x 1) := by
          rw [min_eq_right (by linarith [hx.2.2]), max_eq_right (by linarith [hx.2.2])]
        rw [hclamp]
        exact ⟨hx.2.2, ⟨by linarith [hx.2.2, hd.1], by linarith [hx.2.2, hd.2]⟩,
          ⟨by linarith [hd.1], by linarith [hd.2]⟩⟩)
    have hae_safe : ∀ᵐ ω ∂(augTrajLaw twoDimDetStochOCP (initAugState twoDimDetStochOCP 0)
        (augPolicyOfOrig twoDimDetStochOCP πSafe)).toMeasure,
        ∀ t : ℕ, (ω t).1.x ∈ twoDimDetStochOCP.safeSet := by
      filter_upwards [hae_x] with ω hx t
      have hmem := hx t; simp only [Sbox, twoDimDetStochOCP, mem_ofPred_eq, mem_Icc] at hmem ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [origRisk_eq_zero_of_ae_safe twoDimDetStochOCP 0 h0_safe πSafe hae_safe]
    norm_num [twoDimDetStochOCP]

/-- Instantiation of `BoundaryZeroMeasure` (Assumption 3, `ass:0_measure`) for `twoDimDetStochOCP`
on $\bar{\mathcal{X}} = \{x \in [-2, 2]^2 \mid x_1 + x_2 \in (-2, 2)\}$ (`root.tex:657`). -/
instance : BoundaryZeroMeasure twoDimDetStochOCP twoDimBarX where
  subset_safeSet _ hx := hx.1
  boundary_zero x hx u _ := by
    have hfront_sub : frontier twoDimDetStochOCP.safeSet ⊆
        {y : EuclideanSpace ℝ (Fin 2) | y 0 = -2 ∨ y 0 = 2 ∨ y 1 = -2 ∨ y 1 = 2} := by
      intro y hy
      have hcl : IsClosed twoDimDetStochOCP.safeSet := (isCompact_rect2D (-2) 2 (-2) 2).isClosed
      rw [frontier, hcl.closure_eq, Set.mem_sdiff] at hy
      have hy_safe : y 0 ∈ Set.Icc (-2 : ℝ) 2 ∧ y 1 ∈ Set.Icc (-2 : ℝ) 2 := hy.1
      by_contra hnot; simp only [mem_ofPred_eq, not_or] at hnot
      rcases hnot with ⟨h0a, h0b, h1a, h1b⟩
      have hsub : {z : EuclideanSpace ℝ (Fin 2) |
          z 0 ∈ Set.Ioo (-2 : ℝ) 2 ∧ z 1 ∈ Set.Ioo (-2 : ℝ) 2} ⊆ twoDimDetStochOCP.safeSet :=
        fun z hz ↦ ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
      exact hy.2 (interior_maximal hsub (isOpen_rect2D (-2) 2 (-2) 2)
        ⟨⟨lt_of_le_of_ne hy_safe.1.1 (Ne.symm h0a), lt_of_le_of_ne hy_safe.1.2 h0b⟩,
         ⟨lt_of_le_of_ne hy_safe.2.1 (Ne.symm h1a), lt_of_le_of_ne hy_safe.2.2 h1b⟩⟩)
    have hpre_sub : r1OfReal ⁻¹' {d | twoDimDetStochOCP.dynamics x u d ∈
        frontier twoDimDetStochOCP.safeSet} ⊆ {-2 - u 0, 2 - u 0} := by
      intro r hr; have hmem := hfront_sub hr
      simp only [twoDimDetStochOCP, Matrix.cons_val_zero, Matrix.cons_val_one, r1OfReal,
        mem_ofPred_eq] at hmem
      have hx_oo : -2 < x 0 + x 1 ∧ x 0 + x 1 < 2 := hx.2
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases hmem with h1 | h2 | h3 | h4 <;>
        [linarith; linarith; (left; linarith); (right; linarith)]
    change (truncNormalProb1D.toMeasure.map r1OfReal)
      {d | twoDimDetStochOCP.dynamics x u d ∈ frontier twoDimDetStochOCP.safeSet} = 0
    have hm_fr : MeasurableSet {d | twoDimDetStochOCP.dynamics x u d ∈
        frontier twoDimDetStochOCP.safeSet} :=
      measurableSet_frontier.preimage (IsDiscountedRiskOCP.measurable_dynamics_comp
        twoDimDetStochOCP measurable_const measurable_const measurable_id)
    rw [Measure.map_apply measurable_r1OfReal hm_fr]
    exact measure_mono_null hpre_sub
      (measure_union_null (truncNormalProb1D_singleton _) (truncNormalProb1D_singleton _))

end TwoDimIllustrativeSystem

/-! ### 2. Section 6: Dubins Unicycle Case Study and Empirical Monte Carlo Metrics -/

section DubinsUnicycleCaseStudy

/-- Safe polytope $\mathcal{P}_1 = [-10, 10] \times [-5, 3]$ (`root.tex:784`). -/
def dubinsPolytope1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-10 : ℝ) 10 ∧ x 1 ∈ Set.Icc (-5 : ℝ) 3}

/-- Safe polytope $\mathcal{P}_2 = [-10, -2] \times [3, 6]$ (`root.tex:784`). -/
def dubinsPolytope2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-10 : ℝ) (-2) ∧ x 1 ∈ Set.Icc (3 : ℝ) 6}

/-- Safe polytope $\mathcal{P}_3 = [-10, 10] \times [6, 10]$ (`root.tex:784`). -/
def dubinsPolytope3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-10 : ℝ) 10 ∧ x 1 ∈ Set.Icc (6 : ℝ) 10}

/-- Safe state set $\mathcal{X} = \mathcal{P}_1 \cup \mathcal{P}_2 \cup \mathcal{P}_3$
(`root.tex:784`). -/
def dubinsSafeSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  dubinsPolytope1 ∪ dubinsPolytope2 ∪ dubinsPolytope3

/-- Open interior of the rectangular obstacle $(-2, 10] \times (3, 6)$ (`root.tex:777`). -/
def dubinsObstacle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioc (-2 : ℝ) 10 ∧ x 1 ∈ Set.Ioo (3 : ℝ) 6}

/-- Equivalence between the polytopic union $\mathcal{P}_1 \cup \mathcal{P}_2 \cup \mathcal{P}_3$
and the workspace $[-10, 10] \times [-5, 10]$ minus the obstacle (`root.tex:777, 784`). -/
theorem dubinsSafeSet_eq_sdiff :
    dubinsSafeSet =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-10 : ℝ) 10 ∧ x 1 ∈ Set.Icc (-5 : ℝ) 10} \
        dubinsObstacle := by
  ext x
  simp only [dubinsSafeSet, dubinsPolytope1, dubinsPolytope2, dubinsPolytope3, dubinsObstacle,
    mem_union, mem_ofPred_eq, Set.mem_sdiff, mem_Icc, mem_Ioc, mem_Ioo]
  constructor
  · rintro ((⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ | ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩) |
      ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩)
    · exact ⟨⟨⟨hx0a, hx0b⟩, ⟨hx1a, by linarith⟩⟩, fun h ↦ by linarith [h.2.1]⟩
    · exact ⟨⟨⟨hx0a, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h ↦ by linarith [h.1.1]⟩
    · exact ⟨⟨⟨hx0a, hx0b⟩, ⟨by linarith, hx1b⟩⟩, fun h ↦ by linarith [h.2.2]⟩
  · rintro ⟨⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩, hnot⟩
    by_cases hy3 : x 1 ≤ 3
    · exact Or.inl (Or.inl ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hy3⟩⟩)
    · by_cases hy6 : 6 ≤ x 1
      · exact Or.inr ⟨⟨hx0a, hx0b⟩, ⟨hy6, hx1b⟩⟩
      · have hx0_le : x 0 ≤ -2 := by
          by_contra hgt
          exact hnot ⟨⟨lt_of_not_ge hgt, hx0b⟩, ⟨not_le.mp hy3, not_le.mp hy6⟩⟩
        exact Or.inl (Or.inr ⟨⟨hx0a, hx0_le⟩, ⟨le_of_not_ge hy3, le_of_not_ge hy6⟩⟩)

private noncomputable def r2OfProd (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

private lemma measurable_r2OfProd : Measurable r2OfProd :=
  (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (Measurable.of_eval fun i ↦ by
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd)

private noncomputable def dubinsVar : NNReal := ⟨(0.2 : ℝ) ^ 2, by norm_num⟩

private lemma dubinsVar_ne_zero : dubinsVar ≠ 0 := by
  rw [ne_eq, ← NNReal.coe_eq_zero]; change (0.2 : ℝ) ^ 2 ≠ 0; norm_num

private noncomputable def dubinsBox2D : Set (ℝ × ℝ) :=
  Set.Icc (-0.3 : ℝ) 0.3 ×ˢ Set.Icc (-0.3 : ℝ) 0.3

private noncomputable def dubinsGaussBase2D : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 dubinsVar).prod (gaussianReal 0 dubinsVar)).restrict dubinsBox2D

private lemma dubinsGaussBase2D_univ_pos : 0 < dubinsGaussBase2D Set.univ := by
  rw [dubinsGaussBase2D, Measure.restrict_apply_univ, dubinsBox2D, Measure.prod_prod]
  have h1d : 0 < gaussianReal 0 dubinsVar (Set.Icc (-0.3 : ℝ) 0.3) := by
    by_contra hle
    have hzero : gaussianReal 0 dubinsVar (Set.Icc (-0.3 : ℝ) 0.3) = 0 :=
      le_antisymm (not_lt.mp hle) zero_le
    have hvol : volume (Set.Icc (-0.3 : ℝ) 0.3) = 0 :=
      (gaussianReal_absolutelyContinuous' 0 dubinsVar_ne_zero) hzero
    rw [Real.volume_Icc] at hvol; norm_num at hvol
  exact ENNReal.mul_pos h1d.ne' h1d.ne'

private noncomputable def dubinsDistProb2D : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(dubinsGaussBase2D Set.univ)⁻¹ • dubinsGaussBase2D, ⟨by
    have hne : dubinsGaussBase2D Set.univ ≠ ⊤ := by rw [dubinsGaussBase2D]; exact measure_ne_top _ _
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel dubinsGaussBase2D_univ_pos.ne' hne]⟩⟩

private lemma dubinsDistProb2D_singleton (p : ℝ × ℝ) :
    dubinsDistProb2D.toMeasure {p} = 0 := by
  change ((dubinsGaussBase2D Set.univ)⁻¹ • dubinsGaussBase2D) {p} = 0
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hprod : ((gaussianReal 0 dubinsVar).prod (gaussianReal 0 dubinsVar)) {p} = 0 := by
    have hp : ({p} : Set (ℝ × ℝ)) = {p.1} ×ˢ {p.2} := by ext q; simp [Prod.ext_iff]
    have hg0 : gaussianReal 0 dubinsVar {p.1} = 0 :=
      (gaussianReal_absolutelyContinuous 0 dubinsVar_ne_zero) (measure_singleton p.1)
    rw [hp, Measure.prod_prod, hg0, zero_mul]
  have h0 : dubinsGaussBase2D {p} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hprod) zero_le
  rw [h0, mul_zero]

/-- Section 6 two-state Dubins unicycle OCP (`\eqref{eq:dubin}`, `root.tex:768–784`):
$p_{x, t+1} = p_{x, t} + 0.8 \cos(u_t) + d_{x, t}$,
$p_{y, t+1} = p_{y, t} + 0.8 \sin(u_t) + d_{y, t}$ with $u_t \in [-\pi, \pi]$,
truncated Gaussian disturbance on $[-0.3, 0.3]^2$, $\gamma = 0.95$, $\varepsilon = 0.1$,
clipped quadratic stage cost, and safe set $\mathcal{X} = \mathcal{P}_1 \cup \mathcal{P}_2 \cup
\mathcal{P}_3$. -/
noncomputable def dubinsUnicycleOCP : ChanceConstrainedOCP 2 1 2 where
  dynamics x u d := WithLp.toLp 2 ![x 0 + 0.8 * Real.cos (u 0) + d 0,
    x 1 + 0.8 * Real.sin (u 0) + d 1]
  stageCost x u := min 1000 ((x 0) ^ 2 + (x 1) ^ 2 + 0.1 * (u 0) ^ 2)
  distLaw := ⟨dubinsDistProb2D.toMeasure.map r2OfProd,
    (Measure.isProbabilityMeasure_map_iff measurable_r2OfProd.aemeasurable).mpr inferInstance⟩
  distDomain := {d : EuclideanSpace ℝ (Fin 2) | d 0 ∈ Set.Icc (-0.3 : ℝ) 0.3 ∧
    d 1 ∈ Set.Icc (-0.3 : ℝ) 0.3}
  safeSet := dubinsSafeSet
  inputSet := {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc (-Real.pi) Real.pi}
  gamma := 0.95
  eps := 0.1

private lemma continuous_dubinsDynamics :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 2) ↦ dubinsUnicycleOCP.dynamics p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (((cont_coord 2 0).comp continuous_fst).add (continuous_const.mul
      (Real.continuous_cos.comp ((cont_coord 1 0).comp (continuous_fst.comp continuous_snd))))).add
      ((cont_coord 2 0).comp (continuous_snd.comp continuous_snd))
  · exact (((cont_coord 2 1).comp continuous_fst).add (continuous_const.mul
      (Real.continuous_sin.comp ((cont_coord 1 0).comp (continuous_fst.comp continuous_snd))))).add
      ((cont_coord 2 1).comp (continuous_snd.comp continuous_snd))

private lemma continuous_dubinsStageCost :
    Continuous (Function.uncurry dubinsUnicycleOCP.stageCost) :=
  continuous_const.min ((((cont_coord 2 0).comp continuous_fst).pow 2 |>.add
    (((cont_coord 2 1).comp continuous_fst).pow 2)).add
    (continuous_const.mul (((cont_coord 1 0).comp continuous_snd).pow 2)))

private lemma isCompact_dubinsSafeSet : IsCompact dubinsSafeSet :=
  ((isCompact_rect2D (-10) 10 (-5) 3).union (isCompact_rect2D (-10) (-2) 3 6)).union
    (isCompact_rect2D (-10) 10 6 10)

instance : IsDiscountedRiskOCP dubinsUnicycleOCP where
  gamma_pos := by norm_num [dubinsUnicycleOCP]
  gamma_lt_one := by norm_num [dubinsUnicycleOCP]
  eps_nonneg := by norm_num [dubinsUnicycleOCP]
  eps_lt_one := by norm_num [dubinsUnicycleOCP]
  stageCost_nonneg x u := le_min (by norm_num) (by positivity)
  measurable_dynamics := continuous_dubinsDynamics.measurable
  measurable_stageCost := continuous_dubinsStageCost.measurable
  measurableSet_safeSet := isCompact_dubinsSafeSet.measurableSet
  measurableSet_inputSet := (isCompact_interval1D (-Real.pi) Real.pi).measurableSet
  measurableSet_distDomain := measurableSet_rect2D (-0.3) 0.3 (-0.3) 0.3
  distLaw_compl_distDomain := by
    change (dubinsDistProb2D.toMeasure.map r2OfProd) dubinsUnicycleOCP.distDomainᶜ = 0
    have hm_dom : MeasurableSet dubinsUnicycleOCP.distDomain :=
      measurableSet_rect2D (-0.3) 0.3 (-0.3) 0.3
    rw [Measure.map_apply measurable_r2OfProd hm_dom.compl]
    have hpre : r2OfProd ⁻¹' dubinsUnicycleOCP.distDomainᶜ = dubinsBox2Dᶜ := by
      ext p; simp only [dubinsUnicycleOCP, dubinsBox2D, r2OfProd, Set.mem_preimage,
        Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hpre]
    have hbox : MeasurableSet dubinsBox2Dᶜ := (measurableSet_Icc.prod measurableSet_Icc).compl
    change ((dubinsGaussBase2D Set.univ)⁻¹ • dubinsGaussBase2D) dubinsBox2Dᶜ = 0
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dubinsGaussBase2D,
      Measure.restrict_apply hbox, Set.compl_inter_self, measure_empty, mul_zero]

instance : IsBoundedStageCost dubinsUnicycleOCP where
  exists_bound := ⟨1000, by norm_num, fun _ _ ↦ min_le_left _ _⟩

/-- Constructive origin-homing feedback law $\mu(x) = \arg(-p_x - i p_y) \in [-\pi, \pi]$
keeping the unicycle trajectory inside the safe disk $\|x\|_2 \le 1.3$ in $\mathcal{P}_1$. -/
noncomputable def dubinsOriginHomingMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ Complex.arg ⟨-x 0, -x 1⟩

private lemma dubinsOriginHomingMap_mem (x : EuclideanSpace ℝ (Fin 2)) :
    dubinsOriginHomingMap x ∈ dubinsUnicycleOCP.inputSet := by
  simp only [dubinsUnicycleOCP, dubinsOriginHomingMap, mem_ofPred_eq, mem_Icc]
  exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

private lemma measurable_dubinsOriginHomingMap : Measurable dubinsOriginHomingMap := by
  refine (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (Measurable.of_eval fun _ ↦ ?_)
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨-x 0, -x 1⟩ : ℂ)) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨-x 0, -x 1⟩ : ℂ)) =
        Complex.equivRealProdCLM.symm ∘ fun x ↦ (-x 0, -x 1) := by ext x; rfl
    rw [heq]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((cont_coord 2 0).neg.prodMk (cont_coord 2 1).neg)
  exact Complex.measurable_arg.comp hc.measurable

private lemma dubins_homing_step_bound {x d : EuclideanSpace ℝ (Fin 2)}
    (hx : (x 0) ^ 2 + (x 1) ^ 2 ≤ (1.3 : ℝ) ^ 2)
    (hd : d 0 ∈ Set.Icc (-0.3 : ℝ) 0.3 ∧ d 1 ∈ Set.Icc (-0.3 : ℝ) 0.3) :
    let x' := dubinsUnicycleOCP.dynamics x (dubinsOriginHomingMap x) d
    (x' 0) ^ 2 + (x' 1) ^ 2 ≤ (1.3 : ℝ) ^ 2 := by
  intro x'
  let z : ℂ := ⟨-x 0, -x 1⟩
  let r := Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le : r ≤ 1.3 := Real.sqrt_le_iff.mpr ⟨by norm_num, hx⟩
  have hcos_sin : (x 0 + 0.8 * Real.cos z.arg) ^ 2 +
      (x 1 + 0.8 * Real.sin z.arg) ^ 2 ≤ (0.8 : ℝ) ^ 2 := by
    by_cases hr0 : r = 0
    · have hsum0 : (x 0) ^ 2 + (x 1) ^ 2 = 0 := by
        have := congrArg (· ^ 2) hr0
        rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hz0 : z = 0 := Complex.ext (by simp [z, hx0]) (by simp [z, hx1])
      simp [hx0, hx1, hz0]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      have hz_ne : z ≠ 0 := fun hz ↦ hr0 (by
        have hx0 : x 0 = 0 := by have := congrArg Complex.re hz; simpa [z] using this
        have hx1 : x 1 = 0 := by have := congrArg Complex.im hz; simpa [z] using this
        simp [r, hx0, hx1])
      have hnorm_z : ‖z‖ = r := by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [z, r]
      rw [Complex.cos_arg hz_ne, Complex.sin_arg, hnorm_z]
      have hid : (x 0 + 0.8 * (-x 0 / r)) ^ 2 + (x 1 + 0.8 * (-x 1 / r)) ^ 2 = (r - 0.8) ^ 2 := by
        have hxs : (x 0) ^ 2 + (x 1) ^ 2 = r ^ 2 := by
          dsimp only [r]; rw [Real.sq_sqrt (by positivity)]
        field_simp [hr_pos.ne']; nlinarith [hxs]
      rw [hid]; nlinarith
  let a : ℝ := x 0 + 0.8 * Real.cos z.arg
  let b : ℝ := x 1 + 0.8 * Real.sin z.arg
  have hprod : (a ^ 2 + b ^ 2) * ((d 0) ^ 2 + (d 1) ^ 2) ≤
      (0.8 : ℝ) ^ 2 * ((0.3 : ℝ) ^ 2 + (0.3 : ℝ) ^ 2) :=
    mul_le_mul hcos_sin (add_le_add (by nlinarith [hd.1.1, hd.1.2])
      (by nlinarith [hd.2.1, hd.2.2])) (by positivity) (by positivity)
  have hcs_sq : (a * d 0 + b * d 1) ^ 2 ≤ (0.35 : ℝ) ^ 2 := by
    have hid : (a * d 0 + b * d 1) ^ 2 + (a * d 1 - b * d 0) ^ 2 =
        (a ^ 2 + b ^ 2) * ((d 0) ^ 2 + (d 1) ^ 2) := by ring
    nlinarith [sq_nonneg (a * d 1 - b * d 0)]
  have hcs : a * d 0 + b * d 1 ≤ 0.35 := by nlinarith
  have hstep_eq : (x' 0) ^ 2 + (x' 1) ^ 2 =
      (a ^ 2 + b ^ 2) + 2 * (a * d 0 + b * d 1) + ((d 0) ^ 2 + (d 1) ^ 2) := by
    simp only [x', dubinsUnicycleOCP, dubinsOriginHomingMap, z, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hab_sq : a ^ 2 + b ^ 2 ≤ (0.8 : ℝ) ^ 2 := hcos_sin
  rw [hstep_eq]; nlinarith [hab_sq, sq_nonneg (d 0), sq_nonneg (d 1),
    (by nlinarith [hd.1.1, hd.1.2] : (d 0) ^ 2 ≤ 0.3 ^ 2),
    (by nlinarith [hd.2.1, hd.2.2] : (d 1) ^ 2 ≤ 0.3 ^ 2)]

instance : IsContinuousOCP dubinsUnicycleOCP where
  continuous_dynamics := continuous_dubinsDynamics
  continuous_stageCost := continuous_dubinsStageCost
  isCompact_safeSet := isCompact_dubinsSafeSet
  isCompact_inputSet := isCompact_interval1D (-Real.pi) Real.pi
  nonempty_origFeasibleSet := by
    refine ⟨0, ?_⟩
    rw [mem_origFeasibleSet_iff]
    have h0_safe : (0 : EuclideanSpace ℝ (Fin 2)) ∈ dubinsSafeSet := by
      left; left; simp [dubinsPolytope1]
    let πSafe : OrigPolicy 2 1 dubinsUnicycleOCP.inputSet :=
      OrigPolicy.deterministic (fun _ h ↦ dubinsOriginHomingMap h.2)
        (fun _ ↦ measurable_dubinsOriginHomingMap.comp measurable_snd)
        (fun _ h ↦ dubinsOriginHomingMap_mem h.2)
    refine ⟨h0_safe, πSafe, ?_⟩
    rw [mem_origFeasiblePolicies_iff]
    let Sdisk : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x : EuclideanSpace ℝ (Fin 2) | (x 0) ^ 2 + (x 1) ^ 2 ≤ (1.3 : ℝ) ^ 2}
    have hSdisk : MeasurableSet Sdisk := measurableSet_le
      (((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0).measurable.pow_const 2).add
        ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1).measurable.pow_const 2))
      measurable_const
    have h0_disk : (initAugState dubinsUnicycleOCP 0).x ∈ Sdisk := by
      rw [initAugState_x]; simp only [Sdisk, mem_ofPred_eq, PiLp.zero_apply]; norm_num
    have hae_x := augTrajLaw_ae_invariant_of_det dubinsUnicycleOCP
      (initAugState dubinsUnicycleOCP 0) dubinsOriginHomingMap measurable_dubinsOriginHomingMap
      (augPolicyOfOrig dubinsUnicycleOCP πSafe)
      (fun t h ↦ by
        rw [augPolicyOfOrig_kernel_apply, origHistOfAugHist_def]
        exact OrigPolicy.deterministic_kernel_apply _ _ _ _ _)
      Sdisk hSdisk h0_disk (fun x hx d hd ↦ dubins_homing_step_bound hx hd)
    have hae_safe : ∀ᵐ ω ∂(augTrajLaw dubinsUnicycleOCP (initAugState dubinsUnicycleOCP 0)
        (augPolicyOfOrig dubinsUnicycleOCP πSafe)).toMeasure,
        ∀ t : ℕ, (ω t).1.x ∈ dubinsUnicycleOCP.safeSet := by
      filter_upwards [hae_x] with ω hx t
      have hsq := hx t
      simp only [Sdisk, Set.mem_ofPred_eq] at hsq
      refine Or.inl (Or.inl ?_)
      simp only [dubinsPolytope1, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨⟨by nlinarith [sq_nonneg ((ω t).1.x 1)], by nlinarith [sq_nonneg ((ω t).1.x 1)]⟩,
        ⟨by nlinarith [sq_nonneg ((ω t).1.x 0)], by nlinarith [sq_nonneg ((ω t).1.x 0)]⟩⟩
    rw [origRisk_eq_zero_of_ae_safe dubinsUnicycleOCP 0 h0_safe πSafe hae_safe]
    norm_num [dubinsUnicycleOCP]

/-- Instantiation of `BoundaryZeroMeasure` (Assumption 3, `ass:0_measure`) for `dubinsUnicycleOCP`
on $\mathrm{int}(\mathcal{X})$: since $\mathcal{X} = \mathcal{P}_1 \cup \mathcal{P}_2 \cup
\mathcal{P}_3$ is a finite union of rectangles, $\partial\mathcal{X}$ has 2D Lebesgue measure
zero and hence zero probability under the truncated Gaussian disturbance law. -/
instance : BoundaryZeroMeasure dubinsUnicycleOCP (interior dubinsSafeSet) where
  subset_safeSet := interior_subset
  boundary_zero x _ u _ := by
    have hfront_sub : frontier dubinsSafeSet ⊆
        {y : EuclideanSpace ℝ (Fin 2) |
          y 0 ∈ ({-10, -2, 10} : Set ℝ) ∨ y 1 ∈ ({-5, 3, 6, 10} : Set ℝ)} := by
      intro y hy
      rw [frontier, isCompact_dubinsSafeSet.isClosed.closure_eq, Set.mem_sdiff] at hy
      by_contra hnot
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or] at hnot
      rcases hnot with ⟨⟨hx1, hx2, hx3⟩, ⟨hy1, hy2, hy3, hy4⟩⟩
      let box : Set (EuclideanSpace ℝ (Fin 2)) :=
        {z | z 0 ∈ Set.Ioo (if y 0 < -2 then -10 else -2) (if y 0 < -2 then -2 else 10) ∧
          z 1 ∈ if y 1 < 3 then Set.Ioo (-5 : ℝ) 3
            else if y 1 < 6 then Set.Ioo (3 : ℝ) 6 else Set.Ioo (6 : ℝ) 10}
      have hopen : IsOpen box := by dsimp only [box]; split_ifs <;> exact isOpen_rect2D _ _ _ _
      have hymem : y ∈ box := by
        have hy_ws := (dubinsSafeSet_eq_sdiff ▸ hy.1).1
        dsimp only [box, mem_ofPred_eq]; refine ⟨?_, ?_⟩
        · split_ifs with hlt
          · exact ⟨lt_of_le_of_ne hy_ws.1.1 (Ne.symm hx1), hlt⟩
          · exact ⟨lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx2), lt_of_le_of_ne hy_ws.1.2 hx3⟩
        · split_ifs with hy3' hy6'
          · exact ⟨lt_of_le_of_ne hy_ws.2.1 (Ne.symm hy1), hy3'⟩
          · exact ⟨lt_of_le_of_ne (not_lt.mp hy3') (Ne.symm hy2), hy6'⟩
          · exact ⟨lt_of_le_of_ne (not_lt.mp hy6') (Ne.symm hy3), lt_of_le_of_ne hy_ws.2.2 hy4⟩
      have hsub : box ⊆ dubinsSafeSet := by
        intro z hz; dsimp only [box, mem_ofPred_eq] at hz; rcases hz with ⟨hz0, hz1⟩
        split_ifs at hz0 hz1
        · exact Or.inl (Or.inl ⟨⟨le_of_lt hz0.1, by linarith [hz0.2]⟩,
            ⟨le_of_lt hz1.1, le_of_lt hz1.2⟩⟩)
        · exact Or.inl (Or.inr ⟨⟨le_of_lt hz0.1, le_of_lt hz0.2⟩,
            ⟨le_of_lt hz1.1, le_of_lt hz1.2⟩⟩)
        · exact Or.inr ⟨⟨le_of_lt hz0.1, by linarith [hz0.2]⟩, ⟨le_of_lt hz1.1, le_of_lt hz1.2⟩⟩
        · exact Or.inl (Or.inl ⟨⟨by linarith [hz0.1], le_of_lt hz0.2⟩,
            ⟨le_of_lt hz1.1, le_of_lt hz1.2⟩⟩)
        · exact False.elim (hx2 (by
            have hy_mem := dubinsSafeSet_eq_sdiff ▸ hy.1
            have : y 0 ≤ -2 := by
              by_contra hgt; exact hy_mem.2 ⟨⟨lt_of_not_ge hgt, hy_mem.1.1.2⟩,
                ⟨lt_of_le_of_ne (not_lt.mp ‹¬ y 1 < 3›) (Ne.symm hy2), ‹y 1 < 6›⟩⟩
            linarith [not_lt.mp ‹¬ y 0 < -2›]))
        · exact Or.inr ⟨⟨by linarith [hz0.1], le_of_lt hz0.2⟩, ⟨le_of_lt hz1.1, le_of_lt hz1.2⟩⟩
      exact hy.2 (interior_maximal hsub hopen hymem)
    let cx : ℝ := x 0 + 0.8 * Real.cos (u 0); let cy : ℝ := x 1 + 0.8 * Real.sin (u 0)
    let A₁ : Set ℝ := {-10 - cx, -2 - cx, 10 - cx}
    let A₂ : Set ℝ := {-5 - cy, 3 - cy, 6 - cy, 10 - cy}
    have hpre_sub : r2OfProd ⁻¹' {d | dubinsUnicycleOCP.dynamics x u d ∈
        frontier dubinsSafeSet} ⊆ (A₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ A₂) := by
      intro p hp; have hmem := hfront_sub hp
      simp only [dubinsUnicycleOCP, r2OfProd, Matrix.cons_val_zero, Matrix.cons_val_one,
        mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hmem
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, A₁, A₂,
        mem_insert_iff, mem_singleton_iff]
      rcases hmem with (h | h | h) | (h | h | h | h) <;>
        [ (left; left); (left; right; left); (left; right; right); (right; left);
          (right; right; left); (right; right; right; left); (right; right; right; right) ] <;>
        (dsimp only [cx, cy]; linarith)
    change (dubinsDistProb2D.toMeasure.map r2OfProd)
      {d | dubinsUnicycleOCP.dynamics x u d ∈ frontier dubinsSafeSet} = 0
    have hm_fr : MeasurableSet {d | dubinsUnicycleOCP.dynamics x u d ∈ frontier dubinsSafeSet} :=
      measurableSet_frontier.preimage (IsDiscountedRiskOCP.measurable_dynamics_comp
        dubinsUnicycleOCP measurable_const measurable_const measurable_id)
    rw [Measure.map_apply measurable_r2OfProd hm_fr]
    refine measure_mono_null hpre_sub ?_
    have hA1_g : gaussianReal 0 dubinsVar A₁ = 0 :=
      (gaussianReal_absolutelyContinuous 0 dubinsVar_ne_zero) ((Set.toFinite A₁).measure_zero _)
    have hA2_g : gaussianReal 0 dubinsVar A₂ = 0 :=
      (gaussianReal_absolutelyContinuous 0 dubinsVar_ne_zero) ((Set.toFinite A₂).measure_zero _)
    have hprod_null : ((gaussianReal 0 dubinsVar).prod (gaussianReal 0 dubinsVar))
        ((A₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ A₂)) = 0 :=
      measure_union_null (by rw [Measure.prod_prod, hA1_g, zero_mul])
        (by rw [Measure.prod_prod, hA2_g, mul_zero])
    change ((dubinsGaussBase2D Set.univ)⁻¹ • dubinsGaussBase2D)
      ((A₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ A₂)) = 0
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dubinsGaussBase2D]
    rw [le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hprod_null) zero_le, mul_zero]

/-- Empirical closed-loop cost $L_{\mathrm{cl}}$ across $N_{\mathrm{mc}}$ trajectories over
horizon $T_{\mathrm{cl}}$ (`root.tex:815`). -/
noncomputable def empiricalClosedLoopCost {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    (Nmc Tcl : ℕ) (xTraj : Fin Nmc → Fin (Tcl + 1) → EuclideanSpace ℝ (Fin n))
    (uTraj : Fin Nmc → Fin (Tcl + 1) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (Nmc : ℝ)) * ∑ i : Fin Nmc, ∑ t : Fin (Tcl + 1),
    ocp.gamma ^ (t : ℕ) * ocp.stageCost (xTraj i t) (uTraj i t)

/-- Empirical closed-loop constraint violation rate $R_{\mathrm{cl}}$ across $N_{\mathrm{mc}}$
trajectories over horizon $T_{\mathrm{cl}}$ (`root.tex:816`). -/
noncomputable def empiricalClosedLoopRisk {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    (Nmc Tcl : ℕ) (xTraj : Fin Nmc → Fin (Tcl + 1) → EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact (1 / (Nmc : ℝ)) * ∑ i : Fin Nmc,
    if ∃ t : Fin (Tcl + 1), xTraj i t ∉ ocp.safeSet then (1 : ℝ) else 0

lemma empiricalClosedLoopCost_nonneg {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (Nmc Tcl : ℕ)
    (xTraj : Fin Nmc → Fin (Tcl + 1) → EuclideanSpace ℝ (Fin n))
    (uTraj : Fin Nmc → Fin (Tcl + 1) → EuclideanSpace ℝ (Fin m)) :
    0 ≤ empiricalClosedLoopCost ocp Nmc Tcl xTraj uTraj := by
  dsimp only [empiricalClosedLoopCost]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦
    mul_nonneg (pow_nonneg (IsDiscountedRiskOCP.gamma_nonneg ocp) _)
      (IsDiscountedRiskOCP.stageCost_nonneg _ _))

lemma empiricalClosedLoopRisk_bounds {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    (Nmc Tcl : ℕ) (xTraj : Fin Nmc → Fin (Tcl + 1) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ empiricalClosedLoopRisk ocp Nmc Tcl xTraj ∧
      empiricalClosedLoopRisk ocp Nmc Tcl xTraj ≤ 1 := by
  classical
  dsimp only [empiricalClosedLoopRisk]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num), ?_⟩
  by_cases hN : Nmc = 0
  · subst hN; simp
  · have hsum_le : (∑ i : Fin Nmc, if ∃ t : Fin (Tcl + 1), xTraj i t ∉ ocp.safeSet then (1 : ℝ)
        else 0) ≤ (Nmc : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
        (by split_ifs <;> norm_num :
          (if ∃ t : Fin (Tcl + 1), xTraj i t ∉ ocp.safeSet then (1 : ℝ) else 0) ≤ 1)
    rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]; linarith

end DubinsUnicycleCaseStudy

/-! ### 3. Standing Hypotheses Non-Vacuity Witness -/
section NonVacuity
/-- Simultaneous non-vacuity witness showing that `twoDimDetStochOCP` and `dubinsUnicycleOCP`
jointly satisfy all standing OCP assumptions (`IsDiscountedRiskOCP`, `IsContinuousOCP`,
`IsBoundedStageCost`, `BoundaryZeroMeasure`), admit nonempty restricted/interior/feasible sets,
have strictly positive stage-cost bounds, have non-Dirac disturbance laws, and admit explicit
Robbins–Monro dual-ascent step sizes $\alpha_k = 1 / (k + 1)$. -/
theorem standing_hypotheses_nonvacuous :
    (IsDiscountedRiskOCP twoDimDetStochOCP ∧ IsContinuousOCP twoDimDetStochOCP ∧
        IsBoundedStageCost twoDimDetStochOCP ∧
        BoundaryZeroMeasure twoDimDetStochOCP twoDimBarX) ∧
      (IsDiscountedRiskOCP dubinsUnicycleOCP ∧ IsContinuousOCP dubinsUnicycleOCP ∧
        IsBoundedStageCost dubinsUnicycleOCP ∧
        BoundaryZeroMeasure dubinsUnicycleOCP (interior dubinsSafeSet)) ∧
      twoDimBarX.Nonempty ∧ (interior dubinsSafeSet).Nonempty ∧
      (origFeasibleSet twoDimDetStochOCP).Nonempty ∧
      (origFeasibleSet dubinsUnicycleOCP).Nonempty ∧
      0 < stageCostBound twoDimDetStochOCP ∧ 0 < stageCostBound dubinsUnicycleOCP ∧
      (∀ d₀, (twoDimDetStochOCP.distLaw : Measure (EuclideanSpace ℝ (Fin 1))) ≠ Measure.dirac d₀) ∧
      (∀ d₀, (dubinsUnicycleOCP.distLaw : Measure (EuclideanSpace ℝ (Fin 2))) ≠ Measure.dirac d₀) ∧
      ∃ alpha : ℕ → ℝ, IsRobbinsMonroSteps alpha ∧ (∀ k : ℕ, 0 < alpha k) ∧
        Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, alpha j) atTop atTop ∧
        Summable (fun k : ℕ ↦ (alpha k) ^ 2) := by
  refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨0, by simp [twoDimBarX, twoDimDetStochOCP]⟩,
    ⟨0, interior_maximal (fun x hx ↦ Or.inl (Or.inl
      ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩))
      (isOpen_rect2D (-10) 10 (-5) 3) ⟨by norm_num, by norm_num⟩⟩,
    IsContinuousOCP.nonempty_origFeasibleSet (ocp := twoDimDetStochOCP),
    IsContinuousOCP.nonempty_origFeasibleSet (ocp := dubinsUnicycleOCP), ?_, ?_, ?_, ?_, ?_⟩
  · let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hx₁_ne : x₁ ≠ 0 := fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x₁] at this
    exact lt_of_lt_of_le (lt_min (by norm_num) (by positivity) :
      0 < twoDimDetStochOCP.stageCost x₁ 0) (stageCost_le_stageCostBound twoDimDetStochOCP x₁ 0)
  · let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    exact lt_of_lt_of_le (by change 0 < min 1000 ((x₁ 0) ^ 2 + (x₁ 1) ^ 2 +
      0.1 * ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2); norm_num [x₁] :
      0 < dubinsUnicycleOCP.stageCost x₁ 0) (stageCost_le_stageCostBound dubinsUnicycleOCP x₁ 0)
  · intro d₀ hdirac
    have heval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ {d₀}) hdirac
    have hlhs : (twoDimDetStochOCP.distLaw : Measure _) {d₀} = 0 := by
      change (truncNormalProb1D.toMeasure.map r1OfReal) {d₀} = 0
      rw [Measure.map_apply measurable_r1OfReal (measurableSet_singleton d₀)]
      exact measure_mono_null (fun r hr ↦ by
        simp only [mem_preimage, mem_singleton_iff] at hr ⊢
        exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hr)
        (truncNormalProb1D_singleton (d₀ 0))
    rw [hlhs, Measure.dirac_apply' _ (measurableSet_singleton d₀)] at heval; simp at heval
  · intro d₀ hdirac
    have heval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ {d₀}) hdirac
    have hlhs : (dubinsUnicycleOCP.distLaw : Measure _) {d₀} = 0 := by
      change (dubinsDistProb2D.toMeasure.map r2OfProd) {d₀} = 0
      rw [Measure.map_apply measurable_r2OfProd (measurableSet_singleton d₀)]
      exact measure_mono_null (fun p hp ↦ by
        simp only [mem_preimage, mem_singleton_iff] at hp ⊢
        exact Prod.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp)
          (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hp))
        (dubinsDistProb2D_singleton (d₀ 0, d₀ 1))
    rw [hlhs, Measure.dirac_apply' _ (measurableSet_singleton d₀)] at heval; simp at heval
  · refine ⟨fun k : ℕ ↦ 1 / ((k : ℝ) + 1), ?_⟩
    have htend : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (1 / ((j : ℝ) + 1))) atTop atTop :=
      by simpa [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hsumm : Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) :=
      ((summable_nat_add_iff 1).mpr (by simp : Summable fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹)).congr
        fun k ↦ by push_cast; rw [one_div, ← inv_pow]
    exact ⟨⟨fun k ↦ by positivity, htend, hsumm⟩, fun k ↦ by positivity, htend, hsumm⟩
end NonVacuity
end Papers.arxiv_2608_01151
