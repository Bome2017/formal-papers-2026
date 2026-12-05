module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang, "Stability of Differential Stochastic
Variational Inequalities with History-Dependent Responses and Transfer Learning",
arXiv:2608.06923v1 (2026-08-07), https://arxiv.org/abs/2608.06923v1.
Original paper copyright (c) 2026 Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Papers.arxiv_2608_06923.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Section 2: Well-Posedness and Basic Solution Properties of the History-Dependent DSVI

This module formalizes Section 2 (`sec:well_posedness`, Lemma 1 and Theorem 2) of Chen, Guo,
Guo, and Wang (`arXiv:2608.06923`) under standard Lean axioms:

1. **Second-stage response properties (`lem:second_stage_properties`)**: pathwise Bochner
   integrability, strong monotonicity, and joint Lipschitz continuity of `secondStageOp`;
   existence, uniqueness, feasible-set membership, and state-Lipschitz continuity with modulus
   `kappaY` of `secondStageSol`; gap-function characterization `secondStageGap`; and joint
   measurability of `(t, ω, x) ↦ secondStageSol R F Y t (historyPath ξ t ω) x` both under Effros
   measurability (via Castaing representations) and in the product completion under measurable
   graph via countable Boolean factorization and Lusin's universal-measurability theorem.
2. **First-stage Carathéodory well-posedness and state invariance (`thm:first_stage_existence`)**:
   almost-everywhere feedback integrability, $L^1$-Lipschitz continuity of `expectedDrift` and
   `projectedDrift`, convex-set invariance `mem_of_projected_ode_sol` for projected Carathéodory
   ODE trajectories, and global existence and uniqueness of closed-loop DSVI solutions
   (`exists_unique_isClosedLoopDSVISol`).

## Main declarations

- `intervalIntegrable_R_of_hasAssumptionA1`, `isStronglyMonotoneOperatorOn_secondStageOp`,
  `norm_secondStageOp_sub_le`.
- `existsUnique_isSecondStageVISol`, `isSecondStageVISol_secondStageSol`,
  `isSecondStageVISol_iff_eq_secondStageSol`, `secondStageSol_mem`, `secondStageSol_mem_YBar`,
  `norm_secondStageSol_sub_le`.
- `secondStageGap`, `secondStageGap_def`, `secondStageGap_nonneg`, `secondStageGap_eq_zero_iff`,
  `measurable_secondStageSol_of_isEffrosMeasurable`,
  `measurable_secondStageSol_nullMeasurableSpace`, `aestronglyMeasurable_secondStageSol`.
- `ae_integrable_feedback`, `ae_integrable_feedback_comp`, `norm_expectedDrift_sub_le`,
  `norm_projectedDrift_sub_le`, `isCaratheodoryLipschitzOn_projectedDrift`,
  `mem_of_projected_ode_sol`, `exists_unique_isClosedLoopDSVISol`.

## Source correspondence

- Lemma 1 (`lem:second_stage_properties`): `intervalIntegrable_R_of_hasAssumptionA1`,
  `isStronglyMonotoneOperatorOn_secondStageOp`, `norm_secondStageOp_sub_le`,
  `existsUnique_isSecondStageVISol`, `isSecondStageVISol_secondStageSol`,
  `isSecondStageVISol_iff_eq_secondStageSol`, `secondStageSol_mem`, `secondStageSol_mem_YBar`,
  `norm_secondStageSol_sub_le`, `secondStageGap`, `secondStageGap_nonneg`,
  `secondStageGap_eq_zero_iff`, `measurable_secondStageSol_of_isEffrosMeasurable`,
  `measurable_secondStageSol_nullMeasurableSpace`, `aestronglyMeasurable_secondStageSol`.
- Theorem 2 (`thm:first_stage_existence`, `bar_phi_estimate`, `eq:linear_growth_H_t_x`,
  `Expected_system`): `ae_integrable_feedback`, `ae_integrable_feedback_comp`,
  `norm_expectedDrift_sub_le`, `norm_projectedDrift_sub_le`,
  `isCaratheodoryLipschitzOn_projectedDrift`, `mem_of_projected_ode_sol`,
  `exists_unique_isClosedLoopDSVISol`.

-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2608_06923

/-! ### Pathwise Second-Stage Operator and Solution Properties (Lemma 1, Part 1) -/

section SecondStagePathwise

private lemma measurable_dite_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Zero β]
    {A : Set α} [∀ a, Decidable (a ∈ A)] (hA : MeasurableSet A) {g : A → β} (hg : Measurable g) :
    Measurable (fun a : α ↦ if ha : a ∈ A then g ⟨a, ha⟩ else 0) := by
  intro B hB
  have himg : MeasurableSet (Subtype.val '' (g ⁻¹' B)) :=
    (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr (hg hB)
  by_cases h0 : (0 : β) ∈ B
  · have heq : (fun a : α ↦ if ha : a ∈ A then g ⟨a, ha⟩ else 0) ⁻¹' B =
        Subtype.val '' (g ⁻¹' B) ∪ Aᶜ := by
      ext a; by_cases ha : a ∈ A
      · simp [ha]
      · simp [ha, h0]
    rw [heq]
    exact himg.union hA.compl
  · have heq : (fun a : α ↦ if ha : a ∈ A then g ⟨a, ha⟩ else 0) ⁻¹' B =
        Subtype.val '' (g ⁻¹' B) := by
      ext a; by_cases ha : a ∈ A
      · simp [ha]
      · simp [ha, h0]
    rw [heq]
    exact himg

variable {ℓ n m : ℕ} {T : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
  {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
  {YBar : Set (EuclideanSpace ℝ (Fin m))}
  {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {ℓR ℓF : ℝ → ℝ} {mF t : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin ℓ)}

/-- Pathwise Bochner interval integrability of $s \mapsto R(s, \gamma(s), \mathbf{x}, \mathbf{y})$
on $[0, t]$ under `IsAdmissibleResponseSet` and `HasAssumptionA1`. -/
theorem intervalIntegrable_R_of_hasAssumptionA1
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    IntervalIntegrable (fun s ↦ R s (γ s) x y) volume 0 t := by
  obtain ⟨_, ⟨y₀, hy₀⟩, _⟩ := isAdmissibleResponseSet_iff.mp hY
  obtain ⟨hR_cont, _, hR_bdd, hℓR_int, _, hR_lip⟩ := hasAssumptionA1_iff.mp hA1
  obtain ⟨aR, haR_int, _, haR_le⟩ := hR_bdd {x} isCompact_singleton
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Icc_subset_Icc_right ht.2
  let domR := Set.Ici (0 : ℝ) ×ˢ Ξ ×ˢ
    (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
  have hg_sub : Measurable (fun u : Set.Icc 0 t ↦ R u.1 (γ u.1) x y) := by
    have hmap : Measurable (fun u : Set.Icc 0 t ↦
        (⟨(u.1, γ u.1, x, y), ⟨u.2.1, hγ_mem u.1 u.2, trivial, trivial⟩⟩ : domR)) :=
      (measurable_subtype_coe.prodMk
        ((hγ_meas.comp measurable_subtype_coe).prodMk measurable_const)).subtype_mk
    exact (continuousOn_iff_continuous_domRestrict.mp hR_cont).measurable.comp hmap
  have hind_meas : Measurable ((Set.Icc 0 t).indicator (fun s ↦ R s (γ s) x y)) := by
    have heq : (Set.Icc 0 t).indicator (fun s ↦ R s (γ s) x y) =
        fun s ↦ if hs : s ∈ Set.Icc 0 t then R s (γ s) x y else 0 := by
      ext s; by_cases hs : s ∈ Set.Icc 0 t <;> simp [hs]
    rw [heq]
    exact measurable_dite_zero measurableSet_Icc hg_sub
  have haesm : AEStronglyMeasurable (fun s ↦ R s (γ s) x y) (volume.restrict (Set.Icc 0 t)) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mp hind_meas.aestronglyMeasurable
  refine ((haR_int.mono_set hsub).add ((hℓR_int.mono_set hsub).mul_const ‖y - y₀‖)).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hsT : s ∈ Set.Icc 0 T := hsub hs
  have hγs : γ s ∈ Ξ := hγ_mem s hs
  have h₀ : ‖R s (γ s) x y₀‖ ≤ aR s := haR_le s hsT (γ s) hγs x rfl y₀ hy₀
  have h₁ : ‖R s (γ s) x y - R s (γ s) x y₀‖ ≤ ℓR s * ‖y - y₀‖ := by
    simpa only [sub_self, norm_zero, zero_add] using hR_lip s hsT (γ s) hγs (γ s) hγs x x y y₀
  calc ‖R s (γ s) x y‖
      = ‖R s (γ s) x y₀ + (R s (γ s) x y - R s (γ s) x y₀)‖ := by abel_nf
    _ ≤ ‖R s (γ s) x y₀‖ + ‖R s (γ s) x y - R s (γ s) x y₀‖ := norm_add_le _ _
    _ ≤ aR s + ℓR s * ‖y - y₀‖ := add_le_add h₀ h₁

private lemma secondStageOp_sub_eq
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    secondStageOp R F t γ x₁ y₁ - secondStageOp R F t γ x₂ y₂ =
      (∫ s in (0 : ℝ)..t, (R s (γ s) x₁ y₁ - R s (γ s) x₂ y₂)) +
        (F t (γ t) x₁ y₁ - F t (γ t) x₂ y₂) := by
  have hInt₁ := intervalIntegrable_R_of_hasAssumptionA1 ht hγ_meas hγ_mem hY hA1 x₁ y₁
  have hInt₂ := intervalIntegrable_R_of_hasAssumptionA1 ht hγ_meas hγ_mem hY hA1 x₂ y₂
  rw [secondStageOp_def, secondStageOp_def, intervalIntegral.integral_sub hInt₁ hInt₂]
  abel

/-- Strong monotonicity with modulus $m_F$ of `secondStageOp R F t γ x` on $\mathbb{R}^m$. -/
theorem isStronglyMonotoneOperatorOn_secondStageOp
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (x : EuclideanSpace ℝ (Fin n)) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ mF (secondStageOp R F t γ x) := by
  obtain ⟨_, hR_mono, _, _, _, _⟩ := hasAssumptionA1_iff.mp hA1
  obtain ⟨_, _, _, _, _, hF_strong⟩ := hasAssumptionA2_iff.mp hA2
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro y₁ _ y₂ _
  have hInt₁ := intervalIntegrable_R_of_hasAssumptionA1 ht hγ_meas hγ_mem hY hA1 x y₁
  have hInt₂ := intervalIntegrable_R_of_hasAssumptionA1 ht hγ_meas hγ_mem hY hA1 x y₂
  rw [secondStageOp_sub_eq ht hγ_meas hγ_mem hY hA1 x x y₁ y₂, inner_add_left]
  have hcomm : inner ℝ (∫ s in (0 : ℝ)..t, (R s (γ s) x y₁ - R s (γ s) x y₂)) (y₁ - y₂) =
      ∫ s in (0 : ℝ)..t, inner ℝ (R s (γ s) x y₁ - R s (γ s) x y₂) (y₁ - y₂) := by
    rw [real_inner_comm]
    have hL := (innerSL ℝ (y₁ - y₂)).intervalIntegral_comp_comm (hInt₁.sub hInt₂)
    simpa only [innerSL_apply_apply, real_inner_comm (y₁ - y₂)] using hL.symm
  have hR_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t,
      inner ℝ (R s (γ s) x y₁ - R s (γ s) x y₂) (y₁ - y₂) :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      hR_mono s hs.1 (γ s) (hγ_mem s hs) x y₁ trivial y₂ trivial
  have hF_ge : mF * ‖y₁ - y₂‖ ^ 2 ≤ inner ℝ (F t (γ t) x y₁ - F t (γ t) x y₂) (y₁ - y₂) :=
    hF_strong t ht (γ t) (hγ_mem t ⟨ht.1, le_rfl⟩) x y₁ trivial y₂ trivial
  linarith

/-- Joint Lipschitz bound for `secondStageOp R F t γ` in `(x, y)`. -/
theorem norm_secondStageOp_sub_le
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ‖secondStageOp R F t γ x₁ y₁ - secondStageOp R F t γ x₂ y₂‖ ≤
      (ℓF t + ∫ s in (0 : ℝ)..t, ℓR s) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  obtain ⟨_, _, _, hℓR_int, _, hR_lip⟩ := hasAssumptionA1_iff.mp hA1
  obtain ⟨_, _, _, _, hF_lip, _⟩ := hasAssumptionA2_iff.mp hA2
  have hℓR_iv : IntervalIntegrable ℓR volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hℓR_int.mono_set (Icc_subset_Icc_right ht.2))
  have hR_le : ‖∫ s in (0 : ℝ)..t, (R s (γ s) x₁ y₁ - R s (γ s) x₂ y₂)‖ ≤
      (∫ s in (0 : ℝ)..t, ℓR s) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ (hℓR_iv.mul_const _)
    refine Eventually.of_forall fun s hs ↦ ?_
    have hγs : γ s ∈ Ξ := hγ_mem s ⟨hs.1.le, hs.2⟩
    simpa only [sub_self, norm_zero, zero_add] using
      hR_lip s ⟨hs.1.le, hs.2.trans ht.2⟩ (γ s) hγs (γ s) hγs x₁ x₂ y₁ y₂
  have hF_le : ‖F t (γ t) x₁ y₁ - F t (γ t) x₂ y₂‖ ≤
      ℓF t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
    have hγt : γ t ∈ Ξ := hγ_mem t ⟨ht.1, le_rfl⟩
    simpa only [sub_self, norm_zero, zero_add] using hF_lip t ht (γ t) hγt (γ t) hγt x₁ x₂ y₁ y₂
  calc ‖secondStageOp R F t γ x₁ y₁ - secondStageOp R F t γ x₂ y₂‖
      ≤ ‖∫ s in (0 : ℝ)..t, (R s (γ s) x₁ y₁ - R s (γ s) x₂ y₂)‖ +
          ‖F t (γ t) x₁ y₁ - F t (γ t) x₂ y₂‖ := by
        rw [secondStageOp_sub_eq ht hγ_meas hγ_mem hY hA1 x₁ x₂ y₁ y₂]
        exact norm_add_le _ _
    _ ≤ (∫ s in (0 : ℝ)..t, ℓR s) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) +
          ℓF t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := add_le_add hR_le hF_le
    _ = (ℓF t + ∫ s in (0 : ℝ)..t, ℓR s) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring

/-- **Unique second-stage VI solvability**: for every $t \in [0, T]$, measurable history path
$\gamma$ taking values in $\Xi$ on $[0, t]$, and state $\mathbf{x}$, the second-stage
variational inequality admits a unique solution. -/
theorem existsUnique_isSecondStageVISol
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (x : EuclideanSpace ℝ (Fin n)) :
    ∃! y, IsSecondStageVISol R F Y t γ x y := by
  obtain ⟨_, _, hY_adm⟩ := isAdmissibleResponseSet_iff.mp hY
  obtain ⟨hY_ne, hY_closed, hY_conv, _⟩ := hY_adm t ht (γ t) (hγ_mem t ⟨ht.1, le_rfl⟩)
  obtain ⟨_, _, _, hmF, _, _⟩ := hasAssumptionA2_iff.mp hA2
  have hstrong_univ := isStronglyMonotoneOperatorOn_secondStageOp ht hγ_meas hγ_mem hY hA1 hA2 x
  simp_rw [isSecondStageVISol_def]
  refine GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hY_ne hY_closed.isComplete hY_conv hmF
    (le_max_left mF (ℓF t + ∫ s in (0 : ℝ)..t, ℓR s))
    (fun y₁ _ y₂ _ ↦ hstrong_univ y₁ trivial y₂ trivial) fun y₁ _ y₂ _ ↦ ?_
  have hlip := norm_secondStageOp_sub_le ht hγ_meas hγ_mem hY hA1 hA2 x x y₁ y₂
  rw [sub_self, norm_zero, zero_add] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_right (le_max_right mF _) (norm_nonneg _))

/-- Under `IsAdmissibleResponseSet` and `HasAssumptionA1`–`HasAssumptionA2`,
`secondStageSol R F Y t γ x` solves the second-stage VI. -/
theorem isSecondStageVISol_secondStageSol
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (x : EuclideanSpace ℝ (Fin n)) :
    IsSecondStageVISol R F Y t γ x (secondStageSol R F Y t γ x) :=
  isSecondStageVISol_secondStageSol_of_existsUnique
    (existsUnique_isSecondStageVISol ht hγ_meas hγ_mem hY hA1 hA2 x)

/-- Characterization of second-stage VI solutions: `y` solves the second-stage VI iff
`y = secondStageSol R F Y t γ x`. -/
theorem isSecondStageVISol_iff_eq_secondStageSol
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    IsSecondStageVISol R F Y t γ x y ↔ y = secondStageSol R F Y t γ x :=
  ⟨eq_secondStageSol_of_existsUnique
      (existsUnique_isSecondStageVISol ht hγ_meas hγ_mem hY hA1 hA2 x),
    fun h ↦ h ▸ isSecondStageVISol_secondStageSol ht hγ_meas hγ_mem hY hA1 hA2 x⟩

/-- Membership of `secondStageSol R F Y t γ x` in the feasible set `Y t (γ t)`. -/
theorem secondStageSol_mem
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (x : EuclideanSpace ℝ (Fin n)) :
    secondStageSol R F Y t γ x ∈ Y t (γ t) :=
  (isSecondStageVISol_iff.mp
    (isSecondStageVISol_secondStageSol ht hγ_meas hγ_mem hY hA1 hA2 x)).1

/-- Uniform compact-envelope membership `secondStageSol R F Y t γ x ∈ YBar`. -/
theorem secondStageSol_mem_YBar
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (x : EuclideanSpace ℝ (Fin n)) :
    secondStageSol R F Y t γ x ∈ YBar :=
  ((isAdmissibleResponseSet_iff.mp hY).2.2 t ht (γ t) (hγ_mem t ⟨ht.1, le_rfl⟩)).2.2.2
    (secondStageSol_mem ht hγ_meas hγ_mem hY hA1 hA2 x)

/-- **Second-stage state-Lipschitz bound**: for fixed $t \in [0, T]$ and history path $\gamma$,
`x ↦ secondStageSol R F Y t γ x` is Lipschitz continuous with modulus
`kappaY ℓR ℓF mF t = (ℓF t + ∫ s in 0..t, ℓR s) / mF`. -/
theorem norm_secondStageSol_sub_le
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖secondStageSol R F Y t γ x₁ - secondStageSol R F Y t γ x₂‖ ≤
      kappaY ℓR ℓF mF t * ‖x₁ - x₂‖ := by
  obtain ⟨_, _, _, hmF, _, _⟩ := hasAssumptionA2_iff.mp hA2
  rw [kappaY_def]
  refine GameTheory.norm_sub_le_of_isParametricVISol_of_stronglyMonotone (S := Set.univ) hmF
    (fun x _ ↦ isSecondStageVISol_def R F Y t γ x _ ▸
      isSecondStageVISol_secondStageSol ht hγ_meas hγ_mem hY hA1 hA2 x)
    (fun x _ y₁ _ y₂ _ ↦
      isStronglyMonotoneOperatorOn_secondStageOp ht hγ_meas hγ_mem hY hA1 hA2 x
        y₁ trivial y₂ trivial)
    (fun z₁ _ z₂ _ y _ ↦ ?_) trivial trivial
  simpa only [sub_self, norm_zero, add_zero] using
    norm_secondStageOp_sub_le ht hγ_meas hγ_mem hY hA1 hA2 z₁ z₂ y y

end SecondStagePathwise

/-! ### Gap Function and Joint Measurability of Second-Stage Response (Lemma 1, Part 2) -/

section SecondStageMeasurability

variable {ℓ n m : ℕ}

/-- Stampacchia gap function
$g(t, \gamma, \mathbf{x}, \mathbf{y}) := \sup_{\mathbf{z} \in \mathcal{Y}(t, \gamma(t))}
\langle \Psi(t, \gamma, \mathbf{x}, \mathbf{y}), \mathbf{y} - \mathbf{z} \rangle$
characterizing second-stage VI solutions. -/
noncomputable def secondStageGap
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (t : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun z ↦ inner ℝ (secondStageOp R F t γ x y) (y - z)) '' Y t (γ t))

/-- Definitional unfolding of `secondStageGap`. -/
lemma secondStageGap_def
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (t : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    secondStageGap R F Y t γ x y =
      sSup ((fun z ↦ inner ℝ (secondStageOp R F t γ x y) (y - z)) '' Y t (γ t)) := by
  rfl

private lemma bddAbove_secondStageGap_image
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : Bornology.IsBounded K)
    (v y : EuclideanSpace ℝ (Fin m)) :
    BddAbove ((fun z ↦ inner ℝ v (y - z)) '' K) := by
  obtain ⟨C, hC⟩ := hK.exists_norm_le
  refine ⟨‖v‖ * (‖y‖ + max C 0), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 : ‖y - z‖ ≤ ‖y‖ + max C 0 :=
    (norm_sub_le y z).trans (by linarith [(hC z hz).trans (le_max_left C 0)])
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg v))

/-- Nonnegativity of `secondStageGap` on bounded feasible sets for `y ∈ Y t (γ t)`. -/
theorem secondStageGap_nonneg
    {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
    {t : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin ℓ)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hbdd : Bornology.IsBounded (Y t (γ t))) (hy : y ∈ Y t (γ t)) :
    0 ≤ secondStageGap R F Y t γ x y := by
  rw [secondStageGap_def]
  exact le_csSup (bddAbove_secondStageGap_image hbdd _ y) ⟨y, hy, by simp⟩

/-- On a bounded feasible set `Y t (γ t)`, a point `y ∈ Y t (γ t)` satisfies
`secondStageGap R F Y t γ x y = 0` if and only if it solves the second-stage VI. -/
theorem secondStageGap_eq_zero_iff
    {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
    {t : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin ℓ)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hbdd : Bornology.IsBounded (Y t (γ t))) (hy : y ∈ Y t (γ t)) :
    secondStageGap R F Y t γ x y = 0 ↔ IsSecondStageVISol R F Y t γ x y := by
  rw [isSecondStageVISol_iff]
  refine ⟨fun hgap ↦ ⟨hy, fun z hz ↦ ?_⟩, fun ⟨_, hvi⟩ ↦ ?_⟩
  · rw [secondStageGap_def] at hgap
    have hle : inner ℝ (secondStageOp R F t γ x y) (y - z) ≤ 0 :=
      hgap ▸ le_csSup (bddAbove_secondStageGap_image hbdd _ y) ⟨z, hz, rfl⟩
    rw [show y - z = -(z - y) by abel, inner_neg_right] at hle
    linarith
  · refine le_antisymm ?_ (secondStageGap_nonneg hbdd hy)
    rw [secondStageGap_def]
    refine csSup_le ⟨0, y, hy, by simp⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    have hle := hvi z hz
    rw [show y - z = -(z - y) by abel, inner_neg_right]
    linarith

section MeasurabilityProofs

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {T : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
  {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
  {YBar : Set (EuclideanSpace ℝ (Fin m))}
  {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {ℓR ℓF : ℝ → ℝ} {mF : ℝ} {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)}

private lemma continuous_secondStageGap
    {t : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin ℓ)}
    (ht : t ∈ Set.Icc 0 T) (hγ_meas : Measurable γ) (hγ_mem : ∀ s ∈ Set.Icc 0 t, γ s ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun y ↦ secondStageGap R F Y t γ x y) := by
  obtain ⟨hYBar_comp, _, hY_adm⟩ := isAdmissibleResponseSet_iff.mp hY
  obtain ⟨_, hK_closed, _, hK_sub⟩ := hY_adm t ht (γ t) (hγ_mem t ⟨ht.1, le_rfl⟩)
  have hK_comp : IsCompact (Y t (γ t)) := hYBar_comp.of_isClosed_subset hK_closed hK_sub
  let L_op := max 0 (ℓF t + ∫ s in (0 : ℝ)..t, ℓR s)
  have hop_cont : Continuous (secondStageOp R F t γ x) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_op) fun y₁ y₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_left _ _)]
    have h := norm_secondStageOp_sub_le ht hγ_meas hγ_mem hY hA1 hA2 x x y₁ y₂
    rw [sub_self, norm_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  simp_rw [secondStageGap_def]
  exact hK_comp.continuous_sSup
    ((hop_cont.comp continuous_fst).inner (continuous_fst.sub continuous_snd))

private lemma measurable_secondStageOp_prod
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 : HasAssumptionA2 T Ξ F ℓF mF) :
    Measurable (fun w : (Set.Icc (0 : ℝ) T × Ω) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      secondStageOp R F w.1.1.1 (historyPath ξ w.1.1.1 w.1.2) w.2.1 w.2.2) := by
  let W := (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  let domRF := Set.Ici (0 : ℝ) ×ˢ Ξ ×ˢ
    (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
  have hξ_prod : Measurable (fun u : Set.Icc (0 : ℝ) T × Ω ↦ ξ u.1.1.toNNReal u.2) :=
    measurable_historyPath_prod hξ T
  have hF_meas : Measurable (fun w : W ↦
      F w.1.1.1 (historyPath ξ w.1.1.1 w.1.2 w.1.1.1) w.2.1 w.2.2) := by
    have hmap : Measurable (fun w : W ↦
        (⟨(w.1.1.1, ξ w.1.1.1.toNNReal w.1.2, w.2.1, w.2.2),
          ⟨w.1.1.2.1, hξ_mem w.1.1.1 w.1.1.2 w.1.2, trivial, trivial⟩⟩ : domRF)) :=
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).prodMk
        ((hξ_prod.comp measurable_fst).prodMk measurable_snd)).subtype_mk
    have heq : (fun w : W ↦ F w.1.1.1 (historyPath ξ w.1.1.1 w.1.2 w.1.1.1) w.2.1 w.2.2) =
        (domRF.domRestrict (fun p ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2)) ∘
          fun w : W ↦ ⟨(w.1.1.1, ξ w.1.1.1.toNNReal w.1.2, w.2.1, w.2.2),
            ⟨w.1.1.2.1, hξ_mem w.1.1.1 w.1.1.2 w.1.2, trivial, trivial⟩⟩ := by
      funext w; simp
    rw [heq]
    exact (continuousOn_iff_continuous_domRestrict.mp
      (hasAssumptionA2_iff.mp hA2).1).measurable.comp hmap
  let A : Set (ℝ × W) := {p | p.1 ∈ Set.Icc (0 : ℝ) T ∧ 0 < p.1 ∧ p.1 ≤ p.2.1.1.1}
  have hA_meas : MeasurableSet A :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((isOpen_Ioi.measurableSet.preimage measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_subtype_coe.comp
          (measurable_fst.comp (measurable_fst.comp measurable_snd)))))
  have hgA : Measurable (fun p : A ↦ R p.1.1 (ξ p.1.1.toNNReal p.1.2.1.2)
      p.1.2.2.1 p.1.2.2.2) := by
    have hpairA : Measurable (fun p : A ↦
        ((⟨p.1.1, p.2.1⟩ : Set.Icc (0 : ℝ) T), p.1.2.1.2)) :=
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)))
    have hξA : Measurable (fun p : A ↦ ξ p.1.1.toNNReal p.1.2.1.2) := hξ_prod.comp hpairA
    have hmap : Measurable (fun p : A ↦
        (⟨(p.1.1, ξ p.1.1.toNNReal p.1.2.1.2, p.1.2.2.1, p.1.2.2.2),
          ⟨p.2.1.1, hξ_mem p.1.1 p.2.1 p.1.2.1.2, trivial, trivial⟩⟩ : domRF)) :=
      ((measurable_fst.comp measurable_subtype_coe).prodMk (hξA.prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)))).subtype_mk
    exact (continuousOn_iff_continuous_domRestrict.mp
      (hasAssumptionA1_iff.mp hA1).1).measurable.comp hmap
  classical
  let kernel : ℝ → W → EuclideanSpace ℝ (Fin m) :=
    curry (fun a : ℝ × W ↦
      if ha : a ∈ A then R a.1 (ξ a.1.toNNReal a.2.1.2) a.2.2.1 a.2.2.2 else 0)
  have hkern_meas : Measurable (uncurry kernel) := by
    simpa only [kernel, uncurry_curry] using measurable_dite_zero hA_meas hgA
  have hint_meas : Measurable (fun w : W ↦ ∫ s, kernel s w ∂volume) :=
    (hkern_meas.stronglyMeasurable.integral_prod_left (μ := volume)).measurable
  have hsum : (fun w : W ↦ secondStageOp R F w.1.1.1 (historyPath ξ w.1.1.1 w.1.2) w.2.1 w.2.2) =
      fun w : W ↦ (∫ s, kernel s w ∂volume) +
        F w.1.1.1 (historyPath ξ w.1.1.1 w.1.2 w.1.1.1) w.2.1 w.2.2 := by
    funext w
    rw [secondStageOp_def, intervalIntegral.integral_of_le w.1.1.2.1,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Ioc 0 w.1.1.1
    · have hsA : (s, w) ∈ A := ⟨⟨hs.1.le, hs.2.trans w.1.1.2.2⟩, hs.1, hs.2⟩
      simp [kernel, hs, hsA, historyPath_apply_of_le ξ hs.2]
    · have hsA : (s, w) ∉ A := fun h ↦ hs ⟨h.2.1, h.2.2⟩
      simp [kernel, hs, hsA]
  rw [hsum]
  exact hint_meas.add hF_meas

private lemma measurable_secondStageSol_of_factor
    {Z : Type*} [MeasurableSpace Z] {π : Z → Set.Icc (0 : ℝ) T × Ω} (hπ : Measurable π)
    (hEffros : MeasureTheory.IsEffrosMeasurable
      (fun z : Z ↦ Y (π z).1.1 (ξ (π z).1.1.toNNReal (π z).2)))
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) :
    Measurable (fun p : Z × EuclideanSpace ℝ (Fin n) ↦
      secondStageSol R F Y (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2) p.2) := by
  let ΦZ : Z → Set (EuclideanSpace ℝ (Fin m)) :=
    fun z ↦ Y (π z).1.1 (ξ (π z).1.1.toNNReal (π z).2)
  obtain ⟨hYBar_comp, _, hY_adm⟩ := isAdmissibleResponseSet_iff.mp hY
  have hΦ_adm : ∀ z : Z, (ΦZ z).Nonempty ∧ IsClosed (ΦZ z) ∧ Convex ℝ (ΦZ z) ∧ ΦZ z ⊆ YBar :=
    fun z ↦ hY_adm (π z).1.1 (π z).1.2 _ (hξ_mem (π z).1.1 (π z).1.2 (π z).2)
  obtain ⟨σ, hσ_meas, hσ_mem, hσ_dense⟩ := MeasureTheory.exists_castaing_seq
    (fun z ↦ (hΦ_adm z).1) (fun z ↦ (hΦ_adm z).2.1) hEffros
  have hop_meas := measurable_secondStageOp_prod hξ hξ_mem hA1 hA2
  let M : (Z × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p y ↦ max (Metric.infDist y (ΦZ p.1))
      (secondStageGap R F Y (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2) p.2 y)
  have hM_meas : ∀ y : EuclideanSpace ℝ (Fin m), Measurable (fun p ↦ M p y) := by
    intro y
    have hdist_eq : (fun p : Z × EuclideanSpace ℝ (Fin n) ↦ Metric.infDist y (ΦZ p.1)) =
        fun p ↦ ⨅ k : ℕ, dist y (σ k p.1) := by
      funext p
      rw [hσ_dense p.1, Metric.infDist_closure, Metric.infDist_eq_iInf]
      have hbdd : BddBelow (Set.range fun k : ℕ ↦ dist y (σ k p.1)) :=
        ⟨0, by rintro _ ⟨k, rfl⟩; exact dist_nonneg⟩
      have hbdd_sub : BddBelow (Set.range fun w : ↥(Set.range fun k ↦ σ k p.1) ↦ dist y w.1) :=
        ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩
      refine le_antisymm
        (le_ciInf fun k ↦ ciInf_le hbdd_sub ⟨σ k p.1, ⟨k, rfl⟩⟩)
        (le_ciInf fun w ↦ ?_)
      rcases w.2 with ⟨k, hk⟩
      exact hk ▸ ciInf_le hbdd k
    have hdist_meas : Measurable (fun p : Z × EuclideanSpace ℝ (Fin n) ↦
        Metric.infDist y (ΦZ p.1)) := by
      rw [hdist_eq]
      exact Measurable.iInf fun k ↦ continuous_dist.measurable.comp
        (measurable_const.prodMk ((hσ_meas k).comp measurable_fst))
    have hgap_eq : (fun p : Z × EuclideanSpace ℝ (Fin n) ↦
        secondStageGap R F Y (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2) p.2 y) =
        fun p ↦ ⨆ k : ℕ, inner ℝ
          (secondStageOp R F (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2) p.2 y)
          (y - σ k p.1) := by
      funext p
      rw [secondStageGap_def, historyPath_apply_self]
      change sSup ((fun z ↦ inner ℝ _ (y - z)) '' ΦZ p.1) = _
      let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ inner ℝ
        (secondStageOp R F (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2) p.2 y) (y - z)
      have hφ_cont : Continuous φ := continuous_const.inner (continuous_const.sub continuous_id)
      have hbdd_Φ : BddAbove (φ '' ΦZ p.1) :=
        bddAbove_secondStageGap_image (hYBar_comp.isBounded.subset (hΦ_adm p.1).2.2.2) _ y
      have hbdd_seq : BddAbove (Set.range fun k : ℕ ↦ φ (σ k p.1)) :=
        hbdd_Φ.mono (by rintro _ ⟨k, rfl⟩; exact ⟨σ k p.1, hσ_mem k p.1, rfl⟩)
      refine le_antisymm ?_ (ciSup_le fun k ↦ le_csSup hbdd_Φ ⟨σ k p.1, hσ_mem k p.1, rfl⟩)
      refine csSup_le ⟨φ (σ 0 p.1), σ 0 p.1, hσ_mem 0 p.1, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [hσ_dense p.1] at hw
      exact isClosed_Iic.closure_subset_iff.mpr
        (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact le_ciSup hbdd_seq k)
        (image_closure_subset_closure_image hφ_cont ⟨w, hw, rfl⟩)
    have hgap_meas : Measurable (fun p : Z × EuclideanSpace ℝ (Fin n) ↦
        secondStageGap R F Y (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2) p.2 y) := by
      rw [hgap_eq]
      have hop_y : Measurable (fun p : Z × EuclideanSpace ℝ (Fin n) ↦
          secondStageOp R F (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2) p.2 y) :=
        hop_meas.comp ((hπ.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
      exact Measurable.iSup fun k ↦ Continuous.measurable2 continuous_inner hop_y
        (measurable_const.sub ((hσ_meas k).comp measurable_fst))
    exact hdist_meas.max hgap_meas
  have hγ_ok : ∀ z : Z, Measurable (historyPath ξ (π z).1.1 (π z).2) ∧
      ∀ s ∈ Set.Icc 0 (π z).1.1, historyPath ξ (π z).1.1 (π z).2 s ∈ Ξ := fun z ↦
    ⟨measurable_historyPath hξ (π z).1.1 (π z).2, fun s hs ↦ by
      rw [historyPath_apply_of_le ξ hs.2]
      exact hξ_mem s ⟨hs.1, hs.2.trans (π z).1.2.2⟩ (π z).2⟩
  have hM_cont : ∀ p : Z × EuclideanSpace ℝ (Fin n), Continuous (M p) := fun p ↦
    (Metric.continuous_infDist_pt (s := ΦZ p.1)).max
      (continuous_secondStageGap (π p.1).1.2 (hγ_ok p.1).1 (hγ_ok p.1).2 hY hA1 hA2 p.2)
  let yStar : Z × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ secondStageSol R F Y (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2) p.2
  have hM_nonneg : ∀ p y, 0 ≤ M p y := fun _ _ ↦ Metric.infDist_nonneg.trans (le_max_left _ _)
  have hM_zero_iff : ∀ p y, M p y = 0 ↔ y = yStar p := by
    intro p y
    have hK_bdd : Bornology.IsBounded
        (Y (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2 (π p.1).1.1)) := by
      rw [historyPath_apply_self]
      exact hYBar_comp.isBounded.subset (hΦ_adm p.1).2.2.2
    refine ⟨fun h0 ↦ ?_, fun hy ↦ ?_⟩
    · have hd0 : Metric.infDist y (ΦZ p.1) = 0 :=
        le_antisymm ((le_max_left _ _).trans h0.le) Metric.infDist_nonneg
      have hy_mem : y ∈ ΦZ p.1 :=
        ((hΦ_adm p.1).2.1.mem_iff_infDist_zero (hΦ_adm p.1).1).mpr hd0
      have hy_mem' : y ∈ Y (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2 (π p.1).1.1) := by
        rwa [historyPath_apply_self]
      have hg0 : secondStageGap R F Y (π p.1).1.1
          (historyPath ξ (π p.1).1.1 (π p.1).2) p.2 y = 0 :=
        le_antisymm ((le_max_right _ _).trans h0.le) (secondStageGap_nonneg hK_bdd hy_mem')
      exact (isSecondStageVISol_iff_eq_secondStageSol (π p.1).1.2
        (hγ_ok p.1).1 (hγ_ok p.1).2 hY hA1 hA2).mp ((secondStageGap_eq_zero_iff hK_bdd hy_mem').mp
          hg0)
    · subst hy
      have hy_mem' : yStar p ∈
          Y (π p.1).1.1 (historyPath ξ (π p.1).1.1 (π p.1).2 (π p.1).1.1) :=
        secondStageSol_mem (π p.1).1.2 (hγ_ok p.1).1 (hγ_ok p.1).2 hY hA1 hA2 p.2
      have hy_mem : yStar p ∈ ΦZ p.1 := by rwa [historyPath_apply_self] at hy_mem'
      have hd0 : Metric.infDist (yStar p) (ΦZ p.1) = 0 :=
        ((hΦ_adm p.1).2.1.mem_iff_infDist_zero (hΦ_adm p.1).1).mp hy_mem
      have hg0 : secondStageGap R F Y (π p.1).1.1
          (historyPath ξ (π p.1).1.1 (π p.1).2) p.2 (yStar p) = 0 :=
        (secondStageGap_eq_zero_iff hK_bdd hy_mem').mpr
          (isSecondStageVISol_secondStageSol (π p.1).1.2 (hγ_ok p.1).1 (hγ_ok p.1).2
            hY hA1 hA2 p.2)
      simp [M, hd0, hg0]
  have hclosed_pre : ∀ C : Set (EuclideanSpace ℝ (Fin m)), IsClosed C →
      MeasurableSet (yStar ⁻¹' C) := by
    intro C hC
    let K := C ∩ YBar
    have hK_comp : IsCompact K := hYBar_comp.inter_left hC
    have hpre_K : yStar ⁻¹' C = yStar ⁻¹' K := by
      ext p
      simp only [mem_preimage, K, mem_inter_iff]
      exact ⟨fun h ↦ ⟨h, secondStageSol_mem_YBar (π p.1).1.2
        (hγ_ok p.1).1 (hγ_ok p.1).2 hY hA1 hA2 p.2⟩, And.left⟩
    rw [hpre_K]
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · simp [hK_emp]
    · have : Nonempty K := hK_ne.to_subtype
      obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
      have heq : yStar ⁻¹' K =
          ⋂ j : ℕ, ⋃ k : ℕ, {p | M p (d k).1 < 1 / ((j : ℝ) + 1)} := by
        ext p
        simp only [mem_preimage, mem_iInter, mem_iUnion, mem_ofPred_eq]
        refine ⟨fun hp j ↦ ?_, fun hp ↦ ?_⟩
        · have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
          have hM0 : M p (yStar p) = 0 := (hM_zero_iff p (yStar p)).mpr rfl
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
            (hM_cont p).continuousAt (1 / ((j : ℝ) + 1)) hpos
          obtain ⟨k, hk⟩ := hd.exists_dist_lt ⟨yStar p, hp⟩ hδ
          refine ⟨k, ?_⟩
          have hdist : dist (d k).1 (yStar p) < δ := by
            simpa [Subtype.dist_eq, dist_comm] using hk
          have hlt := hball hdist
          rw [hM0, Real.dist_eq, sub_zero, abs_of_nonneg (hM_nonneg p _)] at hlt
          exact hlt
        · obtain ⟨w₀, hw₀K, hw₀_min⟩ := hK_comp.exists_isMinOn hK_ne (hM_cont p).continuousOn
          have hw₀_le : ∀ j : ℕ, M p w₀ ≤ 1 / ((j : ℝ) + 1) := fun j ↦ by
            obtain ⟨k, hk⟩ := hp j
            exact (hw₀_min (d k).2).trans hk.le
          have htend : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hw₀_zero : M p w₀ = 0 :=
            le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hw₀_le)
              (hM_nonneg p w₀)
          rwa [← (hM_zero_iff p w₀).mp hw₀_zero]
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun k ↦
        (hM_meas (d k).1) isOpen_Iio.measurableSet
  rw [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin m)), borel_eq_generateFrom_isClosed]
  exact measurable_generateFrom fun C hC ↦ hclosed_pre C hC

/-- **Joint measurability under Effros measurability**: when `(t, ω) ↦ Y t (ξ t ω)` is Effros
measurable on `Set.Icc 0 T × Ω`, `(t, ω, x) ↦ secondStageSol R F Y t (historyPath ξ t ω) x` is
jointly Borel measurable. -/
theorem measurable_secondStageSol_of_isEffrosMeasurable
    (hEffros : MeasureTheory.IsEffrosMeasurable
      (fun p : Set.Icc (0 : ℝ) T × Ω ↦ Y p.1.1 (ξ p.1.1.toNNReal p.2)))
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) :
    Measurable (fun p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin n) ↦
      secondStageSol R F Y p.1.1.1 (historyPath ξ p.1.1.1 p.1.2) p.2) :=
  measurable_secondStageSol_of_factor measurable_id hEffros hξ hξ_mem hY hA1 hA2

private lemma isFiniteMeasure_comap_Icc (T : ℝ) :
    IsFiniteMeasure (volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)) := by
  refine ⟨?_⟩
  rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe]
  exact measure_Icc_lt_top

private lemma isEffrosMeasurable_nullMeasurableSpace_of_measurableSet_graph
    (P : Measure Ω) [SFinite P]
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)}) :
    MeasureTheory.IsEffrosMeasurable
      (fun u : NullMeasurableSpace (Set.Icc (0 : ℝ) T × Ω)
          ((volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)).prod P) ↦
        Y u.1.1 (ξ u.1.1.toNNReal u.2)) := by
  let U := Set.Icc (0 : ℝ) T × Ω
  let Em := EuclideanSpace ℝ (Fin m)
  let μU : Measure U := (volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)).prod P
  have : IsFiniteMeasure (volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)) :=
    isFiniteMeasure_comap_Icc T
  let G : Set (U × Em) := {p | p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)}
  let f : U × Em → ℝ := G.indicator (fun _ ↦ (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hGraph
  obtain ⟨q, r, g, hq, hr, hg, hfg⟩ := hf.exists_eq_measurable_comp_prodMap
  have hmem_G : ∀ (u : U) (y : Em), y ∈ Y u.1.1 (ξ u.1.1.toNNReal u.2) ↔ g (q u, r y) = 1 := by
    intro u y
    have hval : f (u, y) = g (q u, r y) := congrFun hfg (u, y)
    rw [← hval]
    by_cases h : (u, y) ∈ G
    · simp only [f, indicator_of_mem h, iff_true]; exact h
    · simp only [f, indicator_of_notMem h, zero_ne_one, iff_false]; exact h
  obtain ⟨ν, _, hμν, _⟩ := exists_isFiniteMeasure_absolutelyContinuous (μ := μU)
  intro V hV
  let W : Set ((ℕ → Bool) × Em) := {p | g (p.1, r p.2) = 1 ∧ p.2 ∈ V}
  have hW : MeasurableSet W :=
    ((hg.comp (measurable_fst.prodMk (hr.comp measurable_snd)))
      (measurableSet_singleton (1 : ℝ))).inter (hV.measurableSet.preimage measurable_snd)
  have hS : AnalyticSet (Prod.fst '' W) := hW.analyticSet_image measurable_fst
  have : IsFiniteMeasure (ν.map q) := Measure.isFiniteMeasure_map ν q
  have hnull_μU : NullMeasurableSet (q ⁻¹' (Prod.fst '' W)) μU :=
    ((hS.nullMeasurableSet (ν.map q)).preimage
      ⟨hq.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩).mono_ac hμν
  change NullMeasurableSet {u : U | (Y u.1.1 (ξ u.1.1.toNNReal u.2) ∩ V).Nonempty} μU
  have heq : {u : U | (Y u.1.1 (ξ u.1.1.toNNReal u.2) ∩ V).Nonempty} =
      q ⁻¹' (Prod.fst '' W) := by
    ext u
    simp only [mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_preimage, mem_image, Prod.exists,
      W, hmem_G]
    exact ⟨fun ⟨y, hg1, hyV⟩ ↦ ⟨q u, y, ⟨hg1, hyV⟩, rfl⟩,
      fun ⟨_, y, ⟨hg1, hyV⟩, hqu⟩ ↦ ⟨y, hqu ▸ hg1, hyV⟩⟩
  rwa [heq]

/-- **Joint measurability under measurable graph**: under `[SFinite P]` and measurability of
the graph of `(t, ω) ↦ Y t (ξ t ω)`, the second-stage solution mapping
`(t, ω, x) ↦ secondStageSol R F Y t (historyPath ξ t ω) x` is jointly measurable with respect to
the completion of `(volume.comap Subtype.val).prod P` on `Set.Icc 0 T × Ω` and the Borel
$\sigma$-algebra on $\mathbb{R}^n$. -/
theorem measurable_secondStageSol_nullMeasurableSpace
    (P : Measure Ω) [SFinite P]
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) :
    Measurable (fun p : NullMeasurableSpace (Set.Icc (0 : ℝ) T × Ω)
        ((volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)).prod P) ×
          EuclideanSpace ℝ (Fin n) ↦
      secondStageSol R F Y p.1.1.1 (historyPath ξ p.1.1.1 p.1.2) p.2) := by
  have hπ := (measurable_id (α := Set.Icc (0 : ℝ) T × Ω)).nullMeasurable
    (μ := (volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)).prod P).measurable'
  exact measurable_secondStageSol_of_factor hπ
    (isEffrosMeasurable_nullMeasurableSpace_of_measurableSet_graph P hGraph)
    hξ hξ_mem hY hA1 hA2

/-- **Almost-everywhere strong measurability of the second-stage response**: for every fixed
$\mathbf{x} \in \mathbb{R}^n$, `(t, ω) ↦ secondStageSol R F Y t (historyPath ξ t ω) x` is
`AEStronglyMeasurable` with respect to `(volume.comap Subtype.val).prod P`. -/
theorem aestronglyMeasurable_secondStageSol
    (P : Measure Ω) [SFinite P]
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (x : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun p : Set.Icc (0 : ℝ) T × Ω ↦
      secondStageSol R F Y p.1.1 (historyPath ξ p.1.1 p.2) x)
      ((volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)).prod P) := by
  have hnull : NullMeasurable (fun p : Set.Icc (0 : ℝ) T × Ω ↦
      secondStageSol R F Y p.1.1 (historyPath ξ p.1.1 p.2) x)
      ((volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)).prod P) :=
    (measurable_secondStageSol_nullMeasurableSpace P hGraph hξ hξ_mem hY hA1 hA2).comp
      (measurable_id.prodMk (measurable_const (a := x)))
  exact hnull.aemeasurable.aestronglyMeasurable

end MeasurabilityProofs

end SecondStageMeasurability

/-! ### First-Stage Drift Regularity, Invariance, and Existence-Uniqueness (Theorem 2) -/

section FirstStageExistence

private lemma ae_restrict_Icc_of_ae_comap {T : ℝ} {Q : ℝ → Prop}
    (h : ∀ᵐ u : Set.Icc (0 : ℝ) T ∂volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ), Q u.1) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), Q t := by
  obtain ⟨M, hNM, _, hM0⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp h)
  rw [comap_subtype_coe_apply measurableSet_Icc] at hM0
  have hres0 : (volume.restrict (Set.Icc (0 : ℝ) T)) (Subtype.val '' M) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hM0.le)
  filter_upwards [ae_restrict_mem measurableSet_Icc, compl_mem_ae_iff.mpr hres0] with t ht hnot
  by_contra hQt
  exact hnot ⟨⟨t, ht⟩, hNM hQt, rfl⟩

private lemma aestronglyMeasurable_restrict_Icc_of_comap {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {T : ℝ} {f : ℝ → E}
    (hf : AEStronglyMeasurable (fun u : Set.Icc (0 : ℝ) T ↦ f u.1)
      (volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ))) :
    AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  classical
  let f₀ := hf.mk (fun u : Set.Icc (0 : ℝ) T ↦ f u.1)
  let f₀_ext : ℝ → E := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) T then f₀ ⟨t, ht⟩ else 0
  have hsm : StronglyMeasurable f₀_ext :=
    (measurable_dite_zero measurableSet_Icc
      hf.stronglyMeasurable_mk.measurable).stronglyMeasurable
  refine ⟨f₀_ext, hsm, ?_⟩
  have hae_sub : ∀ᵐ u : Set.Icc (0 : ℝ) T ∂volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ),
      f u.1 = f₀_ext u.1 := by
    filter_upwards [hf.ae_eq_mk] with u hu
    simpa only [f₀_ext, u.2, ↓reduceDIte] using hu
  exact ae_restrict_Icc_of_ae_comap hae_sub

section DriftRegularity

variable {ℓ n m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
  {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
  {YBar : Set (EuclideanSpace ℝ (Fin m))}
  {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {ℓR ℓF ℓΦ : ℝ → ℝ} {bΦ : ℝ → EuclideanSpace ℝ (Fin ℓ) → ℝ} {mF : ℝ}
  {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)}

private lemma aestronglyMeasurable_feedback_prod
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ)
    (x : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable
      (fun u : Set.Icc (0 : ℝ) T × Ω ↦
        Φ u.1.1 (ξ u.1.1.toNNReal u.2) x (secondStageSol R F Y u.1.1 (historyPath ξ u.1.1 u.2) x))
      ((volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)).prod P) := by
  let U := Set.Icc (0 : ℝ) T × Ω
  let μU := (volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)).prod P
  let domΦ := Set.Ici (0 : ℝ) ×ˢ Ξ ×ˢ
    (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
  have hy_null : Measurable (fun u : NullMeasurableSpace U μU ↦
      secondStageSol R F Y u.1.1 (historyPath ξ u.1.1 u.2) x) :=
    (measurable_secondStageSol_nullMeasurableSpace P hGraph hξ hξ_mem hY hA1 hA2).comp
      (measurable_id.prodMk measurable_const)
  have hπ := (measurable_id (α := U)).nullMeasurable (μ := μU).measurable'
  have hmap : Measurable (fun u : NullMeasurableSpace U μU ↦
      (⟨(u.1.1, ξ u.1.1.toNNReal u.2, x,
          secondStageSol R F Y u.1.1 (historyPath ξ u.1.1 u.2) x),
        ⟨u.1.2.1, hξ_mem u.1.1 u.1.2 u.2, trivial, trivial⟩⟩ : domΦ)) :=
    ((measurable_subtype_coe.comp (measurable_fst.comp hπ)).prodMk
      (((measurable_historyPath_prod hξ T).comp hπ).prodMk
        (measurable_const.prodMk hy_null))).subtype_mk
  have hΦ_null : NullMeasurable (fun u : U ↦
      Φ u.1.1 (ξ u.1.1.toNNReal u.2) x
        (secondStageSol R F Y u.1.1 (historyPath ξ u.1.1 u.2) x)) μU :=
    (continuousOn_iff_continuous_domRestrict.mp
      (hasAssumptionA3_iff.mp hA3).1).measurable.comp hmap
  exact hΦ_null.aemeasurable.aestronglyMeasurable

private lemma ae_forall_integrable_feedback
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun ω ↦
        Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x)) P := by
  obtain ⟨_, _, hℓΦ_nn, hΦ_lip, hbΦ_le, hbΦ_int, _⟩ := hasAssumptionA3_iff.mp hA3
  obtain ⟨hYBar_comp, _, _⟩ := isAdmissibleResponseSet_iff.mp hY
  obtain ⟨M_Y, hMY⟩ := hYBar_comp.isBounded.exists_norm_le
  obtain ⟨xSeq, hxSeq⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin n))
  have hae_seq : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), ∀ k : ℕ,
      AEStronglyMeasurable (fun ω ↦
        Φ t (ξ t.toNNReal ω) (xSeq k)
          (secondStageSol R F Y t (historyPath ξ t ω) (xSeq k))) P :=
    ae_all_iff.mpr fun k ↦ ae_restrict_Icc_of_ae_comap
      (aestronglyMeasurable_feedback_prod P hGraph hξ hξ_mem hY hA1 hA2 hA3 (xSeq k)).prodMk_left
  filter_upwards [hae_seq, hbΦ_int, ae_restrict_mem measurableSet_Icc] with t ht_meas htb ht x
  have hγ_ok : ∀ ω, Measurable (historyPath ξ t ω) ∧
      ∀ s ∈ Set.Icc 0 t, historyPath ξ t ω s ∈ Ξ := fun ω ↦
    ⟨measurable_historyPath hξ t ω, fun s hs ↦ by
      rw [historyPath_apply_of_le ξ hs.2]
      exact hξ_mem s ⟨hs.1, hs.2.trans ht.2⟩ ω⟩
  choose kSub hkSub using fun j : ℕ ↦
    hxSeq.exists_dist_lt x (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
  have hx_tend : Tendsto (fun j ↦ ‖xSeq (kSub j) - x‖) atTop (𝓝 0) := by
    have htend_inv : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) htend_inv
    simpa only [dist_eq_norm, norm_sub_rev] using (hkSub j).le
  have hΦ_tend : ∀ ω, Tendsto (fun j ↦ Φ t (ξ t.toNNReal ω) (xSeq (kSub j))
      (secondStageSol R F Y t (historyPath ξ t ω) (xSeq (kSub j)))) atTop
      (𝓝 (Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x))) := by
    intro ω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (by simpa only [mul_zero] using
        hx_tend.const_mul (ℓΦ t * (1 + kappaY ℓR ℓF mF t)))
    have hξt : ξ t.toNNReal ω ∈ Ξ := hξ_mem t ht ω
    have hy_lip := norm_secondStageSol_sub_le ht (hγ_ok ω).1 (hγ_ok ω).2 hY hA1 hA2
      (xSeq (kSub j)) x
    have hΦ_d := hΦ_lip t ht _ hξt _ hξt (xSeq (kSub j)) x
      (secondStageSol R F Y t (historyPath ξ t ω) (xSeq (kSub j)))
      (secondStageSol R F Y t (historyPath ξ t ω) x)
    rw [sub_self, norm_zero, zero_add] at hΦ_d
    calc ‖Φ t (ξ t.toNNReal ω) (xSeq (kSub j))
            (secondStageSol R F Y t (historyPath ξ t ω) (xSeq (kSub j))) -
          Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x)‖
        ≤ ℓΦ t * (‖xSeq (kSub j) - x‖ +
            kappaY ℓR ℓF mF t * ‖xSeq (kSub j) - x‖) :=
          hΦ_d.trans (mul_le_mul_of_nonneg_left
            (add_le_add_right hy_lip _) (hℓΦ_nn t ht))
      _ = ℓΦ t * (1 + kappaY ℓR ℓF mF t) * ‖xSeq (kSub j) - x‖ := by ring
  have haesm_x : AEStronglyMeasurable (fun ω ↦
      Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j ↦ ht_meas (kSub j))
      (Eventually.of_forall hΦ_tend)
  refine (htb.add (integrable_const (ℓΦ t * (‖x‖ + max M_Y 0)))).mono' haesm_x
    (Eventually.of_forall fun ω ↦ ?_)
  have hξt : ξ t.toNNReal ω ∈ Ξ := hξ_mem t ht ω
  have hy_mem := secondStageSol_mem_YBar ht (hγ_ok ω).1 (hγ_ok ω).2 hY hA1 hA2 x
  have hy_norm : ‖secondStageSol R F Y t (historyPath ξ t ω) x‖ ≤ max M_Y 0 :=
    (hMY _ hy_mem).trans (le_max_left M_Y 0)
  have h0 : ‖Φ t (ξ t.toNNReal ω) 0 0‖ ≤ bΦ t (ξ t.toNNReal ω) := (hbΦ_le t ht _ hξt).2
  have h1 : ‖Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x) -
      Φ t (ξ t.toNNReal ω) 0 0‖ ≤ ℓΦ t * (‖x‖ + max M_Y 0) := by
    have hd := hΦ_lip t ht _ hξt _ hξt x 0
      (secondStageSol R F Y t (historyPath ξ t ω) x) 0
    simp only [sub_self, norm_zero, zero_add, sub_zero] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (by linarith) (hℓΦ_nn t ht))
  calc ‖Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x)‖
      = ‖Φ t (ξ t.toNNReal ω) 0 0 +
          (Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x) -
            Φ t (ξ t.toNNReal ω) 0 0)‖ := by abel_nf
    _ ≤ ‖Φ t (ξ t.toNNReal ω) 0 0‖ +
          ‖Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x) -
            Φ t (ξ t.toNNReal ω) 0 0‖ := norm_add_le _ _
    _ ≤ bΦ t (ξ t.toNNReal ω) + ℓΦ t * (‖x‖ + max M_Y 0) := add_le_add h0 h1

/-- **Almost-everywhere feedback integrability (constant state)**: for every $\mathbf{x}$,
$\omega \mapsto \Phi(t, \bm{\xi}_t(\omega), \mathbf{x}, \mathbf{y}(t, \bm{\xi}_{\cdot\wedge t},
\mathbf{x}))$ is $P$-integrable for a.e. $t \in [0, T]$. -/
theorem ae_integrable_feedback
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      Integrable (fun ω ↦
        Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x)) P :=
  (ae_forall_integrable_feedback P hGraph hξ hξ_mem hY hA1 hA2 hA3).mono fun _ ht ↦ ht x

/-- **Almost-everywhere feedback integrability along a state trajectory**: for any trajectory
`x : ℝ → EuclideanSpace ℝ (Fin n)`, $\omega \mapsto \Phi(t, \bm{\xi}_t(\omega), x(t),
\mathbf{y}(t, \bm{\xi}_{\cdot\wedge t}, x(t)))$ is $P$-integrable for a.e. $t \in [0, T]$. -/
theorem ae_integrable_feedback_comp
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      Integrable (fun ω ↦
        Φ t (ξ t.toNNReal ω) (x t) (secondStageSol R F Y t (historyPath ξ t ω) (x t))) P :=
  (ae_forall_integrable_feedback P hGraph hξ hξ_mem hY hA1 hA2 hA3).mono fun t ht ↦ ht (x t)

/-- **Expected drift Lipschitz estimate (`bar_phi_estimate`)**: for a.e. $t \in [0, T]$ and all
$\mathbf{x}_1, \mathbf{x}_2 \in \mathbb{R}^n$, `expectedDrift` is Lipschitz with modulus
$\ell_\Phi(t)(1 + \kappa_Y(t))$. -/
theorem norm_expectedDrift_sub_le
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), ∀ x₁ x₂ : EuclideanSpace ℝ (Fin n),
      ‖expectedDrift P R F Φ Y ξ t x₁ - expectedDrift P R F Φ Y ξ t x₂‖ ≤
        ℓΦ t * (1 + kappaY ℓR ℓF mF t) * ‖x₁ - x₂‖ := by
  obtain ⟨_, _, hℓΦ_nn, hΦ_lip, _, _, _⟩ := hasAssumptionA3_iff.mp hA3
  filter_upwards [ae_forall_integrable_feedback P hGraph hξ hξ_mem hY hA1 hA2 hA3,
    ae_restrict_mem measurableSet_Icc] with t ht_int ht x₁ x₂
  rw [expectedDrift_def, expectedDrift_def, ← integral_sub (ht_int x₁) (ht_int x₂)]
  let C := ℓΦ t * (1 + kappaY ℓR ℓF mF t) * ‖x₁ - x₂‖
  have hpt : ∀ ω, ‖Φ t (ξ t.toNNReal ω) x₁ (secondStageSol R F Y t (historyPath ξ t ω) x₁) -
      Φ t (ξ t.toNNReal ω) x₂ (secondStageSol R F Y t (historyPath ξ t ω) x₂)‖ ≤ C := by
    intro ω
    have hξt : ξ t.toNNReal ω ∈ Ξ := hξ_mem t ht ω
    have hγ_meas := measurable_historyPath hξ t ω
    have hγ_mem : ∀ s ∈ Set.Icc 0 t, historyPath ξ t ω s ∈ Ξ := fun s hs ↦ by
      rw [historyPath_apply_of_le ξ hs.2]
      exact hξ_mem s ⟨hs.1, hs.2.trans ht.2⟩ ω
    have hy_lip := norm_secondStageSol_sub_le ht hγ_meas hγ_mem hY hA1 hA2 x₁ x₂
    have hΦ_d := hΦ_lip t ht _ hξt _ hξt x₁ x₂
      (secondStageSol R F Y t (historyPath ξ t ω) x₁)
      (secondStageSol R F Y t (historyPath ξ t ω) x₂)
    rw [sub_self, norm_zero, zero_add] at hΦ_d
    calc ‖Φ t (ξ t.toNNReal ω) x₁ (secondStageSol R F Y t (historyPath ξ t ω) x₁) -
            Φ t (ξ t.toNNReal ω) x₂ (secondStageSol R F Y t (historyPath ξ t ω) x₂)‖
        ≤ ℓΦ t * (‖x₁ - x₂‖ + kappaY ℓR ℓF mF t * ‖x₁ - x₂‖) :=
          hΦ_d.trans (mul_le_mul_of_nonneg_left (by linarith) (hℓΦ_nn t ht))
      _ = C := by ring
  calc ‖∫ ω, (Φ t (ξ t.toNNReal ω) x₁ (secondStageSol R F Y t (historyPath ξ t ω) x₁) -
          Φ t (ξ t.toNNReal ω) x₂ (secondStageSol R F Y t (historyPath ξ t ω) x₂)) ∂P‖
      ≤ ∫ ω, ‖Φ t (ξ t.toNNReal ω) x₁ (secondStageSol R F Y t (historyPath ξ t ω) x₁) -
          Φ t (ξ t.toNNReal ω) x₂ (secondStageSol R F Y t (historyPath ξ t ω) x₂)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _, C ∂P := integral_mono ((ht_int x₁).sub (ht_int x₂)).norm (integrable_const C) hpt
    _ = C := by simp [integral_const]

/-- **Projected drift Lipschitz estimate (`eq:linear_growth_H_t_x`)**: for a.e. $t \in [0, T]$ and
all $\mathbf{x}_1, \mathbf{x}_2 \in \mathbb{R}^n$, `projectedDrift` is Lipschitz with modulus
$2 + \ell_\Phi(t)(1 + \kappa_Y(t))$. -/
theorem norm_projectedDrift_sub_le
    (hX : IsAdmissibleStateSet X)
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), ∀ x₁ x₂ : EuclideanSpace ℝ (Fin n),
      ‖projectedDrift P X hX R F Φ Y ξ t x₁ - projectedDrift P X hX R F Φ Y ξ t x₂‖ ≤
        (2 + ℓΦ t * (1 + kappaY ℓR ℓF mF t)) * ‖x₁ - x₂‖ := by
  let proj := GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
  have hproj_lip := GameTheory.lipschitzWith_one_hilbertProjection X
    hX.nonempty hX.isClosed.isComplete hX.convex
  filter_upwards [norm_expectedDrift_sub_le P hGraph hξ hξ_mem hY hA1 hA2 hA3] with t ht x₁ x₂
  rw [projectedDrift_def, projectedDrift_def]
  have hp : ‖proj (x₁ - expectedDrift P R F Φ Y ξ t x₁) -
      proj (x₂ - expectedDrift P R F Φ Y ξ t x₂)‖ ≤
      ‖x₁ - x₂‖ + ‖expectedDrift P R F Φ Y ξ t x₁ - expectedDrift P R F Φ Y ξ t x₂‖ := by
    have h1 := hproj_lip.dist_le_mul (x₁ - expectedDrift P R F Φ Y ξ t x₁)
      (x₂ - expectedDrift P R F Φ Y ξ t x₂)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
    calc ‖proj (x₁ - expectedDrift P R F Φ Y ξ t x₁) -
            proj (x₂ - expectedDrift P R F Φ Y ξ t x₂)‖
        ≤ ‖(x₁ - x₂) - (expectedDrift P R F Φ Y ξ t x₁ - expectedDrift P R F Φ Y ξ t x₂)‖ := by
          simpa only [sub_sub_sub_comm] using h1
      _ ≤ ‖x₁ - x₂‖ + ‖expectedDrift P R F Φ Y ξ t x₁ - expectedDrift P R F Φ Y ξ t x₂‖ :=
          norm_sub_le _ _
  calc ‖(proj (x₁ - expectedDrift P R F Φ Y ξ t x₁) - x₁) -
          (proj (x₂ - expectedDrift P R F Φ Y ξ t x₂) - x₂)‖
      = ‖(proj (x₁ - expectedDrift P R F Φ Y ξ t x₁) -
            proj (x₂ - expectedDrift P R F Φ Y ξ t x₂)) - (x₁ - x₂)‖ := by abel_nf
    _ ≤ ‖proj (x₁ - expectedDrift P R F Φ Y ξ t x₁) -
          proj (x₂ - expectedDrift P R F Φ Y ξ t x₂)‖ + ‖x₁ - x₂‖ := norm_sub_le _ _
    _ ≤ 2 * ‖x₁ - x₂‖ + ‖expectedDrift P R F Φ Y ξ t x₁ - expectedDrift P R F Φ Y ξ t x₂‖ := by
          linarith
    _ ≤ 2 * ‖x₁ - x₂‖ + ℓΦ t * (1 + kappaY ℓR ℓF mF t) * ‖x₁ - x₂‖ :=
          add_le_add_right (ht x₁ x₂) _
    _ = (2 + ℓΦ t * (1 + kappaY ℓR ℓF mF t)) * ‖x₁ - x₂‖ := by ring

/-- **$L^1$-Carathéodory-Lipschitz regularity of `projectedDrift`** on $[0, T]$. -/
theorem isCaratheodoryLipschitzOn_projectedDrift
    (hT : 0 ≤ T) (hX : IsAdmissibleStateSet X)
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ)
    (hbeta : IntegrableOn (betaModulus ℓR ℓF ℓΦ mF) (Set.Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (projectedDrift P X hX R F Φ Y ξ) 0 T
      (fun t ↦ 2 + ℓΦ t * (1 + kappaY ℓR ℓF mF t)) := by
  obtain ⟨_, _, _, _, hℓR_nn, _⟩ := hasAssumptionA1_iff.mp hA1
  obtain ⟨_, _, hℓF_nn, hmF, _, _⟩ := hasAssumptionA2_iff.mp hA2
  obtain ⟨_, hℓΦ_int, hℓΦ_nn, hΦ_lip, hbΦ_le, hbΦ_int, hbΦ_E_int⟩ := hasAssumptionA3_iff.mp hA3
  obtain ⟨hYBar_comp, _, _⟩ := isAdmissibleResponseSet_iff.mp hY
  obtain ⟨M_Y, hMY⟩ := hYBar_comp.isBounded.exists_norm_le
  obtain ⟨x₀, hx₀⟩ := hX.nonempty
  let proj := GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
  have hproj_cont := GameTheory.continuous_hilbertProjection X
    hX.nonempty hX.isClosed.isComplete hX.convex
  have hproj_lip := GameTheory.lipschitzWith_one_hilbertProjection X
    hX.nonempty hX.isClosed.isComplete hX.convex
  have hk_int : IntegrableOn (fun t ↦ 2 + ℓΦ t * (1 + kappaY ℓR ℓF mF t)) (Set.Icc 0 T) := by
    have heq : (fun t ↦ 2 + ℓΦ t * (1 + kappaY ℓR ℓF mF t)) =
        fun t ↦ (2 + ℓΦ t) + betaModulus ℓR ℓF ℓΦ mF t := by
      funext t; rw [betaModulus_def]; ring
    rw [heq]
    exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hℓΦ_int).add hbeta
  have hk_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      0 ≤ 2 + ℓΦ t * (1 + kappaY ℓR ℓF mF t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hκ := kappaY_nonneg ht.1 hmF (hℓF_nn t ht) (fun s hs ↦ hℓR_nn s ⟨hs.1, hs.2.trans ht.2⟩)
    nlinarith [hℓΦ_nn t ht]
  have haesm_H : ∀ x, AEStronglyMeasurable (fun t ↦ projectedDrift P X hX R F Φ Y ξ t x)
      (volume.restrict (Set.Icc (0 : ℝ) T)) := by
    intro x
    have hexp_sub : AEStronglyMeasurable
        (fun u : Set.Icc (0 : ℝ) T ↦ expectedDrift P R F Φ Y ξ u.1 x)
        (volume.comap (Subtype.val : Set.Icc (0 : ℝ) T → ℝ)) := by
      have hfb := aestronglyMeasurable_feedback_prod P hGraph hξ hξ_mem hY hA1 hA2 hA3 x
      simpa only [expectedDrift_def] using hfb.integral_prod_right'
    have hexp := aestronglyMeasurable_restrict_Icc_of_comap
      (f := fun t ↦ expectedDrift P R F Φ Y ξ t x) hexp_sub
    have hcont_map : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ proj (x - v) - x) :=
      (hproj_cont.comp (continuous_const.sub continuous_id)).sub continuous_const
    simpa only [projectedDrift_def] using hcont_map.comp_aestronglyMeasurable hexp
  have hint_zero : IntegrableOn (fun t ↦ projectedDrift P X hX R F Φ Y ξ t 0) (Set.Icc 0 T) := by
    have hdom_int : IntegrableOn
        (fun t ↦ (∫ ω, bΦ t (ξ t.toNNReal ω) ∂P) + ℓΦ t * max M_Y 0 + 2 * ‖x₀‖)
        (Set.Icc 0 T) :=
      (hbΦ_E_int.add (hℓΦ_int.mul_const (max M_Y 0))).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    refine hdom_int.mono' (haesm_H 0) ?_
    filter_upwards [ae_forall_integrable_feedback P hGraph hξ hξ_mem hY hA1 hA2 hA3, hbΦ_int,
      ae_restrict_mem measurableSet_Icc] with t ht_int htb ht
    have hexp0 : ‖expectedDrift P R F Φ Y ξ t 0‖ ≤
        (∫ ω, bΦ t (ξ t.toNNReal ω) ∂P) + ℓΦ t * max M_Y 0 := by
      rw [expectedDrift_def]
      calc ‖∫ ω, Φ t (ξ t.toNNReal ω) 0 (secondStageSol R F Y t (historyPath ξ t ω) 0) ∂P‖
          ≤ ∫ ω, ‖Φ t (ξ t.toNNReal ω) 0 (secondStageSol R F Y t (historyPath ξ t ω) 0)‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (bΦ t (ξ t.toNNReal ω) + ℓΦ t * max M_Y 0) ∂P := by
            refine integral_mono (ht_int 0).norm (htb.add (integrable_const _)) fun ω ↦ ?_
            have hξt : ξ t.toNNReal ω ∈ Ξ := hξ_mem t ht ω
            have hγ_ok : Measurable (historyPath ξ t ω) ∧
                ∀ s ∈ Set.Icc 0 t, historyPath ξ t ω s ∈ Ξ :=
              ⟨measurable_historyPath hξ t ω, fun s hs ↦ by
                rw [historyPath_apply_of_le ξ hs.2]
                exact hξ_mem s ⟨hs.1, hs.2.trans ht.2⟩ ω⟩
            have hy_norm : ‖secondStageSol R F Y t (historyPath ξ t ω) 0‖ ≤ max M_Y 0 :=
              (hMY _ (secondStageSol_mem_YBar ht hγ_ok.1 hγ_ok.2 hY hA1 hA2 0)).trans
                (le_max_left M_Y 0)
            have h0 := (hbΦ_le t ht _ hξt).2
            have hd := hΦ_lip t ht _ hξt _ hξt 0 0
              (secondStageSol R F Y t (historyPath ξ t ω) 0) 0
            simp only [sub_self, norm_zero, zero_add, sub_zero] at hd
            calc ‖Φ t (ξ t.toNNReal ω) 0 (secondStageSol R F Y t (historyPath ξ t ω) 0)‖
                ≤ ‖Φ t (ξ t.toNNReal ω) 0 0‖ +
                    ‖Φ t (ξ t.toNNReal ω) 0 (secondStageSol R F Y t (historyPath ξ t ω) 0) -
                      Φ t (ξ t.toNNReal ω) 0 0‖ := by
                  simpa only [add_sub_cancel] using norm_add_le
                    (Φ t (ξ t.toNNReal ω) 0 0)
                    (Φ t (ξ t.toNNReal ω) 0 (secondStageSol R F Y t (historyPath ξ t ω) 0) -
                      Φ t (ξ t.toNNReal ω) 0 0)
              _ ≤ bΦ t (ξ t.toNNReal ω) + ℓΦ t * max M_Y 0 :=
                  add_le_add h0 (hd.trans (mul_le_mul_of_nonneg_left hy_norm (hℓΦ_nn t ht)))
        _ = (∫ ω, bΦ t (ξ t.toNNReal ω) ∂P) + ℓΦ t * max M_Y 0 := by
            rw [integral_add htb (integrable_const _)]
            simp [integral_const]
    have hpx₀ : proj x₀ = x₀ := GameTheory.hilbertProjection_eq_self
      hX.nonempty hX.isClosed.isComplete hX.convex hx₀
    have hp_le : ‖proj (0 - expectedDrift P R F Φ Y ξ t 0) - x₀‖ ≤
        ‖expectedDrift P R F Φ Y ξ t 0‖ + ‖x₀‖ := by
      have h1 := hproj_lip.dist_le_mul (-expectedDrift P R F Φ Y ξ t 0) x₀
      change dist (proj (-expectedDrift P R F Φ Y ξ t 0)) (proj x₀) ≤ _ at h1
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, hpx₀] at h1
      rw [zero_sub]
      exact h1.trans ((norm_sub_le _ _).trans (by rw [norm_neg]))
    rw [projectedDrift_def, sub_zero]
    calc ‖proj (0 - expectedDrift P R F Φ Y ξ t 0)‖
        = ‖(proj (0 - expectedDrift P R F Φ Y ξ t 0) - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖proj (0 - expectedDrift P R F Φ Y ξ t 0) - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ (∫ ω, bΦ t (ξ t.toNNReal ω) ∂P) + ℓΦ t * max M_Y 0 + 2 * ‖x₀‖ := by linarith
  exact ⟨hT, hk_int, hk_nn, haesm_H, hint_zero,
    norm_projectedDrift_sub_le P hX hGraph hξ hξ_mem hY hA1 hA2 hA3⟩

end DriftRegularity

/-- **Convex-set invariance for projected Carathéodory ODEs**: for any drift
`g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` and trajectory `x` starting at
`x0 ∈ X` on `[0, T]` (`0 ≤ T`), if `x` is absolutely continuous on `[0, T]` and solves the
integral equation `x t = x0 + ∫ s in 0..t, (proj_X (x s - g s (x s)) - x s)`, then
`x t ∈ X` for every `t ∈ [0, T]`. -/
theorem mem_of_projected_ode_sol {n : ℕ}
    {T : ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} (hT : 0 ≤ T) (hX : IsAdmissibleStateSet X)
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ X)
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T)
    (hrhs_int : IntegrableOn
      (fun s ↦ GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
        (x s - g s (x s)) - x s) (Set.Icc 0 T))
    (hsol : ∀ t ∈ Set.Icc 0 T, x t = x0 + ∫ s in (0 : ℝ)..t,
      (GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
        (x s - g s (x s)) - x s)) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ X := by
  let proj := GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
  have hx0_eq : x 0 = x0 := by
    simpa only [intervalIntegral.integral_same, add_zero] using hsol 0 ⟨le_rfl, hT⟩
  have hx_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      HasDerivAt x (proj (x s - g s (x s)) - x s) s :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
      hrhs_int).mpr fun r hr ↦ by rw [hx0_eq]; exact hsol r hr).2
  intro t ht
  let p := proj (x t)
  let v := x t - p
  let φ : ℝ → ℝ := fun r ↦ Real.exp r * inner ℝ v (x r - p)
  have hlip_in : LipschitzWith ‖v‖₊ (fun w : EuclideanSpace ℝ (Fin n) ↦ inner ℝ v (w - p)) := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, coe_nnNorm, ← inner_sub_right,
      show (w₁ - p) - (w₂ - p) = w₁ - w₂ by abel]
    exact abs_real_inner_le_norm v (w₁ - w₂)
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 t :=
    ((Real.contDiff_exp.contDiffOn.absolutelyContinuousOnInterval).mul
      (hlip_in.comp_absolutelyContinuousOnInterval hx_ac)).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hd_nonpos : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), deriv φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_deriv] with s hs_d hst
    have hsT : s ∈ Set.Icc 0 T := ⟨hst.1, hst.2.trans ht.2⟩
    have hdin : HasDerivAt (fun r ↦ inner ℝ v (x r - p))
        (inner ℝ v (proj (x s - g s (x s)) - x s)) s :=
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s ((hs_d hsT).sub_const p)
    have hdφ : HasDerivAt φ
        (Real.exp s * inner ℝ v (proj (x s - g s (x s)) - p)) s := by
      refine ((Real.hasDerivAt_exp s).mul hdin).congr_deriv ?_
      have hsum : (x s - p) + (proj (x s - g s (x s)) - x s) =
          proj (x s - g s (x s)) - p := by abel
      rw [← mul_add, ← inner_add_right, hsum]
    rw [hdφ.deriv]
    have hin_le : inner ℝ v (proj (x s - g s (x s)) - p) ≤ 0 :=
      GameTheory.inner_hilbertProjection_le_zero hX.nonempty hX.isClosed.isComplete hX.convex
        (x t) (GameTheory.hilbertProjection_mem X hX.nonempty hX.isClosed.isComplete hX.convex _)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg s) hin_le
  have hsub_nonpos : φ t - φ 0 ≤ 0 := by
    rw [← hφ_ac.integral_deriv_eq_sub]
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_ae_restrict ht.1 hφ_ac.intervalIntegrable_deriv
        intervalIntegrable_const hd_nonpos
  have hφ0_nonpos : φ 0 ≤ 0 := by
    dsimp only [φ]
    rw [Real.exp_zero, one_mul, hx0_eq]
    exact GameTheory.inner_hilbertProjection_le_zero hX.nonempty hX.isClosed.isComplete hX.convex
      (x t) hx0
  have hφt_nonpos : Real.exp t * ‖v‖ ^ 2 ≤ 0 := by
    have : φ t ≤ 0 := by linarith
    simpa only [φ, v, real_inner_self_eq_norm_sq] using this
  have hv0 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hφt_nonpos (Real.exp_pos t)
  have hveq : x t = p := sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg v]))
  rw [hveq]
  exact GameTheory.hilbertProjection_mem X hX.nonempty hX.isClosed.isComplete hX.convex (x t)

/-- **Global closed-loop DSVI well-posedness**: under `HasAssumptionA1`–`HasAssumptionA3`,
measurable graph of `(t, ω) ↦ Y t (ξ t ω)`, and `IntegrableOn (betaModulus ℓR ℓF ℓΦ mF)
(Set.Icc 0 T)`, for every initial state `x0 ∈ X` the closed-loop history-dependent DSVI system
admits a global solution `(x, fun t γ ↦ secondStageSol R F Y t γ (x t))`, and any two
solutions `(x₁, y₁)` and `(x₂, y₂)` satisfy `Set.EqOn x₁ x₂ (Set.Icc 0 T)` with
`yᵢ t (historyPath ξ t ω)` almost surely equal to `secondStageSol R F Y t (historyPath ξ t ω)
(xᵢ t)`. -/
theorem exists_unique_isClosedLoopDSVISol
    {ℓ n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 ‹_›} {T : ℝ} (hT : 0 ≤ T)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsAdmissibleStateSet X)
    {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
    {YBar : Set (EuclideanSpace ℝ (Fin m))}
    {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ℓR ℓF ℓΦ : ℝ → ℝ} {bΦ : ℝ → EuclideanSpace ℝ (Fin ℓ) → ℝ} {mF : ℝ}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Set.Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ)
    (hGraph : MeasurableSet {p : (Set.Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal p.1.2)})
    (hbeta : IntegrableOn (betaModulus ℓR ℓF ℓΦ mF) (Set.Icc 0 T))
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ X) :
    (∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsClosedLoopDSVISol P T X hX R F Φ Y ξ x0 x
          (fun t γ ↦ secondStageSol R F Y t γ (x t))) ∧
      ∀ ⦃x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄
        ⦃y₁ y₂ : ℝ → (ℝ → EuclideanSpace ℝ (Fin ℓ)) → EuclideanSpace ℝ (Fin m)⦄,
        IsClosedLoopDSVISol P T X hX R F Φ Y ξ x0 x₁ y₁ →
        IsClosedLoopDSVISol P T X hX R F Φ Y ξ x0 x₂ y₂ →
        Set.EqOn x₁ x₂ (Set.Icc 0 T) ∧
          ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
            y₁ t (historyPath ξ t ω) = secondStageSol R F Y t (historyPath ξ t ω) (x₁ t) ∧
              y₂ t (historyPath ξ t ω) = secondStageSol R F Y t (historyPath ξ t ω) (x₂ t) := by
  have hCara := isCaratheodoryLipschitzOn_projectedDrift P hT hX hGraph hξ hξ_mem hY hA1 hA2
    hA3 hbeta
  let xStar := hCara.forwardSol x0
  have hγ_ok : ∀ t ∈ Set.Icc 0 T, ∀ ω, Measurable (historyPath ξ t ω) ∧
      ∀ s ∈ Set.Icc 0 t, historyPath ξ t ω s ∈ Ξ := fun t ht ω ↦
    ⟨measurable_historyPath hξ t ω, fun s hs ↦ by
      rw [historyPath_apply_of_le ξ hs.2]
      exact hξ_mem s ⟨hs.1, hs.2.trans ht.2⟩ ω⟩
  refine ⟨⟨xStar, ?_⟩, fun {x₁ x₂ y₁ y₂} hsol₁ hsol₂ ↦ ?_⟩
  · rw [isClosedLoopDSVISol_iff]
    dsimp only
    have hx_ac := hCara.absolutelyContinuousOnInterval_forwardSol x0
    have hrhs_int := hCara.integrableOn_comp (hCara.continuousOn_forwardSol x0)
    have hx_sol := hCara.forwardSol_eq_add_intervalIntegral x0
    have hrhs_eq : (fun t ↦ GameTheory.hilbertProjection X
        hX.nonempty hX.isClosed.isComplete hX.convex
        (xStar t - ∫ ω, Φ t (ξ t.toNNReal ω) (xStar t)
          (secondStageSol R F Y t (historyPath ξ t ω) (xStar t)) ∂P) - xStar t) =
        fun t ↦ projectedDrift P X hX R F Φ Y ξ t (xStar t) := by
      funext t; rw [projectedDrift_def, expectedDrift_def]
    rw [hrhs_eq]
    have hx_mem : ∀ t ∈ Set.Icc 0 T, xStar t ∈ X :=
      mem_of_projected_ode_sol (g := expectedDrift P R F Φ Y ξ) hT hX hx0 hx_ac
        (by simpa only [projectedDrift_def] using hrhs_int)
        (fun t ht ↦ by simpa only [projectedDrift_def] using hx_sol t ht)
    exact ⟨hx_ac, hx_mem,
      hCara.forwardSol_initial x0,
      ae_integrable_feedback_comp P hGraph hξ hξ_mem hY hA1 hA2 hA3 xStar,
      hrhs_int, hx_sol, fun t ht ↦ Eventually.of_forall fun ω ↦
        isSecondStageVISol_secondStageSol ht (hγ_ok t ht ω).1 (hγ_ok t ht ω).2 hY hA1 hA2
          (xStar t)⟩
  · have huniq : ∀ {x : ℝ → EuclideanSpace ℝ (Fin n)}
        {y : ℝ → (ℝ → EuclideanSpace ℝ (Fin ℓ)) → EuclideanSpace ℝ (Fin m)},
        IsClosedLoopDSVISol P T X hX R F Φ Y ξ x0 x y →
        Set.EqOn x xStar (Set.Icc 0 T) ∧
          ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
            y t (historyPath ξ t ω) = secondStageSol R F Y t (historyPath ξ t ω) (x t) := by
      intro x y hsol
      obtain ⟨hx_ac, _, _, _, _, hx_int_eq, hy_vi⟩ := isClosedLoopDSVISol_iff.mp hsol
      have hy_eq : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
          y t (historyPath ξ t ω) = secondStageSol R F Y t (historyPath ξ t ω) (x t) := by
        intro t ht
        filter_upwards [hy_vi t ht] with ω hω
        exact (isSecondStageVISol_iff_eq_secondStageSol ht
          (hγ_ok t ht ω).1 (hγ_ok t ht ω).2 hY hA1 hA2).mp hω
      have hx_ode : ∀ t ∈ Set.Icc 0 T,
          x t = x0 + ∫ s in (0 : ℝ)..t, projectedDrift P X hX R F Φ Y ξ s (x s) := by
        intro t ht
        rw [hx_int_eq t ht]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hsT : s ∈ Set.Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hs).1,
          (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
        have hdrift : (∫ ω, Φ s (ξ s.toNNReal ω) (x s) (y s (historyPath ξ s ω)) ∂P) =
            expectedDrift P R F Φ Y ξ s (x s) := by
          rw [expectedDrift_def]
          refine integral_congr_ae ?_
          filter_upwards [hy_eq s hsT] with ω hω
          rw [hω]
        dsimp only
        rw [projectedDrift_def, hdrift]
      have hx_cont : ContinuousOn x (Set.Icc 0 T) := uIcc_of_le hT ▸ hx_ac.continuousOn
      exact ⟨hCara.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont hx_ode, hy_eq⟩
    obtain ⟨hx₁, hy₁⟩ := huniq hsol₁
    obtain ⟨hx₂, hy₂⟩ := huniq hsol₂
    refine ⟨hx₁.trans hx₂.symm, fun t ht ↦ ?_⟩
    filter_upwards [hy₁ t ht, hy₂ t ht] with ω hω₁ hω₂
    exact ⟨hω₁, hω₂⟩

end FirstStageExistence

end Papers.arxiv_2608_06923
