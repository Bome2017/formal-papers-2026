module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Pawlowitsch, Stefan Schrott,
   Daniel Toneian, "Delta-Epsilon-Common Knowledge and Quantitative Agreement Theorems",
   arXiv:2606.11902 (v1), https://arxiv.org/abs/2606.11902. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11902.Events
public import Papers.arxiv_2606_11902.RandomVariables

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Tactic.FinCases

/-!
# $(\delta, \varepsilon)$-Common Knowledge of a Random Variable and Local Agreement

This module formalizes Section 4.3 of Pawlowitsch, Schrott, and Toneian (`arXiv:2606.11902v1`),
developing the $\sigma$-algebra metric bridges, hierarchical equivalences for $(\delta,
\varepsilon)$-common knowledge of a bounded random variable on an event, and the local quantitative
Aumann agreement theorem under standard Lean axioms.

## Main declarations

- **Trace conditioning and $\sigma$-algebra metric bridges**: `condExp_restrict_ae_eq_sup`,
  `lemma_rogge`, `lemma_rogge_memLp_top`, `condVar_sub_condVar_sq_le`,
  `lemma_adding_set_to_sigma_algebra`, `lemma_distance_for_sigma_algebras`, and
  `lemma_distance_for_sigma_algebras_augmented_by_different_sets`.
- **Hierarchical equivalences**: `rvNearCommonKnowledgeOn_imp_hier`,
  `hierRVNearCommonKnowledgeOn_imp_altHier`, `MeasurableHierRVNearCommonKnowledgeOn`,
  `MeasurableAltHierRVNearCommonKnowledgeOn`, `prop_equivalences_of_near_common_knowledge_X`,
  `rvNearCommonKnowledgeOn_iff_measurableHier`, `rvNearCommonKnowledgeOn_iff_measurableAltHier`,
  `measurableHierRV_iff_measurableAltHierRV`, `prop_equivalences_of_near_common_knowledge_X_top`,
  and `not_altHierRVNearCommonKnowledgeOn_imp_rvNearCommonKnowledgeOn`.
- **Local quantitative agreement**: `theo_localaumann` and `theo_localaumann_setIntegral`, showing
  that if $\mu[X \mid G_1 \vee \sigma(\{B\})]$ and $\mu[X \mid G_2 \vee \sigma(\{B\})]$ are
  $(\delta, \varepsilon)$-common knowledge on $B$, then the $L^2(\mu_B)$-distance between
  $\mu[X \mid G_1]$ and $\mu[X \mid G_2]$ on $B$ is at most
  $64 \delta \|X\|_{L^\infty(\mu)}^2 + 4 \sqrt{\varepsilon} \|X\|_{L^\infty(\mu)}$.
- **Non-vacuity benchmark**: `randomVariables_nonvacuity_witness`.

## Source correspondence

Source file: `arxiv_version.tex` (`arXiv:2606.11902v1`):

- Section 4.3:
  - Trace-conditioned posterior identity: `condExp_restrict_ae_eq_sup`.
  - `\label{lemma:rogge}` and $L^\infty$ / conditional-variance bounds: `lemma_rogge`,
    `lemma_rogge_memLp_top`, `condVar_sub_condVar_sq_le`.
  - `\label{lemma:adding_set_to_sigma_algebra}`: `lemma_adding_set_to_sigma_algebra`.
  - `\label{lemma:distance_for_sigma_algebras}`: `lemma_distance_for_sigma_algebras`.
  - `\label{lemma:distance_for_sigma_algebras_augmented_by_different_sets}`:
    `lemma_distance_for_sigma_algebras_augmented_by_different_sets`.
  - `\label{prop:equivalences_of_near_common_knowledge_X}` (Proposition 4.20):
    `MeasurableHierRVNearCommonKnowledgeOn`, `MeasurableAltHierRVNearCommonKnowledgeOn`,
    `prop_equivalences_of_near_common_knowledge_X`, `rvNearCommonKnowledgeOn_iff_measurableHier`,
    `rvNearCommonKnowledgeOn_iff_measurableAltHier`, `measurableHierRV_iff_measurableAltHierRV`,
    `prop_equivalences_of_near_common_knowledge_X_top`, and
    `not_altHierRVNearCommonKnowledgeOn_imp_rvNearCommonKnowledgeOn`.
  - `\label{theo:localaumann}` (Theorem 4.21): `theo_localaumann`, `theo_localaumann_setIntegral`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology symmDiff

namespace Papers.arxiv_2606_11902

/-! ### Section 4.3: $\sigma$-Algebra Metric, Event Restrictions, and Hierarchical Equivalences -/

section SigmaAlgebraBridges

/-- On a positive-mass measurable event $B$, conditional expectation under the trace-conditioned
measure `condSubtypeMeasure μ B` given $G|_B$ agrees almost everywhere with
$\mu[X \mid G \vee \sigma(\{B\})]$. -/
theorem condExp_restrict_ae_eq_sup {Ω : Type*} {G : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hG : G ≤ m₀)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {X : Ω → ℝ} (hX : Integrable X μ) :
    ∀ᵐ x : B ∂(condSubtypeMeasure μ B),
      ((condSubtypeMeasure μ B)[fun x : B ↦ X x | G.comap Subtype.val]) x =
        (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) x :=
  condExp_condSubtypeMeasure_ae_eq hG hB hBpos hX

/-- Rogge's inequality for $[0, 1]$-valued random variables (`\label{lemma:rogge}`). -/
theorem lemma_rogge {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {X : Ω → ℝ} (hXm : AEStronglyMeasurable X μ)
    (hX01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (∫ ω, ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 ∂μ) ≤
      Real.sqrt (2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂)) :=
  Real.sqrt_le_sqrt (integral_condExp_sub_condExp_sq_le hG₁ hG₂ hXm hX01)

/-- Rogge's inequality for $L^\infty(\mu)$ random variables. -/
theorem lemma_rogge_memLp_top {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {X : Ω → ℝ} (hX : MemLp X ∞ μ) :
    Real.sqrt (∫ ω, ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 ∂μ) ≤
      2 * (eLpNorm X ∞ μ).toReal *
        Real.sqrt (2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂)) := by
  have h := Real.sqrt_le_sqrt (integral_condExp_sub_condExp_sq_le_of_memLp_top hG₁ hG₂ hX)
  have hM : 0 ≤ 2 * (eLpNorm X ∞ μ).toReal := mul_nonneg zero_le_two ENNReal.toReal_nonneg
  have hsq : 4 * (eLpNorm X ∞ μ).toReal ^ 2 *
      (2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂)) =
      (2 * (eLpNorm X ∞ μ).toReal) ^ 2 *
        (2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂)) := by ring
  rwa [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM] at h

private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  memLp_one_iff_integrable.1 (hf.mul hg)

private theorem integral_mul_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  let A : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  let B : ℝ := Real.sqrt (∫ ω, g ω ^ 2 ∂μ)
  have hf2_int := hf.integrable_sq
  have hg2_int := hg.integrable_sq
  have hfg_int := integrable_mul_of_memLp_two hf hg
  have hA_sq : A ^ 2 = ∫ ω, f ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (f ω))
  have hB_sq : B ^ 2 = ∫ ω, g ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (g ω))
  by_cases hAB : A * B = 0
  · rw [hAB]
    have h_zero_mul : ∀ {u v : Ω → ℝ}, MemLp u 2 μ → MemLp v 2 μ →
        ∫ ω, u ω ^ 2 ∂μ = 0 → ∫ ω, u ω * v ω ∂μ ≤ 0 := by
      intro u v hu _ hu0
      have hae : (fun ω ↦ u ω ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _)
          hu.integrable_sq).1 hu0
      have hprod0 : (fun ω ↦ u ω * v ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with ω hω
        have h0 : u ω ^ 2 = 0 := hω; simp [sq_eq_zero_iff.1 h0]
      rw [integral_congr_ae hprod0, integral_zero]
    rcases mul_eq_zero.1 hAB with hA0 | hB0
    · exact h_zero_mul hf hg (by rw [← hA_sq, hA0, sq, mul_zero])
    · simpa only [mul_comm] using h_zero_mul hg hf (by rw [← hB_sq, hB0, sq, mul_zero])
  · have hAB_pos : 0 < A * B :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hAB)
    have h_nonneg : 0 ≤ ∫ ω, (B * f ω - A * g ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have h_exp : (fun ω ↦ (B * f ω - A * g ω) ^ 2) =
        fun ω ↦ (B ^ 2 * f ω ^ 2 + A ^ 2 * g ω ^ 2) - 2 * A * B * (f ω * g ω) := by
      ext ω; ring
    have h_sub := integral_sub ((hf2_int.const_mul (B ^ 2)).add (hg2_int.const_mul (A ^ 2)))
      (hfg_int.const_mul (2 * A * B))
    have h_add := integral_add (hf2_int.const_mul (B ^ 2)) (hg2_int.const_mul (A ^ 2))
    simp only [Pi.add_apply, integral_const_mul] at h_sub h_add
    rw [h_exp, h_sub, h_add, ← hA_sq, ← hB_sq] at h_nonneg
    nlinarith

private theorem sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂μ) + Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  let A : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  let B : ℝ := Real.sqrt (∫ ω, g ω ^ 2 ∂μ)
  have hf2_int := hf.integrable_sq
  have hg2_int := hg.integrable_sq
  have hfg_int := integrable_mul_of_memLp_two hf hg
  have h_exp : (fun ω ↦ (f ω + g ω) ^ 2) =
      fun ω ↦ (f ω ^ 2 + g ω ^ 2) + 2 * (f ω * g ω) := by ext ω; ring
  have hcs := integral_mul_le_sqrt_integral_sq hf hg
  have h_sq_le : ∫ ω, (f ω + g ω) ^ 2 ∂μ ≤ (A + B) ^ 2 := by
    have h_add1 := integral_add (hf2_int.add hg2_int) (hfg_int.const_mul 2)
    have h_add2 := integral_add hf2_int hg2_int
    simp only [Pi.add_apply, integral_const_mul] at h_add1 h_add2
    rw [h_exp, h_add1, h_add2,
      (Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (f ω))).symm,
      (Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (g ω))).symm]
    nlinarith
  have h_sqrt := Real.sqrt_le_sqrt h_sq_le
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h_sqrt

private theorem condVar_ae_eq_condExp_sq_sub {Ω : Type*} {G : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[X; μ | G] =ᵐ[μ] fun ω ↦ (μ[fun ω ↦ X ω ^ 2 | G]) ω - (μ[X | G]) ω ^ 2 := by
  let Y : Ω → ℝ := μ[X | G]
  have hY_sm : StronglyMeasurable[G] Y := stronglyMeasurable_condExp
  have hY2 : MemLp Y 2 μ := hX.condExp (by norm_num)
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := hY2.integrable_sq
  have hXY_int : Integrable (fun ω ↦ (-2 * Y ω) * X ω) μ :=
    integrable_mul_of_memLp_two (hY2.const_mul (-2)) hX
  have h_split : (X - Y) ^ 2 =
      ((fun ω ↦ X ω ^ 2) + (fun ω ↦ (-2 * Y ω) * X ω)) + (fun ω ↦ Y ω ^ 2) := by
    ext ω; simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply]; ring
  have h_add1 := condExp_add (hX2_int.add hXY_int) hY2_int G
  have h_add2 := condExp_add hX2_int hXY_int G
  have h_mul := condExp_mul_of_stronglyMeasurable_left (hY_sm.const_mul (-2)) hXY_int
    (hX.integrable one_le_two)
  rw [show (fun x ↦ -2 * Y x) * X = fun ω ↦ -2 * Y ω * X ω from rfl] at h_mul
  have h_sq := condExp_of_stronglyMeasurable hG (hY_sm.pow 2) hY2_int
  rw [show (Y ^ 2 : Ω → ℝ) = fun ω ↦ Y ω ^ 2 from rfl] at h_sq
  change μ[(X - Y) ^ 2 | G] =ᵐ[μ] fun ω ↦ (μ[fun ω ↦ X ω ^ 2 | G]) ω - Y ω ^ 2
  rw [h_split]
  filter_upwards [h_add1, h_add2, h_mul] with ω h1 h2 h3
  simp only [Pi.add_apply, Pi.mul_apply] at h1 h2 h3
  rw [h1, h2, h3, h_sq]; ring

private theorem condExp_Icc_zero_one {Ω : Type*} {G : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hG : G ≤ m₀) {X : Ω → ℝ}
    (hX_int : Integrable X μ) (hX01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ, (μ[X | G]) ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := condExp_mono (m := G) hX_int (integrable_const (1 : ℝ))
    (hX01.mono fun ω hω ↦ hω.2)
  rw [condExp_const hG (1 : ℝ)] at h1
  filter_upwards [condExp_nonneg (m := G) (hX01.mono fun ω hω ↦ hω.1), h1] with ω ha hb
  exact ⟨ha, hb⟩

/-- Continuity of conditional variance in $L^2(\mu)$ with respect to `sigmaAlgebraDist` for
$[0, 1]$-valued random variables. -/
theorem condVar_sub_condVar_sq_le {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {X : Ω → ℝ} (hXm : AEStronglyMeasurable X μ)
    (hX01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (∫ ω, ((Var[X; μ | G₁]) ω - (Var[X; μ | G₂]) ω) ^ 2 ∂μ) ≤
      4 * Real.sqrt (2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂)) := by
  have hX2 : MemLp X 2 μ := MemLp.of_bound hXm 1
    (hX01.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hω.1], hω.2⟩)
  have hXsq_m : AEStronglyMeasurable (fun ω ↦ X ω ^ 2) μ := hXm.pow 2
  have hXsq_01 : ∀ᵐ ω ∂μ, X ω ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    hX01.mono fun ω hω ↦ ⟨sq_nonneg _, by nlinarith [hω.1, hω.2]⟩
  have hXsq2 : MemLp (fun ω ↦ X ω ^ 2) 2 μ := MemLp.of_bound hXsq_m 1
    (hXsq_01.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hω.1], hω.2⟩)
  let f : Ω → ℝ := fun ω ↦ (μ[fun ω ↦ X ω ^ 2 | G₁]) ω - (μ[fun ω ↦ X ω ^ 2 | G₂]) ω
  let g : Ω → ℝ := fun ω ↦ (μ[X | G₂]) ω ^ 2 - (μ[X | G₁]) ω ^ 2
  have h_ae_eq : (fun ω ↦ ((Var[X; μ | G₁]) ω - (Var[X; μ | G₂]) ω) ^ 2) =ᵐ[μ]
      fun ω ↦ (f ω + g ω) ^ 2 := by
    filter_upwards [condVar_ae_eq_condExp_sq_sub hG₁ hX2,
      condVar_ae_eq_condExp_sq_sub hG₂ hX2] with ω h1 h2; rw [h1, h2]; dsimp [f, g]; ring
  have hf_mem : MemLp f 2 μ :=
    (hXsq2.condExp (by norm_num)).sub (hXsq2.condExp (by norm_num))
  have h1 := condExp_Icc_zero_one hG₁ (hX2.integrable one_le_two) hX01
  have h2 := condExp_Icc_zero_one hG₂ (hX2.integrable one_le_two) hX01
  have hg_aem : AEStronglyMeasurable g μ :=
    ((stronglyMeasurable_condExp.mono hG₂).aestronglyMeasurable.pow 2).sub
      ((stronglyMeasurable_condExp.mono hG₁).aestronglyMeasurable.pow 2)
  have hg_mem : MemLp g 2 μ := by
    refine MemLp.of_bound hg_aem 2 ?_
    filter_upwards [h1, h2] with ω ha hb
    rw [Real.norm_eq_abs, abs_le]; dsimp [g]; constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  have htri := sqrt_integral_add_sq_le hf_mem hg_mem
  have h_rogge1 := lemma_rogge hG₁ hG₂ hXsq_m hXsq_01
  have h_rogge2 := lemma_rogge hG₁ hG₂ hXm hX01
  have hg_le : Real.sqrt (∫ ω, g ω ^ 2 ∂μ) ≤
      2 * Real.sqrt (∫ ω, ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 ∂μ) := by
    have hae_le : (fun ω ↦ g ω ^ 2) ≤ᵐ[μ]
        fun ω ↦ 4 * ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 := by
      filter_upwards [h1, h2] with ω ha hb; dsimp [g]
      have h_fact : ((μ[X | G₂]) ω ^ 2 - (μ[X | G₁]) ω ^ 2) ^ 2 =
          ((μ[X | G₁]) ω + (μ[X | G₂]) ω) ^ 2 * ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 := by ring
      rw [h_fact]
      exact mul_le_mul_of_nonneg_right (by nlinarith [ha.1, ha.2, hb.1, hb.2]) (sq_nonneg _)
    have hint_rhs : Integrable (fun ω ↦ 4 * ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2) μ :=
      ((hX2.condExp (by norm_num)).sub (hX2.condExp (by norm_num))).integrable_sq.const_mul 4
    have h_int_le : ∫ ω, g ω ^ 2 ∂μ ≤ 4 * ∫ ω, ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 ∂μ := by
      rw [← integral_const_mul]; exact integral_mono_ae hg_mem.integrable_sq hint_rhs hae_le
    have h_sqrt := Real.sqrt_le_sqrt h_int_le
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
      at h_sqrt
    exact h_sqrt
  rw [integral_congr_ae h_ae_eq]
  have hsqrt_nonneg :=
    Real.sqrt_nonneg (2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂))
  linarith

/-- Characterization of sets measurable in the single-event enlargement
$G \vee \sigma(\{A\})$ (`\label{lemma:adding_set_to_sigma_algebra}`). -/
theorem lemma_adding_set_to_sigma_algebra {Ω : Type*}
    {G : MeasurableSpace Ω} {A s : Set Ω} :
    MeasurableSet[G ⊔ MeasurableSpace.generateFrom {A}] s ↔
      ∃ G₁ G₂, MeasurableSet[G] G₁ ∧ MeasurableSet[G] G₂ ∧ s = (G₁ ∩ A) ∪ (G₂ ∩ Aᶜ) :=
  MeasurableSpace.measurableSet_sup_generateFrom_singleton_iff

/-- Upper bound on the $\sigma$-algebra distance between $G$ and $G \vee \sigma(\{A\})$ in
terms of the best $G$-measurable symmetric-difference approximation
(`\label{lemma:distance_for_sigma_algebras}`). -/
theorem lemma_distance_for_sigma_algebras {Ω : Type*} {G : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG : G ≤ m₀) {A : Set Ω} (hA : MeasurableSet A) {ε : ℝ}
    (hε : (⨅ G' : {s : Set Ω // MeasurableSet[G] s}, μ.real (A ∆ G'.1)) ≤ ε) :
    sigmaAlgebraDist μ G (G ⊔ MeasurableSpace.generateFrom {A}) ≤ ε :=
  (sigmaAlgebraDist_sup_generateFrom_singleton_le hG hA).trans hε

/-- Upper bound on the $\sigma$-algebra distance between $G \vee \sigma(\{A\})$ and
$G \vee \sigma(\{B\})$ by $\mu_{\mathrm{real}}(A \triangle B)$
(`\label{lemma:distance_for_sigma_algebras_augmented_by_different_sets}`). -/
theorem lemma_distance_for_sigma_algebras_augmented_by_different_sets {Ω : Type*}
    {G : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG : G ≤ m₀) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    sigmaAlgebraDist μ (G ⊔ MeasurableSpace.generateFrom {A})
      (G ⊔ MeasurableSpace.generateFrom {B}) ≤ μ.real (A ∆ B) :=
  sigmaAlgebraDist_sup_generateFrom_singleton_sub_le hG hA hB

end SigmaAlgebraBridges

/-! ### Section 4.3 Continued: Hierarchical Equivalences (Proposition 4.20) -/

section HierarchicalEquivalences

/-- $(\delta, \varepsilon)$-common knowledge of $X$ on $B$ implies hierarchical
$(\delta, \varepsilon)$-common knowledge of $X$ on $B$. -/
theorem rvNearCommonKnowledgeOn_imp_hier {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {G₁ G₂ : MeasurableSpace Ω} {δ ε : ℝ} {X : Ω → ℝ} {B : Set Ω}
    (h : RVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B) :
    HierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B := by
  rw [hierRVNearCommonKnowledgeOn_def]; rw [rvNearCommonKnowledgeOn_iff_and] at h
  exact ⟨fun _ ↦ B, fun _ ↦ B, fun _ ↦ h, fun _ ↦ ⟨by simp, by simp⟩,
    by simp [Set.iInter_const]⟩

private theorem altHier_seq_from_hier {Ω : Type*} (C D : ℕ → Set Ω)
    (hsub : ∀ n, C (n + 1) ⊆ C n ∩ D n ∧ D (n + 1) ⊆ C n ∩ D n) :
    let S : ℕ → Set Ω := fun n ↦ if Odd n then C n else D n
    Antitone S ∧ (⋂ n, C n ∩ D n) = ⋂ n, S n := by
  intro S
  have hS_succ : ∀ n, S (n + 1) ⊆ S n := by
    intro n
    by_cases hn : Odd n
    · have hn1 : ¬ Odd (n + 1) := by simpa [Nat.not_odd_iff_even] using hn.add_one
      dsimp only [S]; rw [ite_eq_left hn, ite_eq_right hn1]
      exact (hsub n).2.trans inter_subset_left
    · have hn1 : Odd (n + 1) := (Nat.not_odd_iff_even.1 hn).add_one
      dsimp only [S]; rw [ite_eq_right hn, ite_eq_left hn1]
      exact (hsub n).1.trans inter_subset_right
  refine ⟨antitone_nat_of_succ_le hS_succ, Subset.antisymm ?_ ?_⟩
  · refine Set.subset_iInter fun n ↦ (Set.iInter_subset (fun k ↦ C k ∩ D k) n).trans ?_
    dsimp only [S]; split_ifs <;> [exact inter_subset_left; exact inter_subset_right]
  · refine Set.subset_iInter fun n ↦ (Set.iInter_subset S (n + 1)).trans ?_
    dsimp only [S]; split_ifs <;> [exact (hsub n).1; exact (hsub n).2]

/-- Hierarchical $(\delta, \varepsilon)$-common knowledge of $X$ on $B$ implies alternating
hierarchical $(\delta, \varepsilon)$-common knowledge of $X$ on $B$. -/
theorem hierRVNearCommonKnowledgeOn_imp_altHier {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {G₁ G₂ : MeasurableSpace Ω} {δ ε : ℝ} {X : Ω → ℝ} {B : Set Ω}
    (h : HierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B) :
    AltHierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B := by
  rw [hierRVNearCommonKnowledgeOn_def] at h; rw [altHierRVNearCommonKnowledgeOn_def]
  obtain ⟨C, D, hCD, hsub, rfl⟩ := h
  obtain ⟨hS_anti, h_inter⟩ := altHier_seq_from_hier C D hsub
  refine ⟨fun n ↦ if Odd n then C n else D n, h_inter, fun i j hij ↦ hS_anti hij.le, ?_, ?_⟩
  · intro n hn; dsimp only; rw [ite_eq_left hn]; exact (hCD n).1
  · intro n hn; dsimp only; rw [ite_eq_right (Nat.not_odd_iff_even.2 hn)]; exact (hCD n).2

private structure CounterΩ where
  fst : ℕ
  snd : ℕ

/-- Without ambient measurability of the approximating sequence $(S_n)_{n \in \mathbb{N}}$,
`AltHierRVNearCommonKnowledgeOn` does not imply `RVNearCommonKnowledgeOn` on general probability
spaces, because outer measure need not be continuous from above on non-measurable descending
sequences. -/
theorem not_altHierRVNearCommonKnowledgeOn_imp_rvNearCommonKnowledgeOn :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (G₁ G₂ : MeasurableSpace Ω) (_ : G₁ ≤ m₀) (_ : G₂ ≤ m₀)
      (X : Ω → ℝ) (_ : MemLp X ∞ μ) (B : Set Ω) (_ : MeasurableSet[m₀] B)
      (_ : 0 < @Measure.real Ω m₀ μ B) (δ ε : ℝ) (_ : 0 ≤ δ) (_ : 0 ≤ ε),
      AltHierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B ∧
      HierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B ∧
      ¬ RVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B := by
  classical
  let w : ℕ → ℝ≥0∞ := fun x ↦ if x = 0 then 1 / 2 else (1 / 2 : ℝ≥0∞) ^ (x + 1)
  let μ₀ : @Measure CounterΩ ⊤ :=
    Measure.sum (mα := ⊤) fun x : ℕ ↦ w x • @Measure.dirac CounterΩ ⊤ ⟨x, 0⟩
  have hw_geom : (∑' k : ℕ, w (k + 1)) = 1 / 2 := by
    have h_eq : (fun k : ℕ ↦ w (k + 1)) =
        fun k : ℕ ↦ (1 / 4 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k := by
      ext k; dsimp [w]
      rw [pow_add, pow_add, pow_one, mul_assoc,
        show (1 / 2 : ℝ≥0∞) * (1 / 2) = 1 / 4 by
          rw [one_div, ← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num,
        mul_comm]
    rw [h_eq, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = 2⁻¹ := by rw [ENNReal.sub_half (by norm_num), one_div]
    rw [hsub, inv_inv, one_div, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by norm_num) (by norm_num), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, one_div]
  have hw_sum : (∑' x : ℕ, w x) = 1 := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, show w 0 = 1 / 2 from ite_eq_left rfl, hw_geom]
    exact ENNReal.add_halves 1
  have hμ₀_apply : ∀ T : Set CounterΩ, μ₀ T =
      ∑' x : ℕ, T.indicator (fun _ ↦ w x) ⟨x, 0⟩ := by
    intro T; dsimp only [μ₀]
    rw [Measure.sum_apply (mα := ⊤) _ MeasurableSpace.measurableSet_top]
    refine tsum_congr fun x ↦ ?_
    change w x * (@Measure.dirac CounterΩ ⊤ ⟨x, 0⟩) T = T.indicator (fun _ ↦ w x) ⟨x, 0⟩
    rw [@Measure.dirac_apply' CounterΩ ⊤ (⟨x, 0⟩ : CounterΩ) (s := T)
      MeasurableSpace.measurableSet_top]
    by_cases hx : (⟨x, 0⟩ : CounterΩ) ∈ T <;> simp [hx]
  let m₀ : MeasurableSpace CounterΩ :=
    MeasurableSpace.comap CounterΩ.fst (⊤ : MeasurableSpace ℕ)
  let μ : @Measure CounterΩ m₀ := μ₀.trim (le_top : m₀ ≤ ⊤)
  have hprob : @IsProbabilityMeasure CounterΩ m₀ μ :=
    @IsProbabilityMeasure.mk CounterΩ m₀ μ (by
      rw [trim_measurableSet_eq (le_top : m₀ ≤ ⊤) (@MeasurableSet.univ CounterΩ m₀), hμ₀_apply]
      simpa using hw_sum)
  let _ := hprob
  let B : Set CounterΩ := CounterΩ.fst ⁻¹' {0}
  have hBm : MeasurableSet[m₀] B := ⟨{0}, trivial, rfl⟩
  have hBreal : μ.real B = 1 / 2 := by
    have hμB : μ B = 1 / 2 := by
      rw [trim_measurableSet_eq (le_top : m₀ ≤ ⊤) hBm, hμ₀_apply,
        show (fun x : ℕ ↦ B.indicator (fun _ ↦ w x) ⟨x, 0⟩) =
          fun x : ℕ ↦ if x = 0 then (1 / 2 : ℝ≥0∞) else 0 by
          ext x; by_cases hx : x = 0 <;> simp [B, w, hx],
        tsum_ite_eq]
    rw [measureReal_def, hμB]; norm_num
  have hBcreal : μ.real Bᶜ = 1 / 2 := by
    have hμBc : μ Bᶜ = 1 / 2 := by
      rw [trim_measurableSet_eq (le_top : m₀ ≤ ⊤) hBm.compl, hμ₀_apply,
        tsum_eq_zero_add' CompleteLattice.summable,
        show Bᶜ.indicator (fun _ ↦ w 0) ⟨0, 0⟩ = 0 by simp [B], zero_add,
        show (fun k : ℕ ↦ Bᶜ.indicator (fun _ ↦ w (k + 1)) ⟨k + 1, 0⟩) =
          fun k : ℕ ↦ w (k + 1) by ext k; simp [B],
        hw_geom]
    rw [measureReal_def, hμBc]; norm_num
  have h_trim_iInf : ∀ s : Set CounterΩ,
      μ s = ⨅ (T) (_ : s ⊆ T) (_ : MeasurableSet[m₀] T), μ₀ T := by
    intro s
    change (@Measure.toOuterMeasure CounterΩ m₀ (μ₀.trim (le_top : m₀ ≤ ⊤))) s = _
    rw [toOuterMeasure_trim_eq_trim_toOuterMeasure, OuterMeasure.trim_eq_iInf]
    rfl
  let X : CounterΩ → ℝ := fun _ ↦ 0
  have hX : MemLp X ∞ μ := memLp_const (0 : ℝ)
  let S : ℕ → Set CounterΩ := fun n ↦ {p : CounterΩ | p.fst = 0 ∨ n + 1 ≤ p.snd}
  have h_inter : B = ⋂ n, S n := by
    ext p
    simp only [B, S, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hp _ ↦ Or.inl hp, fun hp ↦ ?_⟩
    by_contra hne; rcases hp p.snd with h1 | h2 <;> [exact hne h1; omega]
  have h_anti : ∀ i j, j < i → S i ⊆ S j := fun i j hij p hp ↦
    hp.imp_right fun h ↦ le_trans (Nat.add_le_add_right (Nat.le_of_lt hij) 1) h
  have h_near_bot : ∀ n : ℕ, NearMem μ (⊥ : MeasurableSpace CounterΩ) (1 / 2) (S n) := by
    intro n
    have hSn_univ : μ (S n ∆ Set.univ) = 1 / 2 := by
      have h_compl : S n ∆ Set.univ = (S n)ᶜ := by ext p; simp [Set.mem_symmDiff]
      rw [h_compl]
      have hsub_compl : (S n)ᶜ ⊆ Bᶜ := fun p hp hB ↦ hp (Or.inl hB)
      have h_le : μ (S n)ᶜ ≤ μ Bᶜ := measure_mono hsub_compl
      have h_ge : μ Bᶜ ≤ μ (S n)ᶜ := by
        rw [h_trim_iInf (S n)ᶜ]
        refine le_iInf fun T ↦ le_iInf fun hsubT ↦ le_iInf fun hTm ↦ ?_
        rw [← trim_measurableSet_eq (le_top : m₀ ≤ ⊤) hTm]
        refine measure_mono fun p hp ↦ ?_
        rcases hTm with ⟨U, _, rfl⟩
        have hp_fst : p.fst ≠ 0 := hp
        have h0_mem : (⟨p.fst, 0⟩ : CounterΩ) ∈ (S n)ᶜ := by
          simp [S, hp_fst]
        have hpU : (⟨p.fst, 0⟩ : CounterΩ) ∈ CounterΩ.fst ⁻¹' U := hsubT h0_mem
        exact hpU
      have hμBc : μ Bᶜ = 1 / 2 := by
        rw [measureReal_def] at hBcreal
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ Bᶜ) (by norm_num)).1
          (by norm_num [hBcreal])
      exact le_antisymm (h_le.trans hμBc.le) (hμBc.ge.trans h_ge)
    refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
    have hSn_one : μ.real (S n) = 1 := by
      have hμSn : μ (S n) = 1 := by
        refine le_antisymm prob_le_one ?_
        rw [h_trim_iInf (S n)]
        refine le_iInf fun T ↦ le_iInf fun hsubT ↦ le_iInf fun hTm ↦ ?_
        have hTun : T = Set.univ := by
          rcases hTm with ⟨U, _, rfl⟩
          ext p
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          have hmem : (⟨p.fst, n + 1⟩ : CounterΩ) ∈ S n := Or.inr le_rfl
          have hpU : (⟨p.fst, n + 1⟩ : CounterΩ) ∈ CounterΩ.fst ⁻¹' U := hsubT hmem
          exact hpU
        rw [hTun, ← trim_measurableSet_eq (le_top : m₀ ≤ ⊤) (@MeasurableSet.univ CounterΩ m₀)]
        exact (@measure_univ CounterΩ m₀ μ hprob).ge
      rw [measureReal_def, hμSn]; norm_num
    rw [measureReal_def, hSn_univ, hSn_one]; norm_num
  have h_rv_sn : ∀ n : ℕ,
      RVNearKnowsOn μ (⊥ : MeasurableSpace CounterΩ) (1 / 2) 0 X (S n) := by
    intro n
    refine ⟨h_near_bot n, ?_⟩
    rw [isEpsInformed_iff]
    have h_cv : Var[(fun x : S n ↦ X x); condSubtypeMeasure μ (S n) |
        MeasurableSpace.comap Subtype.val (⊥ : MeasurableSpace CounterΩ)] = 0 := by
      ext x; simp [condVar, X]
    rw [h_cv]
    simp only [Pi.zero_apply, integral_zero, le_rfl]
  have h_alt : AltHierRVNearCommonKnowledgeOn μ
      (⊥ : MeasurableSpace CounterΩ) (⊥ : MeasurableSpace CounterΩ) (1 / 2) 0 X B := by
    rw [altHierRVNearCommonKnowledgeOn_def]
    exact ⟨S, h_inter, h_anti, fun n _ ↦ h_rv_sn n, fun n _ ↦ h_rv_sn n⟩
  have h_hier : HierRVNearCommonKnowledgeOn μ
      (⊥ : MeasurableSpace CounterΩ) (⊥ : MeasurableSpace CounterΩ) (1 / 2) 0 X B := by
    rw [hierRVNearCommonKnowledgeOn_def]
    refine ⟨S, S, fun n ↦ ⟨h_rv_sn n, h_rv_sn n⟩, fun n ↦ ?_, ?_⟩
    · rw [inter_self]; exact ⟨h_anti (n + 1) n (Nat.lt_succ_self n),
        h_anti (n + 1) n (Nat.lt_succ_self n)⟩
    · simp_rw [inter_self]; exact h_inter
  have h_not_rv : ¬ RVNearCommonKnowledgeOn μ
      (⊥ : MeasurableSpace CounterΩ) (⊥ : MeasurableSpace CounterΩ) (1 / 2) 0 X B := by
    intro h
    rcases ((rvNearCommonKnowledgeOn_iff_and _ _ _ _ _ _ _).1 h).1.1 with ⟨G', hG'm, hG'le⟩
    rw [MeasurableSpace.measurableSet_bot_iff] at hG'm
    rcases hG'm with rfl | rfl
    · have h_symm : B ∆ (∅ : Set CounterΩ) = B := symmDiff_bot B
      rw [h_symm, hBreal] at hG'le; linarith
    · have h_symm : B ∆ (Set.univ : Set CounterΩ) = Bᶜ := by ext p; simp [Set.mem_symmDiff]
      rw [h_symm, hBcreal, hBreal] at hG'le; linarith
  exact ⟨CounterΩ, m₀, μ, hprob, ⊥, ⊥, bot_le, bot_le, X, hX, B, hBm,
    by linarith, 1 / 2, 0, by norm_num, le_rfl, h_alt, h_hier, h_not_rv⟩

/-- Measurable hierarchical $(\delta, \varepsilon)$-common knowledge of a random variable $X$ on
an event $B$, requiring the approximating sequences $(C_n)_{n \in \mathbb{N}}$ and
$(D_n)_{n \in \mathbb{N}}$ to consist of measurable events. -/
def MeasurableHierRVNearCommonKnowledgeOn {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) : Prop :=
  ∃ C D : ℕ → Set Ω,
    (∀ n, MeasurableSet[m₀] (C n) ∧ MeasurableSet[m₀] (D n)) ∧
    (∀ n, RVNearKnowsOn μ G₁ δ ε X (C n) ∧ RVNearKnowsOn μ G₂ δ ε X (D n)) ∧
    (∀ n, C (n + 1) ⊆ C n ∩ D n ∧ D (n + 1) ⊆ C n ∩ D n) ∧
    B = ⋂ n, C n ∩ D n

/-- Measurable alternating hierarchical $(\delta, \varepsilon)$-common knowledge of a random
variable $X$ on an event $B$, requiring the descending approximating sequence $(S_n)_{n \in
\mathbb{N}}$ to consist of measurable events. -/
def MeasurableAltHierRVNearCommonKnowledgeOn {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) : Prop :=
  ∃ S : ℕ → Set Ω,
    (∀ n, MeasurableSet[m₀] (S n)) ∧
    B = ⋂ n, S n ∧
    (∀ i j, j < i → S i ⊆ S j) ∧
    (∀ n, Odd n → RVNearKnowsOn μ G₁ δ ε X (S n)) ∧
    (∀ n, Even n → RVNearKnowsOn μ G₂ δ ε X (S n))

private theorem condSubtypeMeasure_integral_condVar_eq_setIntegral {Ω : Type*}
    {G : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG : G ≤ m₀) {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ x : B, (@condVar B (@Subtype.instMeasurableSpace Ω (· ∈ B) m₀) (G.comap Subtype.val)
        (fun x : B ↦ X x) (condSubtypeMeasure μ B)) x
        ∂(condSubtypeMeasure μ B)) =
      (μ.real B)⁻¹ *
        ∫ ω in B, (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ := by
  have h_cv := integral_condVar_condSubtypeMeasure hG hB hBpos hX
  rw [h_cv]

private theorem tendsto_condSubtypeMeasure_integral_condVar_of_antitone {Ω : Type*}
    {G : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG : G ≤ m₀) {X : Ω → ℝ} (hX : MemLp X ∞ μ)
    {S : ℕ → Set Ω} (hSm : ∀ n, MeasurableSet (S n)) (hS_anti : Antitone S)
    (hBpos : 0 < μ.real (⋂ n, S n)) :
    Tendsto (fun n ↦ ∫ x : S n,
        (@condVar (S n) (@Subtype.instMeasurableSpace Ω (· ∈ S n) m₀) (G.comap Subtype.val)
          (fun x : S n ↦ X x) (condSubtypeMeasure μ (S n))) x
          ∂(condSubtypeMeasure μ (S n)))
      atTop
      (𝓝 (∫ x : (⋂ n, S n),
        (@condVar (⋂ n, S n) (@Subtype.instMeasurableSpace Ω (· ∈ ⋂ n, S n) m₀)
          (G.comap Subtype.val) (fun x : (⋂ n, S n) ↦ X x)
          (condSubtypeMeasure μ (⋂ n, S n))) x
          ∂(condSubtypeMeasure μ (⋂ n, S n)))) := by
  let B : Set Ω := ⋂ n, S n
  have hBm : MeasurableSet B := MeasurableSet.iInter hSm
  have hX2 : MemLp X 2 μ := hX.mono_exponent le_top
  have hB_le_S : ∀ n, B ⊆ S n := fun n ↦ Set.iInter_subset S n
  have hSn_pos : ∀ n, 0 < μ.real (S n) := fun n ↦
    lt_of_lt_of_le hBpos (measureReal_mono (hB_le_S n) (measure_ne_top μ (S n)))
  have h_tendsto_meas : Tendsto (fun n ↦ μ (S n)) atTop (𝓝 (μ B)) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hSm n).nullMeasurableSet) hS_anti ⟨0, measure_ne_top μ _⟩
  have h_tendsto_real : Tendsto (fun n ↦ μ.real (S n)) atTop (𝓝 (μ.real B)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ B)).tendsto.comp h_tendsto_meas
  have h_tendsto_inv : Tendsto (fun n ↦ (μ.real (S n))⁻¹) atTop (𝓝 (μ.real B)⁻¹) :=
    h_tendsto_real.inv₀ hBpos.ne'
  have h_tendsto_symm : Tendsto (fun n ↦ μ.real (S n ∆ B)) atTop (𝓝 0) := by
    have h_eq : ∀ n, μ.real (S n ∆ B) = μ.real (S n) - μ.real B := by
      intro n
      have h_sd : S n ∆ B = S n \ B := symmDiff_of_ge (hB_le_S n)
      rw [h_sd, measureReal_sdiff (hB_le_S n) hBm (measure_ne_top μ (S n))]
    simp_rw [h_eq]
    simpa using h_tendsto_real.sub_const (μ.real B)
  have hGn_le : ∀ n, G ⊔ MeasurableSpace.generateFrom {S n} ≤ m₀ := fun n ↦
    sup_le hG (MeasurableSpace.generateFrom_le (by simp [hSm n]))
  have hGB_le : G ⊔ MeasurableSpace.generateFrom {B} ≤ m₀ :=
    sup_le hG (MeasurableSpace.generateFrom_le (by simp [hBm]))
  let M : ℝ := (eLpNorm X ∞ μ).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have h_rogge_n : ∀ n,
      ∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
        (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ ≤
      4 * M ^ 2 * (2 * μ.real (S n ∆ B)) := by
    intro n
    have h1 := integral_condExp_sub_condExp_sq_le_of_memLp_top
      (mΩ := m₀) (hGn_le n) hGB_le hX
    have hd_le : @sigmaAlgebraDist Ω m₀ μ
        (G ⊔ MeasurableSpace.generateFrom {S n})
        (G ⊔ MeasurableSpace.generateFrom {B}) ≤ μ.real (S n ∆ B) :=
      sigmaAlgebraDist_sup_generateFrom_singleton_sub_le (mΩ := m₀) hG (hSm n) hBm
    have hd_nonneg : 0 ≤ @sigmaAlgebraDist Ω m₀ μ
        (G ⊔ MeasurableSpace.generateFrom {S n})
        (G ⊔ MeasurableSpace.generateFrom {B}) :=
      @sigmaAlgebraDist_nonneg Ω m₀ μ _ _
    have h_prod_le : 2 * @sigmaAlgebraDist Ω m₀ μ
          (G ⊔ MeasurableSpace.generateFrom {S n})
          (G ⊔ MeasurableSpace.generateFrom {B}) *
        (1 - @sigmaAlgebraDist Ω m₀ μ
          (G ⊔ MeasurableSpace.generateFrom {S n})
          (G ⊔ MeasurableSpace.generateFrom {B})) ≤ 2 * μ.real (S n ∆ B) := by
      have h1_le : 1 - @sigmaAlgebraDist Ω m₀ μ
          (G ⊔ MeasurableSpace.generateFrom {S n})
          (G ⊔ MeasurableSpace.generateFrom {B}) ≤ 1 := by linarith
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h_prod_le (by positivity))
  have h_tendsto_rogge : Tendsto (fun n ↦
      ∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
        (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (h_tendsto_symm.const_mul (4 * M ^ 2 * 2)))
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    have h := h_rogge_n n; linarith
  let In : ℕ → ℝ := fun n ↦
    ∫ ω in S n, (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω) ^ 2 ∂μ
  let Jn : ℕ → ℝ := fun n ↦
    ∫ ω in S n, (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ
  let IB : ℝ :=
    ∫ ω in B, (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ
  have h_int_GB : Integrable
      (fun ω ↦ (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2) μ :=
    (hX2.sub (hX2.condExp (by norm_num))).integrable_sq
  have h_tendsto_Jn : Tendsto Jn atTop (𝓝 IB) := by
    have h_set_tendsto := tendsto_setIntegral_of_antitone hSm hS_anti ⟨0, h_int_GB.integrableOn⟩
    simpa [Jn, IB, B] using h_set_tendsto
  have h_diff_tendsto : Tendsto (fun n ↦ In n - Jn n) atTop (𝓝 0) := by
    have h_bound : ∀ n, |In n - Jn n| ≤
        2 * Real.sqrt (∫ ω, (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ) *
            Real.sqrt (∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
              (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ) +
          ∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
            (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ := by
      intro n
      let f : Ω → ℝ := fun ω ↦ X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω
      let g : Ω → ℝ := fun ω ↦
        (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω -
          (μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω
      have hf_mem : MemLp f 2 μ := hX2.sub (hX2.condExp (by norm_num))
      have hg_mem : MemLp g 2 μ :=
        (hX2.condExp (by norm_num)).sub (hX2.condExp (by norm_num))
      have h_split : (fun ω ↦ (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω) ^ 2 -
          (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2) =
          fun ω ↦ 2 * (f ω * g ω) + g ω ^ 2 := by
        ext ω; dsimp [f, g]; ring
      have h_fg_int : Integrable (fun ω ↦ f ω * g ω) μ :=
        integrable_mul_of_memLp_two hf_mem hg_mem
      have h_sub_int : In n - Jn n =
          ∫ ω in S n, ((X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω) ^ 2 -
            (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2) ∂μ :=
        (integral_sub ((hX2.sub (hX2.condExp (by norm_num))).integrable_sq.integrableOn)
          h_int_GB.integrableOn).symm
      rw [h_sub_int, h_split, integral_add (h_fg_int.integrableOn.const_mul 2)
        hg_mem.integrable_sq.integrableOn, integral_const_mul]
      have h_cs : |∫ ω in S n, f ω * g ω ∂μ| ≤
          Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
        have h1 : |∫ ω in S n, f ω * g ω ∂μ| ≤ ∫ ω in S n, |f ω * g ω| ∂μ :=
          abs_integral_le_integral_abs
        have h2 : ∫ ω in S n, |f ω * g ω| ∂μ ≤ ∫ ω, |f ω * g ω| ∂μ :=
          setIntegral_le_integral (mX := m₀) h_fg_int.abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
        have h3 := integral_mul_le_sqrt_integral_sq hf_mem.abs hg_mem.abs
        simp only [Pi.abs_apply, sq_abs, ← abs_mul] at h3
        exact (h1.trans h2).trans h3
      have h_g_sq : |∫ ω in S n, g ω ^ 2 ∂μ| ≤ ∫ ω, g ω ^ 2 ∂μ := by
        rw [abs_of_nonneg (setIntegral_nonneg (hSm n) fun _ _ ↦ sq_nonneg _)]
        exact setIntegral_le_integral (mX := m₀) hg_mem.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have h_g_eq : (∫ ω, g ω ^ 2 ∂μ) =
          ∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
            (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp [g]; ring
      rw [h_g_eq] at h_cs h_g_sq
      calc |2 * ∫ ω in S n, f ω * g ω ∂μ + ∫ ω in S n, g ω ^ 2 ∂μ|
          ≤ |2 * ∫ ω in S n, f ω * g ω ∂μ| + |∫ ω in S n, g ω ^ 2 ∂μ| := abs_add_le _ _
        _ = 2 * |∫ ω in S n, f ω * g ω ∂μ| + |∫ ω in S n, g ω ^ 2 ∂μ| := by
            rw [abs_mul, abs_of_pos zero_lt_two]
        _ ≤ 2 * (Real.sqrt (∫ ω, f ω ^ 2 ∂μ) *
              Real.sqrt (∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
                (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ)) +
            ∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
              (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ := by linarith
        _ = 2 * Real.sqrt (∫ ω, (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ) *
              Real.sqrt (∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
                (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ) +
            ∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
              (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ := by ring
    have h_rhs_tendsto : Tendsto (fun n ↦
        2 * Real.sqrt (∫ ω, (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ) *
            Real.sqrt (∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
              (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ) +
          ∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
            (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ) atTop (𝓝 0) := by
      have h_sqrt_t : Tendsto (fun n ↦
          Real.sqrt (∫ ω, ((μ[X | G ⊔ MeasurableSpace.generateFrom {S n}]) ω -
            (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ)) atTop (𝓝 0) := by
        have hcomp := (Real.continuous_sqrt.continuousAt.tendsto (x := 0)).comp h_tendsto_rogge
        simpa [Function.comp_def] using hcomp
      simpa using ((h_sqrt_t.const_mul
        (2 * Real.sqrt (∫ ω, (X ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ))).add
        h_tendsto_rogge)
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h_rhs_tendsto (fun _ ↦ abs_nonneg _) h_bound)
  have h_tendsto_In : Tendsto In atTop (𝓝 IB) := by
    have h := h_diff_tendsto.add h_tendsto_Jn
    simpa [sub_add_cancel] using h
  have h_eq_n : ∀ n, (∫ x : S n,
      (@condVar (S n) (@Subtype.instMeasurableSpace Ω (· ∈ S n) m₀)
        (G.comap (Subtype.val : S n → Ω))
        (fun x : S n ↦ X x) (condSubtypeMeasure μ (S n))) x
        ∂(condSubtypeMeasure μ (S n))) = (μ.real (S n))⁻¹ * In n :=
    fun n ↦ condSubtypeMeasure_integral_condVar_eq_setIntegral hG (hSm n) (hSn_pos n) hX2
  have h_eq_B : (∫ x : B,
      (@condVar B (@Subtype.instMeasurableSpace Ω (· ∈ B) m₀)
        (G.comap (Subtype.val : B → Ω))
        (fun x : B ↦ X x) (condSubtypeMeasure μ B)) x
        ∂(condSubtypeMeasure μ B)) = (μ.real B)⁻¹ * IB :=
    condSubtypeMeasure_integral_condVar_eq_setIntegral hG hBm hBpos hX2
  rw [show (fun n ↦ ∫ x : S n,
      (@condVar (S n) (@Subtype.instMeasurableSpace Ω (· ∈ S n) m₀) (G.comap Subtype.val)
        (fun x : S n ↦ X x) (condSubtypeMeasure μ (S n))) x
        ∂(condSubtypeMeasure μ (S n))) = fun n ↦ (μ.real (S n))⁻¹ * In n from
      funext h_eq_n, h_eq_B]
  exact h_tendsto_inv.mul h_tendsto_In

private theorem nearMem_iInter_of_antitone_measurable {Ω : Type*} {G : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ m₀)
    {S : ℕ → Set Ω} (hSm : ∀ n, MeasurableSet (S n)) (hS_anti : Antitone S)
    {δ : ℝ} (hδ : 0 ≤ δ) (hS_near : ∀ n, NearMem μ G δ (S n)) :
    NearMem μ G δ (⋂ n, S n) :=
  (lemma_falling_sequence hG MeasurableSet.univ hSm (fun _ _ hij ↦ hS_anti hij.le) hδ le_rfl
    fun n ↦ ⟨hS_near n, by rw [nearSubset_iff]; simp⟩).1

/-- Equivalence of $(\delta, \varepsilon)$-common knowledge, measurable hierarchical $(\delta,
\varepsilon)$-common knowledge, and measurable alternating hierarchical $(\delta,
\varepsilon)$-common knowledge of a bounded random variable $X$ on a positive-mass event $B$
(`\label{prop:equivalences_of_near_common_knowledge_X}`). -/
theorem prop_equivalences_of_near_common_knowledge_X {Ω : Type*}
    {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {X : Ω → ℝ} (hX : MemLp X ∞ μ)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (_hε : 0 ≤ ε) :
    List.TFAE [
      RVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B,
      MeasurableHierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B,
      MeasurableAltHierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B
    ] := by
  tfae_have 1 → 2 := by
    intro h
    rw [rvNearCommonKnowledgeOn_iff_and] at h
    exact ⟨fun _ ↦ B, fun _ ↦ B, fun _ ↦ ⟨hB, hB⟩, fun _ ↦ h,
      fun _ ↦ ⟨by simp, by simp⟩, by simp [Set.iInter_const]⟩
  tfae_have 2 → 3 := by
    rintro ⟨C, D, hCDm, hCD, hsub, rfl⟩
    obtain ⟨hS_anti, h_inter⟩ := altHier_seq_from_hier C D hsub
    refine ⟨fun n ↦ if Odd n then C n else D n, ?_,
      h_inter, fun i j hij ↦ hS_anti hij.le, ?_, ?_⟩
    · intro n; dsimp only; split_ifs
      · exact (hCDm n).1
      · exact (hCDm n).2
    · intro n hn; dsimp only; rw [ite_eq_left hn]; exact (hCD n).1
    · intro n hn; dsimp only; rw [ite_eq_right (Nat.not_odd_iff_even.2 hn)]; exact (hCD n).2
  tfae_have 3 → 1 := by
    rintro ⟨S, hSm, rfl, hS_anti, hS1, hS2⟩
    let B : Set Ω := ⋂ n, S n
    have hBm : MeasurableSet B := MeasurableSet.iInter hSm
    let C : ℕ → Set Ω := fun n ↦ S (2 * n + 1)
    let D : ℕ → Set Ω := fun n ↦ S (2 * n)
    have hCm : ∀ n, MeasurableSet (C n) := fun n ↦ hSm (2 * n + 1)
    have hDm : ∀ n, MeasurableSet (D n) := fun n ↦ hSm (2 * n)
    have hC_anti : Antitone C :=
      antitone_nat_of_succ_le fun n ↦ hS_anti (2 * (n + 1) + 1) (2 * n + 1) (by omega)
    have hD_anti : Antitone D :=
      antitone_nat_of_succ_le fun n ↦ hS_anti (2 * (n + 1)) (2 * n) (by omega)
    have hC_inter : (⋂ n, C n) = B := by
      refine Subset.antisymm (Set.subset_iInter fun m ↦ ?_)
        (Set.subset_iInter fun n ↦ Set.iInter_subset S (2 * n + 1))
      exact (Set.iInter_subset C m).trans (hS_anti (2 * m + 1) m (by omega))
    have hD_inter : (⋂ n, D n) = B := by
      refine Subset.antisymm (Set.subset_iInter fun m ↦ ?_)
        (Set.subset_iInter fun n ↦ Set.iInter_subset S (2 * n))
      by_cases hm0 : m = 0
      · subst hm0; exact Set.iInter_subset D 0
      · exact (Set.iInter_subset D m).trans (hS_anti (2 * m) m (by omega))
    have hC_rv : ∀ n, RVNearKnowsOn μ G₁ δ ε X (C n) := fun n ↦ hS1 (2 * n + 1) ⟨n, rfl⟩
    have hD_rv : ∀ n, RVNearKnowsOn μ G₂ δ ε X (D n) := fun n ↦ hS2 (2 * n) ⟨n, by ring⟩
    have h_near1 : NearMem μ G₁ δ B := by
      rw [← hC_inter]
      exact nearMem_iInter_of_antitone_measurable hG₁ hCm hC_anti hδ fun n ↦ (hC_rv n).1
    have h_near2 : NearMem μ G₂ δ B := by
      rw [← hD_inter]
      exact nearMem_iInter_of_antitone_measurable hG₂ hDm hD_anti hδ fun n ↦ (hD_rv n).1
    have h_inf1 : IsEpsInformed (condSubtypeMeasure μ B) (G₁.comap Subtype.val) ε
        (fun x : B ↦ X x) := by
      rw [isEpsInformed_iff]
      have h_tendsto := tendsto_condSubtypeMeasure_integral_condVar_of_antitone hG₁ hX hCm hC_anti
        (by rwa [hC_inter])
      have h_le_eps : ∀ n, ∫ x : C n,
          (@condVar (C n) (@Subtype.instMeasurableSpace Ω (· ∈ C n) m₀) (G₁.comap Subtype.val)
            (fun x : C n ↦ X x) (condSubtypeMeasure μ (C n))) x
            ∂(condSubtypeMeasure μ (C n)) ≤ ε :=
        fun n ↦ (isEpsInformed_iff _ _ _ _).1 (hC_rv n).2
      have h_lim_le : ∫ x : (⋂ n, C n),
          (@condVar (⋂ n, C n) (@Subtype.instMeasurableSpace Ω (· ∈ ⋂ n, C n) m₀)
            (G₁.comap Subtype.val) (fun x : (⋂ n, C n) ↦ X x)
            (condSubtypeMeasure μ (⋂ n, C n))) x
            ∂(condSubtypeMeasure μ (⋂ n, C n)) ≤ ε :=
        le_of_tendsto h_tendsto (Eventually.of_forall h_le_eps)
      rw [hC_inter] at h_lim_le
      exact h_lim_le
    have h_inf2 : IsEpsInformed (condSubtypeMeasure μ B) (G₂.comap Subtype.val) ε
        (fun x : B ↦ X x) := by
      rw [isEpsInformed_iff]
      have h_tendsto := tendsto_condSubtypeMeasure_integral_condVar_of_antitone hG₂ hX hDm hD_anti
        (by rwa [hD_inter])
      have h_le_eps : ∀ n, ∫ x : D n,
          (@condVar (D n) (@Subtype.instMeasurableSpace Ω (· ∈ D n) m₀) (G₂.comap Subtype.val)
            (fun x : D n ↦ X x) (condSubtypeMeasure μ (D n))) x
            ∂(condSubtypeMeasure μ (D n)) ≤ ε :=
        fun n ↦ (isEpsInformed_iff _ _ _ _).1 (hD_rv n).2
      have h_lim_le : ∫ x : (⋂ n, D n),
          (@condVar (⋂ n, D n) (@Subtype.instMeasurableSpace Ω (· ∈ ⋂ n, D n) m₀)
            (G₂.comap Subtype.val) (fun x : (⋂ n, D n) ↦ X x)
            (condSubtypeMeasure μ (⋂ n, D n))) x
            ∂(condSubtypeMeasure μ (⋂ n, D n)) ≤ ε :=
        le_of_tendsto h_tendsto (Eventually.of_forall h_le_eps)
      rw [hD_inter] at h_lim_le
      exact h_lim_le
    exact (rvNearCommonKnowledgeOn_iff_and _ _ _ _ _ _ _).2
      ⟨⟨h_near1, h_inf1⟩, ⟨h_near2, h_inf2⟩⟩
  tfae_finish

/-- Direct equivalence between `RVNearCommonKnowledgeOn` and
`MeasurableHierRVNearCommonKnowledgeOn`. -/
theorem rvNearCommonKnowledgeOn_iff_measurableHier {Ω : Type*}
    {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {X : Ω → ℝ} (hX : MemLp X ∞ μ)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    RVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B ↔
      MeasurableHierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B :=
  (prop_equivalences_of_near_common_knowledge_X hG₁ hG₂ hX hB hBpos hδ hε).out 1 2

/-- Direct equivalence between `RVNearCommonKnowledgeOn` and
`MeasurableAltHierRVNearCommonKnowledgeOn`. -/
theorem rvNearCommonKnowledgeOn_iff_measurableAltHier {Ω : Type*}
    {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {X : Ω → ℝ} (hX : MemLp X ∞ μ)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    RVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B ↔
      MeasurableAltHierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B :=
  (prop_equivalences_of_near_common_knowledge_X hG₁ hG₂ hX hB hBpos hδ hε).out 1 3

/-- Direct equivalence between `MeasurableHierRVNearCommonKnowledgeOn` and
`MeasurableAltHierRVNearCommonKnowledgeOn`. -/
theorem measurableHierRV_iff_measurableAltHierRV {Ω : Type*}
    {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {X : Ω → ℝ} (hX : MemLp X ∞ μ)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    MeasurableHierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B ↔
      MeasurableAltHierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B :=
  (prop_equivalences_of_near_common_knowledge_X hG₁ hG₂ hX hB hBpos hδ hε).out 2 3

/-- On a discrete (`m₀ = ⊤`) probability space, arbitrary sequences of sets are automatically
measurable, so `RVNearCommonKnowledgeOn`, `HierRVNearCommonKnowledgeOn`, and
`AltHierRVNearCommonKnowledgeOn` are pairwise equivalent without extra measurability hypotheses. -/
theorem prop_equivalences_of_near_common_knowledge_X_top {Ω : Type*}
    {G₁ G₂ : MeasurableSpace Ω} {μ : @Measure Ω ⊤} [@IsProbabilityMeasure Ω ⊤ μ]
    {X : Ω → ℝ} (hX : @MemLp Ω ℝ ⊤ _ _ X ∞ μ)
    {B : Set Ω} (hBpos : 0 < @Measure.real Ω ⊤ μ B)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    List.TFAE [
      @RVNearCommonKnowledgeOn Ω ⊤ μ G₁ G₂ δ ε X B,
      @HierRVNearCommonKnowledgeOn Ω ⊤ μ G₁ G₂ δ ε X B,
      @AltHierRVNearCommonKnowledgeOn Ω ⊤ μ G₁ G₂ δ ε X B
    ] := by
  tfae_have 1 → 2 := rvNearCommonKnowledgeOn_imp_hier
  tfae_have 2 → 3 := hierRVNearCommonKnowledgeOn_imp_altHier
  tfae_have 3 → 1 := by
    intro h
    rw [altHierRVNearCommonKnowledgeOn_def] at h
    rcases h with ⟨S, h_inter, h_anti, hS1, hS2⟩
    have hm_alt : MeasurableAltHierRVNearCommonKnowledgeOn (m₀ := ⊤) μ G₁ G₂ δ ε X B :=
      ⟨S, fun _ ↦ MeasurableSpace.measurableSet_top, h_inter, h_anti, hS1, hS2⟩
    exact ((prop_equivalences_of_near_common_knowledge_X (m₀ := ⊤) le_top le_top hX
      MeasurableSpace.measurableSet_top hBpos hδ hε).out 3 1).1 hm_alt
  tfae_finish

end HierarchicalEquivalences

/-! ### Section 4.3 Continued: Local Quantitative Agreement Theorem (Theorem 4.21) -/

section LocalAgreement

private theorem condSubtypeMeasure_integral_sub_condExp_sq_le {Ω : Type*}
    {G : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG : G ≤ m₀) {X : Ω → ℝ} (hX : MemLp X ∞ μ)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {δ : ℝ} (hnear : NearMem μ G δ B) :
    Real.sqrt (∫ x : B,
        ((μ[X | G]) x - ((condSubtypeMeasure μ B)[fun x : B ↦ X x | G.comap Subtype.val]) x) ^ 2
          ∂(condSubtypeMeasure μ B)) ≤
      2 * Real.sqrt (2 * δ) * (eLpNorm X ∞ μ).toReal := by
  have hX2 : MemLp X 2 μ := hX.mono_exponent le_top
  have hX_int : Integrable X μ := hX2.integrable one_le_two
  let M : ℝ := (eLpNorm X ∞ μ).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have h_ae_sup := condExp_condSubtypeMeasure_ae_eq (m₀ := m₀) hG hB hBpos hX_int
  have h_int_congr : (∫ x : B,
      ((μ[X | G]) x - ((condSubtypeMeasure μ B)[fun x : B ↦ X x | G.comap Subtype.val]) x) ^ 2
        ∂(condSubtypeMeasure μ B)) =
      ∫ x : B, ((μ[X | G]) x - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) x) ^ 2
        ∂(condSubtypeMeasure μ B) := by
    refine integral_congr_ae ?_
    filter_upwards [h_ae_sup] with x hx; rw [hx]
  have h_sub_int : IntegrableOn
      (fun ω ↦ ((μ[X | G]) ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2) B μ :=
    ((hX2.condExp (by norm_num)).sub (hX2.condExp (by norm_num))).integrable_sq.integrableOn
  rw [h_int_congr, integral_condSubtypeMeasure hB h_sub_int]
  have h_set_le :
      ∫ ω in B, ((μ[X | G]) ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ ≤
      ∫ ω, ((μ[X | G]) ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ :=
    setIntegral_le_integral (mX := m₀)
      ((hX2.condExp (by norm_num)).sub (hX2.condExp (by norm_num))).integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hGB : G ⊔ MeasurableSpace.generateFrom {B} ≤ m₀ :=
    sup_le hG (MeasurableSpace.generateFrom_le (by simp [hB]))
  have hd_le :
      @sigmaAlgebraDist Ω m₀ μ G (G ⊔ MeasurableSpace.generateFrom {B}) ≤ δ * μ.real B := by
    rcases hnear with ⟨G', hG'm, hG'le⟩
    refine (sigmaAlgebraDist_sup_generateFrom_singleton_le (mΩ := m₀) hG hB).trans ?_
    exact (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg⟩ ⟨G', hG'm⟩).trans
      (by linarith)
  have hd_nonneg : 0 ≤ @sigmaAlgebraDist Ω m₀ μ G (G ⊔ MeasurableSpace.generateFrom {B}) :=
    @sigmaAlgebraDist_nonneg Ω m₀ μ G (G ⊔ MeasurableSpace.generateFrom {B})
  have h_rogge : ∫ ω, ((μ[X | G]) ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ ≤
      8 * δ * M ^ 2 * μ.real B := by
    have h1 := integral_condExp_sub_condExp_sq_le_of_memLp_top (mΩ := m₀) hG hGB hX
    have h1_le : 1 - @sigmaAlgebraDist Ω m₀ μ G (G ⊔ MeasurableSpace.generateFrom {B}) ≤ 1 := by
      linarith
    have h2 : 2 * @sigmaAlgebraDist Ω m₀ μ G (G ⊔ MeasurableSpace.generateFrom {B}) *
        (1 - @sigmaAlgebraDist Ω m₀ μ G (G ⊔ MeasurableSpace.generateFrom {B})) ≤
        2 * (δ * μ.real B) := by
      nlinarith
    have h3 : 4 * M ^ 2 * (2 * @sigmaAlgebraDist Ω m₀ μ G (G ⊔ MeasurableSpace.generateFrom {B}) *
        (1 - @sigmaAlgebraDist Ω m₀ μ G (G ⊔ MeasurableSpace.generateFrom {B}))) ≤
        4 * M ^ 2 * (2 * (δ * μ.real B)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith [h1.trans h3]
  have h_quot : (μ.real B)⁻¹ *
      ∫ ω in B, ((μ[X | G]) ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ ≤
      8 * δ * M ^ 2 := by
    have h1 : (μ.real B)⁻¹ *
        ∫ ω in B, ((μ[X | G]) ω - (μ[X | G ⊔ MeasurableSpace.generateFrom {B}]) ω) ^ 2 ∂μ ≤
        (μ.real B)⁻¹ * (8 * δ * M ^ 2 * μ.real B) :=
      mul_le_mul_of_nonneg_left (h_set_le.trans h_rogge) (inv_nonneg.2 hBpos.le)
    have h_eq : (μ.real B)⁻¹ * (8 * δ * M ^ 2 * μ.real B) = 8 * δ * M ^ 2 := by
      rw [mul_comm (8 * δ * M ^ 2) (μ.real B), ← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]
    linarith
  have h_sqrt := Real.sqrt_le_sqrt h_quot
  have h_rhs : Real.sqrt (8 * δ * M ^ 2) = 2 * Real.sqrt (2 * δ) * M := by
    have h_split : 8 * δ * M ^ 2 = (2 ^ 2 * (2 * δ)) * M ^ 2 := by ring
    have hδ_nonneg : 0 ≤ δ := by
      rcases hnear with ⟨G', _, hG'le⟩
      have h0 : 0 ≤ μ.real (B ∆ G') := measureReal_nonneg
      nlinarith
    rw [h_split, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq zero_le_two, Real.sqrt_sq hM_nonneg]
  rwa [h_rhs] at h_sqrt

/-- Local quantitative Aumann agreement theorem (`\label{theo:localaumann}`): if
$X \in L^\infty(\mu)$ and the restricted posteriors $\mathbb{E}_{\mu_B}[X \mid G_i]$ are
$(\delta, \varepsilon)$-common knowledge on a positive-mass measurable event $B$, then
$$\mathbb{E}_{\mu_B}[(\mu[X \mid G_1] - \mu[X \mid G_2])^2]
  \le 64 \delta \|X\|_{L^\infty(\mu)}^2 + 4 \sqrt{\varepsilon} \|X\|_{L^\infty(\mu)}.$$ -/
theorem theo_localaumann {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    {X : Ω → ℝ} (hX : MemLp X ∞ μ)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h₁ : RVNearCommonKnowledgeOn μ G₁ G₂ δ ε
      (μ[X | G₁ ⊔ MeasurableSpace.generateFrom {B}]) B)
    (h₂ : RVNearCommonKnowledgeOn μ G₁ G₂ δ ε
      (μ[X | G₂ ⊔ MeasurableSpace.generateFrom {B}]) B) :
    (∫ x : B, ((μ[X | G₁]) x - (μ[X | G₂]) x) ^ 2 ∂(condSubtypeMeasure μ B)) ≤
      64 * δ * (eLpNorm X ∞ μ).toReal ^ 2 +
        4 * Real.sqrt ε * (eLpNorm X ∞ μ).toReal := by
  let μ_B := condSubtypeMeasure μ B
  have hprobB : IsProbabilityMeasure μ_B := isProbabilityMeasure_condSubtypeMeasure hB hBpos
  let G₁B := G₁.comap (Subtype.val : B → Ω)
  let G₂B := G₂.comap (Subtype.val : B → Ω)
  have hG₁B : G₁B ≤ Subtype.instMeasurableSpace := MeasurableSpace.comap_mono hG₁
  have hG₂B : G₂B ≤ Subtype.instMeasurableSpace := MeasurableSpace.comap_mono hG₂
  let X_B : B → ℝ := fun x : B ↦ X x
  have hX2 : MemLp X 2 μ := hX.mono_exponent le_top
  have hX_int : Integrable X μ := hX2.integrable one_le_two
  have hXB_mem : MemLp X_B 2 μ_B := memLp_comp_coe_condSubtypeMeasure hB hBpos hX2
  have h_ceG₁ : MemLp (μ[X | G₁]) 2 μ := hX2.condExp (by norm_num)
  have h_ceG₂ : MemLp (μ[X | G₂]) 2 μ := hX2.condExp (by norm_num)
  let M : ℝ := (eLpNorm X ∞ μ).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have h_near1 : NearMem μ G₁ δ B := ((rvNearCommonKnowledgeOn_iff_and _ _ _ _ _ _ _).1 h₁).1.1
  have h_near2 : NearMem μ G₂ δ B := ((rvNearCommonKnowledgeOn_iff_and _ _ _ _ _ _ _).1 h₂).2.1
  have h_t1 := condSubtypeMeasure_integral_sub_condExp_sq_le hG₁ hX hB hBpos h_near1
  have h_t3 := condSubtypeMeasure_integral_sub_condExp_sq_le hG₂ hX hB hBpos h_near2
  have h_ae1 : (fun x : B ↦ (μ_B[X_B | G₁B]) x) =ᵐ[μ_B]
      fun x : B ↦ (μ[X | G₁ ⊔ MeasurableSpace.generateFrom {B}]) x :=
    condExp_condSubtypeMeasure_ae_eq (m₀ := m₀) hG₁ hB hBpos hX_int
  have h_ae2 : (fun x : B ↦ (μ_B[X_B | G₂B]) x) =ᵐ[μ_B]
      fun x : B ↦ (μ[X | G₂ ⊔ MeasurableSpace.generateFrom {B}]) x :=
    condExp_condSubtypeMeasure_ae_eq (m₀ := m₀) hG₂ hB hBpos hX_int
  have h_ci1 : IsEpsCommonInfo μ_B G₁B G₂B ε (μ_B[X_B | G₁B]) := by
    have h_raw := ((rvNearCommonKnowledgeOn_iff_and _ _ _ _ _ _ _).1 h₁).2
    have h_sub1 : IsEpsInformed μ_B G₁B ε
        (fun x : B ↦ (μ[X | G₁ ⊔ MeasurableSpace.generateFrom {B}]) x) :=
      ((rvNearCommonKnowledgeOn_iff_and _ _ _ _ _ _ _).1 h₁).1.2
    have h_sub2 : IsEpsInformed μ_B G₂B ε
        (fun x : B ↦ (μ[X | G₁ ⊔ MeasurableSpace.generateFrom {B}]) x) := h_raw.2
    refine (isEpsCommonInfo_iff _ _ _ _ _).2 ⟨?_, ?_⟩
    · rw [isEpsInformed_iff]
      rw [integral_congr_ae (condVar_congr_ae h_ae1)]
      exact (isEpsInformed_iff _ _ _ _).1 h_sub1
    · rw [isEpsInformed_iff]
      rw [integral_congr_ae (condVar_congr_ae h_ae1)]
      exact (isEpsInformed_iff _ _ _ _).1 h_sub2
  have h_ci2 : IsEpsCommonInfo μ_B G₁B G₂B ε (μ_B[X_B | G₂B]) := by
    have h_raw := ((rvNearCommonKnowledgeOn_iff_and _ _ _ _ _ _ _).1 h₂).2
    have h_sub1 : IsEpsInformed μ_B G₁B ε
        (fun x : B ↦ (μ[X | G₂ ⊔ MeasurableSpace.generateFrom {B}]) x) :=
      ((rvNearCommonKnowledgeOn_iff_and _ _ _ _ _ _ _).1 h₂).1.2
    have h_sub2 : IsEpsInformed μ_B G₂B ε
        (fun x : B ↦ (μ[X | G₂ ⊔ MeasurableSpace.generateFrom {B}]) x) := h_raw.2
    refine (isEpsCommonInfo_iff _ _ _ _ _).2 ⟨?_, ?_⟩
    · rw [isEpsInformed_iff]
      rw [integral_congr_ae (condVar_congr_ae h_ae2)]
      exact (isEpsInformed_iff _ _ _ _).1 h_sub1
    · rw [isEpsInformed_iff]
      rw [integral_congr_ae (condVar_congr_ae h_ae2)]
      exact (isEpsInformed_iff _ _ _ _).1 h_sub2
  let mB_inst : MeasurableSpace B := @Subtype.instMeasurableSpace Ω (· ∈ B) m₀
  have h_glob := theo_globalaumann (G₁ := G₁B) (G₂ := G₂B)
    (m₀ := mB_inst) hG₁B hG₂B hXB_mem hε h_ci1 h_ci2
  have h_varXB : (@variance B mB_inst X_B μ_B) ≤ M ^ 2 := by
    rw [variance_eq_integral hXB_mem.aemeasurable]
    let mB : ℝ := ∫ x : B, X_B x ∂μ_B
    have hXB1 : Integrable X_B μ_B := hXB_mem.integrable one_le_two
    have h_id : ∫ x : B, (X_B x - mB) ^ 2 ∂μ_B ≤ ∫ x : B, X_B x ^ 2 ∂μ_B := by
      have h_alg : (fun x : B ↦ X_B x ^ 2) =
          fun x : B ↦ ((X_B x - mB) ^ 2 + 2 * mB * (X_B x - mB)) + mB ^ 2 := by ext x; ring
      have h_int1 : Integrable (fun x : B ↦ (X_B x - mB) ^ 2) μ_B :=
        (hXB_mem.sub (memLp_const mB)).integrable_sq
      have h_int2 : Integrable (fun x : B ↦ 2 * mB * (X_B x - mB)) μ_B :=
        (hXB1.sub (integrable_const mB)).const_mul _
      have h_add1 := integral_add h_int1 h_int2
      have h_add2 := integral_add (h_int1.add h_int2) (integrable_const (mB ^ 2))
      simp only [Pi.add_apply] at h_add1 h_add2
      rw [h_alg, h_add2, h_add1, integral_const_mul, integral_sub hXB1 (integrable_const mB)]
      have h_zero : ∫ x : B, X_B x ∂μ_B - ∫ _ : B, mB ∂μ_B = 0 := by simp [mB]
      rw [h_zero, mul_zero, add_zero]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith [sq_nonneg mB]
    have h_sq_le : ∫ x : B, X_B x ^ 2 ∂μ_B ≤ M ^ 2 := by
      rw [integral_condSubtypeMeasure hB hX2.integrable_sq.integrableOn]
      have hae_le : (fun ω ↦ X ω ^ 2) ≤ᵐ[μ] fun _ ↦ M ^ 2 := by
        have hae_enorm : ∀ᵐ ω ∂μ, ‖X ω‖ₑ ≤ eLpNorm X ∞ μ := by
          rw [eLpNorm_exponent_top hX.aestronglyMeasurable]; exact ae_le_eLpNormEssSup
        filter_upwards [hae_enorm] with ω hω
        have h_abs : |X ω| ≤ M := by
          have h1 := ENNReal.toReal_mono hX.eLpNorm_ne_top hω
          rwa [toReal_eNorm, Real.norm_eq_abs] at h1
        nlinarith [abs_nonneg (X ω), abs_le.1 h_abs]
      have h_set_le : ∫ ω in B, X ω ^ 2 ∂μ ≤ ∫ _ω in B, M ^ 2 ∂μ :=
        setIntegral_mono_ae hX2.integrable_sq.integrableOn (integrable_const _) hae_le
      rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real B) (M ^ 2)] at h_set_le
      have h_mul := mul_le_mul_of_nonneg_left h_set_le (inv_nonneg.2 hBpos.le)
      rwa [← mul_assoc, mul_comm ((μ.real B)⁻¹) (M ^ 2), mul_assoc,
        inv_mul_cancel₀ hBpos.ne', mul_one] at h_mul
    exact h_id.trans h_sq_le
  have h_t2 : Real.sqrt (∫ x : B, ((μ_B[X_B | G₁B]) x - (μ_B[X_B | G₂B]) x) ^ 2 ∂μ_B) ≤
      Real.sqrt (2 * Real.sqrt ε * M) := by
    have h1 : ε * (@variance B mB_inst X_B μ_B) ≤ ε * M ^ 2 :=
      mul_le_mul_of_nonneg_left h_varXB hε
    have h2 : Real.sqrt (ε * (@variance B mB_inst X_B μ_B)) ≤
        Real.sqrt ε * M := by
      calc Real.sqrt (ε * (@variance B mB_inst X_B μ_B))
          ≤ Real.sqrt (ε * M ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt ε * M := by rw [Real.sqrt_mul hε, Real.sqrt_sq hM_nonneg]
    exact Real.sqrt_le_sqrt (h_glob.trans (by linarith))
  let f₁ : B → ℝ := fun x ↦ (μ[X | G₁]) x - (μ_B[X_B | G₁B]) x
  let f₂ : B → ℝ := fun x ↦ (μ_B[X_B | G₁B]) x - (μ_B[X_B | G₂B]) x
  let f₃ : B → ℝ := fun x ↦ (μ_B[X_B | G₂B]) x - (μ[X | G₂]) x
  have hf₁ : MemLp f₁ 2 μ_B :=
    (memLp_comp_coe_condSubtypeMeasure hB hBpos h_ceG₁).sub (hXB_mem.condExp (by norm_num))
  have hf₂ : MemLp f₂ 2 μ_B :=
    (hXB_mem.condExp (by norm_num)).sub (hXB_mem.condExp (by norm_num))
  have hf₃ : MemLp f₃ 2 μ_B :=
    (hXB_mem.condExp (by norm_num)).sub (memLp_comp_coe_condSubtypeMeasure hB hBpos h_ceG₂)
  have h_sum_eq : (fun x : B ↦ ((μ[X | G₁]) x - (μ[X | G₂]) x) ^ 2) =
      fun x : B ↦ ((f₁ x + f₂ x) + f₃ x) ^ 2 := by
    ext x; dsimp [f₁, f₂, f₃]; ring
  have htri1 := @sqrt_integral_add_sq_le B mB_inst μ_B (f₁ + f₂) f₃ (hf₁.add hf₂) hf₃
  have htri2 := @sqrt_integral_add_sq_le B mB_inst μ_B f₁ f₂ hf₁ hf₂
  have h_f₃_symm : (∫ x : B, f₃ x ^ 2 ∂μ_B) =
      ∫ x : B, ((μ[X | G₂]) x - (μ_B[X_B | G₂B]) x) ^ 2 ∂μ_B := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp [f₃]; ring
  rw [h_f₃_symm] at htri1
  dsimp only [Pi.add_apply] at htri1
  have h_norm_le : Real.sqrt (∫ x : B, ((μ[X | G₁]) x - (μ[X | G₂]) x) ^ 2 ∂μ_B) ≤
      4 * Real.sqrt (2 * δ) * M + Real.sqrt (2 * Real.sqrt ε * M) := by
    rw [h_sum_eq]
    have h1 : Real.sqrt (∫ x : B, ((f₁ x + f₂ x) + f₃ x) ^ 2 ∂μ_B) ≤
        Real.sqrt (∫ x : B, f₁ x ^ 2 ∂μ_B) + Real.sqrt (∫ x : B, f₂ x ^ 2 ∂μ_B) +
          Real.sqrt (∫ x : B, ((μ[X | G₂]) x - (μ_B[X_B | G₂B]) x) ^ 2 ∂μ_B) := by linarith
    dsimp [f₁, f₂] at h1
    linarith [h_t1, h_t2, h_t3]
  have h_int_nonneg : 0 ≤ ∫ x : B, ((μ[X | G₁]) x - (μ[X | G₂]) x) ^ 2 ∂μ_B :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h_sqrt_nn : 0 ≤ Real.sqrt (∫ x : B, ((μ[X | G₁]) x - (μ[X | G₂]) x) ^ 2 ∂μ_B) :=
    Real.sqrt_nonneg _
  have h_rhs_nonneg : 0 ≤ 4 * Real.sqrt (2 * δ) * M + Real.sqrt (2 * Real.sqrt ε * M) :=
    by positivity
  have h_sq : ∫ x : B, ((μ[X | G₁]) x - (μ[X | G₂]) x) ^ 2 ∂μ_B ≤
      (4 * Real.sqrt (2 * δ) * M + Real.sqrt (2 * Real.sqrt ε * M)) ^ 2 := by
    calc ∫ x : B, ((μ[X | G₁]) x - (μ[X | G₂]) x) ^ 2 ∂μ_B
        = (Real.sqrt (∫ x : B, ((μ[X | G₁]) x - (μ[X | G₂]) x) ^ 2 ∂μ_B)) ^ 2 :=
            (Real.sq_sqrt h_int_nonneg).symm
      _ ≤ (4 * Real.sqrt (2 * δ) * M + Real.sqrt (2 * Real.sqrt ε * M)) ^ 2 :=
            sq_le_sq' (by linarith) h_norm_le
  have h_ab : (4 * Real.sqrt (2 * δ) * M + Real.sqrt (2 * Real.sqrt ε * M)) ^ 2 ≤
      2 * ((4 * Real.sqrt (2 * δ) * M) ^ 2 + (Real.sqrt (2 * Real.sqrt ε * M)) ^ 2) := by
    nlinarith [sq_nonneg (4 * Real.sqrt (2 * δ) * M - Real.sqrt (2 * Real.sqrt ε * M))]
  have h_term1 : (4 * Real.sqrt (2 * δ) * M) ^ 2 = 32 * δ * M ^ 2 := by
    calc (4 * Real.sqrt (2 * δ) * M) ^ 2 = 16 * (Real.sqrt (2 * δ)) ^ 2 * M ^ 2 := by ring
      _ = 16 * (2 * δ) * M ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = 32 * δ * M ^ 2 := by ring
  have h_term2 : (Real.sqrt (2 * Real.sqrt ε * M)) ^ 2 = 2 * Real.sqrt ε * M :=
    Real.sq_sqrt (by positivity)
  rw [h_term1, h_term2] at h_ab
  linarith [h_sq.trans h_ab]

/-- Set-integral form of `theo_localaumann` directly on the ambient probability space $(\Omega,
m_0, \mu)$:
$$\frac{1}{\mu(B)} \int_B (\mu[X \mid G_1] - \mu[X \mid G_2])^2 \, d\mu
  \le 64 \delta \|X\|_{L^\infty(\mu)}^2 + 4 \sqrt{\varepsilon} \|X\|_{L^\infty(\mu)}.$$ -/
theorem theo_localaumann_setIntegral {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀) {X : Ω → ℝ} (hX : MemLp X ∞ μ)
    {B : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ.real B)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h₁ : RVNearCommonKnowledgeOn μ G₁ G₂ δ ε
      (μ[X | G₁ ⊔ MeasurableSpace.generateFrom {B}]) B)
    (h₂ : RVNearCommonKnowledgeOn μ G₁ G₂ δ ε
      (μ[X | G₂ ⊔ MeasurableSpace.generateFrom {B}]) B) :
    (μ.real B)⁻¹ * ∫ ω in B, ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 ∂μ ≤
      64 * δ * (eLpNorm X ∞ μ).toReal ^ 2 +
        4 * Real.sqrt ε * (eLpNorm X ∞ μ).toReal := by
  have hX2 : MemLp X 2 μ := hX.mono_exponent le_top
  have h_int : Integrable (fun ω ↦ ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2) μ :=
    ((hX2.condExp (by norm_num)).sub (hX2.condExp (by norm_num))).integrable_sq
  rw [← integral_condSubtypeMeasure hB h_int.integrableOn]
  exact theo_localaumann hG₁ hG₂ hX hB hBpos hδ hε h₁ h₂

end LocalAgreement

/-! ### Non-Vacuity Benchmark for Section 4 -/

section NonVacuityWitness

private abbrev fin4PairSigmaRV (a b : Fin 4) : MeasurableSpace (Fin 4) :=
  MeasurableSpace.generateFrom {({a, b} : Set (Fin 4))}

private theorem measurableSet_generateFrom_singleton_fin4RV {E s : Set (Fin 4)}
    (hs : MeasurableSet[MeasurableSpace.generateFrom {E}] s) :
    s = ∅ ∨ s = Set.univ ∨ s = E ∨ s = Eᶜ := by
  induction hs with
  | basic u hu =>
    rcases Set.mem_singleton_iff.1 hu with rfl
    exact Or.inr (Or.inr (Or.inl rfl))
  | empty => exact Or.inl rfl
  | compl u _ ih =>
    rcases ih with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl Set.compl_empty)
    · exact Or.inl Set.compl_univ
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (compl_compl E)))
  | iUnion f _ ih =>
    classical
    by_cases hU : ∃ n, f n = Set.univ
    · rcases hU with ⟨n, hn⟩
      exact Or.inr (Or.inl (Set.Subset.antisymm (Set.subset_univ _)
        (hn ▸ Set.subset_iUnion f n)))
    · by_cases hBoth : (∃ n, f n = E) ∧ (∃ m, f m = Eᶜ)
      · rcases hBoth with ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
        refine Or.inr (Or.inl (Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_))
        by_cases hx : x ∈ E
        · exact Set.mem_iUnion.2 ⟨n, hn.symm ▸ hx⟩
        · exact Set.mem_iUnion.2 ⟨m, hm.symm ▸ hx⟩
      · by_cases hE : ∃ n, f n = E
        · rcases hE with ⟨n, hn⟩
          refine Or.inr (Or.inr (Or.inl (Set.Subset.antisymm ?_ (hn ▸ Set.subset_iUnion f n))))
          intro x hx
          rcases Set.mem_iUnion.1 hx with ⟨k, hxk⟩
          rcases ih k with hk | hk | hk | hk
          · simp [hk] at hxk
          · exact absurd hk (fun h ↦ hU ⟨k, h⟩)
          · rwa [hk] at hxk
          · exact absurd ⟨⟨n, hn⟩, ⟨k, hk⟩⟩ hBoth
        · by_cases hEc : ∃ n, f n = Eᶜ
          · rcases hEc with ⟨n, hn⟩
            refine Or.inr (Or.inr (Or.inr (Set.Subset.antisymm ?_ (hn ▸ Set.subset_iUnion f n))))
            intro x hx
            rcases Set.mem_iUnion.1 hx with ⟨k, hxk⟩
            rcases ih k with hk | hk | hk | hk
            · simp [hk] at hxk
            · exact absurd hk (fun h ↦ hU ⟨k, h⟩)
            · exact absurd ⟨k, hk⟩ hE
            · rwa [hk] at hxk
          · refine Or.inl (Set.Subset.antisymm (fun x hx ↦ ?_) (Set.empty_subset _))
            rcases Set.mem_iUnion.1 hx with ⟨k, hxk⟩
            rcases ih k with hk | hk | hk | hk
            · simp [hk] at hxk
            · exact absurd hk (fun h ↦ hU ⟨k, h⟩)
            · exact absurd ⟨k, hk⟩ hE
            · exact absurd ⟨k, hk⟩ hEc

private theorem isEpsInformed_condExp_quarter {Ω : Type*} {G F : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG : G ≤ m₀) (hF : F ≤ m₀) {X : Ω → ℝ} (hXm : AEStronglyMeasurable X μ)
    (hX01 : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    {B : Set Ω} (hBm : MeasurableSet B) (hBpos : 0 < μ.real B) :
    @IsEpsInformed B (@Subtype.instMeasurableSpace Ω (· ∈ B) m₀)
      (condSubtypeMeasure μ B) (F.comap Subtype.val) (1 / 4) (fun x : B ↦ (μ[X | G]) x) := by
  let μ_B := condSubtypeMeasure μ B
  have hprobB : IsProbabilityMeasure μ_B := isProbabilityMeasure_condSubtypeMeasure hBm hBpos
  have hX2 : MemLp X 2 μ := MemLp.of_bound hXm 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hX01 ω).1], (hX01 ω).2⟩)
  have h_ae : ∀ᵐ ω ∂μ, (μ[X | G]) ω ∈ Set.Icc (0 : ℝ) 1 :=
    condExp_Icc_zero_one hG (hX2.integrable one_le_two) (Eventually.of_forall hX01)
  have h_post_inf : MemLp (μ[X | G]) ∞ μ :=
    MemLp.of_bound (stronglyMeasurable_condExp.mono hG).aestronglyMeasurable 1
      (h_ae.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hω.1], hω.2⟩)
  let Y_B : B → ℝ := fun x : B ↦ (μ[X | G]) x
  have h_mem : MemLp Y_B 2 μ_B :=
    memLp_comp_coe_condSubtypeMeasure hBm hBpos (h_post_inf.mono_exponent le_top)
  rw [isEpsInformed_iff]
  refine (@integral_condVar_le_variance B (@Subtype.instMeasurableSpace Ω (· ∈ B) m₀)
    (F.comap Subtype.val) μ_B hprobB (MeasurableSpace.comap_mono hF) Y_B h_mem).trans ?_
  let m : ℝ := ∫ x : B, Y_B x ∂μ_B
  rw [variance_eq_integral h_mem.aemeasurable]
  have h1 : Integrable Y_B μ_B := h_mem.integrable one_le_two
  have h_id : ∫ x : B, (Y_B x - m) ^ 2 ∂μ_B ≤ ∫ x : B, (Y_B x - 1 / 2) ^ 2 ∂μ_B := by
    have h_alg : (fun x : B ↦ (Y_B x - 1 / 2) ^ 2) =
        fun x : B ↦ ((Y_B x - m) ^ 2 + 2 * (m - 1 / 2) * (Y_B x - m)) + (m - 1 / 2) ^ 2 := by
      ext x; ring
    have h_int1 : Integrable (fun x : B ↦ (Y_B x - m) ^ 2) μ_B :=
      (h_mem.sub (memLp_const m)).integrable_sq
    have h_int2 : Integrable (fun x : B ↦ 2 * (m - 1 / 2) * (Y_B x - m)) μ_B :=
      (h1.sub (integrable_const m)).const_mul _
    have h_add1 := integral_add h_int1 h_int2
    have h_add2 := integral_add (h_int1.add h_int2) (integrable_const ((m - 1 / 2) ^ 2))
    simp only [Pi.add_apply] at h_add1 h_add2
    rw [h_alg, h_add2, h_add1, integral_const_mul, integral_sub h1 (integrable_const m)]
    have h_zero : ∫ x : B, Y_B x ∂μ_B - ∫ _ : B, m ∂μ_B = 0 := by simp [m]
    rw [h_zero, mul_zero, add_zero]; simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [sq_nonneg (m - 1 / 2)]
  have h_quarter : ∫ x : B, (Y_B x - 1 / 2) ^ 2 ∂μ_B ≤ 1 / 4 := by
    have hint : Integrable (fun ω ↦ ((μ[X | G]) ω - 1 / 2) ^ 2) μ :=
      ((h_post_inf.mono_exponent le_top).sub (memLp_const _)).integrable_sq
    rw [integral_condSubtypeMeasure hBm hint.integrableOn]
    have h_set_le : ∫ ω in B, ((μ[X | G]) ω - 1 / 2) ^ 2 ∂μ ≤ ∫ ω in B, (1 / 4 : ℝ) ∂μ := by
      refine setIntegral_mono_ae hint.integrableOn (integrable_const _) ?_
      filter_upwards [h_ae] with ω hω
      rw [Set.mem_Icc] at hω
      nlinarith [hω.1, hω.2]
    rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real B) (1 / 4)] at h_set_le
    have h_mul := mul_le_mul_of_nonneg_left h_set_le (inv_nonneg.2 hBpos.le)
    rwa [mul_comm (1 / 4 : ℝ) (μ.real B), ← mul_assoc,
      inv_mul_cancel₀ hBpos.ne', one_mul] at h_mul
  exact h_id.trans h_quarter

/-- Non-vacuity benchmark on `Fin 4` with uniform probability measure `(1/4) • Measure.count`,
non-nested $\sigma$-algebras $G_1 = \sigma(\{0, 1\})$ and $G_2 = \sigma(\{1, 2\})$, event
$B = \{0, 1, 2\}$, and bounded random variable $X = ![0, 0, 1, 1]$, jointly instantiating
`theo_aumann_nielsen`, `lemma_hilbert`, `theo_globalaumann`,
`prop_equivalences_of_near_common_knowledge_X`, and `theo_localaumann` with positive parameters. -/
theorem randomVariables_nonvacuity_witness :
    ∃ (μ : Measure (Fin 4)) (G₁ G₂ : MeasurableSpace (Fin 4)) (X : Fin 4 → ℝ) (B : Set (Fin 4)),
      IsProbabilityMeasure μ ∧
      ¬ (G₁ ≤ G₂) ∧ ¬ (G₂ ≤ G₁) ∧
      @MeasurableSet (Fin 4) (Fin.instMeasurableSpace 4) B ∧ 0 < μ.real B ∧
      (∀ᵐ ω ∂μ, ω ∈ rvCommonKnowledgeSet μ G₁ G₂ (μ[X | G₁]) ∩
          rvCommonKnowledgeSet μ G₁ G₂ (μ[X | G₂]) →
        (μ[X | G₁]) ω = (μ[X | G₂]) ω) ∧
      (∫ ω, ((μ[X | G₁]) ω - (μ[X | G₂]) ω) ^ 2 ∂μ ≤ 2 * Real.sqrt ((1 / 4 : ℝ) * Var[X; μ])) ∧
      List.TFAE [
        RVNearCommonKnowledgeOn μ G₁ G₂ (1 / 3) (1 / 4) X B,
        @MeasurableHierRVNearCommonKnowledgeOn (Fin 4) (Fin.instMeasurableSpace 4)
          μ G₁ G₂ (1 / 3) (1 / 4) X B,
        @MeasurableAltHierRVNearCommonKnowledgeOn (Fin 4) (Fin.instMeasurableSpace 4)
          μ G₁ G₂ (1 / 3) (1 / 4) X B
      ] ∧
      (∫ x : B, ((μ[X | G₁]) x - (μ[X | G₂]) x) ^ 2 ∂(@condSubtypeMeasure (Fin 4)
          (Fin.instMeasurableSpace 4) μ B) ≤
        64 * (1 / 3 : ℝ) *
            (@eLpNorm (Fin 4) ℝ _ _ (Fin.instMeasurableSpace 4) X ∞ μ).toReal ^ 2 +
          4 * Real.sqrt (1 / 4 : ℝ) *
            (@eLpNorm (Fin 4) ℝ _ _ (Fin.instMeasurableSpace 4) X ∞ μ).toReal) := by
  classical
  let μ : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count
  have hμ : IsProbabilityMeasure μ := by
    refine isProbabilityMeasure_iff.2 ?_
    rw [smul_apply, smul_eq_mul, Measure.count_univ]; norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let E₁ : Set (Fin 4) := {0, 1}
  let E₂ : Set (Fin 4) := {1, 2}
  have h_not_12 : ¬ (fin4PairSigmaRV 0 1 ≤ fin4PairSigmaRV 1 2) := by
    intro hle
    have hE₁ := MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E₁)
    rcases measurableSet_generateFrom_singleton_fin4RV (hle E₁ hE₁) with h | h | h | h
    · have := Set.ext_iff.1 h 0; simp [E₁] at this
    · have := Set.ext_iff.1 h 2; simp [E₁] at this
    · have := Set.ext_iff.1 h 0; simp [E₁] at this
    · have := Set.ext_iff.1 h 1; simp [E₁] at this
  have h_not_21 : ¬ (fin4PairSigmaRV 1 2 ≤ fin4PairSigmaRV 0 1) := by
    intro hle
    have hE₂ := MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E₂)
    rcases measurableSet_generateFrom_singleton_fin4RV (hle E₂ hE₂) with h | h | h | h
    · have := Set.ext_iff.1 h 1; simp [E₂] at this
    · have := Set.ext_iff.1 h 0; simp [E₂] at this
    · have := Set.ext_iff.1 h 2; simp [E₂] at this
    · have := Set.ext_iff.1 h 1; simp [E₂] at this
  have hμ_real : ∀ s : Set (Fin 4),
      μ.real s = (∑ x : Fin 4, if x ∈ s then (1 : ℝ) else 0) / 4 := by
    intro s
    rw [Measure.real, smul_apply, smul_eq_mul, Measure.count_apply_finite s (Set.toFinite s)]
    have h_eq : (Set.toFinite s).toFinset = Finset.univ.filter (· ∈ s) := by ext x; simp
    rw [h_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; norm_num; ring
  let X : Fin 4 → ℝ := ![0, 0, 1, 1]
  let B : Set (Fin 4) := {0, 1, 2}
  have hBm : @MeasurableSet (Fin 4) (Fin.instMeasurableSpace 4) B :=
    MeasurableSpace.measurableSet_top
  have hBpos : 0 < μ.real B := by
    have hBr : μ.real B = 3 / 4 := by rw [hμ_real, Fin.sum_univ_four]; simp [B]; norm_num
    rw [hBr]; norm_num
  have hX01 : ∀ i : Fin 4, X i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by fin_cases i <;> simp [X]
  have hXinf : MemLp X ∞ μ :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun i ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hX01 i).1], (hX01 i).2⟩)
  have hX2 : MemLp X 2 μ := hXinf.mono_exponent le_top
  have h_nielsen := (theo_aumann_nielsen (G₁ := fin4PairSigmaRV 0 1)
    (G₂ := fin4PairSigmaRV 1 2) le_top le_top (hX2.integrable one_le_two)).2.2
  have h_int_fintype : ∀ g : Fin 4 → ℝ,
      ∫ ω, g ω ∂μ = (1 / 4 : ℝ) * ∑ ω : Fin 4, g ω := by
    intro g
    rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have h_sing : μ.real {ω} = 1 / 4 := by
      rw [hμ_real, Fin.sum_univ_four]; fin_cases ω <;> simp
    rw [h_sing, smul_eq_mul]
  have h_ci_post : ∀ (G : MeasurableSpace (Fin 4)) (hG : G ≤ ⊤),
      IsEpsCommonInfo μ (fin4PairSigmaRV 0 1) (fin4PairSigmaRV 1 2) (1 / 4) (μ[X | G]) := by
    intro G hG
    rw [isEpsCommonInfo_iff, isEpsInformed_iff, isEpsInformed_iff]
    have hmeanX : ∫ ω, X ω ∂μ = 1 / 2 := by
      rw [h_int_fintype, Fin.sum_univ_four]; simp [X]; norm_num
    have hVarX : Var[X; μ] = 1 / 4 := by
      rw [variance_eq_integral (@Measurable.of_discrete (Fin 4) ℝ (Fin.instMeasurableSpace 4)
        Real.measurableSpace (by infer_instance)).aemeasurable]
      simp_rw [hmeanX]
      rw [h_int_fintype, Fin.sum_univ_four]; simp [X]; norm_num
    have hVar_le : Var[μ[X | G]; μ] ≤ 1 / 4 := by
      have htot := integral_condVar_add_variance_condExp (m₀ := Fin.instMeasurableSpace 4) hG hX2
      have hcv_nonneg : 0 ≤ ∫ ω, (Var[X; μ | G]) ω ∂μ :=
        integral_condVar_nonneg (m₀ := Fin.instMeasurableSpace 4) hG hX2
      linarith
    exact ⟨(integral_condVar_le_variance le_top (hX2.condExp (by norm_num))).trans hVar_le,
      (integral_condVar_le_variance le_top (hX2.condExp (by norm_num))).trans hVar_le⟩
  have h_global := theo_globalaumann (G₁ := fin4PairSigmaRV 0 1) (G₂ := fin4PairSigmaRV 1 2)
    le_top le_top hX2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (h_ci_post (fin4PairSigmaRV 0 1) le_top) (h_ci_post (fin4PairSigmaRV 1 2) le_top)
  have h_tfae := prop_equivalences_of_near_common_knowledge_X
    (G₁ := fin4PairSigmaRV 0 1) (G₂ := fin4PairSigmaRV 1 2) (m₀ := Fin.instMeasurableSpace 4)
    (μ := μ) le_top le_top hXinf hBm hBpos
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h_near1 : NearMem μ (fin4PairSigmaRV 0 1) (1 / 3) B := by
    refine ⟨E₁, MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E₁), ?_⟩
    rw [hμ_real, hμ_real, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [Set.mem_symmDiff, B, E₁]; norm_num
  have h_near2 : NearMem μ (fin4PairSigmaRV 1 2) (1 / 3) B := by
    refine ⟨E₂, MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E₂), ?_⟩
    rw [hμ_real, hμ_real, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [Set.mem_symmDiff, B, E₂]; norm_num
  have hXm_disc : @AEStronglyMeasurable (Fin 4) ℝ _ _ (Fin.instMeasurableSpace 4) X μ :=
    (@Measurable.of_discrete (Fin 4) ℝ (Fin.instMeasurableSpace 4)
      Real.measurableSpace (by infer_instance)).aestronglyMeasurable
  have h_rv_post : ∀ (G : MeasurableSpace (Fin 4)) (hG : G ≤ ⊤),
      RVNearCommonKnowledgeOn μ (fin4PairSigmaRV 0 1) (fin4PairSigmaRV 1 2)
        (1 / 3) (1 / 4) (μ[X | G]) B := fun G hG ↦
    ⟨h_near1, h_near2,
      @isEpsInformed_condExp_quarter (Fin 4) G (fin4PairSigmaRV 0 1) (Fin.instMeasurableSpace 4)
        μ _ hG le_top X hXm_disc hX01 B hBm hBpos,
      @isEpsInformed_condExp_quarter (Fin 4) G (fin4PairSigmaRV 1 2) (Fin.instMeasurableSpace 4)
        μ _ hG le_top X hXm_disc hX01 B hBm hBpos⟩
  have h_local := theo_localaumann (G₁ := fin4PairSigmaRV 0 1) (G₂ := fin4PairSigmaRV 1 2)
    (m₀ := Fin.instMeasurableSpace 4) (μ := μ) le_top le_top hXinf (hB := hBm) hBpos
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (h_rv_post (fin4PairSigmaRV 0 1 ⊔ MeasurableSpace.generateFrom {B}) le_top)
    (h_rv_post (fin4PairSigmaRV 1 2 ⊔ MeasurableSpace.generateFrom {B}) le_top)
  exact ⟨μ, fin4PairSigmaRV 0 1, fin4PairSigmaRV 1 2, X, B, hμ, h_not_12, h_not_21, hBm, hBpos,
    h_nielsen, h_global, h_tfae, h_local⟩

end NonVacuityWitness

end Papers.arxiv_2606_11902
