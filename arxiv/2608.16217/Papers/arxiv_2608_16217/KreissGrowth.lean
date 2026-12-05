module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Dell'Oro, Alberto Farina, Vittorino
   Pata, "Unified growth rates for operator semigroups under generalized Kreiss conditions",
   arXiv:2608.16217, https://arxiv.org/abs/2608.16217. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.SemigroupAbscissa.Adjoint
public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.Semigroups.SemigroupAbscissa.Pruss
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Contraction
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Unified Growth Rates for Operator Semigroups under Generalized Kreiss Conditions

This module formalizes under standard Lean axioms the generalized and standard Kreiss resolvent
conditions, the introductory structural remarks, the auxiliary integral function
$$\Lambda(t) = \int_2^t \frac{s}{[g(s)]^2}\,\mathrm{d}s,$$
the Plancherel and dyadic-decomposition proof of the unified operator-norm growth bound
$$\|T(t)\| = O\!\left(\frac{g(t)}{\sqrt{\Lambda(t)}}\right),$$
and its comparison with classical growth rates for $C_0$-semigroups on complex Hilbert spaces.

## Main declarations

* `Papers.arxiv_2608_16217.HasGeneralizedKreissBound`,
  `Papers.arxiv_2608_16217.HasGeneralizedKreissCondition`,
  `Papers.arxiv_2608_16217.HasStandardKreissBound`,
  `Papers.arxiv_2608_16217.HasStandardKreissCondition`,
  `Papers.arxiv_2608_16217.hasStandardKreissBound_iff_norm_resolvent_le`: generalized and
  standard Kreiss resolvent bounds and conditions on `A : E →ₗ.[ℂ] E`.
* `Papers.arxiv_2608_16217.hasGeneralizedKreissBound_of_re_lt`,
  `Papers.arxiv_2608_16217.exists_hasGeneralizedKreissBound_of_re_lt`,
  `Papers.arxiv_2608_16217.exists_threshold_hasGeneralizedKreissBound_of_re_lt`,
  `Papers.arxiv_2608_16217.hasGrowthBound_zero_one_of_hasStandardKreissBound_one`,
  `Papers.arxiv_2608_16217.norm_realOperator_le_one_of_hasStandardKreissBound_one`,
  `Papers.arxiv_2608_16217.growthBound_le_zero_of_hasGeneralizedKreissBound`,
  `Papers.arxiv_2608_16217.hasGrowthBound_pos_of_hasGeneralizedKreissBound`,
  `Papers.arxiv_2608_16217.HasGeneralizedKreissBound.hilbertAdjoint`: strip extension,
  contraction characterization at `C = 1`, subexponential growth on Hilbert spaces, and adjoint
  invariance.
* `Papers.arxiv_2608_16217.kreissLambda`,
  `Papers.arxiv_2608_16217.intervalIntegrable_kreissIntegrand`,
  `Papers.arxiv_2608_16217.kreissLambda_pos`,
  `Papers.arxiv_2608_16217.kreissLambda_strictMonoOn`,
  `Papers.arxiv_2608_16217.tendsto_kreissLambda_atTop_iff_not_integrableOn`: analytic properties
  of $\Lambda(t)$.
* `Papers.arxiv_2608_16217.exists_integral_norm_sq_orbit_and_adjoint_le`,
  `Papers.arxiv_2608_16217.exists_norm_realOperator_le_kreiss`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_div_sqrt_kreissLambda`: Plancherel $L^2$
  orbit estimates, quantitative dyadic bound, and main unified growth-rate theorem.
* `Papers.arxiv_2608_16217.isBigO_div_sqrt_kreissLambda_self`,
  `Papers.arxiv_2608_16217.isLittleO_div_sqrt_kreissLambda_self_iff_tendsto_atTop`,
  `Papers.arxiv_2608_16217.isLittleO_div_sqrt_kreissLambda_self_iff_not_integrableOn`,
  `Papers.arxiv_2608_16217.isBigO_div_sqrt_kreissLambda_mul_div_sqrt_log`,
  `Papers.arxiv_2608_16217.isBigO_div_sqrt_kreissLambda_of_isBigO`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO`,
  `Papers.arxiv_2608_16217.isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt`,
  `Papers.arxiv_2608_16217.isLittleO_mul_div_sqrt_log_self_iff`,
  `Papers.arxiv_2608_16217.isLittleO_self_mul_div_sqrt_log_iff`: asymptotic comparison,
  monotonicity in $g$, strip-resolvent unified growth bounds, and sharpness thresholds.

## Source correspondence

* `Amarena.tex`:
  - Definition 1.1: `HasGeneralizedKreissBound`,
    `HasGeneralizedKreissCondition`, `HasStandardKreissBound`, `HasStandardKreissCondition`.
  - Remark 1.2: `hasGeneralizedKreissBound_of_re_lt`,
    `exists_hasGeneralizedKreissBound_of_re_lt`,
    `exists_threshold_hasGeneralizedKreissBound_of_re_lt`,
    `isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt`.
  - Remark 1.3: `hasGrowthBound_zero_one_of_hasStandardKreissBound_one`,
    `norm_realOperator_le_one_of_hasStandardKreissBound_one`.
  - Remark 1.4: `growthBound_le_zero_of_hasGeneralizedKreissBound`,
    `hasGrowthBound_pos_of_hasGeneralizedKreissBound`.
  - Equations,,:
    `isBigO_norm_realOperator_div_sqrt_log_of_hasStandardKreissBound`,
    `isBigO_norm_realOperator_kreiss`, `isBigO_norm_realOperator_mul_div_sqrt_log`,
    `isLittleO_mul_div_sqrt_log_self_iff`, `isLittleO_self_mul_div_sqrt_log_iff`.
  - Section 2: `kreissLambda`,
    `isBigO_norm_realOperator_div_sqrt_kreissLambda`,
    `exists_pos_eventually_norm_realOperator_le_div_sqrt_kreissLambda`,
    `isBigO_div_sqrt_kreissLambda_self`,
    `isLittleO_div_sqrt_kreissLambda_self_iff_tendsto_atTop`,
    `isLittleO_div_sqrt_kreissLambda_self_iff_not_integrableOn`,
    `isBigO_div_sqrt_kreissLambda_mul_div_sqrt_log`,
    `isBigO_div_sqrt_kreissLambda_of_isBigO`,
    `isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO`.
  - Section 4:
    `exists_integral_norm_sq_orbit_le`, `exists_integral_norm_sq_orbit_and_adjoint_le`,
    `exists_norm_realOperator_le_kreiss`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Asymptotics Complex Filter MeasureTheory Set TauCeti.Semigroups
open scoped ComplexConjugate InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2608_16217

/-! ### 1. Generalized and standard Kreiss resolvent conditions -/

section KreissConditions

section NormedSpaceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An unbounded complex-linear operator `A : E →ₗ.[ℂ] E` satisfies the generalized Kreiss bound
with profile `g : ℝ → ℝ` if `g` is positive and non-decreasing on `(0, ∞)`, the open right
half-plane `{z : ℂ | 0 < z.re}` lies in `A.resolventSet`, and `‖A.resolvent z‖ ≤ g (1 / z.re)` for
all `z : ℂ` with `0 < z.re`. -/
@[expose]
def HasGeneralizedKreissBound (A : E →ₗ.[ℂ] E) (g : ℝ → ℝ) : Prop :=
  (∀ s : ℝ, 0 < s → 0 < g s) ∧ MonotoneOn g (Set.Ioi 0) ∧
    {z : ℂ | 0 < z.re} ⊆ A.resolventSet ∧ ∀ z : ℂ, 0 < z.re → ‖A.resolvent z‖ ≤ g (1 / z.re)

/-- Definitional unfolding of `HasGeneralizedKreissBound`. -/
theorem hasGeneralizedKreissBound_def (A : E →ₗ.[ℂ] E) (g : ℝ → ℝ) :
    HasGeneralizedKreissBound A g =
      ((∀ s : ℝ, 0 < s → 0 < g s) ∧ MonotoneOn g (Set.Ioi 0) ∧
        {z : ℂ | 0 < z.re} ⊆ A.resolventSet ∧
          ∀ z : ℂ, 0 < z.re → ‖A.resolvent z‖ ≤ g (1 / z.re)) := rfl

/-- Equivalence unfolding `HasGeneralizedKreissBound`. -/
@[simp, grind =]
theorem hasGeneralizedKreissBound_iff {A : E →ₗ.[ℂ] E} {g : ℝ → ℝ} :
    HasGeneralizedKreissBound A g ↔
      (∀ s : ℝ, 0 < s → 0 < g s) ∧ MonotoneOn g (Set.Ioi 0) ∧
        {z : ℂ | 0 < z.re} ⊆ A.resolventSet ∧
          ∀ z : ℂ, 0 < z.re → ‖A.resolvent z‖ ≤ g (1 / z.re) := Iff.rfl

/-- Positivity of the profile `g` on `(0, ∞)` from `HasGeneralizedKreissBound`. -/
theorem HasGeneralizedKreissBound.g_pos {A : E →ₗ.[ℂ] E} {g : ℝ → ℝ}
    (h : HasGeneralizedKreissBound A g) : ∀ s : ℝ, 0 < s → 0 < g s := h.1

/-- Monotonicity of `g` on `(0, ∞)` from `HasGeneralizedKreissBound`. -/
theorem HasGeneralizedKreissBound.g_monotoneOn {A : E →ₗ.[ℂ] E} {g : ℝ → ℝ}
    (h : HasGeneralizedKreissBound A g) : MonotoneOn g (Set.Ioi 0) := h.2.1

/-- Inclusion of the open right half-plane in `A.resolventSet` from `HasGeneralizedKreissBound`. -/
theorem HasGeneralizedKreissBound.rightHalfPlane_subset_resolventSet {A : E →ₗ.[ℂ] E} {g : ℝ → ℝ}
    (h : HasGeneralizedKreissBound A g) : {z : ℂ | 0 < z.re} ⊆ A.resolventSet := h.2.2.1

/-- Membership in `A.resolventSet` for `0 < z.re` under `HasGeneralizedKreissBound`. -/
theorem HasGeneralizedKreissBound.mem_resolventSet {A : E →ₗ.[ℂ] E} {g : ℝ → ℝ}
    (h : HasGeneralizedKreissBound A g) {z : ℂ} (hz : 0 < z.re) : z ∈ A.resolventSet :=
  h.2.2.1 hz

/-- Resolvent operator-norm bound `‖A.resolvent z‖ ≤ g (1 / z.re)` for `0 < z.re`. -/
theorem HasGeneralizedKreissBound.norm_resolvent_le {A : E →ₗ.[ℂ] E} {g : ℝ → ℝ}
    (h : HasGeneralizedKreissBound A g) {z : ℂ} (hz : 0 < z.re) :
    ‖A.resolvent z‖ ≤ g (1 / z.re) := h.2.2.2 z hz

/-- An unbounded complex-linear operator `A` satisfies the generalized Kreiss condition if it
satisfies `HasGeneralizedKreissBound A g` for some profile `g : ℝ → ℝ`. -/
@[expose]
def HasGeneralizedKreissCondition (A : E →ₗ.[ℂ] E) : Prop :=
  ∃ g : ℝ → ℝ, HasGeneralizedKreissBound A g

/-- Definitional unfolding of `HasGeneralizedKreissCondition`. -/
theorem hasGeneralizedKreissCondition_def (A : E →ₗ.[ℂ] E) :
    HasGeneralizedKreissCondition A = ∃ g : ℝ → ℝ, HasGeneralizedKreissBound A g := rfl

/-- Equivalence unfolding `HasGeneralizedKreissCondition`. -/
@[simp, grind =]
theorem hasGeneralizedKreissCondition_iff {A : E →ₗ.[ℂ] E} :
    HasGeneralizedKreissCondition A ↔ ∃ g : ℝ → ℝ, HasGeneralizedKreissBound A g := Iff.rfl

/-- Any explicit generalized Kreiss bound witnesses `HasGeneralizedKreissCondition`. -/
theorem HasGeneralizedKreissBound.hasGeneralizedKreissCondition {A : E →ₗ.[ℂ] E} {g : ℝ → ℝ}
    (h : HasGeneralizedKreissBound A g) : HasGeneralizedKreissCondition A := ⟨g, h⟩

/-- An operator `A` satisfies the standard Kreiss bound with constant `C` if `1 ≤ C` and `A`
satisfies the generalized Kreiss bound with linear profile `t ↦ C * t`. -/
@[expose]
def HasStandardKreissBound (A : E →ₗ.[ℂ] E) (C : ℝ) : Prop :=
  1 ≤ C ∧ HasGeneralizedKreissBound A (fun t ↦ C * t)

/-- Definitional unfolding of `HasStandardKreissBound`. -/
theorem hasStandardKreissBound_def (A : E →ₗ.[ℂ] E) (C : ℝ) :
    HasStandardKreissBound A C = (1 ≤ C ∧ HasGeneralizedKreissBound A (fun t ↦ C * t)) := rfl

/-- Equivalence unfolding `HasStandardKreissBound`. -/
@[simp, grind =]
theorem hasStandardKreissBound_iff {A : E →ₗ.[ℂ] E} {C : ℝ} :
    HasStandardKreissBound A C ↔ 1 ≤ C ∧ HasGeneralizedKreissBound A (fun t ↦ C * t) := Iff.rfl

/-- Lower bound `1 ≤ C` from `HasStandardKreissBound`. -/
theorem HasStandardKreissBound.one_le {A : E →ₗ.[ℂ] E} {C : ℝ}
    (h : HasStandardKreissBound A C) : 1 ≤ C := h.1

/-- Underlying `HasGeneralizedKreissBound` for `t ↦ C * t` from `HasStandardKreissBound`. -/
theorem HasStandardKreissBound.hasGeneralizedKreissBound {A : E →ₗ.[ℂ] E} {C : ℝ}
    (h : HasStandardKreissBound A C) : HasGeneralizedKreissBound A (fun t ↦ C * t) := h.2

/-- Characterization of `HasStandardKreissBound A C` directly in terms of `1 ≤ C`, inclusion of the
open right half-plane in `A.resolventSet`, and `‖A.resolvent z‖ ≤ C / z.re`. -/
theorem hasStandardKreissBound_iff_norm_resolvent_le {A : E →ₗ.[ℂ] E} {C : ℝ} :
    HasStandardKreissBound A C ↔
      1 ≤ C ∧ {z : ℂ | 0 < z.re} ⊆ A.resolventSet ∧
        ∀ z : ℂ, 0 < z.re → ‖A.resolvent z‖ ≤ C / z.re := by
  rw [hasStandardKreissBound_def, hasGeneralizedKreissBound_def]
  refine ⟨fun ⟨hC, _, _, hmem, hbound⟩ ↦
      ⟨hC, hmem, fun z hz ↦ by simpa only [mul_one_div] using hbound z hz⟩,
    fun ⟨hC, hmem, hbound⟩ ↦ ⟨hC, fun s hs ↦ ?_,
      fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab (zero_le_one.trans hC),
      hmem, fun z hz ↦ by simpa only [mul_one_div] using hbound z hz⟩⟩
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  positivity

/-- An operator `A` satisfies the standard Kreiss condition if `HasStandardKreissBound A C` holds
for some constant `C : ℝ`. -/
@[expose]
def HasStandardKreissCondition (A : E →ₗ.[ℂ] E) : Prop :=
  ∃ C : ℝ, HasStandardKreissBound A C

/-- Definitional unfolding of `HasStandardKreissCondition`. -/
theorem hasStandardKreissCondition_def (A : E →ₗ.[ℂ] E) :
    HasStandardKreissCondition A = ∃ C : ℝ, HasStandardKreissBound A C := rfl

/-- Equivalence unfolding `HasStandardKreissCondition`. -/
@[simp, grind =]
theorem hasStandardKreissCondition_iff {A : E →ₗ.[ℂ] E} :
    HasStandardKreissCondition A ↔ ∃ C : ℝ, HasStandardKreissBound A C := Iff.rfl

/-- Any standard Kreiss bound witnesses `HasStandardKreissCondition`. -/
theorem HasStandardKreissBound.hasStandardKreissCondition {A : E →ₗ.[ℂ] E} {C : ℝ}
    (h : HasStandardKreissBound A C) : HasStandardKreissCondition A := ⟨C, h⟩

/-- The standard Kreiss condition implies the generalized Kreiss condition. -/
theorem HasStandardKreissCondition.hasGeneralizedKreissCondition {A : E →ₗ.[ℂ] E}
    (h : HasStandardKreissCondition A) : HasGeneralizedKreissCondition A :=
  let ⟨_, hC⟩ := h; hC.hasGeneralizedKreissBound.hasGeneralizedKreissCondition

variable [CompleteSpace E]

/-- Extending a Kreiss resolvent estimate from a strip `0 < Re z < s₀` (`max ω 0 < s₀`) to the
entire open right half-plane via the Hille–Yosida resolvent bound of a `C₀`-semigroup `S` with
growth bound `(ω, M)`, replacing `g t` by `max (g t) (M / (s₀ - ω))`. -/
theorem hasGeneralizedKreissBound_of_re_lt (S : StronglyContinuousSemigroup E)
    (hS : S.IsComplexLinear) {ω M s₀ : ℝ} (hb : S.HasGrowthBound ω M) (hs₀ : max ω 0 < s₀)
    {g : ℝ → ℝ} (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hmem : {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, 0 < z.re → z.re < s₀ →
      ‖(S.complexGenerator hS).resolvent z‖ ≤ g (1 / z.re)) :
    HasGeneralizedKreissBound (S.complexGenerator hS) (fun t ↦ max (g t) (M / (s₀ - ω))) := by
  have hωs₀ : ω < s₀ := (le_max_left ω 0).trans_lt hs₀
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  refine ⟨fun s hs ↦ (hg_pos s hs).trans_le (le_max_left _ _),
    fun _ ha _ hb_mem hab ↦ max_le_max_right _ (hg_mono ha hb_mem hab),
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hlt : z.re < s₀
    · exact hmem ⟨hz, hlt⟩
    · exact S.mem_resolventSet_complexGenerator hS hb (by linarith)
  · by_cases hlt : z.re < s₀
    · exact (hbound z hz hlt).trans (le_max_left _ _)
    · exact (S.norm_resolvent_complexGenerator_le hS hb (by linarith)).trans
        ((div_le_div_of_nonneg_left hM_nn (sub_pos.mpr hωs₀) (by linarith)).trans
          (le_max_right _ _))

/-- Extending a Kreiss resolvent estimate from a strip `0 < Re z < s₀` (`0 < s₀`,
`S.growthBound < (s₀ : EReal)`) to the entire open right half-plane via an admissible growth pair
`(ω, M)` with `max ω 0 < s₀`, replacing `g t` by `max (g t) C₀` for some `C₀ > 0`. -/
theorem exists_hasGeneralizedKreissBound_of_re_lt (S : StronglyContinuousSemigroup E)
    (hS : S.IsComplexLinear) {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_gt : S.growthBound < (s₀ : EReal)) {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hmem : {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, 0 < z.re → z.re < s₀ →
      ‖(S.complexGenerator hS).resolvent z‖ ≤ g (1 / z.re)) :
    ∃ C₀ > 0, HasGeneralizedKreissBound (S.complexGenerator hS) (fun t ↦ max (g t) C₀) := by
  obtain ⟨ω, hω_gt, hω_lt⟩ : ∃ ω : ℝ, S.growthBound < (ω : EReal) ∧ max ω 0 < s₀ := by
    rcases eq_or_ne S.growthBound ⊥ with hbot | hne_bot
    · exact ⟨s₀ / 2, hbot ▸ EReal.bot_lt_coe _, max_lt (by linarith) hs₀_pos⟩
    · have hne_top : S.growthBound ≠ ⊤ := (hs₀_gt.trans (EReal.coe_lt_top s₀)).ne
      set r : ℝ := S.growthBound.toReal
      have hr_coe : (r : EReal) = S.growthBound := EReal.coe_toReal hne_top hne_bot
      have hmax_lt : max r 0 < s₀ := max_lt (EReal.coe_lt_coe_iff.mp (hr_coe.symm ▸ hs₀_gt)) hs₀_pos
      refine ⟨(max r 0 + s₀) / 2, ?_, max_lt (by linarith) (by linarith)⟩
      rw [← hr_coe, EReal.coe_lt_coe_iff]; linarith [le_max_left r 0]
  obtain ⟨M, hb⟩ := S.exists_hasGrowthBound_of_growthBound_lt hω_gt
  exact ⟨M / (s₀ - ω), div_pos (zero_lt_one.trans_le hb.one_le)
    (sub_pos.mpr ((le_max_left ω 0).trans_lt hω_lt)),
    hasGeneralizedKreissBound_of_re_lt S hS hb hω_lt hg_pos hg_mono hmem hbound⟩

/-- For any complex-linear `C₀`-semigroup `S` on a complex Banach space `E`, there exists a
threshold `s₁ > 0` such that whenever `s₁ ≤ s₀` and `S.complexGenerator hS` satisfies a Kreiss
resolvent bound with profile `g` on the strip `0 < Re z < s₀`, it satisfies the global
generalized Kreiss bound with profile `fun t ↦ max (g t) C₀` for some `C₀ > 0`. -/
theorem exists_threshold_hasGeneralizedKreissBound_of_re_lt
    (S : StronglyContinuousSemigroup E) (hS : S.IsComplexLinear) :
    ∃ s₁ > 0, ∀ {s₀ : ℝ}, s₁ ≤ s₀ → ∀ {g : ℝ → ℝ},
      (∀ s : ℝ, 0 < s → 0 < g s) → MonotoneOn g (Set.Ioi 0) →
      {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet →
      (∀ z : ℂ, 0 < z.re → z.re < s₀ →
        ‖(S.complexGenerator hS).resolvent z‖ ≤ g (1 / z.re)) →
      ∃ C₀ > 0, HasGeneralizedKreissBound (S.complexGenerator hS) (fun t ↦ max (g t) C₀) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  refine ⟨max ω 0 + 1, by linarith [le_max_right ω 0],
    fun {s₀} hs₀ {g} hg_pos hg_mono hmem hbound ↦ ⟨M / (s₀ - ω),
      div_pos (zero_lt_one.trans_le hb.one_le)
        (sub_pos.mpr ((le_max_left ω 0).trans_lt (by linarith))),
      hasGeneralizedKreissBound_of_re_lt S hS hb (by linarith) hg_pos hg_mono hmem hbound⟩⟩

/-- When the complex generator of a complex-linear `C₀`-semigroup `S` on a complex Banach space
satisfies the standard Kreiss bound with constant `C = 1`, `S` satisfies `S.HasGrowthBound 0 1`. -/
theorem hasGrowthBound_zero_one_of_hasStandardKreissBound_one (S : StronglyContinuousSemigroup E)
    (hS : S.IsComplexLinear) (hK : HasStandardKreissBound (S.complexGenerator hS) 1) :
    S.HasGrowthBound 0 1 := by
  have hK' := hasStandardKreissBound_iff_norm_resolvent_le.mp hK
  have hdense : Dense (S.generator.domain : Set E) := S.generator_domain ▸ S.dense_domain
  have hres : ∀ μ : ℝ, 0 < μ → μ ∈ S.generator.resolventSet := fun μ hμ ↦ by
    rw [← S.complexGenerator_restrictScalars hS, LinearPMap.mem_resolventSet_restrictScalars_iff,
      Complex.coe_algebraMap]
    exact hK'.2.1 (by simpa using hμ)
  have hnorm : ∀ μ : ℝ, 0 < μ → ‖S.generator.resolvent μ‖ ≤ (μ - 0)⁻¹ := fun μ hμ ↦ by
    have hμ_mem : μ ∈ ((S.complexGenerator hS).restrictScalars ℝ).resolventSet := by
      rw [S.complexGenerator_restrictScalars hS]; exact hres μ hμ
    have hbridge := LinearPMap.restrictScalars_resolvent (A := S.complexGenerator hS) hμ_mem
    rw [Complex.coe_algebraMap, S.complexGenerator_restrictScalars hS] at hbridge
    rw [← hbridge, ContinuousLinearMap.norm_restrictScalars, sub_zero, ← one_div]
    simpa using hK'.2.2 (μ : ℂ) (by simpa using hμ)
  obtain ⟨T, hT_gen, hT_gb⟩ :=
    (exists_generator_eq_and_hasGrowthBound_one_iff_forall_norm_resolvent_le S.generator 0).mpr
      ⟨hdense, hres, hnorm⟩
  rwa [StronglyContinuousSemigroup.eq_of_generator_eq hT_gen.symm]

/-- When `S.complexGenerator hS` satisfies the standard Kreiss bound with constant `1`, `S` is a
contraction semigroup: `‖S.realOperator t‖ ≤ 1` for all `t ≥ 0`. -/
theorem norm_realOperator_le_one_of_hasStandardKreissBound_one (S : StronglyContinuousSemigroup E)
    (hS : S.IsComplexLinear) (hK : HasStandardKreissBound (S.complexGenerator hS) 1)
    {t : ℝ} (ht : 0 ≤ t) : ‖S.realOperator t‖ ≤ 1 := by
  simpa using (hasGrowthBound_zero_one_of_hasStandardKreissBound_one S hS hK).bound t ht

end NormedSpaceDefs

section HilbertSpaceProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma resolvent_bounded_halfPlanes_zero_of_kreiss (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g) :
    ∀ ω : ℝ, 0 < ω →
      {z : ℂ | ω < z.re} ⊆ (S.complexGenerator hS).resolventSet ∧
        ∃ K : ℝ, ∀ z : ℂ, ω < z.re → ‖(S.complexGenerator hS).resolvent z‖ ≤ K := fun ω hω ↦
  ⟨fun _ hz ↦ hK.mem_resolventSet (hω.trans hz), g (1 / ω), fun _ hz ↦
    (hK.norm_resolvent_le (hω.trans hz)).trans
      (hK.g_monotoneOn (one_div_pos.mpr (hω.trans hz)) (one_div_pos.mpr hω)
        (one_div_le_one_div_of_le hω hz.le))⟩

section
open PaperLib.Semigroups.StronglyContinuousSemigroup
  (growthBound_le_of_resolvent_bounded_halfPlanes
   hasGrowthBound_of_resolvent_bounded_halfPlanes)

/-- On a complex Hilbert space, any complex-linear `C₀`-semigroup whose generator satisfies a
generalized Kreiss bound has nonpositive exponential growth abscissa (`S.growthBound ≤ 0`). -/
theorem growthBound_le_zero_of_hasGeneralizedKreissBound (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g) : S.growthBound ≤ 0 := by
  simpa using growthBound_le_of_resolvent_bounded_halfPlanes S hS
    (resolvent_bounded_halfPlanes_zero_of_kreiss S hS hK)

/-- On a complex Hilbert space, any complex-linear `C₀`-semigroup whose generator satisfies a
generalized Kreiss bound is subexponential: for every `r > 0`, there exists `M : ℝ` such that
`S.HasGrowthBound r M`. -/
theorem hasGrowthBound_pos_of_hasGeneralizedKreissBound (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g) :
    ∀ r : ℝ, 0 < r → ∃ M : ℝ, S.HasGrowthBound r M :=
  hasGrowthBound_of_resolvent_bounded_halfPlanes S hS
    (resolvent_bounded_halfPlanes_zero_of_kreiss S hS hK)

end

/-- Subexponential growth abscissa `S.growthBound ≤ 0` under `HasGeneralizedKreissCondition`. -/
theorem growthBound_le_zero_of_hasGeneralizedKreissCondition (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (h : HasGeneralizedKreissCondition (S.complexGenerator hS)) :
    S.growthBound ≤ 0 :=
  let ⟨_, hg⟩ := h; growthBound_le_zero_of_hasGeneralizedKreissBound S hS hg

/-- Existence of `S.HasGrowthBound r M` for every `r > 0` under `HasGeneralizedKreissCondition`. -/
theorem hasGrowthBound_pos_of_hasGeneralizedKreissCondition (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) (h : HasGeneralizedKreissCondition (S.complexGenerator hS)) :
    ∀ r : ℝ, 0 < r → ∃ M : ℝ, S.HasGrowthBound r M :=
  let ⟨_, hg⟩ := h; hasGrowthBound_pos_of_hasGeneralizedKreissBound S hS hg

section
open PaperLib.Semigroups.StronglyContinuousSemigroup
  (conj_mem_resolventSet_hilbertAdjoint_complexGenerator_iff
   norm_resolvent_hilbertAdjoint_complexGenerator)

/-- Invariance of `HasGeneralizedKreissBound` under passing to the Hilbert-space adjoint semigroup
`S.hilbertAdjoint` with the same profile `g`. -/
theorem HasGeneralizedKreissBound.hilbertAdjoint {S : StronglyContinuousSemigroup H}
    {hS : S.IsComplexLinear} {g : ℝ → ℝ}
    (h : HasGeneralizedKreissBound (S.complexGenerator hS) g) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    HasGeneralizedKreissBound
      (S.hilbertAdjoint.complexGenerator
        (PaperLib.Semigroups.StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS))
      g := by
  intro _
  refine ⟨h.1, h.2.1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hw := h.mem_resolventSet (z := starRingEnd ℂ z) (by simpa using hz)
    simpa only [starRingEnd_self_apply] using
      (conj_mem_resolventSet_hilbertAdjoint_complexGenerator_iff S hS
        (z := starRingEnd ℂ z)).mpr hw
  · have hw := h.mem_resolventSet (z := starRingEnd ℂ z) (by simpa using hz)
    have hnorm := norm_resolvent_hilbertAdjoint_complexGenerator S hS hw
    rw [starRingEnd_self_apply] at hnorm
    rw [hnorm]
    simpa using h.norm_resolvent_le (z := starRingEnd ℂ z) (by simpa using hz)

/-- Invariance of `HasGeneralizedKreissCondition` under `S.hilbertAdjoint`. -/
theorem HasGeneralizedKreissCondition.hilbertAdjoint {S : StronglyContinuousSemigroup H}
    {hS : S.IsComplexLinear} (h : HasGeneralizedKreissCondition (S.complexGenerator hS)) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    HasGeneralizedKreissCondition
      (S.hilbertAdjoint.complexGenerator
        (PaperLib.Semigroups.StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS)) := by
  intro _; obtain ⟨g, hg⟩ := h; exact ⟨g, hg.hilbertAdjoint⟩

/-- Invariance of `HasStandardKreissBound` under `S.hilbertAdjoint`. -/
theorem HasStandardKreissBound.hilbertAdjoint {S : StronglyContinuousSemigroup H}
    {hS : S.IsComplexLinear} {C : ℝ} (h : HasStandardKreissBound (S.complexGenerator hS) C) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    HasStandardKreissBound
      (S.hilbertAdjoint.complexGenerator
        (PaperLib.Semigroups.StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS))
      C := by
  intro _; exact ⟨h.1, h.2.hilbertAdjoint⟩

/-- Invariance of `HasStandardKreissCondition` under `S.hilbertAdjoint`. -/
theorem HasStandardKreissCondition.hilbertAdjoint {S : StronglyContinuousSemigroup H}
    {hS : S.IsComplexLinear} (h : HasStandardKreissCondition (S.complexGenerator hS)) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    HasStandardKreissCondition
      (S.hilbertAdjoint.complexGenerator
        (PaperLib.Semigroups.StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS)) := by
  intro _; obtain ⟨C, hC⟩ := h; exact ⟨C, hC.hilbertAdjoint⟩

end

end HilbertSpaceProps

end KreissConditions

/-! ### 2. The auxiliary integral function `kreissLambda` (`Λ(t)`) -/

section KreissLambda

/-- The auxiliary Kreiss integral function `kreissLambda g t = ∫ s in (2 : ℝ)..t, s / (g s) ^ 2`. -/
@[expose]
def kreissLambda (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (2 : ℝ)..t, s / (g s) ^ 2

/-- Definitional unfolding of `kreissLambda`. -/
theorem kreissLambda_def (g : ℝ → ℝ) (t : ℝ) :
    kreissLambda g t = ∫ s in (2 : ℝ)..t, s / (g s) ^ 2 := rfl

/-- Evaluation formula for `kreissLambda`. -/
@[simp, grind =]
theorem kreissLambda_apply (g : ℝ → ℝ) (t : ℝ) :
    kreissLambda g t = ∫ s in (2 : ℝ)..t, s / (g s) ^ 2 := rfl

/-- At the basepoint `t = 2`, `kreissLambda g 2 = 0`. -/
theorem kreissLambda_two (g : ℝ → ℝ) : kreissLambda g 2 = 0 := intervalIntegral.integral_same

/-- For any positive non-decreasing function `g` on `(0, ∞)` and `0 < a ≤ b`, the integrand
`s ↦ s / (g s) ^ 2` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_kreissIntegrand {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ s / (g s) ^ 2) volume a b := by
  have hanti : AntitoneOn (fun s : ℝ ↦ ((g s) ^ 2)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx y hy hxy
    have hx_pos : 0 < x := ha.trans_le hx.1
    have hgx_pos : 0 < g x := hg_pos x hx_pos
    exact inv_anti₀ (pow_pos hgx_pos 2)
      (pow_le_pow_left₀ hgx_pos.le (hg_mono hx_pos (ha.trans_le hy.1) hxy) 2)
  have hint := hanti.intervalIntegrable (μ := volume).continuousOn_mul continuous_id'.continuousOn
  simpa only [div_eq_mul_inv] using hint

private lemma div_le_intervalIntegral_kreissIntegrand {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b ^ 2 - a ^ 2) / (2 * (g b) ^ 2) ≤ ∫ s in a..b, s / (g s) ^ 2 := by
  have hb_pos : 0 < b := ha.trans_le hab
  have hmono_int := intervalIntegral.integral_mono_on hab
    ((continuous_id'.intervalIntegrable a b).div_const ((g b) ^ 2))
    (intervalIntegrable_kreissIntegrand hg_pos hg_mono ha hab)
    fun s hs ↦ by
      have hs_pos : 0 < s := ha.trans_le hs.1
      have hgs_pos : 0 < g s := hg_pos s hs_pos
      exact div_le_div_of_nonneg_left hs_pos.le (pow_pos hgs_pos 2)
        (pow_le_pow_left₀ hgs_pos.le (hg_mono hs_pos hb_pos hs.2) 2)
  rwa [intervalIntegral.integral_div, integral_id, div_div] at hmono_int

/-- Explicit quadratic lower bound `(t ^ 2 - 4) / (2 * (g t) ^ 2) ≤ kreissLambda g t` for
`2 ≤ t`. -/
theorem div_le_kreissLambda {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    {t : ℝ} (ht : 2 ≤ t) : (t ^ 2 - 4) / (2 * (g t) ^ 2) ≤ kreissLambda g t := by
  simpa only [kreissLambda_def, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    div_le_intervalIntegral_kreissIntegrand hg_pos hg_mono (by norm_num : (0 : ℝ) < 2) ht

/-- Strict positivity `0 < kreissLambda g t` for every `t > 2`. -/
theorem kreissLambda_pos {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    {t : ℝ} (ht : 2 < t) : 0 < kreissLambda g t := by
  have hgt_pos : 0 < g t := hg_pos t (by linarith)
  exact (div_pos (by nlinarith) (by positivity)).trans_le
    (div_le_kreissLambda hg_pos hg_mono ht.le)

/-- Strict monotonicity of `kreissLambda g` on `[2, ∞)`. -/
theorem kreissLambda_strictMonoOn {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    StrictMonoOn (kreissLambda g) (Set.Ici 2) := by
  intro a ha b hb hab
  have ha2 : 2 ≤ a := ha
  have ha_pos : 0 < a := by linarith
  have hgb_pos : 0 < g b := hg_pos b (by linarith)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_kreissIntegrand hg_pos hg_mono (by norm_num) ha2)
    (intervalIntegrable_kreissIntegrand hg_pos hg_mono ha_pos hab.le)
  have hdiff_pos : 0 < ∫ s in a..b, s / (g s) ^ 2 :=
    (div_pos (by nlinarith) (by positivity)).trans_le
      (div_le_intervalIntegral_kreissIntegrand hg_pos hg_mono ha_pos hab.le)
  rw [kreissLambda_def, kreissLambda_def, ← hadj]
  linarith

/-- Monotonicity of `kreissLambda g` on `[2, ∞)`. -/
theorem kreissLambda_monotoneOn {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    MonotoneOn (kreissLambda g) (Set.Ici 2) :=
  (kreissLambda_strictMonoOn hg_pos hg_mono).monotoneOn

/-- Divergence characterization: `kreissLambda g t → ∞` as `t → ∞` if and only if
`s ↦ s / (g s) ^ 2` is not integrable on `(2, ∞)`. -/
theorem tendsto_kreissLambda_atTop_iff_not_integrableOn {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    Tendsto (kreissLambda g) atTop atTop ↔
      ¬ IntegrableOn (fun s : ℝ ↦ s / (g s) ^ 2) (Set.Ioi 2) := by
  refine ⟨fun htop hint ↦ not_tendsto_nhds_of_tendsto_atTop htop _
    (intervalIntegral_tendsto_integral_Ioi (2 : ℝ) hint tendsto_id), fun hnot ↦ ?_⟩
  rw [tendsto_atTop_atTop]; intro B; by_contra! hbdd
  have hn2 : ∀ n : ℕ, (2 : ℝ) ≤ (n : ℝ) + 2 := fun n ↦ le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hfi : ∀ n : ℕ, IntegrableOn (fun s : ℝ ↦ s / (g s) ^ 2) (Set.Ioc 2 ((n : ℝ) + 2)) :=
    fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (hn2 n)).mp
      (intervalIntegrable_kreissIntegrand hg_pos hg_mono (by norm_num) (hn2 n))
  refine hnot (integrableOn_Ioi_of_intervalIntegral_norm_bounded B 2 hfi
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) (.of_forall fun n ↦ ?_))
  obtain ⟨a, ha_ge, ha_lt⟩ := hbdd ((n : ℝ) + 2)
  have heq : (∫ s in (2 : ℝ)..((n : ℝ) + 2), ‖s / (g s) ^ 2‖) = kreissLambda g ((n : ℝ) + 2) := by
    rw [kreissLambda_def]; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le (hn2 n)] at hs
    exact Real.norm_of_nonneg (div_nonneg (by linarith [hs.1]) (sq_nonneg _))
  exact heq.trans_le
    ((kreissLambda_monotoneOn hg_pos hg_mono (hn2 n) ((hn2 n).trans ha_ge) ha_ge).trans ha_lt.le)

end KreissLambda

/-! ### 3. Plancherel `L²` orbit bounds, dyadic decomposition, and main theorem -/

section ProofAndMainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_exp_neg_mul_realOperator_le {S : StronglyContinuousSemigroup H} {ω₁ M₁ b : ℝ}
    (hb : S.HasGrowthBound ω₁ M₁) {τ : ℝ} (hτ : 0 ≤ τ) (x : H) :
    ‖Real.exp (-(b * τ)) • S.realOperator τ x‖ ≤ M₁ * ‖x‖ * Real.exp (-((b - ω₁) * τ)) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h1 := ((S.realOperator τ).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hb.bound τ hτ) (norm_nonneg _))
  calc Real.exp (-(b * τ)) * ‖S.realOperator τ x‖
      ≤ Real.exp (-(b * τ)) * (M₁ * Real.exp (ω₁ * τ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = M₁ * ‖x‖ * Real.exp (-((b - ω₁) * τ)) := by
        rw [show -((b - ω₁) * τ) = -(b * τ) + ω₁ * τ by ring, Real.exp_add]; ring

private lemma dampedOrbit_plancherel_eq (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {ω₁ M₁ b : ℝ} (hb : S.HasGrowthBound ω₁ M₁) (hb_gt : ω₁ < b)
    (x : H) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-2 * b * τ) * ‖S.realOperator τ x‖ ^ 2) (Set.Ioi 0) ∧
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-2 * b * τ) * ‖S.realOperator τ x‖ ^ 2 =
        (2 * Real.pi)⁻¹ *
          ∫ ω : ℝ, ‖(S.complexGenerator hS).resolvent ((b : ℂ) + (ω : ℂ) * Complex.I) x‖ ^ 2 := by
  let f : ℝ → H := Set.indicator (Set.Ioi (0 : ℝ))
    (fun τ ↦ Real.exp (-(b * τ)) • S.realOperator τ x)
  have hmeas : AEStronglyMeasurable f volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      (S.continuous_realOperator_apply x)).aestronglyMeasurable.indicator measurableSet_Ioi
  have hf_int : Integrable f := by
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -(b - ω₁)) (by linarith) 0).const_mul
        (M₁ * ‖x‖))).mono' hmeas (.of_forall fun τ ↦ ?_)
    by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
    · simpa only [f, Set.indicator_of_mem hτ, neg_mul] using
        norm_exp_neg_mul_realOperator_le hb hτ.le x
    · simp [f, hτ]
  have hnorm_sq_eq : ∀ τ : ℝ, ‖Real.exp (-(b * τ)) • S.realOperator τ x‖ ^ 2 =
      Real.exp (-2 * b * τ) * ‖S.realOperator τ x‖ ^ 2 := fun τ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hrew_f : (fun τ : ℝ ↦ ‖f τ‖ ^ 2) = Set.indicator (Set.Ioi (0 : ℝ))
      (fun τ ↦ Real.exp (-2 * b * τ) * ‖S.realOperator τ x‖ ^ 2) := by
    ext τ; by_cases hτ : τ ∈ Set.Ioi (0 : ℝ) <;> simp [f, hτ, hnorm_sq_eq]
  have hsq_int : Integrable (fun τ : ℝ ↦ ‖f τ‖ ^ 2) := by
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -2 * (b - ω₁)) (by linarith) 0).const_mul
        ((M₁ * ‖x‖) ^ 2))).mono' (hmeas.norm.pow 2) (.of_forall fun τ ↦ ?_)
    rw [congrFun hrew_f τ]
    by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem hτ, ← hnorm_sq_eq τ, Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_exp_neg_mul_realOperator_le hb hτ.le x)
        2).trans_eq (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring)
    · simp [hτ]
  have hf₂ : MemLp f 2 volume := (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int
  have hFour : ∀ ω : ℝ, bochnerFourier f ω = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
      (S.complexGenerator hS).resolvent ((b : ℂ) + (ω : ℂ) * Complex.I) x := fun ω ↦ by
    rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one]; congr 1
    rw [S.resolvent_complexGenerator_apply hS hb (by simp [hb_gt]) x,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
    · simp only [f, Set.indicator_of_mem hτ, ← Complex.coe_smul, smul_smul, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 2; rw [RCLike.inner_apply, conj_trivial]; push_cast; ring
    · simp [f, hτ]
  have hc : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hFour_sq : (fun ω : ℝ ↦ ‖bochnerFourier f ω‖ ^ 2) = fun ω : ℝ ↦
      (2 * Real.pi)⁻¹ *
        ‖(S.complexGenerator hS).resolvent ((b : ℂ) + (ω : ℂ) * Complex.I) x‖ ^ 2 := by
    ext ω; rw [hFour ω, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      mul_pow, hc]
  refine ⟨by rwa [hrew_f, integrable_indicator_iff measurableSet_Ioi] at hsq_int, ?_⟩
  rw [← integral_indicator measurableSet_Ioi, ← hrew_f,
    ← hf_int.integral_norm_sq_bochnerFourier_eq hf₂, hFour_sq, integral_const_mul]

section
open PaperLib.Semigroups.StronglyContinuousSemigroup
  (integrable_sq_norm_resolvent_complexGenerator_vert
   integral_sq_norm_resolvent_complexGenerator_vert_le)

/-- **Plancherel `L²` orbit bound**: if `S` is a complex-linear `C₀`-semigroup on a complex Hilbert
space `H` whose generator satisfies `HasGeneralizedKreissBound (S.complexGenerator hS) g`, then
there exists `K > 0` independent of `t` and `x` such that
`∫ τ in (0 : ℝ)..t, ‖S.realOperator τ x‖ ^ 2 ≤ K * (g t) ^ 2 * ‖x‖ ^ 2` for all `t > 1` and
`x : H`. -/
theorem exists_integral_norm_sq_orbit_le (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g) :
    ∃ K > 0, ∀ t : ℝ, 1 < t → ∀ x : H,
      ∫ τ in (0 : ℝ)..t, ‖S.realOperator τ x‖ ^ 2 ≤ K * (g t) ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨M₁, hb₁⟩ := hasGrowthBound_pos_of_hasGeneralizedKreissBound S hS hK (1 / 2) (by norm_num)
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hb₁.one_le
  have hg1_pos : 0 < g 1 := hK.g_pos 1 zero_lt_one
  set K : ℝ := Real.exp 2 * (1 / g 1 + 1) ^ 2 * M₁ ^ 2
  refine ⟨K, by positivity, fun t ht x ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans ht
  set σ : ℝ := 1 / t
  have hσ_pos : 0 < σ := one_div_pos.mpr ht_pos
  have hσ_lt1 : σ < 1 := (div_lt_one ht_pos).mpr ht
  obtain ⟨Mσ, hbσ⟩ := hasGrowthBound_pos_of_hasGeneralizedKreissBound S hS hK (σ / 2)
    (by positivity)
  obtain ⟨hIoi_σ, hplanchσ⟩ := dampedOrbit_plancherel_eq S hS hbσ (b := σ) (by linarith) x
  set A := S.complexGenerator hS
  have hres_cmp : ∀ ω : ℝ,
      ‖A.resolvent ((σ : ℂ) + (ω : ℂ) * Complex.I) x‖ ^ 2 ≤
        (1 + g t) ^ 2 * ‖A.resolvent (((1 : ℝ) : ℂ) + (ω : ℂ) * Complex.I) x‖ ^ 2 := fun ω ↦ by
    set zσ : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
    set z1 : ℂ := ((1 : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    have hzσ : 0 < zσ.re := by simp [zσ, hσ_pos]
    have hid := LinearPMap.resolvent_sub_resolvent_apply
      (hK.mem_resolventSet hzσ) (hK.mem_resolventSet (z := z1) (by simp [z1])) x
    rw [show z1 - zσ = ((1 - σ : ℝ) : ℂ) by simp [z1, zσ] ] at hid
    have heq := eq_add_of_sub_eq' hid
    have hRσ_le : ‖A.resolvent zσ‖ ≤ g t := by
      simpa only [show 1 / zσ.re = t by simp [zσ, σ] ] using hK.norm_resolvent_le hzσ
    have hgt_pos : 0 < g t := hK.g_pos t ht_pos
    have hpt : ‖A.resolvent zσ x‖ ≤ (1 + g t) * ‖A.resolvent z1 x‖ := calc
      ‖A.resolvent zσ x‖ ≤ ‖A.resolvent z1 x‖ +
          ‖((1 - σ : ℝ) : ℂ) • A.resolvent zσ (A.resolvent z1 x)‖ :=
        heq ▸ norm_add_le _ _
      _ = ‖A.resolvent z1 x‖ + (1 - σ) * ‖A.resolvent zσ (A.resolvent z1 x)‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ ‖A.resolvent z1 x‖ + 1 * (g t * ‖A.resolvent z1 x‖) := by
          gcongr
          · linarith
          · exact ((A.resolvent zσ).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hRσ_le (norm_nonneg _))
      _ = (1 + g t) * ‖A.resolvent z1 x‖ := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans_eq (mul_pow _ _ 2)
  have hIoi_le : ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-2 * σ * τ) * ‖S.realOperator τ x‖ ^ 2 ≤
      (1 + g t) ^ 2 * (M₁ ^ 2 * ‖x‖ ^ 2) := by
    have hmono := integral_mono
      (integrable_sq_norm_resolvent_complexGenerator_vert S hS hbσ (b := σ) (by linarith) x)
      ((integrable_sq_norm_resolvent_complexGenerator_vert S hS hb₁ (b := 1) (by norm_num)
        x).const_mul ((1 + g t) ^ 2)) hres_cmp
    rw [integral_const_mul] at hmono
    have hvert1 := integral_sq_norm_resolvent_complexGenerator_vert_le S hS hb₁
      (b := 1) (by norm_num) x
    calc ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-2 * σ * τ) * ‖S.realOperator τ x‖ ^ 2
        = (2 * Real.pi)⁻¹ *
            ∫ ω : ℝ, ‖A.resolvent ((σ : ℂ) + (ω : ℂ) * Complex.I) x‖ ^ 2 := hplanchσ
      _ ≤ (2 * Real.pi)⁻¹ * ((1 + g t) ^ 2 * ((Real.pi * M₁ ^ 2 / (1 - 1 / 2)) * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hvert1 (sq_nonneg _)))
            (by positivity)
      _ = (1 + g t) ^ 2 * (M₁ ^ 2 * ‖x‖ ^ 2) := by field_simp [Real.pi_ne_zero]; ring
  have hcont_orb : Continuous (fun τ : ℝ ↦ ‖S.realOperator τ x‖ ^ 2) :=
    (S.continuous_realOperator_apply x).norm.pow 2
  have hIoc_int_lhs : IntegrableOn (fun τ : ℝ ↦ Real.exp (-2) * ‖S.realOperator τ x‖ ^ 2)
      (Set.Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp
      ((hcont_orb.const_mul (Real.exp (-2))).intervalIntegrable 0 t)
  have hlow_exp : Real.exp (-2) * ∫ τ in (0 : ℝ)..t, ‖S.realOperator τ x‖ ^ 2 ≤
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-2 * σ * τ) * ‖S.realOperator τ x‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ht_pos.le, ← integral_const_mul]
    refine (setIntegral_mono_on hIoc_int_lhs (hIoi_σ.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc fun τ hτ ↦ ?_).trans
      (setIntegral_mono_set hIoi_σ
        (ae_of_all _ fun τ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
        (Eventually.of_forall Ioc_subset_Ioi_self))
    have hστ : σ * τ ≤ 1 := by
      dsimp only [σ]; rw [one_div_mul_eq_div]; exact (div_le_one ht_pos).mpr hτ.2
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
  have h1_add_gt : 1 + g t ≤ (1 / g 1 + 1) * g t := by
    have hone_le : 1 ≤ (1 / g 1) * g t := calc
      (1 : ℝ) = (1 / g 1) * g 1 := by field_simp [hg1_pos.ne']
      _ ≤ (1 / g 1) * g t :=
        mul_le_mul_of_nonneg_left (hK.g_monotoneOn zero_lt_one ht_pos ht.le) (by positivity)
    linarith
  have hgt_pos : 0 < g t := hK.g_pos t ht_pos
  have hexp_mul := mul_le_mul_of_nonneg_left (hlow_exp.trans hIoi_le) (Real.exp_nonneg 2)
  rw [← mul_assoc, ← Real.exp_add, show (2 : ℝ) + -2 = 0 by norm_num, Real.exp_zero,
    one_mul] at hexp_mul
  calc ∫ τ in (0 : ℝ)..t, ‖S.realOperator τ x‖ ^ 2
      ≤ Real.exp 2 * ((1 + g t) ^ 2 * (M₁ ^ 2 * ‖x‖ ^ 2)) := hexp_mul
    _ ≤ Real.exp 2 * (((1 / g 1 + 1) ^ 2 * (g t) ^ 2) * (M₁ ^ 2 * ‖x‖ ^ 2)) := by
        gcongr; exact (pow_le_pow_left₀ (by positivity) h1_add_gt 2).trans_eq (mul_pow _ _ 2)
    _ = K * (g t) ^ 2 * ‖x‖ ^ 2 := by dsimp only [K]; ring

end

/-- **Simultaneous Plancherel `L²` orbit bounds for `S` and `S.hilbertAdjoint`**: under
`HasGeneralizedKreissBound (S.complexGenerator hS) g`, there exists a single constant `K > 0`
controlling `∫ τ in (0 : ℝ)..t, ‖S.realOperator τ x‖ ^ 2` and
`∫ τ in (0 : ℝ)..t, ‖S.hilbertAdjoint.realOperator τ y‖ ^ 2` for every `t > 1`, both for arbitrary
vectors `x, y : H` and for unit vectors `‖x‖ = 1`, `‖y‖ = 1`. -/
theorem exists_integral_norm_sq_orbit_and_adjoint_le (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    ∃ K > 0, ∀ t : ℝ, 1 < t →
      (∀ x : H, ∫ τ in (0 : ℝ)..t, ‖S.realOperator τ x‖ ^ 2 ≤ K * (g t) ^ 2 * ‖x‖ ^ 2) ∧
      (∀ y : H, ∫ τ in (0 : ℝ)..t, ‖S.hilbertAdjoint.realOperator τ y‖ ^ 2 ≤
        K * (g t) ^ 2 * ‖y‖ ^ 2) ∧
      (∀ x : H, ‖x‖ = 1 → ∫ τ in (0 : ℝ)..t, ‖S.realOperator τ x‖ ^ 2 ≤ K * (g t) ^ 2) ∧
      (∀ y : H, ‖y‖ = 1 →
        ∫ τ in (0 : ℝ)..t, ‖S.hilbertAdjoint.realOperator τ y‖ ^ 2 ≤ K * (g t) ^ 2) := by
  intro _
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_integral_norm_sq_orbit_le S hS hK
  obtain ⟨K₂, _, hK₂⟩ := exists_integral_norm_sq_orbit_le S.hilbertAdjoint
    (PaperLib.Semigroups.StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS)
    hK.hilbertAdjoint
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁_pos, fun t ht ↦ ?_⟩
  have h1 : ∀ x : H,
      ∫ τ in (0 : ℝ)..t, ‖S.realOperator τ x‖ ^ 2 ≤ max K₁ K₂ * (g t) ^ 2 * ‖x‖ ^ 2 := fun x ↦
    (hK₁ t ht x).trans (by gcongr; exact le_max_left K₁ K₂)
  have h2 : ∀ y : H,
      ∫ τ in (0 : ℝ)..t, ‖S.hilbertAdjoint.realOperator τ y‖ ^ 2 ≤
        max K₁ K₂ * (g t) ^ 2 * ‖y‖ ^ 2 := fun y ↦
    (hK₂ t ht y).trans (by gcongr; exact le_max_right K₁ K₂)
  exact ⟨h1, h2, fun x hx ↦ by simpa [hx] using h1 x, fun y hy ↦ by simpa [hy] using h2 y⟩

private lemma intervalIntegral_mul_sq_le_of_continuous {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) {a b : ℝ} (hab : a ≤ b) :
    (∫ τ in a..b, u τ * v τ) ^ 2 ≤
      (∫ τ in a..b, (u τ) ^ 2) * (∫ τ in a..b, (v τ) ^ 2) := by
  set A : ℝ := ∫ τ in a..b, (u τ) ^ 2
  set B : ℝ := ∫ τ in a..b, u τ * v τ
  set C : ℝ := ∫ τ in a..b, (v τ) ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun τ _ ↦ sq_nonneg (u τ)
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * B + C := fun r ↦ by
    have hnn : 0 ≤ ∫ τ in a..b, (r * u τ - v τ) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun τ _ ↦ sq_nonneg _
    have hu2 : IntervalIntegrable (fun τ ↦ (u τ) ^ 2) volume a b :=
      (hu.pow 2).intervalIntegrable a b
    have huv : IntervalIntegrable (fun τ ↦ u τ * v τ) volume a b :=
      (hu.mul hv).intervalIntegrable a b
    have hv2 : IntervalIntegrable (fun τ ↦ (v τ) ^ 2) volume a b :=
      (hv.pow 2).intervalIntegrable a b
    rwa [show (fun τ : ℝ ↦ (r * u τ - v τ) ^ 2) =
        fun τ : ℝ ↦ (r ^ 2 * (u τ) ^ 2 - 2 * r * (u τ * v τ)) + (v τ) ^ 2 by ext τ; ring,
      intervalIntegral.integral_add ((hu2.const_mul _).sub (huv.const_mul _)) hv2,
      intervalIntegral.integral_sub (hu2.const_mul _) (huv.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, zero_mul]; by_contra hB_pos
    have hB_ne : B ≠ 0 := fun h0 ↦ hB_pos (by simp [h0])
    have hq := hquad ((C + 1) / (2 * B)); rw [← hA0, mul_zero, zero_sub] at hq
    linarith [show -2 * ((C + 1) / (2 * B)) * B + C = -1 by field_simp [hB_ne]; ring]
  · linarith [mul_nonneg hA_pos.le (hquad (B / A)),
      show A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 by
        field_simp [hA_pos.ne']; ring]

private lemma inner_realOperator_eq_inner_hilbertAdjoint (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {t τ : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t) (x y : H) :
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    ⟪S.realOperator t x, y⟫_ℂ =
      ⟪S.realOperator (t - τ) x, S.hilbertAdjoint.realOperator τ y⟫_ℂ := by
  intro _
  have hsplit : S.realOperator t x = S.realOperator τ (S.realOperator (t - τ) x) := by
    rw [← S.realOperator_add_apply τ (t - τ) hτ (sub_nonneg.mpr hτt) x, add_sub_cancel]
  rw [hsplit, S.realOperator_def τ, S.hilbertAdjoint.realOperator_def τ,
    ← S.complexLinearOperator_apply hS τ.toNNReal,
    ← S.hilbertAdjoint.complexLinearOperator_apply
      (PaperLib.Semigroups.StronglyContinuousSemigroup.IsComplexLinear.hilbertAdjoint hS)
      τ.toNNReal,
    PaperLib.Semigroups.StronglyContinuousSemigroup.hilbertAdjoint_complexLinearOperator
      S hS τ.toNNReal,
    ContinuousLinearMap.adjoint_inner_right]

private lemma sum_dyadic_shifted_integral {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    ∀ m : ℕ, ∑ n ∈ Finset.Ico 1 (m + 1),
      (∫ u in (t - (2 : ℝ) ^ n)..(t - (2 : ℝ) ^ (n - 1)), f u) =
        ∫ u in (t - (2 : ℝ) ^ m)..(t - 1), f u
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), sum_dyadic_shifted_integral hf t m,
      Nat.add_sub_cancel, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private lemma sum_dyadic_kreissIntegrand {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    ∀ m : ℕ, ∑ n ∈ Finset.Ico 1 (m + 1),
      (∫ s in ((2 : ℝ) ^ n)..((2 : ℝ) ^ (n + 1)), s / (g s) ^ 2) =
        kreissLambda g ((2 : ℝ) ^ (m + 1))
  | 0 => by simp
  | m + 1 => by
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), sum_dyadic_kreissIntegrand hg_pos hg_mono m,
      kreissLambda_def, kreissLambda_def]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_kreissIntegrand hg_pos hg_mono (by norm_num) h2_le)
      (intervalIntegrable_kreissIntegrand hg_pos hg_mono (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))

/-- **Quantitative dyadic Kreiss operator-norm bound**: if `S` is a complex-linear `C₀`-semigroup on
a complex Hilbert space `H` with `HasGeneralizedKreissBound (S.complexGenerator hS) g`, then there
exists `K > 0` such that
`‖S.realOperator t‖ ≤ Real.sqrt 6 * K * g t / Real.sqrt (kreissLambda g t)` for every `t > 2`. -/
theorem exists_norm_realOperator_le_kreiss (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g) :
    ∃ K > 0, ∀ t : ℝ, 2 < t →
      ‖S.realOperator t‖ ≤ Real.sqrt 6 * K * g t / Real.sqrt (kreissLambda g t) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  obtain ⟨K, hK_pos, hK_all⟩ := exists_integral_norm_sq_orbit_and_adjoint_le S hS hK
  refine ⟨K, hK_pos, fun t ht ↦ ?_⟩
  have hΛ_pos : 0 < kreissLambda g t := kreissLambda_pos hK.g_pos hK.g_monotoneOn ht
  have hgt_pos : 0 < g t := hK.g_pos t (by linarith)
  have hbound_nn : 0 ≤ Real.sqrt 6 * K * g t / Real.sqrt (kreissLambda g t) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun x ↦ ?_
  have hinterv : ∀ {a b : ℝ}, 1 ≤ a → a < b → b ≤ t →
      ((b - a) / g b) ^ 2 * ‖S.realOperator t x‖ ^ 2 ≤
        K * ∫ u in (t - b)..(t - a), ‖S.realOperator u x‖ ^ 2 := by
    intro a b ha1 hab hbt
    have hb_gt1 : 1 < b := ha1.trans_lt hab
    have hgb_pos : 0 < g b := hK.g_pos b (zero_lt_one.trans hb_gt1)
    set y : H := S.realOperator t x
    have hself_norm : ‖⟪S.realOperator t x, y⟫_ℂ‖ = ‖y‖ ^ 2 := by
      have hself : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      rw [show S.realOperator t x = y from rfl, hself, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
    have hcont_u : Continuous (fun τ : ℝ ↦ ‖S.realOperator (t - τ) x‖) :=
      ((S.continuous_realOperator_apply x).comp (continuous_const.sub continuous_id)).norm
    have hcont_v : Continuous (fun τ : ℝ ↦ ‖S.hilbertAdjoint.realOperator τ y‖) :=
      (S.hilbertAdjoint.continuous_realOperator_apply y).norm
    have hlin_le : (b - a) * ‖y‖ ^ 2 ≤
        ∫ τ in a..b, ‖S.realOperator (t - τ) x‖ * ‖S.hilbertAdjoint.realOperator τ y‖ := by
      have hconst : (b - a) * ‖y‖ ^ 2 = ∫ _ in a..b, ‖⟪S.realOperator t x, y⟫_ℂ‖ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hself_norm]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
        ((hcont_u.mul hcont_v).intervalIntegrable a b) fun τ hτ ↦ ?_
      rw [inner_realOperator_eq_inner_hilbertAdjoint S hS (by linarith [hτ.1])
        (hτ.2.trans hbt) x y]
      exact norm_inner_le_norm _ _
    have hsq_le : ((b - a) * ‖y‖ ^ 2) ^ 2 ≤
        (∫ τ in a..b, ‖S.realOperator (t - τ) x‖ ^ 2) *
          (∫ τ in a..b, ‖S.hilbertAdjoint.realOperator τ y‖ ^ 2) :=
      (pow_le_pow_left₀ (by positivity) hlin_le 2).trans
        (intervalIntegral_mul_sq_le_of_continuous hcont_u hcont_v hab.le)
    have hadj_ab_le : ∫ τ in a..b, ‖S.hilbertAdjoint.realOperator τ y‖ ^ 2 ≤
        K * (g b) ^ 2 * ‖y‖ ^ 2 := by
      have hv2 : Continuous (fun τ : ℝ ↦ ‖S.hilbertAdjoint.realOperator τ y‖ ^ 2) := hcont_v.pow 2
      have hsplit0 := intervalIntegral.integral_add_adjacent_intervals
        (hv2.intervalIntegrable (μ := volume) 0 a) (hv2.intervalIntegrable (μ := volume) a b)
      have h0a_nn : 0 ≤ ∫ τ in (0 : ℝ)..a, ‖S.hilbertAdjoint.realOperator τ y‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ sq_nonneg _
      linarith [(hK_all b hb_gt1).2.1 y]
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ ‖S.realOperator u x‖ ^ 2) t] at hsq_le
    have hsub_nn : 0 ≤ ∫ u in (t - b)..(t - a), ‖S.realOperator u x‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ sq_nonneg _
    have hcomb : ((b - a) * ‖y‖ ^ 2) ^ 2 ≤
        (∫ u in (t - b)..(t - a), ‖S.realOperator u x‖ ^ 2) * (K * (g b) ^ 2 * ‖y‖ ^ 2) :=
      hsq_le.trans (mul_le_mul_of_nonneg_left hadj_ab_le hsub_nn)
    by_cases hy0 : ‖y‖ = 0
    · change ((b - a) / g b) ^ 2 * ‖y‖ ^ 2 ≤ _
      rw [hy0, zero_pow two_ne_zero, mul_zero]; exact mul_nonneg hK_pos.le hsub_nn
    · have hcancel : (b - a) ^ 2 * ‖y‖ ^ 2 ≤
          K * (g b) ^ 2 * ∫ u in (t - b)..(t - a), ‖S.realOperator u x‖ ^ 2 :=
        le_of_mul_le_mul_right (by
          calc ((b - a) ^ 2 * ‖y‖ ^ 2) * ‖y‖ ^ 2 = ((b - a) * ‖y‖ ^ 2) ^ 2 := by ring
            _ ≤ _ := hcomb
            _ = (K * (g b) ^ 2 * ∫ u in (t - b)..(t - a), ‖S.realOperator u x‖ ^ 2) *
                ‖y‖ ^ 2 := by ring) (sq_pos_iff.mpr hy0)
      calc ((b - a) / g b) ^ 2 * ‖y‖ ^ 2 = ((b - a) ^ 2 * ‖y‖ ^ 2) / (g b) ^ 2 := by ring
        _ ≤ (K * (g b) ^ 2 * ∫ u in (t - b)..(t - a), ‖S.realOperator u x‖ ^ 2) / (g b) ^ 2 :=
            div_le_div_of_nonneg_right hcancel (sq_nonneg (g b))
        _ = K * ∫ u in (t - b)..(t - a), ‖S.realOperator u x‖ ^ 2 := by
            field_simp [(pow_pos hgb_pos 2).ne']
  set N : ℕ := Nat.log 2 ⌊t⌋₊
  have hfl_ge2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht.le
  obtain ⟨hpow_le_fl, hfl_lt_pow⟩ := (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mp
    (rfl : Nat.log 2 ⌊t⌋₊ = N)
  have hpowN_le_t : (2 : ℝ) ^ N ≤ t :=
    (show (2 : ℝ) ^ N ≤ (⌊t⌋₊ : ℝ) by exact_mod_cast hpow_le_fl).trans (Nat.floor_le (by linarith))
  have ht_lt_powN1 : t < (2 : ℝ) ^ (N + 1) :=
    (Nat.lt_floor_add_one t).trans_le (by exact_mod_cast (hfl_lt_pow : ⌊t⌋₊ + 1 ≤ 2 ^ (N + 1)))
  have hsum_step : ∀ n ∈ Finset.Ico 1 (N + 1),
      (1 / 4 : ℝ) * ((2 : ℝ) ^ n / g ((2 : ℝ) ^ n)) ^ 2 * ‖S.realOperator t x‖ ^ 2 ≤
        K * ∫ u in (t - (2 : ℝ) ^ n)..(t - (2 : ℝ) ^ (n - 1)), ‖S.realOperator u x‖ ^ 2 := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hdiff_eq : ((2 : ℝ) ^ n - (2 : ℝ) ^ (n - 1)) = (2 : ℝ) ^ n / 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.1
      simp only [add_tsub_cancel_left, pow_add, pow_one]; ring
    have hrew_lhs : (((2 : ℝ) ^ n - (2 : ℝ) ^ (n - 1)) / g ((2 : ℝ) ^ n)) ^ 2 =
        (1 / 4 : ℝ) * ((2 : ℝ) ^ n / g ((2 : ℝ) ^ n)) ^ 2 := by rw [hdiff_eq]; ring
    simpa only [hrew_lhs] using hinterv (one_le_pow₀ (by norm_num))
      (pow_lt_pow_right₀ (by norm_num) (by omega : n - 1 < n))
      ((pow_le_pow_right₀ (by norm_num) (by omega : n ≤ N)).trans hpowN_le_t)
  have hcont_orb : Continuous (fun u : ℝ ↦ ‖S.realOperator u x‖ ^ 2) :=
    (S.continuous_realOperator_apply x).norm.pow 2
  have halmost : (1 / 4 : ℝ) *
        (∑ n ∈ Finset.Ico 1 (N + 1), ((2 : ℝ) ^ n / g ((2 : ℝ) ^ n)) ^ 2) *
          ‖S.realOperator t x‖ ^ 2 ≤ K ^ 2 * (g t) ^ 2 * ‖x‖ ^ 2 := by
    have hsum := Finset.sum_le_sum hsum_step
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_dyadic_shifted_integral hcont_orb t N] at hsum
    have hsub_le_0t : ∫ u in (t - (2 : ℝ) ^ N)..(t - 1), ‖S.realOperator u x‖ ^ 2 ≤
        ∫ u in (0 : ℝ)..t, ‖S.realOperator u x‖ ^ 2 := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_orb.intervalIntegrable (μ := volume) 0 (t - (2 : ℝ) ^ N))
        (hcont_orb.intervalIntegrable (μ := volume) (t - (2 : ℝ) ^ N) (t - 1))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_orb.intervalIntegrable (μ := volume) 0 (t - 1))
        (hcont_orb.intervalIntegrable (μ := volume) (t - 1) t)
      linarith [intervalIntegral.integral_nonneg (μ := volume) (by linarith : 0 ≤ t - (2 : ℝ) ^ N)
        fun u _ ↦ sq_nonneg ‖S.realOperator u x‖,
        intervalIntegral.integral_nonneg (μ := volume) (by linarith : t - 1 ≤ t)
          fun u _ ↦ sq_nonneg ‖S.realOperator u x‖]
    have hsum' : (1 / 4 : ℝ) *
        (∑ n ∈ Finset.Ico 1 (N + 1), ((2 : ℝ) ^ n / g ((2 : ℝ) ^ n)) ^ 2) *
          ‖S.realOperator t x‖ ^ 2 ≤
        K * ∫ u in (t - (2 : ℝ) ^ N)..(t - 1), ‖S.realOperator u x‖ ^ 2 := by
      simpa only [mul_assoc] using hsum
    exact hsum'.trans ((mul_le_mul_of_nonneg_left
      (hsub_le_0t.trans ((hK_all t (by linarith)).1 x)) hK_pos.le).trans_eq (by ring))
  have hdyadic_low : (2 / 3 : ℝ) * kreissLambda g t ≤
      ∑ n ∈ Finset.Ico 1 (N + 1), ((2 : ℝ) ^ n / g ((2 : ℝ) ^ n)) ^ 2 := by
    have hterm_up : ∀ n ∈ Finset.Ico 1 (N + 1),
        ∫ s in ((2 : ℝ) ^ n)..((2 : ℝ) ^ (n + 1)), s / (g s) ^ 2 ≤
          (3 / 2 : ℝ) * ((2 : ℝ) ^ n / g ((2 : ℝ) ^ n)) ^ 2 := fun n _ ↦ by
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      have hg2n_pos : 0 < g ((2 : ℝ) ^ n) := hK.g_pos _ h2n_pos
      have hmono := intervalIntegral.integral_mono_on h2n_le
        (intervalIntegrable_kreissIntegrand hK.g_pos hK.g_monotoneOn h2n_pos h2n_le)
        ((continuous_id'.intervalIntegrable _ _).div_const ((g ((2 : ℝ) ^ n)) ^ 2)) fun s hs ↦
          div_le_div_of_nonneg_left (h2n_pos.trans_le hs.1).le (pow_pos hg2n_pos 2)
            (pow_le_pow_left₀ hg2n_pos.le (hK.g_monotoneOn h2n_pos (h2n_pos.trans_le hs.1) hs.1) 2)
      rw [intervalIntegral.integral_div, integral_id] at hmono
      exact hmono.trans_eq (by rw [pow_succ (2 : ℝ) n]; ring)
    have hsum_up := Finset.sum_le_sum hterm_up
    rw [sum_dyadic_kreissIntegrand hK.g_pos hK.g_monotoneOn N, ← Finset.mul_sum] at hsum_up
    linarith [kreissLambda_monotoneOn hK.g_pos hK.g_monotoneOn
      (Set.mem_Ici.mpr ht.le) (Set.mem_Ici.mpr (ht.le.trans ht_lt_powN1.le)) ht_lt_powN1.le]
  have hsq_x : ‖S.realOperator t x‖ ^ 2 ≤
      ((Real.sqrt 6 * K * g t / Real.sqrt (kreissLambda g t)) * ‖x‖) ^ 2 := by
    have h1 : (1 / 6 : ℝ) * kreissLambda g t * ‖S.realOperator t x‖ ^ 2 ≤
        K ^ 2 * (g t) ^ 2 * ‖x‖ ^ 2 :=
      (calc (1 / 6 : ℝ) * kreissLambda g t * ‖S.realOperator t x‖ ^ 2
          = (1 / 4 : ℝ) * ((2 / 3 : ℝ) * kreissLambda g t) * ‖S.realOperator t x‖ ^ 2 := by ring
        _ ≤ _ := by gcongr).trans halmost
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 6 / kreissLambda g t by positivity)
    rwa [show (6 / kreissLambda g t) *
        ((1 / 6 : ℝ) * kreissLambda g t * ‖S.realOperator t x‖ ^ 2) =
        ‖S.realOperator t x‖ ^ 2 by field_simp [hΛ_pos.ne'],
      show (6 / kreissLambda g t) * (K ^ 2 * (g t) ^ 2 * ‖x‖ ^ 2) =
        ((Real.sqrt 6 * K * g t / Real.sqrt (kreissLambda g t)) * ‖x‖) ^ 2 by
        rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt hΛ_pos.le]; ring] at hmul
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbound_nn (norm_nonneg x))).mp hsq_x

/-- Explicit large-time Kreiss operator-norm bound: there exists `c > 0` such that eventually as
`t → ∞`, `‖S.realOperator t‖ ≤ c * (g t / Real.sqrt (kreissLambda g t))`. -/
theorem exists_pos_eventually_norm_realOperator_le_div_sqrt_kreissLambda
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g) :
    ∃ c > 0, ∀ᶠ t in atTop,
      ‖S.realOperator t‖ ≤ c * (g t / Real.sqrt (kreissLambda g t)) := by
  obtain ⟨K, hK_pos, hbound⟩ := exists_norm_realOperator_le_kreiss S hS hK
  refine ⟨Real.sqrt 6 * K, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht
  simpa only [mul_div_assoc] using hbound t ht

/-- **Unified Kreiss Growth Rate**: for any complex-linear `C₀`-semigroup `S` on a complex Hilbert
space `H` whose generator satisfies `HasGeneralizedKreissBound (S.complexGenerator hS) g`,
`(fun t ↦ ‖S.realOperator t‖) =O[atTop] (fun t ↦ g t / Real.sqrt (kreissLambda g t))`. -/
theorem isBigO_norm_realOperator_div_sqrt_kreissLambda
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ g t / Real.sqrt (kreissLambda g t)) := by
  obtain ⟨c, _, hc⟩ := exists_pos_eventually_norm_realOperator_le_div_sqrt_kreissLambda S hS hK
  refine IsBigO.of_bound c ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ), hc] with t ht hle
  have hgt_pos : 0 < g t := hK.g_pos t (by linarith)
  have hΛ_pos : 0 < kreissLambda g t := kreissLambda_pos hK.g_pos hK.g_monotoneOn ht
  rwa [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]

end ProofAndMainTheorem

/-! ### 4. Asymptotic comparison properties and classical Kreiss growth corollaries -/

section UnifiedCorollaries

/-- For any positive non-decreasing profile `g` on `(0, ∞)`,
`(fun t ↦ g t / Real.sqrt (kreissLambda g t)) =O[atTop] g`. -/
theorem isBigO_div_sqrt_kreissLambda_self {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    (fun t : ℝ ↦ g t / Real.sqrt (kreissLambda g t)) =O[atTop] g := by
  have hsqrt3_pos : 0 < Real.sqrt (kreissLambda g 3) :=
    Real.sqrt_pos.mpr (kreissLambda_pos hg_pos hg_mono (by norm_num))
  refine IsBigO.of_bound (Real.sqrt (kreissLambda g 3))⁻¹ ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
  have hgt_pos : 0 < g t := hg_pos t (by linarith)
  have hsqrt_le : Real.sqrt (kreissLambda g 3) ≤ Real.sqrt (kreissLambda g t) :=
    Real.sqrt_le_sqrt (kreissLambda_monotoneOn hg_pos hg_mono
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) ht)
  have hΛt_pos : 0 < Real.sqrt (kreissLambda g t) := hsqrt3_pos.trans_le hsqrt_le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hgt_pos.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hgt_pos.le hsqrt3_pos hsqrt_le

/-- Equivalence between `(fun t ↦ g t / Real.sqrt (kreissLambda g t)) =o[atTop] g` and divergence
`Tendsto (kreissLambda g) atTop atTop`. -/
theorem isLittleO_div_sqrt_kreissLambda_self_iff_tendsto_atTop {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    ((fun t : ℝ ↦ g t / Real.sqrt (kreissLambda g t)) =o[atTop] g) ↔
      Tendsto (kreissLambda g) atTop atTop := by
  rw [isLittleO_iff_tendsto' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht h0 ↦
    absurd h0 (hg_pos t ht).ne')]
  have hcongr : (fun t : ℝ ↦ (g t / Real.sqrt (kreissLambda g t)) / g t) =ᶠ[atTop]
      fun t : ℝ ↦ (Real.sqrt (kreissLambda g t))⁻¹ :=
    (eventually_gt_atTop (2 : ℝ)).mono fun t ht ↦ by field_simp [(hg_pos t (by linarith)).ne']
  rw [tendsto_congr' hcongr]
  refine ⟨fun hinv ↦ tendsto_atTop_atTop.mpr fun B ↦ ?_, fun htop ↦ ?_⟩
  · set M : ℝ := max B 1
    have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
    have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (2 : ℝ)).and
      (hinv.eventually (gt_mem_nhds (inv_pos.mpr hsqrtM_pos))))
    refine ⟨t₀, fun t ht ↦ ?_⟩
    obtain ⟨ht2, hlt_inv⟩ := ht₀ t ht
    have hΛ_pos : 0 < kreissLambda g t := kreissLambda_pos hg_pos hg_mono ht2
    have hsqrt_lt := (inv_lt_inv₀ (Real.sqrt_pos.mpr hΛ_pos) hsqrtM_pos).mp hlt_inv
    calc B ≤ (Real.sqrt M) ^ 2 := (le_max_left B 1).trans_eq (Real.sq_sqrt hM_pos.le).symm
      _ ≤ kreissLambda g t :=
        (pow_le_pow_left₀ hsqrtM_pos.le hsqrt_lt.le 2).trans_eq (Real.sq_sqrt hΛ_pos.le)
  · refine tendsto_inv_atTop_zero.comp (tendsto_atTop_atTop.mpr fun B ↦ ?_)
    obtain ⟨t₀, ht₀⟩ := tendsto_atTop_atTop.mp htop ((max B 0) ^ 2)
    exact ⟨t₀, fun t ht ↦ (le_max_left B 0).trans
      ((Real.sqrt_sq (le_max_right B 0)).symm.trans_le (Real.sqrt_le_sqrt (ht₀ t ht)))⟩

/-- When `kreissLambda g` tends to infinity, `g t / Real.sqrt (kreissLambda g t) = o(g t)`. -/
theorem isLittleO_div_sqrt_kreissLambda_self_of_tendsto_atTop {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (htop : Tendsto (kreissLambda g) atTop atTop) :
    (fun t : ℝ ↦ g t / Real.sqrt (kreissLambda g t)) =o[atTop] g :=
  (isLittleO_div_sqrt_kreissLambda_self_iff_tendsto_atTop hg_pos hg_mono).mpr htop

/-- Equivalence between `(fun t ↦ g t / Real.sqrt (kreissLambda g t)) =o[atTop] g` and
non-integrability of `s ↦ s / (g s) ^ 2` on `(2, ∞)`. -/
theorem isLittleO_div_sqrt_kreissLambda_self_iff_not_integrableOn {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    ((fun t : ℝ ↦ g t / Real.sqrt (kreissLambda g t)) =o[atTop] g) ↔
      ¬ IntegrableOn (fun s : ℝ ↦ s / (g s) ^ 2) (Set.Ioi 2) :=
  (isLittleO_div_sqrt_kreissLambda_self_iff_tendsto_atTop hg_pos hg_mono).trans
    (tendsto_kreissLambda_atTop_iff_not_integrableOn hg_pos hg_mono)

/-- When `s ↦ s / (g s) ^ 2` is not integrable on `(2, ∞)`,
`g t / Real.sqrt (kreissLambda g t) = o(g t)`. -/
theorem isLittleO_div_sqrt_kreissLambda_self_of_not_integrableOn {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hnot : ¬ IntegrableOn (fun s : ℝ ↦ s / (g s) ^ 2) (Set.Ioi 2)) :
    (fun t : ℝ ↦ g t / Real.sqrt (kreissLambda g t)) =o[atTop] g :=
  (isLittleO_div_sqrt_kreissLambda_self_iff_not_integrableOn hg_pos hg_mono).mpr hnot

/-- When `t ↦ g t / t` is non-decreasing on `(0, ∞)`,
`(fun t ↦ g t / Real.sqrt (kreissLambda g t)) =O[atTop]
  (fun t ↦ g t * ((g t / t) / Real.sqrt (Real.log t)))`. -/
theorem isBigO_div_sqrt_kreissLambda_mul_div_sqrt_log {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hh_mono : MonotoneOn (fun t : ℝ ↦ g t / t) (Set.Ioi 0)) :
    (fun t : ℝ ↦ g t / Real.sqrt (kreissLambda g t)) =O[atTop]
      (fun t : ℝ ↦ g t * ((g t / t) / Real.sqrt (Real.log t))) := by
  refine IsBigO.of_bound (Real.sqrt 2) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with t ht
  have ht_pos : 0 < t := by linarith
  have hgt_pos : 0 < g t := hg_pos t ht_pos
  have hht_pos : 0 < g t / t := div_pos hgt_pos ht_pos
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hinv_int : IntervalIntegrable (fun s : ℝ ↦ ((g t / t) ^ 2)⁻¹ * s⁻¹) volume 2 t := by
    refine ((ContinuousOn.inv₀ continuous_id'.continuousOn fun s hs ↦ ?_).const_mul _
      ).intervalIntegrable
    rw [uIcc_of_le (by linarith : (2 : ℝ) ≤ t)] at hs; linarith [hs.1]
  have hΛ_low1 : ((g t / t) ^ 2)⁻¹ * Real.log (t / 2) ≤ kreissLambda g t := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : (2 : ℝ) ≤ t) hinv_int
      (intervalIntegrable_kreissIntegrand hg_pos hg_mono (by norm_num) (by linarith)) fun s hs ↦ by
        have hs_pos : 0 < s := by linarith [hs.1]
        have hgs_pos : 0 < g s := hg_pos s hs_pos
        have hsq_le : (g s) ^ 2 ≤ s ^ 2 * (g t / t) ^ 2 :=
          (pow_le_pow_left₀ hgs_pos.le ((div_le_iff₀' hs_pos).mp (hh_mono hs_pos ht_pos hs.2))
            2).trans_eq (mul_pow _ _ 2)
        calc ((g t / t) ^ 2)⁻¹ * s⁻¹ = s / (s ^ 2 * (g t / t) ^ 2) := by
              field_simp [hs_pos.ne', hht_pos.ne']
          _ ≤ s / (g s) ^ 2 := div_le_div_of_nonneg_left hs_pos.le (pow_pos hgs_pos 2) hsq_le
    rwa [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) ht_pos] at hmono
  have hlog_half : (1 / 2 : ℝ) * Real.log t ≤ Real.log (t / 2) := by
    have hlog_le := Real.log_le_log ht_pos (by nlinarith : t ≤ (t / 2) ^ 2)
    rw [Real.log_pow, Nat.cast_ofNat] at hlog_le; linarith
  have hΛ_low2 : Real.log t / (2 * (g t / t) ^ 2) ≤ kreissLambda g t :=
    (show Real.log t / (2 * (g t / t) ^ 2) = ((g t / t) ^ 2)⁻¹ * ((1 / 2 : ℝ) * Real.log t)
      by ring).trans_le ((mul_le_mul_of_nonneg_left hlog_half (by positivity)).trans hΛ_low1)
  have hsqrt_low : Real.sqrt (Real.log t) / (Real.sqrt 2 * (g t / t)) ≤
      Real.sqrt (kreissLambda g t) := by
    have hrew : Real.sqrt (Real.log t / (2 * (g t / t) ^ 2)) =
        Real.sqrt (Real.log t) / (Real.sqrt 2 * (g t / t)) := by
      rw [Real.sqrt_div hlogt_pos.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hht_pos.le]
    exact hrew ▸ Real.sqrt_le_sqrt hΛ_low2
  have hΛt_pos : 0 < kreissLambda g t := kreissLambda_pos hg_pos hg_mono (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_left hgt_pos.le (by positivity) hsqrt_low).trans_eq
    (by field_simp [hlogt_pos.ne'])

/-- Asymptotic monotonicity of the unified Kreiss growth rate: if `g₁` and `g₂` are positive and
non-decreasing on `(0, ∞)` and `g₁ =O[atTop] g₂`, then
`(fun t ↦ g₁ t / Real.sqrt (kreissLambda g₁ t)) =O[atTop]
  (fun t ↦ g₂ t / Real.sqrt (kreissLambda g₂ t))`. -/
theorem isBigO_div_sqrt_kreissLambda_of_isBigO {g₁ g₂ : ℝ → ℝ}
    (hg₁_pos : ∀ s : ℝ, 0 < s → 0 < g₁ s) (hg₁_mono : MonotoneOn g₁ (Set.Ioi 0))
    (hg₂_pos : ∀ s : ℝ, 0 < s → 0 < g₂ s) (hg₂_mono : MonotoneOn g₂ (Set.Ioi 0))
    (hO : g₁ =O[atTop] g₂) :
    (fun t : ℝ ↦ g₁ t / Real.sqrt (kreissLambda g₁ t)) =O[atTop]
      (fun t : ℝ ↦ g₂ t / Real.sqrt (kreissLambda g₂ t)) := by
  by_cases htop : Tendsto (kreissLambda g₂) atTop atTop
  · obtain ⟨c, hc_pos, hc⟩ := hO.exists_pos
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hc.bound
    set T : ℝ := max T₀ 2
    have hT2 : 2 ≤ T := le_max_right T₀ 2
    have hT_pos : 0 < T := by linarith
    have hle_T : ∀ s : ℝ, T ≤ s → g₁ s ≤ c * g₂ s := fun s hs ↦ by
      have hbd := hT₀ s ((le_max_left T₀ 2).trans hs)
      rwa [Real.norm_of_nonneg (hg₁_pos s (hT_pos.trans_le hs)).le,
        Real.norm_of_nonneg (hg₂_pos s (hT_pos.trans_le hs)).le] at hbd
    refine IsBigO.of_bound (Real.sqrt 2 * c ^ 2) ?_
    filter_upwards [eventually_gt_atTop T,
      htop.eventually_ge_atTop (2 * kreissLambda g₂ T)] with t htT htΛ
    have ht2 : 2 < t := hT2.trans_lt htT
    have hg₁t_pos : 0 < g₁ t := hg₁_pos t (zero_lt_two.trans ht2)
    have hg₂t_pos : 0 < g₂ t := hg₂_pos t (zero_lt_two.trans ht2)
    have hΛ₁t_pos : 0 < kreissLambda g₁ t := kreissLambda_pos hg₁_pos hg₁_mono ht2
    have hΛ₂t_pos : 0 < kreissLambda g₂ t := kreissLambda_pos hg₂_pos hg₂_mono ht2
    have hsplit₁ := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_kreissIntegrand hg₁_pos hg₁_mono (by norm_num) hT2)
      (intervalIntegrable_kreissIntegrand hg₁_pos hg₁_mono hT_pos htT.le)).symm
    have hsplit₂ := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_kreissIntegrand hg₂_pos hg₂_mono (by norm_num) hT2)
      (intervalIntegrable_kreissIntegrand hg₂_pos hg₂_mono hT_pos htT.le)).symm
    have h2T_nn : 0 ≤ ∫ s in (2 : ℝ)..T, s / (g₁ s) ^ 2 :=
      intervalIntegral.integral_nonneg hT2 fun s hs ↦ div_nonneg (by linarith [hs.1]) (sq_nonneg _)
    have hTt_mono : (c ^ 2)⁻¹ * ∫ s in T..t, s / (g₂ s) ^ 2 ≤ ∫ s in T..t, s / (g₁ s) ^ 2 := by
      have hint := intervalIntegral.integral_mono_on htT.le
        ((intervalIntegrable_kreissIntegrand hg₂_pos hg₂_mono hT_pos htT.le).const_mul (c ^ 2)⁻¹)
        (intervalIntegrable_kreissIntegrand hg₁_pos hg₁_mono hT_pos htT.le) fun s hs ↦ by
          have hs_pos : 0 < s := hT_pos.trans_le hs.1
          have hg₁s_pos : 0 < g₁ s := hg₁_pos s hs_pos
          have hsq : (g₁ s) ^ 2 ≤ c ^ 2 * (g₂ s) ^ 2 :=
            (pow_le_pow_left₀ hg₁s_pos.le (hle_T s hs.1) 2).trans_eq (mul_pow _ _ 2)
          exact (show (c ^ 2)⁻¹ * (s / (g₂ s) ^ 2) = s / (c ^ 2 * (g₂ s) ^ 2) by ring).trans_le
            (div_le_div_of_nonneg_left hs_pos.le (pow_pos hg₁s_pos 2) hsq)
      rwa [intervalIntegral.integral_const_mul] at hint
    have hΛ₁_ge : (2 * c ^ 2)⁻¹ * kreissLambda g₂ t ≤ kreissLambda g₁ t := by
      have hdiff : (1 / 2 : ℝ) * kreissLambda g₂ t ≤ ∫ s in T..t, s / (g₂ s) ^ 2 := by
        simp only [kreissLambda_apply] at htΛ ⊢; linarith [hsplit₂]
      have hmul := (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ (c ^ 2)⁻¹)).trans hTt_mono
      rw [show (c ^ 2)⁻¹ * ((1 / 2 : ℝ) * kreissLambda g₂ t) =
        (2 * c ^ 2)⁻¹ * kreissLambda g₂ t by ring] at hmul
      simp only [kreissLambda_apply] at hmul ⊢; linarith [hsplit₁, h2T_nn]
    have hsqrt_ge : (Real.sqrt 2 * c)⁻¹ * Real.sqrt (kreissLambda g₂ t) ≤
        Real.sqrt (kreissLambda g₁ t) := by
      have hrew : Real.sqrt ((2 * c ^ 2)⁻¹ * kreissLambda g₂ t) =
          (Real.sqrt 2 * c)⁻¹ * Real.sqrt (kreissLambda g₂ t) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq hc_pos.le]
      exact hrew ▸ Real.sqrt_le_sqrt hΛ₁_ge
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact ((div_le_div_of_nonneg_right (hle_T t htT.le) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge)).trans_eq
      (by have hne := (Real.sqrt_pos.mpr hΛ₂t_pos).ne'; field_simp [hc_pos.ne', hne])
  · rw [tendsto_atTop_atTop] at htop; push Not at htop
    obtain ⟨b, hb⟩ := htop
    set B : ℝ := max b 1
    have hB_pos : 0 < B := lt_max_of_lt_right zero_lt_one
    have hg₂_O : g₂ =O[atTop] (fun t : ℝ ↦ g₂ t / Real.sqrt (kreissLambda g₂ t)) := by
      refine IsBigO.of_bound (Real.sqrt B) ?_
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
      obtain ⟨a, hta, ha_lt⟩ := hb t
      have hΛ₂_le : kreissLambda g₂ t ≤ B :=
        (kreissLambda_monotoneOn hg₂_pos hg₂_mono (Set.mem_Ici.mpr (by linarith))
          (Set.mem_Ici.mpr (by linarith)) hta).trans (ha_lt.le.trans (le_max_left b 1))
      have hg₂t_pos : 0 < g₂ t := hg₂_pos t (by linarith)
      have hΛ₂t_pos : 0 < kreissLambda g₂ t := kreissLambda_pos hg₂_pos hg₂_mono (by linarith)
      have hne : Real.sqrt (kreissLambda g₂ t) ≠ 0 := (Real.sqrt_pos.mpr hΛ₂t_pos).ne'
      rw [Real.norm_of_nonneg hg₂t_pos.le, Real.norm_of_nonneg (by positivity)]
      exact (show g₂ t = Real.sqrt (kreissLambda g₂ t) * (g₂ t / Real.sqrt (kreissLambda g₂ t)) by
        field_simp [hne]).trans_le
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hΛ₂_le) (by positivity))
    exact (isBigO_div_sqrt_kreissLambda_self hg₁_pos hg₁_mono).trans (hO.trans hg₂_O)

private lemma eventually_mul_div_sqrt_log_pos {g : ℝ → ℝ}
    (hg_pos : ∀ᶠ t : ℝ in atTop, 0 < g t) :
    ∀ᶠ t : ℝ in atTop,
      1 < t ∧ 0 < g t ∧ 0 < Real.log t ∧
        0 < g t * ((g t / t) / Real.sqrt (Real.log t)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), hg_pos] with t ht hgt
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hlog : 0 < Real.log t := Real.log_pos ht
  exact ⟨ht, hgt, hlog, by positivity⟩

/-- Characterization of when the logarithmic-gain Kreiss bound
`fun t ↦ g t * ((g t / t) / Real.sqrt (Real.log t))` strictly improves `g`: for eventually positive
`g`, this holds if and only if `g =o[atTop] (fun t ↦ t * Real.sqrt (Real.log t))`. -/
theorem isLittleO_mul_div_sqrt_log_self_iff {g : ℝ → ℝ}
    (hg_pos : ∀ᶠ t : ℝ in atTop, 0 < g t) :
    ((fun t : ℝ ↦ g t * ((g t / t) / Real.sqrt (Real.log t))) =o[atTop] g) ↔
      g =o[atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t)) := by
  have hev := eventually_mul_div_sqrt_log_pos hg_pos
  rw [isLittleO_iff_tendsto' (hg_pos.mono fun _ ht h0 ↦ absurd h0 ht.ne'),
    isLittleO_iff_tendsto' (hev.mono fun t ⟨ht, _, hlog, _⟩ h0 ↦
      absurd h0 (by have : 0 < t := zero_lt_one.trans ht; positivity))]
  refine tendsto_congr' (hev.mono fun t ⟨ht, hgt, hlog, _⟩ ↦ ?_)
  field_simp [hgt.ne', (zero_lt_one.trans ht).ne', (Real.sqrt_pos.mpr hlog).ne']

/-- Characterization of when the classical generalized Kreiss bound `g` is strictly sharper than the
logarithmic-gain Kreiss bound `fun t ↦ g t * ((g t / t) / Real.sqrt (Real.log t))`: for eventually
positive `g`, this holds if and only if `(fun t ↦ t * Real.sqrt (Real.log t)) =o[atTop] g`. -/
theorem isLittleO_self_mul_div_sqrt_log_iff {g : ℝ → ℝ}
    (hg_pos : ∀ᶠ t : ℝ in atTop, 0 < g t) :
    (g =o[atTop] (fun t : ℝ ↦ g t * ((g t / t) / Real.sqrt (Real.log t)))) ↔
      (fun t : ℝ ↦ t * Real.sqrt (Real.log t)) =o[atTop] g := by
  have hev := eventually_mul_div_sqrt_log_pos hg_pos
  rw [isLittleO_iff_tendsto' (hev.mono fun _ ⟨_, _, _, h⟩ h0 ↦ absurd h0 h.ne'),
    isLittleO_iff_tendsto' (hg_pos.mono fun _ ht h0 ↦ absurd h0 ht.ne')]
  refine tendsto_congr' (hev.mono fun t ⟨ht, hgt, hlog, _⟩ ↦ ?_)
  field_simp [hgt.ne', (zero_lt_one.trans ht).ne', (Real.sqrt_pos.mpr hlog).ne']

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Classical generalized Kreiss growth bound `(fun t ↦ ‖S.realOperator t‖) =O[atTop] g`,
recovered directly from the unified `kreissLambda` bound. -/
theorem isBigO_norm_realOperator_kreiss (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] g :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda S hS hK).trans
    (isBigO_div_sqrt_kreissLambda_self hK.g_pos hK.g_monotoneOn)

/-- Strictly improved growth rate `(fun t ↦ ‖S.realOperator t‖) =o[atTop] g` whenever
`Tendsto (kreissLambda g) atTop atTop`. -/
theorem isLittleO_norm_realOperator_kreiss_of_tendsto_atTop (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (htop : Tendsto (kreissLambda g) atTop atTop) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop] g :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda S hS hK).trans_isLittleO
    (isLittleO_div_sqrt_kreissLambda_self_of_tendsto_atTop hK.g_pos hK.g_monotoneOn htop)

/-- Strictly improved growth rate `(fun t ↦ ‖S.realOperator t‖) =o[atTop] g` whenever
`s ↦ s / (g s) ^ 2` is not integrable on `(2, ∞)`. -/
theorem isLittleO_norm_realOperator_kreiss_of_not_integrableOn (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hnot : ¬ IntegrableOn (fun s : ℝ ↦ s / (g s) ^ 2) (Set.Ioi 2)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =o[atTop] g :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda S hS hK).trans_isLittleO
    (isLittleO_div_sqrt_kreissLambda_self_of_not_integrableOn hK.g_pos hK.g_monotoneOn hnot)

/-- Logarithmic-gain growth bound
`(fun t ↦ ‖S.realOperator t‖) =O[atTop] (fun t ↦ g t * ((g t / t) / Real.sqrt (Real.log t)))`
under monotonicity of `t ↦ g t / t` on `(0, ∞)`, recovered from the unified `kreissLambda` bound. -/
theorem isBigO_norm_realOperator_mul_div_sqrt_log (S : StronglyContinuousSemigroup H)
    (hS : S.IsComplexLinear) {g : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hh_mono : MonotoneOn (fun t : ℝ ↦ g t / t) (Set.Ioi 0)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ g t * ((g t / t) / Real.sqrt (Real.log t))) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda S hS hK).trans
    (isBigO_div_sqrt_kreissLambda_mul_div_sqrt_log hK.g_pos hK.g_monotoneOn hh_mono)

/-- Standard Kreiss growth rate `(fun t ↦ ‖S.realOperator t‖) =O[atTop] (fun t ↦ t / √(log t))`
on complex Hilbert spaces under `HasStandardKreissBound (S.complexGenerator hS) C`. -/
theorem isBigO_norm_realOperator_div_sqrt_log_of_hasStandardKreissBound
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {C : ℝ}
    (hC : HasStandardKreissBound (S.complexGenerator hS) C) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ t / Real.sqrt (Real.log t)) := by
  have hh_mono : MonotoneOn (fun t : ℝ ↦ (C * t) / t) (Set.Ioi 0) := fun a ha b hb _ ↦ by
    dsimp only; rw [mul_div_cancel_right₀ C ha.ne', mul_div_cancel_right₀ C hb.ne']
  have h1 := isBigO_norm_realOperator_mul_div_sqrt_log S hS hC.hasGeneralizedKreissBound hh_mono
  refine h1.trans (IsBigO.of_bound (C ^ 2) ?_)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hC_pos : 0 < C := zero_lt_one.trans_le hC.one_le
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hrew : C * t * ((C * t / t) / Real.sqrt (Real.log t)) =
      C ^ 2 * (t / Real.sqrt (Real.log t)) := by rw [mul_div_cancel_right₀ C ht_pos.ne']; ring
  rw [hrew, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- Standard Kreiss growth rate `(fun t ↦ ‖S.realOperator t‖) =O[atTop] (fun t ↦ t / √(log t))`
on complex Hilbert spaces under `HasStandardKreissCondition (S.complexGenerator hS)`. -/
theorem isBigO_norm_realOperator_div_sqrt_log_of_hasStandardKreissCondition
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    (h : HasStandardKreissCondition (S.complexGenerator hS)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t / Real.sqrt (Real.log t)) :=
  let ⟨_, hC⟩ := h; isBigO_norm_realOperator_div_sqrt_log_of_hasStandardKreissBound S hS hC

/-- Transfer of the unified Kreiss growth bound along asymptotic dominance: if
`HasGeneralizedKreissBound (S.complexGenerator hS) g` and `g =O[atTop] G` for a positive
non-decreasing profile `G` on `(0, ∞)`, then
`(fun t ↦ ‖S.realOperator t‖) =O[atTop] (fun t ↦ G t / Real.sqrt (kreissLambda G t))`. -/
theorem isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {g G : ℝ → ℝ}
    (hK : HasGeneralizedKreissBound (S.complexGenerator hS) g)
    (hG_pos : ∀ s : ℝ, 0 < s → 0 < G s) (hG_mono : MonotoneOn G (Set.Ioi 0))
    (hO : g =O[atTop] G) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ G t / Real.sqrt (kreissLambda G t)) :=
  (isBigO_norm_realOperator_div_sqrt_kreissLambda S hS hK).trans
    (isBigO_div_sqrt_kreissLambda_of_isBigO hK.g_pos hK.g_monotoneOn hG_pos hG_mono hO)

/-- Unified Kreiss growth bound from a strip resolvent estimate: if `0 < s₀`,
`S.growthBound < (s₀ : EReal)`, and `S.complexGenerator hS` satisfies the generalized Kreiss
resolvent bound with profile `g` on `{z : ℂ | 0 < z.re ∧ z.re < s₀}`, then
`(fun t ↦ ‖S.realOperator t‖) =O[atTop] (fun t ↦ g t / Real.sqrt (kreissLambda g t))`. -/
theorem isBigO_norm_realOperator_div_sqrt_kreissLambda_of_re_lt
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {s₀ : ℝ}
    (hs₀_pos : 0 < s₀) (hs₀_gt : S.growthBound < (s₀ : EReal)) {g : ℝ → ℝ}
    (hg_pos : ∀ s : ℝ, 0 < s → 0 < g s) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hmem : {z : ℂ | 0 < z.re ∧ z.re < s₀} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, 0 < z.re → z.re < s₀ →
      ‖(S.complexGenerator hS).resolvent z‖ ≤ g (1 / z.re)) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
      (fun t : ℝ ↦ g t / Real.sqrt (kreissLambda g t)) := by
  obtain ⟨C₀, _, hK⟩ :=
    exists_hasGeneralizedKreissBound_of_re_lt S hS hs₀_pos hs₀_gt hg_pos hg_mono hmem hbound
  have hg1_pos : 0 < g 1 := hg_pos 1 zero_lt_one
  have hO : (fun t : ℝ ↦ max (g t) C₀) =O[atTop] g := by
    refine IsBigO.of_bound (max 1 (C₀ / g 1)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hgt_pos : 0 < g t := hg_pos t ht_pos
    have hC₀_le : C₀ ≤ max 1 (C₀ / g 1) * g t :=
      (show C₀ = (C₀ / g 1) * g 1 by field_simp [hg1_pos.ne']).trans_le
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) hg1_pos.le).trans
          (mul_le_mul_of_nonneg_left (hg_mono zero_lt_one ht_pos ht)
            (zero_le_one.trans (le_max_left _ _))))
    rw [Real.norm_of_nonneg (le_max_of_le_left hgt_pos.le), Real.norm_of_nonneg hgt_pos.le]
    exact max_le (le_mul_of_one_le_left hgt_pos.le (le_max_left _ _)) hC₀_le
  exact isBigO_norm_realOperator_div_sqrt_kreissLambda_of_isBigO S hS hK hg_pos hg_mono hO

end UnifiedCorollaries

end Papers.arxiv_2608_16217

end
