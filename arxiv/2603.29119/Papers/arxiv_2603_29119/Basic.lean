module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Peter Quawas, Miroslav Krstic,
   Yuanyuan Shi, "Sampling-Horizon Neural Operator Predictors for Nonlinear Control under
   Delayed Inputs", arXiv:2603.29119 (v1), https://arxiv.org/abs/2603.29119. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Foundations for Sampling-Horizon Neural Operator Predictor Feedback

Foundational definitions, comparison-function algebra, interval supremum norms, system
regularity and stability predicates, and global Carathéodory well-posedness for
`arXiv:2603.29119v1` (*"Sampling-Horizon Neural Operator Predictors for Nonlinear Control under
Delayed Inputs"*, Luke Bhan, Peter Quawas, Miroslav Krstic, Yuanyuan Shi, 2026).

## Main declarations

- **Class $\mathcal{K}_\infty$ inverse and comparison-function algebra**:
  `Papers.arxiv_2603_29119.exists_nonneg_apply_eq_of_isClassKInf`,
  `Papers.arxiv_2603_29119.classKInfInv`, `Papers.arxiv_2603_29119.classKInfInv_def`,
  `Papers.arxiv_2603_29119.classKInfInv_nonneg`, `Papers.arxiv_2603_29119.apply_classKInfInv`,
  `Papers.arxiv_2603_29119.classKInfInv_apply`, `Papers.arxiv_2603_29119.classKInfInv_zero`,
  `Papers.arxiv_2603_29119.classKInfInv_pos`,
  `Papers.arxiv_2603_29119.strictMonoOn_classKInfInv`,
  `Papers.arxiv_2603_29119.continuousOn_classKInfInv`,
  `Papers.arxiv_2603_29119.isClassKInf_classKInfInv`,
  `Papers.arxiv_2603_29119.isClassK_le_add_two_mul`,
  `Papers.arxiv_2603_29119.isClassKInf_le_add_two_mul`,
  `Papers.arxiv_2603_29119.isClassKInf_of_isClassK_add_isClassKInf`,
  `Papers.arxiv_2603_29119.isClassKInf_of_isClassK_add_linear`,
  `Papers.arxiv_2603_29119.isClassKL_add`,
  `Papers.arxiv_2603_29119.isClassKL_comp_right_linear`,
  `Papers.arxiv_2603_29119.isClassKL_comp_exp_decay`,
  `Papers.arxiv_2603_29119.isClassKL_iter_half`.
- **Interval supremum norm**:
  `Papers.arxiv_2603_29119.supNormOn`, `Papers.arxiv_2603_29119.supNormOn_def`,
  `Papers.arxiv_2603_29119.bddAbove_norm_image_Icc_of_continuousOn`,
  `Papers.arxiv_2603_29119.bddAbove_norm_image_Icc_of_le`,
  `Papers.arxiv_2603_29119.supNormOn_nonneg`, `Papers.arxiv_2603_29119.norm_le_supNormOn`,
  `Papers.arxiv_2603_29119.supNormOn_le`, `Papers.arxiv_2603_29119.supNormOn_le_iff`,
  `Papers.arxiv_2603_29119.supNormOn_mono_interval`, `Papers.arxiv_2603_29119.supNormOn_sub_le`.
- **System dynamics and Assumptions 1–4**:
  `Papers.arxiv_2603_29119.IsLipschitzOnProd`, `Papers.arxiv_2603_29119.LocallyLipschitzProd`,
  `Papers.arxiv_2603_29119.IsStronglyForwardComplete`, `Papers.arxiv_2603_29119.IsGASFeedback`,
  `Papers.arxiv_2603_29119.IsISSClosedLoop`, `Papers.arxiv_2603_29119.IsISSLyapunov`,
  `Papers.arxiv_2603_29119.isLipschitzOnProd_of_locallyLipschitzProd_closedBall`,
  `Papers.arxiv_2603_29119.lipschitzOn_of_contDiff_closedBall`,
  `Papers.arxiv_2603_29119.exists_norm_le_classKInf_of_contDiff`,
  `Papers.arxiv_2603_29119.integrableOn_closedLoop_of_locallyLipschitzProd`.
- **Global Carathéodory well-posedness and reachable-ball bounds**:
  `Papers.arxiv_2603_29119.forwardBound`, `Papers.arxiv_2603_29119.forwardBound_def`,
  `Papers.arxiv_2603_29119.forwardBound_nonneg`, `Papers.arxiv_2603_29119.forwardBound_mono`,
  `Papers.arxiv_2603_29119.norm_le_forwardBound_of_eq_add_intervalIntegral`,
  `Papers.arxiv_2603_29119.eqOn_of_eq_add_intervalIntegral_locallyLipschitz`,
  `Papers.arxiv_2603_29119.existsUnique_forwardCaratheodorySol`,
  `Papers.arxiv_2603_29119.contDiffOn_one_of_eq_add_intervalIntegral`.

## Source correspondence

- `main.tex`, Section 2 (Problem Formulation and Control Design):
  - Notation (`\|v\|_{L^\infty}`): `supNormOn` and its guarded API.
  - Assumption 1 (`assumption:lipschitz-dynamics`): `IsLipschitzOnProd`, `LocallyLipschitzProd`.
  - Assumption 2 (`assumption:forward-complete`): `IsStronglyForwardComplete`, `forwardBound`,
    `existsUnique_forwardCaratheodorySol`.
  - Assumption 3 (`assumption:gas`): `IsGASFeedback`, `lipschitzOn_of_contDiff_closedBall`,
    `exists_norm_le_classKInf_of_contDiff`.
  - Assumption 4 (`assumption:iss`): `IsISSClosedLoop`, `IsISSLyapunov`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2603_29119

/-! ### 1. Class $\mathcal{K}_\infty$ Inverse and Comparison Function Algebra -/

section ComparisonAlgebra

/-- Surjectivity of a class-$\mathcal{K}_\infty$ function onto `[0, ∞)` via the intermediate
value theorem. -/
theorem exists_nonneg_apply_eq_of_isClassKInf {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ)
    {y : ℝ} (hy : 0 ≤ y) : ∃ x ≥ 0, γ x = y := by
  obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hγ.tendsto_atTop y
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (le_max_right B 0)
    (hγ.isClassK.continuousOn.mono Set.Icc_subset_Ici_self)
    ⟨by rwa [hγ.isClassK.map_zero], hB (max B 0) (le_max_left B 0)⟩
  exact ⟨x, hx.1, hxy⟩

/-- Right-and-left inverse on `[0, ∞)` of a class-$\mathcal{K}_\infty$ function `γ`, extended by
`0` for `y < 0`. -/
@[expose] noncomputable def classKInfInv (γ : ℝ → ℝ) (hγ : ODE.IsClassKInf γ) (y : ℝ) : ℝ :=
  if hy : 0 ≤ y then Classical.choose (exists_nonneg_apply_eq_of_isClassKInf hγ hy) else 0

/-- Defining formula for `classKInfInv`. -/
theorem classKInfInv_def (γ : ℝ → ℝ) (hγ : ODE.IsClassKInf γ) (y : ℝ) :
    classKInfInv γ hγ y =
      if hy : 0 ≤ y then Classical.choose (exists_nonneg_apply_eq_of_isClassKInf hγ hy) else 0 :=
  rfl

/-- `classKInfInv γ hγ` is everywhere nonnegative. -/
theorem classKInfInv_nonneg {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ) (y : ℝ) :
    0 ≤ classKInfInv γ hγ y := by
  rw [classKInfInv_def]
  split_ifs with hy
  · exact (Classical.choose_spec (exists_nonneg_apply_eq_of_isClassKInf hγ hy)).1
  · exact le_rfl

/-- Right-inverse identity `γ (classKInfInv γ hγ y) = y` for `0 ≤ y`. -/
theorem apply_classKInfInv {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ) {y : ℝ} (hy : 0 ≤ y) :
    γ (classKInfInv γ hγ y) = y := by
  rw [classKInfInv_def]; split_ifs
  exact (Classical.choose_spec (exists_nonneg_apply_eq_of_isClassKInf hγ hy)).2

/-- Left-inverse identity `classKInfInv γ hγ (γ x) = x` for `0 ≤ x`. -/
@[simp]
theorem classKInfInv_apply {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ) {x : ℝ} (hx : 0 ≤ x) :
    classKInfInv γ hγ (γ x) = x :=
  hγ.isClassK.strictMonoOn.injOn (classKInfInv_nonneg hγ (γ x)) hx
    (apply_classKInfInv hγ (hγ.isClassK.nonneg hx))

/-- `classKInfInv γ hγ 0 = 0`. -/
@[simp]
theorem classKInfInv_zero {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ) : classKInfInv γ hγ 0 = 0 := by
  simpa only [hγ.isClassK.map_zero] using classKInfInv_apply hγ le_rfl

/-- `classKInfInv γ hγ` maps `(0, ∞)` into `(0, ∞)`. -/
theorem classKInfInv_pos {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ) {y : ℝ} (hy : 0 < y) :
    0 < classKInfInv γ hγ y := by
  by_contra hle
  have h0 : classKInfInv γ hγ y = 0 := le_antisymm (not_lt.mp hle) (classKInfInv_nonneg hγ y)
  have heq : γ (classKInfInv γ hγ y) = y := apply_classKInfInv hγ hy.le
  rw [h0, hγ.isClassK.map_zero] at heq; linarith

/-- `classKInfInv γ hγ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_classKInfInv {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ) :
    StrictMonoOn (classKInfInv γ hγ) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1 := apply_classKInfInv hγ hy₁
  have h2 := apply_classKInfInv hγ hy₂
  exact hγ.isClassK.lt_of_apply_lt (classKInfInv_nonneg hγ y₁) (classKInfInv_nonneg hγ y₂)
    (by linarith)

/-- `classKInfInv γ hγ` is continuous on `[0, ∞)`. -/
theorem continuousOn_classKInfInv {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ) :
    ContinuousOn (classKInfInv γ hγ) (Set.Ici 0) := by
  refine (MonotoneOn.continuousOn_iff_isDarbouxOn (convex_Ici 0)
    (strictMonoOn_classKInfInv hγ).monotoneOn).mpr fun a ha b hb hab z hz ↦ ?_
  rw [Set.uIcc_of_le ((strictMonoOn_classKInfInv hγ).monotoneOn ha hb hab)] at hz
  have hz0 : 0 ≤ z := (classKInfInv_nonneg hγ a).trans hz.1
  refine ⟨γ z, ⟨?_, ?_⟩, classKInfInv_apply hγ hz0⟩
  · rw [← apply_classKInfInv hγ ha]
    exact hγ.isClassK.monotoneOn (classKInfInv_nonneg hγ a) hz0 hz.1
  · rw [← apply_classKInfInv hγ hb]
    exact hγ.isClassK.monotoneOn hz0 (classKInfInv_nonneg hγ b) hz.2

/-- The inverse `classKInfInv γ hγ` of a class-$\mathcal{K}_\infty$ function belongs to class
$\mathcal{K}_\infty$. -/
theorem isClassKInf_classKInfInv {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ) :
    ODE.IsClassKInf (classKInfInv γ hγ) := by
  refine ⟨⟨continuousOn_classKInfInv hγ, classKInfInv_zero hγ, strictMonoOn_classKInfInv hγ⟩, ?_⟩
  refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨γ (max b 0), fun y hy ↦ ?_⟩
  have hmax : 0 ≤ max b 0 := le_max_right b 0
  have hmono := (strictMonoOn_classKInfInv hγ).monotoneOn
    (hγ.isClassK.nonneg hmax) ((hγ.isClassK.nonneg hmax).trans hy) hy
  rw [classKInfInv_apply hγ hmax] at hmono
  exact (le_max_left b 0).trans hmono

/-- Weak triangle inequality `γ (a + b) ≤ γ (2 * a) + γ (2 * b)` for class-$\mathcal{K}$
functions on nonnegative arguments. -/
theorem isClassK_le_add_two_mul {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : γ (a + b) ≤ γ (2 * a) + γ (2 * b) := by
  rcases le_total a b with hab | hba
  · linarith [hγ.monotoneOn (add_nonneg ha hb) (mul_nonneg two_pos.le hb) (by linarith),
      hγ.nonneg (mul_nonneg two_pos.le ha)]
  · linarith [hγ.monotoneOn (add_nonneg ha hb) (mul_nonneg two_pos.le ha) (by linarith),
      hγ.nonneg (mul_nonneg two_pos.le hb)]

/-- Weak triangle inequality `γ (a + b) ≤ γ (2 * a) + γ (2 * b)` for
class-$\mathcal{K}_\infty$ functions on nonnegative arguments. -/
theorem isClassKInf_le_add_two_mul {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : γ (a + b) ≤ γ (2 * a) + γ (2 * b) :=
  isClassK_le_add_two_mul hγ.isClassK ha hb

/-- Pointwise sum of a class-$\mathcal{K}$ function and a class-$\mathcal{K}_\infty$ function
belongs to class $\mathcal{K}_\infty$. -/
theorem isClassKInf_of_isClassK_add_isClassKInf {γ₁ γ₂ : ℝ → ℝ}
    (h₁ : ODE.IsClassK γ₁) (h₂ : ODE.IsClassKInf γ₂) :
    ODE.IsClassKInf (fun r ↦ γ₁ r + γ₂ r) := by
  refine ⟨h₁.add h₂.isClassK, Filter.tendsto_atTop.mpr fun b ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), h₂.tendsto_atTop.eventually_ge_atTop b] with r hr h2
  linarith [h₁.nonneg hr]

/-- Adding a positive linear term `c * r` (`0 < c`) upgrades any class-$\mathcal{K}$ function to
class $\mathcal{K}_\infty$. -/
theorem isClassKInf_of_isClassK_add_linear {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {c : ℝ}
    (hc : 0 < c) : ODE.IsClassKInf (fun r ↦ γ r + c * r) :=
  isClassKInf_of_isClassK_add_isClassKInf hγ (ODE.isClassKInf_mul_left hc)

/-- Pointwise addition preserves class $\mathcal{KL}$. -/
theorem isClassKL_add {β₁ β₂ : ℝ → ℝ → ℝ} (h₁ : ODE.IsClassKL β₁) (h₂ : ODE.IsClassKL β₂) :
    ODE.IsClassKL (fun r t ↦ β₁ r t + β₂ r t) :=
  ⟨fun t ht ↦ (h₁.isClassK_left ht).add (h₂.isClassK_left ht),
    fun r hr ↦ ⟨fun _ ha _ hb hab ↦
      add_le_add (h₁.antitoneOn_right hr ha hb hab) (h₂.antitoneOn_right hr ha hb hab),
      by simpa only [add_zero] using (h₁.tendsto_right hr).add (h₂.tendsto_right hr)⟩⟩

/-- Positive linear time-rescaling `(r, t) ↦ β r (c * t)` (`0 < c`) preserves class
$\mathcal{KL}$. -/
theorem isClassKL_comp_right_linear {β : ℝ → ℝ → ℝ} (hβ : ODE.IsClassKL β) {c : ℝ}
    (hc : 0 < c) : ODE.IsClassKL (fun r t ↦ β r (c * t)) :=
  ⟨fun _ ht ↦ hβ.isClassK_left (mul_nonneg hc.le ht),
    fun _ hr ↦ ⟨fun _ ha _ hb hab ↦
      hβ.antitoneOn_right hr (mul_nonneg hc.le ha) (mul_nonneg hc.le hb)
        (mul_le_mul_of_nonneg_left hab hc.le),
      (hβ.tendsto_right hr).comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)⟩⟩

/-- Composition `(r, t) ↦ γ (a * r * Real.exp (-c * t))` with `γ` of class $\mathcal{K}$ and
`0 < a`, `0 < c` belongs to class $\mathcal{KL}$. -/
theorem isClassKL_comp_exp_decay {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) : ODE.IsClassKL (fun r t ↦ γ (a * r * Real.exp (-c * t))) :=
  ODE.IsClassKL.comp_outer hγ (ODE.isClassKL_mul_exp ha hc)

/-- Half-time iterated composition `(r, t) ↦ β (2 * β r (t / 2)) (t / 2)` preserves class
$\mathcal{KL}$. -/
theorem isClassKL_iter_half {β : ℝ → ℝ → ℝ} (hβ : ODE.IsClassKL β) :
    ODE.IsClassKL (fun r t ↦ β (2 * β r (t / 2)) (t / 2)) := by
  refine ⟨fun t ht ↦ ?_, fun r hr ↦ ⟨fun t₁ ht₁ t₂ ht₂ hle ↦ ?_, ?_⟩⟩
  · have ht2 : 0 ≤ t / 2 := div_nonneg ht two_pos.le
    exact (hβ.isClassK_left ht2).comp ((ODE.isClassK_mul_left two_pos).comp (hβ.isClassK_left ht2))
  · have ht₁' : 0 ≤ t₁ / 2 := div_nonneg ht₁ two_pos.le
    have ht₂' : 0 ≤ t₂ / 2 := div_nonneg ht₂ two_pos.le
    have h1 : β r (t₂ / 2) ≤ β r (t₁ / 2) := hβ.antitoneOn_right hr ht₁' ht₂' (by linarith)
    exact ((hβ.isClassK_left ht₂').monotoneOn (mul_nonneg two_pos.le (hβ.nonneg hr ht₂'))
      (mul_nonneg two_pos.le (hβ.nonneg hr ht₁')) (by linarith)).trans
      (hβ.antitoneOn_right (mul_nonneg two_pos.le (hβ.nonneg hr ht₁')) ht₁' ht₂' (by linarith))
  · have hlim0 : Tendsto (fun t : ℝ ↦ 2 * β r (t / 2)) atTop (𝓝[Ici 0] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun t : ℝ ↦ 2 * β r (t / 2)) atTop (𝓝 (2 * 0)) :=
          ((hβ.tendsto_right hr).comp
            (Filter.Tendsto.atTop_div_const two_pos tendsto_id)).const_mul 2
        rwa [mul_zero] at h0
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact mul_nonneg two_pos.le (hβ.nonneg hr (div_nonneg ht two_pos.le))
    have htop : Tendsto (fun t : ℝ ↦ β (2 * β r (t / 2)) 0) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hβ.map_zero_left le_rfl] using
        ((hβ.isClassK_left le_rfl).continuousOn 0 le_rfl).tendsto.comp hlim0
    refine squeeze_zero' ?_ ?_ htop
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hβ.nonneg (mul_nonneg two_pos.le (hβ.nonneg hr (div_nonneg ht two_pos.le)))
        (div_nonneg ht two_pos.le)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hβ.antitoneOn_right (mul_nonneg two_pos.le (hβ.nonneg hr (div_nonneg ht two_pos.le)))
        le_rfl (div_nonneg ht two_pos.le) (div_nonneg ht two_pos.le)

end ComparisonAlgebra

/-! ### 2. Interval Supremum Norm `supNormOn` -/

section SupNormOn

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise supremum norm `sup_{t ∈ [a, b]} ‖u t‖` on a compact interval `[a, b]`. -/
@[expose] noncomputable def supNormOn (u : ℝ → E) (a b : ℝ) : ℝ :=
  sSup ((fun t ↦ ‖u t‖) '' Set.Icc a b)

/-- Defining formula for `supNormOn`. -/
theorem supNormOn_def (u : ℝ → E) (a b : ℝ) :
    supNormOn u a b = sSup ((fun t ↦ ‖u t‖) '' Set.Icc a b) := rfl

/-- Boundedness above of the norm image `(fun t ↦ ‖u t‖) '' Set.Icc a b` for continuous `u`. -/
theorem bddAbove_norm_image_Icc_of_continuousOn {u : ℝ → E} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) : BddAbove ((fun t ↦ ‖u t‖) '' Set.Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hu.norm).bddAbove

/-- Boundedness above of `(fun t ↦ ‖u t‖) '' Set.Icc a b` from a pointwise upper bound. -/
theorem bddAbove_norm_image_Icc_of_le {u : ℝ → E} {a b M : ℝ}
    (hM : ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ M) : BddAbove ((fun t ↦ ‖u t‖) '' Set.Icc a b) :=
  ⟨M, Set.forall_mem_image.mpr hM⟩

/-- `supNormOn u a b` is always nonnegative. -/
theorem supNormOn_nonneg (u : ℝ → E) (a b : ℝ) : 0 ≤ supNormOn u a b :=
  Real.sSup_nonneg (Set.forall_mem_image.mpr fun t _ ↦ norm_nonneg (u t))

/-- Pointwise norm bound `‖u t‖ ≤ supNormOn u a b` on `[a, b]` under `BddAbove`. -/
theorem norm_le_supNormOn {u : ℝ → E} {a b t : ℝ}
    (hbdd : BddAbove ((fun s ↦ ‖u s‖) '' Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    ‖u t‖ ≤ supNormOn u a b :=
  le_csSup hbdd (Set.mem_image_of_mem _ ht)

/-- Upper bound `supNormOn u a b ≤ M` from a uniform pointwise bound on nonempty `[a, b]`. -/
theorem supNormOn_le {u : ℝ → E} {a b M : ℝ}
    (hab : a ≤ b) (hM : ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ M) : supNormOn u a b ≤ M :=
  csSup_le ((Set.nonempty_Icc.mpr hab).image _) (Set.forall_mem_image.mpr hM)

/-- Characterization `supNormOn u a b ≤ M ↔ ∀ t ∈ [a, b], ‖u t‖ ≤ M` on nonempty `[a, b]` under
`BddAbove`. -/
theorem supNormOn_le_iff {u : ℝ → E} {a b M : ℝ}
    (hab : a ≤ b) (hbdd : BddAbove ((fun s ↦ ‖u s‖) '' Set.Icc a b)) :
    supNormOn u a b ≤ M ↔ ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ M :=
  ⟨fun h _ ht ↦ (norm_le_supNormOn hbdd ht).trans h, supNormOn_le hab⟩

/-- Monotonicity of `supNormOn` with respect to interval inclusion `[a₁, b₁] ⊆ [a₂, b₂]`. -/
theorem supNormOn_mono_interval {u : ℝ → E} {a₁ b₁ a₂ b₂ : ℝ}
    (hab : a₁ ≤ b₁) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    (hbdd : BddAbove ((fun s ↦ ‖u s‖) '' Set.Icc a₂ b₂)) :
    supNormOn u a₁ b₁ ≤ supNormOn u a₂ b₂ :=
  supNormOn_le hab fun _ ht ↦ norm_le_supNormOn hbdd ⟨ha.trans ht.1, ht.2.trans hb⟩

/-- Triangle inequality `supNormOn (fun t ↦ u t - v t) a b ≤ supNormOn u a b + supNormOn v a b`
on `[a, b]`. -/
theorem supNormOn_sub_le (u v : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hbdd_u : BddAbove ((fun s ↦ ‖u s‖) '' Set.Icc a b))
    (hbdd_v : BddAbove ((fun s ↦ ‖v s‖) '' Set.Icc a b)) :
    supNormOn (fun t ↦ u t - v t) a b ≤ supNormOn u a b + supNormOn v a b :=
  supNormOn_le hab fun t ht ↦
    (norm_sub_le (u t) (v t)).trans (add_le_add (norm_le_supNormOn hbdd_u ht)
      (norm_le_supNormOn hbdd_v ht))

end SupNormOn

/-! ### 3. System Dynamics and Assumptions 1–4 -/

local notation "State" n:max => EuclideanSpace ℝ (Fin n)
local notation "Input" m:max => EuclideanSpace ℝ (Fin m)

section SystemAssumptions

variable {n m : ℕ}

/-- Joint Lipschitz condition on a product set `𝒳 × 𝒰` with Lipschitz constant `Cf > 0`. -/
@[expose] def IsLipschitzOnProd (f : State n → Input m → State n)
    (𝒳 : Set (State n)) (𝒰 : Set (Input m)) (Cf : ℝ) : Prop :=
  0 < Cf ∧ ∀ X₁ ∈ 𝒳, ∀ X₂ ∈ 𝒳, ∀ u₁ ∈ 𝒰, ∀ u₂ ∈ 𝒰,
    ‖f X₁ u₁ - f X₂ u₂‖ ≤ Cf * (‖X₁ - X₂‖ + ‖u₁ - u₂‖)

/-- Definitional unfolding of `IsLipschitzOnProd`. -/
theorem isLipschitzOnProd_def (f : State n → Input m → State n)
    (𝒳 : Set (State n)) (𝒰 : Set (Input m)) (Cf : ℝ) :
    IsLipschitzOnProd f 𝒳 𝒰 Cf = (0 < Cf ∧ ∀ X₁ ∈ 𝒳, ∀ X₂ ∈ 𝒳, ∀ u₁ ∈ 𝒰, ∀ u₂ ∈ 𝒰,
      ‖f X₁ u₁ - f X₂ u₂‖ ≤ Cf * (‖X₁ - X₂‖ + ‖u₁ - u₂‖)) := rfl

/-- Characterization of `IsLipschitzOnProd`. -/
@[simp, grind =]
theorem isLipschitzOnProd_iff {f : State n → Input m → State n}
    {𝒳 : Set (State n)} {𝒰 : Set (Input m)} {Cf : ℝ} :
    IsLipschitzOnProd f 𝒳 𝒰 Cf ↔ 0 < Cf ∧ ∀ X₁ ∈ 𝒳, ∀ X₂ ∈ 𝒳, ∀ u₁ ∈ 𝒰, ∀ u₂ ∈ 𝒰,
      ‖f X₁ u₁ - f X₂ u₂‖ ≤ Cf * (‖X₁ - X₂‖ + ‖u₁ - u₂‖) := Iff.rfl

/-- Local joint Lipschitz regularity of `f` on compact state and input sets (Assumption 1). -/
@[expose] def LocallyLipschitzProd (f : State n → Input m → State n) : Prop :=
  ∀ (𝒳 : Set (State n)) (𝒰 : Set (Input m)),
    IsCompact 𝒳 → IsCompact 𝒰 → ∃ Cf > 0, IsLipschitzOnProd f 𝒳 𝒰 Cf

/-- Definitional unfolding of `LocallyLipschitzProd`. -/
theorem locallyLipschitzProd_def (f : State n → Input m → State n) :
    LocallyLipschitzProd f = (∀ (𝒳 : Set (State n)) (𝒰 : Set (Input m)),
      IsCompact 𝒳 → IsCompact 𝒰 → ∃ Cf > 0, IsLipschitzOnProd f 𝒳 𝒰 Cf) := rfl

/-- Characterization of `LocallyLipschitzProd`. -/
@[simp, grind =]
theorem locallyLipschitzProd_iff {f : State n → Input m → State n} :
    LocallyLipschitzProd f ↔ ∀ (𝒳 : Set (State n)) (𝒰 : Set (Input m)),
      IsCompact 𝒳 → IsCompact 𝒰 → ∃ Cf > 0, IsLipschitzOnProd f 𝒳 𝒰 Cf := Iff.rfl

/-- Strong forward completeness of $\dot{X} = f(X, \omega)$ via a proper `C^1` Lyapunov
witness with exponential growth rate `c > 0` (Assumption 2). -/
@[expose] def IsStronglyForwardComplete (f : State n → Input m → State n) : Prop :=
  ∃ (V : State n → ℝ) (α₁ α₂ α₃ : ℝ → ℝ) (c : ℝ),
    ContDiff ℝ 1 V ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ 0 < c ∧
    (∀ X, α₁ ‖X‖ ≤ V X ∧ V X ≤ α₂ ‖X‖) ∧ (∀ X ω, fderiv ℝ V X (f X ω) ≤ c * V X + α₃ ‖ω‖)

/-- Definitional unfolding of `IsStronglyForwardComplete`. -/
theorem isStronglyForwardComplete_def (f : State n → Input m → State n) :
    IsStronglyForwardComplete f = (∃ (V : State n → ℝ) (α₁ α₂ α₃ : ℝ → ℝ) (c : ℝ),
      ContDiff ℝ 1 V ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ 0 < c ∧
      (∀ X, α₁ ‖X‖ ≤ V X ∧ V X ≤ α₂ ‖X‖) ∧
      (∀ X ω, fderiv ℝ V X (f X ω) ≤ c * V X + α₃ ‖ω‖)) := rfl

/-- Characterization of `IsStronglyForwardComplete`. -/
@[simp, grind =]
theorem isStronglyForwardComplete_iff {f : State n → Input m → State n} :
    IsStronglyForwardComplete f ↔ ∃ (V : State n → ℝ) (α₁ α₂ α₃ : ℝ → ℝ) (c : ℝ),
      ContDiff ℝ 1 V ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ 0 < c ∧
      (∀ X, α₁ ‖X‖ ≤ V X ∧ V X ≤ α₂ ‖X‖) ∧
      (∀ X ω, fderiv ℝ V X (f X ω) ≤ c * V X + α₃ ‖ω‖) := Iff.rfl

/-- Delay-free global asymptotic stability (GAS) of $\dot{X} = f(X, \kappa(X))$ under a `C^1`
feedback law `κ` vanishing at the origin (Assumption 3). -/
@[expose] def IsGASFeedback (f : State n → Input m → State n) (κ : State n → Input m) : Prop :=
  ContDiff ℝ 1 κ ∧ κ 0 = 0 ∧ ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
    ∀ (X : ℝ → State n) (T : ℝ), 0 ≤ T → ContinuousOn X (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, f (X s) (κ (X s))) →
      ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ β ‖X 0‖ t

/-- Definitional unfolding of `IsGASFeedback`. -/
theorem isGASFeedback_def (f : State n → Input m → State n) (κ : State n → Input m) :
    IsGASFeedback f κ = (ContDiff ℝ 1 κ ∧ κ 0 = 0 ∧ ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ (X : ℝ → State n) (T : ℝ), 0 ≤ T → ContinuousOn X (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, f (X s) (κ (X s))) →
        ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ β ‖X 0‖ t) := rfl

/-- Characterization of `IsGASFeedback`. -/
@[simp, grind =]
theorem isGASFeedback_iff {f : State n → Input m → State n} {κ : State n → Input m} :
    IsGASFeedback f κ ↔ ContDiff ℝ 1 κ ∧ κ 0 = 0 ∧ ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ (X : ℝ → State n) (T : ℝ), 0 ≤ T → ContinuousOn X (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, f (X s) (κ (X s))) →
        ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ β ‖X 0‖ t := Iff.rfl

/-- Input-to-state stability (ISS) of the perturbed closed-loop system
$\dot{X} = f(X, \kappa(X) + \omega)$ (Assumption 4). -/
@[expose] def IsISSClosedLoop (f : State n → Input m → State n) (κ : State n → Input m) : Prop :=
  ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), ODE.IsClassKL β ∧ ODE.IsClassKInf γ ∧
    ∀ (X : ℝ → State n) (ω : ℝ → Input m) (T M : ℝ),
      0 ≤ T → 0 ≤ M → ContinuousOn X (Set.Icc 0 T) →
      MeasureTheory.AEStronglyMeasurable ω (MeasureTheory.volume.restrict (Set.Icc 0 T)) →
      (∀ s ∈ Set.Icc 0 T, ‖ω s‖ ≤ M) →
      (∀ t ∈ Set.Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, f (X s) (κ (X s) + ω s)) →
      ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ β ‖X 0‖ t + γ (supNormOn ω 0 t)

/-- Definitional unfolding of `IsISSClosedLoop`. -/
theorem isISSClosedLoop_def (f : State n → Input m → State n) (κ : State n → Input m) :
    IsISSClosedLoop f κ = (∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), ODE.IsClassKL β ∧ ODE.IsClassKInf γ ∧
      ∀ (X : ℝ → State n) (ω : ℝ → Input m) (T M : ℝ),
        0 ≤ T → 0 ≤ M → ContinuousOn X (Set.Icc 0 T) →
        MeasureTheory.AEStronglyMeasurable ω (MeasureTheory.volume.restrict (Set.Icc 0 T)) →
        (∀ s ∈ Set.Icc 0 T, ‖ω s‖ ≤ M) →
        (∀ t ∈ Set.Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, f (X s) (κ (X s) + ω s)) →
        ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ β ‖X 0‖ t + γ (supNormOn ω 0 t)) := rfl

/-- Characterization of `IsISSClosedLoop`. -/
@[simp, grind =]
theorem isISSClosedLoop_iff {f : State n → Input m → State n} {κ : State n → Input m} :
    IsISSClosedLoop f κ ↔ ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), ODE.IsClassKL β ∧ ODE.IsClassKInf γ ∧
      ∀ (X : ℝ → State n) (ω : ℝ → Input m) (T M : ℝ),
        0 ≤ T → 0 ≤ M → ContinuousOn X (Set.Icc 0 T) →
        MeasureTheory.AEStronglyMeasurable ω (MeasureTheory.volume.restrict (Set.Icc 0 T)) →
        (∀ s ∈ Set.Icc 0 T, ‖ω s‖ ≤ M) →
        (∀ t ∈ Set.Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, f (X s) (κ (X s) + ω s)) →
        ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ β ‖X 0‖ t + γ (supNormOn ω 0 t) := Iff.rfl

/-- ISS-Lyapunov function witness for $\dot{X} = f(X, \kappa(X) + \omega)$. -/
@[expose] def IsISSLyapunov (f : State n → Input m → State n) (κ : State n → Input m) : Prop :=
  ∃ (V : State n → ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ),
    ContDiff ℝ 1 V ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧
    ODE.IsClassKInf α₄ ∧ (∀ X, α₁ ‖X‖ ≤ V X ∧ V X ≤ α₂ ‖X‖) ∧
    (∀ X ω, fderiv ℝ V X (f X (κ X + ω)) ≤ -α₃ ‖X‖ + α₄ ‖ω‖)

/-- Definitional unfolding of `IsISSLyapunov`. -/
theorem isISSLyapunov_def (f : State n → Input m → State n) (κ : State n → Input m) :
    IsISSLyapunov f κ = (∃ (V : State n → ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ),
      ContDiff ℝ 1 V ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧
      ODE.IsClassKInf α₄ ∧ (∀ X, α₁ ‖X‖ ≤ V X ∧ V X ≤ α₂ ‖X‖) ∧
      (∀ X ω, fderiv ℝ V X (f X (κ X + ω)) ≤ -α₃ ‖X‖ + α₄ ‖ω‖)) := rfl

/-- Characterization of `IsISSLyapunov`. -/
@[simp, grind =]
theorem isISSLyapunov_iff {f : State n → Input m → State n} {κ : State n → Input m} :
    IsISSLyapunov f κ ↔ ∃ (V : State n → ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ),
      ContDiff ℝ 1 V ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧
      ODE.IsClassKInf α₄ ∧ (∀ X, α₁ ‖X‖ ≤ V X ∧ V X ≤ α₂ ‖X‖) ∧
      (∀ X ω, fderiv ℝ V X (f X (κ X + ω)) ≤ -α₃ ‖X‖ + α₄ ‖ω‖) := Iff.rfl

/-- Specialization of `LocallyLipschitzProd` to closed balls centered at the origin. -/
theorem isLipschitzOnProd_of_locallyLipschitzProd_closedBall
    {f : State n → Input m → State n} (hf : LocallyLipschitzProd f) (rX rU : ℝ) :
    ∃ Cf > 0, IsLipschitzOnProd f (Metric.closedBall 0 rX) (Metric.closedBall 0 rU) Cf :=
  hf (Metric.closedBall 0 rX) (Metric.closedBall 0 rU)
    (isCompact_closedBall 0 rX) (isCompact_closedBall 0 rU)

/-- Every `C^1` map is Lipschitz on any closed ball `Metric.closedBall 0 r`. -/
theorem lipschitzOn_of_contDiff_closedBall {κ : State n → Input m} (hκ : ContDiff ℝ 1 κ) (r : ℝ) :
    ∃ Cκ > 0, ∀ x₁ ∈ Metric.closedBall 0 r, ∀ x₂ ∈ Metric.closedBall 0 r,
      ‖κ x₁ - κ x₂‖ ≤ Cκ * ‖x₁ - x₂‖ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : State n) r).exists_bound_of_continuousOn
    (hκ.continuous_fderiv one_ne_zero).continuousOn
  let C : ℝ≥0 := Real.toNNReal (max M 1)
  have hC_pos : 0 < (C : ℝ) := by
    have : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    simpa only [C, Real.coe_toNNReal _ this.le] using this
  have hlip : LipschitzOnWith C κ (Metric.closedBall 0 r) := by
    refine (convex_closedBall 0 r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hκ.differentiable one_ne_zero x) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _
      (le_trans zero_le_one (le_max_right M 1))]
    exact (hM x hx).trans (le_max_left M 1)
  refine ⟨C, hC_pos, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  simpa only [dist_eq_norm] using hlip.dist_le_mul x₁ hx₁ x₂ hx₂

/-- Any `C^1` map `κ` with `κ 0 = 0` is dominated in norm by a class-$\mathcal{K}_\infty$
gain `ακ ‖x‖`. -/
theorem exists_norm_le_classKInf_of_contDiff
    {κ : State n → Input m} (hκ : ContDiff ℝ 1 κ) (hκ0 : κ 0 = 0) :
    ∃ ακ : ℝ → ℝ, ODE.IsClassKInf ακ ∧ ∀ x, ‖κ x‖ ≤ ακ ‖x‖ := by
  classical
  let L : ℕ → ℝ := fun k ↦ Classical.choose (lipschitzOn_of_contDiff_closedBall hκ (k + 1))
  have hL_pos : ∀ k : ℕ, 0 < L k := fun k ↦
    (Classical.choose_spec (lipschitzOn_of_contDiff_closedBall hκ (k + 1))).1
  have hL_lip : ∀ (k : ℕ) (x : State n), ‖x‖ ≤ (k : ℝ) + 1 → ‖κ x‖ ≤ L k * ‖x‖ := by
    intro k x hx
    have hx_mem : x ∈ Metric.closedBall (0 : State n) ((k : ℝ) + 1) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have h0_mem : (0 : State n) ∈ Metric.closedBall (0 : State n) ((k : ℝ) + 1) := by
      rw [Metric.mem_closedBall, dist_self]; positivity
    simpa only [hκ0, sub_zero] using
      (Classical.choose_spec (lipschitzOn_of_contDiff_closedBall hκ (k + 1))).2 x hx_mem 0 h0_mem
  let A : ℕ → ℝ := Nat.rec 0 fun k ak ↦ max (ak + 1) (((k : ℝ) + 2) * L (k + 1) + L 0)
  have hA0 : A 0 = 0 := rfl
  have hA_step : ∀ k : ℕ, A k + 1 ≤ A (k + 1) := fun k ↦ le_max_left _ _
  have hA_strict : StrictMono A := strictMono_nat_of_lt_succ fun k ↦ by linarith [hA_step k]
  have hA_ge_nat : ∀ k : ℕ, (k : ℝ) ≤ A k := by
    intro k; induction k with
    | zero => simp [hA0]
    | succ k ih => push_cast; linarith [hA_step k]
  let P : ℝ → ℝ := fun r ↦ A ⌊r⌋₊ + (A (⌊r⌋₊ + 1) - A ⌊r⌋₊) * (r - (⌊r⌋₊ : ℝ))
  have hP_eq : ∀ k : ℕ, Set.EqOn P
      (fun r ↦ A k + (A (k + 1) - A k) * (r - (k : ℝ))) (Set.Icc (k : ℝ) (k + 1)) := by
    intro k r hr
    rcases hr.2.eq_or_lt with rfl | hlt
    · have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      dsimp only [P]; rw [hfl]; push_cast; ring
    · have hfl : ⌊r⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hr.1)).mpr ⟨hr.1, hlt⟩
      dsimp only [P]; rw [hfl]
  have hP_Icc : ∀ k : ℕ, ContinuousOn P (Set.Icc (0 : ℝ) k) := by
    intro k; induction k with
    | zero =>
      rw [Nat.cast_zero, Set.Icc_self]
      exact continuousOn_const.congr fun x hx ↦
        by rw [Set.mem_singleton_iff.mp hx]
    | succ k ih =>
      have hunion : Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) =
          Set.Icc (0 : ℝ) k ∪ Set.Icc (k : ℝ) (k + 1) := by
        push_cast; exact (Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg k) (by linarith)).symm
      rw [hunion]
      exact ih.union_of_isClosed
        ((Continuous.continuousOn (by fun_prop)).congr fun r hr ↦ hP_eq k hr)
        isClosed_Icc isClosed_Icc
  have hP_cont : ContinuousOn P (Set.Ici 0) := by
    intro r hr
    let k : ℕ := ⌊r⌋₊ + 1
    have hlt : r < (k : ℝ) := by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one r
    exact (hP_Icc k r ⟨hr, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hlt))
        fun s hs ↦ ⟨hs.1, hs.2.le⟩)
  have hP_zero : P 0 = 0 := by simp [P, hA0]
  have hP_seg_strict : ∀ k : ℕ, StrictMonoOn P (Set.Icc (k : ℝ) (k + 1)) := by
    intro k r₁ hr₁ r₂ hr₂ hlt
    rw [hP_eq k hr₁, hP_eq k hr₂]
    have hsl : 0 < A (k + 1) - A k := by linarith [hA_step k]
    nlinarith
  have hA_le_P : ∀ (k : ℕ) {r : ℝ}, (k : ℝ) ≤ r → A k ≤ P r := by
    intro k r hk
    have hr0 : 0 ≤ r := (Nat.cast_nonneg k).trans hk
    let m : ℕ := ⌊r⌋₊
    have hbot : (m : ℝ) ∈ Set.Icc (m : ℝ) (m + 1) := ⟨le_rfl, by linarith⟩
    have hrm : r ∈ Set.Icc (m : ℝ) (m + 1) := ⟨Nat.floor_le hr0, (Nat.lt_floor_add_one r).le⟩
    calc A k ≤ A m := hA_strict.monotone ((Nat.le_floor_iff hr0).mpr hk)
      _ = P m := by rw [hP_eq m hbot]; ring
      _ ≤ P r := (hP_seg_strict m).monotoneOn hbot hrm (Nat.floor_le hr0)
  have hP_strict : StrictMonoOn P (Set.Ici 0) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    let k₁ : ℕ := ⌊r₁⌋₊
    let k₂ : ℕ := ⌊r₂⌋₊
    rcases (Nat.floor_mono hlt.le).eq_or_lt with heq | hk_lt
    · have hk12 : (k₁ : ℝ) = (k₂ : ℝ) := by exact_mod_cast heq
      exact hP_seg_strict k₁ ⟨Nat.floor_le hr₁, (Nat.lt_floor_add_one r₁).le⟩
        ⟨hk12 ▸ Nat.floor_le hr₂, hk12 ▸ (Nat.lt_floor_add_one r₂).le⟩ hlt
    · have hr₁_seg : r₁ ∈ Set.Icc (k₁ : ℝ) (k₁ + 1) :=
        ⟨Nat.floor_le hr₁, (Nat.lt_floor_add_one r₁).le⟩
      have htop_seg : (k₁ : ℝ) + 1 ∈ Set.Icc (k₁ : ℝ) (k₁ + 1) := ⟨by linarith, le_rfl⟩
      calc P r₁ < P ((k₁ : ℝ) + 1) := hP_seg_strict k₁ hr₁_seg htop_seg (Nat.lt_floor_add_one r₁)
        _ = A (k₁ + 1) := by rw [hP_eq k₁ htop_seg]; ring
        _ ≤ A k₂ := hA_strict.monotone (Nat.succ_le_of_lt hk_lt)
        _ ≤ P r₂ := hA_le_P k₂ (Nat.floor_le hr₂)
  have hP_tendsto : Tendsto P atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun r : ℝ ↦ r - 1) ?_
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (by linarith [Nat.lt_floor_add_one r] : r - 1 ≤ (⌊r⌋₊ : ℝ)).trans
      ((hA_ge_nat ⌊r⌋₊).trans (hA_le_P ⌊r⌋₊ (Nat.floor_le hr)))
  refine ⟨P, ⟨⟨hP_cont, hP_zero, hP_strict⟩, hP_tendsto⟩, fun x ↦ ?_⟩
  let r : ℝ := ‖x‖
  have hr0 : 0 ≤ r := norm_nonneg x
  have hr_seg : r ∈ Set.Icc (⌊r⌋₊ : ℝ) ((⌊r⌋₊ : ℝ) + 1) :=
    ⟨Nat.floor_le hr0, (Nat.lt_floor_add_one r).le⟩
  refine (hL_lip ⌊r⌋₊ x hr_seg.2).trans ?_
  generalize hk_def : ⌊r⌋₊ = k at hr_seg ⊢
  cases k with
  | zero =>
    have hA1 : L 0 ≤ A 1 := by
      have h1 : (((0 : ℕ) : ℝ) + 2) * L 1 + L 0 ≤ A 1 := le_max_right _ _
      norm_num at h1; linarith [hL_pos 1]
    have hP0_eq : P r = A 1 * r := by
      have hr0_seg : r ∈ Set.Icc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1) := hr_seg
      rw [hP_eq 0 hr0_seg, hA0]; simp
    rw [hP0_eq]; exact mul_le_mul_of_nonneg_right hA1 hr0
  | succ m =>
    have hAm : ((m : ℝ) + 2) * L (m + 1) ≤ A (m + 1) := by
      have h1 : ((m : ℝ) + 2) * L (m + 1) + L 0 ≤ A (m + 1) := le_max_right _ _
      linarith [hL_pos 0]
    have hr_le : r ≤ (m : ℝ) + 2 := by
      have : r ≤ ((m + 1 : ℕ) : ℝ) + 1 := hr_seg.2
      push_cast at this; linarith
    calc L (m + 1) * r = r * L (m + 1) := mul_comm _ _
      _ ≤ ((m : ℝ) + 2) * L (m + 1) := mul_le_mul_of_nonneg_right hr_le (hL_pos (m + 1)).le
      _ ≤ A (m + 1) := hAm
      _ ≤ P r := hA_le_P (m + 1) hr_seg.1

private lemma continuous_uncurry_of_locallyLipschitzProd
    {f : State n → Input m → State n} (hf : LocallyLipschitzProd f) :
    Continuous (Function.uncurry f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨X₀, u₀⟩
  obtain ⟨Cf, _, _, hlip⟩ := hf (Metric.closedBall X₀ 1) (Metric.closedBall u₀ 1)
    (isCompact_closedBall X₀ 1) (isCompact_closedBall u₀ 1)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (2 * Cf)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  rintro ⟨X, u⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hX_mem : X ∈ Metric.closedBall X₀ 1 :=
    Metric.mem_closedBall.mpr (hdist.1.trans_le (min_le_left _ _)).le
  have hu_mem : u ∈ Metric.closedBall u₀ 1 :=
    Metric.mem_closedBall.mpr (hdist.2.trans_le (min_le_left _ _)).le
  rw [dist_eq_norm]
  calc ‖f X u - f X₀ u₀‖
    _ ≤ Cf * (‖X - X₀‖ + ‖u - u₀‖) := hlip X hX_mem X₀
        (Metric.mem_closedBall_self zero_le_one) u hu_mem u₀
        (Metric.mem_closedBall_self zero_le_one)
    _ < Cf * (ε / (2 * Cf) + ε / (2 * Cf)) := by
        apply mul_lt_mul_of_pos_left _ ‹0 < Cf›
        exact add_lt_add
          ((dist_eq_norm X X₀).symm.trans_lt (hdist.1.trans_le (min_le_right _ _)))
          ((dist_eq_norm u u₀).symm.trans_lt (hdist.2.trans_le (min_le_right _ _)))
    _ = ε := by field_simp; ring

private lemma integrableOn_comp_of_locallyLipschitzProd
    {f : State n → Input m → State n} (hf : LocallyLipschitzProd f)
    {X : ℝ → State n} {u : ℝ → Input m} {a b M : ℝ} (hM : 0 ≤ M)
    (hX : ContinuousOn X (Set.Icc a b))
    (hu_meas : MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hu_bnd : ∀ s ∈ Set.Icc a b, ‖u s‖ ≤ M) :
    MeasureTheory.IntegrableOn (fun s ↦ f (X s) (u s)) (Set.Icc a b) := by
  obtain ⟨RX, hRX⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  let R : ℝ := max RX 0
  have hR0 : 0 ≤ R := le_max_right RX 0
  obtain ⟨Cf, hCf, hlip⟩ := isLipschitzOnProd_of_locallyLipschitzProd_closedBall hf R M
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun s ↦ f (X s) (u s))
      (MeasureTheory.volume.restrict (Set.Icc a b)) :=
    (continuous_uncurry_of_locallyLipschitzProd hf).comp_aestronglyMeasurable
      ((hX.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas)
  refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hmeas
    (Cf * (R + M) + ‖f 0 0‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hX_mem : X s ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hRX s hs).trans (le_max_left RX 0)
  have hu_mem : u s ∈ Metric.closedBall 0 M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hu_bnd s hs
  calc ‖f (X s) (u s)‖
    _ = ‖(f (X s) (u s) - f 0 0) + f 0 0‖ := by abel_nf
    _ ≤ ‖f (X s) (u s) - f 0 0‖ + ‖f 0 0‖ := norm_add_le _ _
    _ ≤ Cf * (‖X s - 0‖ + ‖u s - 0‖) + ‖f 0 0‖ := by
        gcongr
        exact hlip.2 (X s) hX_mem 0 (Metric.mem_closedBall_self hR0)
          (u s) hu_mem 0 (Metric.mem_closedBall_self hM)
    _ ≤ Cf * (R + M) + ‖f 0 0‖ := by
        simp only [sub_zero]; gcongr
        · exact (hRX s hs).trans (le_max_left RX 0)
        · exact hu_bnd s hs

/-- Interval integrability of `f (X s) (κ (X s) + ω s)` on `[0, T]` for continuous `X` and
essentially bounded measurable `ω`. -/
theorem integrableOn_closedLoop_of_locallyLipschitzProd
    {f : State n → Input m → State n} {κ : State n → Input m}
    (hf : LocallyLipschitzProd f) (hκ : ContDiff ℝ 1 κ)
    {X : ℝ → State n} {ω : ℝ → Input m} {T M : ℝ} (hM : 0 ≤ M)
    (hX : ContinuousOn X (Set.Icc 0 T))
    (hω_meas : MeasureTheory.AEStronglyMeasurable ω (MeasureTheory.volume.restrict (Set.Icc 0 T)))
    (hω_bnd : ∀ s ∈ Set.Icc 0 T, ‖ω s‖ ≤ M) :
    MeasureTheory.IntegrableOn (fun s ↦ f (X s) (κ (X s) + ω s)) (Set.Icc 0 T) := by
  have hκX_cont : ContinuousOn (fun s ↦ κ (X s)) (Set.Icc 0 T) :=
    hκ.continuous.comp_continuousOn hX
  obtain ⟨Rκ, hRκ⟩ := isCompact_Icc.exists_bound_of_continuousOn hκX_cont
  exact integrableOn_comp_of_locallyLipschitzProd hf (add_nonneg (le_max_right Rκ 0) hM) hX
    ((hκX_cont.aestronglyMeasurable measurableSet_Icc).add hω_meas)
    fun s hs ↦ (norm_add_le _ _).trans
      (add_le_add ((hRκ s hs).trans (le_max_left Rκ 0)) (hω_bnd s hs))

end SystemAssumptions

/-! ### 4. Global Carathéodory Well-Posedness and Reachable-Ball Bounds -/

section CaratheodoryWellPosedness

variable {n m : ℕ}

/-- Reachability radius bound over time horizon `τ` for a strongly forward complete system
starting inside the closed ball of radius `r₀` under disturbances bounded by `M`. -/
@[expose] noncomputable def forwardBound {f : State n → Input m → State n}
    (hfc : IsStronglyForwardComplete f) (r₀ M τ : ℝ) : ℝ :=
  let α₁ := hfc.choose_spec.choose
  let hα₁ := hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  let α₂ := hfc.choose_spec.choose_spec.choose
  let α₃ := hfc.choose_spec.choose_spec.choose_spec.choose
  let c := hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose
  classKInfInv α₁ hα₁ (Real.exp (c * max τ 0) * (α₂ (max r₀ 0) + max τ 0 * α₃ (max M 0)))

/-- Defining formula for `forwardBound`. -/
theorem forwardBound_def {f : State n → Input m → State n}
    (hfc : IsStronglyForwardComplete f) (r₀ M τ : ℝ) :
    forwardBound hfc r₀ M τ =
      let α₁ := hfc.choose_spec.choose
      let hα₁ := hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
      let α₂ := hfc.choose_spec.choose_spec.choose
      let α₃ := hfc.choose_spec.choose_spec.choose_spec.choose
      let c := hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose
      classKInfInv α₁ hα₁
        (Real.exp (c * max τ 0) * (α₂ (max r₀ 0) + max τ 0 * α₃ (max M 0))) := rfl

/-- `forwardBound hfc r₀ M τ` is everywhere nonnegative. -/
theorem forwardBound_nonneg {f : State n → Input m → State n}
    (hfc : IsStronglyForwardComplete f) (r₀ M τ : ℝ) :
    0 ≤ forwardBound hfc r₀ M τ := by
  dsimp only [forwardBound]; exact classKInfInv_nonneg _ _

private lemma forwardBoundAux_mono {α₁ α₂ α₃ : ℝ → ℝ} {c r₀ r₀' M M' τ τ' : ℝ}
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂) (hα₃ : ODE.IsClassKInf α₃)
    (hc : 0 < c) (hr : r₀ ≤ r₀') (hM : M ≤ M') (hτ : τ ≤ τ') :
    classKInfInv α₁ hα₁ (Real.exp (c * max τ 0) * (α₂ (max r₀ 0) + max τ 0 * α₃ (max M 0))) ≤
      classKInfInv α₁ hα₁
        (Real.exp (c * max τ' 0) * (α₂ (max r₀' 0) + max τ' 0 * α₃ (max M' 0))) := by
  have hα₂_le : α₂ (max r₀ 0) ≤ α₂ (max r₀' 0) :=
    hα₂.isClassK.monotoneOn (le_max_right r₀ 0) (le_max_right r₀' 0) (max_le_max_right 0 hr)
  have hα₃_le : α₃ (max M 0) ≤ α₃ (max M' 0) :=
    hα₃.isClassK.monotoneOn (le_max_right M 0) (le_max_right M' 0) (max_le_max_right 0 hM)
  have hterm : max τ 0 * α₃ (max M 0) ≤ max τ' 0 * α₃ (max M' 0) :=
    mul_le_mul (max_le_max_right 0 hτ) hα₃_le
      (hα₃.isClassK.nonneg (le_max_right M 0)) (le_max_right τ' 0)
  have hexp : Real.exp (c * max τ 0) ≤ Real.exp (c * max τ' 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_right 0 hτ) hc.le)
  have hsum1 : 0 ≤ α₂ (max r₀ 0) + max τ 0 * α₃ (max M 0) :=
    add_nonneg (hα₂.isClassK.nonneg (le_max_right r₀ 0))
      (mul_nonneg (le_max_right τ 0) (hα₃.isClassK.nonneg (le_max_right M 0)))
  have hsum2 : 0 ≤ α₂ (max r₀' 0) + max τ' 0 * α₃ (max M' 0) :=
    add_nonneg (hα₂.isClassK.nonneg (le_max_right r₀' 0))
      (mul_nonneg (le_max_right τ' 0) (hα₃.isClassK.nonneg (le_max_right M' 0)))
  exact (strictMonoOn_classKInfInv hα₁).monotoneOn
    (mul_nonneg (Real.exp_pos _).le hsum1) (mul_nonneg (Real.exp_pos _).le hsum2)
    (mul_le_mul hexp (add_le_add hα₂_le hterm) hsum1 (Real.exp_pos _).le)

/-- `forwardBound hfc r₀ M τ` is monotone in `r₀`, `M`, and `τ`. -/
theorem forwardBound_mono {f : State n → Input m → State n}
    (hfc : IsStronglyForwardComplete f) {r₀ r₀' M M' τ τ' : ℝ}
    (hr : r₀ ≤ r₀') (hM : M ≤ M') (hτ : τ ≤ τ') :
    forwardBound hfc r₀ M τ ≤ forwardBound hfc r₀' M' τ' := by
  obtain ⟨_, hα₁, hα₂, hα₃, hc, _, _⟩ :=
    hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact forwardBoundAux_mono hα₁ hα₂ hα₃ hc hr hM hτ

private lemma norm_le_forwardBoundAux
    {f : State n → Input m → State n} (hf : LocallyLipschitzProd f)
    (V : State n → ℝ) (α₁ α₂ α₃ : ℝ → ℝ) (c : ℝ)
    (hV : ContDiff ℝ 1 V) (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hα₃ : ODE.IsClassKInf α₃) (hc : 0 < c)
    (hV_bnd : ∀ x, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)
    (hV_dot : ∀ x u, fderiv ℝ V x (f x u) ≤ c * V x + α₃ ‖u‖)
    {X : ℝ → State n} {ω : ℝ → Input m}
    {a b r₀ M τ : ℝ} (hab : a ≤ b) (hbτ : b - a ≤ τ)
    (hXa : ‖X a‖ ≤ r₀) (hX : ContinuousOn X (Set.Icc a b))
    (hω_meas : MeasureTheory.AEStronglyMeasurable ω (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hω_bnd : ∀ s ∈ Set.Icc a b, ‖ω s‖ ≤ M)
    (hsol : ∀ t ∈ Set.Icc a b, X t = X a + ∫ s in a..t, f (X s) (ω s)) :
    ∀ t ∈ Set.Icc a b, ‖X t‖ ≤
      classKInfInv α₁ hα₁ (Real.exp (c * max τ 0) * (α₂ (max r₀ 0) + max τ 0 * α₃ (max M 0))) := by
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hg_int := integrableOn_comp_of_locallyLipschitzProd hf hM' hX hω_meas
    fun s hs ↦ (hω_bnd s hs).trans (le_max_left M 0)
  have hX_ac := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hg_int).mpr hsol).1
  have hX_deriv :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hg_int).mpr hsol).2
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-c * (s - a))) a b :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.comp_of_contDiffAt fun _ _ ↦
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
  have hΦ_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-c * (s - a)) * V (X s)) a b :=
    hexp_ac.mul (hX_ac.comp_of_contDiffAt fun _ _ ↦ hV.contDiffAt)
  intro t ht
  have hΦ_sub : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-c * (s - a)) * V (X s)) a t :=
    hΦ_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hderiv_ae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a t),
      deriv (fun q ↦ Real.exp (-c * (q - a)) * V (X q)) s ≤ α₃ M' := by
    have hX_sub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hX_deriv
    filter_upwards [ae_restrict_mem measurableSet_Icc, hX_sub] with s hs hXs
    have hexp_d : HasDerivAt (fun q ↦ Real.exp (-c * (q - a)))
        (-c * Real.exp (-c * (s - a))) s := by
      have h1 : HasDerivAt (fun q : ℝ ↦ -c * (q - a)) (-c) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).sub_const a).const_mul (-c)
      simpa only [mul_comm] using h1.exp
    have hΦ_d : HasDerivAt (fun q ↦ Real.exp (-c * (q - a)) * V (X q))
        ((-c * Real.exp (-c * (s - a))) * V (X s) +
          Real.exp (-c * (s - a)) * fderiv ℝ V (X s) (f (X s) (ω s))) s :=
      hexp_d.mul ((hV.differentiable one_ne_zero (X s)).hasFDerivAt.comp_hasDerivAt s hXs)
    rw [hΦ_d.deriv]
    have hω_le : α₃ ‖ω s‖ ≤ α₃ M' := hα₃.isClassK.monotoneOn (norm_nonneg _) hM'
      ((hω_bnd s ⟨hs.1, hs.2.trans ht.2⟩).trans (le_max_left M 0))
    have hdot : fderiv ℝ V (X s) (f (X s) (ω s)) - c * V (X s) ≤ α₃ M' := by
      linarith [hV_dot (X s) (ω s)]
    calc (-c * Real.exp (-c * (s - a))) * V (X s) +
          Real.exp (-c * (s - a)) * fderiv ℝ V (X s) (f (X s) (ω s))
      _ = Real.exp (-c * (s - a)) * (fderiv ℝ V (X s) (f (X s) (ω s)) - c * V (X s)) := by ring
      _ ≤ Real.exp (-c * (s - a)) * α₃ M' := mul_le_mul_of_nonneg_left hdot (Real.exp_pos _).le
      _ ≤ 1 * α₃ M' := mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])) (hα₃.isClassK.nonneg hM')
      _ = α₃ M' := one_mul _
  have hint_le := intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_sub.intervalIntegrable_deriv
    (intervalIntegrable_const (c := α₃ M')) hderiv_ae
  rw [hΦ_sub.integral_deriv_eq_sub, sub_self, mul_zero, Real.exp_zero, one_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hVa_le : V (X a) ≤ α₂ (max r₀ 0) :=
    (hV_bnd (X a)).2.trans (hα₂.isClassK.monotoneOn (norm_nonneg _) (le_max_right r₀ 0)
      (hXa.trans (le_max_left r₀ 0)))
  have hta_le : t - a ≤ max τ 0 := ((sub_le_sub_right ht.2 a).trans hbτ).trans (le_max_left τ 0)
  have hΦt_le : Real.exp (-c * (t - a)) * V (X t) ≤ α₂ (max r₀ 0) + max τ 0 * α₃ M' := by
    linarith [mul_le_mul_of_nonneg_right hta_le (hα₃.isClassK.nonneg hM')]
  have hsum_nn : 0 ≤ α₂ (max r₀ 0) + max τ 0 * α₃ M' :=
    add_nonneg (hα₂.isClassK.nonneg (le_max_right r₀ 0))
      (mul_nonneg (le_max_right τ 0) (hα₃.isClassK.nonneg hM'))
  have hVt_le : V (X t) ≤ Real.exp (c * max τ 0) * (α₂ (max r₀ 0) + max τ 0 * α₃ M') := by
    have hmul := mul_le_mul_of_nonneg_left hΦt_le (Real.exp_pos (c * (t - a))).le
    have hcancel : Real.exp (c * (t - a)) * (Real.exp (-c * (t - a)) * V (X t)) = V (X t) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : c * (t - a) + -c * (t - a) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hta_le hc.le)) hsum_nn)
  calc ‖X t‖ = classKInfInv α₁ hα₁ (α₁ ‖X t‖) := (classKInfInv_apply hα₁ (norm_nonneg (X t))).symm
    _ ≤ _ := (strictMonoOn_classKInfInv hα₁).monotoneOn
        (hα₁.isClassK.nonneg (norm_nonneg (X t)))
        (mul_nonneg (Real.exp_pos _).le hsum_nn) ((hV_bnd (X t)).1.trans hVt_le)

/-- Any continuous Carathéodory trajectory of $\dot{X} = f(X, \omega)$ on `[a, b]` remains
inside `Metric.closedBall 0 (forwardBound hfc r₀ M τ)` whenever `b - a ≤ τ`, `‖X a‖ ≤ r₀`,
and `‖ω s‖ ≤ M`. -/
theorem norm_le_forwardBound_of_eq_add_intervalIntegral {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {X : ℝ → State n} {ω : ℝ → Input m}
    {a b r₀ M τ : ℝ} (hab : a ≤ b) (hbτ : b - a ≤ τ)
    (hXa : ‖X a‖ ≤ r₀) (hX : ContinuousOn X (Set.Icc a b))
    (hω_meas : MeasureTheory.AEStronglyMeasurable ω (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hω_bnd : ∀ s ∈ Set.Icc a b, ‖ω s‖ ≤ M)
    (hsol : ∀ t ∈ Set.Icc a b, X t = X a + ∫ s in a..t, f (X s) (ω s)) :
    ∀ t ∈ Set.Icc a b, ‖X t‖ ≤ forwardBound hfc r₀ M τ := by
  obtain ⟨hV, hα₁, hα₂, hα₃, hc, hV_bnd, hV_dot⟩ :=
    hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact norm_le_forwardBoundAux hf hfc.choose hfc.choose_spec.choose
    hfc.choose_spec.choose_spec.choose hfc.choose_spec.choose_spec.choose_spec.choose
    hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose
    hV hα₁ hα₂ hα₃ hc hV_bnd hV_dot hab hbτ hXa hX hω_meas hω_bnd hsol

private lemma isCaratheodoryLipschitzOn_retracted {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) {ω : ℝ → Input m} {a b R M Cf : ℝ}
    (hab : a ≤ b) (hR0 : 0 ≤ R) (hM0 : 0 ≤ M)
    (hlip : IsLipschitzOnProd f (Metric.closedBall 0 R) (Metric.closedBall 0 M) Cf)
    (hω_meas : MeasureTheory.AEStronglyMeasurable ω (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hω_bnd : ∀ s ∈ Set.Icc a b, ‖ω s‖ ≤ M) :
    ODE.IsCaratheodoryLipschitzOn
      (fun s x ↦ f (TauCeti.radialRetraction R x) (ω s)) a b (fun _ ↦ 2 * Cf) := by
  let retX := TauCeti.radialRetraction (E := State n) R
  have hCf := hlip.1
  have hg_meas : ∀ x : State n, MeasureTheory.AEStronglyMeasurable (fun s ↦ f (retX x) (ω s))
      (MeasureTheory.volume.restrict (Set.Icc a b)) := fun x ↦
    (continuous_uncurry_of_locallyLipschitzProd hf).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hω_meas)
  have hg_zero : MeasureTheory.IntegrableOn (fun s ↦ f (retX 0) (ω s)) (Set.Icc a b) := by
    refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top (hg_meas 0)
      (Cf * (0 + M) + ‖f 0 0‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hω_mem : ω s ∈ Metric.closedBall 0 M := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hω_bnd s hs
    dsimp only [retX]; rw [TauCeti.radialRetraction_of_norm_le (by simp [hR0])]
    calc ‖f 0 (ω s)‖
      _ = ‖(f 0 (ω s) - f 0 0) + f 0 0‖ := by abel_nf
      _ ≤ ‖f 0 (ω s) - f 0 0‖ + ‖f 0 0‖ := norm_add_le _ _
      _ ≤ Cf * (‖(0 : State n) - 0‖ + ‖ω s - 0‖) + ‖f 0 0‖ := by
          gcongr; exact hlip.2 0 (Metric.mem_closedBall_self hR0) 0 (Metric.mem_closedBall_self hR0)
            (ω s) hω_mem 0 (Metric.mem_closedBall_self hM0)
      _ ≤ Cf * (0 + M) + ‖f 0 0‖ := by
          simp only [sub_self, norm_zero, sub_zero]; gcongr; exact hω_bnd s hs
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ by positivity, hg_meas, hg_zero, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs x y
  have hω_mem : ω s ∈ Metric.closedBall 0 M := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hω_bnd s hs
  have hlip_ret : ‖retX x - retX y‖ ≤ 2 * ‖x - y‖ := by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using
      (TauCeti.lipschitzWith_radialRetraction hR0).dist_le_mul x y
  calc ‖f (retX x) (ω s) - f (retX y) (ω s)‖
    _ ≤ Cf * (‖retX x - retX y‖ + ‖ω s - ω s‖) :=
        hlip.2 _ (TauCeti.radialRetraction_mem_closedBall hR0 x)
          _ (TauCeti.radialRetraction_mem_closedBall hR0 y) _ hω_mem _ hω_mem
    _ ≤ Cf * (2 * ‖x - y‖ + 0) := by
        simp only [sub_self, norm_zero, add_zero]
        exact mul_le_mul_of_nonneg_left hlip_ret hCf.le
    _ = 2 * Cf * ‖x - y‖ := by ring

/-- Uniqueness of continuous Carathéodory integral solutions on `[a, b]` under
`LocallyLipschitzProd f`. -/
theorem eqOn_of_eq_add_intervalIntegral_locallyLipschitz {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) {X₁ X₂ : ℝ → State n} {ω : ℝ → Input m}
    {a b M : ℝ} {X₀ : State n} (hab : a ≤ b)
    (hX₁ : ContinuousOn X₁ (Set.Icc a b)) (hX₂ : ContinuousOn X₂ (Set.Icc a b))
    (hω_meas : MeasureTheory.AEStronglyMeasurable ω (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hω_bnd : ∀ s ∈ Set.Icc a b, ‖ω s‖ ≤ M)
    (h₁ : ∀ t ∈ Set.Icc a b, X₁ t = X₀ + ∫ s in a..t, f (X₁ s) (ω s))
    (h₂ : ∀ t ∈ Set.Icc a b, X₂ t = X₀ + ∫ s in a..t, f (X₂ s) (ω s)) :
    Set.EqOn X₁ X₂ (Set.Icc a b) := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hX₁
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hX₂
  let R : ℝ := max (max R₁ R₂) 0
  obtain ⟨Cf, _, hlip⟩ := isLipschitzOnProd_of_locallyLipschitzProd_closedBall hf R (max M 0)
  let g : ℝ → State n → State n := fun s x ↦ f (TauCeti.radialRetraction R x) (ω s)
  have hg_car := isCaratheodoryLipschitzOn_retracted hf hab (le_max_right _ 0) (le_max_right M 0)
    hlip hω_meas fun s hs ↦ (hω_bnd s hs).trans (le_max_left M 0)
  have hXa1 : X₁ a = X₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using h₁ a (left_mem_Icc.mpr hab)
  have hXa2 : X₂ a = X₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using h₂ a (left_mem_Icc.mpr hab)
  have hret : ∀ (Y : ℝ → State n), (∀ s ∈ Set.Icc a b, ‖Y s‖ ≤ R) →
      (∀ t ∈ Set.Icc a b, Y t = X₀ + ∫ s in a..t, f (Y s) (ω s)) →
      ∀ t ∈ Set.Icc a b, Y t = Y a + ∫ s in a..t, g s (Y s) := by
    intro Y hYR hY t ht
    have hYa : Y a = X₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hY a (left_mem_Icc.mpr hab)
    rw [hYa, hY t ht]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; dsimp only [g]
    rw [TauCeti.radialRetraction_of_norm_le (hYR s ⟨hs.1, hs.2.trans ht.2⟩)]
  have h1' := hret X₁
    (fun s hs ↦ ((hR₁ s hs).trans (le_max_left R₁ R₂)).trans (le_max_left _ 0)) h₁
  have h2' := hret X₂
    (fun s hs ↦ ((hR₂ s hs).trans (le_max_right R₁ R₂)).trans (le_max_left _ 0)) h₂
  intro t ht
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hg_car hX₂ hX₁
    (hg_car.integrableOn_comp hX₁) h2' h1' t ht
  have hzero : (∫ s in a..t, ‖f (TauCeti.radialRetraction R (X₁ s)) (ω s) - g s (X₁ s)‖) = 0 := by
    dsimp only [g]; simp
  rw [hXa1, hXa2, sub_self, norm_zero, hzero, add_zero, zero_mul] at hbound
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hbound)).symm

private lemma norm_le_forwardBoundAux_init (V : State n → ℝ) (α₁ α₂ α₃ : ℝ → ℝ) (c : ℝ)
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hα₃ : ODE.IsClassKInf α₃) (hc : 0 < c)
    (hV_bnd : ∀ x, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) (X₀ : State n) (M τ : ℝ) :
    ‖X₀‖ ≤ classKInfInv α₁ hα₁
      (Real.exp (c * max τ 0) * (α₂ (max ‖X₀‖ 0) + max τ 0 * α₃ (max M 0))) := by
  have hα₁_le : α₁ ‖X₀‖ ≤ α₂ (max ‖X₀‖ 0) :=
    (hV_bnd X₀).1.trans ((hV_bnd X₀).2.trans
      (hα₂.isClassK.monotoneOn (norm_nonneg X₀) (le_max_right _ 0) (le_max_left _ 0)))
  have hexp_ge : 1 ≤ Real.exp (c * max τ 0) :=
    Real.one_le_exp (mul_nonneg hc.le (le_max_right _ 0))
  have hterm_nn : 0 ≤ max τ 0 * α₃ (max M 0) :=
    mul_nonneg (le_max_right _ 0) (hα₃.isClassK.nonneg (le_max_right M 0))
  have hα₂_nn : 0 ≤ α₂ (max ‖X₀‖ 0) := hα₂.isClassK.nonneg (le_max_right _ 0)
  have hprod_ge : α₂ (max ‖X₀‖ 0) ≤
      Real.exp (c * max τ 0) * (α₂ (max ‖X₀‖ 0) + max τ 0 * α₃ (max M 0)) := by nlinarith
  calc ‖X₀‖ = classKInfInv α₁ hα₁ (α₁ ‖X₀‖) := (classKInfInv_apply hα₁ (norm_nonneg X₀)).symm
    _ ≤ _ := (strictMonoOn_classKInfInv hα₁).monotoneOn
        (hα₁.isClassK.nonneg (norm_nonneg X₀)) (hα₂_nn.trans hprod_ge) (hα₁_le.trans hprod_ge)

/-- Global existence and uniqueness on `[a, b]` of continuous Carathéodory solutions to
`X t = X₀ + ∫ s in a..t, f (X s) (ω s)` under `LocallyLipschitzProd f` and
`IsStronglyForwardComplete f`. -/
theorem existsUnique_forwardCaratheodorySol {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {ω : ℝ → Input m} {a b M : ℝ} (X₀ : State n) (hab : a ≤ b) (hM : 0 ≤ M)
    (hω_meas : MeasureTheory.AEStronglyMeasurable ω (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hω_bnd : ∀ s ∈ Set.Icc a b, ‖ω s‖ ≤ M) :
    ∃ X : ℝ → State n, ContinuousOn X (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, X t = X₀ + ∫ s in a..t, f (X s) (ω s)) ∧
      ∀ Y : ℝ → State n, ContinuousOn Y (Set.Icc a b) →
        (∀ t ∈ Set.Icc a b, Y t = X₀ + ∫ s in a..t, f (Y s) (ω s)) →
        Set.EqOn Y X (Set.Icc a b) := by
  let B : ℝ := forwardBound hfc ‖X₀‖ M (b - a)
  have hB0 : 0 ≤ B := forwardBound_nonneg hfc ‖X₀‖ M (b - a)
  let R : ℝ := B + 1
  obtain ⟨Cf, _, hlip⟩ := isLipschitzOnProd_of_locallyLipschitzProd_closedBall hf R M
  let g : ℝ → State n → State n := fun s x ↦ f (TauCeti.radialRetraction R x) (ω s)
  have hg_car := isCaratheodoryLipschitzOn_retracted hf hab (by linarith) hM hlip hω_meas hω_bnd
  let X : ℝ → State n := hg_car.forwardSol X₀
  have hX_cont : ContinuousOn X (Set.Icc a b) := hg_car.continuousOn_forwardSol X₀
  have hX_sol : ∀ t ∈ Set.Icc a b, X t = X₀ + ∫ s in a..t, g s (X s) :=
    hg_car.forwardSol_eq_add_intervalIntegral X₀
  have hX_a : X a = X₀ := hg_car.forwardSol_initial X₀
  have hX₀_le_B : ‖X₀‖ ≤ B := by
    obtain ⟨_, hα₁, hα₂, hα₃, hc, hV_bnd, _⟩ :=
      hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact norm_le_forwardBoundAux_init hfc.choose hfc.choose_spec.choose
      hfc.choose_spec.choose_spec.choose hfc.choose_spec.choose_spec.choose_spec.choose
      hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose
      hα₁ hα₂ hα₃ hc hV_bnd X₀ M (b - a)
  have hX_stay : ∀ t ∈ Set.Icc a b, ‖X t‖ ≤ R := by
    let r_mid : ℝ := B + 1 / 2
    have hstay_mid : ∀ t ∈ Set.Icc a b, ‖X t‖ < r_mid := by
      by_contra hnot; push Not at hnot
      let S : Set ℝ := {s ∈ Set.Icc a b | r_mid ≤ ‖X s‖}
      have hS_bdd : BddBelow S := ⟨a, fun s hs ↦ hs.1.1⟩
      have hS_closed : IsClosed S :=
        hX_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let tstar : ℝ := sInf S
      have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hnot hS_bdd
      have ha_lt : a < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h ↦ by
        have := htstar_mem.2; rw [← h, hX_a] at this; dsimp only [r_mid] at this; linarith
      have hlt_ico : ∀ s ∈ Set.Ico a tstar, ‖X s‖ < r_mid := by
        intro s hs; by_contra hge
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩,
          not_lt.mp hge⟩) hs.2
      have hle_tstar : ‖X tstar‖ ≤ r_mid := by
        have hnhds_le : 𝓝[<] tstar ≤ 𝓝[Set.Icc a b] tstar :=
          nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT ha_lt)
            fun s hs ↦ ⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩)
        exact le_of_tendsto ((hX_cont.norm tstar htstar_mem.1).tendsto.mono_left hnhds_le)
          (Filter.eventually_of_mem (Ico_mem_nhdsLT ha_lt) fun s hs ↦ (hlt_ico s hs).le)
      have hsub_sol : ∀ t₁ ∈ Set.Icc a tstar, X t₁ = X a + ∫ s in a..t₁, f (X s) (ω s) := by
        intro t₁ ht₁
        rw [hX_a, hX_sol t₁ ⟨ht₁.1, ht₁.2.trans htstar_mem.1.2⟩]; congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht₁.1] at hs
        have hs_le : ‖X s‖ ≤ R := by
          rcases (hs.2.trans ht₁.2).eq_or_lt with heq | hlt_s
          · rw [heq]; dsimp only [R, r_mid] at hle_tstar ⊢; linarith
          · have h1 := (hlt_ico s ⟨hs.1, hlt_s⟩).le; dsimp only [R, r_mid] at h1 ⊢; linarith
        dsimp only [g]; rw [TauCeti.radialRetraction_of_norm_le hs_le]
      have hfb := norm_le_forwardBound_of_eq_add_intervalIntegral hf hfc htstar_mem.1.1
        (sub_le_sub_right htstar_mem.1.2 a) (by rw [hX_a])
        (hX_cont.mono (Icc_subset_Icc_right htstar_mem.1.2))
        (hω_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right htstar_mem.1.2) le_rfl))
        (fun s hs ↦ hω_bnd s ⟨hs.1, hs.2.trans htstar_mem.1.2⟩)
        hsub_sol tstar (right_mem_Icc.mpr htstar_mem.1.1)
      have := htstar_mem.2; dsimp only [B, r_mid] at hfb this; linarith
    intro t ht; have h1 := (hstay_mid t ht).le; dsimp only [R, r_mid] at h1 ⊢; linarith
  have hX_sol_f : ∀ t ∈ Set.Icc a b, X t = X₀ + ∫ s in a..t, f (X s) (ω s) := by
    intro t ht; rw [hX_sol t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp only [g]; rw [TauCeti.radialRetraction_of_norm_le (hX_stay s ⟨hs.1, hs.2.trans ht.2⟩)]
  exact ⟨X, hX_cont, hX_sol_f, fun Y hY_cont hY_sol ↦
    eqOn_of_eq_add_intervalIntegral_locallyLipschitz hf hab hY_cont hX_cont hω_meas hω_bnd
      hY_sol hX_sol_f⟩

/-- Any continuous integral solution of `X t = X a + ∫ s in a..t, f (X s) (ω s)` on `[a, b]`
(`a < b`) with continuous `ω` and `LocallyLipschitzProd f` is `C^1` on `[a, b]`. -/
theorem contDiffOn_one_of_eq_add_intervalIntegral {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) {X : ℝ → State n} {ω : ℝ → Input m}
    {a b : ℝ} (hab : a < b)
    (hX : ContinuousOn X (Set.Icc a b)) (hω : ContinuousOn ω (Set.Icc a b))
    (hsol : ∀ t ∈ Set.Icc a b, X t = X a + ∫ s in a..t, f (X s) (ω s)) :
    ContDiffOn ℝ 1 X (Set.Icc a b) := by
  let g : ℝ → State n := fun s ↦ f (X s) (ω s)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuous_uncurry_of_locallyLipschitzProd hf).comp_continuousOn (hX.prodMk hω)
  let g_ext : ℝ → State n := fun s ↦ g (Set.projIcc a b hab.le s)
  have hg_ext_cont : Continuous g_ext :=
    hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc a b hab.le s).2
  have hg_ext_eq : ∀ s ∈ Set.Icc a b, g_ext s = g s := by
    intro s hs; dsimp only [g_ext]; rw [Set.projIcc_of_mem hab.le hs]
  have hX_ext : Set.EqOn (fun u ↦ X a + ∫ s in a..u, g_ext s) X (Set.Icc a b) := by
    intro u hu; rw [hsol u hu]; dsimp only [g]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ hg_ext_eq s ?_
    rw [uIcc_of_le hu.1] at hs; exact ⟨hs.1, hs.2.trans hu.2⟩
  have hd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt X (g t) (Set.Icc a b) t := by
    intro t ht
    have hfull := (intervalIntegral.integral_hasDerivAt_right
      (hg_ext_cont.intervalIntegrable a t)
      hg_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg_ext_cont.continuousAt).const_add (X a)
    rw [hg_ext_eq t ht] at hfull
    exact hfull.hasDerivWithinAt.congr hX_ext.symm (hX_ext ht).symm
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
  exact ⟨fun t ht ↦ (hd t ht).differentiableWithinAt,
    hg_cont.congr fun t ht ↦ (hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)⟩

end CaratheodoryWellPosedness

end Papers.arxiv_2603_29119
