module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Group.Integral

/-!
# Definitions, Symmetries, and Admissible Shock Pairs for Sign-Changing Diffusivity

Foundational definitions, standing hypotheses, reflection symmetries, distributional traveling-wave
and wavefront definitions, regular semi-wavefronts, and admissible shock pairs for
$u_t = P(u)_{xx} + g(u)$ in Lean with standard axioms.

## Main declarations

- `diffusivity`, `IsConditionR`, `IsOrderedThresholds`, `IsConditionP`, `IsConditionG`.
- `barFun`, `tildeFun`, `reflectProfile`, `diffusivity_tildeFun`, `IsCondition*.tilde`.
- `IsOpenInterval`, `IsJumpPoint`, `jumpPoints`, `contLocus`, `leftLim`, `rightLim`,
  `jumpBracket`, `IsWaveProfile`.
- `IsTravelingWave`, `IsRegularTravelingWave`, `IsShockTravelingWave`,
  `IsClassicalTravelingWave`, `posDiffLocus`, `negDiffLocus`, `zeroDiffLocus`,
  `IsWavefront`, `IsWavefront10`, `IsRegularWavefront10`, `IsShockWavefront10`,
  `HasSingleJumpFromTo`, `ShiftEquiv`, `IsRegularSemiWavefrontFrom1`,
  `IsRegularSemiWavefrontFrom1To`, `IsRegularSemiWavefrontTo0`, `IsRegularSemiWavefrontTo0From`.
- `IsAdmissibleShockPair`, `admissibleInterval`, `admissibleRightInterval`, `admissibleMap`,
  `admissibleInvMap`, `exists_Icc_eq_admissibleInterval`, `contDiffOn_admissibleMap_interior`.

## Source correspondence

- Hypotheses `(R)`, `(P)`, `(g)`: `IsConditionR`, `IsOrderedThresholds`,
  `IsConditionP`, `IsConditionG`; reflections `\label{barDtildeg}`, `\label{e:cambio_variabile}`.
- Definition 3.1,
  `\label{Ipm_0}`: `IsWaveProfile`, `IsTravelingWave`, `posDiffLocus`, `negDiffLocus`,
  `zeroDiffLocus`, `IsWavefront*`, `IsRegularSemiWavefront*`.
- Definition 5.1, Proposition 5.2, Remark 5.2: `IsAdmissibleShockPair`, `admissibleInterval`,
  `admissibleMap`.

## Formalization Notes

None in the definitions and propositions formalized in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

/-! ### 1. Diffusivity, Standing Hypotheses, and Potential Monotonicity -/

/-- The diffusivity $D = P'$ on $[0, 1]$, defined via the derivative within $[0, 1]$. -/
noncomputable def diffusivity (P : ℝ → ℝ) : ℝ → ℝ := derivWithin P (Icc 0 1)
theorem diffusivity_def (P : ℝ → ℝ) : diffusivity P = derivWithin P (Icc 0 1) := rfl
@[simp, grind =] theorem diffusivity_apply (P : ℝ → ℝ) (u : ℝ) :
    diffusivity P u = derivWithin P (Icc 0 1) u := rfl
theorem diffusivity_eq_deriv_of_mem_Ioo {P : ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    diffusivity P u = deriv P u := derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)
theorem diffusivity_eq_deriv_of_differentiableAt {P : ℝ → ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ P u) : diffusivity P u = deriv P u :=
  hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
theorem contDiffOn_diffusivity {P : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) :
    ContDiffOn ℝ 1 (diffusivity P) (Icc 0 1) :=
  hP.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
theorem continuousOn_diffusivity {P : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) :
    ContinuousOn (diffusivity P) (Icc 0 1) := (contDiffOn_diffusivity hP).continuousOn
theorem hasDerivWithinAt_potential {P : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) :
    ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P (diffusivity P u) (Icc 0 1) u :=
  fun u hu ↦ ((hP.differentiableOn (by norm_num)) u hu).hasDerivWithinAt
theorem hasDerivAt_potential_of_mem_Ioo {P : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivAt P (diffusivity P u) u :=
  (hasDerivWithinAt_potential hP u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)

/-- Fundamental theorem of calculus for $P$ and `diffusivity P` across $[0, 1]$. -/
theorem integral_diffusivity_eq_sub {P : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ s in u..v, diffusivity P s = P v - P u := by
  have hsub : uIcc u v ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hu hv
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hP.continuousOn.mono hsub)
    (fun s hs ↦ ?_) ((continuousOn_diffusivity hP).mono hsub).intervalIntegrable
  exact (hasDerivAt_potential_of_mem_Ioo hP
    ⟨lt_of_le_of_lt (le_min hu.1 hv.1) hs.1, lt_of_lt_of_le hs.2 (max_le hu.2 hv.2)⟩
    ).hasDerivWithinAt

/-- Standing regularity condition: $P \in C^2([0, 1])$, $g \in C^0([0, 1])$, and both $P'$ and
$g$ have finitely many zeros in $[0, 1]$. -/
def IsConditionR (P g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 P (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
    {u ∈ Icc 0 1 | diffusivity P u = 0}.Finite ∧ {u ∈ Icc 0 1 | g u = 0}.Finite
theorem isConditionR_def (P g : ℝ → ℝ) :
    IsConditionR P g = (ContDiffOn ℝ 2 P (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      {u ∈ Icc 0 1 | diffusivity P u = 0}.Finite ∧ {u ∈ Icc 0 1 | g u = 0}.Finite) := rfl
@[simp, grind =] theorem isConditionR_iff {P g : ℝ → ℝ} :
    IsConditionR P g ↔ ContDiffOn ℝ 2 P (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      {u ∈ Icc 0 1 | diffusivity P u = 0}.Finite ∧ {u ∈ Icc 0 1 | g u = 0}.Finite := Iff.rfl

/-- Strict threshold ordering $0 < \alpha < \gamma < \beta < 1$. -/
def IsOrderedThresholds (α γ β : ℝ) : Prop := 0 < α ∧ α < γ ∧ γ < β ∧ β < 1
theorem isOrderedThresholds_def (α γ β : ℝ) :
    IsOrderedThresholds α γ β = (0 < α ∧ α < γ ∧ γ < β ∧ β < 1) := rfl
@[simp, grind =] theorem isOrderedThresholds_iff {α γ β : ℝ} :
    IsOrderedThresholds α γ β ↔ 0 < α ∧ α < γ ∧ γ < β ∧ β < 1 := Iff.rfl

/-- Forward-backward-forward diffusivity sign condition: $D > 0$ on $(0, \alpha) \cup (\beta, 1)$
and $D < 0$ on $(\alpha, \beta)$. -/
def IsConditionP (P : ℝ → ℝ) (α β : ℝ) : Prop :=
  (∀ u ∈ Ioo 0 α ∪ Ioo β 1, 0 < diffusivity P u) ∧ (∀ u ∈ Ioo α β, diffusivity P u < 0)
theorem isConditionP_def (P : ℝ → ℝ) (α β : ℝ) :
    IsConditionP P α β = ((∀ u ∈ Ioo 0 α ∪ Ioo β 1, 0 < diffusivity P u) ∧
      (∀ u ∈ Ioo α β, diffusivity P u < 0)) := rfl
@[simp, grind =] theorem isConditionP_iff {P : ℝ → ℝ} {α β : ℝ} :
    IsConditionP P α β ↔ (∀ u ∈ Ioo 0 α ∪ Ioo β 1, 0 < diffusivity P u) ∧
      (∀ u ∈ Ioo α β, diffusivity P u < 0) := Iff.rfl

/-- Bistable reaction condition: $g(0) = g(1) = 0$, $g < 0$ on $(0, \gamma)$, and $g > 0$ on
$(\gamma, 1)$. -/
def IsConditionG (g : ℝ → ℝ) (γ : ℝ) : Prop :=
  g 0 = 0 ∧ g 1 = 0 ∧ (∀ u ∈ Ioo 0 γ, g u < 0) ∧ (∀ u ∈ Ioo γ 1, 0 < g u)
theorem isConditionG_def (g : ℝ → ℝ) (γ : ℝ) :
    IsConditionG g γ =
      (g 0 = 0 ∧ g 1 = 0 ∧ (∀ u ∈ Ioo 0 γ, g u < 0) ∧ (∀ u ∈ Ioo γ 1, 0 < g u)) := rfl
@[simp, grind =] theorem isConditionG_iff {g : ℝ → ℝ} {γ : ℝ} :
    IsConditionG g γ ↔
      g 0 = 0 ∧ g 1 = 0 ∧ (∀ u ∈ Ioo 0 γ, g u < 0) ∧ (∀ u ∈ Ioo γ 1, 0 < g u) := Iff.rfl

/-- Under continuity on $[0, 1]$ and $0 < \gamma < 1$, `IsConditionG g γ` gives $g(\gamma) = 0$. -/
theorem IsConditionG.zero_at_gamma {g : ℝ → ℝ} {γ : ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hG : IsConditionG g γ) : g γ = 0 := by
  have hc := (hg.continuousAt (Icc_mem_nhds hγ0 hγ1)).tendsto
  exact le_antisymm
    (le_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Iio γ)))
      (by filter_upwards [Ioo_mem_nhdsLT hγ0] with u hu using (hG.2.2.1 u hu).le))
    (ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Ioi γ)))
      (by filter_upwards [Ioo_mem_nhdsGT hγ1] with u hu using (hG.2.2.2 u hu).le))

theorem IsConditionG.eq_zero_iff_of_mem_Icc {g : ℝ → ℝ} {γ : ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hG : IsConditionG g γ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    g u = 0 ↔ u = 0 ∨ u = γ ∨ u = 1 := by
  refine ⟨fun hgu ↦ ?_, fun h ↦ ?_⟩
  · rcases hu.1.eq_or_lt with rfl | hu0; · exact Or.inl rfl
    rcases hu.2.eq_or_lt with rfl | hu1; · exact Or.inr (Or.inr rfl)
    rcases lt_trichotomy u γ with huγ | rfl | hγu
    · exact absurd hgu (hG.2.2.1 u ⟨hu0, huγ⟩).ne
    · exact Or.inr (Or.inl rfl)
    · exact absurd hgu (hG.2.2.2 u ⟨hγu, hu1⟩).ne'
  · rcases h with rfl | rfl | rfl
    exacts [hG.1, hG.zero_at_gamma hg hγ0 hγ1, hG.2.1]

theorem IsConditionG.zero_set_Icc {g : ℝ → ℝ} {γ : ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hG : IsConditionG g γ) :
    {u ∈ Icc 0 1 | g u = 0} = {0, γ, 1} := by
  ext u; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hu, hgu⟩ ↦ (hG.eq_zero_iff_of_mem_Icc hg hγ0 hγ1 hu).mp hgu, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨left_mem_Icc.mpr zero_le_one, hG.1⟩
  · exact ⟨⟨hγ0.le, hγ1.le⟩, hG.zero_at_gamma hg hγ0 hγ1⟩
  · exact ⟨right_mem_Icc.mpr zero_le_one, hG.2.1⟩

section PotentialMonotonicity
variable {P : ℝ → ℝ} {α β : ℝ}

theorem diffusivity_alpha_eq_zero (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) : diffusivity P α = 0 := by
  have hc := ((continuousOn_diffusivity hP).continuousAt (Icc_mem_nhds hα (hαβ.trans hβ))).tendsto
  exact le_antisymm
    (le_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Ioi α)))
      (by filter_upwards [Ioo_mem_nhdsGT hαβ] with u hu using (hcondP.2 u hu).le))
    (ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Iio α)))
      (by filter_upwards [Ioo_mem_nhdsLT hα] with u hu using (hcondP.1 u (Or.inl hu)).le))
theorem diffusivity_beta_eq_zero (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) : diffusivity P β = 0 := by
  have hc := ((continuousOn_diffusivity hP).continuousAt (Icc_mem_nhds (hα.trans hαβ) hβ)).tendsto
  exact le_antisymm
    (le_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Iio β)))
      (by filter_upwards [Ioo_mem_nhdsLT hαβ] with u hu using (hcondP.2 u hu).le))
    (ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Ioi β)))
      (by filter_upwards [Ioo_mem_nhdsGT hβ] with u hu using (hcondP.1 u (Or.inr hu)).le))
private theorem diffusivity_nonneg_of_Ioo {a b : ℝ} (hab : a < b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hpos : ∀ v ∈ Ioo a b, 0 < diffusivity P v) :
    ∀ u ∈ Icc a b, 0 ≤ diffusivity P u := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1
  intro u hu
  have hne : (𝓝[Ioo a b] u).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
  exact ge_of_tendsto (((continuousOn_diffusivity hP) u (hsub hu)).tendsto.mono_left
      (nhdsWithin_mono u (Ioo_subset_Icc_self.trans hsub)))
    (eventually_nhdsWithin_of_forall fun v hv ↦ (hpos v hv).le)
theorem diffusivity_nonneg_on_Icc_zero_alpha (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    ∀ u ∈ Icc 0 α, 0 ≤ diffusivity P u :=
  diffusivity_nonneg_of_Ioo hα le_rfl (hαβ.trans hβ).le hP fun v hv ↦ hcondP.1 v (Or.inl hv)
theorem diffusivity_nonpos_on_Icc_alpha_beta (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    ∀ u ∈ Icc α β, diffusivity P u ≤ 0 := by
  have hsub : Icc α β ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hα.le hβ.le
  intro u hu
  have hne : (𝓝[Ioo α β] u).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hαβ.ne])
  exact le_of_tendsto (((continuousOn_diffusivity hP) u (hsub hu)).tendsto.mono_left
      (nhdsWithin_mono u (Ioo_subset_Icc_self.trans hsub)))
    (eventually_nhdsWithin_of_forall fun v hv ↦ (hcondP.2 v hv).le)
theorem diffusivity_nonneg_on_Icc_beta_one (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    ∀ u ∈ Icc β 1, 0 ≤ diffusivity P u :=
  diffusivity_nonneg_of_Ioo hβ (hα.trans hαβ).le le_rfl hP fun v hv ↦ hcondP.1 v (Or.inr hv)
theorem strictMonoOn_potential_Icc_zero_alpha (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) : StrictMonoOn P (Icc 0 α) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 α) (f' := diffusivity P)
    (hP.continuousOn.mono (Icc_subset_Icc_right (hαβ.trans hβ).le)) (fun u hu ↦ ?_)
    (fun u hu ↦ ?_)
  · rw [interior_Icc] at hu
    exact (hasDerivAt_potential_of_mem_Ioo hP ⟨hu.1, hu.2.trans (hαβ.trans hβ)⟩).hasDerivWithinAt
  · rw [interior_Icc] at hu; exact hcondP.1 u (Or.inl hu)
theorem strictAntiOn_potential_Icc_alpha_beta (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hβ : β < 1) (hcondP : IsConditionP P α β) : StrictAntiOn P (Icc α β) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc α β) (f' := diffusivity P)
    (hP.continuousOn.mono (Icc_subset_Icc hα.le hβ.le)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [interior_Icc] at hu
    exact (hasDerivAt_potential_of_mem_Ioo hP ⟨hα.trans hu.1, hu.2.trans hβ⟩).hasDerivWithinAt
  · rw [interior_Icc] at hu; exact hcondP.2 u hu
theorem strictMonoOn_potential_Icc_beta_one (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hcondP : IsConditionP P α β) : StrictMonoOn P (Icc β 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc β 1) (f' := diffusivity P)
    (hP.continuousOn.mono (Icc_subset_Icc_left (hα.trans hαβ).le)) (fun u hu ↦ ?_)
    (fun u hu ↦ ?_)
  · rw [interior_Icc] at hu
    exact (hasDerivAt_potential_of_mem_Ioo hP ⟨(hα.trans hαβ).trans hu.1, hu.2⟩).hasDerivWithinAt
  · rw [interior_Icc] at hu; exact hcondP.1 u (Or.inr hu)
theorem potential_beta_lt_potential_alpha (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) : P β < P α :=
  strictAntiOn_potential_Icc_alpha_beta hP hα hβ hcondP
    (left_mem_Icc.mpr hαβ.le) (right_mem_Icc.mpr hαβ.le) hαβ
theorem diffusivity_eq_zero_iff_of_mem_Ioo (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    diffusivity P u = 0 ↔ u = α ∨ u = β := by
  refine ⟨fun hDu ↦ ?_, ?_⟩
  · rcases lt_trichotomy u α with huα | rfl | hαu
    · exact absurd hDu (hcondP.1 u (Or.inl ⟨hu.1, huα⟩)).ne'
    · exact Or.inl rfl
    rcases lt_trichotomy u β with huβ | rfl | hβu
    · exact absurd hDu (hcondP.2 u ⟨hαu, huβ⟩).ne
    · exact Or.inr rfl
    · exact absurd hDu (hcondP.1 u (Or.inr ⟨hβu, hu.2⟩)).ne'
  · rintro (rfl | rfl)
    exacts [diffusivity_alpha_eq_zero hP hα hαβ hβ hcondP,
      diffusivity_beta_eq_zero hP hα hαβ hβ hcondP]
theorem diffusivity_zero_set_Ioo (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    {u ∈ Ioo (0 : ℝ) 1 | diffusivity P u = 0} = {α, β} := by
  ext u; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hu, hDu⟩ ↦ (diffusivity_eq_zero_iff_of_mem_Ioo hP hα hαβ hβ hcondP hu).mp hDu, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨⟨hα, hαβ.trans hβ⟩, diffusivity_alpha_eq_zero hP hα hαβ hβ hcondP⟩
  · exact ⟨⟨hα.trans hαβ, hβ⟩, diffusivity_beta_eq_zero hP hα hαβ hβ hcondP⟩

end PotentialMonotonicity

/-! ### 2. Dual Reflections -/

/-- Dual reflection $\bar{h}(u) := h(1 - u)$. -/
def barFun (h : ℝ → ℝ) (u : ℝ) : ℝ := h (1 - u)
theorem barFun_def (h : ℝ → ℝ) : barFun h = fun u ↦ h (1 - u) := rfl
@[simp, grind =] theorem barFun_apply (h : ℝ → ℝ) (u : ℝ) : barFun h u = h (1 - u) := rfl
@[simp] theorem barFun_barFun (h : ℝ → ℝ) : barFun (barFun h) = h := by ext u; simp [barFun]

/-- Dual negation-reflection $\tilde{h}(u) := -h(1 - u)$. -/
def tildeFun (h : ℝ → ℝ) (u : ℝ) : ℝ := -h (1 - u)
theorem tildeFun_def (h : ℝ → ℝ) : tildeFun h = fun u ↦ -h (1 - u) := rfl
@[simp, grind =] theorem tildeFun_apply (h : ℝ → ℝ) (u : ℝ) : tildeFun h u = -h (1 - u) := rfl
@[simp] theorem tildeFun_tildeFun (h : ℝ → ℝ) : tildeFun (tildeFun h) = h := by
  ext u; simp [tildeFun]

/-- Profile reflection $\psi(\xi) := 1 - \varphi(-\xi)$. -/
def reflectProfile (φ : ℝ → ℝ) (ξ : ℝ) : ℝ := 1 - φ (-ξ)
theorem reflectProfile_def (φ : ℝ → ℝ) : reflectProfile φ = fun ξ ↦ 1 - φ (-ξ) := rfl
@[simp, grind =] theorem reflectProfile_apply (φ : ℝ → ℝ) (ξ : ℝ) :
    reflectProfile φ ξ = 1 - φ (-ξ) := rfl
@[simp] theorem reflectProfile_reflectProfile (φ : ℝ → ℝ) :
    reflectProfile (reflectProfile φ) = φ := by ext ξ; simp [reflectProfile]

private theorem mapsTo_one_sub_Icc : MapsTo (fun u : ℝ ↦ 1 - u) (Icc 0 1) (Icc 0 1) :=
  fun _ hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
theorem continuousOn_barFun {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) :
    ContinuousOn (barFun h) (Icc 0 1) :=
  hh.comp (continuous_const.sub continuous_id).continuousOn mapsTo_one_sub_Icc
theorem continuousOn_tildeFun {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) :
    ContinuousOn (tildeFun h) (Icc 0 1) := (continuousOn_barFun hh).neg
theorem contDiffOn_barFun {n : ℕ∞ω} {h : ℝ → ℝ} (hh : ContDiffOn ℝ n h (Icc 0 1)) :
    ContDiffOn ℝ n (barFun h) (Icc 0 1) :=
  hh.comp (contDiff_const.sub contDiff_id).contDiffOn mapsTo_one_sub_Icc
theorem contDiffOn_tildeFun {n : ℕ∞ω} {h : ℝ → ℝ} (hh : ContDiffOn ℝ n h (Icc 0 1)) :
    ContDiffOn ℝ n (tildeFun h) (Icc 0 1) := (contDiffOn_barFun hh).neg

/-- On $[0, 1]$, `diffusivity (tildeFun P)` equals `barFun (diffusivity P)`. -/
theorem diffusivity_tildeFun {P : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) :
    ∀ u ∈ Icc (0 : ℝ) 1, diffusivity (tildeFun P) u = barFun (diffusivity P) u := by
  intro u hu
  have hP' := hasDerivWithinAt_potential hP (1 - u) (mapsTo_one_sub_Icc hu)
  have hsub : HasDerivWithinAt (fun v : ℝ ↦ 1 - v) (-1) (Icc 0 1) u :=
    ((hasDerivAt_id u).const_sub 1).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (tildeFun P) (-(diffusivity P (1 - u) * -1)) (Icc 0 1) u :=
    (hP'.comp u hsub mapsTo_one_sub_Icc).neg
  simpa [diffusivity, barFun] using hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)

theorem IsConditionR.tilde {P g : ℝ → ℝ} (hR : IsConditionR P g) :
    IsConditionR (tildeFun P) (tildeFun g) := by
  refine ⟨contDiffOn_tildeFun hR.1, continuousOn_tildeFun hR.2.1, ?_, ?_⟩
  · refine (hR.2.2.1.image (fun v : ℝ ↦ 1 - v)).subset fun u hu ↦ ⟨1 - u, ⟨mapsTo_one_sub_Icc hu.1,
      ?_⟩, sub_sub_cancel 1 u⟩
    have h2 := hu.2; rw [diffusivity_tildeFun hR.1 u hu.1, barFun_apply] at h2; exact h2
  · refine (hR.2.2.2.image (fun v : ℝ ↦ 1 - v)).subset fun u hu ↦ ⟨1 - u, ⟨mapsTo_one_sub_Icc hu.1,
      ?_⟩, sub_sub_cancel 1 u⟩
    simpa [tildeFun] using hu.2
theorem IsOrderedThresholds.tilde {α γ β : ℝ} (hord : IsOrderedThresholds α γ β) :
    IsOrderedThresholds (1 - β) (1 - γ) (1 - α) := by
  rcases hord with ⟨h1, h2, h3, h4⟩
  exact ⟨sub_pos.mpr h4, sub_lt_sub_left h3 1, sub_lt_sub_left h2 1, sub_lt_self 1 h1⟩
theorem IsConditionP.tilde {P : ℝ → ℝ} {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hcondP : IsConditionP P α β) :
    IsConditionP (tildeFun P) (1 - β) (1 - α) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hu with ⟨hu0, huβ⟩ | ⟨huα, hu1⟩
    · rw [diffusivity_tildeFun hP u ⟨hu0.le, by linarith⟩, barFun_apply]
      exact hcondP.1 (1 - u) (Or.inr ⟨by linarith, by linarith⟩)
    · rw [diffusivity_tildeFun hP u ⟨by linarith, hu1.le⟩, barFun_apply]
      exact hcondP.1 (1 - u) (Or.inl ⟨by linarith, by linarith⟩)
  · rw [diffusivity_tildeFun hP u ⟨by linarith [hu.1], by linarith [hu.2]⟩, barFun_apply]
    exact hcondP.2 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
theorem IsConditionG.tilde {g : ℝ → ℝ} {γ : ℝ} (hG : IsConditionG g γ) :
    IsConditionG (tildeFun g) (1 - γ) := by
  refine ⟨by simp [tildeFun, hG.2.1], by simp [tildeFun, hG.1], fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · simp only [tildeFun_apply, neg_lt_zero]
    exact hG.2.2.2 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · simp only [tildeFun_apply, neg_pos]
    exact hG.2.2.1 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-! ### 3. Open Intervals, Jump Points, and Wave Profiles -/

/-- An open interval in $\mathbb{R}$ is a nonempty, open, order-connected subset of $\mathbb{R}$. -/
def IsOpenInterval (I : Set ℝ) : Prop := IsOpen I ∧ I.OrdConnected ∧ I.Nonempty
theorem isOpenInterval_def (I : Set ℝ) :
    IsOpenInterval I = (IsOpen I ∧ I.OrdConnected ∧ I.Nonempty) := rfl
@[simp, grind =] theorem isOpenInterval_iff {I : Set ℝ} :
    IsOpenInterval I ↔ IsOpen I ∧ I.OrdConnected ∧ I.Nonempty := Iff.rfl
theorem IsOpenInterval.isOpen {I : Set ℝ} (hI : IsOpenInterval I) : IsOpen I := hI.1
theorem IsOpenInterval.ordConnected {I : Set ℝ} (hI : IsOpenInterval I) : I.OrdConnected := hI.2.1
theorem IsOpenInterval.nonempty {I : Set ℝ} (hI : IsOpenInterval I) : I.Nonempty := hI.2.2
theorem IsOpenInterval.isConnected {I : Set ℝ} (hI : IsOpenInterval I) : IsConnected I :=
  ⟨hI.nonempty, hI.ordConnected.isPreconnected⟩
theorem IsOpenInterval.convex {I : Set ℝ} (hI : IsOpenInterval I) : Convex ℝ I :=
  hI.ordConnected.convex
theorem IsOpenInterval.measurableSet {I : Set ℝ} (hI : IsOpenInterval I) : MeasurableSet I :=
  hI.isOpen.measurableSet
theorem isOpenInterval_univ : IsOpenInterval (univ : Set ℝ) :=
  ⟨isOpen_univ, ordConnected_univ, univ_nonempty⟩
theorem isOpenInterval_Ioo {a b : ℝ} (hab : a < b) : IsOpenInterval (Ioo a b) :=
  ⟨isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.mpr hab⟩
theorem isOpenInterval_Iio (a : ℝ) : IsOpenInterval (Iio a) :=
  ⟨isOpen_Iio, ordConnected_Iio, nonempty_Iio⟩
theorem isOpenInterval_Ioi (a : ℝ) : IsOpenInterval (Ioi a) :=
  ⟨isOpen_Ioi, ordConnected_Ioi, nonempty_Ioi⟩
theorem IsOpenInterval.neg {I : Set ℝ} (hI : IsOpenInterval I) : IsOpenInterval (-I) :=
  ⟨hI.1.neg, ⟨fun _ hx _ hy _ hz ↦ hI.2.1.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩,
    hI.2.2.neg⟩
theorem IsOpenInterval.preimage_sub_const {I : Set ℝ} (hI : IsOpenInterval I) (τ : ℝ) :
    IsOpenInterval ((fun ξ : ℝ ↦ ξ - τ) ⁻¹' I) := by
  refine ⟨hI.1.preimage (continuous_id.sub continuous_const),
    ⟨fun _ hx _ hy _ hz ↦ hI.2.1.out hx hy ⟨sub_le_sub_right hz.1 τ, sub_le_sub_right hz.2 τ⟩⟩, ?_⟩
  obtain ⟨ξ, hξ⟩ := hI.2.2; exact ⟨ξ + τ, by simpa using hξ⟩

/-- $\xi_0$ is a jump point of $f$ if both one-sided limits exist, are finite, and differ. -/
def IsJumpPoint (f : ℝ → ℝ) (ξ₀ : ℝ) : Prop :=
  ∃ l r : ℝ, l ≠ r ∧ Tendsto f (𝓝[<] ξ₀) (𝓝 l) ∧ Tendsto f (𝓝[>] ξ₀) (𝓝 r)
theorem isJumpPoint_def (f : ℝ → ℝ) (ξ₀ : ℝ) : IsJumpPoint f ξ₀ =
    (∃ l r : ℝ, l ≠ r ∧ Tendsto f (𝓝[<] ξ₀) (𝓝 l) ∧ Tendsto f (𝓝[>] ξ₀) (𝓝 r)) := rfl
@[simp, grind =] theorem isJumpPoint_iff {f : ℝ → ℝ} {ξ₀ : ℝ} : IsJumpPoint f ξ₀ ↔
    ∃ l r : ℝ, l ≠ r ∧ Tendsto f (𝓝[<] ξ₀) (𝓝 l) ∧ Tendsto f (𝓝[>] ξ₀) (𝓝 r) := Iff.rfl

/-- The set $I_s$ of jump points of $f$ in $I$. -/
def jumpPoints (I : Set ℝ) (f : ℝ → ℝ) : Set ℝ := {ξ ∈ I | IsJumpPoint f ξ}
theorem jumpPoints_def (I : Set ℝ) (f : ℝ → ℝ) :
    jumpPoints I f = {ξ ∈ I | IsJumpPoint f ξ} := rfl
@[simp, grind =] theorem mem_jumpPoints_iff {I : Set ℝ} {f : ℝ → ℝ} {ξ : ℝ} :
    ξ ∈ jumpPoints I f ↔ ξ ∈ I ∧ IsJumpPoint f ξ := Iff.rfl

/-- The continuity locus $I_* := I \setminus I_s$ of $f$ in $I$. -/
def contLocus (I : Set ℝ) (f : ℝ → ℝ) : Set ℝ := I \ jumpPoints I f
theorem contLocus_def (I : Set ℝ) (f : ℝ → ℝ) : contLocus I f = I \ jumpPoints I f := rfl
@[simp, grind =] theorem mem_contLocus_iff {I : Set ℝ} {f : ℝ → ℝ} {ξ : ℝ} :
    ξ ∈ contLocus I f ↔ ξ ∈ I ∧ ¬ IsJumpPoint f ξ := by simp [contLocus, jumpPoints]

/-- The left-hand limit $f(\xi_0^-)$ via `limUnder (𝓝[<] ξ₀) f`. -/
noncomputable def leftLim (f : ℝ → ℝ) (ξ₀ : ℝ) : ℝ := limUnder (𝓝[<] ξ₀) f
theorem leftLim_def (f : ℝ → ℝ) (ξ₀ : ℝ) : leftLim f ξ₀ = limUnder (𝓝[<] ξ₀) f := rfl
@[simp, grind =] theorem leftLim_apply (f : ℝ → ℝ) (ξ₀ : ℝ) :
    leftLim f ξ₀ = limUnder (𝓝[<] ξ₀) f := rfl

/-- The right-hand limit $f(\xi_0^+)$ via `limUnder (𝓝[>] ξ₀) f`. -/
noncomputable def rightLim (f : ℝ → ℝ) (ξ₀ : ℝ) : ℝ := limUnder (𝓝[>] ξ₀) f
theorem rightLim_def (f : ℝ → ℝ) (ξ₀ : ℝ) : rightLim f ξ₀ = limUnder (𝓝[>] ξ₀) f := rfl
@[simp, grind =] theorem rightLim_apply (f : ℝ → ℝ) (ξ₀ : ℝ) :
    rightLim f ξ₀ = limUnder (𝓝[>] ξ₀) f := rfl

/-- The jump bracket $[f(\xi_0)] := f(\xi_0^+) - f(\xi_0^-)$. -/
noncomputable def jumpBracket (f : ℝ → ℝ) (ξ₀ : ℝ) : ℝ := rightLim f ξ₀ - leftLim f ξ₀
theorem jumpBracket_def (f : ℝ → ℝ) (ξ₀ : ℝ) :
    jumpBracket f ξ₀ = rightLim f ξ₀ - leftLim f ξ₀ := rfl
@[simp, grind =] theorem jumpBracket_apply (f : ℝ → ℝ) (ξ₀ : ℝ) :
    jumpBracket f ξ₀ = rightLim f ξ₀ - leftLim f ξ₀ := rfl

theorem leftLim_eq_of_tendsto {f : ℝ → ℝ} {ξ₀ l : ℝ} (hl : Tendsto f (𝓝[<] ξ₀) (𝓝 l)) :
    leftLim f ξ₀ = l := hl.limUnder_eq
theorem rightLim_eq_of_tendsto {f : ℝ → ℝ} {ξ₀ r : ℝ} (hr : Tendsto f (𝓝[>] ξ₀) (𝓝 r)) :
    rightLim f ξ₀ = r := hr.limUnder_eq
theorem tendsto_leftLim_of_isJumpPoint {f : ℝ → ℝ} {ξ₀ : ℝ} (h : IsJumpPoint f ξ₀) :
    Tendsto f (𝓝[<] ξ₀) (𝓝 (leftLim f ξ₀)) := by
  obtain ⟨l, _, _, hl, _⟩ := h; rwa [leftLim_eq_of_tendsto hl]
theorem tendsto_rightLim_of_isJumpPoint {f : ℝ → ℝ} {ξ₀ : ℝ} (h : IsJumpPoint f ξ₀) :
    Tendsto f (𝓝[>] ξ₀) (𝓝 (rightLim f ξ₀)) := by
  obtain ⟨_, r, _, _, hr⟩ := h; rwa [rightLim_eq_of_tendsto hr]
theorem leftLim_ne_rightLim_of_isJumpPoint {f : ℝ → ℝ} {ξ₀ : ℝ} (h : IsJumpPoint f ξ₀) :
    leftLim f ξ₀ ≠ rightLim f ξ₀ := by
  obtain ⟨l, r, hne, hl, hr⟩ := h; rwa [leftLim_eq_of_tendsto hl, rightLim_eq_of_tendsto hr]

private theorem tendsto_sub_const_nhdsLT (ξ₀ τ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ξ - τ) (𝓝[<] ξ₀) (𝓝[<] (ξ₀ - τ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.sub continuous_const).continuousWithinAt,
    eventually_nhdsWithin_of_forall fun _ h ↦ sub_lt_sub_right h τ⟩
private theorem tendsto_sub_const_nhdsGT (ξ₀ τ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ξ - τ) (𝓝[>] ξ₀) (𝓝[>] (ξ₀ - τ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.sub continuous_const).continuousWithinAt,
    eventually_nhdsWithin_of_forall fun _ h ↦ sub_lt_sub_right h τ⟩
private theorem tendsto_add_const_nhdsLT (ξ₀ τ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ξ + τ) (𝓝[<] (ξ₀ - τ)) (𝓝[<] ξ₀) := by
  rw [tendsto_nhdsWithin_iff]
  have hc : ContinuousAt (fun ξ : ℝ ↦ ξ + τ) (ξ₀ - τ) :=
    (continuous_id.add continuous_const).continuousAt
  rw [ContinuousAt, sub_add_cancel] at hc
  exact ⟨hc.mono_left (nhdsWithin_le_nhds (s := Iio (ξ₀ - τ))),
    eventually_nhdsWithin_of_forall fun _ h ↦ lt_sub_iff_add_lt.mp h⟩
private theorem tendsto_add_const_nhdsGT (ξ₀ τ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ξ + τ) (𝓝[>] (ξ₀ - τ)) (𝓝[>] ξ₀) := by
  rw [tendsto_nhdsWithin_iff]
  have hc : ContinuousAt (fun ξ : ℝ ↦ ξ + τ) (ξ₀ - τ) :=
    (continuous_id.add continuous_const).continuousAt
  rw [ContinuousAt, sub_add_cancel] at hc
  exact ⟨hc.mono_left (nhdsWithin_le_nhds (s := Ioi (ξ₀ - τ))),
    eventually_nhdsWithin_of_forall fun _ h ↦ sub_lt_iff_lt_add.mp h⟩
private theorem tendsto_neg_nhdsLT (a : ℝ) : Tendsto (fun ξ : ℝ ↦ -ξ) (𝓝[<] (-a)) (𝓝[>] a) := by
  rw [tendsto_nhdsWithin_iff]
  have hc : ContinuousAt (fun ξ : ℝ ↦ -ξ) (-a) := continuous_neg.continuousAt
  rw [ContinuousAt, neg_neg] at hc
  exact ⟨hc.mono_left (nhdsWithin_le_nhds (s := Iio (-a))),
    eventually_nhdsWithin_of_forall fun _ h ↦ lt_neg.mp h⟩
private theorem tendsto_neg_nhdsGT (a : ℝ) : Tendsto (fun ξ : ℝ ↦ -ξ) (𝓝[>] a) (𝓝[<] (-a)) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousWithinAt,
    eventually_nhdsWithin_of_forall fun _ h ↦ neg_lt_neg h⟩

/-- Admissible wave profile on $I$: valued in $[0, 1]$, finitely many jump points in $I$,
continuous on $I_*$, and left-continuous on $I$. -/
def IsWaveProfile (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ ξ ∈ I, φ ξ ∈ Icc 0 1) ∧ (jumpPoints I φ).Finite ∧
    (∀ ξ ∈ contLocus I φ, ContinuousAt φ ξ) ∧ (∀ ξ ∈ I, Tendsto φ (𝓝[<] ξ) (𝓝 (φ ξ)))
theorem isWaveProfile_def (I : Set ℝ) (φ : ℝ → ℝ) :
    IsWaveProfile I φ = ((∀ ξ ∈ I, φ ξ ∈ Icc 0 1) ∧ (jumpPoints I φ).Finite ∧
      (∀ ξ ∈ contLocus I φ, ContinuousAt φ ξ) ∧ (∀ ξ ∈ I, Tendsto φ (𝓝[<] ξ) (𝓝 (φ ξ)))) := rfl
@[simp, grind =] theorem isWaveProfile_iff {I : Set ℝ} {φ : ℝ → ℝ} :
    IsWaveProfile I φ ↔ (∀ ξ ∈ I, φ ξ ∈ Icc 0 1) ∧ (jumpPoints I φ).Finite ∧
      (∀ ξ ∈ contLocus I φ, ContinuousAt φ ξ) ∧ (∀ ξ ∈ I, Tendsto φ (𝓝[<] ξ) (𝓝 (φ ξ))) :=
  Iff.rfl
theorem IsWaveProfile.isOpen_contLocus {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsWaveProfile I φ)
    (hI : IsOpen I) : IsOpen (contLocus I φ) := hI.sdiff hφ.2.1.isClosed
theorem IsWaveProfile.continuousOn_contLocus {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsWaveProfile I φ) :
    ContinuousOn φ (contLocus I φ) := fun ξ hξ ↦ (hφ.2.2.1 ξ hξ).continuousWithinAt

/-- If $h$ is continuous on $[0, 1]$ and $\varphi$ is a wave profile on open $I$, then
$h \circ \varphi$ is locally integrable on $I$. -/
theorem IsWaveProfile.locallyIntegrableOn_comp {I : Set ℝ} {φ h : ℝ → ℝ}
    (hφ : IsWaveProfile I φ) (hI : IsOpen I) (hh : ContinuousOn h (Icc 0 1)) :
    LocallyIntegrableOn (h ∘ φ) I volume := by
  have haesm_U : AEStronglyMeasurable (h ∘ φ) (volume.restrict (contLocus I φ)) :=
    (hh.comp hφ.continuousOn_contLocus fun _ hξ ↦ hφ.1 _ hξ.1).aestronglyMeasurable
      (hφ.isOpen_contLocus hI).measurableSet
  have hI_eq : I = contLocus I φ ∪ jumpPoints I φ := by
    classical
    ext ξ; simp only [contLocus, jumpPoints, mem_union, Set.mem_sdiff, mem_ofPred_eq]
    exact ⟨fun h1 ↦ if h2 : IsJumpPoint φ ξ then Or.inr ⟨h1, h2⟩ else Or.inl ⟨h1,
      fun h3 ↦ h2 h3.2⟩, by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1⟩
  have hdisj : Disjoint (contLocus I φ) (jumpPoints I φ) := by
    rw [contLocus]; exact disjoint_sdiff_self_left
  have hrestrict : volume.restrict I = volume.restrict (contLocus I φ) := by
    conv_lhs => rw [hI_eq]
    rw [Measure.restrict_union hdisj hφ.2.1.isClosed.measurableSet,
      Measure.restrict_eq_zero.mpr (hφ.2.1.countable.measure_zero volume), add_zero]
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hh.norm
  rw [locallyIntegrableOn_iff hI.isLocallyClosed]; intro k hk hk_cpt
  have haesm_ind : AEStronglyMeasurable (I.indicator (h ∘ φ)) volume :=
    (aestronglyMeasurable_indicator_iff hI.measurableSet).mpr (hrestrict ▸ haesm_U)
  refine (Measure.integrableOn_of_bounded hk_cpt.measure_lt_top.ne haesm_ind (M := C) ?_).congr_fun
    (fun ξ hξ ↦ indicator_of_mem (hk hξ) _) hk_cpt.isClosed.measurableSet
  refine ae_restrict_of_forall_mem hk_cpt.isClosed.measurableSet fun ξ hξ ↦ ?_
  rw [indicator_of_mem (hk hξ)]; exact hC (mem_image_of_mem _ (hφ.1 ξ (hk hξ)))

theorem IsWaveProfile.locallyIntegrableOn {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsWaveProfile I φ)
    (hI : IsOpen I) : LocallyIntegrableOn φ I volume :=
  hφ.locallyIntegrableOn_comp hI continuousOn_id

theorem IsWaveProfile.jumpPoints_eq_empty_iff_continuousOn {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsWaveProfile I φ) (hI : IsOpen I) : jumpPoints I φ = ∅ ↔ ContinuousOn φ I := by
  refine ⟨fun h ↦ (by rw [contLocus, h, sdiff_empty] : contLocus I φ = I) ▸
      hφ.continuousOn_contLocus, fun h ↦ ?_⟩
  ext ξ; simp only [mem_jumpPoints_iff, mem_empty_iff_false, iff_false, not_and]
  intro hξ ⟨_, _, hne, hl, hr⟩
  have hc := (h.continuousAt (hI.mem_nhds hξ)).tendsto
  exact hne ((tendsto_nhds_unique hl (hc.mono_left (nhdsWithin_le_nhds (s := Iio ξ)))).trans
    (tendsto_nhds_unique hr (hc.mono_left (nhdsWithin_le_nhds (s := Ioi ξ)))).symm)

theorem IsWaveProfile.leftLim_eq_self {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsWaveProfile I φ)
    {ξ : ℝ} (hξ : ξ ∈ I) : leftLim φ ξ = φ ξ := (hφ.2.2.2 ξ hξ).limUnder_eq

/-- Two wave profiles on an open set $I$ that agree a.e. on $I$ agree everywhere on $I$. -/
theorem IsWaveProfile.eqOn_of_ae_eq {I : Set ℝ} {φ₁ φ₂ : ℝ → ℝ} (hI : IsOpen I)
    (hφ₁ : IsWaveProfile I φ₁) (hφ₂ : IsWaveProfile I φ₂)
    (hae : φ₁ =ᵐ[volume.restrict I] φ₂) : EqOn φ₁ φ₂ I := by
  intro ξ hξ; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ hξ
  have hfreq : ∃ᶠ x in 𝓝[<] ξ, φ₁ x = φ₂ x := by
    rw [frequently_iff]; intro U hU
    obtain ⟨a, ha, haU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
    set b := max a (ξ - δ); have hbξ : b < ξ := max_lt ha (sub_lt_self ξ hδ)
    have hsub_I : Ioo b ξ ⊆ I := fun x hx ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hx.2], by linarith [le_max_right a (ξ - δ), hx.1]⟩
    have hnull : volume {x | ¬(x ∈ I → φ₁ x = φ₂ x)} = 0 :=
      ae_iff.mp ((ae_restrict_iff' hI.measurableSet).mp hae)
    by_contra hnone; push Not at hnone
    have hle : volume (Ioo b ξ) ≤ volume {x | ¬(x ∈ I → φ₁ x = φ₂ x)} :=
      measure_mono fun x hx h ↦ hnone x (haU ⟨(le_max_left a (ξ - δ)).trans_lt hx.1, hx.2⟩)
        (h (hsub_I hx))
    rw [hnull] at hle
    exact (by simp [Real.volume_Ioo, hbξ] : (0 : ENNReal) < volume (Ioo b ξ)).not_ge hle
  by_contra hne
  obtain ⟨U₁, U₂, hU₁o, hU₂o, h1U₁, h2U₂, hdisj⟩ := t2_separation hne
  exact hfreq (by filter_upwards [(hφ₁.2.2.2 ξ hξ) (hU₁o.mem_nhds h1U₁),
    (hφ₂.2.2.2 ξ hξ) (hU₂o.mem_nhds h2U₂)] with x h1 h2 heq using
      hdisj.le_bot ⟨h1, heq ▸ h2⟩)

theorem IsWaveProfile.eqOn_of_eqOn_contLocus {I : Set ℝ} {φ₁ φ₂ : ℝ → ℝ} (hI : IsOpen I)
    (hφ₁ : IsWaveProfile I φ₁) (hφ₂ : IsWaveProfile I φ₂)
    (heq : EqOn φ₁ φ₂ (contLocus I φ₁ ∩ contLocus I φ₂)) : EqOn φ₁ φ₂ I := by
  refine hφ₁.eqOn_of_ae_eq hI hφ₂ ?_; rw [EventuallyEq, ae_restrict_iff' hI.measurableSet]
  have hnull : volume (jumpPoints I φ₁ ∪ jumpPoints I φ₂) = 0 :=
    (hφ₁.2.1.union hφ₂.2.1).countable.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ξ hξ_not hξI
  exact heq ⟨⟨hξI, fun h ↦ hξ_not (Or.inl h)⟩, ⟨hξI, fun h ↦ hξ_not (Or.inr h)⟩⟩

private theorem isWaveProfile_of_rightLim {I : Set ℝ} {φ : ℝ → ℝ}
    (hrng : ∀ ξ ∈ I, φ ξ ∈ Icc 0 1) (hfin : (jumpPoints I φ).Finite)
    (hleft : ∀ ξ ∈ I, Tendsto φ (𝓝[<] ξ) (𝓝 (φ ξ)))
    (hright : ∀ ξ ∈ I, ∃ r, Tendsto φ (𝓝[>] ξ) (𝓝 r)) : IsWaveProfile I φ := by
  refine ⟨hrng, hfin, fun ξ hξ ↦ ?_, hleft⟩; rw [mem_contLocus_iff] at hξ
  obtain ⟨r, hr⟩ := hright ξ hξ.1
  have hlr : φ ξ = r := by by_contra hne; exact hξ.2 ⟨φ ξ, r, hne, hleft ξ hξ.1, hr⟩
  rw [← hlr] at hr; exact continuousAt_iff_continuous_left'_right'.mpr ⟨hleft ξ hξ.1, hr⟩

private theorem exists_Ioo_right_subset {I : Set ℝ} (hI : IsOpen I) {ξ : ℝ} (hξ : ξ ∈ I) :
    ∃ δ > 0, Ioo ξ (ξ + δ) ⊆ I := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI ξ hξ
  refine ⟨δ, hδ, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem IsWaveProfile.of_monotoneOn {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I)
    (hrng : ∀ ξ ∈ I, φ ξ ∈ Icc 0 1) (hmono : MonotoneOn φ I)
    (hfin : (jumpPoints I φ).Finite) (hleft : ∀ ξ ∈ I, Tendsto φ (𝓝[<] ξ) (𝓝 (φ ξ))) :
    IsWaveProfile I φ := by
  refine isWaveProfile_of_rightLim hrng hfin hleft fun ξ hξ ↦ ?_
  obtain ⟨δ, hδ, hsubR⟩ := exists_Ioo_right_subset hI hξ
  exact ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr (lt_add_of_pos_right ξ hδ))
    (hmono.mono hsubR) ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (hrng x (hsubR hx)).1⟩⟩

theorem IsWaveProfile.of_antitoneOn {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I)
    (hrng : ∀ ξ ∈ I, φ ξ ∈ Icc 0 1) (hanti : AntitoneOn φ I)
    (hfin : (jumpPoints I φ).Finite) (hleft : ∀ ξ ∈ I, Tendsto φ (𝓝[<] ξ) (𝓝 (φ ξ))) :
    IsWaveProfile I φ := by
  refine isWaveProfile_of_rightLim hrng hfin hleft fun ξ hξ ↦ ?_
  obtain ⟨δ, hδ, hsubR⟩ := exists_Ioo_right_subset hI hξ
  exact ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr (lt_add_of_pos_right ξ hδ))
    (hanti.mono hsubR) ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (hrng x (hsubR hx)).2⟩⟩

theorem IsWaveProfile.of_monotone_or_antitone {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I)
    (hrng : ∀ ξ ∈ I, φ ξ ∈ Icc 0 1) (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    (hfin : (jumpPoints I φ).Finite) (hleft : ∀ ξ ∈ I, Tendsto φ (𝓝[<] ξ) (𝓝 (φ ξ))) :
    IsWaveProfile I φ :=
  hmono.elim (fun h ↦ IsWaveProfile.of_monotoneOn hI hrng h hfin hleft)
    (fun h ↦ IsWaveProfile.of_antitoneOn hI hrng h hfin hleft)

/-! ### 4. Traveling Waves, Diffusivity Loci, Wavefronts, and Semi-Wavefronts -/

/-- Weak traveling-wave solution on an open interval $I$ with speed $c$ and profile $\varphi$. -/
def IsTravelingWave (P g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsOpenInterval I ∧ IsWaveProfile I φ ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
      ∫ ξ, P (φ ξ) * iteratedDeriv 2 ψ ξ = c * (∫ ξ, φ ξ * deriv ψ ξ) - ∫ ξ, g (φ ξ) * ψ ξ
theorem isTravelingWave_def (P g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsTravelingWave P g I c φ = (IsOpenInterval I ∧ IsWaveProfile I φ ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
        ∫ ξ, P (φ ξ) * iteratedDeriv 2 ψ ξ =
          c * (∫ ξ, φ ξ * deriv ψ ξ) - ∫ ξ, g (φ ξ) * ψ ξ) := rfl
@[simp, grind =] theorem isTravelingWave_iff {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsTravelingWave P g I c φ ↔ IsOpenInterval I ∧ IsWaveProfile I φ ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
        ∫ ξ, P (φ ξ) * iteratedDeriv 2 ψ ξ =
          c * (∫ ξ, φ ξ * deriv ψ ξ) - ∫ ξ, g (φ ξ) * ψ ξ := Iff.rfl

private theorem iteratedDeriv_two_of_notMem_tsupport {ψ : ℝ → ℝ} {ξ : ℝ}
    (hξ : ξ ∉ tsupport ψ) : iteratedDeriv 2 ψ ξ = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_of_notMem_tsupport fun h ↦ hξ (tsupport_deriv_subset h)

theorem isTravelingWave_iff_setIntegral {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsTravelingWave P g I c φ ↔ IsOpenInterval I ∧ IsWaveProfile I φ ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
        ∫ ξ in I, P (φ ξ) * iteratedDeriv 2 ψ ξ =
          c * (∫ ξ in I, φ ξ * deriv ψ ξ) - ∫ ξ in I, g (φ ξ) * ψ ξ := by
  have heq : ∀ {ψ : ℝ → ℝ}, tsupport ψ ⊆ I →
      (∫ ξ in I, P (φ ξ) * iteratedDeriv 2 ψ ξ = ∫ ξ, P (φ ξ) * iteratedDeriv 2 ψ ξ) ∧
      (∫ ξ in I, φ ξ * deriv ψ ξ = ∫ ξ, φ ξ * deriv ψ ξ) ∧
      (∫ ξ in I, g (φ ξ) * ψ ξ = ∫ ξ, g (φ ξ) * ψ ξ) := fun hψI ↦
    ⟨setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
        rw [iteratedDeriv_two_of_notMem_tsupport fun h ↦ hξ (hψI h), mul_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
        rw [deriv_of_notMem_tsupport fun h ↦ hξ (hψI h), mul_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hξ (hψI h), mul_zero]⟩
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun ψ hd hs hI ↦ ?_⟩, fun h ↦ ⟨h.1, h.2.1, fun ψ hd hs hI ↦ ?_⟩⟩
  · rw [(heq hI).1, (heq hI).2.1, (heq hI).2.2]; exact h.2.2 ψ hd hs hI
  · rw [← (heq hI).1, ← (heq hI).2.1, ← (heq hI).2.2]; exact h.2.2 ψ hd hs hI

theorem isTravelingWave_iff_testFunction {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hI : IsOpenInterval I) :
    IsTravelingWave P g I c φ ↔ IsWaveProfile I φ ∧ ∀ ψ : 𝓓(⟨I, hI.1⟩, ℝ),
      ∫ ξ, P (φ ξ) * iteratedDeriv 2 ψ ξ =
        c * (∫ ξ, φ ξ * deriv ψ ξ) - ∫ ξ, g (φ ξ) * ψ ξ :=
  ⟨fun h ↦ ⟨h.2.1, fun ψ ↦ h.2.2 ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset⟩,
    fun h ↦ ⟨hI, h.1, fun ψ hd hs hI' ↦ h.2 ⟨ψ, hd, hs, hI'⟩⟩⟩

/-- Regular traveling-wave solution: traveling-wave solution continuous on $I$. -/
def IsRegularTravelingWave (P g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsTravelingWave P g I c φ ∧ ContinuousOn φ I
theorem isRegularTravelingWave_def (P g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsRegularTravelingWave P g I c φ = (IsTravelingWave P g I c φ ∧ ContinuousOn φ I) := rfl
@[simp, grind =] theorem isRegularTravelingWave_iff {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} :
    IsRegularTravelingWave P g I c φ ↔ IsTravelingWave P g I c φ ∧ ContinuousOn φ I := Iff.rfl

/-- Shock traveling-wave solution: traveling-wave solution discontinuous on $I$. -/
def IsShockTravelingWave (P g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsTravelingWave P g I c φ ∧ ¬ ContinuousOn φ I
theorem isShockTravelingWave_def (P g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsShockTravelingWave P g I c φ = (IsTravelingWave P g I c φ ∧ ¬ ContinuousOn φ I) := rfl
@[simp, grind =] theorem isShockTravelingWave_iff {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} :
    IsShockTravelingWave P g I c φ ↔ IsTravelingWave P g I c φ ∧ ¬ ContinuousOn φ I := Iff.rfl
theorem isShockTravelingWave_iff_nonempty_jumpPoints {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} :
    IsShockTravelingWave P g I c φ ↔ IsTravelingWave P g I c φ ∧ (jumpPoints I φ).Nonempty :=
  ⟨fun h ↦ ⟨h.1, nonempty_iff_ne_empty.mpr fun hemp ↦
      h.2 ((h.1.2.1.jumpPoints_eq_empty_iff_continuousOn h.1.1.1).mp hemp)⟩,
    fun h ↦ ⟨h.1, fun hc ↦ h.2.ne_empty
      ((h.1.2.1.jumpPoints_eq_empty_iff_continuousOn h.1.1.1).mpr hc)⟩⟩

/-- Classical traveling-wave solution on $I$. -/
def IsClassicalTravelingWave (P g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsOpenInterval I ∧ (∀ ξ ∈ I, φ ξ ∈ Icc 0 1) ∧ DifferentiableOn ℝ φ I ∧
    (∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval (deriv (P ∘ φ)) a b) ∧
    (∀ᵐ ξ ∂volume.restrict I, iteratedDeriv 2 (P ∘ φ) ξ + c * deriv φ ξ + g (φ ξ) = 0)
theorem isClassicalTravelingWave_def (P g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsClassicalTravelingWave P g I c φ =
      (IsOpenInterval I ∧ (∀ ξ ∈ I, φ ξ ∈ Icc 0 1) ∧ DifferentiableOn ℝ φ I ∧
        (∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval (deriv (P ∘ φ)) a b) ∧
        (∀ᵐ ξ ∂volume.restrict I,
          iteratedDeriv 2 (P ∘ φ) ξ + c * deriv φ ξ + g (φ ξ) = 0)) := rfl
@[simp, grind =] theorem isClassicalTravelingWave_iff {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} :
    IsClassicalTravelingWave P g I c φ ↔
      IsOpenInterval I ∧ (∀ ξ ∈ I, φ ξ ∈ Icc 0 1) ∧ DifferentiableOn ℝ φ I ∧
        (∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval (deriv (P ∘ φ)) a b) ∧
        (∀ᵐ ξ ∂volume.restrict I,
          iteratedDeriv 2 (P ∘ φ) ξ + c * deriv φ ξ + g (φ ξ) = 0) := Iff.rfl

theorem IsTravelingWave.mono {P g : ℝ → ℝ} {I J : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsTravelingWave P g I c φ) (hJ : IsOpenInterval J) (hJI : J ⊆ I) :
    IsTravelingWave P g J c φ :=
  ⟨hJ, ⟨fun ξ hξ ↦ htw.2.1.1 ξ (hJI hξ),
    htw.2.1.2.1.subset fun _ hξ ↦ ⟨hJI hξ.1, hξ.2⟩,
    fun ξ hξ ↦ htw.2.1.2.2.1 ξ (mem_contLocus_iff.mpr ⟨hJI hξ.1, (mem_contLocus_iff.mp hξ).2⟩),
    fun ξ hξ ↦ htw.2.1.2.2.2 ξ (hJI hξ)⟩,
    fun ψ hd hs hψJ ↦ htw.2.2 ψ hd hs (hψJ.trans hJI)⟩
theorem IsRegularTravelingWave.mono {P g : ℝ → ℝ} {I J : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsRegularTravelingWave P g I c φ) (hJ : IsOpenInterval J) (hJI : J ⊆ I) :
    IsRegularTravelingWave P g J c φ := ⟨htw.1.mono hJ hJI, htw.2.mono hJI⟩

private theorem isJumpPoint_comp_sub_const_iff {φ : ℝ → ℝ} {ξ₀ τ : ℝ} :
    IsJumpPoint (fun ξ ↦ φ (ξ - τ)) ξ₀ ↔ IsJumpPoint φ (ξ₀ - τ) := by
  refine ⟨fun ⟨l, r, hne, hl, hr⟩ ↦ ⟨l, r, hne, ?_, ?_⟩,
    fun ⟨l, r, hne, hl, hr⟩ ↦ ⟨l, r, hne, hl.comp (tendsto_sub_const_nhdsLT ξ₀ τ),
      hr.comp (tendsto_sub_const_nhdsGT ξ₀ τ)⟩⟩
  · simpa [Function.comp_def, add_sub_cancel_right] using hl.comp (tendsto_add_const_nhdsLT ξ₀ τ)
  · simpa [Function.comp_def, add_sub_cancel_right] using hr.comp (tendsto_add_const_nhdsGT ξ₀ τ)

private theorem tsupport_comp_add_const {ψ : ℝ → ℝ} (τ : ℝ) :
    tsupport (fun η : ℝ ↦ ψ (η + τ)) = (fun η : ℝ ↦ η + τ) ⁻¹' tsupport ψ := by
  have hs : Function.support (fun η : ℝ ↦ ψ (η + τ)) =
      (fun η : ℝ ↦ η + τ) ⁻¹' Function.support ψ := by ext η; simp [Function.mem_support]
  rw [tsupport, hs]; exact ((Homeomorph.addRight τ).preimage_closure _).symm

private theorem tsupport_comp_neg {ψ : ℝ → ℝ} : tsupport (fun η : ℝ ↦ ψ (-η)) = -tsupport ψ := by
  have hs : Function.support (fun η : ℝ ↦ ψ (-η)) =
      (fun η : ℝ ↦ -η) ⁻¹' Function.support ψ := by ext η; simp [Function.mem_support]
  rw [tsupport, hs]; exact ((Homeomorph.neg ℝ).preimage_closure _).symm

/-- Translation invariance of traveling-wave solutions on an open interval $I$. -/
theorem IsTravelingWave.comp_sub_const {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsTravelingWave P g I c φ) (τ : ℝ) :
    IsTravelingWave P g ((fun ξ : ℝ ↦ ξ - τ) ⁻¹' I) c (fun ξ ↦ φ (ξ - τ)) := by
  set I' := (fun ξ : ℝ ↦ ξ - τ) ⁻¹' I
  refine ⟨htw.1.preimage_sub_const τ, ⟨fun ξ hξ ↦ htw.2.1.1 (ξ - τ) hξ, ?_,
    fun ξ hξ ↦ ?_, fun ξ hξ ↦ (htw.2.1.2.2.2 (ξ - τ) hξ).comp (tendsto_sub_const_nhdsLT ξ τ)⟩,
    fun ψ hψd hψs hψI' ↦ ?_⟩
  · refine (htw.2.1.2.1.image (fun x : ℝ ↦ x + τ)).subset fun ξ hξ ↦
      ⟨ξ - τ, ⟨hξ.1, isJumpPoint_comp_sub_const_iff.mp hξ.2⟩, sub_add_cancel ξ τ⟩
  · rw [mem_contLocus_iff, isJumpPoint_comp_sub_const_iff] at hξ
    exact ContinuousAt.comp (g := φ) (f := fun x : ℝ ↦ x - τ)
      (htw.2.1.2.2.1 (ξ - τ) (mem_contLocus_iff.mpr hξ))
      (continuous_id.sub continuous_const).continuousAt
  · let ψ₀ : ℝ → ℝ := fun η ↦ ψ (η + τ)
    have hψ₀s : HasCompactSupport ψ₀ := by
      rw [HasCompactSupport, tsupport_comp_add_const]
      exact (Homeomorph.addRight τ).isCompact_preimage.mpr hψs
    have hψ₀I : tsupport ψ₀ ⊆ I := fun η hη ↦ by
      rw [tsupport_comp_add_const] at hη; simpa [I', add_sub_cancel_right] using hψI' hη
    have h1 : ∫ ξ, P (φ (ξ - τ)) * iteratedDeriv 2 ψ ξ =
        ∫ η, P (φ η) * iteratedDeriv 2 ψ₀ η := by
      rw [← integral_sub_right_eq_self (fun η ↦ P (φ η) * iteratedDeriv 2 ψ₀ η) τ]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        simp only [ψ₀, iteratedDeriv_comp_add_const, sub_add_cancel])
    have h2 : ∫ ξ, φ (ξ - τ) * deriv ψ ξ = ∫ η, φ η * deriv ψ₀ η := by
      rw [← integral_sub_right_eq_self (fun η ↦ φ η * deriv ψ₀ η) τ]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        simp only [ψ₀, deriv_comp_add_const, sub_add_cancel])
    have h3 : ∫ ξ, g (φ (ξ - τ)) * ψ ξ = ∫ η, g (φ η) * ψ₀ η := by
      rw [← integral_sub_right_eq_self (fun η ↦ g (φ η) * ψ₀ η) τ]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp only [ψ₀, sub_add_cancel])
    dsimp only; rw [h1, h2, h3]
    exact htw.2.2 ψ₀ (hψd.comp (contDiff_id.add contDiff_const)) hψ₀s hψ₀I

theorem IsTravelingWave.comp_sub_const_univ {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsTravelingWave P g univ c φ) (τ : ℝ) :
    IsTravelingWave P g univ c (fun ξ ↦ φ (ξ - τ)) := by simpa using htw.comp_sub_const τ
theorem IsRegularTravelingWave.comp_sub_const {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsRegularTravelingWave P g I c φ) (τ : ℝ) :
    IsRegularTravelingWave P g ((fun ξ : ℝ ↦ ξ - τ) ⁻¹' I) c (fun ξ ↦ φ (ξ - τ)) :=
  ⟨htw.1.comp_sub_const τ,
    htw.2.comp (continuous_id.sub continuous_const).continuousOn (mapsTo_preimage _ I)⟩
theorem IsRegularTravelingWave.comp_sub_const_univ {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsRegularTravelingWave P g univ c φ) (τ : ℝ) :
    IsRegularTravelingWave P g univ c (fun ξ ↦ φ (ξ - τ)) :=
  ⟨htw.1.comp_sub_const_univ τ,
    htw.2.comp (continuous_id.sub continuous_const).continuousOn (mapsTo_univ _ _)⟩

private theorem integral_deriv_eq_zero_of_hasCompactSupport {F : ℝ → ℝ}
    (hFd : ContDiff ℝ 1 F) (hFs : HasCompactSupport F) : ∫ x : ℝ, deriv F x = 0 := by
  obtain ⟨R, hR⟩ := hFs.isBounded.subset_ball (0 : ℝ); set M := max R 0 + 1
  have hM_out : ∀ x, x ∉ Ioo (-M) M → x ∉ tsupport F := fun x hx hmem ↦ by
    have hx' := abs_lt.mp (mem_ball_zero_iff.mp (hR hmem))
    have hRM : R < M := (le_max_left R 0).trans_lt (lt_add_one (max R 0))
    exact hx ⟨by linarith, by linarith⟩
  have heq : ∫ x : ℝ, deriv F x = ∫ x in Ioc (-M) M, deriv F x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-M) M) fun x hx ↦
      deriv_of_notMem_tsupport (hM_out x fun hIoo ↦ hx ⟨hIoo.1, hIoo.2.le⟩)).symm
  rw [heq, ← intervalIntegral.integral_of_le (by linarith [le_max_right R 0]),
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (hFd.differentiable (by simp)).differentiableAt)
      ((hFd.continuous_deriv le_rfl).intervalIntegrable (-M) M),
    image_eq_zero_of_notMem_tsupport (hM_out M (by simp)),
    image_eq_zero_of_notMem_tsupport (hM_out (-M) (by simp)), sub_self]

private theorem integral_iteratedDeriv_two_eq_zero {ψ : ℝ → ℝ} (hψd : ContDiff ℝ ∞ ψ)
    (hψs : HasCompactSupport ψ) : ∫ ξ, iteratedDeriv 2 ψ ξ = 0 := by
  have hderiv : (fun ξ ↦ iteratedDeriv 2 ψ ξ) = deriv (deriv ψ) := by
    ext ξ; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hderiv]; exact integral_deriv_eq_zero_of_hasCompactSupport
    ((contDiff_infty_iff_deriv.mp hψd).2.of_le (by simp : (1 : ℕ∞) ≤ ∞)) hψs.deriv

/-- Characterization of constant traveling-wave solutions on an open interval $I$. -/
theorem isTravelingWave_const_iff {P g : ℝ → ℝ} {I : Set ℝ} {c u₀ : ℝ} (hI : IsOpenInterval I) :
    IsTravelingWave P g I c (fun _ ↦ u₀) ↔ u₀ ∈ Icc 0 1 ∧ g u₀ = 0 := by
  refine ⟨fun htw ↦ ?_, fun ⟨hu₀, hgu₀⟩ ↦ ?_⟩
  · obtain ⟨ξ₀, hξ₀⟩ := hI.2.2; refine ⟨htw.2.1.1 ξ₀ hξ₀, ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI.1 ξ₀ hξ₀
    let b : ContDiffBump ξ₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
    let ψ : ℝ → ℝ := b.normed volume
    have hψI : tsupport ψ ⊆ I := by
      rw [b.tsupport_normed_eq]; have hb : b.rOut = r / 2 := rfl; rw [hb]
      exact fun x hx ↦ hball (Metric.mem_closedBall.mp hx |>.trans_lt (by linarith))
    have hw := htw.2.2 ψ b.contDiff_normed b.hasCompactSupport_normed hψI; dsimp only at hw
    rw [integral_const_mul,
      integral_iteratedDeriv_two_eq_zero b.contDiff_normed b.hasCompactSupport_normed, mul_zero,
      integral_const_mul, integral_deriv_eq_zero_of_hasCompactSupport
        (b.contDiff_normed.of_le (by simp : (1 : ℕ∞) ≤ ∞)) b.hasCompactSupport_normed,
      mul_zero, mul_zero, zero_sub, integral_const_mul, b.integral_normed, mul_one] at hw
    exact neg_eq_zero.mp hw.symm
  · refine ⟨hI, ⟨fun _ _ ↦ hu₀, ?_, fun _ _ ↦ continuousAt_const,
        fun _ _ ↦ tendsto_const_nhds⟩, fun ψ hψd hψs _ ↦ ?_⟩
    · have hemp : jumpPoints I (fun _ ↦ u₀) = ∅ := by
        ext ξ; simp only [mem_jumpPoints_iff, mem_empty_iff_false, iff_false, not_and]
        intro _ ⟨_, _, hne, hl, hr⟩
        exact hne ((tendsto_nhds_unique hl tendsto_const_nhds).trans
          (tendsto_nhds_unique hr tendsto_const_nhds).symm)
      simp [hemp]
    · dsimp only
      rw [integral_const_mul, integral_iteratedDeriv_two_eq_zero hψd hψs, mul_zero,
        integral_const_mul, integral_deriv_eq_zero_of_hasCompactSupport
          (hψd.of_le (by simp : (1 : ℕ∞) ≤ ∞)) hψs, mul_zero, mul_zero, hgu₀]; simp

theorem isRegularTravelingWave_const_iff {P g : ℝ → ℝ} {I : Set ℝ} {c u₀ : ℝ}
    (hI : IsOpenInterval I) (hu₀ : u₀ ∈ Icc 0 1) :
    IsRegularTravelingWave P g I c (fun _ ↦ u₀) ↔ g u₀ = 0 := by
  rw [isRegularTravelingWave_iff, isTravelingWave_const_iff hI]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hu₀, h⟩, continuousOn_const⟩⟩

/-- Space-state reflection symmetry for regular traveling-wave solutions. -/
theorem IsRegularTravelingWave.reflect {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (htw : IsRegularTravelingWave P g I c φ) :
    IsRegularTravelingWave (tildeFun P) (tildeFun g) (-I) (-c) (reflectProfile φ) := by
  have hI_neg := htw.1.1.neg
  have hcont : ContinuousOn (reflectProfile φ) (-I) :=
    continuousOn_const.sub (htw.2.comp continuous_neg.continuousOn fun _ hξ ↦ hξ)
  have hprof : IsWaveProfile (-I) (reflectProfile φ) := by
    have hjp : jumpPoints (-I) (reflectProfile φ) = ∅ := by
      ext ξ; simp only [mem_jumpPoints_iff, mem_empty_iff_false, iff_false, not_and]
      intro hξ ⟨_, _, hne, hl, hr⟩
      have hca := (hcont.continuousAt (hI_neg.1.mem_nhds hξ)).tendsto
      exact hne ((tendsto_nhds_unique hl (hca.mono_left (nhdsWithin_le_nhds (s := Iio ξ)))).trans
        (tendsto_nhds_unique hr (hca.mono_left (nhdsWithin_le_nhds (s := Ioi ξ)))).symm)
    refine ⟨fun ξ hξ ↦ ⟨sub_nonneg.mpr (htw.1.2.1.1 (-ξ) hξ).2,
        sub_le_self 1 (htw.1.2.1.1 (-ξ) hξ).1⟩, by rw [hjp]; exact finite_empty,
      fun ξ hξ ↦ hcont.continuousAt (hI_neg.1.mem_nhds hξ.1),
      fun ξ hξ ↦ (hcont.continuousAt (hI_neg.1.mem_nhds hξ)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio ξ))⟩
  refine ⟨⟨hI_neg, hprof, fun ψ hψd hψs hψI ↦ ?_⟩, hcont⟩
  let ψ₀ : ℝ → ℝ := fun η ↦ ψ (-η)
  have hψ₀d : ContDiff ℝ ∞ ψ₀ := hψd.comp contDiff_neg
  have hψ₀s : HasCompactSupport ψ₀ := by
    rw [HasCompactSupport, tsupport_comp_neg]; exact IsCompact.neg hψs
  have hψ₀I : tsupport ψ₀ ⊆ I := fun η hη ↦ by rw [tsupport_comp_neg] at hη; simpa using hψI hη
  have hL : ∫ ξ, tildeFun P (reflectProfile φ ξ) * iteratedDeriv 2 ψ ξ =
      -∫ η, P (φ η) * iteratedDeriv 2 ψ₀ η := by
    rw [← integral_neg, ← integral_neg_eq_self]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ by
      simp [ψ₀, tildeFun, reflectProfile, iteratedDeriv_comp_neg])
  have hR2 : ∫ ξ, tildeFun g (reflectProfile φ ξ) * ψ ξ = -∫ η, g (φ η) * ψ₀ η := by
    rw [← integral_neg, ← integral_neg_eq_self]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ by simp [tildeFun, reflectProfile, ψ₀])
  have hint_deriv : Integrable (fun η : ℝ ↦ deriv ψ₀ η) :=
    (contDiff_infty_iff_deriv.mp hψ₀d).2.continuous.integrable_of_hasCompactSupport hψ₀s.deriv
  have hint_phi : Integrable (fun η : ℝ ↦ φ η * deriv ψ₀ η) := by
    let ψ₁ : 𝓓(⟨I, htw.1.1.1⟩, ℝ) := ⟨deriv ψ₀, (contDiff_infty_iff_deriv.mp hψ₀d).2,
      hψ₀s.deriv, tsupport_deriv_subset.trans hψ₀I⟩
    simpa [ψ₁, mul_comm] using ψ₁.integrable_smul (htw.1.2.1.locallyIntegrableOn htw.1.1.1)
  have hR1 : (-c) * (∫ ξ, reflectProfile φ ξ * deriv ψ ξ) =
      -(c * (∫ η, φ η * deriv ψ₀ η)) := by
    rw [← integral_neg_eq_self (fun ξ ↦ reflectProfile φ ξ * deriv ψ ξ) volume]
    have hcongr : (fun η : ℝ ↦ reflectProfile φ (-η) * deriv ψ (-η)) =
        fun η ↦ -(deriv ψ₀ η - φ η * deriv ψ₀ η) := by
      ext η; have hd : deriv ψ₀ η = -deriv ψ (-η) := deriv_comp_neg ψ η
      simp only [reflectProfile, neg_neg, hd]; ring
    rw [hcongr, integral_neg, integral_sub hint_deriv hint_phi,
      integral_deriv_eq_zero_of_hasCompactSupport
        (hψ₀d.of_le (by simp : (1 : ℕ∞) ≤ ∞)) hψ₀s, zero_sub]; ring
  rw [hL, hR1, hR2, htw.1.2.2 ψ₀ hψ₀d hψ₀s hψ₀I]; ring

theorem isRegularTravelingWave_reflect_iff {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsRegularTravelingWave P g I c φ ↔
      IsRegularTravelingWave (tildeFun P) (tildeFun g) (-I) (-c) (reflectProfile φ) :=
  ⟨IsRegularTravelingWave.reflect, fun h ↦ by simpa using h.reflect⟩

/-- The positive diffusivity locus $I_+ := \{\xi \in I_* : D(\varphi(\xi)) > 0\}$. -/
def posDiffLocus (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  {ξ ∈ contLocus I φ | 0 < diffusivity P (φ ξ)}
theorem posDiffLocus_def (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    posDiffLocus P I φ = {ξ ∈ contLocus I φ | 0 < diffusivity P (φ ξ)} := rfl
@[simp, grind =] theorem mem_posDiffLocus_iff {P : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {ξ : ℝ} :
    ξ ∈ posDiffLocus P I φ ↔ ξ ∈ contLocus I φ ∧ 0 < diffusivity P (φ ξ) := Iff.rfl

/-- The negative diffusivity locus $I_- := \{\xi \in I_* : D(\varphi(\xi)) < 0\}$. -/
def negDiffLocus (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  {ξ ∈ contLocus I φ | diffusivity P (φ ξ) < 0}
theorem negDiffLocus_def (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    negDiffLocus P I φ = {ξ ∈ contLocus I φ | diffusivity P (φ ξ) < 0} := rfl
@[simp, grind =] theorem mem_negDiffLocus_iff {P : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {ξ : ℝ} :
    ξ ∈ negDiffLocus P I φ ↔ ξ ∈ contLocus I φ ∧ diffusivity P (φ ξ) < 0 := Iff.rfl

/-- The degenerate diffusivity locus $I_0 := \{\xi \in I_* : D(\varphi(\xi)) = 0\}$. -/
def zeroDiffLocus (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  {ξ ∈ contLocus I φ | diffusivity P (φ ξ) = 0}
theorem zeroDiffLocus_def (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    zeroDiffLocus P I φ = {ξ ∈ contLocus I φ | diffusivity P (φ ξ) = 0} := rfl
@[simp, grind =] theorem mem_zeroDiffLocus_iff {P : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {ξ : ℝ} :
    ξ ∈ zeroDiffLocus P I φ ↔ ξ ∈ contLocus I φ ∧ diffusivity P (φ ξ) = 0 := Iff.rfl

private theorem tendsto_diffusivity_comp_of_mem_contLocus {P : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hI : IsOpen I) (hφ : IsWaveProfile I φ)
    {ξ : ℝ} (hξ : ξ ∈ contLocus I φ) :
    Tendsto (fun x ↦ diffusivity P (φ x)) (𝓝 ξ) (𝓝 (diffusivity P (φ ξ))) := by
  refine (continuousOn_diffusivity hP _ (hφ.1 ξ hξ.1)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(hφ.2.2.1 ξ hξ).tendsto, ?_⟩)
  filter_upwards [hI.mem_nhds hξ.1] with x hx using hφ.1 x hx

theorem isOpen_posDiffLocus {P : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hφ : IsWaveProfile I φ) (hP : ContDiffOn ℝ 2 P (Icc 0 1)) :
    IsOpen (posDiffLocus P I φ) := by
  rw [isOpen_iff_mem_nhds]; intro ξ hξ
  filter_upwards [(hφ.isOpen_contLocus hI).mem_nhds hξ.1,
    (tendsto_diffusivity_comp_of_mem_contLocus hP hI hφ hξ.1) (Ioi_mem_nhds hξ.2)] with x h1 h2
  exact ⟨h1, h2⟩

theorem isOpen_negDiffLocus {P : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsOpen I) (hφ : IsWaveProfile I φ) (hP : ContDiffOn ℝ 2 P (Icc 0 1)) :
    IsOpen (negDiffLocus P I φ) := by
  rw [isOpen_iff_mem_nhds]; intro ξ hξ
  filter_upwards [(hφ.isOpen_contLocus hI).mem_nhds hξ.1,
    (tendsto_diffusivity_comp_of_mem_contLocus hP hI hφ hξ.1) (Iio_mem_nhds hξ.2)] with x h1 h2
  exact ⟨h1, h2⟩

theorem disjoint_posDiffLocus_negDiffLocus (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    Disjoint (posDiffLocus P I φ) (negDiffLocus P I φ) :=
  disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans h2.2).false
theorem disjoint_posDiffLocus_zeroDiffLocus (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    Disjoint (posDiffLocus P I φ) (zeroDiffLocus P I φ) :=
  disjoint_left.mpr fun _ h1 h2 ↦ h1.2.ne' h2.2
theorem disjoint_negDiffLocus_zeroDiffLocus (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    Disjoint (negDiffLocus P I φ) (zeroDiffLocus P I φ) :=
  disjoint_left.mpr fun _ h1 h2 ↦ h1.2.ne h2.2

theorem posDiffLocus_union_negDiffLocus_union_zeroDiffLocus (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    posDiffLocus P I φ ∪ negDiffLocus P I φ ∪ zeroDiffLocus P I φ = contLocus I φ := by
  ext ξ; simp only [mem_union, mem_posDiffLocus_iff, mem_negDiffLocus_iff, mem_zeroDiffLocus_iff]
  refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun hξ ↦ ?_⟩
  rcases lt_trichotomy (diffusivity P (φ ξ)) 0 with hlt | heq | hgt
  · exact Or.inl (Or.inr ⟨hξ, hlt⟩)
  · exact Or.inr ⟨hξ, heq⟩
  · exact Or.inl (Or.inl ⟨hξ, hgt⟩)

/-- A global wavefront is a non-constant monotone or antitone global traveling-wave solution whose
asymptotic limits at $\mp \infty$ are zeros of $g$ in $[0, 1]$. -/
def IsWavefront (P g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsTravelingWave P g univ c φ ∧ (Monotone φ ∨ Antitone φ) ∧ (∃ ξ₁ ξ₂, φ ξ₁ ≠ φ ξ₂) ∧
    (∃ u_neg u_pos, u_neg ∈ Icc 0 1 ∧ u_pos ∈ Icc 0 1 ∧ g u_neg = 0 ∧ g u_pos = 0 ∧
      Tendsto φ atBot (𝓝 u_neg) ∧ Tendsto φ atTop (𝓝 u_pos))
theorem isWavefront_def (P g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsWavefront P g c φ = (IsTravelingWave P g univ c φ ∧ (Monotone φ ∨ Antitone φ) ∧
      (∃ ξ₁ ξ₂, φ ξ₁ ≠ φ ξ₂) ∧ (∃ u_neg u_pos, u_neg ∈ Icc 0 1 ∧ u_pos ∈ Icc 0 1 ∧
        g u_neg = 0 ∧ g u_pos = 0 ∧ Tendsto φ atBot (𝓝 u_neg) ∧
        Tendsto φ atTop (𝓝 u_pos))) := rfl
@[simp, grind =] theorem isWavefront_iff {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsWavefront P g c φ ↔ IsTravelingWave P g univ c φ ∧ (Monotone φ ∨ Antitone φ) ∧
      (∃ ξ₁ ξ₂, φ ξ₁ ≠ φ ξ₂) ∧ (∃ u_neg u_pos, u_neg ∈ Icc 0 1 ∧ u_pos ∈ Icc 0 1 ∧
        g u_neg = 0 ∧ g u_pos = 0 ∧ Tendsto φ atBot (𝓝 u_neg) ∧
        Tendsto φ atTop (𝓝 u_pos)) := Iff.rfl

/-- A global wavefront connecting $\varphi(-\infty) = 1$ to $\varphi(+\infty) = 0$. -/
def IsWavefront10 (P g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsTravelingWave P g univ c φ ∧ (Monotone φ ∨ Antitone φ) ∧
    Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0)
theorem isWavefront10_def (P g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsWavefront10 P g c φ = (IsTravelingWave P g univ c φ ∧ (Monotone φ ∨ Antitone φ) ∧
      Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0)) := rfl
@[simp, grind =] theorem isWavefront10_iff {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsWavefront10 P g c φ ↔ IsTravelingWave P g univ c φ ∧ (Monotone φ ∨ Antitone φ) ∧
      Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0) := Iff.rfl

theorem IsWavefront10.antitone {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsWavefront10 P g c φ) : Antitone φ := by
  rcases hwf.2.1 with hmono | hanti
  · exfalso
    obtain ⟨a, ha⟩ := eventually_atBot.mp (hwf.2.2.1 (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)))
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hwf.2.2.2 (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ((ha (min a b) (min_le_left a b)).trans_le (hmono min_le_max)).not_gt
      (hb (max a b) (le_max_right a b))
  · exact hanti

theorem IsWavefront10.isWavefront {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsWavefront10 P g c φ) (hg0 : g 0 = 0) (hg1 : g 1 = 0) : IsWavefront P g c φ := by
  obtain ⟨ξ₁, hξ₁⟩ := (hwf.2.2.1.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).exists
  obtain ⟨ξ₂, hξ₂⟩ := (hwf.2.2.2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨hwf.1, hwf.2.1, ⟨ξ₂, ξ₁, (lt_trans hξ₂ hξ₁).ne⟩, 1, 0,
    right_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one, hg1, hg0, hwf.2.2.1, hwf.2.2.2⟩

/-- A regular wavefront connecting $1$ to $0$. -/
def IsRegularWavefront10 (P g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsWavefront10 P g c φ ∧ Continuous φ
theorem isRegularWavefront10_def (P g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsRegularWavefront10 P g c φ = (IsWavefront10 P g c φ ∧ Continuous φ) := rfl
@[simp, grind =] theorem isRegularWavefront10_iff {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsRegularWavefront10 P g c φ ↔ IsWavefront10 P g c φ ∧ Continuous φ := Iff.rfl
theorem IsRegularWavefront10.isRegularTravelingWave {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsRegularWavefront10 P g c φ) : IsRegularTravelingWave P g univ c φ :=
  ⟨hwf.1.1, hwf.2.continuousOn⟩

/-- A shock wavefront connecting $1$ to $0$. -/
def IsShockWavefront10 (P g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsWavefront10 P g c φ ∧ ¬ Continuous φ
theorem isShockWavefront10_def (P g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsShockWavefront10 P g c φ = (IsWavefront10 P g c φ ∧ ¬ Continuous φ) := rfl
@[simp, grind =] theorem isShockWavefront10_iff {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsShockWavefront10 P g c φ ↔ IsWavefront10 P g c φ ∧ ¬ Continuous φ := Iff.rfl
theorem IsShockWavefront10.isShockTravelingWave {P g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) : IsShockTravelingWave P g univ c φ :=
  ⟨hwf.1.1, fun hcont ↦ hwf.2 (continuousOn_univ.mp hcont)⟩

/-- $\varphi$ has a single jump in $\mathbb{R}$ from $\varphi_r$ (left) to $\varphi_\ell$
(right). -/
def HasSingleJumpFromTo (φ : ℝ → ℝ) (φ_r φ_l : ℝ) : Prop :=
  ∃ ξ_s : ℝ, jumpPoints univ φ = {ξ_s} ∧ leftLim φ ξ_s = φ_r ∧ rightLim φ ξ_s = φ_l
theorem hasSingleJumpFromTo_def (φ : ℝ → ℝ) (φ_r φ_l : ℝ) :
    HasSingleJumpFromTo φ φ_r φ_l =
      (∃ ξ_s : ℝ, jumpPoints univ φ = {ξ_s} ∧ leftLim φ ξ_s = φ_r ∧ rightLim φ ξ_s = φ_l) := rfl
@[simp, grind =] theorem hasSingleJumpFromTo_iff {φ : ℝ → ℝ} {φ_r φ_l : ℝ} :
    HasSingleJumpFromTo φ φ_r φ_l ↔
      ∃ ξ_s : ℝ, jumpPoints univ φ = {ξ_s} ∧ leftLim φ ξ_s = φ_r ∧ rightLim φ ξ_s = φ_l := Iff.rfl

/-- Horizontal shift equivalence of profiles. -/
def ShiftEquiv (φ₁ φ₂ : ℝ → ℝ) : Prop := ∃ τ : ℝ, ∀ ξ : ℝ, φ₂ ξ = φ₁ (ξ - τ)
theorem shiftEquiv_def (φ₁ φ₂ : ℝ → ℝ) :
    ShiftEquiv φ₁ φ₂ = (∃ τ : ℝ, ∀ ξ : ℝ, φ₂ ξ = φ₁ (ξ - τ)) := rfl
@[simp, grind =] theorem shiftEquiv_iff {φ₁ φ₂ : ℝ → ℝ} :
    ShiftEquiv φ₁ φ₂ ↔ ∃ τ : ℝ, ∀ ξ : ℝ, φ₂ ξ = φ₁ (ξ - τ) := Iff.rfl

theorem equivalence_shiftEquiv : Equivalence ShiftEquiv where
  refl φ := ⟨0, fun ξ ↦ by simp⟩
  symm := fun ⟨τ, h⟩ ↦ ⟨-τ, fun ξ ↦ by simpa [sub_neg_eq_add] using (h (ξ + τ)).symm⟩
  trans := fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ ↦
    ⟨τ₁ + τ₂, fun ξ ↦ by rw [h₂ ξ, h₁ (ξ - τ₂)]; congr 1; ring⟩

/-- Regular semi-wavefront from $1$ on $(-\infty, a)$. -/
def IsRegularSemiWavefrontFrom1 (P g : ℝ → ℝ) (a c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsRegularTravelingWave P g (Iio a) c φ ∧ (MonotoneOn φ (Iio a) ∨ AntitoneOn φ (Iio a)) ∧
    (∃ ξ₁ ∈ Iio a, ∃ ξ₂ ∈ Iio a, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atBot (𝓝 1)
theorem isRegularSemiWavefrontFrom1_def (P g : ℝ → ℝ) (a c : ℝ) (φ : ℝ → ℝ) :
    IsRegularSemiWavefrontFrom1 P g a c φ = (IsRegularTravelingWave P g (Iio a) c φ ∧
      (MonotoneOn φ (Iio a) ∨ AntitoneOn φ (Iio a)) ∧
      (∃ ξ₁ ∈ Iio a, ∃ ξ₂ ∈ Iio a, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atBot (𝓝 1)) := rfl
@[simp, grind =] theorem isRegularSemiWavefrontFrom1_iff {P g : ℝ → ℝ} {a c : ℝ} {φ : ℝ → ℝ} :
    IsRegularSemiWavefrontFrom1 P g a c φ ↔ IsRegularTravelingWave P g (Iio a) c φ ∧
      (MonotoneOn φ (Iio a) ∨ AntitoneOn φ (Iio a)) ∧
      (∃ ξ₁ ∈ Iio a, ∃ ξ₂ ∈ Iio a, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atBot (𝓝 1) := Iff.rfl

theorem IsRegularSemiWavefrontFrom1.antitoneOn {P g : ℝ → ℝ} {a c : ℝ} {φ : ℝ → ℝ}
    (hsw : IsRegularSemiWavefrontFrom1 P g a c φ) : AntitoneOn φ (Iio a) := by
  rcases hsw.2.1 with hmono | hanti
  · exfalso
    have hconst : ∀ ξ ∈ Iio a, φ ξ = 1 := fun ξ hξ ↦ le_antisymm (hsw.1.1.2.1.1 ξ hξ).2
      (le_of_tendsto hsw.2.2.2 (by
        filter_upwards [eventually_le_atBot ξ] with η hη using hmono (hη.trans_lt hξ) hξ hη))
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hne⟩ := hsw.2.2.1
    exact hne ((hconst ξ₁ hξ₁).trans (hconst ξ₂ hξ₂).symm)
  · exact hanti

/-- Regular semi-wavefront from $1$ to $\sigma$ on $(-\infty, a)$. -/
def IsRegularSemiWavefrontFrom1To (P g : ℝ → ℝ) (a σ c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsRegularSemiWavefrontFrom1 P g a c φ ∧ Tendsto φ (𝓝[<] a) (𝓝 σ)
theorem isRegularSemiWavefrontFrom1To_def (P g : ℝ → ℝ) (a σ c : ℝ) (φ : ℝ → ℝ) :
    IsRegularSemiWavefrontFrom1To P g a σ c φ =
      (IsRegularSemiWavefrontFrom1 P g a c φ ∧ Tendsto φ (𝓝[<] a) (𝓝 σ)) := rfl
@[simp, grind =] theorem isRegularSemiWavefrontFrom1To_iff {P g : ℝ → ℝ} {a σ c : ℝ}
    {φ : ℝ → ℝ} :
    IsRegularSemiWavefrontFrom1To P g a σ c φ ↔
      IsRegularSemiWavefrontFrom1 P g a c φ ∧ Tendsto φ (𝓝[<] a) (𝓝 σ) := Iff.rfl

/-- Regular semi-wavefront to $0$ on $(a, \infty)$. -/
def IsRegularSemiWavefrontTo0 (P g : ℝ → ℝ) (a c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsRegularTravelingWave P g (Ioi a) c φ ∧ (MonotoneOn φ (Ioi a) ∨ AntitoneOn φ (Ioi a)) ∧
    (∃ ξ₁ ∈ Ioi a, ∃ ξ₂ ∈ Ioi a, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atTop (𝓝 0)
theorem isRegularSemiWavefrontTo0_def (P g : ℝ → ℝ) (a c : ℝ) (φ : ℝ → ℝ) :
    IsRegularSemiWavefrontTo0 P g a c φ = (IsRegularTravelingWave P g (Ioi a) c φ ∧
      (MonotoneOn φ (Ioi a) ∨ AntitoneOn φ (Ioi a)) ∧
      (∃ ξ₁ ∈ Ioi a, ∃ ξ₂ ∈ Ioi a, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atTop (𝓝 0)) := rfl
@[simp, grind =] theorem isRegularSemiWavefrontTo0_iff {P g : ℝ → ℝ} {a c : ℝ} {φ : ℝ → ℝ} :
    IsRegularSemiWavefrontTo0 P g a c φ ↔ IsRegularTravelingWave P g (Ioi a) c φ ∧
      (MonotoneOn φ (Ioi a) ∨ AntitoneOn φ (Ioi a)) ∧
      (∃ ξ₁ ∈ Ioi a, ∃ ξ₂ ∈ Ioi a, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atTop (𝓝 0) := Iff.rfl

theorem IsRegularSemiWavefrontTo0.antitoneOn {P g : ℝ → ℝ} {a c : ℝ} {φ : ℝ → ℝ}
    (hsw : IsRegularSemiWavefrontTo0 P g a c φ) : AntitoneOn φ (Ioi a) := by
  rcases hsw.2.1 with hmono | hanti
  · exfalso
    have hconst : ∀ ξ ∈ Ioi a, φ ξ = 0 := fun ξ hξ ↦ le_antisymm
      (ge_of_tendsto hsw.2.2.2 (by
        filter_upwards [eventually_ge_atTop ξ] with η hη using
          hmono hξ (hξ.trans_le hη) hη))
      (hsw.1.1.2.1.1 ξ hξ).1
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hne⟩ := hsw.2.2.1
    exact hne ((hconst ξ₁ hξ₁).trans (hconst ξ₂ hξ₂).symm)
  · exact hanti

/-- Regular semi-wavefront to $0$ from $\sigma$ on $(a, \infty)$. -/
def IsRegularSemiWavefrontTo0From (P g : ℝ → ℝ) (a σ c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsRegularSemiWavefrontTo0 P g a c φ ∧ Tendsto φ (𝓝[>] a) (𝓝 σ)
theorem isRegularSemiWavefrontTo0From_def (P g : ℝ → ℝ) (a σ c : ℝ) (φ : ℝ → ℝ) :
    IsRegularSemiWavefrontTo0From P g a σ c φ =
      (IsRegularSemiWavefrontTo0 P g a c φ ∧ Tendsto φ (𝓝[>] a) (𝓝 σ)) := rfl
@[simp, grind =] theorem isRegularSemiWavefrontTo0From_iff {P g : ℝ → ℝ} {a σ c : ℝ}
    {φ : ℝ → ℝ} :
    IsRegularSemiWavefrontTo0From P g a σ c φ ↔
      IsRegularSemiWavefrontTo0 P g a c φ ∧ Tendsto φ (𝓝[>] a) (𝓝 σ) := Iff.rfl

private theorem monotoneOn_reflect_iff {φ : ℝ → ℝ} {a : ℝ} :
    MonotoneOn φ (Ioi a) ↔ MonotoneOn (reflectProfile φ) (Iio (-a)) := by
  refine ⟨fun h x hx y hy hxy ↦
      sub_le_sub_left (h (lt_neg.mp hy) (lt_neg.mp hx) (neg_le_neg hxy)) 1,
    fun h x hx y hy hxy ↦ ?_⟩
  have hxy' := h (neg_lt_neg hy) (neg_lt_neg hx) (neg_le_neg hxy)
  simp only [reflectProfile_apply, neg_neg] at hxy'; linarith
private theorem antitoneOn_reflect_iff {φ : ℝ → ℝ} {a : ℝ} :
    AntitoneOn φ (Ioi a) ↔ AntitoneOn (reflectProfile φ) (Iio (-a)) := by
  refine ⟨fun h x hx y hy hxy ↦
      sub_le_sub_left (h (lt_neg.mp hy) (lt_neg.mp hx) (neg_le_neg hxy)) 1,
    fun h x hx y hy hxy ↦ ?_⟩
  have hxy' := h (neg_lt_neg hy) (neg_lt_neg hx) (neg_le_neg hxy)
  simp only [reflectProfile_apply, neg_neg] at hxy'; linarith
private theorem tendsto_reflect_atBot_iff {φ : ℝ → ℝ} :
    Tendsto φ atTop (𝓝 0) ↔ Tendsto (reflectProfile φ) atBot (𝓝 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · change Tendsto (fun ξ ↦ 1 - φ (-ξ)) atBot (𝓝 1)
    simpa using (tendsto_const_nhds.sub (h.comp tendsto_neg_atBot_atTop) :
      Tendsto (fun ξ ↦ 1 - φ (-ξ)) atBot (𝓝 (1 - 0)))
  · simpa [reflectProfile] using (tendsto_const_nhds.sub (h.comp tendsto_neg_atTop_atBot) :
      Tendsto (fun ξ ↦ 1 - reflectProfile φ (-ξ)) atTop (𝓝 (1 - 1)))
private theorem tendsto_reflect_nhdsLT_iff {φ : ℝ → ℝ} {a σ : ℝ} :
    Tendsto φ (𝓝[>] a) (𝓝 σ) ↔ Tendsto (reflectProfile φ) (𝓝[<] (-a)) (𝓝 (1 - σ)) := by
  refine ⟨fun h ↦ tendsto_const_nhds.sub (h.comp (tendsto_neg_nhdsLT a)), fun h ↦ ?_⟩
  simpa [reflectProfile] using (tendsto_const_nhds.sub (h.comp (tendsto_neg_nhdsGT a)) :
    Tendsto (fun ξ ↦ 1 - reflectProfile φ (-ξ)) (𝓝[>] a) (𝓝 (1 - (1 - σ))))
theorem isRegularSemiWavefrontTo0_iff_reflect {P g : ℝ → ℝ} {a c : ℝ} {φ : ℝ → ℝ} :
    IsRegularSemiWavefrontTo0 P g a c φ ↔
      IsRegularSemiWavefrontFrom1 (tildeFun P) (tildeFun g) (-a) (-c) (reflectProfile φ) := by
  have htw : IsRegularTravelingWave P g (Ioi a) c φ ↔
      IsRegularTravelingWave (tildeFun P) (tildeFun g) (Iio (-a)) (-c) (reflectProfile φ) := by
    rw [isRegularTravelingWave_reflect_iff, Set.neg_Ioi]
  have hnc : (∃ ξ₁ ∈ Ioi a, ∃ ξ₂ ∈ Ioi a, φ ξ₁ ≠ φ ξ₂) ↔
      ∃ η₁ ∈ Iio (-a), ∃ η₂ ∈ Iio (-a), reflectProfile φ η₁ ≠ reflectProfile φ η₂ :=
    ⟨fun ⟨ξ₁, h1, ξ₂, h2, hne⟩ ↦ ⟨-ξ₁, neg_lt_neg h1, -ξ₂, neg_lt_neg h2, by
        simp [reflectProfile, hne]⟩,
      fun ⟨η₁, h1, η₂, h2, hne⟩ ↦ ⟨-η₁, lt_neg.mp h1, -η₂, lt_neg.mp h2, by
        simp only [reflectProfile_apply, ne_eq, sub_right_inj] at hne; exact hne⟩⟩
  simp only [isRegularSemiWavefrontTo0_iff, isRegularSemiWavefrontFrom1_iff]
  rw [htw, monotoneOn_reflect_iff, antitoneOn_reflect_iff, hnc, tendsto_reflect_atBot_iff]
theorem isRegularSemiWavefrontTo0From_iff_reflect {P g : ℝ → ℝ} {a σ c : ℝ} {φ : ℝ → ℝ} :
    IsRegularSemiWavefrontTo0From P g a σ c φ ↔
      IsRegularSemiWavefrontFrom1To (tildeFun P) (tildeFun g) (-a) (1 - σ) (-c)
        (reflectProfile φ) := by
  simp only [isRegularSemiWavefrontTo0From_iff, isRegularSemiWavefrontFrom1To_iff]
  rw [isRegularSemiWavefrontTo0_iff_reflect, tendsto_reflect_nhdsLT_iff]

/-! ### 5. Admissible Shock Pairs -/

/-- An admissible shock pair $(\varphi_\ell, \varphi_r) \in [0, \alpha] \times [\beta, 1]$ satisfies
$P(\varphi_\ell) = P(\varphi_r)$. -/
def IsAdmissibleShockPair (P : ℝ → ℝ) (α β φ_l φ_r : ℝ) : Prop :=
  φ_l ∈ Icc 0 α ∧ φ_r ∈ Icc β 1 ∧ P φ_l = P φ_r
theorem isAdmissibleShockPair_def (P : ℝ → ℝ) (α β φ_l φ_r : ℝ) :
    IsAdmissibleShockPair P α β φ_l φ_r =
      (φ_l ∈ Icc 0 α ∧ φ_r ∈ Icc β 1 ∧ P φ_l = P φ_r) := rfl
@[simp, grind =] theorem isAdmissibleShockPair_iff {P : ℝ → ℝ} {α β φ_l φ_r : ℝ} :
    IsAdmissibleShockPair P α β φ_l φ_r ↔ φ_l ∈ Icc 0 α ∧ φ_r ∈ Icc β 1 ∧ P φ_l = P φ_r := Iff.rfl

/-- The left admissible interval $\mathcal{I} \subseteq [0, \alpha]$. -/
def admissibleInterval (P : ℝ → ℝ) (α β : ℝ) : Set ℝ :=
  {φ_l ∈ Icc 0 α | ∃ φ_r ∈ Icc β 1, P φ_l = P φ_r}
theorem admissibleInterval_def (P : ℝ → ℝ) (α β : ℝ) :
    admissibleInterval P α β = {φ_l ∈ Icc 0 α | ∃ φ_r ∈ Icc β 1, P φ_l = P φ_r} := rfl
@[simp, grind =] theorem mem_admissibleInterval_iff {P : ℝ → ℝ} {α β φ_l : ℝ} :
    φ_l ∈ admissibleInterval P α β ↔ φ_l ∈ Icc 0 α ∧ ∃ φ_r ∈ Icc β 1, P φ_l = P φ_r := Iff.rfl

/-- The right admissible interval $\mathcal{J} \subseteq [\beta, 1]$. -/
def admissibleRightInterval (P : ℝ → ℝ) (α β : ℝ) : Set ℝ :=
  {φ_r ∈ Icc β 1 | ∃ φ_l ∈ Icc 0 α, P φ_l = P φ_r}
theorem admissibleRightInterval_def (P : ℝ → ℝ) (α β : ℝ) :
    admissibleRightInterval P α β = {φ_r ∈ Icc β 1 | ∃ φ_l ∈ Icc 0 α, P φ_l = P φ_r} := rfl
@[simp, grind =] theorem mem_admissibleRightInterval_iff {P : ℝ → ℝ} {α β φ_r : ℝ} :
    φ_r ∈ admissibleRightInterval P α β ↔ φ_r ∈ Icc β 1 ∧ ∃ φ_l ∈ Icc 0 α, P φ_l = P φ_r := Iff.rfl

/-- The right-state parameterization $\eta(\varphi_\ell)$ sending $\varphi_\ell \in \mathcal{I}$
to the unique $\varphi_r \in [\beta, 1]$ with $P(\varphi_r) = P(\varphi_\ell)$. -/
noncomputable def admissibleMap (P : ℝ → ℝ) (β φ_l : ℝ) : ℝ :=
  Function.invFunOn P (Icc β 1) (P φ_l)
theorem admissibleMap_def (P : ℝ → ℝ) (β : ℝ) :
    admissibleMap P β = fun φ_l ↦ Function.invFunOn P (Icc β 1) (P φ_l) := rfl
@[simp, grind =] theorem admissibleMap_apply (P : ℝ → ℝ) (β φ_l : ℝ) :
    admissibleMap P β φ_l = Function.invFunOn P (Icc β 1) (P φ_l) := rfl

/-- The left-state inverse parameterization $\zeta(\varphi_r)$ sending $\varphi_r \in \mathcal{J}$
to the unique $\varphi_\ell \in [0, \alpha]$ with $P(\varphi_\ell) = P(\varphi_r)$. -/
noncomputable def admissibleInvMap (P : ℝ → ℝ) (α φ_r : ℝ) : ℝ :=
  Function.invFunOn P (Icc 0 α) (P φ_r)
theorem admissibleInvMap_def (P : ℝ → ℝ) (α : ℝ) :
    admissibleInvMap P α = fun φ_r ↦ Function.invFunOn P (Icc 0 α) (P φ_r) := rfl
@[simp, grind =] theorem admissibleInvMap_apply (P : ℝ → ℝ) (α φ_r : ℝ) :
    admissibleInvMap P α φ_r = Function.invFunOn P (Icc 0 α) (P φ_r) := rfl

section AdmissibleTheory
variable {P : ℝ → ℝ} {α β : ℝ}

private theorem mem_admissibleInterval_iff_mem_Icc_P (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) {φ_l : ℝ} :
    φ_l ∈ admissibleInterval P α β ↔ φ_l ∈ Icc 0 α ∧ P φ_l ∈ Icc (P β) (P 1) := by
  have him : P '' Icc β 1 = Icc (P β) (P 1) :=
    (hP.continuousOn.mono (Icc_subset_Icc_left (hα.trans hαβ).le)).image_Icc_of_monotoneOn
      hβ.le (strictMonoOn_potential_Icc_beta_one hP hα hαβ hcondP).monotoneOn
  rw [mem_admissibleInterval_iff, and_congr_right_iff]; intro _
  refine ⟨fun ⟨r, hr, heq⟩ ↦ him ▸ ⟨r, hr, heq.symm⟩, fun hm ↦ ?_⟩
  rw [← him] at hm; obtain ⟨r, hr, heq⟩ := hm; exact ⟨r, hr, heq.symm⟩
private theorem mem_admissibleRightInterval_iff_mem_Icc_P (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) {φ_r : ℝ} :
    φ_r ∈ admissibleRightInterval P α β ↔ φ_r ∈ Icc β 1 ∧ P φ_r ∈ Icc (P 0) (P α) := by
  have him : P '' Icc 0 α = Icc (P 0) (P α) :=
    (hP.continuousOn.mono (Icc_subset_Icc_right (hαβ.trans hβ).le)).image_Icc_of_monotoneOn
      hα.le (strictMonoOn_potential_Icc_zero_alpha hP hαβ hβ hcondP).monotoneOn
  rw [mem_admissibleRightInterval_iff, and_congr_right_iff]; intro _
  refine ⟨fun ⟨l, hl, heq⟩ ↦ him ▸ ⟨l, hl, heq⟩, fun hm ↦ ?_⟩
  rw [← him] at hm; obtain ⟨l, hl, heq⟩ := hm; exact ⟨l, hl, heq⟩

/-- When $P(0) < P(1)$, `admissibleInterval P α β` is a closed subinterval $[a, b] \subseteq
[0, \alpha]$ with $a < b$. -/
theorem exists_Icc_eq_admissibleInterval (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) (hP01 : P 0 < P 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ α ∧ admissibleInterval P α β = Icc a b := by
  have hsm0 := strictMonoOn_potential_Icc_zero_alpha hP hαβ hβ hcondP
  have hP0α := hsm0 (left_mem_Icc.mpr hα.le) (right_mem_Icc.mpr hα.le) hα
  have hPβα := potential_beta_lt_potential_alpha hP hα hαβ hβ hcondP
  have hPβ1 := (strictMonoOn_potential_Icc_beta_one hP hα hαβ hcondP)
    (left_mem_Icc.mpr hβ.le) (right_mem_Icc.mpr hβ.le) hβ
  have him0 : P '' Icc 0 α = Icc (P 0) (P α) :=
    (hP.continuousOn.mono (Icc_subset_Icc_right (hαβ.trans hβ).le)).image_Icc_of_monotoneOn
      hα.le hsm0.monotoneOn
  obtain ⟨a, haI, haP⟩ : max (P 0) (P β) ∈ P '' Icc 0 α :=
    him0.symm ▸ ⟨le_max_left _ _, max_le hP0α.le hPβα.le⟩
  obtain ⟨b, hbI, hbP⟩ : min (P α) (P 1) ∈ P '' Icc 0 α :=
    him0.symm ▸ ⟨le_min hP0α.le hP01.le, min_le_left _ _⟩
  have hab : a < b := (hsm0.lt_iff_lt haI hbI).mp <| by
    rw [haP, hbP]; exact max_lt (lt_min hP0α hP01) (lt_min hPβα hPβ1)
  refine ⟨a, b, haI.1, hab, hbI.2, ?_⟩
  ext φ_l; rw [mem_admissibleInterval_iff_mem_Icc_P hP hα hαβ hβ hcondP]
  refine ⟨fun ⟨hφI, hφP⟩ ↦ ?_, fun hφ ↦ ?_⟩
  · have hP0α_φ : P φ_l ∈ Icc (P 0) (P α) := ⟨hsm0.monotoneOn (left_mem_Icc.mpr hα.le) hφI hφI.1,
      hsm0.monotoneOn hφI (right_mem_Icc.mpr hα.le) hφI.2⟩
    exact ⟨(hsm0.le_iff_le haI hφI).mp (haP ▸ max_le hP0α_φ.1 hφP.1),
      (hsm0.le_iff_le hφI hbI).mp (hbP ▸ le_min hP0α_φ.2 hφP.2)⟩
  · have hφI : φ_l ∈ Icc 0 α := ⟨haI.1.trans hφ.1, hφ.2.trans hbI.2⟩
    exact ⟨hφI, ⟨(le_max_right _ _).trans (haP ▸ hsm0.monotoneOn haI hφI hφ.1),
      (hbP ▸ hsm0.monotoneOn hφI hbI hφ.2).trans (min_le_right _ _)⟩⟩
theorem admissibleInterval_nonempty (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) (hP01 : P 0 < P 1) :
    (admissibleInterval P α β).Nonempty := by
  obtain ⟨a, _, _, hab, _, heq⟩ := exists_Icc_eq_admissibleInterval hP hα hαβ hβ hcondP hP01
  exact heq ▸ ⟨a, left_mem_Icc.mpr hab.le⟩
theorem isClosed_admissibleInterval (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    IsClosed (admissibleInterval P α β) := by
  have heq : admissibleInterval P α β = Icc 0 α ∩ P ⁻¹' Icc (P β) (P 1) := by
    ext φ_l; exact mem_admissibleInterval_iff_mem_Icc_P hP hα hαβ hβ hcondP
  exact heq ▸ (hP.continuousOn.mono (Icc_subset_Icc_right (hαβ.trans hβ).le)
    ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
theorem ordConnected_admissibleInterval (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    (admissibleInterval P α β).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rw [mem_admissibleInterval_iff_mem_Icc_P hP hα hαβ hβ hcondP] at hx hy ⊢
  have hzI : z ∈ Icc 0 α := ordConnected_Icc.out hx.1 hy.1 hz
  have hm := (strictMonoOn_potential_Icc_zero_alpha hP hαβ hβ hcondP).monotoneOn
  exact ⟨hzI, ordConnected_Icc.out hx.2 hy.2 ⟨hm hx.1 hzI hz.1, hm hzI hy.1 hz.2⟩⟩
theorem interior_admissibleInterval_nonempty (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) (hP01 : P 0 < P 1) :
    (interior (admissibleInterval P α β)).Nonempty := by
  obtain ⟨a, b, _, hab, _, heq⟩ := exists_Icc_eq_admissibleInterval hP hα hαβ hβ hcondP hP01
  rw [heq, interior_Icc]; exact nonempty_Ioo.mpr hab
theorem admissibleMap_mem_Icc {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    admissibleMap P β φ_l ∈ Icc β 1 := by
  obtain ⟨_, φ_r, hφ_r, heq⟩ := hφ
  exact (surjOn_image P (Icc β 1)).mapsTo_invFunOn ⟨φ_r, hφ_r, heq.symm⟩
theorem potential_admissibleMap {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    P (admissibleMap P β φ_l) = P φ_l := by
  obtain ⟨_, φ_r, hφ_r, heq⟩ := hφ
  exact (surjOn_image P (Icc β 1)).rightInvOn_invFunOn ⟨φ_r, hφ_r, heq.symm⟩
theorem admissibleMap_mem {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    admissibleMap P β φ_l ∈ admissibleRightInterval P α β :=
  ⟨admissibleMap_mem_Icc hφ, φ_l, hφ.1, (potential_admissibleMap hφ).symm⟩
theorem isAdmissibleShockPair_iff_admissibleMap (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hcondP : IsConditionP P α β) {φ_l φ_r : ℝ} :
    IsAdmissibleShockPair P α β φ_l φ_r ↔
      φ_l ∈ admissibleInterval P α β ∧ φ_r = admissibleMap P β φ_l := by
  refine ⟨fun h ↦ ?_, fun ⟨hmem, hmap⟩ ↦
      hmap ▸ ⟨hmem.1, admissibleMap_mem_Icc hmem, (potential_admissibleMap hmem).symm⟩⟩
  have hmem : φ_l ∈ admissibleInterval P α β := ⟨h.1, φ_r, h.2.1, h.2.2⟩
  refine ⟨hmem, (strictMonoOn_potential_Icc_beta_one hP hα hαβ hcondP).injOn h.2.1
    (admissibleMap_mem_Icc hmem) (by rw [potential_admissibleMap hmem, h.2.2])⟩
theorem image_admissibleMap (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hcondP : IsConditionP P α β) :
    admissibleMap P β '' admissibleInterval P α β = admissibleRightInterval P α β := by
  ext φ_r; refine ⟨by rintro ⟨φ_l, hφ_l, rfl⟩; exact admissibleMap_mem hφ_l, fun hφ_r ↦ ?_⟩
  obtain ⟨hI, φ_l, hφ_l, heq⟩ := hφ_r
  obtain ⟨hmem, hmap⟩ :=
    (isAdmissibleShockPair_iff_admissibleMap hP hα hαβ hcondP).mp ⟨hφ_l, hI, heq⟩
  exact ⟨φ_l, hmem, hmap.symm⟩
theorem admissibleInvMap_mem_Icc {φ_r : ℝ} (hφ : φ_r ∈ admissibleRightInterval P α β) :
    admissibleInvMap P α φ_r ∈ Icc 0 α := by
  obtain ⟨_, φ_l, hφ_l, heq⟩ := hφ
  exact (surjOn_image P (Icc 0 α)).mapsTo_invFunOn ⟨φ_l, hφ_l, heq⟩
theorem potential_admissibleInvMap {φ_r : ℝ} (hφ : φ_r ∈ admissibleRightInterval P α β) :
    P (admissibleInvMap P α φ_r) = P φ_r := by
  obtain ⟨_, φ_l, hφ_l, heq⟩ := hφ
  exact (surjOn_image P (Icc 0 α)).rightInvOn_invFunOn ⟨φ_l, hφ_l, heq⟩
theorem admissibleInvMap_mem {φ_r : ℝ} (hφ : φ_r ∈ admissibleRightInterval P α β) :
    admissibleInvMap P α φ_r ∈ admissibleInterval P α β :=
  ⟨admissibleInvMap_mem_Icc hφ, φ_r, hφ.1, potential_admissibleInvMap hφ⟩
theorem admissibleInvMap_admissibleMap (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hαβ : α < β)
    (hβ : β < 1) (hcondP : IsConditionP P α β) {φ_l : ℝ} (hφ : φ_l ∈ admissibleInterval P α β) :
    admissibleInvMap P α (admissibleMap P β φ_l) = φ_l := by
  have hr := admissibleMap_mem hφ
  exact (strictMonoOn_potential_Icc_zero_alpha hP hαβ hβ hcondP).injOn
    (admissibleInvMap_mem_Icc hr) hφ.1
    (by rw [potential_admissibleInvMap hr, potential_admissibleMap hφ])
theorem admissibleMap_admissibleInvMap (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hcondP : IsConditionP P α β)
    {φ_r : ℝ} (hφ : φ_r ∈ admissibleRightInterval P α β) :
    admissibleMap P β (admissibleInvMap P α φ_r) = φ_r := by
  have hl := admissibleInvMap_mem hφ
  exact (strictMonoOn_potential_Icc_beta_one hP hα hαβ hcondP).injOn
    (admissibleMap_mem_Icc hl) hφ.1
    (by rw [potential_admissibleMap hl, potential_admissibleInvMap hφ])
theorem strictMonoOn_admissibleMap (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    StrictMonoOn (admissibleMap P β) (admissibleInterval P α β) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hPu : P u₁ < P u₂ := strictMonoOn_potential_Icc_zero_alpha hP hαβ hβ hcondP hu₁.1 hu₂.1 hlt
  rw [← potential_admissibleMap hu₁, ← potential_admissibleMap hu₂] at hPu
  exact ((strictMonoOn_potential_Icc_beta_one hP hα hαβ hcondP).lt_iff_lt
    (admissibleMap_mem_Icc hu₁) (admissibleMap_mem_Icc hu₂)).mp hPu

/-- `admissibleMap P β` is continuous on `admissibleInterval P α β`. -/
theorem continuousOn_admissibleMap (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    ContinuousOn (admissibleMap P β) (admissibleInterval P α β) := by
  have hinj := (strictMonoOn_potential_Icc_beta_one hP hα hαβ hcondP).injOn
  have : CompactSpace (Icc β 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc β 1 ≃ P '' Icc β 1 := Equiv.Set.imageOfInjOn P (Icc β 1) hinj
  have he_cont : Continuous e := Continuous.subtype_mk
    ((hP.continuousOn.mono (Icc_subset_Icc_left (hα.trans hαβ).le)).comp_continuous
      continuous_subtype_val fun x ↦ x.2) _
  let h := Continuous.homeoOfEquivCompactToT2 he_cont
  let g : admissibleInterval P α β → P '' Icc β 1 := fun x ↦ ⟨P x.1, by
    obtain ⟨_, r, hr, heq⟩ := x.2; exact ⟨r, hr, heq.symm⟩⟩
  have hsub0 : admissibleInterval P α β ⊆ Icc (0 : ℝ) 1 :=
    fun _ hx ↦ Icc_subset_Icc_right (hαβ.trans hβ).le hx.1
  have hg_cont : Continuous g := Continuous.subtype_mk
    ((hP.continuousOn.mono hsub0).comp_continuous continuous_subtype_val fun x ↦ x.2) _
  rw [continuousOn_iff_continuous_domRestrict]
  convert (continuous_subtype_val.comp (h.symm.continuous.comp hg_cont)) using 1
  ext x; refine hinj (admissibleMap_mem_Icc x.2) (h.symm (g x)).2 ?_
  rw [potential_admissibleMap x.2]
  have h1 : (h (h.symm (g x)) : ℝ) = P x.1 := by
    change ((h.toEquiv (h.toEquiv.symm (g x)) : P '' Icc β 1) : ℝ) = P x.1
    rw [Equiv.apply_symm_apply]
  exact h1.symm
theorem mem_Ioo_of_mem_interior_admissibleInterval {φ_l : ℝ}
    (hφ : φ_l ∈ interior (admissibleInterval P α β)) : φ_l ∈ Ioo 0 α := by
  have hsub : interior (admissibleInterval P α β) ⊆ interior (Icc 0 α) :=
    interior_mono fun _ h ↦ h.1
  rw [interior_Icc] at hsub; exact hsub hφ

theorem admissibleMap_mem_Ioo_of_mem_interior (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β)
    {φ_l : ℝ} (hφ : φ_l ∈ interior (admissibleInterval P α β)) :
    admissibleMap P β φ_l ∈ Ioo β 1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior φ_l hφ
  have hu₁ : φ_l - δ / 2 ∈ admissibleInterval P α β := interior_subset <| hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hu₂ : φ_l + δ / 2 ∈ admissibleInterval P α β := interior_subset <| hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hsm := strictMonoOn_admissibleMap hP hα hαβ hβ hcondP
  exact ⟨(admissibleMap_mem_Icc hu₁).1.trans_lt (hsm hu₁ (interior_subset hφ) (by linarith)),
    (hsm (interior_subset hφ) hu₂ (by linarith)).trans_le (admissibleMap_mem_Icc hu₂).2⟩

/-- For $\varphi_\ell \in \mathrm{int}(\mathcal{I})$, `admissibleMap P β` has derivative
$D(\varphi_\ell) / D(\eta(\varphi_\ell))$. -/
theorem hasDerivAt_admissibleMap (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β)
    {φ_l : ℝ} (hφ : φ_l ∈ interior (admissibleInterval P α β)) :
    HasDerivAt (admissibleMap P β)
      (diffusivity P φ_l / diffusivity P (admissibleMap P β φ_l)) φ_l := by
  have hφ_Ioo := mem_Ioo_of_mem_interior_admissibleInterval hφ
  have hη_Ioo := admissibleMap_mem_Ioo_of_mem_interior hP hα hαβ hβ hcondP hφ
  have hcont := (continuousOn_admissibleMap hP hα hαβ hβ hcondP).continuousAt
    (mem_interior_iff_mem_nhds.mp hφ)
  have hf := hasDerivAt_potential_of_mem_Ioo hP ⟨(hα.trans hαβ).trans hη_Ioo.1, hη_Ioo.2⟩
  have hh := hasDerivAt_potential_of_mem_Ioo hP ⟨hφ_Ioo.1, hφ_Ioo.2.trans (hαβ.trans hβ)⟩
  have hcomp : P ∘ admissibleMap P β =ᶠ[𝓝 φ_l] P := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hφ] with u hu; exact potential_admissibleMap hu
  exact HasDerivAt.of_comp_left hcont hf hh (hcondP.1 _ (Or.inr hη_Ioo)).ne' hcomp
theorem deriv_admissibleMap_pos (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β)
    {φ_l : ℝ} (hφ : φ_l ∈ interior (admissibleInterval P α β)) :
    0 < deriv (admissibleMap P β) φ_l := by
  rw [(hasDerivAt_admissibleMap hP hα hαβ hβ hcondP hφ).deriv]
  exact div_pos (hcondP.1 _ (Or.inl (mem_Ioo_of_mem_interior_admissibleInterval hφ)))
    (hcondP.1 _ (Or.inr (admissibleMap_mem_Ioo_of_mem_interior hP hα hαβ hβ hcondP hφ)))

/-- `admissibleMap P β` is $C^1$ on `interior (admissibleInterval P α β)`. -/
theorem contDiffOn_admissibleMap_interior (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    ContDiffOn ℝ 1 (admissibleMap P β) (interior (admissibleInterval P α β)) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_interior]
  refine ⟨fun u hu ↦ (hasDerivAt_admissibleMap hP hα hαβ hβ hcondP hu).differentiableAt
    |>.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]; have hcontD := continuousOn_diffusivity hP
  have hnum : ContinuousOn (diffusivity P) (interior (admissibleInterval P α β)) :=
    hcontD.mono fun u hu ↦ Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hαβ.trans hβ).le) <|
      mem_Ioo_of_mem_interior_admissibleInterval hu
  have hden : ContinuousOn (fun u ↦ diffusivity P (admissibleMap P β u))
      (interior (admissibleInterval P α β)) :=
    hcontD.comp ((continuousOn_admissibleMap hP hα hαβ hβ hcondP).mono interior_subset)
      fun u hu ↦
        (Icc_subset_Icc_left (hα.trans hαβ).le) (admissibleMap_mem_Icc (interior_subset hu))
  have hquot := hnum.div hden fun u hu ↦
    (hcondP.1 _ (Or.inr (admissibleMap_mem_Ioo_of_mem_interior hP hα hαβ hβ hcondP hu))).ne'
  exact hquot.congr fun u hu ↦ (hasDerivAt_admissibleMap hP hα hαβ hβ hcondP hu).deriv
theorem zero_mem_admissibleInterval_iff (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) (hP01 : P 0 < P 1) :
    0 ∈ admissibleInterval P α β ↔ P β ≤ P 0 := by
  rw [mem_admissibleInterval_iff_mem_Icc_P hP hα hαβ hβ hcondP]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨left_mem_Icc.mpr hα.le, h, hP01.le⟩⟩
theorem alpha_mem_admissibleInterval_iff (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    α ∈ admissibleInterval P α β ↔ P α ≤ P 1 := by
  rw [mem_admissibleInterval_iff_mem_Icc_P hP hα hαβ hβ hcondP]
  have hPβα := potential_beta_lt_potential_alpha hP hα hαβ hβ hcondP
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨right_mem_Icc.mpr hα.le, hPβα.le, h⟩⟩
theorem beta_mem_admissibleRightInterval_iff (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    β ∈ admissibleRightInterval P α β ↔ P 0 ≤ P β := by
  rw [mem_admissibleRightInterval_iff_mem_Icc_P hP hα hαβ hβ hcondP]
  have hPβα := potential_beta_lt_potential_alpha hP hα hαβ hβ hcondP
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨left_mem_Icc.mpr hβ.le, h, hPβα.le⟩⟩
theorem one_mem_admissibleRightInterval_iff (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α)
    (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) (hP01 : P 0 < P 1) :
    1 ∈ admissibleRightInterval P α β ↔ P 1 ≤ P α := by
  rw [mem_admissibleRightInterval_iff_mem_Icc_P hP hα hαβ hβ hcondP]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨right_mem_Icc.mpr hβ.le, hP01.le, h⟩⟩
end AdmissibleTheory
end
end Papers.arxiv_2604_19595
