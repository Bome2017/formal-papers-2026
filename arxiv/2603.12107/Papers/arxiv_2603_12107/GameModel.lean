module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor D Olson, Timothy C Reluga, "Social
   Distancing Equilibria in Games under Conventional SI Dynamics", arXiv:2603.12107 (v3),
   https://arxiv.org/abs/2603.12107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# SI Social-Distancing Game: Model, Dimensional Reduction, and Equilibrium Definitions

Formalization of Sections 1–2 and the game-theoretic equilibrium framework of Connor D. Olson and
Timothy C. Reluga, *"Social Distancing Equilibria in Games under Conventional SI Dynamics"*
(`arXiv:2603.12107v3`), under standard Lean axioms.

## Main declarations

- `IsPiecewiseContinuousOn`, `eq_of_hasDerivAt_zero_off_finset`,
  `monotoneOn_of_hasDerivAt_nonneg_off_finset`, `strictMonoOn_of_hasDerivAt_pos_off_finset`,
  `strictAntiOn_of_hasDerivAt_neg_off_finset`, `hasDerivAt_of_left_right`: piecewise continuity,
  off-finset calculus, and mean-value derivative gluing.
- `IsUnnormSISolution`, `IsUnnormSurvivalProb`, `rawExpectedDisutility`, `discountedDisutility`,
  `rawExpectedDisutility_eq_discountedDisutility`, `thresholdRisk`, `IsSISDGPrevalence`,
  `IsSISDGSurvival`, `sisdgPrevalence`, `sisdgSurvival`, `eq_sisdgPrevalence`, `eq_sisdgSurvival`,
  `sisdgDisutility`, `unnorm_to_sisdg_equivalence`, `half_infected_time_eq_log`: unnormalized and
  normalized SI social-distancing game definitions and dimensional unit-rescaling equivalence.
- `IsAdmissibleSISDGStrategy`, `IsSISDGNashEquilibrium`, `IsSISDGInvasionStable`, `IsSISDGESS`,
  `IsSubgamePerfectSISDGNash`: admissible strategies, Nash equilibrium, invasion stability,
  evolutionarily stable strategies (ESS), and subgame-perfect Nash equilibrium predicates.

## Source correspondence

`arXiv:2603.12107v3`: Section 2 (`\label{eq:PopEpi}`, `\label{eq:ps1}`, `\label{eq:D1}`,
`\label{eq:maxsigma}`, `\label{eq:SISDG}`), Section 3 (`\label{eq:nashcondition}`,
`\label{eq:invasion}`), and Section 5 (`\label{eq:NashCond}`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_12107

/-! ### 1. Piecewise Continuity and Off-Finset Calculus -/

section PiecewiseContinuity

/-- Piecewise continuity on `[a, b]`: continuous off a finite set `F` and bounded on `[a, b]`. -/
def IsPiecewiseContinuousOn (c : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ (F : Finset ℝ) (M : ℝ), ContinuousOn c (Icc a b \ (F : Set ℝ)) ∧ ∀ t ∈ Icc a b, |c t| ≤ M
/-- Definitional equality for `IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_def (c : ℝ → ℝ) (a b : ℝ) : IsPiecewiseContinuousOn c a b =
    (∃ (F : Finset ℝ) (M : ℝ), ContinuousOn c (Icc a b \ (F : Set ℝ)) ∧
      ∀ t ∈ Icc a b, |c t| ≤ M) := rfl
/-- Logical characterization of `IsPiecewiseContinuousOn`. -/
@[simp, grind =] theorem isPiecewiseContinuousOn_iff {c : ℝ → ℝ} {a b : ℝ} :
    IsPiecewiseContinuousOn c a b ↔ ∃ (F : Finset ℝ) (M : ℝ),
      ContinuousOn c (Icc a b \ (F : Set ℝ)) ∧ ∀ t ∈ Icc a b, |c t| ≤ M := Iff.rfl

/-- Every function continuous on `[a, b]` is piecewise continuous on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.of_continuousOn {c : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn c (Icc a b)) : IsPiecewiseContinuousOn c a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨∅, M, hc.mono sdiff_subset, fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t ht⟩
/-- Constant functions are piecewise continuous on every interval `[a, b]`. -/
theorem IsPiecewiseContinuousOn.const (k a b : ℝ) : IsPiecewiseContinuousOn (fun _ ↦ k) a b :=
  .of_continuousOn continuousOn_const
/-- Piecewise continuity restricts to any closed subinterval `Icc a' b' ⊆ Icc a b`. -/
theorem IsPiecewiseContinuousOn.mono {c : ℝ → ℝ} {a b a' b' : ℝ}
    (hc : IsPiecewiseContinuousOn c a b) (hsub : Icc a' b' ⊆ Icc a b) :
    IsPiecewiseContinuousOn c a' b' := by
  obtain ⟨F, M, hcont, hbdd⟩ := hc
  exact ⟨F, M, hcont.mono (sdiff_subset_sdiff_left hsub), fun t ht ↦ hbdd t (hsub ht)⟩
/-- A piecewise continuous function is continuous at every interior point off a finite set. -/
theorem IsPiecewiseContinuousOn.exists_finset_continuousAt {c : ℝ → ℝ} {a b : ℝ}
    (hc : IsPiecewiseContinuousOn c a b) :
    ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ), ContinuousAt c t := by
  obtain ⟨F, _, hcont, -⟩ := hc
  have hsub : Ioo a b \ (F : Set ℝ) ⊆ Icc a b \ (F : Set ℝ) :=
    sdiff_subset_sdiff_left Ioo_subset_Icc_self
  exact ⟨F, fun t ht ↦ (hcont.continuousWithinAt (hsub ht)).continuousAt
    (Filter.mem_of_superset ((isOpen_Ioo.sdiff F.finite_toSet.isClosed).mem_nhds ht) hsub)⟩

/-- A finite set of real numbers has Lebesgue measure zero. -/
theorem ae_not_mem_finset (F : Finset ℝ) : ∀ᵐ s ∂volume, s ∉ (F : Set ℝ) := by
  rw [ae_iff]
  simpa only [not_not, ← Finset.mem_coe, ofPred_mem_eq] using F.finite_toSet.measure_zero volume

/-- A piecewise continuous function on `[a, b]` (`a ≤ b`) is interval-integrable on `a..b`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable {c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : IsPiecewiseContinuousOn c a b) : IntervalIntegrable c volume a b := by
  obtain ⟨F, M, hcont, hbdd⟩ := hc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have haesm : AEStronglyMeasurable c (volume.restrict (Ioc a b)) := by
    have h₁ := hcont.aestronglyMeasurable (μ := volume)
      (measurableSet_Icc.diff F.finite_toSet.measurableSet)
    rw [Measure.restrict_congr_set
      (sdiff_null_ae_eq_self (F.finite_toSet.measure_zero volume))] at h₁
    exact h₁.mono_set Ioc_subset_Icc_self
  let _ : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  exact Integrable.of_bound haesm M (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using hbdd t (Ioc_subset_Icc_self ht))

/-- Composition of `f : ℝ × ℝ × ℝ → ℝ` with a piecewise continuous `c` and continuous `g₁, g₂`. -/
theorem IsPiecewiseContinuousOn.comp₃ {f : ℝ × ℝ × ℝ → ℝ} {c g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hc : IsPiecewiseContinuousOn c a b)
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b)) :
    IsPiecewiseContinuousOn (fun t ↦ f (c t, g₁ t, g₂ t)) a b := by
  obtain ⟨F, M₁, hcont, hbdd₁⟩ := hc
  obtain ⟨M₂, hbdd₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
  obtain ⟨M₃, hbdd₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M₁) (b := M₁) |>.prod (isCompact_Icc (a := -M₂) (b := M₂)
    |>.prod (isCompact_Icc (a := -M₃) (b := M₃)))).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨F, K, hf.comp_continuousOn
    (hcont.prodMk ((hg₁.mono sdiff_subset).prodMk (hg₂.mono sdiff_subset))), fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using hK (c t, g₁ t, g₂ t) ⟨abs_le.mp (hbdd₁ t ht),
      abs_le.mp (by simpa only [Real.norm_eq_abs] using hbdd₂ t ht),
      abs_le.mp (by simpa only [Real.norm_eq_abs] using hbdd₃ t ht)⟩⟩

/-- Composition of `f : ℝ × ℝ → ℝ` with a piecewise continuous `c` and continuous `g`. -/
theorem IsPiecewiseContinuousOn.comp₂ {f : ℝ × ℝ → ℝ} {c g : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hc : IsPiecewiseContinuousOn c a b) (hg : ContinuousOn g (Icc a b)) :
    IsPiecewiseContinuousOn (fun t ↦ f (c t, g t)) a b :=
  hc.comp₃ (g₂ := fun _ ↦ (0 : ℝ))
    (hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    hg continuousOn_const

/-- Post-composition of a piecewise continuous function with a continuous `f : ℝ → ℝ`. -/
theorem IsPiecewiseContinuousOn.comp {f c : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hc : IsPiecewiseContinuousOn c a b) :
    IsPiecewiseContinuousOn (fun t ↦ f (c t)) a b :=
  hc.comp₂ (g := fun _ ↦ (0 : ℝ)) (hf.comp continuous_fst) continuousOn_const

/-- Product of a piecewise continuous function and a continuous function on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.mul_continuousOn {c g : ℝ → ℝ} {a b : ℝ}
    (hc : IsPiecewiseContinuousOn c a b) (hg : ContinuousOn g (Icc a b)) :
    IsPiecewiseContinuousOn (fun t ↦ c t * g t) a b :=
  hc.comp₂ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2) hg

/-- Interval integrability of `t ↦ f (c t, g t)` for piecewise continuous `c` and continuous `g`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable_comp₂ (f : ℝ × ℝ → ℝ)
    {c g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : IsPiecewiseContinuousOn c a b)
    (hg : ContinuousOn g (Icc a b)) (hf : Continuous f := by fun_prop) :
    IntervalIntegrable (fun t ↦ f (c t, g t)) volume a b :=
  (hc.comp₂ hf hg).intervalIntegrable hab

/-- Interval integrability of `t ↦ f (c t, g₁ t, g₂ t)` for piecewise continuous `c` and
continuous `g₁, g₂`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable_comp₃ (f : ℝ × ℝ × ℝ → ℝ)
    {c g₁ g₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : IsPiecewiseContinuousOn c a b)
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b))
    (hf : Continuous f := by fun_prop) :
    IntervalIntegrable (fun t ↦ f (c t, g₁ t, g₂ t)) volume a b :=
  (hc.comp₃ hf hg₁ hg₂).intervalIntegrable hab

/-- Positive time-rescaling `t ↦ c (t / k)` preserves piecewise continuity on `[0, k * T]`. -/
theorem IsPiecewiseContinuousOn.comp_div_const {c : ℝ → ℝ} {T k : ℝ} (hk : 0 < k)
    (hc : IsPiecewiseContinuousOn c 0 T) :
    IsPiecewiseContinuousOn (fun t ↦ c (t / k)) 0 (k * T) := by
  classical
  obtain ⟨F, M, hcont, hbdd⟩ := hc
  have hmaps : MapsTo (fun t : ℝ ↦ t / k)
      (Icc 0 (k * T) \ ((F.image (fun s ↦ k * s) : Finset ℝ) : Set ℝ)) (Icc 0 T \ (F : Set ℝ)) := by
    intro t ht
    refine ⟨⟨div_nonneg ht.1.1 hk.le, (div_le_iff₀ hk).mpr (by linarith [ht.1.2])⟩, fun hmem ↦ ?_⟩
    exact ht.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨t / k, Finset.mem_coe.mp hmem, mul_div_cancel₀ t hk.ne'⟩))
  refine ⟨F.image (fun s ↦ k * s), M,
    hcont.comp (continuous_id.div_const k).continuousOn hmaps, fun t ht ↦ hbdd (t / k)
      ⟨div_nonneg ht.1 hk.le, (div_le_iff₀ hk).mpr (by linarith [ht.2])⟩⟩

/-- Splicing two piecewise continuous functions along `Icc t₁ t₂` preserves piecewise continuity. -/
theorem IsPiecewiseContinuousOn.if_mem_Icc {c₁ c₂ : ℝ → ℝ} {a b t₁ t₂ : ℝ}
    [∀ t, Decidable (t ∈ Icc t₁ t₂)]
    (hc₁ : IsPiecewiseContinuousOn c₁ a b) (hc₂ : IsPiecewiseContinuousOn c₂ a b) :
    IsPiecewiseContinuousOn (fun t ↦ if t ∈ Icc t₁ t₂ then c₁ t else c₂ t) a b := by
  obtain ⟨F₁, M₁, hcont₁, hbdd₁⟩ := hc₁; obtain ⟨F₂, M₂, hcont₂, hbdd₂⟩ := hc₂
  let F : Finset ℝ := F₁ ∪ F₂ ∪ {t₁, t₂}
  refine ⟨F, max M₁ M₂, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsub₁ : Icc a b \ (F : Set ℝ) ⊆ Icc a b \ (F₁ : Set ℝ) :=
      sdiff_subset_sdiff_right fun x hx ↦ by simp [F, Finset.mem_coe.mp hx]
    have hsub₂ : Icc a b \ (F : Set ℝ) ⊆ Icc a b \ (F₂ : Set ℝ) :=
      sdiff_subset_sdiff_right fun x hx ↦ by simp [F, Finset.mem_coe.mp hx]
    by_cases hmem : t ∈ Icc t₁ t₂
    · have hioo : t ∈ Ioo t₁ t₂ := ⟨lt_of_le_of_ne hmem.1 (fun h ↦ ht.2 (by simp [F, h])),
        lt_of_le_of_ne hmem.2 (fun h ↦ ht.2 (by simp [F, h]))⟩
      exact ((hcont₁.mono hsub₁).continuousWithinAt ht).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hioo)] with s hs
            exact ite_eq_left (Ioo_subset_Icc_self hs)) (ite_eq_left hmem)
    · exact ((hcont₂.mono hsub₂).continuousWithinAt ht).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (isClosed_Icc.isOpen_compl.mem_nhds hmem)] with s hs
            exact ite_eq_right hs) (ite_eq_right hmem)
  · dsimp only; split_ifs
    · exact le_trans (hbdd₁ t ht) (le_max_left _ _)
    · exact le_trans (hbdd₂ t ht) (le_max_right _ _)

/-- Restriction of interval integrability from `[a, b]` to any subinterval `[c, d] ⊆ [a, b]`. -/
theorem intervalIntegrable_mono_Icc {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hsub : Icc c d ⊆ Icc a b) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (by rwa [uIcc_of_le hab, uIcc_of_le hcd])

private lemma integral_ftc_off_finset {f g : ℝ → ℝ} {a b x y : ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hint : IntervalIntegrable g volume a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y)
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f (g t) t) :
    (∫ s in x..y, g s) = f y - f x :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    ((uIcc_of_le hxy).symm ▸ hcont.mono (Icc_subset_Icc hx.1 hy.2))
    (fun s hs ↦ by rw [min_eq_left hxy, max_eq_right hxy] at hs
                   exact hderiv s ⟨⟨hx.1.trans_lt hs.1.1, hs.1.2.trans_le hy.2⟩, hs.2⟩)
    (intervalIntegrable_mono_Icc hab hxy (Icc_subset_Icc hx.1 hy.2) hint)

/-- A continuous function on `[a, b]` with zero derivative off a finite set `F` is constant. -/
theorem eq_of_hasDerivAt_zero_off_finset {f : ℝ → ℝ} {a b : ℝ} {F : Finset ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f 0 t) :
    ∀ t ∈ Icc a b, f t = f a := fun t ht ↦ by
  have h := integral_ftc_off_finset hab hcont intervalIntegrable_const ⟨le_rfl, hab⟩ ht ht.1 hderiv
  rw [intervalIntegral.integral_zero] at h; linarith

private lemma ae_Ioo_diff_mem {a b x y : ℝ} {F : Finset ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∀ᵐ s ∂volume.restrict (Ioc x y), s ∈ Ioo a b \ (F : Set ℝ) := by
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [ae_not_mem_finset (insert y F)] with s hs hs_ioc
  exact ⟨⟨hx.1.trans_lt hs_ioc.1, (hs_ioc.2.lt_of_ne fun h ↦ hs (by simp [h])).trans_le hy.2⟩,
    fun h ↦ hs (by simp [Finset.mem_coe.mp h])⟩

/-- A continuous function on `[a, b]` with nonnegative derivative off a finite set is monotone. -/
theorem monotoneOn_of_hasDerivAt_nonneg_off_finset {f g : ℝ → ℝ} {a b : ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hint : IntervalIntegrable g volume a b)
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f (g t) t ∧ 0 ≤ g t) :
    MonotoneOn f (Icc a b) := fun x hx y hy hxy ↦ by
  have hftc := integral_ftc_off_finset hab hcont hint hx hy hxy fun t ht ↦ (hderiv t ht).1
  have hnonneg : 0 ≤ ∫ s in x..y, g s := by
    rw [intervalIntegral.integral_of_le hxy]
    refine setIntegral_nonneg_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_Ioo_diff_mem hx hy (F := F)] with s hs using (hderiv s hs).2
  linarith

/-- A continuous function on `[a, b]` with positive derivative off a finite set is strictly
monotone. -/
theorem strictMonoOn_of_hasDerivAt_pos_off_finset {f g : ℝ → ℝ} {a b : ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hint : IntervalIntegrable g volume a b)
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f (g t) t ∧ 0 < g t) :
    StrictMonoOn f (Icc a b) := fun x hx y hy hxy ↦ by
  have hftc := integral_ftc_off_finset hab hcont hint hx hy hxy.le fun t ht ↦ (hderiv t ht).1
  have hint_xy := intervalIntegrable_mono_Icc hab hxy.le (Icc_subset_Icc hx.1 hy.2) hint
  have hpos : 0 < ∫ s in x..y, g s := by
    rw [intervalIntegral.integral_of_le hxy.le, setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_Ioo_diff_mem hx hy (F := F)] with s hs using (hderiv s hs).2.le)
      hint_xy.1]
    refine lt_of_lt_of_le ?_ (measure_mono (fun s hs ↦
      ⟨Function.mem_support.mpr (hderiv s ⟨⟨hx.1.trans_lt hs.1.1, hs.1.2.trans_le hy.2⟩,
        hs.2⟩).2.ne', Ioo_subset_Ioc_self hs.1⟩ : Ioo x y \ ↑F ⊆ Function.support g ∩ Ioc x y))
    rw [measure_sdiff_null (F.finite_toSet.measure_zero volume), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
  linarith

/-- A continuous function on `[a, b]` with negative derivative off a finite set is strictly
antitone. -/
theorem strictAntiOn_of_hasDerivAt_neg_off_finset {f g : ℝ → ℝ} {a b : ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hint : IntervalIntegrable g volume a b)
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f (g t) t ∧ g t < 0) :
    StrictAntiOn f (Icc a b) := fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp
  (strictMonoOn_of_hasDerivAt_pos_off_finset (f := fun t ↦ -f t) (g := fun t ↦ -g t) hab
    hcont.neg hint.neg (fun t ht ↦ ⟨(hderiv t ht).1.neg, neg_pos.mpr (hderiv t ht).2⟩) hx hy hxy)

/-- The indefinite integral `u ↦ ∫ s in a..u, f s` of a piecewise continuous function is continuous
on `[a, b]`. -/
theorem continuousOn_integral_of_piecewiseContinuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsPiecewiseContinuousOn f a b) : ContinuousOn (fun u ↦ ∫ s in a..u, f s) (Icc a b) := by
  simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval'
    (IsPiecewiseContinuousOn.intervalIntegrable hab hf) left_mem_uIcc

/-- A piecewise continuous function `f` on `[a, b]` is the derivative of `u ↦ ∫ s in a..u, f s`
away from a finite set in `(a, b)`. -/
theorem hasDerivAt_integral_of_piecewiseContinuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsPiecewiseContinuousOn f a b) :
    ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt (fun u ↦ ∫ s in a..u, f s) (f t) t := by
  have hint := IsPiecewiseContinuousOn.intervalIntegrable hab hf
  obtain ⟨F, _, hcont, -⟩ := hf
  have hcont_ioo := hcont.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self)
  have hopen : IsOpen (Ioo a b \ (F : Set ℝ)) := isOpen_Ioo.sdiff F.finite_toSet.isClosed
  exact ⟨F, fun t ht ↦ intervalIntegral.integral_hasDerivAt_right (hint.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le ht.1.1.le]; exact Icc_subset_Icc_right ht.1.2.le))
    (hcont_ioo.stronglyMeasurableAtFilter hopen t ht)
    ((hcont_ioo.continuousWithinAt ht).continuousAt (hopen.mem_nhds ht))⟩

/-- Mean-value derivative gluing across an interior point `x₀ ∈ (a, b)`: if `f` is continuous on
`[a, b]`, has derivative `g t` on `(a, x₀)` and `(x₀, b)`, and `g` is continuous at `x₀`, then
`HasDerivAt f (g x₀) x₀`. -/
theorem hasDerivAt_of_left_right {f g : ℝ → ℝ} {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (hcont : ContinuousOn f (Icc a b)) (hleft : ∀ t ∈ Ioo a x₀, HasDerivAt f (g t) t)
    (hright : ∀ t ∈ Ioo x₀ b, HasDerivAt f (g t) t) (hg : ContinuousAt g x₀) :
    HasDerivAt f (g x₀) x₀ := by
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨min δ (min (x₀ - a) (b - x₀)),
    lt_min hδ_pos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)), fun y hy_dist ↦ ?_⟩
  rw [Real.dist_eq] at hy_dist ⊢
  rw [sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
  by_cases hy_eq : y = x₀
  · subst hy_eq; simpa using hε
  have hy_lt_δ : |y - x₀| < δ := lt_of_lt_of_le hy_dist (min_le_left _ _)
  have hy_gt_a : a < y := by
    have := lt_of_lt_of_le hy_dist ((min_le_right _ _).trans (min_le_left _ _))
    linarith [neg_abs_le (y - x₀)]
  have hy_lt_b : y < b := by
    have := lt_of_lt_of_le hy_dist ((min_le_right _ _).trans (min_le_right _ _))
    linarith [le_abs_self (y - x₀)]
  have hnorm_eq : ‖y - x₀‖⁻¹ * ‖f y - f x₀ - (y - x₀) • g x₀‖ =
      |(f y - f x₀) / (y - x₀) - g x₀| := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, ← abs_inv, ← abs_mul]
    congr 1; field_simp [sub_ne_zero.mpr hy_eq]
  rw [hnorm_eq]
  rcases lt_or_gt_of_ne hy_eq with hlt | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f g hlt
      (hcont.mono (Icc_subset_Icc hy_gt_a.le hx₀.2.le))
      fun t ht ↦ hleft t ⟨hy_gt_a.trans ht.1, ht.2⟩
    have hc_dist : dist c x₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
      rw [abs_of_neg (sub_neg.mpr hlt)] at hy_lt_δ; linarith [hc_mem.1]
    have hslope : (f y - f x₀) / (y - x₀) = g c := by
      rw [hc_eq]; field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne']; ring
    rw [hslope]; simpa only [Real.dist_eq] using hδ hc_dist
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f g hgt
      (hcont.mono (Icc_subset_Icc hx₀.1.le hy_lt_b.le))
      fun t ht ↦ hright t ⟨ht.1, ht.2.trans hy_lt_b⟩
    have hc_dist : dist c x₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
      rw [abs_of_pos (sub_pos.mpr hgt)] at hy_lt_δ; linarith [hc_mem.2]
    rw [hc_eq.symm]; simpa only [Real.dist_eq] using hδ hc_dist

/-- Global mean-value derivative gluing across `x₀ : ℝ`. -/
theorem hasDerivAt_of_left_right_univ {f g : ℝ → ℝ} (x₀ : ℝ) (hcont : Continuous f)
    (hleft : ∀ t < x₀, HasDerivAt f (g t) t) (hright : ∀ t > x₀, HasDerivAt f (g t) t)
    (hg : ContinuousAt g x₀) : HasDerivAt f (g x₀) x₀ :=
  hasDerivAt_of_left_right (a := x₀ - 1) (b := x₀ + 1) ⟨by linarith, by linarith⟩
    hcont.continuousOn (fun _ ht ↦ hleft _ ht.2) (fun _ ht ↦ hright _ ht.1) hg

private lemma hazard_ode_is_solution {t_f : ℝ} (htf : 0 ≤ t_f) {α : ℝ → ℝ}
    (hα : IsPiecewiseContinuousOn α 0 t_f) :
    (fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, α s)) 0 = 1 ∧
      ContinuousOn (fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, α s)) (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ α t * Real.exp (-∫ s in (0 : ℝ)..t, α s)) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt (fun u ↦ Real.exp (-∫ s in (0 : ℝ)..u, α s))
          (-α t * Real.exp (-∫ s in (0 : ℝ)..t, α s)) t := by
  have hy_cont : ContinuousOn (fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, α s)) (Icc 0 t_f) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_integral_of_piecewiseContinuousOn htf hα).neg
  obtain ⟨F, hG_deriv⟩ := hasDerivAt_integral_of_piecewiseContinuousOn htf hα
  exact ⟨by simp, hy_cont, (hα.mul_continuousOn hy_cont).intervalIntegrable htf, F,
    fun t ht ↦ ((hG_deriv t ht).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)⟩

private lemma hazard_ode_unique {t_f : ℝ} (htf : 0 ≤ t_f) {α y : ℝ → ℝ}
    (hα : IsPiecewiseContinuousOn α 0 t_f) (hy₀ : y 0 = 1) (hy_cont : ContinuousOn y (Icc 0 t_f))
    (hy_deriv : ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ), HasDerivAt y (-α t * y t) t) :
    ∀ t ∈ Icc 0 t_f, y t = Real.exp (-∫ s in (0 : ℝ)..t, α s) := by
  classical
  obtain ⟨F₁, hderiv₁⟩ := hy_deriv
  obtain ⟨F₂, hderiv₂⟩ := hasDerivAt_integral_of_piecewiseContinuousOn htf hα
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, α s
  have hq_cont : ContinuousOn (fun t ↦ y t * Real.exp (G t)) (Icc 0 t_f) := hy_cont.mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_integral_of_piecewiseContinuousOn htf hα))
  have hconst := eq_of_hasDerivAt_zero_off_finset (F := F₁ ∪ F₂) htf hq_cont fun t ht ↦ by
    have ht₁ : t ∉ (F₁ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
    have ht₂ : t ∉ (F₂ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
    exact ((hderiv₁ t ⟨ht.1, ht₁⟩).mul (hderiv₂ t ⟨ht.1, ht₂⟩).exp).congr_deriv (by ring)
  intro t ht; have hqt := hconst t ht
  simp only [G, intervalIntegral.integral_same, Real.exp_zero, mul_one, hy₀] at hqt
  calc y t = (y t * Real.exp (G t)) * Real.exp (-G t) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (-G t) := by rw [hqt, one_mul]

end PiecewiseContinuity

/-! ### 2. Unnormalized SI Dynamics, Survival Hazard, and Normalized SISDG -/

section GameDefinitions

/-- Solution predicate for the unnormalized SI epidemic dynamics with transmission rate `β`,
population size `N`, initial infected measure `I₀`, and relative transmission factor `osigma`. -/
def IsUnnormSISolution (β N I₀ t_f : ℝ) (osigma S I : ℝ → ℝ) : Prop :=
  S 0 = N - I₀ ∧ I 0 = I₀ ∧ ContinuousOn S (Icc 0 t_f) ∧ ContinuousOn I (Icc 0 t_f) ∧
    IntervalIntegrable (fun t ↦ osigma t * β * S t * I t) volume 0 t_f ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      HasDerivAt S (-osigma t * β * S t * I t) t ∧ HasDerivAt I (osigma t * β * S t * I t) t
/-- Definitional equality for `IsUnnormSISolution`. -/
theorem isUnnormSISolution_def (β N I₀ t_f : ℝ) (osigma S I : ℝ → ℝ) :
    IsUnnormSISolution β N I₀ t_f osigma S I = (S 0 = N - I₀ ∧ I 0 = I₀ ∧
      ContinuousOn S (Icc 0 t_f) ∧ ContinuousOn I (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ osigma t * β * S t * I t) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt S (-osigma t * β * S t * I t) t ∧
          HasDerivAt I (osigma t * β * S t * I t) t) := rfl
/-- Logical characterization of `IsUnnormSISolution`. -/
@[simp, grind =] theorem isUnnormSISolution_iff {β N I₀ t_f : ℝ} {osigma S I : ℝ → ℝ} :
    IsUnnormSISolution β N I₀ t_f osigma S I ↔ S 0 = N - I₀ ∧ I 0 = I₀ ∧
      ContinuousOn S (Icc 0 t_f) ∧ ContinuousOn I (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ osigma t * β * S t * I t) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt S (-osigma t * β * S t * I t) t ∧
          HasDerivAt I (osigma t * β * S t * I t) t := Iff.rfl

/-- Total population conservation `S t + I t = N` along any unnormalized SI solution. -/
theorem isUnnormSISolution_sum_eq_const {β N I₀ t_f : ℝ} {osigma S I : ℝ → ℝ}
    (h : IsUnnormSISolution β N I₀ t_f osigma S I) : ∀ t ∈ Icc 0 t_f, S t + I t = N := by
  intro t ht; obtain ⟨hS₀, hI₀, hS_cont, hI_cont, -, F, hderiv⟩ := h
  have hconst := eq_of_hasDerivAt_zero_off_finset (F := F) (ht.1.trans ht.2)
    (f := fun s ↦ S s + I s) (hS_cont.add hI_cont) fun s hs ↦
      ((hderiv s hs).1.add (hderiv s hs).2).congr_deriv (by ring)
  linarith [hconst t ht]

/-- Solution predicate for the individual susceptibility survival probability `ps`. -/
def IsUnnormSurvivalProb (β t_f : ℝ) (σ : ℝ → ℝ) (cs I ps : ℝ → ℝ) : Prop :=
  ps 0 = 1 ∧ ContinuousOn ps (Icc 0 t_f) ∧
    IntervalIntegrable (fun t ↦ σ (cs t) * β * I t * ps t) volume 0 t_f ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      HasDerivAt ps (-σ (cs t) * β * I t * ps t) t
/-- Definitional equality for `IsUnnormSurvivalProb`. -/
theorem isUnnormSurvivalProb_def (β t_f : ℝ) (σ : ℝ → ℝ) (cs I ps : ℝ → ℝ) :
    IsUnnormSurvivalProb β t_f σ cs I ps = (ps 0 = 1 ∧ ContinuousOn ps (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ σ (cs t) * β * I t * ps t) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt ps (-σ (cs t) * β * I t * ps t) t) := rfl
/-- Logical characterization of `IsUnnormSurvivalProb`. -/
@[simp, grind =] theorem isUnnormSurvivalProb_iff {β t_f : ℝ} {σ : ℝ → ℝ} {cs I ps : ℝ → ℝ} :
    IsUnnormSurvivalProb β t_f σ cs I ps ↔ ps 0 = 1 ∧ ContinuousOn ps (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ σ (cs t) * β * I t * ps t) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt ps (-σ (cs t) * β * I t * ps t) t := Iff.rfl

/-- Exponential hazard formula for the unnormalized survival probability `ps` on `[0, t_f]`. -/
theorem isUnnormSurvivalProb_eq_exp {β t_f : ℝ} {σ cs I ps : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hps : IsUnnormSurvivalProb β t_f σ cs I ps) (hcs : IsPiecewiseContinuousOn cs 0 t_f)
    (hI : ContinuousOn I (Icc 0 t_f)) (hσ : Continuous σ) :
    ∀ t ∈ Icc 0 t_f, ps t = Real.exp (-∫ s in (0 : ℝ)..t, σ (cs s) * β * I s) := by
  obtain ⟨hps₀, hps_cont, -, F, hps_deriv⟩ := hps
  exact hazard_ode_unique htf
    (hcs.comp₂ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ σ p.1 * β * p.2) hI)
    hps₀ hps_cont ⟨F, fun t ht ↦ (hps_deriv t ht).congr_deriv (by ring)⟩

/-- Strict positivity of the unnormalized survival probability `ps` on `[0, t_f]`. -/
theorem isUnnormSurvivalProb_pos {β t_f : ℝ} {σ cs I ps : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hps : IsUnnormSurvivalProb β t_f σ cs I ps) (hcs : IsPiecewiseContinuousOn cs 0 t_f)
    (hI : ContinuousOn I (Icc 0 t_f)) (hσ : Continuous σ) :
    ∀ t ∈ Icc 0 t_f, 0 < ps t := fun t ht ↦ by
  rw [isUnnormSurvivalProb_eq_exp htf hps hcs hI hσ t ht]; exact Real.exp_pos _

/-- Raw expected disutility accumulated across infection times and survival to `t_f`. -/
noncomputable def rawExpectedDisutility (h t_f β : ℝ) (σ Ci cs I ps : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..t_f,
    ((∫ τ in (0 : ℝ)..t, Real.exp (-h * τ) * cs τ) + Ci t * Real.exp (-h * t)) *
      (σ (cs t) * β * I t * ps t)) + ps t_f * ∫ t in (0 : ℝ)..t_f, Real.exp (-h * t) * cs t
/-- Definitional equality for `rawExpectedDisutility`. -/
theorem rawExpectedDisutility_def (h t_f β : ℝ) : rawExpectedDisutility h t_f β = fun σ Ci cs I ps ↦
    (∫ t in (0 : ℝ)..t_f,
      ((∫ τ in (0 : ℝ)..t, Real.exp (-h * τ) * cs τ) + Ci t * Real.exp (-h * t)) *
        (σ (cs t) * β * I t * ps t)) +
      ps t_f * ∫ t in (0 : ℝ)..t_f, Real.exp (-h * t) * cs t := rfl
/-- Pointwise evaluation of `rawExpectedDisutility`. -/
@[simp, grind =] theorem rawExpectedDisutility_apply (h t_f β : ℝ) (σ Ci cs I ps : ℝ → ℝ) :
    rawExpectedDisutility h t_f β σ Ci cs I ps =
      (∫ t in (0 : ℝ)..t_f,
        ((∫ τ in (0 : ℝ)..t, Real.exp (-h * τ) * cs τ) + Ci t * Real.exp (-h * t)) *
          (σ (cs t) * β * I t * ps t)) +
        ps t_f * ∫ t in (0 : ℝ)..t_f, Real.exp (-h * t) * cs t := rfl

/-- Single-integral discounted expected disutility after integration by parts. -/
noncomputable def discountedDisutility (h t_f β : ℝ) (σ Ci cs I ps : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..t_f, Real.exp (-h * t) * (cs t + σ (cs t) * β * I t * Ci t) * ps t
/-- Definitional equality for `discountedDisutility`. -/
theorem discountedDisutility_def (h t_f β : ℝ) : discountedDisutility h t_f β = fun σ Ci cs I ps ↦
    ∫ t in (0 : ℝ)..t_f, Real.exp (-h * t) * (cs t + σ (cs t) * β * I t * Ci t) * ps t := rfl
/-- Pointwise evaluation of `discountedDisutility`. -/
@[simp, grind =] theorem discountedDisutility_apply (h t_f β : ℝ) (σ Ci cs I ps : ℝ → ℝ) :
    discountedDisutility h t_f β σ Ci cs I ps =
      ∫ t in (0 : ℝ)..t_f, Real.exp (-h * t) * (cs t + σ (cs t) * β * I t * Ci t) * ps t := rfl

/-- Integration-by-parts identity equating raw and discounted expected disutilities. -/
theorem rawExpectedDisutility_eq_discountedDisutility {h t_f β : ℝ} {σ Ci cs I ps : ℝ → ℝ}
    (htf : 0 ≤ t_f) (hps : IsUnnormSurvivalProb β t_f σ cs I ps)
    (hcs : IsPiecewiseContinuousOn cs 0 t_f) (hCi : ContinuousOn Ci (Icc 0 t_f))
    (hI : ContinuousOn I (Icc 0 t_f)) (hσ : Continuous σ) :
    rawExpectedDisutility h t_f β σ Ci cs I ps = discountedDisutility h t_f β σ Ci cs I ps := by
  classical
  obtain ⟨hps₀, hps_cont, -, F₂, hps_deriv⟩ := hps
  have hf_cost_pw := hcs.comp₂ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 * p.1)
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.exp (-h * t)) (Icc 0 t_f))
  let A : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, Real.exp (-h * τ) * cs τ
  have hA_cont := continuousOn_integral_of_piecewiseContinuousOn htf hf_cost_pw
  obtain ⟨F₁, hA_deriv⟩ := hasDerivAt_integral_of_piecewiseContinuousOn htf hf_cost_pw
  have hIps_cont : ContinuousOn (fun t ↦ I t * ps t) (Icc 0 t_f) := by fun_prop
  have hint₁ : IntervalIntegrable (fun t ↦ Real.exp (-h * t) * cs t * ps t) volume 0 t_f := by
    simpa only [mul_left_comm, mul_assoc] using (hcs.mul_continuousOn
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.exp (-h * t) * ps t)
        (Icc 0 t_f))).intervalIntegrable htf
  have hint_prod (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 t_f)) :
      IntervalIntegrable (fun t ↦ g t * (σ (cs t) * β * I t * ps t)) volume 0 t_f := by
    simpa only [mul_assoc] using hcs.intervalIntegrable_comp₃
      (fun p ↦ p.2.1 * (σ p.1 * β * p.2.2)) htf hg hIps_cont
  have hint₂ := hint_prod A hA_cont
  have hint₃ := hint_prod _ (by fun_prop : ContinuousOn (fun t : ℝ ↦ Ci t * Real.exp (-h * t))
    (Icc 0 t_f))
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F₁ ∪ F₂)
    (γ := fun t ↦ A t * ps t)
    ((uIcc_of_le htf).symm ▸ (by fun_prop : ContinuousOn (fun t ↦ A t * ps t) (Icc 0 t_f)))
    (fun t ht ↦ by
      rw [min_eq_left htf, max_eq_right htf] at ht
      have ht₁ : t ∉ (F₁ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      have ht₂ : t ∉ (F₂ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      exact ((hA_deriv t ⟨ht.1, ht₁⟩).mul (hps_deriv t ⟨ht.1, ht₂⟩)).congr_deriv (by ring))
    (hint₁.sub hint₂)
  rw [show A 0 = 0 from intervalIntegral.integral_same, zero_mul, sub_zero,
    intervalIntegral.integral_sub hint₁ hint₂] at hibp
  rw [rawExpectedDisutility_apply, discountedDisutility_apply,
    show (∫ t in (0 : ℝ)..t_f, (A t + Ci t * Real.exp (-h * t)) * (σ (cs t) * β * I t * ps t)) =
      (∫ t in (0 : ℝ)..t_f, A t * (σ (cs t) * β * I t * ps t)) +
        ∫ t in (0 : ℝ)..t_f, Ci t * Real.exp (-h * t) * (σ (cs t) * β * I t * ps t) by
      rw [← intervalIntegral.integral_add hint₂ hint₃]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring]
  have hcomb : (∫ t in (0 : ℝ)..t_f, Real.exp (-h * t) * cs t * ps t) +
      ∫ t in (0 : ℝ)..t_f, Ci t * Real.exp (-h * t) * (σ (cs t) * β * I t * ps t) =
      ∫ t in (0 : ℝ)..t_f, Real.exp (-h * t) * (cs t + σ (cs t) * β * I t * Ci t) * ps t := by
    rw [← intervalIntegral.integral_add hint₁ hint₃]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  linarith [mul_comm (ps t_f) (A t_f)]

/-- Threshold-linear relative infection risk `σ(z) = max 0 (1 - m * z)`. -/
def thresholdRisk (m z : ℝ) : ℝ := max 0 (1 - m * z)
/-- Definitional equality for `thresholdRisk`. -/
theorem thresholdRisk_def (m : ℝ) : thresholdRisk m = fun z ↦ max 0 (1 - m * z) := rfl
/-- Pointwise evaluation of `thresholdRisk`. -/
@[simp, grind =]
theorem thresholdRisk_apply (m z : ℝ) : thresholdRisk m z = max 0 (1 - m * z) := rfl
/-- At zero spending `z = 0`, the relative infection risk equals `1`. -/
theorem thresholdRisk_zero (m : ℝ) : thresholdRisk m 0 = 1 := by simp [thresholdRisk_apply]
/-- The threshold-linear infection risk is always nonnegative. -/
theorem thresholdRisk_nonneg (m z : ℝ) : 0 ≤ thresholdRisk m z := le_max_left _ _
/-- For `0 ≤ m` and `0 ≤ z`, the threshold-linear infection risk is at most `1`. -/
theorem thresholdRisk_le_one {m z : ℝ} (hm : 0 ≤ m) (hz : 0 ≤ z) : thresholdRisk m z ≤ 1 :=
  max_le zero_le_one (by nlinarith)
/-- Above the saturation threshold `1 ≤ m * z`, the relative infection risk vanishes. -/
theorem thresholdRisk_eq_zero_of_ge {m z : ℝ} (h : 1 ≤ m * z) : thresholdRisk m z = 0 :=
  max_eq_left (by linarith)
/-- Below the saturation threshold `m * z ≤ 1`, the relative infection risk equals `1 - m * z`. -/
theorem thresholdRisk_eq_of_le {m z : ℝ} (h : m * z ≤ 1) : thresholdRisk m z = 1 - m * z :=
  max_eq_right (by linarith)
/-- For `0 ≤ m`, `z ↦ thresholdRisk m z` is antitone on `ℝ`. -/
theorem thresholdRisk_antitoneOn {m : ℝ} (hm : 0 ≤ m) : AntitoneOn (thresholdRisk m) univ :=
  fun _ _ _ _ hxy ↦ max_le_max_left 0 (by nlinarith)

/-- For every `m : ℝ`, `z ↦ thresholdRisk m z` is convex on `ℝ`. -/
theorem thresholdRisk_convexOn (m : ℝ) : ConvexOn ℝ univ (thresholdRisk m) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [thresholdRisk_apply, smul_eq_mul]; refine max_le (by positivity) ?_
  calc 1 - m * (a * x + b * y) = (a + b) * 1 - m * (a * x + b * y) := by rw [hab, one_mul]
    _ = a * (1 - m * x) + b * (1 - m * y) := by ring
    _ ≤ a * max 0 (1 - m * x) + b * max 0 (1 - m * y) := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

/-- Solution predicate for the normalized SISDG population prevalence ODE on `[0, t_f]`. -/
def IsSISDGPrevalence (m t_f I₀ : ℝ) (cbar I : ℝ → ℝ) : Prop :=
  I 0 = I₀ ∧ ContinuousOn I (Icc 0 t_f) ∧
    IntervalIntegrable (fun t ↦ thresholdRisk m (cbar t) * I t * (1 - I t)) volume 0 t_f ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      HasDerivAt I (thresholdRisk m (cbar t) * I t * (1 - I t)) t
/-- Definitional equality for `IsSISDGPrevalence`. -/
theorem isSISDGPrevalence_def (m t_f I₀ : ℝ) (cbar I : ℝ → ℝ) :
    IsSISDGPrevalence m t_f I₀ cbar I = (I 0 = I₀ ∧ ContinuousOn I (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ thresholdRisk m (cbar t) * I t * (1 - I t)) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt I (thresholdRisk m (cbar t) * I t * (1 - I t)) t) := rfl
/-- Logical characterization of `IsSISDGPrevalence`. -/
@[simp, grind =] theorem isSISDGPrevalence_iff {m t_f I₀ : ℝ} {cbar I : ℝ → ℝ} :
    IsSISDGPrevalence m t_f I₀ cbar I ↔ I 0 = I₀ ∧ ContinuousOn I (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ thresholdRisk m (cbar t) * I t * (1 - I t)) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt I (thresholdRisk m (cbar t) * I t * (1 - I t)) t := Iff.rfl

/-- Solution predicate for the normalized SISDG survival probability ODE on `[0, t_f]`. -/
def IsSISDGSurvival (m t_f : ℝ) (c I p : ℝ → ℝ) : Prop :=
  p 0 = 1 ∧ ContinuousOn p (Icc 0 t_f) ∧
    IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * p t) volume 0 t_f ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      HasDerivAt p (-thresholdRisk m (c t) * I t * p t) t
/-- Definitional equality for `IsSISDGSurvival`. -/
theorem isSISDGSurvival_def (m t_f : ℝ) (c I p : ℝ → ℝ) :
    IsSISDGSurvival m t_f c I p = (p 0 = 1 ∧ ContinuousOn p (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * p t) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt p (-thresholdRisk m (c t) * I t * p t) t) := rfl
/-- Logical characterization of `IsSISDGSurvival`. -/
@[simp, grind =] theorem isSISDGSurvival_iff {m t_f : ℝ} {c I p : ℝ → ℝ} :
    IsSISDGSurvival m t_f c I p ↔ p 0 = 1 ∧ ContinuousOn p (Icc 0 t_f) ∧
      IntervalIntegrable (fun t ↦ thresholdRisk m (c t) * I t * p t) volume 0 t_f ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
        HasDerivAt p (-thresholdRisk m (c t) * I t * p t) t := Iff.rfl

/-- Closed-form population infected fraction `I(t)` under population strategy `cbar`. -/
noncomputable def sisdgPrevalence (m I₀ : ℝ) (cbar : ℝ → ℝ) (t : ℝ) : ℝ :=
  I₀ / (I₀ + (1 - I₀) * Real.exp (-∫ s in (0 : ℝ)..t, thresholdRisk m (cbar s)))
/-- Definitional equality for `sisdgPrevalence`. -/
theorem sisdgPrevalence_def (m I₀ : ℝ) (cbar : ℝ → ℝ) : sisdgPrevalence m I₀ cbar = fun t ↦
    I₀ / (I₀ + (1 - I₀) * Real.exp (-∫ s in (0 : ℝ)..t, thresholdRisk m (cbar s))) := rfl
/-- Pointwise evaluation of `sisdgPrevalence`. -/
@[simp, grind =] theorem sisdgPrevalence_apply (m I₀ : ℝ) (cbar : ℝ → ℝ) (t : ℝ) :
    sisdgPrevalence m I₀ cbar t =
      I₀ / (I₀ + (1 - I₀) * Real.exp (-∫ s in (0 : ℝ)..t, thresholdRisk m (cbar s))) := rfl
/-- At `t = 0`, `sisdgPrevalence` equals `I₀`. -/
theorem sisdgPrevalence_zero (m I₀ : ℝ) (cbar : ℝ → ℝ) :
    sisdgPrevalence m I₀ cbar 0 = I₀ := by simp [sisdgPrevalence_apply]

/-- Closed-form individual susceptibility survival probability `p(t)` under `c` and `I`. -/
noncomputable def sisdgSurvival (m : ℝ) (c I : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..t, thresholdRisk m (c s) * I s)
/-- Definitional equality for `sisdgSurvival`. -/
theorem sisdgSurvival_def (m : ℝ) (c I : ℝ → ℝ) :
    sisdgSurvival m c I = fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, thresholdRisk m (c s) * I s) := rfl
/-- Pointwise evaluation of `sisdgSurvival`. -/
@[simp, grind =] theorem sisdgSurvival_apply (m : ℝ) (c I : ℝ → ℝ) (t : ℝ) :
    sisdgSurvival m c I t = Real.exp (-∫ s in (0 : ℝ)..t, thresholdRisk m (c s) * I s) := rfl
/-- At `t = 0`, `sisdgSurvival` equals `1`. -/
theorem sisdgSurvival_zero (m : ℝ) (c I : ℝ → ℝ) : sisdgSurvival m c I 0 = 1 := by
  simp [sisdgSurvival_apply]

private lemma logistic_den_pos {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    0 < I₀ + (1 - I₀) * Real.exp (-u) := by
  have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rcases hI₀.1.eq_or_lt with rfl | hpos
  · simpa using hexp
  · nlinarith [hI₀.2]

@[fun_prop] private lemma continuous_thresholdRisk (m : ℝ) : Continuous (thresholdRisk m) := by
  rw [thresholdRisk_def]; fun_prop

private lemma IsPiecewiseContinuousOn.thresholdRisk_mul (m : ℝ) {a b : ℝ} {c g : ℝ → ℝ}
    (hc : IsPiecewiseContinuousOn c a b) (hg : ContinuousOn g (Icc a b)) :
    IsPiecewiseContinuousOn (fun t ↦ thresholdRisk m (c t) * g t) a b :=
  hc.comp₂ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ thresholdRisk m p.1 * p.2) hg

/-- `sisdgPrevalence` solves the normalized SISDG prevalence ODE on `[0, t_f]`. -/
theorem isSISDGPrevalence_sisdgPrevalence {m t_f I₀ : ℝ} {cbar : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) :
    IsSISDGPrevalence m t_f I₀ cbar (sisdgPrevalence m I₀ cbar) := by
  have hr_pw := hcbar.comp (continuous_thresholdRisk m)
  let U : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, thresholdRisk m (cbar s)
  have hU_cont := continuousOn_integral_of_piecewiseContinuousOn htf hr_pw
  have hden_cont : ContinuousOn (fun t ↦ I₀ + (1 - I₀) * Real.exp (-U t)) (Icc 0 t_f) := by
    fun_prop
  have hI_cont : ContinuousOn (sisdgPrevalence m I₀ cbar) (Icc 0 t_f) := by
    rw [sisdgPrevalence_def]
    exact continuousOn_const.div hden_cont fun t _ ↦ (logistic_den_pos hI₀ (U t)).ne'
  have hint : IntervalIntegrable (fun t ↦ thresholdRisk m (cbar t) *
      sisdgPrevalence m I₀ cbar t * (1 - sisdgPrevalence m I₀ cbar t)) volume 0 t_f := by
    simpa only [mul_assoc] using (hr_pw.mul_continuousOn
      (by fun_prop : ContinuousOn (fun t ↦ sisdgPrevalence m I₀ cbar t *
        (1 - sisdgPrevalence m I₀ cbar t)) (Icc 0 t_f))).intervalIntegrable htf
  obtain ⟨F, hU_deriv⟩ := hasDerivAt_integral_of_piecewiseContinuousOn htf hr_pw
  refine ⟨sisdgPrevalence_zero m I₀ cbar, hI_cont, hint, F, fun t ht ↦ ?_⟩
  have hden_pos := logistic_den_pos hI₀ (U t)
  have hden_deriv : HasDerivAt (fun s ↦ I₀ + (1 - I₀) * Real.exp (-U s))
      (-(thresholdRisk m (cbar t) * ((1 - I₀) * Real.exp (-U t)))) t :=
    (((hU_deriv t ht).neg.exp.const_mul (1 - I₀)).const_add I₀).congr_deriv
      (by dsimp only [U]; simp only [Pi.neg_apply]; ring)
  refine ((hasDerivAt_const t I₀).div hden_deriv hden_pos.ne').congr_deriv ?_
  have hne : I₀ + (1 - I₀) * Real.exp (-∫ s in (0 : ℝ)..t, thresholdRisk m (cbar s)) ≠ 0 :=
    hden_pos.ne'
  simp only [sisdgPrevalence_apply, U]; field_simp [hne]; ring

/-- Continuity of the closed-form SISDG prevalence trajectory on `[0, t_f]`. -/
theorem continuousOn_sisdgPrevalence {m t_f I₀ : ℝ} {cbar : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hcbar : IsPiecewiseContinuousOn cbar 0 t_f) :
    ContinuousOn (sisdgPrevalence m I₀ cbar) (Icc 0 t_f) :=
  (isSISDGPrevalence_sisdgPrevalence htf hI₀ hcbar).2.1

/-- Uniqueness of solutions to the normalized SISDG prevalence ODE on `[0, t_f]`. -/
theorem eq_sisdgPrevalence {m t_f I₀ : ℝ} {cbar I : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hcbar : IsPiecewiseContinuousOn cbar 0 t_f)
    (hI : IsSISDGPrevalence m t_f I₀ cbar I) :
    ∀ t ∈ Icc 0 t_f, I t = sisdgPrevalence m I₀ cbar t := by
  classical
  obtain ⟨hI_init, hI_cont, -, F₁, hI_deriv⟩ := hI
  obtain ⟨hJ_init, hJ_cont, -, F₂, hJ_deriv⟩ :=
    isSISDGPrevalence_sisdgPrevalence (m := m) htf hI₀ hcbar
  let J : ℝ → ℝ := sisdgPrevalence m I₀ cbar
  let q : ℝ → ℝ := fun t ↦ 2 * thresholdRisk m (cbar t) * (1 - I t - J t)
  have hq_pw : IsPiecewiseContinuousOn q 0 t_f :=
    hcbar.comp₂ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * thresholdRisk m p.1 * p.2)
      (by fun_prop : ContinuousOn (fun t ↦ 1 - I t - J t) (Icc 0 t_f))
  let Q : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, q s
  obtain ⟨F₃, hQ_deriv⟩ := hasDerivAt_integral_of_piecewiseContinuousOn htf hq_pw
  have hQ_cont := continuousOn_integral_of_piecewiseContinuousOn htf hq_pw
  have hconst := eq_of_hasDerivAt_zero_off_finset (F := F₁ ∪ F₂ ∪ F₃) htf
    (by fun_prop : ContinuousOn (fun t ↦ (I t - J t) ^ 2 * Real.exp (-Q t)) (Icc 0 t_f))
    fun t ht ↦ by
      have ht₁ : t ∉ (F₁ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      have ht₂ : t ∉ (F₂ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      have ht₃ : t ∉ (F₃ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      exact (((hI_deriv t ⟨ht.1, ht₁⟩).sub (hJ_deriv t ⟨ht.1, ht₂⟩)).pow 2 |>.mul
        (hQ_deriv t ⟨ht.1, ht₃⟩).neg.exp).congr_deriv
        (by dsimp only [q, J, Q]; simp only [Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]; ring)
  intro t ht; have hHt := hconst t ht
  simp only [Q, J, hI_init, hJ_init, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul] at hHt
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hHt).resolve_right (Real.exp_pos _).ne'))

/-- `sisdgSurvival` solves the normalized SISDG survival ODE on `[0, t_f]`. -/
theorem isSISDGSurvival_sisdgSurvival {m t_f : ℝ} {c I : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hc : IsPiecewiseContinuousOn c 0 t_f) (hI : ContinuousOn I (Icc 0 t_f)) :
    IsSISDGSurvival m t_f c I (sisdgSurvival m c I) := by
  obtain ⟨h0, hcont, hint, F, hderiv⟩ := hazard_ode_is_solution htf (hc.thresholdRisk_mul m hI)
  exact ⟨h0, hcont, hint, F, fun t ht ↦ (hderiv t ht).congr_deriv
    (by rw [sisdgSurvival_apply]; ring)⟩

/-- Continuity of the closed-form SISDG survival probability on `[0, t_f]`. -/
theorem continuousOn_sisdgSurvival {m t_f : ℝ} {c I : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hc : IsPiecewiseContinuousOn c 0 t_f) (hI : ContinuousOn I (Icc 0 t_f)) :
    ContinuousOn (sisdgSurvival m c I) (Icc 0 t_f) :=
  (isSISDGSurvival_sisdgSurvival htf hc hI).2.1

/-- Uniqueness of solutions to the normalized SISDG survival ODE on `[0, t_f]`. -/
theorem eq_sisdgSurvival {m t_f : ℝ} {c I p : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hc : IsPiecewiseContinuousOn c 0 t_f) (hI : ContinuousOn I (Icc 0 t_f))
    (hp : IsSISDGSurvival m t_f c I p) :
    ∀ t ∈ Icc 0 t_f, p t = sisdgSurvival m c I t := by
  obtain ⟨hp₀, hp_cont, -, F, hp_deriv⟩ := hp
  exact hazard_ode_unique htf (hc.thresholdRisk_mul m hI) hp₀ hp_cont
    ⟨F, fun t ht ↦ (hp_deriv t ht).congr_deriv (by ring)⟩

/-- Normalized SISDG expected disutility `D(c, cbar)` over horizon `[0, t_f]`. -/
noncomputable def sisdgDisutility (m t_f I₀ : ℝ) (c cbar : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..t_f,
    (c t + thresholdRisk m (c t) * sisdgPrevalence m I₀ cbar t) *
      sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t
/-- Definitional equality for `sisdgDisutility`. -/
theorem sisdgDisutility_def (m t_f I₀ : ℝ) : sisdgDisutility m t_f I₀ = fun c cbar ↦
    ∫ t in (0 : ℝ)..t_f,
      (c t + thresholdRisk m (c t) * sisdgPrevalence m I₀ cbar t) *
        sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t := rfl
/-- Pointwise evaluation of `sisdgDisutility`. -/
@[simp, grind =] theorem sisdgDisutility_apply (m t_f I₀ : ℝ) (c cbar : ℝ → ℝ) :
    sisdgDisutility m t_f I₀ c cbar =
      ∫ t in (0 : ℝ)..t_f,
        (c t + thresholdRisk m (c t) * sisdgPrevalence m I₀ cbar t) *
          sisdgSurvival m c (sisdgPrevalence m I₀ cbar) t := rfl

/-- Evaluation of `sisdgDisutility` along any solution pair `(I, p)`. -/
theorem sisdgDisutility_eq_of_isSISDG {m t_f I₀ : ℝ} {c cbar I p : ℝ → ℝ} (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Icc 0 1) (hc : IsPiecewiseContinuousOn c 0 t_f)
    (hcbar : IsPiecewiseContinuousOn cbar 0 t_f)
    (hI : IsSISDGPrevalence m t_f I₀ cbar I) (hp : IsSISDGSurvival m t_f c I p) :
    sisdgDisutility m t_f I₀ c cbar =
      ∫ t in (0 : ℝ)..t_f, (c t + thresholdRisk m (c t) * I t) * p t := by
  have hI_eq := eq_sisdgPrevalence htf hI₀ hcbar hI
  have hp_eq := eq_sisdgSurvival htf hc hI.2.1 hp
  rw [sisdgDisutility_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le htf] at ht
  rw [hI_eq t ht, hp_eq t ht, sisdgSurvival_apply, sisdgSurvival_apply]
  congr 3; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; rw [hI_eq s ⟨hs.1, hs.2.trans ht.2⟩]

/-- **Dimensional unit-rescaling equivalence**: rescaling population by `N > 0`, time by
`(β * N)⁻¹ > 0`, and money by `C_i > 0` (at zero discounting `h = 0` and constant infection cost
`C_i`) reduces any unnormalized SI epidemic and survival trajectory to the normalized SISDG with
`t_f = β * N * T_f`, `I₀ = I₀_raw / N`, `m = m_raw * C_i * β * N`, and scales expected
disutility by `C_i`. -/
theorem unnorm_to_sisdg_equivalence {β N C_i m_raw T_f I₀_raw : ℝ}
    {cs ocs S I ps : ℝ → ℝ} (hβ : 0 < β) (hN : 0 < N) (hCi : 0 < C_i)
    (hTf : 0 ≤ T_f) (hI₀_raw : I₀_raw ∈ Icc 0 N) (hcs : IsPiecewiseContinuousOn cs 0 T_f)
    (hocs : IsPiecewiseContinuousOn ocs 0 T_f)
    (hSI : IsUnnormSISolution β N I₀_raw T_f (fun t ↦ thresholdRisk m_raw (ocs t)) S I)
    (hps : IsUnnormSurvivalProb β T_f (thresholdRisk m_raw) cs I ps) :
    let k := β * N
    let t_f := k * T_f
    let I₀ := I₀_raw / N
    let m := m_raw * C_i * k
    let c := fun τ ↦ cs (τ / k) / (C_i * k)
    let cbar := fun τ ↦ ocs (τ / k) / (C_i * k)
    let Inorm := fun τ ↦ I (τ / k) / N
    let pnorm := fun τ ↦ ps (τ / k)
    IsPiecewiseContinuousOn c 0 t_f ∧ IsPiecewiseContinuousOn cbar 0 t_f ∧
      IsSISDGPrevalence m t_f I₀ cbar Inorm ∧
      IsSISDGSurvival m t_f c Inorm pnorm ∧
      discountedDisutility 0 T_f β (thresholdRisk m_raw) (fun _ ↦ C_i) cs I ps =
        C_i * sisdgDisutility m t_f I₀ c cbar := by
  classical
  intro k t_f I₀ m c cbar Inorm pnorm
  have hk : 0 < k := mul_pos hβ hN
  have hCik : 0 < C_i * k := mul_pos hCi hk
  have htf : 0 ≤ t_f := mul_nonneg hk.le hTf
  have hmaps_cc : MapsTo (fun τ : ℝ ↦ τ / k) (Icc 0 t_f) (Icc 0 T_f) := fun τ hτ ↦
    ⟨div_nonneg hτ.1 hk.le, (div_le_iff₀ hk).mpr (by linarith [hτ.2])⟩
  have hrisk_c : ∀ τ : ℝ, thresholdRisk m (c τ) = thresholdRisk m_raw (cs (τ / k)) := fun τ ↦ by
    simp only [thresholdRisk_apply, m, c]; congr 2; field_simp [hCi.ne', hk.ne']
  have hrisk_cbar : ∀ τ : ℝ, thresholdRisk m (cbar τ) = thresholdRisk m_raw (ocs (τ / k)) :=
    fun τ ↦ by simp only [thresholdRisk_apply, m, cbar]; congr 2; field_simp [hCi.ne', hk.ne']
  have hc_pw : IsPiecewiseContinuousOn c 0 t_f :=
    (hcs.comp_div_const hk).comp (continuous_id.div_const (C_i * k))
  have hcbar_pw : IsPiecewiseContinuousOn cbar 0 t_f :=
    (hocs.comp_div_const hk).comp (continuous_id.div_const (C_i * k))
  have hsum := isUnnormSISolution_sum_eq_const hSI
  obtain ⟨hS₀, hI₀_init, hS_cont, hI_cont, -, F₁, hSI_deriv⟩ := hSI
  obtain ⟨hps₀, hps_cont, -, F₂, hps_deriv⟩ := hps
  have hInorm_cont : ContinuousOn Inorm (Icc 0 t_f) :=
    (hI_cont.comp (continuous_id.div_const k).continuousOn hmaps_cc).div_const N
  have hpnorm_cont : ContinuousOn pnorm (Icc 0 t_f) :=
    hps_cont.comp (continuous_id.div_const k).continuousOn hmaps_cc
  have hInorm : IsSISDGPrevalence m t_f I₀ cbar Inorm := by
    refine ⟨by simp [Inorm, hI₀_init, I₀], hInorm_cont, ?_,
      F₁.image (fun s ↦ k * s), fun τ hτ ↦ ?_⟩
    · simpa only [mul_assoc] using ((hcbar_pw.comp (continuous_thresholdRisk m)).mul_continuousOn
        (by fun_prop : ContinuousOn (fun t ↦ Inorm t * (1 - Inorm t))
          (Icc 0 t_f))).intervalIntegrable htf
    · have hτ_div : τ / k ∈ Ioo 0 T_f \ (F₁ : Set ℝ) := by
        refine ⟨⟨div_pos hτ.1.1 hk, (div_lt_iff₀ hk).mpr (by linarith [hτ.1.2])⟩, fun hmem ↦ ?_⟩
        exact hτ.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨τ / k, Finset.mem_coe.mp hmem, mul_div_cancel₀ τ hk.ne'⟩))
      have hd := (((hSI_deriv (τ / k) hτ_div).2.comp τ
        ((hasDerivAt_id τ).div_const k)).div_const N)
      refine hd.congr_deriv ?_
      have hS_eq : S (τ / k) = N - I (τ / k) := by
        linarith [hsum (τ / k) (Ioo_subset_Icc_self hτ_div.1)]
      rw [hrisk_cbar, hS_eq]; dsimp only [Inorm, k]; field_simp [hβ.ne', hN.ne']
  have hpnorm : IsSISDGSurvival m t_f c Inorm pnorm := by
    refine ⟨by simp [pnorm, hps₀], hpnorm_cont, ?_, F₂.image (fun s ↦ k * s), fun τ hτ ↦ ?_⟩
    · simpa only [mul_assoc] using ((hc_pw.comp (continuous_thresholdRisk m)).mul_continuousOn
        (by fun_prop : ContinuousOn (fun t ↦ Inorm t * pnorm t) (Icc 0 t_f))).intervalIntegrable htf
    · have hτ_div : τ / k ∈ Ioo 0 T_f \ (F₂ : Set ℝ) := by
        refine ⟨⟨div_pos hτ.1.1 hk, (div_lt_iff₀ hk).mpr (by linarith [hτ.1.2])⟩, fun hmem ↦ ?_⟩
        exact hτ.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨τ / k, Finset.mem_coe.mp hmem, mul_div_cancel₀ τ hk.ne'⟩))
      have hd := (hps_deriv (τ / k) hτ_div).comp τ ((hasDerivAt_id τ).div_const k)
      refine hd.congr_deriv ?_
      rw [hrisk_c]; dsimp only [Inorm, pnorm, k]; field_simp [hβ.ne', hN.ne']
  refine ⟨hc_pw, hcbar_pw, hInorm, hpnorm, ?_⟩
  rw [sisdgDisutility_eq_of_isSISDG htf ⟨div_nonneg hI₀_raw.1 hN.le, (div_le_one hN).mpr hI₀_raw.2⟩
    hc_pw hcbar_pw hInorm hpnorm, discountedDisutility_apply]
  have hcov := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T_f)
    (f := fun τ ↦ (c τ + thresholdRisk m (c τ) * Inorm τ) * pnorm τ) hk.ne'
  rw [mul_zero, smul_eq_mul] at hcov
  have hcov' : (∫ τ in (0 : ℝ)..t_f, (c τ + thresholdRisk m (c τ) * Inorm τ) * pnorm τ) =
      k * ∫ t in (0 : ℝ)..T_f, (c (k * t) + thresholdRisk m (c (k * t)) * Inorm (k * t)) *
        pnorm (k * t) := by
    dsimp only [t_f]; rw [hcov, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  rw [hcov', ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hkt : (k * t) / k = t := mul_div_cancel_left₀ t hk.ne'
  have hr_kt : thresholdRisk m (c (k * t)) = thresholdRisk m_raw (cs t) := by rw [hrisk_c, hkt]
  have hc_kt : c (k * t) = cs t / (C_i * k) := by dsimp only [c]; rw [hkt]
  have hI_kt : Inorm (k * t) = I t / N := by dsimp only [Inorm]; rw [hkt]
  have hp_kt : pnorm (k * t) = ps t := by dsimp only [pnorm]; rw [hkt]
  rw [hr_kt, hc_kt, hI_kt, hp_kt]; simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, k]
  field_simp [hCi.ne', hβ.ne', hN.ne']

/-- **Half-infected time under zero intervention**: for `I₀ ∈ (0, 1)`, unmitigated SI prevalence
reaches `1 / 2` if and only if `t = log (1 / I₀ - 1)`. -/
theorem half_infected_time_eq_log {I₀ : ℝ} (hI₀ : I₀ ∈ Ioo 0 1) (m t : ℝ) :
    sisdgPrevalence m I₀ (fun _ ↦ 0) t = 1 / 2 ↔ t = Real.log (1 / I₀ - 1) := by
  have hden : 0 < I₀ + (1 - I₀) * Real.exp (-t) := logistic_den_pos ⟨hI₀.1.le, hI₀.2.le⟩ t
  have h1_sub : 0 < 1 - I₀ := sub_pos.mpr hI₀.2
  have hpos : 0 < 1 / I₀ - 1 := by
    have : 1 < 1 / I₀ := (one_lt_div hI₀.1).mpr hI₀.2
    linarith
  rw [sisdgPrevalence_apply]
  simp only [thresholdRisk_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  rw [div_eq_div_iff hden.ne' two_ne_zero]
  constructor
  · intro h
    have hexp_neg : Real.exp (-t) = I₀ / (1 - I₀) := by
      have : (1 - I₀) * Real.exp (-t) = I₀ := by linarith
      exact (eq_div_iff h1_sub.ne').mpr (by linarith)
    have hexp : Real.exp t = 1 / I₀ - 1 := by
      have hinv := congrArg Inv.inv hexp_neg
      rw [← Real.exp_neg, neg_neg, inv_div] at hinv
      rw [hinv]; field_simp [hI₀.1.ne']
    rw [← hexp, Real.log_exp]
  · rintro rfl
    rw [Real.exp_neg, Real.exp_log hpos]
    field_simp [hI₀.1.ne', h1_sub.ne']; ring

/-- Admissible strategy predicate for the normalized SISDG: piecewise continuous and nonnegative
on `[0, t_f]`. -/
def IsAdmissibleSISDGStrategy (t_f : ℝ) (c : ℝ → ℝ) : Prop :=
  IsPiecewiseContinuousOn c 0 t_f ∧ ∀ t ∈ Icc 0 t_f, 0 ≤ c t
/-- Definitional equality for `IsAdmissibleSISDGStrategy`. -/
theorem isAdmissibleSISDGStrategy_def (t_f : ℝ) (c : ℝ → ℝ) :
    IsAdmissibleSISDGStrategy t_f c =
      (IsPiecewiseContinuousOn c 0 t_f ∧ ∀ t ∈ Icc 0 t_f, 0 ≤ c t) := rfl
/-- Logical characterization of `IsAdmissibleSISDGStrategy`. -/
@[simp, grind =] theorem isAdmissibleSISDGStrategy_iff {t_f : ℝ} {c : ℝ → ℝ} :
    IsAdmissibleSISDGStrategy t_f c ↔
      IsPiecewiseContinuousOn c 0 t_f ∧ ∀ t ∈ Icc 0 t_f, 0 ≤ c t := Iff.rfl

/-- Nash equilibrium predicate in the full normalized SISDG over `[0, t_f]`. -/
def IsSISDGNashEquilibrium (m t_f I₀ : ℝ) (c_star : ℝ → ℝ) : Prop :=
  IsAdmissibleSISDGStrategy t_f c_star ∧
    ∀ c, IsAdmissibleSISDGStrategy t_f c →
      sisdgDisutility m t_f I₀ c_star c_star ≤ sisdgDisutility m t_f I₀ c c_star
/-- Definitional equality for `IsSISDGNashEquilibrium`. -/
theorem isSISDGNashEquilibrium_def (m t_f I₀ : ℝ) (c_star : ℝ → ℝ) :
    IsSISDGNashEquilibrium m t_f I₀ c_star =
      (IsAdmissibleSISDGStrategy t_f c_star ∧
        ∀ c, IsAdmissibleSISDGStrategy t_f c →
          sisdgDisutility m t_f I₀ c_star c_star ≤ sisdgDisutility m t_f I₀ c c_star) := rfl
/-- Logical characterization of `IsSISDGNashEquilibrium`. -/
@[simp, grind =] theorem isSISDGNashEquilibrium_iff {m t_f I₀ : ℝ} {c_star : ℝ → ℝ} :
    IsSISDGNashEquilibrium m t_f I₀ c_star ↔
      IsAdmissibleSISDGStrategy t_f c_star ∧
        ∀ c, IsAdmissibleSISDGStrategy t_f c →
          sisdgDisutility m t_f I₀ c_star c_star ≤ sisdgDisutility m t_f I₀ c c_star := Iff.rfl

/-- Invasion stability predicate in the full normalized SISDG over `[0, t_f]`. -/
def IsSISDGInvasionStable (m t_f I₀ : ℝ) (c_star : ℝ → ℝ) : Prop :=
  IsAdmissibleSISDGStrategy t_f c_star ∧
    ∀ cbar, IsAdmissibleSISDGStrategy t_f cbar →
      sisdgDisutility m t_f I₀ c_star cbar ≤ sisdgDisutility m t_f I₀ cbar cbar
/-- Definitional equality for `IsSISDGInvasionStable`. -/
theorem isSISDGInvasionStable_def (m t_f I₀ : ℝ) (c_star : ℝ → ℝ) :
    IsSISDGInvasionStable m t_f I₀ c_star =
      (IsAdmissibleSISDGStrategy t_f c_star ∧
        ∀ cbar, IsAdmissibleSISDGStrategy t_f cbar →
          sisdgDisutility m t_f I₀ c_star cbar ≤ sisdgDisutility m t_f I₀ cbar cbar) := rfl
/-- Logical characterization of `IsSISDGInvasionStable`. -/
@[simp, grind =] theorem isSISDGInvasionStable_iff {m t_f I₀ : ℝ} {c_star : ℝ → ℝ} :
    IsSISDGInvasionStable m t_f I₀ c_star ↔
      IsAdmissibleSISDGStrategy t_f c_star ∧
        ∀ cbar, IsAdmissibleSISDGStrategy t_f cbar →
          sisdgDisutility m t_f I₀ c_star cbar ≤ sisdgDisutility m t_f I₀ cbar cbar := Iff.rfl

/-- Evolutionarily stable strategy (ESS) predicate in the full normalized SISDG. -/
def IsSISDGESS (m t_f I₀ : ℝ) (c_star : ℝ → ℝ) : Prop :=
  IsSISDGNashEquilibrium m t_f I₀ c_star ∧ IsSISDGInvasionStable m t_f I₀ c_star
/-- Definitional equality for `IsSISDGESS`. -/
theorem isSISDGESS_def (m t_f I₀ : ℝ) (c_star : ℝ → ℝ) :
    IsSISDGESS m t_f I₀ c_star =
      (IsSISDGNashEquilibrium m t_f I₀ c_star ∧ IsSISDGInvasionStable m t_f I₀ c_star) := rfl
/-- Logical characterization of `IsSISDGESS`. -/
@[simp, grind =] theorem isSISDGESS_iff {m t_f I₀ : ℝ} {c_star : ℝ → ℝ} :
    IsSISDGESS m t_f I₀ c_star ↔
      IsSISDGNashEquilibrium m t_f I₀ c_star ∧ IsSISDGInvasionStable m t_f I₀ c_star := Iff.rfl

/-- Subgame-perfect Nash equilibrium predicate in the full normalized SISDG: `c_star` is
admissible on `[0, t_f]` and its time-shifted restriction `s ↦ c_star (t₀ + s)` is a Nash
equilibrium of the continuation SISDG on `[0, t_f - t₀]` from `I(t₀)` for every `t₀ ∈ [0, t_f]`. -/
def IsSubgamePerfectSISDGNash (m t_f I₀ : ℝ) (c_star : ℝ → ℝ) : Prop :=
  IsAdmissibleSISDGStrategy t_f c_star ∧
    ∀ t₀ ∈ Icc 0 t_f, IsSISDGNashEquilibrium m (t_f - t₀) (sisdgPrevalence m I₀ c_star t₀)
      (fun s ↦ c_star (t₀ + s))
/-- Definitional equality for `IsSubgamePerfectSISDGNash`. -/
theorem isSubgamePerfectSISDGNash_def (m t_f I₀ : ℝ) (c_star : ℝ → ℝ) :
    IsSubgamePerfectSISDGNash m t_f I₀ c_star =
      (IsAdmissibleSISDGStrategy t_f c_star ∧
        ∀ t₀ ∈ Icc 0 t_f, IsSISDGNashEquilibrium m (t_f - t₀) (sisdgPrevalence m I₀ c_star t₀)
          (fun s ↦ c_star (t₀ + s))) := rfl
/-- Logical characterization of `IsSubgamePerfectSISDGNash`. -/
@[simp, grind =] theorem isSubgamePerfectSISDGNash_iff {m t_f I₀ : ℝ} {c_star : ℝ → ℝ} :
    IsSubgamePerfectSISDGNash m t_f I₀ c_star ↔
      IsAdmissibleSISDGStrategy t_f c_star ∧
        ∀ t₀ ∈ Icc 0 t_f, IsSISDGNashEquilibrium m (t_f - t₀) (sisdgPrevalence m I₀ c_star t₀)
          (fun s ↦ c_star (t₀ + s)) := Iff.rfl

end GameDefinitions

end Papers.arxiv_2603_12107
