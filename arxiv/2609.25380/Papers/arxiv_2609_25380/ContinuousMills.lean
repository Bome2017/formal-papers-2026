module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Eichelsbacher, "Stein Solution
   Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions",
   arXiv:2609.25380 (v1), https://arxiv.org/abs/2609.25380. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.SteinMethod.SymmetricPotential.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric-Potential Structural Hierarchy and Continuous Mills-Ratio Calculus

Formalization under standard Lean axioms of the structural potential assumptions `(V1)`--`(V3)`
and `(OC)`, the `C¹` first-order sharpness engine, automatic score-density boundary decay, and
the continuous Mills-ratio hierarchy in Section 6.1 of Peter Eichelsbacher, *Stein Solution
Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions*
(`arXiv:2609.25380v1`):

1. **Potential hierarchy and crossing function**: `potentialCrossingFn` (`K(x)`),
   `IsSymmetricPotential` (`(V1)`), `IsConvexUnimodalPotential` (`(V2)`),
   `IsReciprocalDriftConvexPotential` (`(V3)`), and `HasOneCrossingPotential` (`(OC)`).
2. **`C¹` first-order sharpness engine**: monotonicity of `x ↦ V'(x) * f_z(x)` and exact unit
   derivative/drift suprema from monotonicity of `m'` and `V'(x) * r(x) → 1`.
3. **Continuous Mills-ratio hierarchy and boundary decay**: Proposition `prop:cont-mills`
   (`continuous_mills_hierarchy`) and automatic decay `V'(x) * p_V(x) → 0` as `x → ±∞`
   (`continuous_drift_mul_pdf_tendsto_zero`).

## Main declarations

* `Papers.«arxiv-2609.25380».potentialCrossingFn`,
  `Papers.«arxiv-2609.25380».IsSymmetricPotential`,
  `Papers.«arxiv-2609.25380».IsConvexUnimodalPotential`,
  `Papers.«arxiv-2609.25380».IsReciprocalDriftConvexPotential`,
  `Papers.«arxiv-2609.25380».HasOneCrossingPotential`: crossing function and structural potential
  classes `(V1)`--`(V3)` and `(OC)`.
* `Papers.«arxiv-2609.25380».firstOrder_sharp_of_monotone_deriv_lowerMills`: `C¹` first-order
  sharpness theorem.
* `Papers.«arxiv-2609.25380».continuous_indicator_stein_ode`,
  `Papers.«arxiv-2609.25380».continuous_mills_derivative_identity`,
  `Papers.«arxiv-2609.25380».continuous_envelope_eq_iSup_indSol`,
  `Papers.«arxiv-2609.25380».continuous_drift_mul_pdf_tendsto_zero`,
  `Papers.«arxiv-2609.25380».continuous_mills_hierarchy`: indicator Stein ODE, complementary
  Mills identity, envelope supremum, score-density decay, and continuous Mills-ratio hierarchy.

## Source correspondence

Formalizes the opening of Section 6 (`\label{sec:continuous-general}`, assumptions `(V1)`--`(V3)`,
`\label{rem:continuous-assumptions-literature}`, `\label{eq:K-def}`, `\label{eq:OC}`) and
Subsection 6.1 (Proposition `prop:cont-mills` with `\label{eq:upper-mills}`,
`\label{eq:two-sided-mills}`, and `\label{eq:tail-asymptotic}`) in
`MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2609_25380

section CrossingAndPotentialHierarchy

/-- Crossing function `K(x) = 4 * p_V(0) * (2 * F_V(x) - 1) - V'(x)`. -/
def potentialCrossingFn (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * symmetricPotentialPDF V 0 * (2 * symmetricPotentialCDF V x - 1) - deriv V x

/-- Definitional equation for `potentialCrossingFn`. -/
lemma potentialCrossingFn_def (V : ℝ → ℝ) :
    potentialCrossingFn V = fun x ↦
      4 * symmetricPotentialPDF V 0 * (2 * symmetricPotentialCDF V x - 1) - deriv V x := rfl

/-- Pointwise evaluation of `potentialCrossingFn V` at `x : ℝ`. -/
@[simp, grind =] theorem potentialCrossingFn_apply (V : ℝ → ℝ) (x : ℝ) :
    potentialCrossingFn V x =
      4 * symmetricPotentialPDF V 0 * (2 * symmetricPotentialCDF V x - 1) - deriv V x := rfl


/-- A symmetric smooth normalizing potential `V : ℝ → ℝ`: `C²` everywhere, `C³` away from `0`,
even, normalized by `V 0 = 0`, and with `exp (-V)` Lebesgue integrable on `ℝ`. -/
class IsSymmetricPotential (V : ℝ → ℝ) : Prop where
  contDiff_two : ContDiff ℝ 2 V
  contDiffOn_three : ContDiffOn ℝ 3 V {0}ᶜ
  even : Function.Even V
  map_zero : V 0 = 0
  integrable_exp_neg : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume

/-- Unfolding characterization of `IsSymmetricPotential V`. -/
@[simp, grind =] theorem isSymmetricPotential_iff {V : ℝ → ℝ} :
    IsSymmetricPotential V ↔
      ContDiff ℝ 2 V ∧ ContDiffOn ℝ 3 V {0}ᶜ ∧ Function.Even V ∧ V 0 = 0 ∧
        Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume :=
  ⟨fun h ↦ ⟨h.contDiff_two, h.contDiffOn_three, h.even, h.map_zero, h.integrable_exp_neg⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Every `IsSymmetricPotential` is globally `C¹`. -/
lemma IsSymmetricPotential.contDiff_one {V : ℝ → ℝ} (hV : IsSymmetricPotential V) :
    ContDiff ℝ 1 V :=
  hV.contDiff_two.of_le (by norm_num)

/-- Every `IsSymmetricPotential` is continuous on `ℝ`. -/
lemma IsSymmetricPotential.continuous {V : ℝ → ℝ} (hV : IsSymmetricPotential V) :
    Continuous V :=
  hV.contDiff_one.continuous

/-- Convexity and strict unimodality on `(0, ∞)` for a potential `V : ℝ → ℝ`. -/
class IsConvexUnimodalPotential (V : ℝ → ℝ) : Prop where
  deriv_pos_of_pos : ∀ x : ℝ, 0 < x → 0 < deriv V x
  second_deriv_nonneg : ∀ x : ℝ, 0 ≤ deriv (deriv V) x

/-- Unfolding characterization of `IsConvexUnimodalPotential V`. -/
@[simp, grind =] theorem isConvexUnimodalPotential_iff {V : ℝ → ℝ} :
    IsConvexUnimodalPotential V ↔
      (∀ x : ℝ, 0 < x → 0 < deriv V x) ∧ (∀ x : ℝ, 0 ≤ deriv (deriv V) x) :=
  ⟨fun h ↦ ⟨h.deriv_pos_of_pos, h.second_deriv_nonneg⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Reciprocal-drift convexity condition `0 ≤ 2 * (V''(x))^2 - V'(x) * V'''(x)` for `x ≠ 0`. -/
class IsReciprocalDriftConvexPotential (V : ℝ → ℝ) : Prop where
  reciprocal_drift_convex :
    ∀ x : ℝ, x ≠ 0 → 0 ≤ 2 * (deriv (deriv V) x) ^ 2 - deriv V x * deriv (deriv (deriv V)) x

/-- Unfolding characterization of `IsReciprocalDriftConvexPotential V`. -/
@[simp, grind =] theorem isReciprocalDriftConvexPotential_iff {V : ℝ → ℝ} :
    IsReciprocalDriftConvexPotential V ↔
      ∀ x : ℝ, x ≠ 0 →
        0 ≤ 2 * (deriv (deriv V) x) ^ 2 - deriv V x * deriv (deriv (deriv V)) x :=
  ⟨fun h ↦ h.reciprocal_drift_convex, fun h ↦ ⟨h⟩⟩

/-- One-crossing condition on `(0, ∞)` for `potentialCrossingFn V`. -/
class HasOneCrossingPotential (V : ℝ → ℝ) : Prop where
  exists_crossing : ∃ x₀ : ℝ, 0 < x₀ ∧ (∀ x ∈ Set.Ioo 0 x₀, 0 < potentialCrossingFn V x) ∧
    potentialCrossingFn V x₀ = 0 ∧ (∀ x ∈ Set.Ioi x₀, potentialCrossingFn V x < 0)

/-- Unfolding characterization of `HasOneCrossingPotential V`. -/
@[simp, grind =] theorem hasOneCrossingPotential_iff {V : ℝ → ℝ} :
    HasOneCrossingPotential V ↔
      ∃ x₀ : ℝ, 0 < x₀ ∧ (∀ x ∈ Set.Ioo 0 x₀, 0 < potentialCrossingFn V x) ∧
        potentialCrossingFn V x₀ = 0 ∧ (∀ x ∈ Set.Ioi x₀, potentialCrossingFn V x < 0) :=
  ⟨fun h ↦ h.exists_crossing, fun h ↦ ⟨h⟩⟩


end CrossingAndPotentialHierarchy

section GeneralFirstOrderSharpness

/-- The derivative of an even `C¹` function is odd and vanishes at `0`. -/
theorem deriv_even_odd {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V) (hEven : Function.Even V) :
    Function.Odd (deriv V) ∧ deriv V 0 = 0 := by
  have hodd : Function.Odd (deriv V) := by
    intro x
    have hd := (hC1.differentiable one_ne_zero (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    have hdV : HasDerivAt (fun y ↦ V (-y)) (deriv V x) x := by
      rw [show (fun y ↦ V (-y)) = V from funext hEven]
      exact (hC1.differentiable one_ne_zero x).hasDerivAt
    have heq := hd.unique hdV
    linarith
  have h0 : deriv V 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith
  exact ⟨hodd, h0⟩


private lemma continuous_deriv_symmetricPotentialLowerMills {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume) :
    Continuous (deriv (symmetricPotentialLowerMills V)) := by
  have heq : deriv (symmetricPotentialLowerMills V) =
      fun x ↦ 1 + deriv V x * symmetricPotentialLowerMills V x :=
    funext fun x ↦ (hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).deriv
  rw [heq]
  have hdV : Continuous (deriv V) := hC1.continuous_deriv le_rfl
  have hm : Continuous (symmetricPotentialLowerMills V) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).continuousAt
  exact continuous_const.add (hdV.mul hm)


/-- Monotonicity of `x ↦ V'(x) * f_z(x)` when `m'` is monotone. -/
theorem monotone_deriv_mul_symmetricPotentialIndSol {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    (hm_mono : Monotone (deriv (symmetricPotentialLowerMills V))) (z : ℝ) :
    Monotone (fun x ↦ deriv V x * symmetricPotentialIndSol V z x) := by
  have hle_formula : ∀ x ≤ z, deriv V x * symmetricPotentialIndSol V z x =
      (1 - symmetricPotentialCDF V z) * (deriv (symmetricPotentialLowerMills V) x - 1) := by
    intro x hxz
    simp only [symmetricPotentialIndSol_apply, hxz, ↓reduceIte,
      (hasDerivAt_symmetricPotentialLowerMills hC1 hInt x).deriv,
      symmetricPotentialLowerMills_apply]
    ring
  have hge_formula : ∀ x, z ≤ x → deriv V x * symmetricPotentialIndSol V z x =
      symmetricPotentialCDF V z * (1 - deriv (symmetricPotentialLowerMills V) (-x)) := by
    intro x hzx
    have hfz : symmetricPotentialIndSol V z x =
        symmetricPotentialCDF V z * symmetricPotentialLowerMills V (-x) := by
      rw [symmetricPotentialIndSol_apply]
      by_cases hxz : x ≤ z
      · have heq : x = z := le_antisymm hxz hzx
        subst heq
        simp only [le_rfl, ↓reduceIte, ← symmetricPotentialUpperMills_apply,
          symmetricPotentialUpperMills_eq hEven hInt x]
        ring
      · simp only [hxz, ↓reduceIte, ← symmetricPotentialUpperMills_apply,
          symmetricPotentialUpperMills_eq hEven hInt x]
        ring
    rw [hfz, (hasDerivAt_symmetricPotentialLowerMills hC1 hInt (-x)).deriv,
      (deriv_even_odd hC1 hEven).1 x]
    ring
  have hle_mono : ∀ x₁ x₂, x₁ ≤ x₂ → x₂ ≤ z →
      deriv V x₁ * symmetricPotentialIndSol V z x₁ ≤
        deriv V x₂ * symmetricPotentialIndSol V z x₂ := by
    intro x₁ x₂ hx₁₂ hx₂z
    rw [hle_formula x₁ (hx₁₂.trans hx₂z), hle_formula x₂ hx₂z]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hm_mono hx₁₂) 1)
      (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt z).le)
  have hge_mono : ∀ x₁ x₂, z ≤ x₁ → x₁ ≤ x₂ →
      deriv V x₁ * symmetricPotentialIndSol V z x₁ ≤
        deriv V x₂ * symmetricPotentialIndSol V z x₂ := by
    intro x₁ x₂ hzx₁ hx₁₂
    rw [hge_formula x₁ hzx₁, hge_formula x₂ (hzx₁.trans hx₁₂)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hm_mono (neg_le_neg hx₁₂)) 1)
      (symmetricPotentialCDF_pos hInt z).le
  intro x₁ x₂ hx₁₂
  by_cases hx₂z : x₂ ≤ z
  · exact hle_mono x₁ x₂ hx₁₂ hx₂z
  · have hzx₂ : z ≤ x₂ := (not_le.mp hx₂z).le
    by_cases hx₁z : x₁ ≤ z
    · exact (hle_mono x₁ z hx₁z le_rfl).trans (hge_mono z x₂ le_rfl hzx₂)
    · exact hge_mono x₁ x₂ (not_le.mp hx₁z).le hx₁₂

/-- Exact supremum of `|V'(x) * f_z(x)|` over `ℝ` when `m'` is monotone and `V'(x) r(x) → 1`. -/
theorem sSup_abs_deriv_mul_symmetricPotentialIndSol {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    (hm_mono : Monotone (deriv (symmetricPotentialLowerMills V)))
    (hgr : Tendsto (fun x ↦ deriv V x * symmetricPotentialUpperMills V x) atTop (𝓝 1))
    (z : ℝ) :
    sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|)) =
      max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z) := by
  let g : ℝ → ℝ := fun x ↦ deriv V x * symmetricPotentialIndSol V z x
  have hg_mono : Monotone g :=
    monotone_deriv_mul_symmetricPotentialIndSol hC1 hEven hInt hm_mono z
  have hg_top : Tendsto g atTop (𝓝 (symmetricPotentialCDF V z)) := by
    have hev : (fun x ↦ symmetricPotentialCDF V z *
        (deriv V x * symmetricPotentialUpperMills V x)) =ᶠ[atTop] g := by
      filter_upwards [eventually_gt_atTop z] with x (hx : z < x)
      simp only [g, symmetricPotentialIndSol_apply, not_le.mpr hx, ↓reduceIte,
        symmetricPotentialUpperMills_eq hEven hInt x]
      ring
    simpa only [mul_one] using (hgr.const_mul (symmetricPotentialCDF V z)).congr' hev
  have hg_bot : Tendsto g atBot (𝓝 (-(1 - symmetricPotentialCDF V z))) := by
    have hev : (fun x ↦ -(1 - symmetricPotentialCDF V z) *
        (deriv V x * symmetricPotentialUpperMills V x)) =ᶠ[atTop] fun x ↦ g (-x) := by
      filter_upwards [Ici_mem_atTop (-z)] with x (hx : -z ≤ x)
      have hnx : -x ≤ z := neg_le.mp hx
      simp only [g, symmetricPotentialIndSol_apply, hnx, ↓reduceIte,
        symmetricPotentialUpperMills_apply, symmetricPotentialLowerMills_apply,
        (deriv_even_odd hC1 hEven).1 x]
      ring
    have hlim : Tendsto (fun x ↦ g (-x)) atTop (𝓝 (-(1 - symmetricPotentialCDF V z))) := by
      simpa only [mul_one] using (hgr.const_mul (-(1 - symmetricPotentialCDF V z))).congr' hev
    simpa only [Function.comp_def, neg_neg] using hlim.comp tendsto_neg_atBot_atTop
  let M : ℝ := max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z)
  have hle_M : ∀ x : ℝ, |g x| ≤ M := by
    intro x
    have hup : g x ≤ symmetricPotentialCDF V z := hg_mono.ge_of_tendsto hg_top x
    have hlo : -(1 - symmetricPotentialCDF V z) ≤ g x := hg_mono.le_of_tendsto hg_bot x
    rw [abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_right _ _)) hlo, le_trans hup (le_max_left _ _)⟩
  have hbdd : BddAbove (Set.range (fun x ↦ |g x|)) := ⟨M, by rintro _ ⟨x, rfl⟩; exact hle_M x⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (max_le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    exact hle_M x
  · rw [← abs_of_pos (symmetricPotentialCDF_pos hInt z)]
    exact le_of_tendsto hg_top.abs (Eventually.of_forall fun x ↦ le_csSup hbdd ⟨x, rfl⟩)
  · rw [← abs_of_pos (sub_pos.mpr (symmetricPotentialCDF_lt_one hInt z)), ← abs_neg]
    exact le_of_tendsto hg_bot.abs (Eventually.of_forall fun x ↦ le_csSup hbdd ⟨x, rfl⟩)

/-- Exact two-branch supremum of `|f_z'(x)|` over `{z}ᶜ` when `m' ≥ 0` and `m'` is monotone. -/
theorem sSup_abs_deriv_symmetricPotentialIndSol_compl {V : ℝ → ℝ} (hC1 : ContDiff ℝ 1 V)
    (hEven : Function.Even V) (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    (hm_nonneg : ∀ x : ℝ, 0 ≤ deriv (symmetricPotentialLowerMills V) x)
    (hm_mono : Monotone (deriv (symmetricPotentialLowerMills V))) (z : ℝ) :
    sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ) =
      max ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z)
        (symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z)) := by
  let g := deriv (symmetricPotentialIndSol V z)
  let S : Set ℝ := (fun x ↦ |g x|) '' {z}ᶜ
  let M : ℝ := max ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z)
    (symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z))
  have hle_M : ∀ x ∈ ({z}ᶜ : Set ℝ), |g x| ≤ M := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [show g x = (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) x from
          (hasDerivAt_symmetricPotentialIndSol_of_lt hC1 hInt hlt).deriv,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt z).le)
          (hm_nonneg x))]
      exact le_trans (mul_le_mul_of_nonneg_left (hm_mono hlt.le)
        (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt z).le)) (le_max_left _ _)
    · rw [show g x = -symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-x) from
          (hasDerivAt_symmetricPotentialIndSol_of_gt hC1 hEven hInt hgt).deriv,
        neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (symmetricPotentialCDF_pos hInt z).le
          (hm_nonneg (-x)))]
      exact le_trans (mul_le_mul_of_nonneg_left (hm_mono (neg_le_neg hgt.le))
        (symmetricPotentialCDF_pos hInt z).le) (le_max_right _ _)
  have hbdd : BddAbove S := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hle_M x hx⟩
  have hS_ne : S.Nonempty := ⟨|g (z + 1)|, z + 1, by simp, rfl⟩
  have hdm_cont := continuous_deriv_symmetricPotentialLowerMills hC1 hInt
  refine le_antisymm (csSup_le hS_ne ?_) (max_le ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact hle_M x hx
  · have hlim : Tendsto (fun x ↦ |g x|) (𝓝[<] z)
        (𝓝 ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z)) := by
      have h1 : Tendsto (fun x ↦ |(1 - symmetricPotentialCDF V z) *
          deriv (symmetricPotentialLowerMills V) x|) (𝓝[<] z)
          (𝓝 ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z)) := by
        have hc := (((continuous_const (y := 1 - symmetricPotentialCDF V z)).mul
          hdm_cont).abs.continuousAt (x := z)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio z))
        simpa only [Pi.mul_apply, abs_of_nonneg (mul_nonneg
          (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt z).le) (hm_nonneg z))] using hc
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < z)
      rw [show g x = (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) x from
        (hasDerivAt_symmetricPotentialIndSol_of_lt hC1 hInt hx).deriv]
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < z)
    exact le_csSup hbdd ⟨x, hx.ne, rfl⟩
  · have hlim : Tendsto (fun x ↦ |g x|) (𝓝[>] z)
        (𝓝 (symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z))) := by
      have h1 : Tendsto (fun x ↦ |-symmetricPotentialCDF V z *
          deriv (symmetricPotentialLowerMills V) (-x)|) (𝓝[>] z)
          (𝓝 (symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z))) := by
        have hc := (((continuous_const (y := -symmetricPotentialCDF V z)).mul
          (hdm_cont.comp continuous_neg)).abs.continuousAt (x := z)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi z))
        simpa only [Pi.mul_apply, Function.comp_def, neg_mul, abs_neg, abs_of_nonneg
          (mul_nonneg (symmetricPotentialCDF_pos hInt z).le (hm_nonneg (-z)))] using hc
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : z < x)
      rw [show g x = -symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-x) from
        (hasDerivAt_symmetricPotentialIndSol_of_gt hC1 hEven hInt hx).deriv]
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : z < x)
    exact le_csSup hbdd ⟨x, hx.ne', rfl⟩


/-- Uniform first-order derivative sharpness `sup_z ‖f_z'‖_∞ = 1`. -/
theorem sSup_range_sSup_abs_deriv_symmetricPotentialIndSol_compl {V : ℝ → ℝ}
    (hC1 : ContDiff ℝ 1 V) (hEven : Function.Even V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    (hm_nonneg : ∀ x : ℝ, 0 ≤ deriv (symmetricPotentialLowerMills V) x)
    (hm_mono : Monotone (deriv (symmetricPotentialLowerMills V)))
    (hgr : Tendsto (fun x ↦ deriv V x * symmetricPotentialUpperMills V x) atTop (𝓝 1)) :
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ))) = 1 := by
  let A : ℝ → ℝ := fun z ↦ sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ)
  have hsum : ∀ z : ℝ, (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z +
      symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z) = 1 := by
    intro z
    rw [← symmetricPotentialCDF_neg hEven hInt z]
    exact symmetricPotentialCDF_mul_deriv_lowerMills_add hC1 hEven hInt z
  have hle_one : ∀ z : ℝ, A z ≤ 1 := by
    intro z
    rw [show A z = max ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z)
        (symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z)) from
      sSup_abs_deriv_symmetricPotentialIndSol_compl hC1 hEven hInt hm_nonneg hm_mono z]
    have ha : 0 ≤ (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z :=
      mul_nonneg (sub_nonneg.mpr (symmetricPotentialCDF_lt_one hInt z).le) (hm_nonneg z)
    have hb : 0 ≤ symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z) :=
      mul_nonneg (symmetricPotentialCDF_pos hInt z).le (hm_nonneg (-z))
    have hs := hsum z
    exact max_le (by linarith) (by linarith)
  have hbdd : BddAbove (Set.range A) := ⟨1, by rintro _ ⟨z, rfl⟩; exact hle_one z⟩
  have hleft_lim : Tendsto (fun z ↦
      (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z) atTop (𝓝 1) := by
    have heq : (fun z ↦
        (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z) =
        fun z ↦ 1 - symmetricPotentialCDF V z *
          (1 - deriv V z * symmetricPotentialUpperMills V z) := by
      ext z
      have hz := hsum z
      have hdm : deriv (symmetricPotentialLowerMills V) (-z) =
          1 - deriv V z * symmetricPotentialUpperMills V z := by
        rw [(hasDerivAt_symmetricPotentialLowerMills hC1 hInt (-z)).deriv,
          (deriv_even_odd hC1 hEven).1 z, symmetricPotentialUpperMills_apply]
        ring
      rw [hdm] at hz
      linarith
    rw [heq]
    have hF := tendsto_symmetricPotentialCDF_atTop hInt
    have hr := (tendsto_const_nhds (x := (1 : ℝ))).sub hgr
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hF.mul hr)
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (le_of_tendsto hleft_lim ?_)
  · rintro _ ⟨z, rfl⟩
    exact hle_one z
  · filter_upwards with z
    have hleA :
        (1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z ≤ A z := by
      rw [show A z =
          max ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z)
            (symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z)) from
        sSup_abs_deriv_symmetricPotentialIndSol_compl hC1 hEven hInt hm_nonneg hm_mono z]
      exact le_max_left _ _
    exact hleA.trans (le_csSup hbdd ⟨z, rfl⟩)

/-- Uniform first-order drift sharpness `sup_z sup_x |V'(x) * f_z(x)| = 1`. -/
theorem sSup_range_sSup_abs_deriv_mul_symmetricPotentialIndSol {V : ℝ → ℝ}
    (hC1 : ContDiff ℝ 1 V) (hEven : Function.Even V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    (hm_mono : Monotone (deriv (symmetricPotentialLowerMills V)))
    (hgr : Tendsto (fun x ↦ deriv V x * symmetricPotentialUpperMills V x) atTop (𝓝 1)) :
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|)))) = 1 := by
  let B : ℝ → ℝ := fun z ↦ sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|))
  have hB_eq : ∀ z : ℝ, B z = max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z) :=
    sSup_abs_deriv_mul_symmetricPotentialIndSol hC1 hEven hInt hm_mono hgr
  have hle_one : ∀ z : ℝ, B z ≤ 1 := by
    intro z
    rw [hB_eq z]
    exact max_le (symmetricPotentialCDF_lt_one hInt z).le
      (sub_le_self 1 (symmetricPotentialCDF_pos hInt z).le)
  have hbdd : BddAbove (Set.range B) := ⟨1, by rintro _ ⟨z, rfl⟩; exact hle_one z⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (le_of_tendsto (tendsto_symmetricPotentialCDF_atTop hInt) ?_)
  · rintro _ ⟨z, rfl⟩
    exact hle_one z
  · filter_upwards with z
    have hFB : symmetricPotentialCDF V z ≤ B z := by
      rw [hB_eq z]
      exact le_max_left _ _
    exact hFB.trans (le_csSup hbdd ⟨z, rfl⟩)

/-- **General `C¹` First-Order Sharpness Theorem** for symmetric potentials whose lower Mills
derivative `m'` is nonnegative and monotone and whose upper Mills ratio satisfies
`V'(x) * r(x) → 1` as `x → +∞`. -/
theorem firstOrder_sharp_of_monotone_deriv_lowerMills {V : ℝ → ℝ}
    (hC1 : ContDiff ℝ 1 V) (hEven : Function.Even V)
    (hInt : Integrable (fun x : ℝ ↦ Real.exp (-V x)) volume)
    (hm_nonneg : ∀ x : ℝ, 0 ≤ deriv (symmetricPotentialLowerMills V) x)
    (hm_mono : Monotone (deriv (symmetricPotentialLowerMills V)))
    (hgr : Tendsto (fun x ↦ deriv V x * symmetricPotentialUpperMills V x) atTop (𝓝 1)) :
    (∀ z : ℝ, Monotone (fun x ↦ deriv V x * symmetricPotentialIndSol V z x)) ∧
    (∀ z : ℝ, sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|)) =
      max (symmetricPotentialCDF V z) (1 - symmetricPotentialCDF V z)) ∧
    (∀ z : ℝ, sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ) =
      max ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) z)
        (symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-z))) ∧
    sSup (Set.range (fun z ↦
      sSup ((fun x ↦ |deriv (symmetricPotentialIndSol V z) x|) '' {z}ᶜ))) = 1 ∧
    sSup (Set.range (fun z ↦
      sSup (Set.range (fun x ↦ |deriv V x * symmetricPotentialIndSol V z x|)))) = 1 :=
  ⟨monotone_deriv_mul_symmetricPotentialIndSol hC1 hEven hInt hm_mono,
    sSup_abs_deriv_mul_symmetricPotentialIndSol hC1 hEven hInt hm_mono hgr,
    sSup_abs_deriv_symmetricPotentialIndSol_compl hC1 hEven hInt hm_nonneg hm_mono,
    sSup_range_sSup_abs_deriv_symmetricPotentialIndSol_compl hC1 hEven hInt hm_nonneg hm_mono hgr,
    sSup_range_sSup_abs_deriv_mul_symmetricPotentialIndSol hC1 hEven hInt hm_mono hgr⟩


end GeneralFirstOrderSharpness

/-! ### 1. Continuous Mills-Ratio Bounds and Hierarchy -/

section ContinuousMillsHierarchy

private lemma contDiff_one_deriv {V : ℝ → ℝ} (hV : IsSymmetricPotential V) :
    ContDiff ℝ 1 (deriv V) :=
  contDiffOn_univ.mp (hV.contDiff_two.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))

/-- Continuity of the drift `V'` for `IsSymmetricPotential V`. -/
lemma continuous_deriv_potential {V : ℝ → ℝ} (hV : IsSymmetricPotential V) :
    Continuous (deriv V) :=
  (contDiff_one_deriv hV).continuous

private lemma continuous_second_deriv_potential {V : ℝ → ℝ} (hV : IsSymmetricPotential V) :
    Continuous (deriv (deriv V)) :=
  (contDiff_one_deriv hV).continuous_deriv le_rfl

private lemma deriv_neg_eq_neg {V : ℝ → ℝ} (hV : IsSymmetricPotential V) (x : ℝ) :
    deriv V x = -deriv V (-x) := by
  have h := (deriv_even_odd hV.contDiff_one hV.even).1 (-x)
  rwa [neg_neg] at h

private lemma lowerMills_eq_upperMills_neg (V : ℝ → ℝ) (x : ℝ) :
    symmetricPotentialLowerMills V x = symmetricPotentialUpperMills V (-x) := by
  rw [symmetricPotentialUpperMills_apply, neg_neg]

private lemma deriv_odd_even {f : ℝ → ℝ} (hC1 : ContDiff ℝ 1 f) (hOdd : Function.Odd f) :
    Function.Even (deriv f) := by
  intro x
  have hd1 : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * (-1)) x :=
    (hC1.differentiable one_ne_zero (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  have hd2 : HasDerivAt (fun y ↦ f (-y)) (-deriv f x) x := by
    rw [show (fun y ↦ f (-y)) = fun y ↦ -f y from funext hOdd]
    exact (hC1.differentiable one_ne_zero x).hasDerivAt.neg
  linarith [hd1.unique hd2]

private lemma second_deriv_even {V : ℝ → ℝ} (hV : IsSymmetricPotential V) :
    Function.Even (deriv (deriv V)) :=
  deriv_odd_even (contDiff_one_deriv hV) (deriv_even_odd hV.contDiff_one hV.even).1

/-- Monotonicity of `V'` under `IsSymmetricPotential` and `IsConvexUnimodalPotential`. -/
lemma monotone_deriv_of_convexUnimodal {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V) :
    Monotone (deriv V) :=
  monotone_of_deriv_nonneg ((contDiff_one_deriv hV).differentiable one_ne_zero)
    hCU.second_deriv_nonneg

/-- Nonnegativity of `V'(x)` for `x ≥ 0` under `IsConvexUnimodalPotential`. -/
lemma deriv_nonneg_of_nonneg {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ deriv V x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [(deriv_even_odd hV.contDiff_one hV.even).2]
  · exact (hCU.deriv_pos_of_pos x hx_pos).le

/-- Strict monotonicity of `V` on `[0, ∞)` under `IsConvexUnimodalPotential`. -/
lemma strictMonoOn_Ici_zero_of_convexUnimodal {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V) :
    StrictMonoOn V (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hV.continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  exact hCU.deriv_pos_of_pos x hx

private lemma tendsto_sub_one_atTop : Tendsto (fun x : ℝ ↦ x - 1) atTop atTop :=
  ((tendsto_id : Tendsto id atTop atTop).atTop_add
    (tendsto_const_nhds (x := (-1 : ℝ)))).congr (fun x ↦ (sub_eq_add_neg x 1).symm)

/-- Vanishing `p_V(x) → 0` at `+∞` under `IsSymmetricPotential` and
`IsConvexUnimodalPotential`. -/
lemma tendsto_symmetricPotentialPDF_atTop {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V) :
    Tendsto (symmetricPotentialPDF V) atTop (𝓝 0) := by
  have hdV_cont := continuous_deriv_potential hV
  have hdV_mono := monotone_deriv_of_convexUnimodal hV hCU
  have hd1_pos : 0 < deriv V 1 := hCU.deriv_pos_of_pos 1 one_pos
  have hV_ge : ∀ᶠ b : ℝ in atTop, V 1 + deriv V 1 * (b - 1) ≤ V b := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    have hint : IntervalIntegrable (deriv V) volume 1 b := hdV_cont.intervalIntegrable 1 b
    have hftc : ∫ t in (1 : ℝ)..b, deriv V t = V b - V 1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hV.contDiff_one.differentiable one_ne_zero t).hasDerivAt) hint
    have hmono : ∫ _ in (1 : ℝ)..b, deriv V 1 ≤ ∫ t in (1 : ℝ)..b, deriv V t :=
      intervalIntegral.integral_mono_on hb intervalIntegrable_const hint
        fun t ht ↦ hdV_mono ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
    linarith
  have hlin_top : Tendsto (fun b : ℝ ↦ V 1 + deriv V 1 * (b - 1)) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_sub_one_atTop.const_mul_atTop hd1_pos)
  have hV_top : Tendsto V atTop atTop := tendsto_atTop_mono' atTop hV_ge hlin_top
  have hexp_zero : Tendsto (fun b : ℝ ↦ Real.exp (-V b)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hV_top)
  rw [show symmetricPotentialPDF V = fun b ↦ (symmetricPotentialNorm V)⁻¹ * Real.exp (-V b) from
    funext (symmetricPotentialPDF_apply V)]
  simpa only [mul_zero] using hexp_zero.const_mul (symmetricPotentialNorm V)⁻¹

/-- Positivity of the continuous upper Mills ratio `r(x) > 0` for `x > 0` under convex
unimodality. -/
theorem symmetricPotentialUpperMills_pos_of_pos {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] {x : ℝ} :
    0 < x → 0 < symmetricPotentialUpperMills V x := by
  intro _
  rw [symmetricPotentialUpperMills_apply, symmetricPotentialLowerMills_apply]
  exact div_pos (symmetricPotentialCDF_pos hV.integrable_exp_neg (-x))
    (symmetricPotentialPDF_pos hV.integrable_exp_neg (-x))

/-- First-order upper bound `r(x) ≤ (V'(x))⁻¹` for `x > 0` under convex unimodality. -/
theorem symmetricPotentialUpperMills_le_inv_deriv {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V] {x : ℝ} (hx : 0 < x) :
    symmetricPotentialUpperMills V x ≤ (deriv V x)⁻¹ := by
  have hp_int : Integrable (symmetricPotentialPDF V) volume :=
    integrable_symmetricPotentialPDF hV.integrable_exp_neg
  have hp_cont : Continuous (symmetricPotentialPDF V) :=
    (Real.continuous_exp.comp hV.continuous.neg).const_mul (symmetricPotentialNorm V)⁻¹
  have hdV_cont := continuous_deriv_potential hV
  have hdV_mono := monotone_deriv_of_convexUnimodal hV hCU
  have hdV_x_pos : 0 < deriv V x := hCU.deriv_pos_of_pos x hx
  have hp_x_pos : 0 < symmetricPotentialPDF V x :=
    symmetricPotentialPDF_pos hV.integrable_exp_neg x
  have hbound : ∀ᶠ b : ℝ in atTop,
      deriv V x * ∫ t in x..b, symmetricPotentialPDF V t ≤ symmetricPotentialPDF V x := by
    filter_upwards [eventually_ge_atTop x] with b hxb
    have hint_p : IntervalIntegrable (symmetricPotentialPDF V) volume x b :=
      hp_int.intervalIntegrable
    have hint_dp : IntervalIntegrable (fun t ↦ deriv V t * symmetricPotentialPDF V t) volume x b :=
      (hdV_cont.mul hp_cont).intervalIntegrable x b
    have hftc : ∫ t in x..b, deriv V t * symmetricPotentialPDF V t =
        symmetricPotentialPDF V x - symmetricPotentialPDF V b := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hasDerivAt_symmetricPotentialPDF hV.contDiff_one t).neg.congr_deriv (by ring))
        hint_dp
      rw [Pi.neg_apply, Pi.neg_apply] at h
      linarith
    have hmono : ∫ t in x..b, deriv V x * symmetricPotentialPDF V t ≤
        ∫ t in x..b, deriv V t * symmetricPotentialPDF V t :=
      intervalIntegral.integral_mono_on hxb (hint_p.const_mul _) hint_dp fun t ht ↦
        mul_le_mul_of_nonneg_right (hdV_mono ht.1)
          (symmetricPotentialPDF_pos hV.integrable_exp_neg t).le
    rw [intervalIntegral.integral_const_mul, hftc] at hmono
    linarith [(symmetricPotentialPDF_pos hV.integrable_exp_neg b).le]
  have htend : Tendsto (fun b : ℝ ↦ deriv V x * ∫ t in x..b, symmetricPotentialPDF V t)
      atTop (𝓝 (deriv V x * (1 - symmetricPotentialCDF V x))) := by
    have hIoi : ∫ t in Set.Ioi x, symmetricPotentialPDF V t = 1 - symmetricPotentialCDF V x := by
      have hsp := integral_add_compl (s := Set.Iic x) measurableSet_Iic hp_int
      rw [compl_Iic, integral_symmetricPotentialPDF_eq_one hV.integrable_exp_neg,
        ← symmetricPotentialCDF_apply] at hsp
      linarith
    rw [← hIoi]
    exact (intervalIntegral_tendsto_integral_Ioi x hp_int.integrableOn tendsto_id).const_mul _
  have hineq : deriv V x * (1 - symmetricPotentialCDF V x) ≤ symmetricPotentialPDF V x :=
    le_of_tendsto htend hbound
  rw [symmetricPotentialUpperMills_eq hV.even hV.integrable_exp_neg x]
  calc
    (1 - symmetricPotentialCDF V x) / symmetricPotentialPDF V x
        = (deriv V x * (1 - symmetricPotentialCDF V x)) *
            (deriv V x * symmetricPotentialPDF V x)⁻¹ := by
          field_simp [hdV_x_pos.ne', hp_x_pos.ne']
    _ ≤ symmetricPotentialPDF V x * (deriv V x * symmetricPotentialPDF V x)⁻¹ :=
          mul_le_mul_of_nonneg_right hineq (by positivity)
    _ = (deriv V x)⁻¹ := by field_simp [hdV_x_pos.ne', hp_x_pos.ne']

/-- Global nonnegativity `0 ≤ m'(x)` of the lower Mills derivative under convex unimodality. -/
theorem deriv_symmetricPotentialLowerMills_nonneg {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V] (x : ℝ) :
    0 ≤ deriv (symmetricPotentialLowerMills V) x := by
  rw [(hasDerivAt_symmetricPotentialLowerMills hV.contDiff_one hV.integrable_exp_neg x).deriv]
  by_cases hx : 0 ≤ x
  · have hdV : 0 ≤ deriv V x := deriv_nonneg_of_nonneg hV hCU hx
    have hm : 0 ≤ symmetricPotentialLowerMills V x := by
      rw [symmetricPotentialLowerMills_apply]
      exact div_nonneg (symmetricPotentialCDF_pos hV.integrable_exp_neg x).le
        (symmetricPotentialPDF_pos hV.integrable_exp_neg x).le
    linarith [mul_nonneg hdV hm]
  · have hy_pos : 0 < -x := neg_pos.mpr (not_le.mp hx)
    have hupper := symmetricPotentialUpperMills_le_inv_deriv (V := V) hy_pos
    have hdV_pos : 0 < deriv V (-x) := hCU.deriv_pos_of_pos (-x) hy_pos
    have hmul : deriv V (-x) * symmetricPotentialUpperMills V (-x) ≤ 1 := by
      calc
        deriv V (-x) * symmetricPotentialUpperMills V (-x)
            ≤ deriv V (-x) * (deriv V (-x))⁻¹ :=
          mul_le_mul_of_nonneg_left hupper hdV_pos.le
        _ = 1 := mul_inv_cancel₀ hdV_pos.ne'
    rw [deriv_neg_eq_neg hV x, lowerMills_eq_upperMills_neg V x]
    linarith

private lemma antitoneOn_second_deriv_div_sq {V : ℝ → ℝ}
    (hV : IsSymmetricPotential V) (hCU : IsConvexUnimodalPotential V)
    (hRDC : IsReciprocalDriftConvexPotential V) :
    AntitoneOn (fun t : ℝ ↦ deriv (deriv V) t / (deriv V t) ^ 2) (Set.Ioi 0) := by
  let k : ℝ → ℝ := fun t ↦ deriv (deriv V) t / (deriv V t) ^ 2
  have hC2_dV : ContDiffOn ℝ 2 (deriv V) {0}ᶜ :=
    hV.contDiffOn_three.deriv_of_isOpen isOpen_compl_singleton (by norm_num)
  have hC1_ddV : ContDiffOn ℝ 1 (deriv (deriv V)) {0}ᶜ :=
    hC2_dV.deriv_of_isOpen isOpen_compl_singleton (by norm_num)
  have hk_cont : ContinuousOn k (Set.Ioi 0) :=
    (continuous_second_deriv_potential hV).continuousOn.div
      ((continuous_deriv_potential hV).continuousOn.pow 2)
      fun t (ht : 0 < t) ↦ pow_ne_zero 2 (hCU.deriv_pos_of_pos t ht).ne'
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ ht ↦ ht.ne'
  have hk_diff : DifferentiableOn ℝ k (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    exact ((hC1_ddV.differentiableOn one_ne_zero).mono hsub).div
      (((hC2_dV.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero).mono
        hsub |>.pow 2)
      fun t (ht : 0 < t) ↦ pow_ne_zero 2 (hCU.deriv_pos_of_pos t ht).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hk_cont hk_diff fun t ht ↦ ?_
  rw [interior_Ioi, mem_Ioi] at ht
  have ht_ne : t ≠ 0 := ht.ne'
  have hdV_pos : 0 < deriv V t := hCU.deriv_pos_of_pos t ht
  have hdV_ne : deriv V t ≠ 0 := hdV_pos.ne'
  have hdV' : HasDerivAt (deriv V) (deriv (deriv V) t) t :=
    (((hC2_dV.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
      one_ne_zero t ht_ne).differentiableAt (isOpen_compl_singleton.mem_nhds ht_ne)).hasDerivAt
  have hddV' : HasDerivAt (deriv (deriv V)) (deriv (deriv (deriv V)) t) t :=
    ((hC1_ddV.differentiableOn one_ne_zero t ht_ne).differentiableAt
      (isOpen_compl_singleton.mem_nhds ht_ne)).hasDerivAt
  have hden : HasDerivAt (fun s ↦ (deriv V s) ^ 2) (2 * deriv V t * deriv (deriv V) t) t :=
    (hdV'.pow 2).congr_deriv (by ring)
  have hk' : HasDerivAt k
      ((deriv V t * deriv (deriv (deriv V)) t - 2 * (deriv (deriv V) t) ^ 2) /
        (deriv V t) ^ 3) t := by
    refine (hddV'.div hden (pow_ne_zero 2 hdV_ne)).congr_deriv ?_
    field_simp [hdV_ne]
  rw [hk'.deriv]
  have hnum : deriv V t * deriv (deriv (deriv V)) t - 2 * (deriv (deriv V) t) ^ 2 ≤ 0 := by
    linarith [hRDC.reciprocal_drift_convex t ht_ne]
  exact div_nonpos_of_nonpos_of_nonneg hnum (pow_pos hdV_pos 3).le

/-- Second-order lower bound `V'(x) / (V'(x)^2 + V''(x)) ≤ r(x)` for `x > 0` under
reciprocal-drift convexity. -/
theorem inv_deriv_add_le_symmetricPotentialUpperMills {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V]
    [hRDC : IsReciprocalDriftConvexPotential V] {x : ℝ} (hx : 0 < x) :
    deriv V x / (deriv V x ^ 2 + deriv (deriv V) x) ≤ symmetricPotentialUpperMills V x := by
  let k : ℝ → ℝ := fun t ↦ deriv (deriv V) t / (deriv V t) ^ 2
  have hk_anti : AntitoneOn k (Set.Ioi 0) := antitoneOn_second_deriv_div_sq hV hCU hRDC
  have hp_int : Integrable (symmetricPotentialPDF V) volume :=
    integrable_symmetricPotentialPDF hV.integrable_exp_neg
  have hp_cont : Continuous (symmetricPotentialPDF V) :=
    (Real.continuous_exp.comp hV.continuous.neg).const_mul (symmetricPotentialNorm V)⁻¹
  have hdV_cont := continuous_deriv_potential hV
  have hddV_cont := continuous_second_deriv_potential hV
  have hdV_mono := monotone_deriv_of_convexUnimodal hV hCU
  have hdV_x_pos : 0 < deriv V x := hCU.deriv_pos_of_pos x hx
  have hp_x_pos : 0 < symmetricPotentialPDF V x :=
    symmetricPotentialPDF_pos hV.integrable_exp_neg x
  have hbound : ∀ᶠ b : ℝ in atTop,
      symmetricPotentialPDF V x / deriv V x ≤
        (1 + k x) * (∫ t in x..b, symmetricPotentialPDF V t) +
          symmetricPotentialPDF V b / deriv V b := by
    filter_upwards [eventually_ge_atTop x] with b hxb
    have hcont_k : ContinuousOn k (Set.Icc x b) :=
      hddV_cont.continuousOn.div (hdV_cont.continuousOn.pow 2)
        fun t ht ↦ pow_ne_zero 2 (hCU.deriv_pos_of_pos t (lt_of_lt_of_le hx ht.1)).ne'
    have hcont_g : ContinuousOn (fun t ↦ (1 + k t) * symmetricPotentialPDF V t) (Set.uIcc x b) := by
      rw [Set.uIcc_of_le hxb]
      exact (continuousOn_const.add hcont_k).mul hp_cont.continuousOn
    have hint_g : IntervalIntegrable (fun t ↦ (1 + k t) * symmetricPotentialPDF V t) volume x b :=
      hcont_g.intervalIntegrable
    have hderiv_ibp : ∀ t ∈ Set.uIcc x b,
        HasDerivAt (fun s ↦ -symmetricPotentialPDF V s / deriv V s)
          ((1 + k t) * symmetricPotentialPDF V t) t := by
      intro t ht
      rw [Set.uIcc_of_le hxb] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
      have hdV_t_ne : deriv V t ≠ 0 := (hCU.deriv_pos_of_pos t ht_pos).ne'
      have hdp := hasDerivAt_symmetricPotentialPDF hV.contDiff_one t
      have hdV := ((contDiff_one_deriv hV).differentiable one_ne_zero t).hasDerivAt
      refine ((hdp.div hdV hdV_t_ne).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ neg_div _ _)).congr_deriv ?_
      simp only [k]
      field_simp [hdV_t_ne]
      ring
    have hftc : ∫ t in x..b, (1 + k t) * symmetricPotentialPDF V t =
        symmetricPotentialPDF V x / deriv V x - symmetricPotentialPDF V b / deriv V b := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ibp hint_g
      rw [neg_div, neg_div] at h
      linarith
    have hmono : ∫ t in x..b, (1 + k t) * symmetricPotentialPDF V t ≤
        ∫ t in x..b, (1 + k x) * symmetricPotentialPDF V t :=
      intervalIntegral.integral_mono_on hxb hint_g (hp_int.intervalIntegrable.const_mul _)
        fun t ht ↦ mul_le_mul_of_nonneg_right
          (add_le_add_right (hk_anti hx (lt_of_lt_of_le hx ht.1) ht.1) 1)
          (symmetricPotentialPDF_pos hV.integrable_exp_neg t).le
    rw [hftc, intervalIntegral.integral_const_mul] at hmono
    exact sub_le_iff_le_add.mp hmono
  have htend_int : Tendsto (fun b : ℝ ↦ (1 + k x) * ∫ t in x..b, symmetricPotentialPDF V t)
      atTop (𝓝 ((1 + k x) * (1 - symmetricPotentialCDF V x))) := by
    have hIoi : ∫ t in Set.Ioi x, symmetricPotentialPDF V t = 1 - symmetricPotentialCDF V x := by
      have hsp := integral_add_compl (s := Set.Iic x) measurableSet_Iic hp_int
      rw [compl_Iic, integral_symmetricPotentialPDF_eq_one hV.integrable_exp_neg,
        ← symmetricPotentialCDF_apply] at hsp
      linarith
    rw [← hIoi]
    exact (intervalIntegral_tendsto_integral_Ioi x hp_int.integrableOn tendsto_id).const_mul _
  have htend_tail : Tendsto (fun b : ℝ ↦ symmetricPotentialPDF V b / deriv V b) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_div] using
        (tendsto_symmetricPotentialPDF_atTop hV hCU).div_const (deriv V x)) ?_ ?_
    · filter_upwards [eventually_ge_atTop x] with b hxb
      exact div_nonneg (symmetricPotentialPDF_pos hV.integrable_exp_neg b).le
        (hCU.deriv_pos_of_pos b (hx.trans_le hxb)).le
    · filter_upwards [eventually_ge_atTop x] with b hxb
      exact div_le_div_of_nonneg_left (symmetricPotentialPDF_pos hV.integrable_exp_neg b).le
        hdV_x_pos (hdV_mono hxb)
  have hineq : symmetricPotentialPDF V x / deriv V x ≤
      (1 + k x) * (1 - symmetricPotentialCDF V x) := by
    have htend := htend_int.add htend_tail
    rw [add_zero] at htend
    exact ge_of_tendsto htend hbound
  have hdenom_pos : 0 < deriv V x ^ 2 + deriv (deriv V) x :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hdV_x_pos) (hCU.second_deriv_nonneg x)
  calc
    deriv V x / (deriv V x ^ 2 + deriv (deriv V) x)
        = (symmetricPotentialPDF V x / deriv V x) *
            (deriv V x ^ 2 /
              (symmetricPotentialPDF V x * (deriv V x ^ 2 + deriv (deriv V) x))) := by
          field_simp [hdV_x_pos.ne', hp_x_pos.ne', hdenom_pos.ne']
    _ ≤ ((1 + k x) * (1 - symmetricPotentialCDF V x)) *
            (deriv V x ^ 2 /
              (symmetricPotentialPDF V x * (deriv V x ^ 2 + deriv (deriv V) x))) :=
          mul_le_mul_of_nonneg_right hineq (by positivity)
    _ = symmetricPotentialUpperMills V x := by
          rw [symmetricPotentialUpperMills_eq hV.even hV.integrable_exp_neg x]
          simp only [k]
          field_simp [hdV_x_pos.ne', hp_x_pos.ne', hdenom_pos.ne']

/-- Global nonnegativity `0 ≤ m''(x)` of the second derivative of the lower Mills ratio under
reciprocal-drift convexity. -/
theorem second_deriv_symmetricPotentialLowerMills_nonneg {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V]
    [hRDC : IsReciprocalDriftConvexPotential V] (x : ℝ) :
    0 ≤ deriv (deriv (symmetricPotentialLowerMills V)) x := by
  rw [(hasDerivAt_deriv_symmetricPotentialLowerMills hV.contDiff_two hV.integrable_exp_neg x).deriv]
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hy_pos : 0 < -x := neg_pos.mpr hx_neg
    have hlow := inv_deriv_add_le_symmetricPotentialUpperMills (V := V) hy_pos
    have hdV_pos : 0 < deriv V (-x) := hCU.deriv_pos_of_pos (-x) hy_pos
    have hddV_nonneg : 0 ≤ deriv (deriv V) (-x) := hCU.second_deriv_nonneg (-x)
    have hdenom_pos : 0 < deriv V (-x) ^ 2 + deriv (deriv V) (-x) :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hdV_pos) hddV_nonneg
    have hineq : deriv V (-x) ≤
        (deriv (deriv V) (-x) + deriv V (-x) ^ 2) * symmetricPotentialUpperMills V (-x) := by
      have h := mul_le_mul_of_nonneg_left hlow hdenom_pos.le
      rw [mul_div_cancel₀ _ hdenom_pos.ne'] at h
      linarith
    have heven : deriv (deriv V) x = deriv (deriv V) (-x) := by
      simpa only [neg_neg] using second_deriv_even hV (-x)
    rw [deriv_neg_eq_neg hV x, heven, lowerMills_eq_upperMills_neg V x]
    linarith
  · rw [(deriv_even_odd hV.contDiff_one hV.even).2, zero_pow two_ne_zero, add_zero, add_zero]
    refine mul_nonneg (hCU.second_deriv_nonneg 0) ?_
    rw [symmetricPotentialLowerMills_apply]
    exact div_nonneg (symmetricPotentialCDF_pos hV.integrable_exp_neg 0).le
      (symmetricPotentialPDF_pos hV.integrable_exp_neg 0).le
  · have h1 : 0 ≤ (deriv (deriv V) x + deriv V x ^ 2) * symmetricPotentialLowerMills V x := by
      refine mul_nonneg (add_nonneg (hCU.second_deriv_nonneg x) (sq_nonneg _)) ?_
      rw [symmetricPotentialLowerMills_apply]
      exact div_nonneg (symmetricPotentialCDF_pos hV.integrable_exp_neg x).le
        (symmetricPotentialPDF_pos hV.integrable_exp_neg x).le
    linarith [hCU.deriv_pos_of_pos x hx_pos]

/-- Global monotonicity of `deriv (symmetricPotentialLowerMills V)` under reciprocal-drift
convexity. -/
theorem monotone_deriv_symmetricPotentialLowerMills {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V]
    [IsReciprocalDriftConvexPotential V] :
    Monotone (deriv (symmetricPotentialLowerMills V)) :=
  monotone_of_deriv_nonneg
    (fun x ↦ (hasDerivAt_deriv_symmetricPotentialLowerMills
      hV.contDiff_two hV.integrable_exp_neg x).differentiableAt)
    second_deriv_symmetricPotentialLowerMills_nonneg

/-- Tail asymptotic `V'(x) * r(x) → 1` as `x → +∞` under reciprocal-drift convexity. -/
theorem tendsto_deriv_mul_symmetricPotentialUpperMills_atTop {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V]
    [hRDC : IsReciprocalDriftConvexPotential V] :
    Tendsto (fun x ↦ deriv V x * symmetricPotentialUpperMills V x) atTop (𝓝 1) := by
  let k : ℝ → ℝ := fun t ↦ deriv (deriv V) t / (deriv V t) ^ 2
  have hk_anti : AntitoneOn k (Set.Ioi 0) := antitoneOn_second_deriv_div_sq hV hCU hRDC
  have hdV_cont := continuous_deriv_potential hV
  have hddV_cont := continuous_second_deriv_potential hV
  have hk_zero : Tendsto k atTop (𝓝 0) := by
    have hk_le : ∀ᶠ b : ℝ in atTop, k b ≤ (deriv V 1)⁻¹ / (b - 1) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with b hb
      have hb_ge : (1 : ℝ) ≤ b := hb.le
      have hcont_k : ContinuousOn k (Set.uIcc 1 b) := by
        rw [Set.uIcc_of_le hb_ge]
        exact hddV_cont.continuousOn.div (hdV_cont.continuousOn.pow 2)
          fun t ht ↦ pow_ne_zero 2 (hCU.deriv_pos_of_pos t (lt_of_lt_of_le one_pos ht.1)).ne'
      have hint_k : IntervalIntegrable k volume 1 b := hcont_k.intervalIntegrable
      have hderiv_k : ∀ t ∈ Set.uIcc 1 b, HasDerivAt (fun s ↦ -(deriv V s)⁻¹) (k t) t := by
        intro t ht
        rw [Set.uIcc_of_le hb_ge] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht.1
        have hdV_ne : deriv V t ≠ 0 := (hCU.deriv_pos_of_pos t ht_pos).ne'
        have hdV := ((contDiff_one_deriv hV).differentiable one_ne_zero t).hasDerivAt
        refine (hdV.inv hdV_ne).neg.congr_deriv ?_
        simp only [k]
        ring
      have hftc : ∫ t in (1 : ℝ)..b, k t = (deriv V 1)⁻¹ - (deriv V b)⁻¹ := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_k hint_k
        linarith
      have hmono : ∫ _ in (1 : ℝ)..b, k b ≤ ∫ t in (1 : ℝ)..b, k t :=
        intervalIntegral.integral_mono_on hb_ge intervalIntegrable_const hint_k
          fun t ht ↦ hk_anti (lt_of_lt_of_le one_pos ht.1) (one_pos.trans hb) ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
      have hinv_pos : 0 < (deriv V b)⁻¹ := inv_pos.mpr (hCU.deriv_pos_of_pos b (one_pos.trans hb))
      have hmul : (b - 1) * k b ≤ (deriv V 1)⁻¹ := by linarith
      have hb1_pos : 0 < b - 1 := sub_pos.mpr hb
      exact (le_div_iff₀' hb1_pos).mpr hmul
    have hdiv_zero : Tendsto (fun b : ℝ ↦ (deriv V 1)⁻¹ / (b - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sub_one_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_zero ?_ hk_le
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    exact div_nonneg (hCU.second_deriv_nonneg b) (sq_nonneg _)
  have hlow_tend : Tendsto (fun x : ℝ ↦ (1 + k x)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, inv_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hk_zero).inv₀ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hdV_pos : 0 < deriv V x := hCU.deriv_pos_of_pos x hx
    have heq : (1 + k x)⁻¹ = deriv V x / (deriv V x ^ 2 + deriv (deriv V) x) * deriv V x := by
      simp only [k]
      field_simp [hdV_pos.ne']
    rw [heq, mul_comm (deriv V x) (symmetricPotentialUpperMills V x)]
    exact mul_le_mul_of_nonneg_right
      (inv_deriv_add_le_symmetricPotentialUpperMills (V := V) hx) hdV_pos.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hdV_pos : 0 < deriv V x := hCU.deriv_pos_of_pos x hx
    calc
      deriv V x * symmetricPotentialUpperMills V x
          ≤ deriv V x * (deriv V x)⁻¹ :=
        mul_le_mul_of_nonneg_left (symmetricPotentialUpperMills_le_inv_deriv hx) hdV_pos.le
      _ = 1 := mul_inv_cancel₀ hdV_pos.ne'

end ContinuousMillsHierarchy


section PaperContinuousMills

/-- Indicator Stein differential equation, global continuity, and piecewise branch derivatives of
`symmetricPotentialIndSol V z`. -/
theorem continuous_indicator_stein_ode {V : ℝ → ℝ} [hV : IsSymmetricPotential V] (z : ℝ) :
    Continuous (symmetricPotentialIndSol V z) ∧
    (∀ x < z, HasDerivAt (symmetricPotentialIndSol V z)
      ((1 - symmetricPotentialCDF V z) * deriv (symmetricPotentialLowerMills V) x) x) ∧
    (∀ x, z < x → HasDerivAt (symmetricPotentialIndSol V z)
      (-symmetricPotentialCDF V z * deriv (symmetricPotentialLowerMills V) (-x)) x) ∧
    (∀ x ≠ z, symmetricPotentialSteinOp V (symmetricPotentialIndSol V z) x =
      Set.indicator (Set.Iic z) (fun _ ↦ (1 : ℝ)) x - symmetricPotentialCDF V z) :=
  ⟨continuous_symmetricPotentialIndSol hV.contDiff_one hV.integrable_exp_neg z,
    fun _ hx ↦ hasDerivAt_symmetricPotentialIndSol_of_lt hV.contDiff_one hV.integrable_exp_neg hx,
    fun _ hx ↦
      hasDerivAt_symmetricPotentialIndSol_of_gt hV.contDiff_one hV.even hV.integrable_exp_neg hx,
    fun _ hx ↦
      symmetricPotentialSteinOp_indSol_of_ne hV.contDiff_one hV.even hV.integrable_exp_neg hx⟩

/-- Complementary continuous Mills-derivative identity:
`F_V(-x) * m'(x) + F_V(x) * m'(-x) = 1`. -/
theorem continuous_mills_derivative_identity {V : ℝ → ℝ} [hV : IsSymmetricPotential V] (x : ℝ) :
    symmetricPotentialCDF V (-x) * deriv (symmetricPotentialLowerMills V) x +
      symmetricPotentialCDF V x * deriv (symmetricPotentialLowerMills V) (-x) = 1 :=
  symmetricPotentialCDF_mul_deriv_lowerMills_add hV.contDiff_one hV.even hV.integrable_exp_neg x

/-- Under `IsSymmetricPotential V` and `IsConvexUnimodalPotential V`, the pointwise supremum
`⨆ x, |f_z(x)|` equals `symmetricPotentialEnvelope V z`. -/
theorem continuous_envelope_eq_iSup_indSol {V : ℝ → ℝ} [hV : IsSymmetricPotential V]
    [IsConvexUnimodalPotential V] (z : ℝ) :
    (⨆ x : ℝ, |symmetricPotentialIndSol V z x|) = symmetricPotentialEnvelope V z :=
  iSup_abs_symmetricPotentialIndSol_eq_envelope hV.contDiff_one hV.even
    hV.integrable_exp_neg deriv_symmetricPotentialLowerMills_nonneg z

/-- Under `(V1)`--`(V3)`, the boundary score-density decay `V'(x) * p_V(x) → 0` as
`x → ±∞` holds automatically. -/
theorem continuous_drift_mul_pdf_tendsto_zero {V : ℝ → ℝ}
    [hV : IsSymmetricPotential V] [hCU : IsConvexUnimodalPotential V]
    [hRDC : IsReciprocalDriftConvexPotential V] :
    Tendsto (fun x ↦ deriv V x * symmetricPotentialPDF V x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ deriv V x * symmetricPotentialPDF V x) atBot (𝓝 0) := by
  have hC1_dV : ContDiff ℝ 1 (deriv V) :=
    contDiffOn_univ.mp (hV.contDiff_two.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))
  have hC2_dV : ContDiffOn ℝ 2 (deriv V) {0}ᶜ :=
    hV.contDiffOn_three.deriv_of_isOpen isOpen_compl_singleton (by norm_num)
  have hC1_ddV : ContDiffOn ℝ 1 (deriv (deriv V)) {0}ᶜ :=
    hC2_dV.deriv_of_isOpen isOpen_compl_singleton (by norm_num)
  have hdV_mono : Monotone (deriv V) :=
    monotone_of_deriv_nonneg (hC1_dV.differentiable one_ne_zero) hCU.second_deriv_nonneg
  let q : ℝ → ℝ := fun t ↦ (deriv V t)⁻¹
  let q' : ℝ → ℝ := fun t ↦ -deriv (deriv V) t / deriv V t ^ 2
  have hq_hasDeriv : ∀ t : ℝ, 0 < t → HasDerivAt q (q' t) t := by
    intro t ht
    have hdV_t : HasDerivAt (deriv V) (deriv (deriv V) t) t :=
      (hC1_dV.differentiable one_ne_zero t).hasDerivAt
    refine (hdV_t.inv (hCU.deriv_pos_of_pos t ht).ne').congr_deriv ?_
    dsimp only [q']
  have hq'_hasDeriv : ∀ t : ℝ, 0 < t →
      HasDerivAt q'
        ((2 * deriv (deriv V) t ^ 2 - deriv V t * deriv (deriv (deriv V)) t) / deriv V t ^ 3)
        t := by
    intro t ht
    have hdV_pos := hCU.deriv_pos_of_pos t ht
    have hdV_ne : deriv V t ≠ 0 := hdV_pos.ne'
    have hdV_t : HasDerivAt (deriv V) (deriv (deriv V) t) t :=
      (hC1_dV.differentiable one_ne_zero t).hasDerivAt
    have hddV_t : HasDerivAt (deriv (deriv V)) (deriv (deriv (deriv V)) t) t :=
      (((hC1_ddV.differentiableOn one_ne_zero t ht.ne').differentiableAt
        (isOpen_compl_singleton.mem_nhds ht.ne')).hasDerivAt)
    have hden : HasDerivAt (fun s ↦ deriv V s ^ 2) (2 * deriv V t * deriv (deriv V) t) t :=
      (hdV_t.pow 2).congr_deriv (by ring)
    refine ((hddV_t.neg.div hden (pow_ne_zero 2 hdV_ne)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [q'])).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp [hdV_ne]
    ring
  have hq'_mono : MonotoneOn q' (Set.Ioi 0) := by
    have hcont : ContinuousOn q' (Set.Ioi 0) :=
      fun t (ht : 0 < t) ↦ (hq'_hasDeriv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ q' (interior (Set.Ioi (0 : ℝ))) := by
      rw [interior_Ioi]
      exact fun t (ht : 0 < t) ↦ (hq'_hasDeriv t ht).differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont hdiff fun t ht ↦ ?_
    rw [interior_Ioi, mem_Ioi] at ht
    rw [(hq'_hasDeriv t ht).deriv]
    exact div_nonneg (hRDC.reciprocal_drift_convex t ht.ne')
      (pow_pos (hCU.deriv_pos_of_pos t ht) 3).le
  have hratio_le : ∀ x : ℝ, 2 ≤ x → deriv (deriv V) x / deriv V x ^ 2 ≤ 2 * q 1 / x := by
    intro x hx2
    have hx_pos : 0 < x := by linarith
    have hx2_lt : x / 2 < x := by linarith
    have hx2_ge1 : 1 ≤ x / 2 := by linarith
    have hx2_pos : 0 < x / 2 := by linarith
    have hcont_q : ContinuousOn q (Set.Icc (x / 2) x) :=
      fun t ht ↦ (hq_hasDeriv t (hx2_pos.trans_le ht.1)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope q q' hx2_lt hcont_q
      fun t ht ↦ hq_hasDeriv t (hx2_pos.trans ht.1)
    have hξ_pos : 0 < ξ := hx2_pos.trans hξ.1
    have hmono := hq'_mono hξ_pos hx_pos hξ.2.le
    have hq_nonneg : 0 ≤ q x := inv_nonneg.mpr (hCU.deriv_pos_of_pos x hx_pos).le
    have hq_le1 : q (x / 2) ≤ q 1 :=
      inv_anti₀ (hCU.deriv_pos_of_pos 1 one_pos) (hdV_mono hx2_ge1)
    have hdiv : -(2 * q 1 / x) ≤ (q x - q (x / 2)) / (x - x / 2) := by
      rw [← neg_div, show x - x / 2 = x / 2 by ring, div_div_eq_mul_div,
        div_le_div_iff_of_pos_right hx_pos]
      linarith
    have hq'_le : -(2 * q 1 / x) ≤ q' x := hdiv.trans (hslope.symm ▸ hmono)
    dsimp only [q'] at hq'_le
    rw [neg_div] at hq'_le
    linarith
  let M : ℝ := max 2 (4 * q 1 + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hdVM_pos : 0 < deriv V M := hCU.deriv_pos_of_pos M hM_pos
  let c : ℝ := deriv V M / 2
  have hc_pos : 0 < c := by positivity
  let W : ℝ → ℝ := fun t ↦ V t - Real.log (deriv V t)
  have hW_deriv : ∀ t : ℝ, M ≤ t →
      HasDerivAt W (deriv V t * (1 - deriv (deriv V) t / deriv V t ^ 2)) t := by
    intro t htM
    have ht_pos : 0 < t := hM_pos.trans_le htM
    have hdV_pos : 0 < deriv V t := hCU.deriv_pos_of_pos t ht_pos
    have hdV_ne : deriv V t ≠ 0 := hdV_pos.ne'
    have hV_d : HasDerivAt V (deriv V t) t :=
      (hV.contDiff_one.differentiable one_ne_zero t).hasDerivAt
    have hlog_d : HasDerivAt (fun s ↦ Real.log (deriv V s)) (deriv (deriv V) t / deriv V t) t :=
      (hC1_dV.differentiable one_ne_zero t).hasDerivAt.log hdV_ne
    refine (hV_d.sub hlog_d).congr_deriv ?_
    field_simp [hdV_ne]
  have hW_ge : ∀ x : ℝ, M ≤ x → W M + c * (x - M) ≤ W x := by
    intro x hMx
    rcases eq_or_lt_of_le hMx with rfl | hMx_lt
    · simp
    · have hcont_W : ContinuousOn W (Set.Icc M x) :=
        fun t ht ↦ (hW_deriv t ht.1).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope W
        (fun t ↦ deriv V t * (1 - deriv (deriv V) t / deriv V t ^ 2)) hMx_lt hcont_W
        fun t ht ↦ hW_deriv t ht.1.le
      have hξM : M ≤ ξ := hξ.1.le
      have hratio : deriv (deriv V) ξ / deriv V ξ ^ 2 ≤ 1 / 2 := by
        have h1 := hratio_le ξ (hM2.trans hξM)
        have h4q : 4 * q 1 < ξ :=
          (lt_of_lt_of_le (by linarith [le_max_right (2 : ℝ) (4 * q 1 + 1)] : 4 * q 1 < M) hξM)
        have hξ_pos : 0 < ξ := hM_pos.trans_le hξM
        have hq1_nn : 0 ≤ q 1 := inv_nonneg.mpr (hCU.deriv_pos_of_pos 1 one_pos).le
        have h2 : 2 * q 1 / ξ ≤ 1 / 2 := by
          rw [div_le_iff₀ hξ_pos]
          linarith
        exact h1.trans h2
      have hderiv_ge : c ≤ deriv V ξ * (1 - deriv (deriv V) ξ / deriv V ξ ^ 2) := by
        have hdV_ge : deriv V M ≤ deriv V ξ := hdV_mono hξM
        calc
          c = deriv V M * (1 - 1 / 2) := by dsimp only [c]; ring
          _ ≤ deriv V ξ * (1 - deriv (deriv V) ξ / deriv V ξ ^ 2) :=
            mul_le_mul hdV_ge (by linarith) (by norm_num) (hCU.deriv_pos_of_pos ξ (by linarith)).le
      have hsub_pos : 0 < x - M := sub_pos.mpr hMx_lt
      rw [hslope] at hderiv_ge
      linarith [(le_div_iff₀ hsub_pos).mp hderiv_ge]
  have htop : Tendsto (fun x ↦ deriv V x * symmetricPotentialPDF V x) atTop (𝓝 0) := by
    have hdom : Tendsto (fun x ↦ (symmetricPotentialNorm V)⁻¹ * Real.exp (-(W M + c * (x - M))))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(W M + c * (x - M)))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        rw [tendsto_neg_atBot_iff]
        have hlin : Tendsto (fun x : ℝ ↦ (W M - c * M) + c * x) atTop atTop :=
          tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hc_pos)
        refine hlin.congr fun x ↦ ?_
        ring
      simpa only [mul_zero] using hexp.const_mul (symmetricPotentialNorm V)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_ge_atTop M] with x hxM
      have hx_pos : 0 < x := hM_pos.trans_le hxM
      exact mul_nonneg (hCU.deriv_pos_of_pos x hx_pos).le
        (symmetricPotentialPDF_pos hV.integrable_exp_neg x).le
    · filter_upwards [eventually_ge_atTop M] with x hxM
      have hx_pos : 0 < x := hM_pos.trans_le hxM
      have hdV_pos : 0 < deriv V x := hCU.deriv_pos_of_pos x hx_pos
      have hexp_eq : Real.exp (-W x) = deriv V x * Real.exp (-V x) := by
        dsimp only [W]
        rw [show -(V x - Real.log (deriv V x)) = Real.log (deriv V x) + (-V x) by ring,
          Real.exp_add, Real.exp_log hdV_pos]
      have hexp_le : Real.exp (-W x) ≤ Real.exp (-(W M + c * (x - M))) :=
        Real.exp_le_exp.mpr (neg_le_neg (hW_ge x hxM))
      rw [symmetricPotentialPDF_apply]
      calc
        deriv V x * ((symmetricPotentialNorm V)⁻¹ * Real.exp (-V x))
            = (symmetricPotentialNorm V)⁻¹ * (deriv V x * Real.exp (-V x)) := by ring
        _ = (symmetricPotentialNorm V)⁻¹ * Real.exp (-W x) := by rw [hexp_eq]
        _ ≤ (symmetricPotentialNorm V)⁻¹ * Real.exp (-(W M + c * (x - M))) :=
            mul_le_mul_of_nonneg_left hexp_le
              (inv_pos.mpr (symmetricPotentialNorm_pos hV.integrable_exp_neg)).le
  have hbot : Tendsto (fun x ↦ deriv V x * symmetricPotentialPDF V x) atBot (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ ↦ -(deriv V (-x) * symmetricPotentialPDF V (-x)))
        atBot (𝓝 (-0)) := (htop.comp tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at hneg
    refine hneg.congr fun x ↦ ?_
    have hodd : deriv V (-x) = -deriv V x := (deriv_even_odd hV.contDiff_one hV.even).1 x
    have heven : symmetricPotentialPDF V (-x) = symmetricPotentialPDF V x :=
      symmetricPotentialPDF_even hV.even x
    rw [hodd, heven]
    ring
  exact ⟨htop, hbot⟩

/-- Continuous Mills-ratio hierarchy for symmetric convex unimodal potentials:
1. Under `IsConvexUnimodalPotential V`, `0 < r(x) ≤ (V'(x))⁻¹` for `x > 0` and `0 ≤ m'(x)` on
   `ℝ`.
2. If `IsReciprocalDriftConvexPotential V` also holds, then
   `V'(x) / (V'(x)^2 + V''(x)) ≤ r(x) ≤ (V'(x))⁻¹` for `x > 0`, `0 ≤ m''(x)` on `ℝ`, and
   `V'(x) * r(x) → 1` as `x → +∞`. -/
theorem continuous_mills_hierarchy {V : ℝ → ℝ}
    [IsSymmetricPotential V] [IsConvexUnimodalPotential V] :
    ((∀ x : ℝ, 0 < x →
        0 < symmetricPotentialUpperMills V x ∧
          symmetricPotentialUpperMills V x ≤ (deriv V x)⁻¹) ∧
      (∀ x : ℝ, 0 ≤ deriv (symmetricPotentialLowerMills V) x)) ∧
    (IsReciprocalDriftConvexPotential V →
      (∀ x : ℝ, 0 < x →
        deriv V x / (deriv V x ^ 2 + deriv (deriv V) x) ≤ symmetricPotentialUpperMills V x ∧
          symmetricPotentialUpperMills V x ≤ (deriv V x)⁻¹) ∧
      (∀ x : ℝ, 0 ≤ deriv (deriv (symmetricPotentialLowerMills V)) x) ∧
      Tendsto (fun x ↦ deriv V x * symmetricPotentialUpperMills V x) atTop (𝓝 1)) := by
  refine ⟨⟨fun _ hx ↦ ⟨symmetricPotentialUpperMills_pos_of_pos hx,
      symmetricPotentialUpperMills_le_inv_deriv hx⟩,
    deriv_symmetricPotentialLowerMills_nonneg⟩, fun _ ↦ ?_⟩
  exact ⟨fun _ hx ↦ ⟨inv_deriv_add_le_symmetricPotentialUpperMills hx,
      symmetricPotentialUpperMills_le_inv_deriv hx⟩,
    second_deriv_symmetricPotentialLowerMills_nonneg,
    tendsto_deriv_mul_symmetricPotentialUpperMills_atTop⟩

end PaperContinuousMills

end Papers.arxiv_2609_25380
