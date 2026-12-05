module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Schmidt, Mark Sellke, "On
   Anti-Confinement Estimates for Self-Repelling Random Walks", arXiv:2602.14497,
   https://arxiv.org/abs/2602.14497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.ContinuousAffineMap

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Symmetric Laws Under a One-Variable Tilt

This module formalizes the convex-geometric and analytic lower bound for symmetric random variables
under a one-variable exponential tilt (Section 4 of Tobias Schmidt and Mark Sellke,
"On Anti-Confinement Estimates for Self-Repelling Random Walks", `arXiv:2602.14497`).

## Main declarations

- `Papers.arxiv_2602_14497.ratio_extreme_attained`: a ratio `L₁ x / L₂ x` of continuous affine
  functionals with `L₂ > 0` on a nonempty compact convex subset `K` of a Hausdorff locally convex
  real topological vector space attains its minimum at an extreme point of `K`.
- `Papers.arxiv_2602_14497.symmetricMomentSet`,
  `Papers.arxiv_2602_14497.isCompact_symmetricMomentSet`,
  `Papers.arxiv_2602_14497.convex_symmetricMomentSet`,
  `Papers.arxiv_2602_14497.symmetricMomentSet_extreme_at_most_two_abs`: compactness, convexity,
  and four-point (`{±a, ±b}`) extreme-point support reduction for symmetric probability weights on
  a finite symmetric subset of `ℝ` with prescribed second moment `V ^ 2`.
- `Papers.arxiv_2602_14497.fourPointNum`, `Papers.arxiv_2602_14497.fourPointDenom`,
  `Papers.arxiv_2602_14497.minimiser_is_two_point`,
  `Papers.arxiv_2602_14497.minimiser_is_two_point_cleared`,
  `Papers.arxiv_2602_14497.minimiser_is_two_point_eq_iff`: sharp two-point `V * Real.tanh (β * V)`
  lower bound and equality characterization on four-point symmetric laws when `β * V ≤ 2`.
- `Papers.arxiv_2602_14497.twoBlockTiltMeasure`,
  `Papers.arxiv_2602_14497.isProbabilityMeasure_twoBlockTiltMeasure`,
  `Papers.arxiv_2602_14497.integral_twoBlockTiltMeasure_eq`,
  `Papers.arxiv_2602_14497.ab_tanh_bound`,
  `Papers.arxiv_2602_14497.ab_tanh_bound_variance`: the `V * Real.tanh (β * V)` covariance
  lower bound for two-block exponentially tilted symmetric laws.

## Source correspondence

- `main.tex`, Section 4 and
  Section 3:
  - `\label{lem:ratio-extreme-attained}`: `ratio_extreme_attained`.
  - `\label{eq:Z-four-point}`, and extreme-point proposition:
    `symmetricMomentSet`, `isCompact_symmetricMomentSet`, `convex_symmetricMomentSet`,
    `fourPointNum`, `fourPointDenom`, `symmetricMomentSet_extreme_at_most_two_abs`.
  - `\label{prop:minimiser_is_two_point}`: `minimiser_is_two_point`,
    `minimiser_is_two_point_cleared`, `fourPointRatio_eq_of_eq`,
    `minimiser_is_two_point_eq_iff_of_lt`, `minimiser_is_two_point_eq_iff`.
  - `\label{eq:AB-tilt-def}` and `\label{lemma:AB-tanh_bound}`: `twoBlockTiltMeasure`,
    `isProbabilityMeasure_twoBlockTiltMeasure`, `integral_twoBlockTiltMeasure_eq`,
    `ab_tanh_bound`, `ab_tanh_bound_variance`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2602_14497

/-! ### Ratio of Continuous Affine Maps on Compact Convex Sets -/

private lemma continuousAffineMap_apply_combo
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (f : E →ᴬ[ℝ] ℝ) {x y : E} {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  rw [ha, ← AffineMap.lineMap_apply_module, f.apply_lineMap, AffineMap.lineMap_apply_module]
  simp only [smul_eq_mul]

/-- A ratio `L₁ x / L₂ x` of continuous real-valued affine functionals with `L₂ > 0` on a
nonempty compact convex subset `K` of a Hausdorff locally convex real topological vector space
attains its minimum on `K` at an extreme point of `K`. -/
theorem ratio_extreme_attained
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (L₁ L₂ : E →ᴬ[ℝ] ℝ) (hL₂ : ∀ x ∈ K, 0 < L₂ x) :
    ∃ x₀ ∈ K.extremePoints ℝ, ∀ x ∈ K, L₁ x₀ / L₂ x₀ ≤ L₁ x / L₂ x := by
  have hF_cont : ContinuousOn (fun x ↦ L₁ x / L₂ x) K :=
    L₁.continuous.continuousOn.div L₂.continuous.continuousOn fun x hx ↦ (hL₂ x hx).ne'
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont
  set m : ℝ := L₁ x₀ / L₂ x₀
  set M : Set E := {x ∈ K | L₁ x = m * L₂ x}
  have hx₀M : x₀ ∈ M := ⟨hx₀K, (div_eq_iff (hL₂ x₀ hx₀K).ne').1 rfl⟩
  have hM_ne : M.Nonempty := ⟨x₀, hx₀M⟩
  have hM_comp : IsCompact M :=
    hK_comp.inter_right (isClosed_eq L₁.continuous (continuous_const.mul L₂.continuous))
  have hM_conv : Convex ℝ M := by
    intro x hx y hy a b ha hb hab
    refine ⟨hK_conv hx.1 hy.1 ha hb hab, ?_⟩
    rw [continuousAffineMap_apply_combo L₁ hab, continuousAffineMap_apply_combo L₂ hab,
      hx.2, hy.2]
    ring
  have hKM : IsExtreme ℝ K M := by
    refine ⟨fun _ hx ↦ hx.1, ?_⟩
    rintro x₁ hx₁K x₂ hx₂K z hzM ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hx₁K, ?_⟩
    have hle₁ : m * L₂ x₁ ≤ L₁ x₁ := (le_div_iff₀ (hL₂ x₁ hx₁K)).1 (hx₀_min hx₁K)
    have hle₂ : m * L₂ x₂ ≤ L₁ x₂ := (le_div_iff₀ (hL₂ x₂ hx₂K)).1 (hx₀_min hx₂K)
    have hz_eq : a * L₁ x₁ + b * L₁ x₂ = m * (a * L₂ x₁ + b * L₂ x₂) := by
      have hz' := hzM.2
      rwa [continuousAffineMap_apply_combo L₁ hab, continuousAffineMap_apply_combo L₂ hab] at hz'
    by_contra hne
    have hlt₁ : m * L₂ x₁ < L₁ x₁ := lt_of_le_of_ne hle₁ (Ne.symm hne)
    have h1 : a * (m * L₂ x₁) < a * L₁ x₁ := mul_lt_mul_of_pos_left hlt₁ ha
    have h2 : b * (m * L₂ x₂) ≤ b * L₁ x₂ := mul_le_mul_of_nonneg_left hle₂ hb.le
    linarith
  obtain ⟨x_ext, hx_ext_M⟩ := hM_comp.extremePoints_nonempty hM_ne
  refine ⟨x_ext, hKM.extremePoints_subset_extremePoints hx_ext_M, fun x hxK ↦ ?_⟩
  have hx_ext_eq : L₁ x_ext / L₂ x_ext = m :=
    (div_eq_iff (hL₂ x_ext hx_ext_M.1.1).ne').2 hx_ext_M.1.2
  rw [hx_ext_eq]
  exact hx₀_min hxK

/-! ### Extreme Points of Symmetric Probability Weights With Fixed Second Moment -/

/-- The set of symmetric probability weight vectors on a finite set `Ω ⊆ ℝ` with second moment
equal to `V ^ 2`. -/
def symmetricMomentSet (Ω : Finset ℝ) (V : ℝ) : Set (Ω → ℝ) :=
  {w | (∀ s, 0 ≤ w s) ∧
    (∀ s, w (if h : -s.1 ∈ Ω then ⟨-s.1, h⟩ else s) = w s) ∧
    (∑ s, w s = 1) ∧
    (∑ s, w s * s.1 ^ 2 = V ^ 2)}

@[simp]
theorem mem_symmetricMomentSet {Ω : Finset ℝ} {V : ℝ} {w : Ω → ℝ} :
    w ∈ symmetricMomentSet Ω V ↔
      (∀ s, 0 ≤ w s) ∧
      (∀ s, w (if h : -s.1 ∈ Ω then ⟨-s.1, h⟩ else s) = w s) ∧
      (∑ s, w s = 1) ∧
      (∑ s, w s * s.1 ^ 2 = V ^ 2) :=
  Iff.rfl

/-- `symmetricMomentSet Ω V` is compact in `Ω → ℝ`. -/
theorem isCompact_symmetricMomentSet (Ω : Finset ℝ) (V : ℝ) :
    IsCompact (symmetricMomentSet Ω V) := by
  have hsub : symmetricMomentSet Ω V ⊆ Set.pi Set.univ (fun _ : Ω ↦ Set.Icc (0 : ℝ) 1) := by
    intro w hw s _
    refine ⟨hw.1 s, ?_⟩
    calc w s ≤ ∑ t : Ω, w t := Finset.single_le_sum (fun t _ ↦ hw.1 t) (Finset.mem_univ s)
      _ = 1 := hw.2.2.1
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Ω ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed (symmetricMomentSet Ω V) := by
    have h1 : IsClosed {w : Ω → ℝ | ∀ s, 0 ≤ w s} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun s : Ω ↦ isClosed_le continuous_const (continuous_apply s)
    have h2 : IsClosed {w : Ω → ℝ | ∀ s, w (if h : -s.1 ∈ Ω then ⟨-s.1, h⟩ else s) = w s} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun s : Ω ↦ isClosed_eq (continuous_apply _) (continuous_apply s)
    have h3 : IsClosed {w : Ω → ℝ | ∑ s, w s = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h4 : IsClosed {w : Ω → ℝ | ∑ s, w s * s.1 ^ 2 = V ^ 2} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  exact hbox.of_isClosed_subset hclosed hsub

/-- `symmetricMomentSet Ω V` is convex in `Ω → ℝ`. -/
theorem convex_symmetricMomentSet (Ω : Finset ℝ) (V : ℝ) :
    Convex ℝ (symmetricMomentSet Ω V) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rcases hw₁ with ⟨h1_nn, h1_sym, h1_sum, h1_var⟩
  rcases hw₂ with ⟨h2_nn, h2_sym, h2_sum, h2_var⟩
  refine ⟨fun s ↦ add_nonneg (mul_nonneg ha (h1_nn s)) (mul_nonneg hb (h2_nn s)),
    fun s ↦ ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1_sym s, h2_sym s]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1_sum, h2_sum, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ s : Ω, (a * w₁ s + b * w₂ s) * s.1 ^ 2
        = a * (∑ s : Ω, w₁ s * s.1 ^ 2) + b * (∑ s : Ω, w₂ s * s.1 ^ 2) := by
          simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = a * V ^ 2 + b * V ^ 2 := by rw [h1_var, h2_var]
      _ = V ^ 2 := by rw [← add_mul, hab, one_mul]

/-- Numerator `p * a * sinh(β a) + (1 - p) * b * sinh(β b)` for a symmetric four-point law on
`{±a, ±b}`. -/
noncomputable def fourPointNum (a b p β : ℝ) : ℝ :=
  p * a * Real.sinh (β * a) + (1 - p) * b * Real.sinh (β * b)

@[simp]
theorem fourPointNum_def (a b p β : ℝ) :
    fourPointNum a b p β = p * a * Real.sinh (β * a) + (1 - p) * b * Real.sinh (β * b) :=
  rfl

/-- Denominator `p * cosh(β a) + (1 - p) * cosh(β b)` for a symmetric four-point law on
`{±a, ±b}`. -/
noncomputable def fourPointDenom (a b p β : ℝ) : ℝ :=
  p * Real.cosh (β * a) + (1 - p) * Real.cosh (β * b)

@[simp]
theorem fourPointDenom_def (a b p β : ℝ) :
    fourPointDenom a b p β = p * Real.cosh (β * a) + (1 - p) * Real.cosh (β * b) :=
  rfl

/-- `fourPointDenom a b p β` is strictly positive (in fact `≥ 1`) whenever `0 ≤ p ≤ 1`. -/
theorem fourPointDenom_pos {a b p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < fourPointDenom a b p β := by
  have h1 : 1 ≤ Real.cosh (β * a) := Real.one_le_cosh (β * a)
  have h2 : 1 ≤ Real.cosh (β * b) := Real.one_le_cosh (β * b)
  have hge : 1 ≤ fourPointDenom a b p β := by
    calc (1 : ℝ) = p * 1 + (1 - p) * 1 := by ring
      _ ≤ p * Real.cosh (β * a) + (1 - p) * Real.cosh (β * b) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hp0)
          (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp1))
  linarith

private lemma mem_of_mem_image_abs {Ω : Finset ℝ} (hΩ : ∀ x ∈ Ω, -x ∈ Ω)
    {r : ℝ} (hr : r ∈ Ω.image abs) : 0 ≤ r ∧ r ∈ Ω := by
  rcases Finset.mem_image.1 hr with ⟨x, hxΩ, rfl⟩
  refine ⟨abs_nonneg x, ?_⟩
  rcases le_total 0 x with hx | hx
  · rwa [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    exact hΩ x hxΩ

private noncomputable def pairWeight (Ω : Finset ℝ) (w : Ω → ℝ) (r : ℝ) : ℝ :=
  if hr : r ∈ Ω then if r = 0 then w ⟨r, hr⟩ else 2 * w ⟨r, hr⟩ else 0

private lemma pairWeight_nonneg (Ω : Finset ℝ) {w : Ω → ℝ} (hw : ∀ s, 0 ≤ w s) (r : ℝ) :
    0 ≤ pairWeight Ω w r := by
  unfold pairWeight
  split_ifs
  · exact hw _
  · exact mul_nonneg two_pos.le (hw _)
  · exact le_rfl

private lemma pairWeight_abs_eq {Ω : Finset ℝ} (hΩ : ∀ x ∈ Ω, -x ∈ Ω)
    {w : Ω → ℝ} (h_sym : ∀ s : Ω, w ⟨-s.1, hΩ s.1 s.2⟩ = w s) (s : Ω) :
    pairWeight Ω w |s.1| = if s.1 = 0 then w s else 2 * w s := by
  obtain ⟨_, habs_mem⟩ := mem_of_mem_image_abs hΩ (Finset.mem_image_of_mem abs s.2)
  have hw_abs : w ⟨|s.1|, habs_mem⟩ = w s := by
    rcases le_total 0 s.1 with hs | hs
    · congr 1; exact Subtype.ext (abs_of_nonneg hs)
    · have hsub : (⟨|s.1|, habs_mem⟩ : Ω) = ⟨-s.1, hΩ s.1 s.2⟩ :=
        Subtype.ext (abs_of_nonpos hs)
      rw [hsub, h_sym s]
  unfold pairWeight
  simp only [dite_eq_left habs_mem, hw_abs, abs_eq_zero]

private lemma pairWeight_pos_iff {Ω : Finset ℝ} (hΩ : ∀ x ∈ Ω, -x ∈ Ω)
    {w : Ω → ℝ} (h_sym : ∀ s : Ω, w ⟨-s.1, hΩ s.1 s.2⟩ = w s)
    {s : Ω} : 0 < pairWeight Ω w |s.1| ↔ 0 < w s := by
  rw [pairWeight_abs_eq hΩ h_sym s]
  split_ifs
  · exact Iff.rfl
  · exact mul_pos_iff_of_pos_left two_pos

private lemma sum_sym_mul_eq_sum_image_abs {Ω : Finset ℝ} (hΩ : ∀ x ∈ Ω, -x ∈ Ω)
    {f : Ω → ℝ} (hf : ∀ s : Ω, f ⟨-s.1, hΩ s.1 s.2⟩ = f s) (ψ : ℝ → ℝ) :
    ∑ s : Ω, f s * ψ s.1 =
      ∑ r ∈ Ω.image abs, pairWeight Ω f r * ((ψ r + ψ (-r)) / 2) := by
  classical
  have hmaps : ∀ s ∈ (Finset.univ : Finset Ω), |s.1| ∈ Ω.image abs :=
    fun s _ ↦ Finset.mem_image_of_mem abs s.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr0, hrΩ⟩ := mem_of_mem_image_abs hΩ hr
  unfold pairWeight
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hfilt : (Finset.univ.filter fun s : Ω ↦ |s.1| = 0) = {⟨0, hrΩ⟩} := by
      ext s
      simp [Subtype.ext_iff]
    rw [hfilt, Finset.sum_singleton, dite_eq_left hrΩ, ite_eq_left rfl]
    simp only [neg_zero, add_self_div_two]
  · have hne : (⟨r, hrΩ⟩ : Ω) ≠ ⟨-r, hΩ r hrΩ⟩ := by
      intro h
      have h' : r = -r := congrArg Subtype.val h
      linarith
    have hfilt : (Finset.univ.filter fun s : Ω ↦ |s.1| = r) =
        {⟨r, hrΩ⟩, ⟨-r, hΩ r hrΩ⟩} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, abs_eq hr0]
    rw [hfilt, Finset.sum_pair hne, hf ⟨r, hrΩ⟩]
    split_ifs
    · linarith
    · ring

private noncomputable def symLift (Ω : Finset ℝ) (c : ℝ → ℝ) (s : Ω) : ℝ :=
  if s.1 = 0 then c 0 else c |s.1| / 2

private lemma symLift_sym {Ω : Finset ℝ} (hΩ : ∀ x ∈ Ω, -x ∈ Ω) (c : ℝ → ℝ) (s : Ω) :
    symLift Ω c ⟨-s.1, hΩ s.1 s.2⟩ = symLift Ω c s := by
  simp only [symLift, neg_eq_zero, abs_neg]

private lemma pairWeight_symLift {Ω : Finset ℝ} (hΩ : ∀ x ∈ Ω, -x ∈ Ω)
    (c : ℝ → ℝ) {r : ℝ} (hr : r ∈ Ω.image abs) :
    pairWeight Ω (symLift Ω c) r = c r := by
  obtain ⟨hr0, hrΩ⟩ := mem_of_mem_image_abs hΩ hr
  unfold pairWeight symLift
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [dite_eq_left hrΩ]
  · split_ifs
    · linarith
    · simp only [abs_of_pos hr_pos]
      ring

private lemma card_pos_pairWeight_le_two {Ω : Finset ℝ} (hΩ : ∀ x ∈ Ω, -x ∈ Ω) {V : ℝ}
    {w : Ω → ℝ} (hw : w ∈ (symmetricMomentSet Ω V).extremePoints ℝ) :
    ((Ω.image abs).filter fun r ↦ 0 < pairWeight Ω w r).card ≤ 2 := by
  classical
  have hw_mem := hw.1
  have h_sym : ∀ s : Ω, w ⟨-s.1, hΩ s.1 s.2⟩ = w s := fun s ↦ by
    have hs := hw_mem.2.1 s
    rwa [dite_eq_left (hΩ s.1 s.2)] at hs
  set A := Ω.image abs
  set A_pos := A.filter fun r ↦ 0 < pairWeight Ω w r
  by_contra! hcard
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23⟩ := Finset.two_lt_card.1 hcard
  have hr₁A : r₁ ∈ A := (Finset.mem_filter.1 hr₁).1
  have hr₂A : r₂ ∈ A := (Finset.mem_filter.1 hr₂).1
  have hr₃A : r₃ ∈ A := (Finset.mem_filter.1 hr₃).1
  have hu₁ : 0 < pairWeight Ω w r₁ := (Finset.mem_filter.1 hr₁).2
  have hu₂ : 0 < pairWeight Ω w r₂ := (Finset.mem_filter.1 hr₂).2
  have hu₃ : 0 < pairWeight Ω w r₃ := (Finset.mem_filter.1 hr₃).2
  set d₁ : ℝ := r₂ ^ 2 - r₃ ^ 2
  set d₂ : ℝ := r₃ ^ 2 - r₁ ^ 2
  set d₃ : ℝ := r₁ ^ 2 - r₂ ^ 2
  have hd_ne : d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0 := by
    by_contra! hd0
    rcases hd0 with ⟨_, _, hd3⟩
    have hr₁0 : 0 ≤ r₁ := (mem_of_mem_image_abs hΩ hr₁A).1
    have hr₂0 : 0 ≤ r₂ := (mem_of_mem_image_abs hΩ hr₂A).1
    exact h12 ((sq_eq_sq₀ hr₁0 hr₂0).1 (sub_eq_zero.1 hd3))
  set D : ℝ := |d₁| + |d₂| + |d₃|
  have hD_pos : 0 < D := by
    rcases hd_ne with h | h | h
    · have : 0 < |d₁| := abs_pos.mpr h
      linarith [abs_nonneg d₂, abs_nonneg d₃]
    · have : 0 < |d₂| := abs_pos.mpr h
      linarith [abs_nonneg d₁, abs_nonneg d₃]
    · have : 0 < |d₃| := abs_pos.mpr h
      linarith [abs_nonneg d₁, abs_nonneg d₂]
  set u_min : ℝ := min (pairWeight Ω w r₁) (min (pairWeight Ω w r₂) (pairWeight Ω w r₃))
  have hu_pos : 0 < u_min := lt_min hu₁ (lt_min hu₂ hu₃)
  set ε : ℝ := u_min / (2 * D)
  have hε_pos : 0 < ε := by positivity
  let c : ℝ → ℝ := fun r ↦ if r = r₁ then d₁ else if r = r₂ then d₂ else if r = r₃ then d₃ else 0
  have hc₁ : c r₁ = d₁ := by simp [c]
  have hc₂ : c r₂ = d₂ := by simp [c, h12.symm]
  have hc₃ : c r₃ = d₃ := by simp [c, h13.symm, h23.symm]
  have hc_abs : ∀ r, |c r| ≤ D := fun r ↦ by
    simp only [c]
    split_ifs
    · linarith [abs_nonneg d₂, abs_nonneg d₃]
    · linarith [abs_nonneg d₁, abs_nonneg d₃]
    · linarith [abs_nonneg d₁, abs_nonneg d₂]
    · simpa using hD_pos.le
  have hsub3 : ({r₁, r₂, r₃} : Finset ℝ) ⊆ A := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have hc_sum : ∑ r ∈ A, c r = 0 := by
    rw [← Finset.sum_subset hsub3]
    · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, hc₁, hc₂, hc₃]
      ring
    · intro r _ hr_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr_not
      simp [c, hr_not.1, hr_not.2.1, hr_not.2.2]
  have hc_sq : ∑ r ∈ A, c r * r ^ 2 = 0 := by
    rw [← Finset.sum_subset hsub3]
    · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, hc₁, hc₂, hc₃]
      ring
    · intro r _ hr_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr_not
      simp [c, hr_not.1, hr_not.2.1, hr_not.2.2]
  let h : Ω → ℝ := symLift Ω c
  have hh_sym : ∀ s : Ω, h ⟨-s.1, hΩ s.1 s.2⟩ = h s := symLift_sym hΩ c
  have hh_sum : ∑ s : Ω, h s = 0 := by
    have h1 := sum_sym_mul_eq_sum_image_abs hΩ hh_sym (fun _ ↦ (1 : ℝ))
    simp only [mul_one, add_self_div_two] at h1
    rw [h1]
    have h2 : ∑ r ∈ A, pairWeight Ω h r = ∑ r ∈ A, c r :=
      Finset.sum_congr rfl fun r hr ↦ pairWeight_symLift hΩ c hr
    rw [h2, hc_sum]
  have hh_var : ∑ s : Ω, h s * s.1 ^ 2 = 0 := by
    have h1 := sum_sym_mul_eq_sum_image_abs hΩ hh_sym (fun x ↦ x ^ 2)
    have h1' : ∑ r ∈ A, pairWeight Ω h r * ((r ^ 2 + (-r) ^ 2) / 2) =
        ∑ r ∈ A, pairWeight Ω h r * r ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h1, h1']
    have h2 : ∑ r ∈ A, pairWeight Ω h r * r ^ 2 = ∑ r ∈ A, c r * r ^ 2 :=
      Finset.sum_congr rfl fun r hr ↦ by rw [pairWeight_symLift hΩ c hr]
    rw [h2, hc_sq]
  have h_bound_of_eq : ∀ r ∈ A_pos, u_min ≤ pairWeight Ω w r →
      ∀ s : Ω, |s.1| = r → ε * |h s| ≤ w s := by
    intro r _ hle_u s hsr
    have hpw : pairWeight Ω w |s.1| = pairWeight Ω w r := by rw [hsr]
    have hle_us : u_min ≤ pairWeight Ω w |s.1| := hpw ▸ hle_u
    have hcr : |c r| ≤ D := hc_abs r
    have heps : ε * |c r| ≤ pairWeight Ω w |s.1| := by
      calc ε * |c r| ≤ (u_min / (2 * D)) * D := mul_le_mul_of_nonneg_left hcr hε_pos.le
        _ = u_min / 2 := by field_simp
        _ ≤ u_min := half_le_self hu_pos.le
        _ ≤ pairWeight Ω w |s.1| := hle_us
    rw [pairWeight_abs_eq hΩ h_sym s] at heps
    by_cases hs0 : s.1 = 0
    · have hr0 : r = 0 := by rw [← hsr, hs0, abs_zero]
      have hhs : |h s| = |c r| := by simp [h, symLift, hs0, hr0]
      rw [ite_eq_left hs0] at heps
      rwa [hhs]
    · have hhs : |h s| = |c r| / 2 := by
        simp [h, symLift, hs0, hsr, abs_div]
      rw [ite_eq_right hs0] at heps
      rw [hhs]
      linarith
  have h_bound : ∀ s : Ω, ε * |h s| ≤ w s := fun s ↦ by
    by_cases hs1 : |s.1| = r₁
    · exact h_bound_of_eq r₁ hr₁ (min_le_left _ _) s hs1
    · by_cases hs2 : |s.1| = r₂
      · exact h_bound_of_eq r₂ hr₂ ((min_le_right _ _).trans (min_le_left _ _)) s hs2
      · by_cases hs3 : |s.1| = r₃
        · exact h_bound_of_eq r₃ hr₃ ((min_le_right _ _).trans (min_le_right _ _)) s hs3
        · have hhs : h s = 0 := by
            by_cases hs0 : s.1 = 0
            · have hr10 : r₁ ≠ 0 := fun h0 ↦ hs1 (by rw [hs0, abs_zero, h0])
              have hr20 : r₂ ≠ 0 := fun h0 ↦ hs2 (by rw [hs0, abs_zero, h0])
              have hr30 : r₃ ≠ 0 := fun h0 ↦ hs3 (by rw [hs0, abs_zero, h0])
              simp [h, symLift, hs0, c, hr10.symm, hr20.symm, hr30.symm]
            · simp [h, symLift, hs0, c, hs1, hs2, hs3]
          rw [hhs, abs_zero, mul_zero]
          exact hw_mem.1 s
  let w_plus : Ω → ℝ := w + ε • h
  let w_minus : Ω → ℝ := w - ε • h
  have hw_plus_mem : w_plus ∈ symmetricMomentSet Ω V := by
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, ?_, ?_⟩
    · have hb : -(ε * |h s|) ≤ ε * h s :=
        neg_le_of_abs_le (le_of_eq (by rw [abs_mul, abs_of_pos hε_pos]))
      have hle : ε * |h s| ≤ w s := h_bound s
      simp only [w_plus, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp only [w_plus, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [dite_eq_left (hΩ s.1 s.2), h_sym s, hh_sym s]
    · simp only [w_plus, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw_mem.2.2.1, hh_sum, mul_zero, add_zero]
    · simp only [w_plus, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, hw_mem.2.2.2, hh_var, mul_zero, add_zero]
  have hw_minus_mem : w_minus ∈ symmetricMomentSet Ω V := by
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, ?_, ?_⟩
    · have hb : ε * h s ≤ ε * |h s| :=
        le_of_abs_le (le_of_eq (by rw [abs_mul, abs_of_pos hε_pos]))
      have hle : ε * |h s| ≤ w s := h_bound s
      simp only [w_minus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp only [w_minus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [dite_eq_left (hΩ s.1 s.2), h_sym s, hh_sym s]
    · simp only [w_minus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hw_mem.2.2.1, hh_sum, mul_zero, sub_zero]
    · simp only [w_minus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hw_mem.2.2.2, hh_var, mul_zero, sub_zero]
  have hw_seg : w ∈ openSegment ℝ w_plus w_minus := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext s
    simp only [w_plus, w_minus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hwp_eq : w_plus = w := hw.2 hw_plus_mem hw_minus_mem hw_seg
  have hh_zero : ∀ s : Ω, h s = 0 := fun s ↦ by
    have hs : w s + ε * h s = w s := congrFun hwp_eq s
    have hmul : ε * h s = 0 := by linarith
    exact (mul_eq_zero.1 hmul).resolve_left hε_pos.ne'
  have hc_zero : ∀ r ∈ A, c r = 0 := fun r hr ↦ by
    obtain ⟨hr0, hrΩ⟩ := mem_of_mem_image_abs hΩ hr
    have hs : symLift Ω c ⟨r, hrΩ⟩ = 0 := hh_zero ⟨r, hrΩ⟩
    dsimp [symLift] at hs
    split_ifs at hs with h0
    · rwa [h0]
    · rw [abs_of_nonneg hr0] at hs
      linarith
  rcases hd_ne with h1 | h2 | h3
  · exact h1 (hc₁ ▸ hc_zero r₁ hr₁A)
  · exact h2 (hc₂ ▸ hc_zero r₂ hr₂A)
  · exact h3 (hc₃ ▸ hc_zero r₃ hr₃A)

/-- Any extreme point `w` of `symmetricMomentSet Ω V` is supported on `{±a, ±b}` for some
`0 ≤ a ≤ b` and `p ∈ [0, 1]` with `p * a ^ 2 + (1 - p) * b ^ 2 = V ^ 2`, and its exponential
moments match `fourPointNum a b p β` and `fourPointDenom a b p β` for every `β : ℝ`. -/
theorem symmetricMomentSet_extreme_at_most_two_abs
    {Ω : Finset ℝ} (hΩ : ∀ x ∈ Ω, -x ∈ Ω) {V : ℝ}
    {w : Ω → ℝ} (hw : w ∈ (symmetricMomentSet Ω V).extremePoints ℝ) :
    ∃ a b p : ℝ, 0 ≤ a ∧ a ≤ b ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧
      p * a ^ 2 + (1 - p) * b ^ 2 = V ^ 2 ∧
      (∀ s : Ω, w s ≠ 0 → s.1 = a ∨ s.1 = -a ∨ s.1 = b ∨ s.1 = -b) ∧
      (∀ β : ℝ, ∑ s : Ω, w s * s.1 * Real.exp (β * s.1) = fourPointNum a b p β) ∧
      (∀ β : ℝ, ∑ s : Ω, w s * Real.exp (β * s.1) = fourPointDenom a b p β) := by
  classical
  have hw_mem := hw.1
  have h_sym : ∀ s : Ω, w ⟨-s.1, hΩ s.1 s.2⟩ = w s := fun s ↦ by
    have hs := hw_mem.2.1 s
    rwa [dite_eq_left (hΩ s.1 s.2)] at hs
  set A := Ω.image abs
  set A_pos := A.filter fun r ↦ 0 < pairWeight Ω w r
  have hcard_le : A_pos.card ≤ 2 := card_pos_pairWeight_le_two hΩ hw
  have hsum_gen : ∀ ψ : ℝ → ℝ,
      ∑ s : Ω, w s * ψ s.1 =
        ∑ r ∈ A_pos, pairWeight Ω w r * ((ψ r + ψ (-r)) / 2) := fun ψ ↦ by
    rw [sum_sym_mul_eq_sum_image_abs hΩ h_sym ψ]
    refine (Finset.sum_filter_of_ne fun r hr hne ↦ ?_).symm
    have hnn : 0 ≤ pairWeight Ω w r := pairWeight_nonneg Ω hw_mem.1 r
    have hpos : 0 < pairWeight Ω w r := lt_of_le_of_ne hnn fun h0 ↦ hne (by simp [← h0])
    exact hpos
  have hsum_one : ∑ r ∈ A_pos, pairWeight Ω w r = 1 := by
    have h := hsum_gen (fun _ ↦ (1 : ℝ))
    simp only [mul_one, add_self_div_two] at h
    rw [← h, hw_mem.2.2.1]
  have hsum_sq : ∑ r ∈ A_pos, pairWeight Ω w r * r ^ 2 = V ^ 2 := by
    have h := hsum_gen (fun x ↦ x ^ 2)
    have h' : ∑ r ∈ A_pos, pairWeight Ω w r * ((r ^ 2 + (-r) ^ 2) / 2) =
        ∑ r ∈ A_pos, pairWeight Ω w r * r ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [← h', ← h, hw_mem.2.2.2]
  have hsum_num : ∀ β : ℝ,
      ∑ s : Ω, w s * s.1 * Real.exp (β * s.1) =
        ∑ r ∈ A_pos, pairWeight Ω w r * (r * Real.sinh (β * r)) := fun β ↦ by
    have h := hsum_gen (fun x ↦ x * Real.exp (β * x))
    have h' : ∑ r ∈ A_pos, pairWeight Ω w r *
        ((r * Real.exp (β * r) + (-r) * Real.exp (β * (-r))) / 2) =
        ∑ r ∈ A_pos, pairWeight Ω w r * (r * Real.sinh (β * r)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Real.sinh_eq]
      ring_nf
    rw [← h', ← h]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hsum_denom : ∀ β : ℝ,
      ∑ s : Ω, w s * Real.exp (β * s.1) =
        ∑ r ∈ A_pos, pairWeight Ω w r * Real.cosh (β * r) := fun β ↦ by
    have h := hsum_gen (fun x ↦ Real.exp (β * x))
    have h' : ∑ r ∈ A_pos, pairWeight Ω w r *
        ((Real.exp (β * r) + Real.exp (β * (-r))) / 2) =
        ∑ r ∈ A_pos, pairWeight Ω w r * Real.cosh (β * r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Real.cosh_eq]
      ring_nf
    rw [← h', ← h]
  have hsupp_abs : ∀ s : Ω, w s ≠ 0 → |s.1| ∈ A_pos := fun s hs ↦ by
    have hpos : 0 < w s := lt_of_le_of_ne (hw_mem.1 s) (Ne.symm hs)
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem abs s.2,
      by simpa using (pairWeight_pos_iff hΩ h_sym).2 hpos⟩
  interval_cases hcard : A_pos.card
  · rw [Finset.card_eq_zero.1 hcard, Finset.sum_empty] at hsum_one
    norm_num at hsum_one
  · obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.1 hcard
    have hr₁_mem : r₁ ∈ A := (Finset.mem_filter.1 (hr₁ ▸ Finset.mem_singleton_self r₁)).1
    have hr₁0 : 0 ≤ r₁ := (mem_of_mem_image_abs hΩ hr₁_mem).1
    rw [hr₁, Finset.sum_singleton] at hsum_one hsum_sq
    refine ⟨r₁, r₁, 1, hr₁0, le_rfl, ⟨zero_le_one, le_rfl⟩, ?_, fun s hs ↦ ?_, fun β ↦ ?_,
      fun β ↦ ?_⟩
    · rw [one_mul, sub_self, zero_mul, add_zero, ← one_mul (r₁ ^ 2), ← hsum_one, hsum_sq]
    · have habs : |s.1| = r₁ := by
        have := hsupp_abs s hs
        rwa [hr₁, Finset.mem_singleton] at this
      rcases (abs_eq hr₁0).1 habs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [hsum_num β, hr₁, Finset.sum_singleton, hsum_one, fourPointNum_def]
      ring
    · rw [hsum_denom β, hr₁, Finset.sum_singleton, hsum_one, fourPointDenom_def]
      ring
  · obtain ⟨r₁, r₂, hne, hr₁₂⟩ := Finset.card_eq_two.1 hcard
    have h_pair : ∀ u v : ℝ, u < v → A_pos = {u, v} →
        ∃ a b p : ℝ, 0 ≤ a ∧ a ≤ b ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧
          p * a ^ 2 + (1 - p) * b ^ 2 = V ^ 2 ∧
          (∀ s : Ω, w s ≠ 0 → s.1 = a ∨ s.1 = -a ∨ s.1 = b ∨ s.1 = -b) ∧
          (∀ β : ℝ, ∑ s : Ω, w s * s.1 * Real.exp (β * s.1) = fourPointNum a b p β) ∧
          (∀ β : ℝ, ∑ s : Ω, w s * Real.exp (β * s.1) = fourPointDenom a b p β) := by
      intro u v huv hAuv
      have hu_mem : u ∈ A := (Finset.mem_filter.1 (hAuv ▸ Finset.mem_insert_self u {v})).1
      have hu0 : 0 ≤ u := (mem_of_mem_image_abs hΩ hu_mem).1
      rw [hAuv, Finset.sum_pair huv.ne] at hsum_one hsum_sq
      have hp0 : 0 ≤ pairWeight Ω w u := pairWeight_nonneg Ω hw_mem.1 u
      have hq0 : 0 ≤ pairWeight Ω w v := pairWeight_nonneg Ω hw_mem.1 v
      have hq_eq : pairWeight Ω w v = 1 - pairWeight Ω w u := by linarith
      refine ⟨u, v, pairWeight Ω w u, hu0, huv.le, ⟨hp0, by linarith⟩, ?_, fun s hs ↦ ?_,
        fun β ↦ ?_, fun β ↦ ?_⟩
      · rw [← hq_eq, hsum_sq]
      · have habs : |s.1| = u ∨ |s.1| = v := by
          have := hsupp_abs s hs
          simpa [hAuv] using this
        rcases habs with h | h
        · rcases (abs_eq hu0).1 h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · have hv0 : 0 ≤ v := le_trans hu0 huv.le
          rcases (abs_eq hv0).1 h with h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h'))
      · rw [hsum_num β, hAuv, Finset.sum_pair huv.ne, hq_eq, fourPointNum_def]
        ring
      · rw [hsum_denom β, hAuv, Finset.sum_pair huv.ne, hq_eq, fourPointDenom_def]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h_pair r₁ r₂ hlt hr₁₂
    · exact h_pair r₂ r₁ hgt (by rw [hr₁₂, Finset.pair_comm])

/-! ### Sharp `V * tanh(β V)` Bound for Four-Point Symmetric Laws -/

private lemma strictConvexOn_tiltKernel {β V : ℝ} (hβ : 0 < β) (hV : 0 ≤ V) (hβV : β * V ≤ 2) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun t ↦ Real.sqrt t * Real.sinh (β * Real.sqrt t) -
        (V * Real.tanh (β * V)) * Real.cosh (β * Real.sqrt t)) := by
  set c : ℝ := V * Real.tanh (β * V)
  set C : ℝ := β * c
  have hC_lt : C < 2 := by
    have hu0 : 0 ≤ β * V := mul_nonneg hβ.le hV
    have hC_eq : C = (β * V) * Real.tanh (β * V) := by ring
    rw [hC_eq]
    rcases eq_or_lt_of_le hu0 with hu | hu
    · rw [← hu, zero_mul]
      norm_num
    · calc (β * V) * Real.tanh (β * V) < (β * V) * 1 :=
          mul_lt_mul_of_pos_left (Real.tanh_lt_one (β * V)) hu
        _ = β * V := mul_one _
        _ ≤ 2 := hβV
  have hmul_deriv : ∀ r a : ℝ, HasDerivAt (fun y ↦ r * y) r a := fun r a ↦ by
    simpa using (hasDerivAt_id a).const_mul r
  have hsinh_deriv : ∀ a : ℝ, HasDerivAt (fun y ↦ Real.sinh (β * y)) (Real.cosh (β * a) * β) a :=
    fun a ↦ (Real.hasDerivAt_sinh (β * a)).comp a (hmul_deriv β a)
  have hcosh_deriv : ∀ a : ℝ, HasDerivAt (fun y ↦ Real.cosh (β * y)) (Real.sinh (β * a) * β) a :=
    fun a ↦ (Real.hasDerivAt_cosh (β * a)).comp a (hmul_deriv β a)
  let k : ℝ → ℝ := fun x ↦ x * Real.sinh (β * x) - c * Real.cosh (β * x)
  let k' : ℝ → ℝ := fun x ↦ (1 - C) * Real.sinh (β * x) + β * x * Real.cosh (β * x)
  let k'' : ℝ → ℝ := fun x ↦ β * (2 - C) * Real.cosh (β * x) + β ^ 2 * x * Real.sinh (β * x)
  let k''' : ℝ → ℝ := fun x ↦
    β ^ 2 * (3 - C) * Real.sinh (β * x) + β ^ 3 * x * Real.cosh (β * x)
  have hk_deriv : ∀ x, HasDerivAt k (k' x) x := fun x ↦ by
    have h1 := (hasDerivAt_id x).mul (hsinh_deriv x)
    have h2 := (hcosh_deriv x).const_mul c
    refine (h1.sub h2).congr_deriv ?_
    dsimp [k', C]
    ring
  have hk'_deriv : ∀ x, HasDerivAt k' (k'' x) x := fun x ↦ by
    have h1 := (hsinh_deriv x).const_mul (1 - C)
    have h2 := (hmul_deriv β x).mul (hcosh_deriv x)
    refine (h1.add h2).congr_deriv ?_
    dsimp [k'']
    ring
  have hk''_deriv : ∀ x, HasDerivAt k'' (k''' x) x := fun x ↦ by
    have h1 := (hcosh_deriv x).const_mul (β * (2 - C))
    have h2 := (hmul_deriv (β ^ 2) x).mul (hsinh_deriv x)
    refine (h1.add h2).congr_deriv ?_
    dsimp [k''']
    ring
  let h : ℝ → ℝ := fun x ↦ x * k'' x - k' x
  have hh0 : h 0 = 0 := by simp [h, k', k'']
  have hh_deriv : ∀ x, HasDerivAt h (x * k''' x) x := fun x ↦ by
    have h1 := (hasDerivAt_id x).mul (hk''_deriv x)
    refine (h1.sub (hk'_deriv x)).congr_deriv ?_
    dsimp
    ring
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hh_deriv x).continuousAt).continuousOn
  have hh_mono : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hh_cont fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hh_deriv x).deriv]
    have hs : 0 < Real.sinh (β * x) := Real.sinh_pos_iff.mpr (mul_pos hβ hx)
    have hc_pos : 0 < Real.cosh (β * x) := Real.cosh_pos (β * x)
    have hk3_pos : 0 < k''' x := by
      have t1 : 0 < β ^ 2 * (3 - C) * Real.sinh (β * x) :=
        mul_pos (mul_pos (sq_pos_of_pos hβ) (by linarith)) hs
      have t2 : 0 < β ^ 3 * x * Real.cosh (β * x) :=
        mul_pos (mul_pos (pow_pos hβ 3) hx) hc_pos
      exact add_pos t1 t2
    exact mul_pos hx hk3_pos
  have hh_pos : ∀ x : ℝ, 0 < x → 0 < h x := fun x hx ↦ by
    rw [← hh0]
    exact hh_mono (Set.mem_Ici.mpr le_rfl) (le_of_lt hx) hx
  let φ : ℝ → ℝ := fun t ↦ k (Real.sqrt t)
  let φ' : ℝ → ℝ := fun t ↦ k' (Real.sqrt t) / (2 * Real.sqrt t)
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
    have hk_cont : Continuous k := continuous_iff_continuousAt.mpr fun x ↦ (hk_deriv x).continuousAt
    exact hk_cont.continuousOn.comp Real.continuous_sqrt.continuousOn fun _ _ ↦ Set.mem_univ _
  have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hd := (hk_deriv (Real.sqrt t)).comp t (Real.hasDerivAt_sqrt ht.ne')
    refine hd.congr_deriv ?_
    dsimp [φ']
    ring
  have hφ'_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt φ' (h (Real.sqrt t) / (4 * (Real.sqrt t) ^ 3)) t := fun t ht ↦ by
    have hx : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hnum : HasDerivAt (fun s ↦ k' (Real.sqrt s))
        (k'' (Real.sqrt t) * (1 / (2 * Real.sqrt t))) t :=
      (hk'_deriv (Real.sqrt t)).comp t (Real.hasDerivAt_sqrt ht.ne')
    have hden : HasDerivAt (fun s ↦ 2 * Real.sqrt s)
        (2 * (1 / (2 * Real.sqrt t))) t :=
      (Real.hasDerivAt_sqrt ht.ne').const_mul 2
    have hdiv := hnum.div hden (by positivity)
    refine hdiv.congr_deriv ?_
    dsimp [h]
    have hxne : Real.sqrt t ≠ 0 := hx.ne'
    field_simp
    ring
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) hφ_cont fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have hx : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have heq : deriv φ =ᶠ[nhds t] φ' :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ (hφ_deriv s hs).deriv
  change 0 < deriv (deriv φ) t
  rw [heq.deriv_eq, (hφ'_deriv t ht).deriv]
  exact div_pos (hh_pos (Real.sqrt t) hx) (by positivity)

private lemma tiltKernel_self_eq_zero (V β : ℝ) :
    V * Real.sinh (β * V) - (V * Real.tanh (β * V)) * Real.cosh (β * V) = 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh (β * V) ≠ 0 := (Real.cosh_pos (β * V)).ne'
  rw [mul_assoc, div_mul_cancel₀ _ hcosh, sub_self]

/-- Cleared-denominator `V * tanh(β V)` bound for four-point symmetric laws on `{±a, ±b}`:
if `0 ≤ β`, `0 ≤ V`, `β * V ≤ 2`, `0 ≤ a ≤ b`, `0 ≤ p ≤ 1`, and
`p * a ^ 2 + (1 - p) * b ^ 2 = V ^ 2`, then
`V * Real.tanh (β * V) * fourPointDenom a b p β ≤ fourPointNum a b p β`. -/
theorem minimiser_is_two_point_cleared
    {a b p V β : ℝ} (hβ : 0 ≤ β) (hV : 0 ≤ V) (hβV : β * V ≤ 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hvar : p * a ^ 2 + (1 - p) * b ^ 2 = V ^ 2) :
    V * Real.tanh (β * V) * fourPointDenom a b p β ≤ fourPointNum a b p β := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp [fourPointNum_def, fourPointDenom_def]
  · have hb : 0 ≤ b := le_trans ha hab
    have hstrict := strictConvexOn_tiltKernel hβ_pos hV hβV
    have hconv := hstrict.convexOn.2 (sq_nonneg a) (sq_nonneg b) hp0
      (sub_nonneg.mpr hp1) (add_sub_cancel p 1)
    simp only [smul_eq_mul, hvar, Real.sqrt_sq hV, Real.sqrt_sq ha, Real.sqrt_sq hb,
      tiltKernel_self_eq_zero V β] at hconv
    have hdiff : fourPointNum a b p β - V * Real.tanh (β * V) * fourPointDenom a b p β =
        p * (a * Real.sinh (β * a) - V * Real.tanh (β * V) * Real.cosh (β * a)) +
        (1 - p) * (b * Real.sinh (β * b) - V * Real.tanh (β * V) * Real.cosh (β * b)) := by
      simp only [fourPointNum_def, fourPointDenom_def]
      ring
    linarith

/-- Sharp `V * tanh(β V)` lower bound for four-point symmetric laws on `{±a, ±b}`:
if `0 ≤ β`, `0 ≤ V`, `β * V ≤ 2`, `0 ≤ a ≤ b`, `0 ≤ p ≤ 1`, and
`p * a ^ 2 + (1 - p) * b ^ 2 = V ^ 2`, then
`V * Real.tanh (β * V) ≤ fourPointNum a b p β / fourPointDenom a b p β`. -/
theorem minimiser_is_two_point
    {a b p V β : ℝ} (hβ : 0 ≤ β) (hV : 0 ≤ V) (hβV : β * V ≤ 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hvar : p * a ^ 2 + (1 - p) * b ^ 2 = V ^ 2) :
    V * Real.tanh (β * V) ≤ fourPointNum a b p β / fourPointDenom a b p β :=
  (le_div_iff₀ (fourPointDenom_pos hp0 hp1)).2
    (minimiser_is_two_point_cleared hβ hV hβV ha hab hp0 hp1 hvar)

/-- When `a = V` and `b = V`, the four-point ratio equals `V * Real.tanh (β * V)`. -/
theorem fourPointRatio_eq_of_eq {a b p V β : ℝ} (haV : a = V) (hbV : b = V) :
    fourPointNum a b p β / fourPointDenom a b p β = V * Real.tanh (β * V) := by
  rw [haV, hbV]
  have hnum : fourPointNum V V p β = V * Real.sinh (β * V) := by
    simp only [fourPointNum_def]
    ring
  have hden : fourPointDenom V V p β = Real.cosh (β * V) := by
    simp only [fourPointDenom_def]
    ring
  rw [hnum, hden, mul_div_assoc, Real.tanh_eq_sinh_div_cosh]

/-- Equality characterization for `minimiser_is_two_point` when `0 < β`, `0 < V`, and `a < b`:
equality holds if and only if `p = 0 ∨ p = 1`. -/
theorem minimiser_is_two_point_eq_iff_of_lt
    {a b p V β : ℝ} (hβ : 0 < β) (hV : 0 < V) (hβV : β * V ≤ 2)
    (ha : 0 ≤ a) (hab : a < b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hvar : p * a ^ 2 + (1 - p) * b ^ 2 = V ^ 2) :
    fourPointNum a b p β / fourPointDenom a b p β = V * Real.tanh (β * V) ↔ p = 0 ∨ p = 1 := by
  have hb : 0 ≤ b := le_trans ha hab.le
  constructor
  · intro heq
    have hden_ne : fourPointDenom a b p β ≠ 0 := (fourPointDenom_pos hp0 hp1).ne'
    have hmul : fourPointNum a b p β = V * Real.tanh (β * V) * fourPointDenom a b p β :=
      (div_eq_iff hden_ne).1 heq
    have hcomb_zero :
        p * (a * Real.sinh (β * a) - V * Real.tanh (β * V) * Real.cosh (β * a)) +
        (1 - p) * (b * Real.sinh (β * b) - V * Real.tanh (β * V) * Real.cosh (β * b)) = 0 := by
      have hdiff : fourPointNum a b p β - V * Real.tanh (β * V) * fourPointDenom a b p β =
          p * (a * Real.sinh (β * a) - V * Real.tanh (β * V) * Real.cosh (β * a)) +
          (1 - p) * (b * Real.sinh (β * b) - V * Real.tanh (β * V) * Real.cosh (β * b)) := by
        simp only [fourPointNum_def, fourPointDenom_def]
        ring
      linarith
    by_contra! hp_ne
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_ne.1)
    have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_ne.2)
    have hsq_ne : a ^ 2 ≠ b ^ 2 := (sq_lt_sq' (by linarith) hab).ne
    have hstrict := (strictConvexOn_tiltKernel hβ hV.le hβV).2 (sq_nonneg a) (sq_nonneg b)
      hsq_ne hp_pos h1p_pos (add_sub_cancel p 1)
    simp only [smul_eq_mul, hvar, Real.sqrt_sq hV.le, Real.sqrt_sq ha, Real.sqrt_sq hb,
      tiltKernel_self_eq_zero V β] at hstrict
    linarith
  · rintro (rfl | rfl)
    · have hbV : b = V := by
        have hsq : b ^ 2 = V ^ 2 := by linarith
        exact (sq_eq_sq₀ hb hV.le).1 hsq
      rw [hbV]
      have hnum : fourPointNum a V 0 β = V * Real.sinh (β * V) := by
        simp [fourPointNum_def]
      have hden : fourPointDenom a V 0 β = Real.cosh (β * V) := by
        simp [fourPointDenom_def]
      rw [hnum, hden, mul_div_assoc, Real.tanh_eq_sinh_div_cosh]
    · have haV : a = V := by
        have hsq : a ^ 2 = V ^ 2 := by linarith
        exact (sq_eq_sq₀ ha hV.le).1 hsq
      rw [haV]
      have hnum : fourPointNum V b 1 β = V * Real.sinh (β * V) := by
        simp [fourPointNum_def]
      have hden : fourPointDenom V b 1 β = Real.cosh (β * V) := by
        simp [fourPointDenom_def]
      rw [hnum, hden, mul_div_assoc, Real.tanh_eq_sinh_div_cosh]

/-- Complete equality characterization for `minimiser_is_two_point` when `0 < β` and `0 < V`:
equality holds if and only if `(a = V ∧ b = V) ∨ p = 0 ∨ p = 1`. -/
theorem minimiser_is_two_point_eq_iff
    {a b p V β : ℝ} (hβ : 0 < β) (hV : 0 < V) (hβV : β * V ≤ 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hvar : p * a ^ 2 + (1 - p) * b ^ 2 = V ^ 2) :
    fourPointNum a b p β / fourPointDenom a b p β = V * Real.tanh (β * V) ↔
      (a = V ∧ b = V) ∨ p = 0 ∨ p = 1 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have haV : a = V := by
      have hsq : a ^ 2 = V ^ 2 := by linear_combination hvar
      exact (sq_eq_sq₀ ha hV.le).1 hsq
    rw [fourPointRatio_eq_of_eq haV haV]
    simp [haV]
  · rw [minimiser_is_two_point_eq_iff_of_lt hβ hV hβV ha hlt hp0 hp1 hvar]
    constructor
    · exact Or.inr
    · rintro (⟨rfl, rfl⟩ | h)
      · exact False.elim (lt_irrefl _ hlt)
      · exact h

/-! ### Two-Block Exponentially Tilted Measure and Covariance Lower Bound -/

/-- Two-block exponentially tilted probability measure proportional to
`exp(β y z) θ(dy) θ(dz)`. -/
noncomputable def twoBlockTiltMeasure (θ : Measure ℝ) (β : ℝ) : Measure (ℝ × ℝ) :=
  (((θ.prod θ).withDensity fun p ↦ ENNReal.ofReal (Real.exp (β * (p.1 * p.2)))) Set.univ)⁻¹ •
    ((θ.prod θ).withDensity fun p ↦ ENNReal.ofReal (Real.exp (β * (p.1 * p.2))))

@[simp]
theorem twoBlockTiltMeasure_def (θ : Measure ℝ) (β : ℝ) :
    twoBlockTiltMeasure θ β =
      (((θ.prod θ).withDensity fun p ↦ ENNReal.ofReal (Real.exp (β * (p.1 * p.2)))) Set.univ)⁻¹ •
        ((θ.prod θ).withDensity fun p ↦ ENNReal.ofReal (Real.exp (β * (p.1 * p.2)))) :=
  rfl

/-- For any negation-invariant measure `θ` on `ℝ`, `variance id θ = ∫ y, y ^ 2 ∂θ`. -/
theorem variance_id_eq_secondMoment (θ : Measure ℝ) [θ.IsNegInvariant] :
    ProbabilityTheory.variance id θ = ∫ y, y ^ 2 ∂θ := by
  apply ProbabilityTheory.variance_of_integral_eq_zero aemeasurable_id
  exact MeasureTheory.integral_eq_zero_of_odd fun _ ↦ rfl

private lemma prod_compl_finset_product_eq_zero {θ : Measure ℝ} [IsProbabilityMeasure θ]
    {Ω : Finset ℝ} (hsupp : θ (Ω : Set ℝ)ᶜ = 0) :
    (θ.prod θ) ((Ω ×ˢ Ω : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))ᶜ = 0 := by
  have hsub : ((Ω ×ˢ Ω : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))ᶜ ⊆
      ((Ω : Set ℝ)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Ω : Set ℝ)ᶜ) := by
    rintro ⟨y, z⟩ hyz
    simp only [Finset.coe_product, Set.mem_compl_iff, Set.mem_prod, not_and] at hyz
    simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true, true_and]
    tauto
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, hsupp, zero_mul]
  · rw [Measure.prod_prod, hsupp, mul_zero]

private lemma integrable_of_prod_finset_support {θ : Measure ℝ} [IsProbabilityMeasure θ]
    {Ω : Finset ℝ} (hsupp : θ (Ω : Set ℝ)ᶜ = 0) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Integrable f (θ.prod θ) := by
  refine Integrable.of_bound hf.aestronglyMeasurable (∑ q ∈ Ω ×ˢ Ω, ‖f q‖) ?_
  filter_upwards [ae_iff.mpr (prod_compl_finset_product_eq_zero hsupp)] with p hp
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (by simpa using hp)

private lemma integral_eq_sum_finset {μ : Measure ℝ} [IsFiniteMeasure μ]
    {Ω : Finset ℝ} (hsupp : μ (Ω : Set ℝ)ᶜ = 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂μ = ∑ s : Ω, (μ {s.1}).toReal * f s.1 := by
  have h_compl : ∫ x in (Ω : Set ℝ)ᶜ, f x ∂μ = 0 := setIntegral_measure_zero f hsupp
  have h_biUnion : (Ω : Set ℝ) = ⋃ x ∈ Ω, ({x} : Set ℝ) := by ext x; simp
  have h_int_on : IntegrableOn f (Ω : Set ℝ) μ := by
    rw [h_biUnion]
    exact (integrableOn_finite_biUnion Ω.finite_toSet).2 fun x _ ↦ integrableOn_singleton
  have h_int_compl : IntegrableOn f (Ω : Set ℝ)ᶜ μ := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hsupp]
    exact integrable_zero_measure
  have h_univ : ∫ x, f x ∂μ = ∫ x in (Ω : Set ℝ), f x ∂μ := by
    rw [← setIntegral_univ, ← Set.union_compl_self (Ω : Set ℝ),
      setIntegral_union disjoint_compl_right (Ω.measurableSet.compl) h_int_on h_int_compl,
      h_compl, add_zero]
  rw [h_univ, h_biUnion, integral_biUnion_finset Ω (fun x _ ↦ measurableSet_singleton x)
    (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ integrableOn_singleton)]
  have h_sum : ∑ x ∈ Ω, ∫ y in ({x} : Set ℝ), f y ∂μ = ∑ x ∈ Ω, (μ {x}).toReal * f x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_singleton, smul_eq_mul, Measure.real_def]
  rw [h_sum, ← Finset.sum_coe_sort Ω fun x ↦ (μ {x}).toReal * f x]

/-- For a probability measure `θ` supported on a finite set `Ω : Finset ℝ`,
`twoBlockTiltMeasure θ β` is a probability measure. -/
theorem isProbabilityMeasure_twoBlockTiltMeasure
    {θ : Measure ℝ} [IsProbabilityMeasure θ] {Ω : Finset ℝ} (hsupp : θ (Ω : Set ℝ)ᶜ = 0)
    (β : ℝ) : IsProbabilityMeasure (twoBlockTiltMeasure θ β) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.exp (β * (p.1 * p.2))
  have hg_int : Integrable g (θ.prod θ) := integrable_of_prod_finset_support hsupp (by fun_prop)
  have hg_nn : 0 ≤ᵐ[θ.prod θ] g := ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  set μ₀ := (θ.prod θ).withDensity fun p ↦ ENNReal.ofReal (g p)
  have huniv : μ₀ Set.univ = ENNReal.ofReal (∫ p, g p ∂(θ.prod θ)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hg_int hg_nn).symm
  have hZ_pos : 0 < ∫ p, g p ∂(θ.prod θ) := by
    rw [integral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
    have hsupp_g : Function.support g = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
    rw [hsupp_g, measure_univ]
    exact zero_lt_one
  refine ⟨?_⟩
  rw [twoBlockTiltMeasure_def]
  change (μ₀ Set.univ)⁻¹ • μ₀ Set.univ = 1
  rw [huniv, smul_eq_mul, ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.mpr hZ_pos).ne'
  · exact ENNReal.ofReal_ne_top

/-- Ratio representation for the covariance `∫ p, p.1 * p.2 ∂(twoBlockTiltMeasure θ β)` when
`θ` is a probability measure supported on a finite set `Ω : Finset ℝ`. -/
theorem integral_twoBlockTiltMeasure_eq
    {θ : Measure ℝ} [IsProbabilityMeasure θ] {Ω : Finset ℝ} (hsupp : θ (Ω : Set ℝ)ᶜ = 0)
    (β : ℝ) :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂(twoBlockTiltMeasure θ β) =
      (∫ p : ℝ × ℝ, p.1 * p.2 * Real.exp (β * (p.1 * p.2)) ∂(θ.prod θ)) /
      (∫ p : ℝ × ℝ, Real.exp (β * (p.1 * p.2)) ∂(θ.prod θ)) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.exp (β * (p.1 * p.2))
  have hg_meas : Measurable g := by fun_prop
  have hg_int : Integrable g (θ.prod θ) := integrable_of_prod_finset_support hsupp hg_meas
  have hg_nn : 0 ≤ᵐ[θ.prod θ] g := ae_of_all _ fun p ↦ (Real.exp_pos _).le
  set Z : ℝ := ∫ p, g p ∂(θ.prod θ)
  have hZ_pos : 0 < Z := by
    rw [integral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
    have hsupp_g : Function.support g = Set.univ :=
      Set.eq_univ_of_forall fun p ↦ (Real.exp_pos _).ne'
    rw [hsupp_g, measure_univ]
    exact zero_lt_one
  set μ₀ := (θ.prod θ).withDensity fun p ↦ ENNReal.ofReal (g p)
  have huniv : μ₀ Set.univ = ENNReal.ofReal Z := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hg_int hg_nn).symm
  have hinv : ((μ₀ Set.univ)⁻¹).toReal = Z⁻¹ := by
    rw [huniv, ← ENNReal.ofReal_inv_of_pos hZ_pos, ENNReal.toReal_ofReal (inv_pos.mpr hZ_pos).le]
  have hunnorm_int : ∫ p : ℝ × ℝ, p.1 * p.2 ∂μ₀ =
      ∫ p : ℝ × ℝ, p.1 * p.2 * g p ∂(θ.prod θ) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  rw [twoBlockTiltMeasure_def]
  change ∫ p : ℝ × ℝ, p.1 * p.2 ∂((μ₀ Set.univ)⁻¹ • μ₀) = _
  rw [integral_smul_measure, hinv, smul_eq_mul, hunnorm_int, div_eq_inv_mul]

/-- Lower bound on the tilted covariance `∫ (y, z), y * z ∂(twoBlockTiltMeasure θ β)`:
if `θ` is a symmetric (`θ.IsNegInvariant`) probability measure supported on a finite set `Ω` with
second moment `V = ∫ y, y ^ 2 ∂θ`, and `0 ≤ β` with `β * V ≤ 2`, then
`V * Real.tanh (β * V) ≤ ∫ p : ℝ × ℝ, p.1 * p.2 ∂(twoBlockTiltMeasure θ β)`. -/
theorem ab_tanh_bound
    {θ : Measure ℝ} [IsProbabilityMeasure θ] [θ.IsNegInvariant]
    {Ω : Finset ℝ} (hsupp : θ (Ω : Set ℝ)ᶜ = 0)
    {V β : ℝ} (hV : ∫ y, y ^ 2 ∂θ = V) (hβ : 0 ≤ β) (hβV : β * V ≤ 2) :
    V * Real.tanh (β * V) ≤ ∫ p : ℝ × ℝ, p.1 * p.2 ∂(twoBlockTiltMeasure θ β) := by
  classical
  have hV_nn : 0 ≤ V := by
    rw [← hV]
    exact integral_nonneg fun y ↦ sq_nonneg y
  let Ω_sym : Finset ℝ := Ω ∪ Ω.image Neg.neg
  have hΩ_sym : ∀ x ∈ Ω_sym, -x ∈ Ω_sym := fun x hx ↦ by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg hx)
    · rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
      rw [neg_neg]
      exact Finset.mem_union_left _ hy
  have hsupp_sym : θ (Ω_sym : Set ℝ)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_left))
      hsupp
  let mulMap : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  have hmul_meas : Measurable mulMap := by fun_prop
  let Ω_prod : Finset ℝ := (Ω_sym ×ˢ Ω_sym).image mulMap
  have hΩ_prod : ∀ s ∈ Ω_prod, -s ∈ Ω_prod := fun s hs ↦ by
    rcases Finset.mem_image.1 hs with ⟨⟨y, z⟩, hyz, rfl⟩
    rcases Finset.mem_product.1 hyz with ⟨hy, hz⟩
    refine Finset.mem_image.2 ⟨(-y, z), Finset.mem_product.2 ⟨hΩ_sym y hy, hz⟩, ?_⟩
    simp [mulMap]
  let μ : Measure ℝ := (θ.prod θ).map mulMap
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply hmul_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ_neg : μ.IsNegInvariant := by
    refine ⟨?_⟩
    rw [Measure.neg_def, Measure.map_map measurable_neg hmul_meas]
    have hswap : (θ.prod θ).map (Prod.map Neg.neg id) = θ.prod θ := by
      rw [← Measure.map_prod_map θ θ measurable_neg measurable_id, Measure.map_neg_eq_self,
        Measure.map_id]
    calc Measure.map (Neg.neg ∘ mulMap) (θ.prod θ)
        = Measure.map (mulMap ∘ Prod.map Neg.neg id) (θ.prod θ) := by
          congr 1; ext ⟨y, z⟩; simp [mulMap]
      _ = Measure.map mulMap ((θ.prod θ).map (Prod.map Neg.neg id)) :=
          (Measure.map_map hmul_meas (measurable_neg.prodMap measurable_id)).symm
      _ = Measure.map mulMap (θ.prod θ) := by rw [hswap]
  have hμ_supp : μ (Ω_prod : Set ℝ)ᶜ = 0 := by
    rw [Measure.map_apply hmul_meas (Ω_prod.measurableSet.compl)]
    have hsub : mulMap ⁻¹' (Ω_prod : Set ℝ)ᶜ ⊆
        ((Ω_sym ×ˢ Ω_sym : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))ᶜ := by
      intro p hp
      simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product] at hp ⊢
      intro hmem
      exact hp (Finset.mem_image_of_mem mulMap (Finset.mem_product.2 hmem))
    exact measure_mono_null hsub (prod_compl_finset_product_eq_zero hsupp_sym)
  let w : Ω_prod → ℝ := fun s ↦ (μ {s.1}).toReal
  have hw_mem : w ∈ symmetricMomentSet Ω_prod V := by
    refine ⟨fun _ ↦ ENNReal.toReal_nonneg, fun s ↦ ?_, ?_, ?_⟩
    · rw [dite_eq_left (hΩ_prod s.1 s.2)]
      dsimp [w]
      have hneg_s : μ {-s.1} = μ {s.1} := by
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' {s.1} = {-s.1} := by
          ext x
          rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
        rw [← hpre, ← Measure.map_apply measurable_neg (measurableSet_singleton s.1),
          Measure.map_neg_eq_self]
      rw [hneg_s]
    · have h1 : ∫ _ : ℝ, (1 : ℝ) ∂μ = 1 := by simp
      have h2 := integral_eq_sum_finset hμ_supp (fun _ ↦ (1 : ℝ))
      simp only [mul_one] at h2
      rw [← h2, h1]
    · have h_int_sq : ∫ x : ℝ, x ^ 2 ∂μ = V ^ 2 := by
        rw [integral_map hmul_meas.aemeasurable (by fun_prop)]
        have hmul_sq : (fun p : ℝ × ℝ ↦ (mulMap p) ^ 2) = fun p ↦ p.1 ^ 2 * p.2 ^ 2 := by
          ext ⟨y, z⟩; simp [mulMap, mul_pow]
        rw [hmul_sq, integral_prod_mul (fun y : ℝ ↦ y ^ 2) (fun z : ℝ ↦ z ^ 2), hV, sq]
      rw [← integral_eq_sum_finset hμ_supp (fun x ↦ x ^ 2), h_int_sq]
  let L₁ : (Ω_prod → ℝ) →ᴬ[ℝ] ℝ :=
    (∑ s : Ω_prod, (s.1 * Real.exp (β * s.1)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ω_prod ↦ ℝ) s).toContinuousAffineMap
  let L₂ : (Ω_prod → ℝ) →ᴬ[ℝ] ℝ :=
    (∑ s : Ω_prod, (Real.exp (β * s.1)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ω_prod ↦ ℝ) s).toContinuousAffineMap
  have hL₁_apply : ∀ u : Ω_prod → ℝ, L₁ u = ∑ s : Ω_prod, u s * s.1 * Real.exp (β * s.1) := by
    intro u
    simp only [L₁, ContinuousLinearMap.coe_toContinuousAffineMap, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hL₂_apply : ∀ u : Ω_prod → ℝ, L₂ u = ∑ s : Ω_prod, u s * Real.exp (β * s.1) := by
    intro u
    simp only [L₂, ContinuousLinearMap.coe_toContinuousAffineMap, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hL₂_pos : ∀ u ∈ symmetricMomentSet Ω_prod V, 0 < L₂ u := by
    intro u hu
    rw [hL₂_apply]
    have hex : ∃ s₀ : Ω_prod, 0 < u s₀ := by
      by_contra! hle
      have hsum_le : ∑ s : Ω_prod, u s ≤ 0 := Finset.sum_nonpos fun s _ ↦ hle s
      linarith [hu.2.2.1]
    obtain ⟨s₀, hs₀⟩ := hex
    have hs₀_pos : 0 < u s₀ * Real.exp (β * s₀.1) := mul_pos hs₀ (Real.exp_pos _)
    have hle_sum : u s₀ * Real.exp (β * s₀.1) ≤ ∑ s : Ω_prod, u s * Real.exp (β * s.1) :=
      Finset.single_le_sum (f := fun s : Ω_prod ↦ u s * Real.exp (β * s.1))
        (fun s _ ↦ mul_nonneg (hu.1 s) (Real.exp_pos _).le) (Finset.mem_univ s₀)
    linarith
  obtain ⟨w₀, hw₀_ext, hw₀_min⟩ := ratio_extreme_attained
    ⟨w, hw_mem⟩ (isCompact_symmetricMomentSet Ω_prod V) (convex_symmetricMomentSet Ω_prod V)
    L₁ L₂ hL₂_pos
  obtain ⟨a, b, p, ha, hab, hp, hvar, _, hnum_eq, hden_eq⟩ :=
    symmetricMomentSet_extreme_at_most_two_abs hΩ_prod hw₀_ext
  have hbound : V * Real.tanh (β * V) ≤ L₁ w / L₂ w := by
    calc V * Real.tanh (β * V)
        ≤ fourPointNum a b p β / fourPointDenom a b p β :=
          minimiser_is_two_point hβ hV_nn hβV ha hab hp.1 hp.2 hvar
      _ = L₁ w₀ / L₂ w₀ := by rw [hL₁_apply, hL₂_apply, hnum_eq β, hden_eq β]
      _ ≤ L₁ w / L₂ w := hw₀_min w hw_mem
  have hnum_w : L₁ w = ∫ p : ℝ × ℝ, p.1 * p.2 * Real.exp (β * (p.1 * p.2)) ∂(θ.prod θ) := by
    rw [hL₁_apply]
    have h1 := integral_eq_sum_finset hμ_supp (fun x ↦ x * Real.exp (β * x))
    have h1' : ∑ s : Ω_prod, (μ {s.1}).toReal * (s.1 * Real.exp (β * s.1)) =
        ∑ s : Ω_prod, w s * s.1 * Real.exp (β * s.1) :=
      Finset.sum_congr rfl fun s _ ↦ by dsimp [w]; ring
    rw [← h1', ← h1, integral_map hmul_meas.aemeasurable (by fun_prop)]
  have hden_w : L₂ w = ∫ p : ℝ × ℝ, Real.exp (β * (p.1 * p.2)) ∂(θ.prod θ) := by
    rw [hL₂_apply, ← integral_eq_sum_finset hμ_supp (fun x ↦ Real.exp (β * x)),
      integral_map hmul_meas.aemeasurable (by fun_prop)]
  rw [integral_twoBlockTiltMeasure_eq hsupp β, ← hnum_w, ← hden_w]
  exact hbound

/-- Variance-hypothesis variant of `ab_tanh_bound`, using `ProbabilityTheory.variance id θ = V`
in place of `∫ y, y ^ 2 ∂θ = V`. -/
theorem ab_tanh_bound_variance
    {θ : Measure ℝ} [IsProbabilityMeasure θ] [θ.IsNegInvariant]
    {Ω : Finset ℝ} (hsupp : θ (Ω : Set ℝ)ᶜ = 0)
    {V β : ℝ} (hV : ProbabilityTheory.variance id θ = V) (hβ : 0 ≤ β) (hβV : β * V ≤ 2) :
    V * Real.tanh (β * V) ≤ ∫ p : ℝ × ℝ, p.1 * p.2 ∂(twoBlockTiltMeasure θ β) :=
  ab_tanh_bound hsupp ((variance_id_eq_secondMoment θ).symm.trans hV) hβ hβV

end Papers.arxiv_2602_14497
