/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, P. D. Johnson, R. N.
   Mohapatra, David Guinovart, "Jensen-type inequalities on pairs of measure spaces and their
   applications", arXiv:2609.14359, https://arxiv.org/abs/2609.14359. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14359.FejerKernel
public import Papers.arxiv_2609_14359.MeasureSpaceJensen
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fejér Mean Norm and Entropy Inequalities on `ℝ / 2πℤ`

This module formalizes Section 2.2 of Shankhadeep Mondal, P. D. Johnson, R. N. Mohapatra, and
David Guinovart, *Jensen-type inequalities on pairs of measure spaces and their applications*
(`arXiv:2609.14359`):

1. **`L^p`-norm and relative-entropy bounds for Fejér means**: `fejerMean`,
   `fejerMean_eLpNorm_ge`, `fejerMean_eLpNorm_eq_iff`, `fejerMean_entropy_nonneg`, and
   `fejerMean_entropy_eq_iff`.
2. **Cosine-mode sharpness and equality analysis**: `cosineTestFn`,
   `fejerMean_cosineTestFn_of_le`, `fejerMean_cosineTestFn_of_gt`,
   `fejerMean_cosineTestFn_eLpNorm_ge`, `fejerMean_cosineTestFn_entropy_nonneg`,
   `fejerMean_cosineTestFn_eLpNorm_gt`, and `fejerMean_cosineTestFn_eq_of_gt`.

## Main declarations

* `Papers.arxiv_2609_14359.fejerMean`
* `Papers.arxiv_2609_14359.fejerMean_eLpNorm_ge`,
  `Papers.arxiv_2609_14359.fejerMean_eLpNorm_eq_iff`,
  `Papers.arxiv_2609_14359.fejerMean_entropy_nonneg`,
  `Papers.arxiv_2609_14359.fejerMean_entropy_eq_iff`
* `Papers.arxiv_2609_14359.cosineTestFn`,
  `Papers.arxiv_2609_14359.fejerMean_cosineTestFn_of_le`,
  `Papers.arxiv_2609_14359.fejerMean_cosineTestFn_of_gt`,
  `Papers.arxiv_2609_14359.fejerMean_cosineTestFn_eLpNorm_ge`,
  `Papers.arxiv_2609_14359.fejerMean_cosineTestFn_entropy_nonneg`,
  `Papers.arxiv_2609_14359.fejerMean_cosineTestFn_eLpNorm_gt`,
  `Papers.arxiv_2609_14359.fejerMean_cosineTestFn_eq_of_gt`

## Source correspondence (`jensen.tex`, `arXiv:2609.14359`)

* `\label{prop:fejer}`: `fejerMean`, `fejerMean_eLpNorm_ge`, `fejerMean_eLpNorm_eq_iff`,
  `fejerMean_entropy_nonneg`, `fejerMean_entropy_eq_iff`.
* `\label{ex:fejer}`: `cosineTestFn`, `fejerMean_cosineTestFn_of_le`,
  `fejerMean_cosineTestFn_of_gt`, `fejerMean_cosineTestFn_eLpNorm_ge`,
  `fejerMean_cosineTestFn_entropy_nonneg`, `fejerMean_cosineTestFn_eLpNorm_gt`,
  `fejerMean_cosineTestFn_eq_of_gt`.
-/

namespace Papers.arxiv_2609_14359

public section

noncomputable section

open MeasureTheory Filter Function Set AddCircle
open scoped BigOperators ENNReal

section FejerMeans

local instance instFactTwoPiPosFejerMeans : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- The `N`-th Fejér mean `σ_N g(θ) = ∫ φ, F_N(θ - φ) g(φ) dm(φ)` of `g : ℝ / 2πℤ → ℝ`. -/
@[expose] def fejerMean (N : ℕ) (g : AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ φ, fejerKernel N (θ - φ) * g φ ∂AddCircle.haarAddCircle

lemma fejerMean_def (N : ℕ) (g : AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    fejerMean N g θ = ∫ φ, fejerKernel N (θ - φ) * g φ ∂AddCircle.haarAddCircle :=
  rfl

private lemma integrable_fejerKernel_mul_prod (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) :
    Integrable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      fejerKernel N (p.1 - p.2) * g p.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have hg_snd : Integrable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ g p.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    hg.comp_snd AddCircle.haarAddCircle
  have hcont : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      fejerKernel N (p.1 - p.2)) :=
    (continuous_fejerKernel N).comp (continuous_fst.sub continuous_snd)
  refine hg_snd.bdd_mul (c := (N + 1 : ℝ)) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (fejerKernel_nonneg N _)]
  exact fejerKernel_le N _

private lemma fejerMean_nonneg (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g) (θ : AddCircle (2 * Real.pi)) :
    0 ≤ fejerMean N g θ := by
  rw [fejerMean_def]
  exact integral_nonneg_of_ae (hg_nonneg.mono fun φ hφ ↦ mul_nonneg (fejerKernel_nonneg N _) hφ)

private lemma fejerMean_le_mul_integral (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g)
    (θ : AddCircle (2 * Real.pi)) :
    fejerMean N g θ ≤ (N + 1 : ℝ) * ∫ φ, g φ ∂AddCircle.haarAddCircle := by
  rw [fejerMean_def, ← integral_const_mul]
  have hcont : Continuous (fun φ : AddCircle (2 * Real.pi) ↦ fejerKernel N (θ - φ)) :=
    (continuous_fejerKernel N).comp (continuous_const.sub continuous_id)
  refine integral_mono_ae
    (hg.bdd_mul (c := (N + 1 : ℝ)) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ ↦ by
        rw [Real.norm_of_nonneg (fejerKernel_nonneg N _)]; exact fejerKernel_le N _))
    (hg.const_mul (N + 1 : ℝ))
    (hg_nonneg.mono fun φ hφ ↦ mul_le_mul_of_nonneg_right (fejerKernel_le N _) hφ)

private lemma memLp_fejerMean (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g)
    (p : ℝ) :
    MemLp (fejerMean N g) (ENNReal.ofReal p) AddCircle.haarAddCircle := by
  have hint : Integrable (fejerMean N g) AddCircle.haarAddCircle :=
    integrable_generalizedDegree (μ := AddCircle.haarAddCircle) (τ := AddCircle.haarAddCircle)
      (integrable_fejerKernel_mul_prod N hg)
  refine MemLp.of_bound hint.aestronglyMeasurable
    ((N + 1 : ℝ) * ∫ φ, g φ ∂AddCircle.haarAddCircle) (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (fejerMean_nonneg N hg_nonneg θ)]
  exact fejerMean_le_mul_integral N hg hg_nonneg θ

private lemma integrable_rpow_sub_one_fejerKernel_mul_prod (N : ℕ)
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : Integrable g AddCircle.haarAddCircle)
    (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun q : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      (fejerMean N g q.1) ^ (p - 1) * fejerKernel N (q.1 - q.2) * g q.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have hbase := integrable_fejerKernel_mul_prod N hg
  have hmean_int : Integrable (fejerMean N g) AddCircle.haarAddCircle :=
    integrable_generalizedDegree (μ := AddCircle.haarAddCircle) (τ := AddCircle.haarAddCircle) hbase
  have haesm : AEStronglyMeasurable
      (fun q : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ (fejerMean N g q.1) ^ (p - 1))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    ((Continuous.rpow_const continuous_id
      (fun _ ↦ Or.inr (sub_nonneg.mpr hp))).measurable.comp_aemeasurable
      hmean_int.aemeasurable.comp_fst).aestronglyMeasurable
  refine (hbase.bdd_mul (c := ((N + 1 : ℝ) * ∫ φ, g φ ∂AddCircle.haarAddCircle) ^ (p - 1)) haesm
    (Filter.Eventually.of_forall fun q ↦ ?_)).congr
    (Filter.Eventually.of_forall fun q ↦ by dsimp only; ring)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (fejerMean_nonneg N hg_nonneg q.1) _)]
  exact Real.rpow_le_rpow (fejerMean_nonneg N hg_nonneg q.1)
    (fejerMean_le_mul_integral N hg hg_nonneg q.1) (sub_nonneg.mpr hp)

private lemma integrable_log_div_fejerKernel_mul_prod (N : ℕ)
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : Integrable g AddCircle.haarAddCircle)
    (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g)
    (hs : 0 < ∫ θ, g θ ∂AddCircle.haarAddCircle) :
    Integrable (fun q : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      Real.log (fejerMean N g q.1 / ∫ θ, g θ ∂AddCircle.haarAddCircle) *
        fejerKernel N (q.1 - q.2) * g q.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  set s := ∫ θ, g θ ∂AddCircle.haarAddCircle
  have hbase := integrable_fejerKernel_mul_prod N hg
  have hmean_int : Integrable (fejerMean N g) AddCircle.haarAddCircle :=
    integrable_generalizedDegree (μ := AddCircle.haarAddCircle) (τ := AddCircle.haarAddCircle) hbase
  have hmeas_log : AEMeasurable (fun θ ↦ Real.log (fejerMean N g θ / s))
      AddCircle.haarAddCircle :=
    Real.measurable_log.comp_aemeasurable (hmean_int.aemeasurable.div_const s)
  have haesm_prod : AEStronglyMeasurable
      (fun q : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        Real.log (fejerMean N g q.1 / s) * fejerKernel N (q.1 - q.2) * g q.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    (hmeas_log.comp_fst.aestronglyMeasurable.mul hbase.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun q ↦ by dsimp only [Pi.mul_apply]; ring)
  have haesm_abs : AEStronglyMeasurable
      (fun q : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        |Real.log (fejerMean N g q.1 / s)| * fejerKernel N (q.1 - q.2) * g q.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    ((continuous_abs.measurable.comp_aemeasurable hmeas_log.comp_fst).aestronglyMeasurable.mul
      hbase.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun q ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; ring)
  have habs_int : Integrable (fun θ ↦ fejerMean N g θ * |Real.log (fejerMean N g θ / s)|)
      AddCircle.haarAddCircle := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t * |Real.log (t / s)|)
        (Icc 0 ((N + 1 : ℝ) * s)) := by
      have hbase_cont : Continuous (fun t : ℝ ↦ |t * Real.log t - Real.log s * t|) :=
        (Real.continuous_mul_log.sub (continuous_const.mul continuous_id)).abs
      refine hbase_cont.continuousOn.congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp
      · dsimp only
        rw [show t * Real.log t - Real.log s * t = t * (Real.log t - Real.log s) by ring,
          abs_mul, abs_of_nonneg ht_pos.le, Real.log_div ht_pos.ne' hs.ne']
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have haesm_f : AEStronglyMeasurable
        (fun θ ↦ fejerMean N g θ * |Real.log (fejerMean N g θ / s)|)
        AddCircle.haarAddCircle :=
      ((measurable_id.mul
        (Real.measurable_log.comp (measurable_id.div_const s)).norm).comp_aemeasurable
        hmean_int.aemeasurable).aestronglyMeasurable
    refine Integrable.of_bound haesm_f B (Filter.Eventually.of_forall fun θ ↦
      hB (fejerMean N g θ)
        ⟨fejerMean_nonneg N hg_nonneg θ, fejerMean_le_mul_integral N hg hg_nonneg θ⟩)
  have hdom : Integrable (fun q : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      |Real.log (fejerMean N g q.1 / s)| * fejerKernel N (q.1 - q.2) * g q.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    rw [integrable_prod_iff haesm_abs]
    refine ⟨Filter.Eventually.of_forall fun θ ↦ ?_,
      habs_int.congr (Filter.Eventually.of_forall fun θ ↦ ?_)⟩
    · have hinner : (fun φ ↦ |Real.log (fejerMean N g θ / s)| * fejerKernel N (θ - φ) * g φ) =
          fun φ ↦ |Real.log (fejerMean N g θ / s)| * (fejerKernel N (θ - φ) * g φ) := by
        ext φ; ring
      rw [hinner]
      refine (hg.bdd_mul (c := (N + 1 : ℝ))
        ((continuous_fejerKernel N).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun φ ↦ by
          dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
          rw [Real.norm_of_nonneg (fejerKernel_nonneg N _)]; exact fejerKernel_le N _)).const_mul _
    · have h1 : (fun φ ↦ ‖|Real.log (fejerMean N g θ / s)| * fejerKernel N (θ - φ) * g φ‖) =ᵐ[
          AddCircle.haarAddCircle]
          fun φ ↦ |Real.log (fejerMean N g θ / s)| * (fejerKernel N (θ - φ) * g φ) :=
        hg_nonneg.mono fun φ hφ ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
            abs_of_nonneg (fejerKernel_nonneg N _), abs_of_nonneg hφ]; ring
      dsimp only
      rw [integral_congr_ae h1, integral_const_mul, ← fejerMean_def, mul_comm]
  refine hdom.mono' haesm_prod ((MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hg_nonneg).mono
    fun q hq ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (fejerKernel_nonneg N _),
    abs_of_nonneg hq]

private lemma convexOn_mul_rpow_sub_one {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t * t ^ (p - 1)) := by
  refine (convexOn_rpow hp).congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · simp [(by linarith : p ≠ 0)]
  · rw [← Real.rpow_one_add' ht_pos.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]; ring_nf

private lemma strictConvexOn_mul_rpow_sub_one {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t * t ^ (p - 1)) := by
  refine (strictConvexOn_rpow hp).congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · simp [(by linarith : p ≠ 0)]
  · rw [← Real.rpow_one_add' ht_pos.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]; ring_nf

private lemma strictConvexOn_mul_log_div {s : ℝ} (hs : 0 < s) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log (t / s)) := by
  have h1 : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    Real.strictConvexOn_mul_log.subset Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))
  have h2 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ (-Real.log s) * t) :=
    (LinearMap.mulLeft ℝ (-Real.log s)).convexOn (convex_Ioi (0 : ℝ))
  refine (h1.add_convexOn h2).congr fun t ht ↦ ?_
  dsimp only [Pi.add_apply]
  rw [Real.log_div (mem_Ioi.mp ht).ne' hs.ne']
  ring

private lemma eLpNorm_toReal_fejerMean_eq (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g)
    {p : ℝ} (hp : 1 ≤ p) :
    (eLpNorm (fejerMean N g) (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal =
      (∫ θ, (fejerMean N g θ) ^ p ∂AddCircle.haarAddCircle) ^ p⁻¹ := by
  have hp_pos : 0 < p := by linarith
  have hp1 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp2 : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [(memLp_fejerMean N hg hg_nonneg p).eLpNorm_eq_integral_rpow_norm hp1 hp2,
    ENNReal.toReal_ofReal hp_pos.le,
    ENNReal.toReal_ofReal (by positivity)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (fejerMean_nonneg N hg_nonneg θ)]

private lemma fejerMean_jensen_le (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) (hs : 0 < ∫ θ, g θ ∂AddCircle.haarAddCircle)
    {I : Set ℝ} {φ : ℝ → ℝ} (hf : ConvexOn ℝ I (fun t ↦ t * φ t))
    (hmeanI : ∀ᵐ θ ∂AddCircle.haarAddCircle, fejerMean N g θ ∈ I)
    (hφMwt : Integrable (fun q : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      φ (fejerMean N g q.1) * fejerKernel N (q.1 - q.2) * g q.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :
    φ (∫ θ, g θ ∂AddCircle.haarAddCircle) ≤
      (∫ θ, g θ ∂AddCircle.haarAddCircle)⁻¹ *
        ∫ θ, fejerMean N g θ * φ (fejerMean N g θ) ∂AddCircle.haarAddCircle := by
  have hMwt := integrable_fejerKernel_mul_prod N hg
  have hcol : ∀ᵐ φ' ∂AddCircle.haarAddCircle,
      ∫ θ, fejerKernel N (θ - φ') ∂AddCircle.haarAddCircle = 1 :=
    Filter.Eventually.of_forall (integral_fejerKernel_sub N)
  have hj := measureSpace_jensen (μ := AddCircle.haarAddCircle) (τ := AddCircle.haarAddCircle)
    (M := fun θ φ' ↦ fejerKernel N (θ - φ')) (wt := g) (c := 1)
    hf hs hMwt hcol hmeanI hφMwt
  have havg : avgGeneralizedDegree (fun θ φ' ↦ fejerKernel N (θ - φ')) g
      AddCircle.haarAddCircle AddCircle.haarAddCircle = ∫ θ, g θ ∂AddCircle.haarAddCircle := by
    rw [avgGeneralizedDegree_eq hMwt hcol]; simp
  rw [integral_mul_generalizedDegree_eq (μ := AddCircle.haarAddCircle)
      (τ := AddCircle.haarAddCircle) (M := fun θ φ' ↦ fejerKernel N (θ - φ'))
      (wt := g) (φ := φ) hφMwt,
    show generalizedDegree (fun θ φ' ↦ fejerKernel N (θ - φ')) g AddCircle.haarAddCircle =
      fejerMean N g from rfl, havg, one_mul] at hj
  exact hj

private lemma fejerMean_strict_jensen_eq_iff (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) (hs : 0 < ∫ θ, g θ ∂AddCircle.haarAddCircle)
    {I : Set ℝ} {φ : ℝ → ℝ} (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t))
    (hmeanI : ∀ᵐ θ ∂AddCircle.haarAddCircle, fejerMean N g θ ∈ I)
    (hφMwt : Integrable (fun q : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      φ (fejerMean N g q.1) * fejerKernel N (q.1 - q.2) * g q.2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :
    ((∫ θ, g θ ∂AddCircle.haarAddCircle)⁻¹ *
        ∫ θ, fejerMean N g θ * φ (fejerMean N g θ) ∂AddCircle.haarAddCircle =
      φ (∫ θ, g θ ∂AddCircle.haarAddCircle)) ↔
      fejerMean N g =ᵐ[AddCircle.haarAddCircle]
        Function.const (AddCircle (2 * Real.pi)) (∫ θ, g θ ∂AddCircle.haarAddCircle) := by
  have hMwt := integrable_fejerKernel_mul_prod N hg
  have hcol : ∀ᵐ φ' ∂AddCircle.haarAddCircle,
      ∫ θ, fejerKernel N (θ - φ') ∂AddCircle.haarAddCircle = 1 :=
    Filter.Eventually.of_forall (integral_fejerKernel_sub N)
  have hiff := strictConvexOn_measureSpace_jensen_eq_iff
    (μ := AddCircle.haarAddCircle) (τ := AddCircle.haarAddCircle)
    (M := fun θ φ' ↦ fejerKernel N (θ - φ')) (wt := g) (c := 1)
    hf hs hMwt hcol hmeanI hφMwt
  have havg : avgGeneralizedDegree (fun θ φ' ↦ fejerKernel N (θ - φ')) g
      AddCircle.haarAddCircle AddCircle.haarAddCircle = ∫ θ, g θ ∂AddCircle.haarAddCircle := by
    rw [avgGeneralizedDegree_eq hMwt hcol]; simp
  rw [integral_mul_generalizedDegree_eq (μ := AddCircle.haarAddCircle)
      (τ := AddCircle.haarAddCircle) (M := fun θ φ' ↦ fejerKernel N (θ - φ'))
      (wt := g) (φ := φ) hφMwt,
    show generalizedDegree (fun θ φ' ↦ fejerKernel N (θ - φ')) g AddCircle.haarAddCircle =
      fejerMean N g from rfl, havg, one_mul] at hiff
  exact hiff

private lemma integral_fejerMean_mul_rpow_sub_one (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g) {p : ℝ} (hp : 1 ≤ p) :
    ∫ θ, fejerMean N g θ * (fejerMean N g θ) ^ (p - 1) ∂AddCircle.haarAddCircle =
      ∫ θ, (fejerMean N g θ) ^ p ∂AddCircle.haarAddCircle := by
  have hp_pos : 0 < p := by linarith
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rcases eq_or_lt_of_le (fejerMean_nonneg N hg_nonneg θ) with h0 | hpos
  · rw [← h0]; simp [hp_pos.ne']
  · rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]; ring_nf

/-- **Proposition (`\label{prop:fejer}`, `L^p` lower bound)**: for nonnegative `g ∈ L¹(ℝ / 2πℤ)`
with `s = ∫ g dm > 0` and `1 ≤ p < ∞`, `‖σ_N g‖_p ≥ s`. -/
theorem fejerMean_eLpNorm_ge (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g)
    (hs : 0 < ∫ θ, g θ ∂AddCircle.haarAddCircle) {p : ℝ} (hp : 1 ≤ p) :
    ∫ θ, g θ ∂AddCircle.haarAddCircle ≤
      (eLpNorm (fejerMean N g) (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
  set s := ∫ θ, g θ ∂AddCircle.haarAddCircle
  have hp_pos : 0 < p := by linarith
  have hj := fejerMean_jensen_le N hg hs (convexOn_mul_rpow_sub_one hp)
    (Filter.Eventually.of_forall fun θ ↦ mem_Ici.mpr (fejerMean_nonneg N hg_nonneg θ))
    (integrable_rpow_sub_one_fejerKernel_mul_prod N hg hg_nonneg hp)
  rw [le_inv_mul_iff₀ hs, integral_fejerMean_mul_rpow_sub_one N hg_nonneg hp] at hj
  have hsp : s ^ p ≤ ∫ θ, (fejerMean N g θ) ^ p ∂AddCircle.haarAddCircle := by
    have hsp_eq : s * s ^ (p - 1) = s ^ p := by
      rw [← Real.rpow_one_add' hs.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]; ring_nf
    linarith [hj, hsp_eq]
  rw [eLpNorm_toReal_fejerMean_eq N hg hg_nonneg hp]
  calc s = (s ^ p) ^ p⁻¹ := by
        rw [← Real.rpow_mul hs.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    _ ≤ (∫ θ, (fejerMean N g θ) ^ p ∂AddCircle.haarAddCircle) ^ p⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hs.le _) hsp (inv_nonneg.mpr hp_pos.le)

/-- **Proposition (`\label{prop:fejer}`, `L^p` equality criterion)**: for `p > 1`,
`‖σ_N g‖_p = s` if and only if `σ_N g = s` almost everywhere. -/
theorem fejerMean_eLpNorm_eq_iff (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g)
    (hs : 0 < ∫ θ, g θ ∂AddCircle.haarAddCircle) {p : ℝ} (hp : 1 < p) :
    ((eLpNorm (fejerMean N g) (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal =
        ∫ θ, g θ ∂AddCircle.haarAddCircle) ↔
      fejerMean N g =ᵐ[AddCircle.haarAddCircle]
        Function.const (AddCircle (2 * Real.pi)) (∫ θ, g θ ∂AddCircle.haarAddCircle) := by
  set s := ∫ θ, g θ ∂AddCircle.haarAddCircle
  have hp1 : 1 ≤ p := hp.le
  have hp_pos : 0 < p := by linarith
  have hiff := fejerMean_strict_jensen_eq_iff N hg hs (strictConvexOn_mul_rpow_sub_one hp)
    (Filter.Eventually.of_forall fun θ ↦ mem_Ici.mpr (fejerMean_nonneg N hg_nonneg θ))
    (integrable_rpow_sub_one_fejerKernel_mul_prod N hg hg_nonneg hp1)
  have hsp_eq : s * s ^ (p - 1) = s ^ p := by
    rw [← Real.rpow_one_add' hs.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]; ring_nf
  rw [inv_mul_eq_iff_eq_mul₀ hs.ne', integral_fejerMean_mul_rpow_sub_one N hg_nonneg hp1,
    hsp_eq] at hiff
  rw [eLpNorm_toReal_fejerMean_eq N hg hg_nonneg hp1, ← hiff]
  constructor
  · intro heq
    calc ∫ θ, (fejerMean N g θ) ^ p ∂AddCircle.haarAddCircle
        = ((∫ θ, (fejerMean N g θ) ^ p ∂AddCircle.haarAddCircle) ^ p⁻¹) ^ p := by
          rw [← Real.rpow_mul (integral_nonneg fun θ ↦
            Real.rpow_nonneg (fejerMean_nonneg N hg_nonneg θ) _),
            inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      _ = s ^ p := by rw [heq]
  · intro heq
    rw [heq, ← Real.rpow_mul hs.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

/-- **Proposition (`\label{prop:fejer}`, entropy lower bound)**: if `σ_N g > 0` a.e., then
`s⁻¹ ∫ σ_N g log(σ_N g / s) dm ≥ 0`. -/
theorem fejerMean_entropy_nonneg (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g)
    (hs : 0 < ∫ θ, g θ ∂AddCircle.haarAddCircle)
    (hmean_pos : ∀ᵐ θ ∂AddCircle.haarAddCircle, 0 < fejerMean N g θ) :
    0 ≤ (∫ θ, g θ ∂AddCircle.haarAddCircle)⁻¹ *
      ∫ θ, fejerMean N g θ *
        Real.log (fejerMean N g θ / ∫ φ, g φ ∂AddCircle.haarAddCircle)
        ∂AddCircle.haarAddCircle := by
  have hj := fejerMean_jensen_le N hg hs (strictConvexOn_mul_log_div hs).convexOn
    (hmean_pos.mono fun θ hθ ↦ mem_Ioi.mpr hθ)
    (integrable_log_div_fejerKernel_mul_prod N hg hg_nonneg hs)
  rwa [div_self hs.ne', Real.log_one] at hj

/-- **Proposition (`\label{prop:fejer}`, entropy equality criterion)**: when `σ_N g > 0` a.e.,
`s⁻¹ ∫ σ_N g log(σ_N g / s) dm = 0` if and only if `σ_N g = s` almost everywhere. -/
theorem fejerMean_entropy_eq_iff (N : ℕ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : Integrable g AddCircle.haarAddCircle) (hg_nonneg : 0 ≤ᵐ[AddCircle.haarAddCircle] g)
    (hs : 0 < ∫ θ, g θ ∂AddCircle.haarAddCircle)
    (hmean_pos : ∀ᵐ θ ∂AddCircle.haarAddCircle, 0 < fejerMean N g θ) :
    ((∫ θ, g θ ∂AddCircle.haarAddCircle)⁻¹ *
        ∫ θ, fejerMean N g θ *
          Real.log (fejerMean N g θ / ∫ φ, g φ ∂AddCircle.haarAddCircle)
          ∂AddCircle.haarAddCircle = 0) ↔
      fejerMean N g =ᵐ[AddCircle.haarAddCircle]
        Function.const (AddCircle (2 * Real.pi)) (∫ θ, g θ ∂AddCircle.haarAddCircle) := by
  have hiff := fejerMean_strict_jensen_eq_iff N hg hs (strictConvexOn_mul_log_div hs)
    (hmean_pos.mono fun θ hθ ↦ mem_Ioi.mpr hθ)
    (integrable_log_div_fejerKernel_mul_prod N hg hg_nonneg hs)
  rwa [div_self hs.ne', Real.log_one] at hiff

/-- Cosine mode test function `g(θ) = 1 + a cos(kθ)` on `ℝ / 2πℤ`. -/
@[expose] def cosineTestFn (a : ℝ) (k : ℕ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  1 + a * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re

lemma cosineTestFn_def (a : ℝ) (k : ℕ) (θ : AddCircle (2 * Real.pi)) :
    cosineTestFn a k θ = 1 + a * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re :=
  rfl

/-- Evaluation of `cosineTestFn a k` on a real angle `x : ℝ`. -/
theorem cosineTestFn_coe (a : ℝ) (k : ℕ) (x : ℝ) :
    cosineTestFn a k (x : AddCircle (2 * Real.pi)) = 1 + a * Real.cos ((k : ℝ) * x) := by
  rw [cosineTestFn_def, fourier_coe_apply]
  have harg : (2 * ↑Real.pi * Complex.I * ↑(k : ℤ) * ↑x / ↑(2 * Real.pi) : ℂ) =
      (((k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- Strict positivity `cosineTestFn a k θ > 0` whenever `|a| < 1`. -/
theorem cosineTestFn_pos {a : ℝ} (ha : |a| < 1) (k : ℕ) (θ : AddCircle (2 * Real.pi)) :
    0 < cosineTestFn a k θ := by
  rw [cosineTestFn_def]
  have hre : |(fourier (T := 2 * Real.pi) (k : ℤ) θ).re| ≤ 1 := by
    calc |(fourier (T := 2 * Real.pi) (k : ℤ) θ).re|
        ≤ ‖fourier (T := 2 * Real.pi) (k : ℤ) θ‖ := Complex.abs_re_le_norm _
      _ = 1 := by rw [fourier_apply]; exact Circle.norm_coe _
  have habs : |a * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re| < 1 := by
    rw [abs_mul]
    calc |a| * |(fourier (T := 2 * Real.pi) (k : ℤ) θ).re|
        ≤ |a| * 1 := mul_le_mul_of_nonneg_left hre (abs_nonneg a)
      _ = |a| := mul_one _
      _ < 1 := ha
  linarith [(abs_lt.mp habs).1]

/-- Integrability of `cosineTestFn a k` with respect to Haar measure on `ℝ / 2πℤ`. -/
theorem integrable_cosineTestFn (a : ℝ) (k : ℕ) :
    Integrable (cosineTestFn a k) AddCircle.haarAddCircle :=
  (integrable_const (1 : ℝ)).add ((integrable_fourier_re (k : ℤ)).const_mul a)

/-- Normalization `∫ (1 + a cos(kθ)) dm(θ) = 1` for `k ≥ 1`. -/
theorem integral_cosineTestFn (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ θ : AddCircle (2 * Real.pi), cosineTestFn a k θ ∂AddCircle.haarAddCircle = 1 := by
  simp_rw [cosineTestFn_def]
  rw [integral_add (integrable_const (1 : ℝ)) ((integrable_fourier_re (k : ℤ)).const_mul a),
    integral_const, integral_const_mul, integral_fourier_re]
  simp [show k ≠ 0 by omega]

private lemma fejerMean_cosineTestFn_eq_sum (a : ℝ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ)
    (θ : AddCircle (2 * Real.pi)) :
    fejerMean N (cosineTestFn a k) θ =
      1 + 2 * a * ∑ m ∈ Finset.Icc 1 N,
        (1 - (m : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (m : ℤ) θ).re *
          (if m = k then (1 / 2 : ℝ) else 0) := by
  rw [fejerMean_def]
  have hprod : ∀ φ : AddCircle (2 * Real.pi),
      fejerKernel N (θ - φ) * cosineTestFn a k φ =
      cosineTestFn a k φ +
        ∑ m ∈ Finset.Icc 1 N,
          (2 * (1 - (m : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (m : ℤ) θ).re *
              ((fourier (T := 2 * Real.pi) (m : ℤ) φ).re +
                a * ((fourier (T := 2 * Real.pi) (m : ℤ) φ).re *
                  (fourier (T := 2 * Real.pi) (k : ℤ) φ).re)) +
            2 * (1 - (m : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (m : ℤ) θ).im *
              ((fourier (T := 2 * Real.pi) (m : ℤ) φ).im +
                a * ((fourier (T := 2 * Real.pi) (m : ℤ) φ).im *
                  (fourier (T := 2 * Real.pi) (k : ℤ) φ).re))) := by
    intro φ
    rw [fejerKernel_eq_sum, cosineTestFn_def, add_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hre : (fourier (T := 2 * Real.pi) (m : ℤ) (θ - φ)).re =
        (fourier (T := 2 * Real.pi) (m : ℤ) θ).re *
          (fourier (T := 2 * Real.pi) (m : ℤ) φ).re +
        (fourier (T := 2 * Real.pi) (m : ℤ) θ).im *
          (fourier (T := 2 * Real.pi) (m : ℤ) φ).im := by
      rw [fourier_sub_arg]; simp [Complex.mul_re]
    rw [hre]; ring
  have hre_mul : ∀ m : ℕ, Integrable (fun φ : AddCircle (2 * Real.pi) ↦
      (fourier (T := 2 * Real.pi) (m : ℤ) φ).re * (fourier (T := 2 * Real.pi) (k : ℤ) φ).re)
      AddCircle.haarAddCircle := by
    intro m; simp_rw [fourier_re_mul_re]
    exact ((((integrable_fourier_re _).add (integrable_fourier_re _)).add
      (integrable_fourier_re _)).add (integrable_fourier_re _)).div_const 4
  have him_mul : ∀ m : ℕ, Integrable (fun φ : AddCircle (2 * Real.pi) ↦
      (fourier (T := 2 * Real.pi) (m : ℤ) φ).im * (fourier (T := 2 * Real.pi) (k : ℤ) φ).re)
      AddCircle.haarAddCircle := by
    intro m; simp_rw [fourier_im_mul_re]
    exact ((((integrable_fourier_im _).add (integrable_fourier_im _)).sub
      (integrable_fourier_im _)).sub (integrable_fourier_im _)).div_const 4
  have hterm_int : ∀ m ∈ Finset.Icc 1 N,
      Integrable (fun φ : AddCircle (2 * Real.pi) ↦
        2 * (1 - (m : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (m : ℤ) θ).re *
            ((fourier (T := 2 * Real.pi) (m : ℤ) φ).re +
              a * ((fourier (T := 2 * Real.pi) (m : ℤ) φ).re *
                (fourier (T := 2 * Real.pi) (k : ℤ) φ).re)) +
          2 * (1 - (m : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (m : ℤ) θ).im *
            ((fourier (T := 2 * Real.pi) (m : ℤ) φ).im +
              a * ((fourier (T := 2 * Real.pi) (m : ℤ) φ).im *
                (fourier (T := 2 * Real.pi) (k : ℤ) φ).re)))
        AddCircle.haarAddCircle :=
    fun m _ ↦ (((integrable_fourier_re _).add ((hre_mul m).const_mul a)).const_mul _).add
      (((integrable_fourier_im _).add ((him_mul m).const_mul a)).const_mul _)
  have hsum_int : Integrable (fun φ : AddCircle (2 * Real.pi) ↦
      ∑ m ∈ Finset.Icc 1 N,
        (2 * (1 - (m : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (m : ℤ) θ).re *
            ((fourier (T := 2 * Real.pi) (m : ℤ) φ).re +
              a * ((fourier (T := 2 * Real.pi) (m : ℤ) φ).re *
                (fourier (T := 2 * Real.pi) (k : ℤ) φ).re)) +
          2 * (1 - (m : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (m : ℤ) θ).im *
            ((fourier (T := 2 * Real.pi) (m : ℤ) φ).im +
              a * ((fourier (T := 2 * Real.pi) (m : ℤ) φ).im *
                (fourier (T := 2 * Real.pi) (k : ℤ) φ).re))))
      AddCircle.haarAddCircle :=
    integrable_sum_finset (Finset.Icc 1 N) _ hterm_int
  simp_rw [hprod]
  rw [integral_add (integrable_cosineTestFn a k) hsum_int,
    integral_cosineTestFn a hk, integral_sum_finset _ _ hterm_int]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have h1 : Integrable (fun φ : AddCircle (2 * Real.pi) ↦
      2 * (1 - (m : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (m : ℤ) θ).re *
        ((fourier (T := 2 * Real.pi) (m : ℤ) φ).re +
          a * ((fourier (T := 2 * Real.pi) (m : ℤ) φ).re *
            (fourier (T := 2 * Real.pi) (k : ℤ) φ).re))) AddCircle.haarAddCircle :=
    ((integrable_fourier_re _).add ((hre_mul m).const_mul a)).const_mul _
  have h2 : Integrable (fun φ : AddCircle (2 * Real.pi) ↦
      2 * (1 - (m : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (m : ℤ) θ).im *
        ((fourier (T := 2 * Real.pi) (m : ℤ) φ).im +
          a * ((fourier (T := 2 * Real.pi) (m : ℤ) φ).im *
            (fourier (T := 2 * Real.pi) (k : ℤ) φ).re))) AddCircle.haarAddCircle :=
    ((integrable_fourier_im _).add ((him_mul m).const_mul a)).const_mul _
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_add (integrable_fourier_re _) ((hre_mul m).const_mul a),
    integral_add (integrable_fourier_im _) ((him_mul m).const_mul a),
    integral_const_mul, integral_const_mul,
    integral_fourier_re, integral_fourier_im,
    integral_fourier_re_mul_re hm.1 hk, integral_fourier_im_mul_re]
  simp only [show (m : ℤ) ≠ 0 by omega, ↓reduceIte, zero_add, mul_zero, add_zero]
  split_ifs <;> ring

/-- **Example (`\label{ex:fejer}`, mode damping for `1 ≤ k ≤ N`)**:
`σ_N(1 + a cos(k·))(θ) = 1 + a (1 - k / (N + 1)) cos(kθ)`. -/
theorem fejerMean_cosineTestFn_of_le (a : ℝ) {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (θ : AddCircle (2 * Real.pi)) :
    fejerMean N (cosineTestFn a k) θ =
      1 + a * (1 - (k : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re := by
  rw [fejerMean_cosineTestFn_eq_sum a hk1 N θ]
  have hk_mem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk1, hkN⟩
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]; ring
  · intro m _ hmk; simp [hmk]
  · intro hk_not; exact absurd hk_mem hk_not

/-- **Example (`\label{ex:fejer}`, mode annihilation for `k > N`)**:
`σ_N(1 + a cos(k·))(θ) = 1`. -/
theorem fejerMean_cosineTestFn_of_gt (a : ℝ) {k N : ℕ} (hkN : N < k)
    (θ : AddCircle (2 * Real.pi)) :
    fejerMean N (cosineTestFn a k) θ = 1 := by
  rw [fejerMean_cosineTestFn_eq_sum a (by omega) N θ]
  have hzero : ∑ m ∈ Finset.Icc 1 N,
      (1 - (m : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (m : ℤ) θ).re *
        (if m = k then (1 / 2 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have := (Finset.mem_Icc.mp hm).2
      simp [show m ≠ k by omega]
  rw [hzero, mul_zero, add_zero]

/-- **Example (`\label{ex:fejer}`, `L^p` lower bound `‖σ_N g‖_p ≥ 1`)**. -/
theorem fejerMean_cosineTestFn_eLpNorm_ge {a : ℝ} (ha : |a| < 1) {k : ℕ} (hk : 1 ≤ k)
    (N : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    1 ≤ (eLpNorm (fejerMean N (cosineTestFn a k)) (ENNReal.ofReal p)
      AddCircle.haarAddCircle).toReal := by
  have h1 : ∫ θ, cosineTestFn a k θ ∂AddCircle.haarAddCircle = 1 :=
    integral_cosineTestFn a hk
  have hs : 0 < ∫ θ, cosineTestFn a k θ ∂AddCircle.haarAddCircle := by
    rw [h1]; exact zero_lt_one
  have h := fejerMean_eLpNorm_ge N (integrable_cosineTestFn a k)
    (Filter.Eventually.of_forall fun θ ↦ (cosineTestFn_pos ha k θ).le) hs hp
  rwa [h1] at h

/-- **Example (`\label{ex:fejer}`, entropy lower bound `∫ σ_N g log(σ_N g) dm ≥ 0`)**. -/
theorem fejerMean_cosineTestFn_entropy_nonneg {a : ℝ} (ha : |a| < 1) {k : ℕ} (hk : 1 ≤ k)
    (N : ℕ) :
    0 ≤ ∫ θ, fejerMean N (cosineTestFn a k) θ *
      Real.log (fejerMean N (cosineTestFn a k) θ) ∂AddCircle.haarAddCircle := by
  have h1 : ∫ θ, cosineTestFn a k θ ∂AddCircle.haarAddCircle = 1 :=
    integral_cosineTestFn a hk
  have hs : 0 < ∫ θ, cosineTestFn a k θ ∂AddCircle.haarAddCircle := by
    rw [h1]; exact zero_lt_one
  have hmean_pos : ∀ θ : AddCircle (2 * Real.pi), 0 < fejerMean N (cosineTestFn a k) θ := by
    intro θ
    rcases lt_or_ge N k with hlt | hkN
    · rw [fejerMean_cosineTestFn_of_gt a hlt θ]; exact zero_lt_one
    · rw [fejerMean_cosineTestFn_of_le a hk hkN θ]
      have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
      have hfac1 : |1 - (k : ℝ) / (N + 1 : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [(div_le_one hN_pos).mpr (by linarith : (k : ℝ) ≤ N + 1)])]
        linarith [div_nonneg (Nat.cast_nonneg k) hN_pos.le]
      have hfac2 : |(fourier (T := 2 * Real.pi) (k : ℤ) θ).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [fourier_apply]; exact Circle.norm_coe _)
      have habs : |a * (1 - (k : ℝ) / (N + 1 : ℝ)) *
          (fourier (T := 2 * Real.pi) (k : ℤ) θ).re| < 1 := by
        rw [abs_mul, abs_mul]
        calc |a| * |1 - (k : ℝ) / (N + 1 : ℝ)| * |(fourier (T := 2 * Real.pi) (k : ℤ) θ).re|
            ≤ |a| * 1 * 1 := by gcongr
          _ < 1 := by simpa using ha
      linarith [(abs_lt.mp habs).1]
  have h := fejerMean_entropy_nonneg N (integrable_cosineTestFn a k)
    (Filter.Eventually.of_forall fun θ ↦ (cosineTestFn_pos ha k θ).le) hs
    (Filter.Eventually.of_forall hmean_pos)
  simp only [h1, inv_one, one_mul, div_one] at h
  exact h

/-- **Example (`\label{ex:fejer}`, strict `L^p` inequality for `p > 1`, `a ≠ 0`, `1 ≤ k ≤ N`)**. -/
theorem fejerMean_cosineTestFn_eLpNorm_gt {a : ℝ} (ha : |a| < 1) (ha0 : a ≠ 0)
    {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {p : ℝ} (hp : 1 < p) :
    1 < (eLpNorm (fejerMean N (cosineTestFn a k)) (ENNReal.ofReal p)
      AddCircle.haarAddCircle).toReal := by
  refine lt_of_le_of_ne (fejerMean_cosineTestFn_eLpNorm_ge ha hk1 N hp.le) (Ne.symm ?_)
  intro heq
  have h1 : ∫ θ, cosineTestFn a k θ ∂AddCircle.haarAddCircle = 1 :=
    integral_cosineTestFn a hk1
  have hs : 0 < ∫ θ, cosineTestFn a k θ ∂AddCircle.haarAddCircle := by
    rw [h1]; exact zero_lt_one
  have hae := (fejerMean_eLpNorm_eq_iff N (integrable_cosineTestFn a k)
    (Filter.Eventually.of_forall fun θ ↦ (cosineTestFn_pos ha k θ).le) hs hp).mp
    (heq.trans h1.symm)
  rw [h1] at hae
  set c := a * (1 - (k : ℝ) / (N + 1 : ℝ))
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero ha0 ?_
    have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
    linarith [(div_lt_one hN_pos).mpr (by linarith : (k : ℝ) < (N + 1 : ℝ))]
  have hint_zero :
      ∫ θ : AddCircle (2 * Real.pi), (fejerMean N (cosineTestFn a k) θ - 1) ^ 2
        ∂AddCircle.haarAddCircle = 0 := by
    have h0 : (fun θ : AddCircle (2 * Real.pi) ↦ (fejerMean N (cosineTestFn a k) θ - 1) ^ 2) =ᵐ[
        AddCircle.haarAddCircle] fun _ ↦ (0 : ℝ) :=
      hae.mono fun θ hθ ↦ by simp [hθ, Function.const_apply]
    rw [integral_congr_ae h0, integral_zero]
  have hint_pos :
      0 < ∫ θ : AddCircle (2 * Real.pi), (fejerMean N (cosineTestFn a k) θ - 1) ^ 2
        ∂AddCircle.haarAddCircle := by
    have hrewrite :
        (fun θ : AddCircle (2 * Real.pi) ↦ (fejerMean N (cosineTestFn a k) θ - 1) ^ 2) =
        fun θ : AddCircle (2 * Real.pi) ↦
          c ^ 2 * ((fourier (T := 2 * Real.pi) (k : ℤ) θ).re *
            (fourier (T := 2 * Real.pi) (k : ℤ) θ).re) := by
      ext θ
      rw [fejerMean_cosineTestFn_of_le a hk1 hkN θ]
      dsimp only [c]
      ring
    rw [hrewrite, integral_const_mul, integral_fourier_re_mul_re hk1 hk1]
    simp only [↓reduceIte]
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
    linarith
  linarith

/-- **Example (`\label{ex:fejer}`, equality in both norm and entropy inequalities for `k > N`)**. -/
theorem fejerMean_cosineTestFn_eq_of_gt (a : ℝ) {k N : ℕ} (hkN : N < k) {p : ℝ} (hp : 1 ≤ p) :
    (eLpNorm (fejerMean N (cosineTestFn a k)) (ENNReal.ofReal p)
      AddCircle.haarAddCircle).toReal = 1 ∧
    ∫ θ, fejerMean N (cosineTestFn a k) θ *
      Real.log (fejerMean N (cosineTestFn a k) θ) ∂AddCircle.haarAddCircle = 0 := by
  have hfn : fejerMean N (cosineTestFn a k) = fun _ ↦ (1 : ℝ) :=
    funext (fejerMean_cosineTestFn_of_gt a hkN)
  rw [hfn]
  have hp_pos : 0 < p := by linarith
  refine ⟨?_, by simp⟩
  rw [eLpNorm_const (1 : ℝ) (ENNReal.ofReal_pos.mpr hp_pos).ne'
    (inferInstance : NeZero (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))).out]
  simp

end FejerMeans

end

end

end Papers.arxiv_2609_14359
