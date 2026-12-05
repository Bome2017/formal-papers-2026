/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Sharp bounds for stochastic proximal and projection estimators via radial
   dominance", arXiv:2607.08670, https://arxiv.org/abs/2607.08670. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_08670.AbstractBound

import PaperLib.Geometry.Sphere.Cap
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Sharp Convergence Rate for the Proximal and Projection Estimators

Formalization of the Lasso composite regression example, the sharp proximal convergence rate and
asymptotic optimality for weakly convex potentials, the stochastic projection estimator corollary,
and the zero-partition counterexample to the unguarded general proximal reduction from Gonzalo
Contador, Pedro Pérez-Aros, and Emilio Vilches, *Sharp bounds for stochastic proximal and
projection estimators via radial dominance* (`arXiv:2607.08670`,
`Rate.tex`, standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2607.08670».norm_proxEstimator_sub_proximalOp_le_of_weakConvex`,
  `Papers.«arxiv-2607.08670».exists_sharp_weakConvex_proxEstimator`.
- `Papers.«arxiv-2607.08670».norm_projEstimator_sub_nearestPointProj_le`,
  `Papers.«arxiv-2607.08670».exists_sharp_projEstimator`.
- `Papers.«arxiv-2607.08670».lassoObjective`, `lassoObjective_def`, `lassoObjective_apply`,
  `isProperPotential_lassoObjective`, `lowerSemicontinuous_lassoObjective`,
  `isWeakConvexEReal_zero_lassoObjective`, `nonempty_interior_dom_lassoObjective`,
  `isStronglyConvexWith_proxEnergy_lassoObjective`,
  `norm_proxEstimator_sub_proximalOp_lassoObjective_le`.
- `Papers.«arxiv-2607.08670».erratum_general_theorem_zero_partition`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670`):

- Lasso composite regression example (Section 4, lines 825–842):
  `lassoObjective`, `isProperPotential_lassoObjective`, `lowerSemicontinuous_lassoObjective`,
  `isWeakConvexEReal_zero_lassoObjective`, `nonempty_interior_dom_lassoObjective`,
  `isStronglyConvexWith_proxEnergy_lassoObjective`,
  `norm_proxEstimator_sub_proximalOp_lassoObjective_le`.
- `\label{convergence}` (`\label{weakly-convex}`, Section 5, lines 908–973):
  `norm_proxEstimator_sub_proximalOp_le_of_weakConvex` (generalized to arbitrary `ρ : ℝ` with
  `ρ * lam < 1` so strongly convex objectives with `ρ < 0` are covered uniformly),
  `exists_sharp_weakConvex_proxEstimator`.
- Projection estimator corollary (Section 5, lines 975–1036):
  `norm_projEstimator_sub_nearestPointProj_le`, `exists_sharp_projEstimator`.

## Formalization notes

- `\label{general-theorem}` (Section 4, lines 753–788): omitting positivity of the proximal Gibbs
  partition integral (`0 < gibbsPartition (proxEnergy f lam x) δ`, ensured for instance when
  `dom f` has nonempty interior) leaves the normalizing denominator of `m_δ(x; f)` equal to zero.
  For any `p₀ : E`, taking `f = VariationalAnalysis.charIndicator {p₀}` at `x = p₀` satisfies
  every stated hypothesis of `\label{general-theorem}` (`f` is proper, lower semicontinuous, and
  convex, `p = p₀` is the unique proximal point, and the reduced energy `G = charIndicator {0}` is
  radially `(lam⁻¹ / 2) r²`-dominated), yet `gibbsPartition (proxEnergy f lam p₀) δ = 0`, the
  Gaussian denominator `∫ y, gibbsWeight f δ y ∂(isotropicGaussian E p₀ (δ * lam))` vanishes, and
  `gibbsMeasure (proxEnergy f lam p₀) δ` is not a probability measure
  (`erratum_general_theorem_zero_partition`).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_08670

/-! ### Private Helpers for Reduced Strong Convexity and Cone Sharpness -/

section PrivateHelpers

private lemma isStronglyConvexWith_translate_sub_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {F : E → EReal}
    (hF : VariationalAnalysis.IsStronglyConvexWith μ F) (p : E) (c : ℝ) :
    VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ F (p + z) - (c : EReal)) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff] at hF ⊢
  set H : E → EReal := fun w ↦ F w - (((μ / 2) * ‖w‖ ^ 2 : ℝ) : EReal)
  have hH_tr : Convex ℝ {q : E × ℝ | (fun z ↦ H (p + z)) q.1 ≤ (q.2 : EReal)} := by
    have heq : {q : E × ℝ | (fun z ↦ H (p + z)) q.1 ≤ (q.2 : EReal)} =
        (fun q : E × ℝ ↦ (p, (0 : ℝ)) + q) ⁻¹' {q : E × ℝ | H q.1 ≤ (q.2 : EReal)} := by
      ext ⟨z, r⟩
      simp
    rw [heq]
    exact hF.translate_preimage_right (p, (0 : ℝ))
  have hrew : ∀ (z : E) (r : ℝ),
      ((F (p + z) - (c : EReal)) - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤ (r : EReal)) ↔
        ((fun w ↦ H (p + w)) z +
          ((innerₗ E z (μ • p) + (μ / 2 * ‖p‖ ^ 2 - c) : ℝ) : EReal) ≤ (r : EReal)) := by
    intro z r
    have hnorm : ‖p + z‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, z⟫ + ‖z‖ ^ 2 := norm_add_sq_real p z
    have hquad : -c - (μ / 2) * ‖z‖ ^ 2 =
        -((μ / 2) * ‖p + z‖ ^ 2) + (innerₗ E z (μ • p) + (μ / 2 * ‖p‖ ^ 2 - c)) := by
      rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm p z, hnorm]
      ring
    have heq : (F (p + z) - (c : EReal)) - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) =
        (fun w ↦ H (p + w)) z +
          ((innerₗ E z (μ • p) + (μ / 2 * ‖p‖ ^ 2 - c) : ℝ) : EReal) := by
      simp only [H, sub_eq_add_neg, add_assoc]
      rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add]
      congr 2
    rw [heq]
  convert (TauCeti.convex_epigraph_add_affine_iff (innerₗ E) (μ • p) (μ / 2 * ‖p‖ ^ 2 - c)
    (f := fun z ↦ H (p + z))).mpr hH_tr using 1
  ext ⟨z, r⟩
  exact hrew z r

private lemma convex_coneCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) {α : ℝ} (hcos : 0 ≤ Real.cos α) : Convex ℝ (coneCap v α) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb _
  rw [mem_coneCap] at hz₁ hz₂ ⊢
  calc ‖a • z₁ + b • z₂‖ * Real.cos α
      ≤ (‖a • z₁‖ + ‖b • z₂‖) * Real.cos α :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) hcos
    _ = a * (‖z₁‖ * Real.cos α) + b * (‖z₂‖ * Real.cos α) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        ring
    _ ≤ a * ⟪z₁, v⟫ + b * ⟪z₂, v⟫ :=
        add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
    _ = ⟪a • z₁ + b • z₂, v⟫ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

private def shiftedConeCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) (α : ℝ) : Set E :=
  {y : E | y - x ∈ coneCap v α}

private lemma mem_shiftedConeCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x v : E} {α : ℝ} {y : E} :
    y ∈ shiftedConeCap x v α ↔ y - x ∈ coneCap v α :=
  Iff.rfl

private lemma self_mem_shiftedConeCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) (α : ℝ) : x ∈ shiftedConeCap x v α := by
  rw [mem_shiftedConeCap, sub_self]
  exact zero_mem_coneCap v α

private lemma isClosed_shiftedConeCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) (α : ℝ) : IsClosed (shiftedConeCap x v α) :=
  (isClosed_coneCap v α).preimage (continuous_id.sub continuous_const)

private lemma convex_shiftedConeCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) {α : ℝ} (hcos : 0 ≤ Real.cos α) : Convex ℝ (shiftedConeCap x v α) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_shiftedConeCap] at hy₁ hy₂ ⊢
  have hsub : (a • y₁ + b • y₂) - x = a • (y₁ - x) + b • (y₂ - x) := by
    calc (a • y₁ + b • y₂) - x
        = (a • y₁ + b • y₂) - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y₁ - x) + b • (y₂ - x) := by rw [add_smul]; module
  rw [hsub]
  exact convex_coneCap v hcos hy₁ hy₂ ha hb hab

private lemma nonempty_interior_shiftedConeCap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) (v : Metric.sphere (0 : E) 1)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    (interior (shiftedConeCap x (v : E) α)).Nonempty := by
  set U : Set E := {y : E | ‖y - x‖ * Real.cos α < ⟪y - x, (v : E)⟫}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_id.sub continuous_const).norm.mul continuous_const)
      ((continuous_id.sub continuous_const).inner continuous_const)
  have hU_sub : U ⊆ shiftedConeCap x (v : E) α := fun y hy ↦ by
    rw [mem_shiftedConeCap, mem_coneCap]
    exact le_of_lt hy
  have hcos_lt : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
      ⟨hα.1.le, hα.2.le.trans (half_le_self Real.pi_pos.le)⟩ hα.1
  have hmem : x + (v : E) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, add_sub_cancel_left, norm_eq_of_mem_sphere v, one_mul,
      real_inner_self_eq_norm_sq, one_pow]
    exact hcos_lt
  exact ⟨x + (v : E), interior_maximal hU_sub hU_open hmem⟩

private lemma measurable_gibbsWeight_of_lsc' {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {G : X → EReal} {δ : ℝ} (hlsc : LowerSemicontinuous G) :
    Measurable (gibbsWeight G δ) := by
  have hm : Measurable (fun z ↦ -(((δ⁻¹ : ℝ) : EReal) * G z)) :=
    (Measurable.const_mul hlsc.measurable ((δ⁻¹ : ℝ) : EReal)).neg
  rw [gibbsWeight_def]
  exact (EReal.exp_monotone.measurable.comp hm).ennreal_toReal

private lemma coneCap_zero_gibbsWeight_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (v : Metric.sphere (0 : E) 1) (α : ℝ) {r : ℝ} (hr : 0 < r) (ω : Metric.sphere (0 : E) 1) :
    gibbsWeight (fun z : E ↦ (ψ ‖z‖ : EReal) +
      VariationalAnalysis.charIndicator (coneCap (v : E) α) z) δ (r • (ω : E)) =
      (Metric.closedSphericalCap (v : E) (Real.cos α)).indicator
        (fun _ ↦ Real.exp (-ψ r / δ)) ω := by
  set G : E → EReal := fun z ↦
    (ψ ‖z‖ : EReal) + VariationalAnalysis.charIndicator (coneCap (v : E) α) z
  have hnorm : ‖r • (ω : E)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere ω, mul_one]
  have hmem_iff : r • (ω : E) ∈ coneCap (v : E) α ↔
      ω ∈ Metric.closedSphericalCap (v : E) (Real.cos α) := by
    rw [mem_coneCap, Metric.mem_closedSphericalCap, hnorm, real_inner_smul_left]
    exact mul_le_mul_iff_right₀ hr
  by_cases hω : ω ∈ Metric.closedSphericalCap (v : E) (Real.cos α)
  · have hc : r • (ω : E) ∈ coneCap (v : E) α := hmem_iff.mpr hω
    have hGval : G (r • (ω : E)) = (ψ r : EReal) := by
      simp only [G, hnorm, VariationalAnalysis.charIndicator_of_mem hc, add_zero]
    rw [Set.indicator_of_mem hω,
      gibbsWeight_eq_exp_neg_div (by rw [hGval]; exact EReal.coe_ne_top _)
        (by rw [hGval]; exact EReal.coe_ne_bot _) δ,
      hGval, EReal.toReal_coe]
  · have hc : r • (ω : E) ∉ coneCap (v : E) α := fun h ↦ hω (hmem_iff.mp h)
    have hGval : G (r • (ω : E)) = ⊤ := by
      simp only [G, VariationalAnalysis.charIndicator_of_notMem hc]
      exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)
    rw [Set.indicator_of_notMem hω, gibbsWeight_eq_zero_of_eq_top hδ hGval]

private lemma coneCap_gibbsBarycenter_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {ψ : ℝ → ℝ} {δ : ℝ}
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (v : Metric.sphere (0 : E) 1)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    let G : E → EReal := fun z ↦
      (ψ ‖z‖ : EReal) + VariationalAnalysis.charIndicator (coneCap (v : E) α) z
    LowerSemicontinuous G ∧
      G 0 = 0 ∧
      IsRadialDominated ψ G ∧
      0 < gibbsPartition G δ ∧
      Real.cos α * (∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ)) ≤
        ‖gibbsBarycenter G δ‖ := by
  intro G
  have hδ := hψ.delta_pos
  have hG₀ : G 0 = 0 := by simp [G, hψ.2.2.1]
  have hG_lsc : LowerSemicontinuous G := by
    have hcont : Continuous (fun z : E ↦ ψ ‖z‖) :=
      hψ.continuousOn.comp_continuous continuous_norm norm_nonneg
    have hlsc_ind : LowerSemicontinuous (VariationalAnalysis.charIndicator (coneCap (v : E) α)) :=
      VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_coneCap (v : E) α)
    have heq : G = fun z : E ↦
        VariationalAnalysis.charIndicator (coneCap (v : E) α) z + (ψ ‖z‖ : EReal) :=
      funext fun z ↦ add_comm _ _
    rw [heq]
    exact lowerSemicontinuous_add_continuous_coe hlsc_ind hcont
  have hG_dom : IsRadialDominated ψ G := by
    have hbase : IsRadialDominated ψ (fun z : E ↦ (ψ ‖z‖ : EReal)) := by
      intro ω hω r₁ r₂ hr₁ hr₁₂
      have h₁ : ‖r₁ • ω‖ = r₁ := by rw [norm_smul, Real.norm_of_nonneg hr₁, hω, mul_one]
      have h₂ : ‖r₂ • ω‖ = r₂ := by
        rw [norm_smul, Real.norm_of_nonneg (hr₁.trans hr₁₂), hω, mul_one]
      dsimp only
      rw [h₁, h₂, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    exact hbase.add_charIndicator (starConvex_coneCap (v : E) α)
  set S_α : Set (Metric.sphere (0 : E) 1) := Metric.closedSphericalCap (v : E) (Real.cos α)
  set c_α : ℝ := ((volume : Measure E).toSphere S_α).toReal
  have hc_pos : 0 < c_α := by
    have hcos_lt : Real.cos α < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
        ⟨hα.1.le, hα.2.le.trans (half_le_self Real.pi_pos.le)⟩ hα.1
    have hv_mem : v ∈ Metric.openSphericalCap (v : E) (Real.cos α) := by
      rw [Metric.mem_openSphericalCap, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v,
        one_pow]
      exact hcos_lt
    have hpos_open :
        0 < (volume : Measure E).toSphere (Metric.openSphericalCap (v : E) (Real.cos α)) :=
      (Metric.isOpen_openSphericalCap (v : E) (Real.cos α)).measure_pos _ ⟨v, hv_mem⟩
    have hle : (volume : Measure E).toSphere (Metric.openSphericalCap (v : E) (Real.cos α)) ≤
        (volume : Measure E).toSphere S_α :=
      measure_mono (Metric.openSphericalCap_subset_closedSphericalCap _ _)
    exact ENNReal.toReal_pos (hpos_open.trans_le hle).ne' (measure_ne_top _ _)
  have hs_meas : MeasurableSet S_α := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have havg_eval : ∀ {r : ℝ}, 0 < r → sphereAverage G δ r = c_α * Real.exp (-ψ r / δ) :=
    fun {r} hr ↦ by
    rw [sphereAverage_apply]
    have hfun : (fun ω : Metric.sphere (0 : E) 1 ↦ gibbsWeight G δ (r • (ω : E))) =
        S_α.indicator (fun _ ↦ Real.exp (-ψ r / δ)) :=
      funext fun ω ↦ coneCap_zero_gibbsWeight_eq hδ v α hr ω
    rw [hfun, integral_indicator hs_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
  have hZ_eq : gibbsPartition G δ = c_α * comparisonMass (Module.finrank ℝ E) δ ψ := by
    rw [gibbsPartition_eq_integral_Ioi_sphereAverage hG_lsc hG₀ hψ hG_dom,
      comparisonMass_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [havg_eval (mem_Ioi.mp hr)]
    ring
  have hZ_pos : 0 < gibbsPartition G δ := by
    rw [hZ_eq]
    exact mul_pos hc_pos (comparisonMass_pos hψ)
  have hid_int : Integrable (fun z : E ↦ z) (gibbsMeasure G δ) :=
    integrable_id_gibbsMeasure_of_isRadialDominated hG_lsc hG₀ hψ hG_dom hZ_pos
  have hinner_eq : ⟪gibbsBarycenter G δ, (v : E)⟫ =
      (gibbsPartition G δ)⁻¹ * ∫ z : E, gibbsWeight G δ z * ⟪z, (v : E)⟫ ∂volume := by
    rw [gibbsBarycenter_def, real_inner_comm, ← integral_inner hid_int (v : E),
      gibbsMeasure_def, integral_withDensity_eq_integral_toReal_smul
        (((measurable_gibbsWeight_of_lsc' hG_lsc).const_mul _).ennreal_ofReal)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : ∀ z : E,
        (ENNReal.ofReal ((gibbsPartition G δ)⁻¹ * gibbsWeight G δ z)).toReal • ⟪(v : E), z⟫ =
          (gibbsPartition G δ)⁻¹ * (gibbsWeight G δ z * ⟪z, (v : E)⟫) := fun z ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal
        (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (gibbsWeight_nonneg G δ z)),
        real_inner_comm (v : E) z, mul_assoc]
    exact (integral_congr_ae (.of_forall hpt)).trans (integral_const_mul _ _)
  have hwt_le : ∀ z : E, gibbsWeight G δ z ≤ Real.exp (-ψ ‖z‖ / δ) := fun z ↦ by
    rcases eq_or_ne (G z) ⊤ with htop | htop
    · rw [gibbsWeight_eq_zero_of_eq_top hδ htop]
      exact (Real.exp_pos _).le
    · have hle : (ψ ‖z‖ : EReal) ≤ G z := hG_dom.coe_le_of_zero hG₀ hψ.2.2.1 z
      have hbot : G z ≠ ⊥ := fun hb ↦ (EReal.bot_lt_coe (ψ ‖z‖)).not_ge (hb ▸ hle)
      rw [gibbsWeight_eq_exp_neg_div htop hbot δ]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hδ.le)
      exact neg_le_neg (EReal.coe_le_coe_iff.mp (hle.trans_eq (EReal.coe_toReal htop hbot).symm))
  have hint_env : Integrable (fun z : E ↦ ‖z‖ * Real.exp (-ψ ‖z‖ / δ)) volume := by
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure E))
      (f := fun r ↦ r * Real.exp (-ψ r / δ))]
    have hpow : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (Module.finrank ℝ E - 1) • (r * Real.exp (-ψ r / δ)) =
          r ^ Module.finrank ℝ E * Real.exp (-ψ r / δ) := fun r _ ↦ by
      rw [smul_eq_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel Module.finrank_pos]
    exact hψ.integrableOn_pow_exp_neg.congr_fun (fun r hr ↦ (hpow r hr).symm) measurableSet_Ioi
  have hwt_inner_int : Integrable (fun z : E ↦ gibbsWeight G δ z * ⟪z, (v : E)⟫) volume := by
    have hm : Measurable (fun z : E ↦ gibbsWeight G δ z * ⟪z, (v : E)⟫) :=
      (measurable_gibbsWeight_of_lsc' hG_lsc).mul (continuous_id.inner continuous_const).measurable
    refine hint_env.mono' hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsWeight_nonneg G δ z), mul_comm]
    have hcs : |⟪z, (v : E)⟫| ≤ ‖z‖ := by
      simpa [norm_eq_of_mem_sphere v] using abs_real_inner_le_norm z (v : E)
    exact mul_le_mul hcs (hwt_le z) (gibbsWeight_nonneg G δ z) (norm_nonneg z)
  have hslice_lb : ∀ {r : ℝ}, 0 < r →
      c_α * Real.cos α * (r * Real.exp (-ψ r / δ)) ≤
        ∫ ω : Metric.sphere (0 : E) 1,
          gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫ ∂(volume : Measure E).toSphere :=
    fun {r} hr ↦ by
    have hfun : (fun ω : Metric.sphere (0 : E) 1 ↦
          gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫) =
        S_α.indicator (fun ω ↦ (Real.exp (-ψ r / δ) * r) * ⟪(ω : E), (v : E)⟫) := by
      ext ω
      rw [coneCap_zero_gibbsWeight_eq hδ v α hr ω]
      by_cases hω : ω ∈ S_α
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, real_inner_smul_left]
        ring
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
    rw [hfun, integral_indicator hs_meas]
    have : CompactSpace (Metric.sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
    have hfun_int : IntegrableOn (fun ω : Metric.sphere (0 : E) 1 ↦
        (Real.exp (-ψ r / δ) * r) * ⟪(ω : E), (v : E)⟫) S_α (volume : Measure E).toSphere :=
      ((continuous_const.mul (continuous_subtype_val.inner
        continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hle := setIntegral_mono_on (integrable_const _).integrableOn hfun_int hs_meas fun ω hω ↦
      mul_le_mul_of_nonneg_left (Metric.mem_closedSphericalCap.mp hω)
        (mul_nonneg (Real.exp_pos _).le hr.le)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    exact (by ring : c_α * Real.cos α * (r * Real.exp (-ψ r / δ)) =
      c_α * ((Real.exp (-ψ r / δ) * r) * Real.cos α)).trans_le hle
  have hint_rhs : IntegrableOn
      (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) *
        ∫ ω : Metric.sphere (0 : E) 1,
          gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫ ∂(volume : Measure E).toSphere)
      (Ioi 0) := by
    have hm_prod : Measurable (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
        gibbsWeight G δ (p.1 • (p.2 : E)) * ⟪p.1 • (p.2 : E), (v : E)⟫) :=
      ((measurable_gibbsWeight_of_lsc' hG_lsc).comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable).mul
        (((continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).inner
          continuous_const).measurable)
    refine (hψ.integrableOn_pow_exp_neg.const_mul (sphereSurfaceArea E)).mono'
      ((measurable_id.pow_const _).mul
        hm_prod.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _)]
    have hsph_bound :
        |∫ ω : Metric.sphere (0 : E) 1,
          gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫ ∂(volume : Measure E).toSphere| ≤
          sphereSurfaceArea E * (r * Real.exp (-ψ r / δ)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ ω : Metric.sphere (0 : E) 1,
            ‖gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫‖
              ∂(volume : Measure E).toSphere
          ≤ ∫ _ : Metric.sphere (0 : E) 1,
              r * Real.exp (-ψ r / δ) ∂(volume : Measure E).toSphere := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsWeight_nonneg G δ _), mul_comm]
            have hn : ‖r • (ω : E)‖ = r := by
              rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere ω, mul_one]
            have hcs : |⟪r • (ω : E), (v : E)⟫| ≤ r := by
              simpa [hn, norm_eq_of_mem_sphere v] using
                abs_real_inner_le_norm (r • (ω : E)) (v : E)
            have hgw_le : gibbsWeight G δ (r • (ω : E)) ≤ Real.exp (-ψ r / δ) := by
              simpa [hn] using hwt_le (r • (ω : E))
            exact mul_le_mul hcs hgw_le (gibbsWeight_nonneg G δ _) hr_pos.le
        _ = sphereSurfaceArea E * (r * Real.exp (-ψ r / δ)) := by
            rw [integral_const, smul_eq_mul, sphereSurfaceArea_def, Measure.real_def]
    have hp : r ^ (Module.finrank ℝ E - 1) * r = r ^ Module.finrank ℝ E := by
      rw [← pow_succ, Nat.sub_add_cancel Module.finrank_pos]
    calc r ^ (Module.finrank ℝ E - 1) *
          |∫ ω : Metric.sphere (0 : E) 1,
            gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫ ∂(volume : Measure E).toSphere|
        ≤ r ^ (Module.finrank ℝ E - 1) * (sphereSurfaceArea E * (r * Real.exp (-ψ r / δ))) :=
          mul_le_mul_of_nonneg_left hsph_bound (pow_nonneg hr_pos.le _)
      _ = sphereSurfaceArea E * ((r ^ (Module.finrank ℝ E - 1) * r) * Real.exp (-ψ r / δ)) := by
          ring
      _ = sphereSurfaceArea E * (r ^ Module.finrank ℝ E * Real.exp (-ψ r / δ)) := by rw [hp]
  have hmono_Ioi := setIntegral_mono_on
    (hψ.integrableOn_pow_exp_neg.const_mul (c_α * Real.cos α)) hint_rhs measurableSet_Ioi
    fun r hr ↦ by
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hp : r ^ (Module.finrank ℝ E - 1) * r = r ^ Module.finrank ℝ E := by
        rw [← pow_succ, Nat.sub_add_cancel Module.finrank_pos]
      calc c_α * Real.cos α * (r ^ Module.finrank ℝ E * Real.exp (-ψ r / δ))
          = r ^ (Module.finrank ℝ E - 1) * (c_α * Real.cos α * (r * Real.exp (-ψ r / δ))) := by
            rw [← hp]; ring
        _ ≤ r ^ (Module.finrank ℝ E - 1) * ∫ ω : Metric.sphere (0 : E) 1,
              gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫
                ∂(volume : Measure E).toSphere :=
            mul_le_mul_of_nonneg_left (hslice_lb hr_pos) (pow_nonneg hr_pos.le _)
  have hpol := TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hwt_inner_int
  simp only [smul_eq_mul] at hpol
  rw [← hpol, integral_const_mul] at hmono_Ioi
  have hinner_lb :
      Real.cos α * ∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ) ≤
        ⟪gibbsBarycenter G δ, (v : E)⟫ := by
    rw [integral_id_comparisonRadialMeasure (Nat.succ_le_of_lt Module.finrank_pos) hψ,
      hinner_eq, hZ_eq, ← comparisonMass_def]
    have hmul := mul_le_mul_of_nonneg_left hmono_Ioi (inv_nonneg.mpr hZ_pos.le)
    rw [hZ_eq] at hmul
    refine le_trans (le_of_eq ?_) hmul
    field_simp [hc_pos.ne']
  have hcs_ub : ⟪gibbsBarycenter G δ, (v : E)⟫ ≤ ‖gibbsBarycenter G δ‖ := by
    simpa [norm_eq_of_mem_sphere v] using real_inner_le_norm (gibbsBarycenter G δ) (v : E)
  exact ⟨hG_lsc, hG₀, hG_dom, hZ_pos, hinner_lb.trans hcs_ub⟩

private def weakConvexConePotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ) (x v : E) (α : ℝ) (y : E) : EReal :=
  ((-(ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (shiftedConeCap x v α) y

private lemma weakConvexConePotential_props {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {ρ δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E)
    (v : Metric.sphere (0 : E) 1) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    let f := weakConvexConePotential ρ x (v : E) α
    VariationalAnalysis.IsProperPotential f ∧
      LowerSemicontinuous f ∧
      IsWeakConvexEReal ρ f ∧
      (interior {y : E | f y ≠ ⊤}).Nonempty ∧
      VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x = x ∧
      Real.cos α * (Real.sqrt (2 * δ / (lam⁻¹ - ρ)) *
          Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) ≤
        ‖proxEstimator f δ lam x - VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x‖ := by
  intro f
  set C : Set E := shiftedConeCap x (v : E) α
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩
  have hC_closed : IsClosed C := isClosed_shiftedConeCap x (v : E) α
  have hC_conv : Convex ℝ C := convex_shiftedConeCap x (v : E) hcos_pos.le
  have hC_self : x ∈ C := self_mem_shiftedConeCap x (v : E) α
  have hprop : VariationalAnalysis.IsProperPotential f := by
    refine ⟨fun y ↦ ?_, x, ?_⟩
    · dsimp only [f, weakConvexConePotential]
      exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _)
        (le_add_of_nonneg_right (VariationalAnalysis.charIndicator_nonneg _ _)))
    · dsimp only [f, weakConvexConePotential]
      rw [VariationalAnalysis.charIndicator_of_mem hC_self, add_zero]
      exact EReal.coe_ne_top _
  have hlsc : LowerSemicontinuous f := by
    have heq : f = fun y ↦ VariationalAnalysis.charIndicator C y +
        ((-(ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) :=
      funext fun y ↦ add_comm _ _
    rw [heq]
    exact lowerSemicontinuous_add_continuous_coe
      (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hC_closed)
      (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2))
  have hwc : IsWeakConvexEReal ρ f := by
    rw [isWeakConvexEReal_iff_convex_epigraph_add]
    have hrew : ∀ (y : E) (r : ℝ),
        (f y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) ≤ (r : EReal)) ↔
          (VariationalAnalysis.charIndicator C y +
            ((innerₗ E y (ρ • x) + (-(ρ / 2) * ‖x‖ ^ 2) : ℝ) : EReal) ≤ (r : EReal)) := by
      intro y r
      have hquad : -(ρ / 2) * ‖y - x‖ ^ 2 + ρ / 2 * ‖y‖ ^ 2 =
          innerₗ E y (ρ • x) + (-(ρ / 2) * ‖x‖ ^ 2) := by
        rw [innerₗ_apply_apply, norm_sub_sq_real y x, real_inner_smul_right,
          real_inner_comm x y]
        ring
      by_cases hy : y ∈ C
      · dsimp only [f, weakConvexConePotential]
        rw [VariationalAnalysis.charIndicator_of_mem hy, add_zero, zero_add,
          ← EReal.coe_add, hquad]
      · dsimp only [f, weakConvexConePotential]
        rw [VariationalAnalysis.charIndicator_of_notMem hy,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_coe, EReal.top_add_coe]
    have hconv_ind : Convex ℝ {q : E × ℝ | VariationalAnalysis.charIndicator C q.1 ≤ q.2} :=
      VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hC_conv
    convert (TauCeti.convex_epigraph_add_affine_iff (innerₗ E) (ρ • x) (-(ρ / 2) * ‖x‖ ^ 2)
      (f := VariationalAnalysis.charIndicator C)).mpr hconv_ind using 1
    ext ⟨y, r⟩
    exact hrew y r
  have hdom_eq : {y : E | f y ≠ ⊤} = C := by
    ext y
    rw [Set.mem_ofPred_eq]
    dsimp only [f, weakConvexConePotential]
    by_cases hy : y ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hy, add_zero]
      exact iff_of_true (EReal.coe_ne_top _) hy
    · rw [VariationalAnalysis.charIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact iff_of_false (fun h ↦ h rfl) hy
  have hint : (interior {y : E | f y ≠ ⊤}).Nonempty := by
    rw [hdom_eq]
    exact nonempty_interior_shiftedConeCap x v hα
  set μ : ℝ := lam⁻¹ - ρ
  have hμ : 0 < μ := by
    have h1 : ρ * lam < lam⁻¹ * lam := by rw [inv_mul_cancel₀ hlam.ne']; exact hrho
    exact sub_pos.mpr (lt_of_mul_lt_mul_right h1 hlam.le)
  have hproxE : ∀ y : E, proxEnergy f lam x y =
      (((μ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) + VariationalAnalysis.charIndicator C y := by
    intro y
    rw [proxEnergy_apply]
    have hquad : -(ρ / 2) * ‖y - x‖ ^ 2 + ‖x - y‖ ^ 2 / (2 * lam) = (μ / 2) * ‖y - x‖ ^ 2 := by
      rw [norm_sub_rev x y]
      dsimp only [μ]
      field_simp [hlam.ne']
      ring
    by_cases hy : y ∈ C
    · dsimp only [f, weakConvexConePotential]
      rw [VariationalAnalysis.charIndicator_of_mem hy, add_zero, add_zero,
        ← EReal.coe_add, hquad]
    · dsimp only [f, weakConvexConePotential]
      rw [VariationalAnalysis.charIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_coe,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hx_res : x ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x := by
    let lam_nn : ℝ≥0 := ⟨lam, hlam.le⟩
    have hlam_nn : (0 : ℝ≥0) < lam_nn := hlam
    change x ∈ TauCeti.moreauYosidaResolvent f lam_nn x
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro y
    simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam_nn, dist_eq_norm]
    change proxEnergy f lam x x ≤ proxEnergy f lam x y
    rw [hproxE x, hproxE y, sub_self, norm_zero, sq, mul_zero, mul_zero, EReal.coe_zero, zero_add,
      VariationalAnalysis.charIndicator_of_mem hC_self]
    exact add_nonneg (EReal.coe_nonneg.mpr (by positivity))
      (VariationalAnalysis.charIndicator_nonneg C y)
  have hprox_eq : VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x = x := by
    have hsing := moreauYosidaResolvent_eq_singleton_proximalOp_of_weakConvex
      hprop hlsc hwc hlam hrho x
    rw [hsing, Set.mem_singleton_iff] at hx_res
    exact hx_res.symm
  set ψ : ℝ → ℝ := fun r ↦ (μ / 2) * r ^ 2
  have hn_pos : 1 ≤ Module.finrank ℝ E := Nat.succ_le_of_lt Module.finrank_pos
  have hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ :=
    isAdmissibleRadial_half_mul_sq hn_pos hδ hμ
  obtain ⟨_, _, hG_dom, _, hcone_lb⟩ := coneCap_gibbsBarycenter_lower_bound hψ v hα
  have hred_eq : (fun z : E ↦
      proxEnergy f lam x (x + z) - ((proxEnergy f lam x x).toReal : EReal)) =
      fun z : E ↦ (ψ ‖z‖ : EReal) + VariationalAnalysis.charIndicator (coneCap (v : E) α) z := by
    ext z
    have h0 : proxEnergy f lam x x = 0 := by
      rw [hproxE x, sub_self, norm_zero, sq, mul_zero, mul_zero, EReal.coe_zero, zero_add,
        VariationalAnalysis.charIndicator_of_mem hC_self]
    have hmem : x + z ∈ C ↔ z ∈ coneCap (v : E) α := by
      rw [mem_shiftedConeCap, add_sub_cancel_left]
    rw [h0, EReal.toReal_zero, EReal.coe_zero, sub_zero, hproxE (x + z), add_sub_cancel_left]
    by_cases hz : z ∈ coneCap (v : E) α
    · rw [VariationalAnalysis.charIndicator_of_mem (hmem.mpr hz),
        VariationalAnalysis.charIndicator_of_mem hz]
    · rw [VariationalAnalysis.charIndicator_of_notMem (mt hmem.mp hz),
        VariationalAnalysis.charIndicator_of_notMem hz]
  have hZ_prox : 0 < gibbsPartition (proxEnergy f lam x) δ :=
    gibbsPartition_proxEnergy_pos_of_nonempty_interior hprop hlsc hwc hint hδ hlam hrho x
  have hbary : proxEstimator f δ lam x - x =
      gibbsBarycenter (fun z : E ↦
        (ψ ‖z‖ : EReal) + VariationalAnalysis.charIndicator (coneCap (v : E) α) z) δ := by
    rw [proxEstimator_sub_eq_gibbsBarycenter hprop hlsc hlam hx_res hψ
      (hred_eq.symm ▸ hG_dom) hZ_prox, hred_eq]
  have hmean : ∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ) =
      Real.sqrt (2 * δ / μ) *
        Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
    have hrpow := integral_id_comparisonRadialMeasure_rpow hn_pos hδ hμ one_lt_two
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hrpow
    exact hrpow
  refine ⟨hprop, hlsc, hwc, hint, hprox_eq, ?_⟩
  rw [hprox_eq, hbary]
  simpa only [hmean] using hcone_lb

end PrivateHelpers

/-! ### Weakly Convex Proximal Convergence Rate and Asymptotic Sharpness -/

section WeakConvexConvergenceRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Sharp upper bound on the Euclidean approximation error between the stochastic barycentric
proximal estimator `proxEstimator f δ lam x` and the exact proximal point
`VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x` for any proper, lower semicontinuous,
`ρ`-weakly convex extended-real potential (`ρ : ℝ`, `0 < lam`, `ρ * lam < 1`, `0 < δ`) whose
effective domain has nonempty interior. -/
theorem norm_proxEstimator_sub_proximalOp_le_of_weakConvex [Nontrivial E] {ρ δ lam : ℝ}
    {f : E → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hwc : IsWeakConvexEReal ρ f)
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) (hδ : 0 < δ) (hlam : 0 < lam)
    (hrho : ρ * lam < 1) (x : E) :
    ‖proxEstimator f δ lam x - VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x‖ ≤
      Real.sqrt (2 * δ / (lam⁻¹ - ρ)) *
        Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  set μ : ℝ := lam⁻¹ - ρ
  have hμ : 0 < μ := by
    have h1 : ρ * lam < lam⁻¹ * lam := by rw [inv_mul_cancel₀ hlam.ne']; exact hrho
    exact sub_pos.mpr (lt_of_mul_lt_mul_right h1 hlam.le)
  set p : E := VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x
  have hp : p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x :=
    proximalOp_mem_moreauYosidaResolvent_of_weakConvex hprop hlsc hwc hlam hrho x
  set F : E → EReal := proxEnergy f lam x
  have hmin_F : IsMinOn F Set.univ p := by
    have hmin' := (TauCeti.mem_moreauYosidaResolvent_iff_isMinOn).mp hp
    intro y hy
    have h := hmin' hy
    simp only [Set.mem_ofPred_eq,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (τ := (⟨lam, hlam.le⟩ : ℝ≥0)) hlam,
      dist_eq_norm] at h
    exact h
  have hFp_bot : F p ≠ ⊥ := proxEnergy_ne_bot (hprop.ne_bot p) lam x
  have hFp_top : F p ≠ ⊤ := by
    obtain ⟨z₀, hz₀⟩ := hprop.exists_ne_top
    have hz₀_top : F z₀ ≠ ⊤ := by
      dsimp only [F]
      rw [proxEnergy_apply]
      exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _)
    exact ne_top_of_le_ne_top hz₀_top (hmin_F (mem_univ z₀))
  set c : ℝ := (F p).toReal
  set G : E → EReal := fun z ↦ F (p + z) - (c : EReal)
  have hG_sc : VariationalAnalysis.IsStronglyConvexWith μ G :=
    isStronglyConvexWith_translate_sub_coe (hwc.isStronglyConvexWith_proxEnergy hlam x) p c
  have hG_bot : ∀ z : E, G z ≠ ⊥ := fun z ↦ by
    have hFz : F (p + z) ≠ ⊥ := proxEnergy_ne_bot (hprop.ne_bot (p + z)) lam x
    rw [show G z = F (p + z) + ((-c : ℝ) : EReal) by simp [G, sub_eq_add_neg, EReal.coe_neg]]
    simp [hFz]
  have hG₀ : G 0 = 0 := by
    simp only [G, add_zero, c]
    rw [EReal.coe_toReal hFp_top hFp_bot]
    exact EReal.sub_self hFp_top hFp_bot
  have hG_min : IsMinOn G Set.univ 0 := by
    rw [isMinOn_univ_iff, hG₀]
    intro z
    have hle : (c : EReal) ≤ F (p + z) := by
      rw [EReal.coe_toReal hFp_top hFp_bot]
      exact hmin_F (mem_univ (p + z))
    dsimp only [G]
    rcases eq_or_ne (F (p + z)) ⊤ with htop | htop
    · rw [htop, EReal.top_sub_coe]
      exact le_top
    · lift F (p + z) to ℝ using ⟨htop, proxEnergy_ne_bot (hprop.ne_bot _) lam x⟩ with s
      rw [← EReal.coe_sub, EReal.coe_nonneg]
      have hs : c ≤ s := EReal.coe_le_coe_iff.mp hle
      linarith
  have hG_dom_sq : IsRadialDominated (fun r ↦ (μ / 2) * r ^ 2) G :=
    isRadialDominated_half_mul_sq_of_isStronglyConvexWith hG_sc hG_bot
      (by rw [hG₀]; exact EReal.zero_ne_top) hG_min
  have hG_dom_rpow : IsRadialDominated (fun r ↦ (μ / (2 : ℝ)) * r ^ (2 : ℝ)) G := by
    simpa only [Real.rpow_two] using hG_dom_sq
  have hZ : 0 < gibbsPartition (proxEnergy f lam x) δ :=
    gibbsPartition_proxEnergy_pos_of_nonempty_interior hprop hlsc hwc hint hδ hlam hrho x
  have hbound := norm_proxEstimator_sub_le_rpow hprop hlsc hδ hlam hμ one_lt_two hp hG_dom_rpow hZ
  rwa [← Real.sqrt_eq_rpow] at hbound

/-- Asymptotic sharpness of the weakly convex proximal estimator bound: for every `ρ : ℝ`,
`0 < δ`, `0 < lam` with `ρ * lam < 1`, `x : E`, and `0 < ε`, there exists a proper, lower
semicontinuous, `ρ`-weakly convex potential `f` whose effective domain has nonempty interior such
that `‖proxEstimator f δ lam x - proximalOp f ⟨lam, hlam.le⟩ x‖` comes within `ε` of the upper
bound. -/
theorem exists_sharp_weakConvex_proxEstimator [Nontrivial E] {ρ δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (hrho : ρ * lam < 1) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E → EReal,
      VariationalAnalysis.IsProperPotential f ∧
      LowerSemicontinuous f ∧
      IsWeakConvexEReal ρ f ∧
      (interior {y : E | f y ≠ ⊤}).Nonempty ∧
      Real.sqrt (2 * δ / (lam⁻¹ - ρ)) *
          Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) - ε <
        ‖proxEstimator f δ lam x - VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x‖ := by
  set M : ℝ := Real.sqrt (2 * δ / (lam⁻¹ - ρ)) *
    Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
    Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
  let v : Metric.sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩
  have hcos_tend : Tendsto (fun α : ℝ ↦ Real.cos α * M) (𝓝[>] 0) (𝓝 M) := by
    simpa only [Real.cos_zero, one_mul] using
      ((Real.continuous_cos.tendsto 0).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  obtain ⟨α, hα_gt, hα_mem⟩ :=
    ((hcos_tend.eventually (Ioi_mem_nhds (a := M - ε) (by linarith))).and
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2))).exists
  obtain ⟨hprop, hlsc, hwc, hint, _, hlb⟩ :=
    weakConvexConePotential_props (ρ := ρ) hδ hlam hrho x v hα_mem
  exact ⟨weakConvexConePotential ρ x (v : E) α, hprop, hlsc, hwc, hint, hα_gt.trans_le hlb⟩

end WeakConvexConvergenceRate

/-! ### Stochastic Projection Estimator Corollary -/

section ProjectionCorollary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Sharp `O(√δ)` upper bound between the conditional-Gaussian projection estimator
`projEstimator C δ x` and the Euclidean metric projection `Metric.nearestPointProj C x` onto a
closed convex set `C` with nonempty interior. -/
theorem norm_projEstimator_sub_nearestPointProj_le [Nontrivial E] {C : Set E} {δ : ℝ}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hint : (interior C).Nonempty)
    (hδ : 0 < δ) (x : E) :
    ‖projEstimator C δ x - Metric.nearestPointProj C x‖ ≤
      Real.sqrt (2 * δ) *
        Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  have hC_ne : C.Nonempty := hint.mono interior_subset
  obtain ⟨z₀, hz₀⟩ := hC_ne
  set f : E → EReal := VariationalAnalysis.charIndicator C
  have hprop : VariationalAnalysis.IsProperPotential f :=
    ⟨VariationalAnalysis.charIndicator_ne_bot C, z₀, by simp [f, hz₀]⟩
  have hlsc : LowerSemicontinuous f :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hC_closed
  have hwc : IsWeakConvexEReal 0 f :=
    (isWeakConvexEReal_zero_iff f).mpr
      (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hC_conv)
  have hdom_eq : {y : E | f y ≠ ⊤} = C := by
    ext y
    by_cases hy : y ∈ C <;> simp [f, hy]
  have hint_f : (interior {y : E | f y ≠ ⊤}).Nonempty := hdom_eq.symm ▸ hint
  have hbound := norm_proxEstimator_sub_proximalOp_le_of_weakConvex
    hprop hlsc hwc hint_f hδ zero_lt_one (by norm_num : (0 : ℝ) * 1 < 1) x
  have hprox_est : proxEstimator f δ 1 x = projEstimator C δ x :=
    proxEstimator_charIndicator_eq_projEstimator hC_closed hδ x
  have hprox_op : VariationalAnalysis.proximalOp f ⟨1, zero_le_one⟩ x =
      Metric.nearestPointProj C x :=
    proximalOp_charIndicator_eq_nearestPointProj ⟨z₀, hz₀⟩ hC_closed hC_conv
      (show (0 : ℝ≥0) < ⟨1, zero_le_one⟩ from zero_lt_one) x
  rw [hprox_est, hprox_op] at hbound
  simpa using hbound

/-- Asymptotic sharpness of the stochastic projection estimator bound: for every `0 < δ`, `x : E`,
and `0 < ε`, there exists a nonempty, closed, convex subset `C ⊆ E` with nonempty interior such
that `‖projEstimator C δ x - Metric.nearestPointProj C x‖` comes within `ε` of the upper bound. -/
theorem exists_sharp_projEstimator [Nontrivial E] {δ : ℝ} (hδ : 0 < δ) (x : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set E,
      C.Nonempty ∧
      IsClosed C ∧
      Convex ℝ C ∧
      (interior C).Nonempty ∧
      Real.sqrt (2 * δ) *
          Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) - ε <
        ‖projEstimator C δ x - Metric.nearestPointProj C x‖ := by
  set M : ℝ := Real.sqrt (2 * δ) *
    Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
    Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
  let v : Metric.sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩
  have hcos_tend : Tendsto (fun α : ℝ ↦ Real.cos α * M) (𝓝[>] 0) (𝓝 M) := by
    simpa only [Real.cos_zero, one_mul] using
      ((Real.continuous_cos.tendsto 0).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  obtain ⟨α, hα_gt, hα_mem⟩ :=
    ((hcos_tend.eventually (Ioi_mem_nhds (a := M - ε) (by linarith))).and
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2))).exists
  set C : Set E := shiftedConeCap x (v : E) α
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα_mem.1], hα_mem.2⟩
  have hC_ne : C.Nonempty := ⟨x, self_mem_shiftedConeCap x (v : E) α⟩
  have hC_closed : IsClosed C := isClosed_shiftedConeCap x (v : E) α
  have hC_conv : Convex ℝ C := convex_shiftedConeCap x (v : E) hcos_pos.le
  have hC_int : (interior C).Nonempty := nonempty_interior_shiftedConeCap x v hα_mem
  obtain ⟨_, _, _, _, _, hlb⟩ :=
    weakConvexConePotential_props (ρ := 0) (lam := 1) hδ zero_lt_one (by norm_num) x v hα_mem
  have hf_eq : weakConvexConePotential 0 x (v : E) α = VariationalAnalysis.charIndicator C := by
    ext y
    simp [weakConvexConePotential, C]
  rw [hf_eq, proxEstimator_charIndicator_eq_projEstimator hC_closed hδ x,
    proximalOp_charIndicator_eq_nearestPointProj hC_ne hC_closed hC_conv
      (show (0 : ℝ≥0) < ⟨1, zero_le_one⟩ from zero_lt_one) x] at hlb
  have hlb' : Real.cos α * M ≤ ‖projEstimator C δ x - Metric.nearestPointProj C x‖ := by
    simpa [M] using hlb
  exact ⟨C, hC_ne, hC_closed, hC_conv, hC_int, hα_gt.trans_le hlb'⟩

end ProjectionCorollary

/-! ### Lasso Composite Regression Example -/

section LassoExample

/-- Extended-real Lasso composite regression objective
`y ↦ (1 / 2) * ‖A y - b‖ ^ 2 + τ * ∑ i, |y i|` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lassoObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EReal :=
  (((1 / 2 : ℝ) * ‖A.toEuclideanLin y - b‖ ^ 2 + τ * ∑ i : Fin n, |y i| : ℝ) : EReal)

/-- Function-level unfolding of `lassoObjective`. -/
theorem lassoObjective_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    lassoObjective A b τ = fun y ↦
      (((1 / 2 : ℝ) * ‖A.toEuclideanLin y - b‖ ^ 2 + τ * ∑ i : Fin n, |y i| : ℝ) : EReal) := by
  rfl

/-- Pointwise evaluation of `lassoObjective`. -/
@[simp, grind =]
theorem lassoObjective_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    lassoObjective A b τ y =
      (((1 / 2 : ℝ) * ‖A.toEuclideanLin y - b‖ ^ 2 + τ * ∑ i : Fin n, |y i| : ℝ) : EReal) := by
  rfl

/-- `lassoObjective A b τ` is a proper extended-real potential. -/
theorem isProperPotential_lassoObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    VariationalAnalysis.IsProperPotential (lassoObjective A b τ) :=
  ⟨fun y ↦ by rw [lassoObjective_apply]; exact EReal.coe_ne_bot _,
    0, by rw [lassoObjective_apply]; exact EReal.coe_ne_top _⟩

/-- `lassoObjective A b τ` is lower semicontinuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem lowerSemicontinuous_lassoObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    LowerSemicontinuous (lassoObjective A b τ) := by
  have hlin_cont : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m)) :=
    A.toEuclideanLin.continuous_of_finiteDimensional
  have hl1_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |y i|) := by
    have hcoord : ∀ i : Fin n, Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ |y i|) :=
      fun i ↦ ((EuclideanSpace.proj i).continuous).abs
    fun_prop
  have hreal_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ‖A.toEuclideanLin y - b‖ ^ 2 + τ * ∑ i : Fin n, |y i|) :=
    (continuous_const.mul (((hlin_cont.sub continuous_const).norm).pow 2)).add
      (continuous_const.mul hl1_cont)
  have heq : lassoObjective A b τ = fun y ↦
      (0 : EReal) +
        (((1 / 2 : ℝ) * ‖A.toEuclideanLin y - b‖ ^ 2 + τ * ∑ i : Fin n, |y i| : ℝ) : EReal) := by
    ext y
    rw [lassoObjective_apply, zero_add]
  rw [heq]
  exact lowerSemicontinuous_add_continuous_coe lowerSemicontinuous_const hreal_cont

/-- For `0 ≤ τ`, `lassoObjective A b τ` is convex (`0`-weakly convex). -/
theorem isWeakConvexEReal_zero_lassoObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsWeakConvexEReal 0 (lassoObjective A b τ) := by
  rw [lassoObjective_def, isWeakConvexEReal_coe_iff]
  refine ⟨convex_univ, fun y₁ _ y₂ _ s t hs ht hst ↦ ?_⟩
  simp only [zero_div, zero_mul, add_zero, smul_eq_mul]
  have haff : A.toEuclideanLin (s • y₁ + t • y₂) - b =
      s • (A.toEuclideanLin y₁ - b) + t • (A.toEuclideanLin y₂ - b) := by
    rw [map_add, map_smul, map_smul]
    calc (s • A.toEuclideanLin y₁ + t • A.toEuclideanLin y₂) - b
        = (s • A.toEuclideanLin y₁ + t • A.toEuclideanLin y₂) - (s + t) • b := by
            rw [hst, one_smul]
      _ = s • (A.toEuclideanLin y₁ - b) + t • (A.toEuclideanLin y₂ - b) := by
            rw [add_smul]; module
  set u := A.toEuclideanLin y₁ - b
  set w := A.toEuclideanLin y₂ - b
  have hsq : ‖s • u + t • w‖ ^ 2 ≤ s * ‖u‖ ^ 2 + t * ‖w‖ ^ 2 := by
    have htri : ‖s • u + t • w‖ ≤ s * ‖u‖ + t * ‖w‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hid : s * ‖u‖ ^ 2 + t * ‖w‖ ^ 2 - (s * ‖u‖ + t * ‖w‖) ^ 2 =
        s * t * (‖u‖ - ‖w‖) ^ 2 := by
      linear_combination (s * ‖u‖ ^ 2 + t * ‖w‖ ^ 2) * hst.symm
    nlinarith [sq_nonneg (‖u‖ - ‖w‖), mul_nonneg hs ht]
  have hl1 : ∑ i : Fin n, |(s • y₁ + t • y₂) i| ≤
      s * (∑ i : Fin n, |y₁ i|) + t * (∑ i : Fin n, |y₂ i|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc |(s • y₁ + t • y₂) i|
        = |s * y₁ i + t * y₂ i| := rfl
      _ ≤ |s * y₁ i| + |t * y₂ i| := abs_add_le _ _
      _ = s * |y₁ i| + t * |y₂ i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  rw [haff]
  have hmul1 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hmul2 := mul_le_mul_of_nonneg_left hl1 hτ
  linarith

/-- The effective domain of `lassoObjective A b τ` is all of `EuclideanSpace ℝ (Fin n)`, hence has
nonempty interior. -/
theorem nonempty_interior_dom_lassoObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) :
    (interior {y : EuclideanSpace ℝ (Fin n) | lassoObjective A b τ y ≠ ⊤}).Nonempty := by
  have huniv : {y : EuclideanSpace ℝ (Fin n) | lassoObjective A b τ y ≠ ⊤} = Set.univ := by
    ext y
    rw [Set.mem_ofPred_eq, lassoObjective_apply]
    exact iff_of_true (EReal.coe_ne_top _) (mem_univ y)
  rw [huniv, interior_univ]
  exact ⟨0, mem_univ 0⟩

/-- For `0 ≤ τ` and `0 < lam`, the proximal energy of `lassoObjective A b τ` is `lam⁻¹`-strongly
convex. -/
theorem isStronglyConvexWith_proxEnergy_lassoObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ lam : ℝ} (hτ : 0 ≤ τ) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsStronglyConvexWith lam⁻¹ (proxEnergy (lassoObjective A b τ) lam x) := by
  simpa only [sub_zero] using
    (isWeakConvexEReal_zero_lassoObjective A b hτ).isStronglyConvexWith_proxEnergy hlam x

/-- Sharp `O(√(λ δ))` bound for the stochastic proximal estimator applied to the Lasso composite
regression objective on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, `0 ≤ τ`, `0 < δ`, `0 < lam`). -/
theorem norm_proxEstimator_sub_proximalOp_lassoObjective_le {m n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {τ δ lam : ℝ}
    (hτ : 0 ≤ τ) (hδ : 0 < δ) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    ‖proxEstimator (lassoObjective A b τ) δ lam x -
        VariationalAnalysis.proximalOp (lassoObjective A b τ) ⟨lam, hlam.le⟩ x‖ ≤
      Real.sqrt (2 * lam * δ) *
        Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hbound := norm_proxEstimator_sub_proximalOp_le_of_weakConvex
    (isProperPotential_lassoObjective A b τ)
    (lowerSemicontinuous_lassoObjective A b τ)
    (isWeakConvexEReal_zero_lassoObjective A b hτ)
    (nonempty_interior_dom_lassoObjective A b τ)
    hδ hlam (by norm_num : (0 : ℝ) * lam < 1) x
  have harg : 2 * δ / (lam⁻¹ - 0) = 2 * lam * δ := by
    rw [sub_zero, div_inv_eq_mul]
    ring
  rw [finrank_euclideanSpace_fin, harg] at hbound
  exact hbound

end LassoExample

/-! ### Zero-Partition Counterexample to the Unguarded General Proximal Reduction -/

section ZeroPartitionProximalErratum

/-- On any nontrivial finite-dimensional real inner product space `E`, for every `0 < δ`, `0 < lam`,
and `p₀ : E`, the singleton indicator `f := VariationalAnalysis.charIndicator {p₀}` evaluated at
`x = p₀` is proper, lower semicontinuous, and convex, `proximalOp f ⟨lam, hlam.le⟩ p₀ = p₀` lies in
the Moreau–Yosida resolvent, and the reduced energy `G(z) = F_x(p + z) - F_x(p)` satisfies radial
`(lam⁻¹ / 2) r²`-dominance, yet `gibbsPartition (proxEnergy f lam p₀) δ = 0`, the Gaussian
normalizing integral `∫ y, gibbsWeight f δ y ∂(isotropicGaussian E p₀ (δ * lam))` vanishes, and
`gibbsMeasure (proxEnergy f lam p₀) δ` is not a probability measure. -/
theorem erratum_general_theorem_zero_partition (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (p₀ : E) :
    let f : E → EReal := VariationalAnalysis.charIndicator ({p₀} : Set E)
    let ψ : ℝ → ℝ := fun r ↦ (lam⁻¹ / 2) * r ^ 2
    VariationalAnalysis.IsProperPotential f ∧
      LowerSemicontinuous f ∧
      IsWeakConvexEReal 0 f ∧
      VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ p₀ ∈
        TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ p₀ ∧
      IsAdmissibleRadial (Module.finrank ℝ E) δ ψ ∧
      IsRadialDominated ψ (fun z ↦
        proxEnergy f lam p₀ (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ p₀ + z) -
          ((proxEnergy f lam p₀ (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ p₀)).toReal :
            EReal)) ∧
      gibbsPartition (proxEnergy f lam p₀) δ = 0 ∧
      ∫ y : E, gibbsWeight f δ y ∂(isotropicGaussian E p₀ (δ * lam)) = 0 ∧
      ¬ IsProbabilityMeasure (gibbsMeasure (proxEnergy f lam p₀) δ) := by
  intro f ψ
  have hprop : VariationalAnalysis.IsProperPotential f :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, p₀, by simp [f]⟩
  have hlsc : LowerSemicontinuous f :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr isClosed_singleton
  have hwc : IsWeakConvexEReal 0 f :=
    (isWeakConvexEReal_zero_iff f).mpr
      (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_singleton p₀))
  have hp_mem : VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ p₀ ∈
      TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ p₀ :=
    proximalOp_mem_moreauYosidaResolvent_of_weakConvex hprop hlsc hwc hlam
      (by norm_num : (0 : ℝ) * lam < 1) p₀
  have hp_self : p₀ ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ p₀ := by
    let lam_nn : ℝ≥0 := ⟨lam, hlam.le⟩
    have hlam_nn : (0 : ℝ≥0) < lam_nn := hlam
    change p₀ ∈ TauCeti.moreauYosidaResolvent f lam_nn p₀
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro y
    simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam_nn, dist_eq_norm]
    by_cases hy : y = p₀
    · subst hy; exact le_rfl
    · rw [show f y = ⊤ from VariationalAnalysis.charIndicator_of_notMem
        (Set.mem_singleton_iff.not.mpr hy), EReal.top_add_coe]
      exact le_top
  have hp_eq : VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ p₀ = p₀ := by
    have hsing := moreauYosidaResolvent_eq_singleton_proximalOp_of_weakConvex
      hprop hlsc hwc hlam (by norm_num : (0 : ℝ) * lam < 1) p₀
    rw [hsing, Set.mem_singleton_iff] at hp_self
    exact hp_self.symm
  have hψ_adm : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ :=
    isAdmissibleRadial_half_mul_sq (Nat.succ_le_of_lt Module.finrank_pos) hδ (inv_pos.mpr hlam)
  have hred_eq : (fun z : E ↦
      proxEnergy f lam p₀ (p₀ + z) - ((proxEnergy f lam p₀ p₀).toReal : EReal)) =
      VariationalAnalysis.charIndicator ({0} : Set E) := by
    ext z
    have h0 : proxEnergy f lam p₀ p₀ = 0 := by
      simp [proxEnergy_apply, f]
    rw [h0, EReal.toReal_zero, EReal.coe_zero, sub_zero, proxEnergy_apply]
    by_cases hz : z = 0
    · subst hz
      simp [f]
    · have hne : p₀ + z ≠ p₀ := by simpa using hz
      rw [show f (p₀ + z) = ⊤ from VariationalAnalysis.charIndicator_of_notMem
        (Set.mem_singleton_iff.not.mpr hne), EReal.top_add_coe,
        VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.mpr hz)]
  have hdom : IsRadialDominated ψ (VariationalAnalysis.charIndicator ({0} : Set E)) := by
    intro ω hω r₁ r₂ hr₁ hr₁₂
    rcases eq_or_lt_of_le (hr₁.trans hr₁₂) with hr₂_zero | hr₂_pos
    · subst hr₂_zero
      have hr₁_zero : r₁ = 0 := le_antisymm hr₁₂ hr₁
      subst hr₁_zero
      simp [ψ]
    · have hne : r₂ • ω ≠ 0 := fun h0 ↦ by
        have hn : ‖r₂ • ω‖ = 0 := by rw [h0, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg (hr₁.trans hr₁₂), hω, mul_one] at hn
        linarith
      simp [VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
  have hZ_zero : gibbsPartition (proxEnergy f lam p₀) δ = 0 := by
    rw [gibbsPartition_def]
    have hae : gibbsWeight (proxEnergy f lam p₀) δ =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton p₀)] with y hy
      have hfy : f y = ⊤ := VariationalAnalysis.charIndicator_of_notMem hy
      have htop : proxEnergy f lam p₀ y = ⊤ := by
        rw [proxEnergy_apply, hfy, EReal.top_add_coe]
      rw [gibbsWeight_eq_zero_of_eq_top hδ htop, Pi.zero_apply]
    rw [integral_congr_ae hae]
    exact integral_zero E ℝ
  have hden_zero : ∫ y : E, gibbsWeight f δ y ∂(isotropicGaussian E p₀ (δ * lam)) = 0 := by
    rw [integral_gibbsWeight_isotropicGaussian_eq f hδ hlam p₀, hZ_zero, mul_zero]
  refine ⟨hprop, hlsc, hwc, hp_mem, hψ_adm, ?_, hZ_zero, hden_zero, fun hprob ↦ ?_⟩
  · rw [hp_eq, hred_eq]
    exact hdom
  · have h1 := hprob.measure_univ
    rw [gibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      hZ_zero, inv_zero] at h1
    simp at h1

end ZeroPartitionProximalErratum

end Papers.arxiv_2607_08670
