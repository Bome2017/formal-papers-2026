module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov,
   "Threshold Decomposition of Vorticity Stretching and Palinstrophy",
   arXiv:2605.01873 (arXiv:2605.01873v3), https://arxiv.org/abs/2605.01873v3.
   Original paper copyright (c) 2026 Rishad Shahmurov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2605_01873.Defs
public import Papers.arxiv_2605_01873.StationaryLaw

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Disjointed
import Mathlib.Order.LiminfLimsup

/-!
# Threshold-Dissipation Measure, First Assignment, and Persistent-Reuse Core

Constructs the nonnegative Radon threshold-dissipation measure $\mathfrak{m}_p$ on
$\mathcal{X}_I = [t_0, t_1] \times \mathbb{R}^3 \times (0, \infty)$ and its pushforward into
`ThresholdPhaseSpace` for `arXiv:2605.01873v3`, proving the Borel evaluation formulas, compact
finiteness, Radon regularity, exact layer-cake total-mass identity, $p = 2$ palinstrophy marginal,
arbitrary-overlap first assignment, persistent-reuse core lower bound, and smooth non-atom at
$p = 2$.

## Main declarations
* `ThresholdSlab`, `thresholdSlabToReal`, `thresholdSlabToAmbient`,
  `isClosedEmbedding_thresholdSlabToAmbient`, `dirThresholdMeasure`, `ampThresholdMeasure`,
  `thresholdMeasure`, `ambientThresholdMeasure`, `ambientThresholdRadonMeasure`
* `thresholdMeasure_apply`, `thresholdMeasure_toReal_apply`, `ambientThresholdMeasure_apply`,
  `thresholdMeasure_isCompact_lt_top`, `isLocallyFiniteMeasure_thresholdMeasure`,
  `regular_thresholdMeasure`, `thresholdMeasure_univ_eq_dissipativeLayerCake`,
  `ambientThresholdMeasure_univ_eq_dissipativeLayerCake`,
  `thresholdMeasure_univ_toReal_eq_dissipativeLayerCakeReal`,
  `map_thresholdMeasure_two_spacetime_eq`, `thresholdMeasure_two_univ_eq`
* `firstAssigned`, `pairwise_disjoint_firstAssigned`, `iUnion_firstAssigned`,
  `tsum_thresholdMeasure_firstAssigned`, `finite_setOf_thresholdMeasure_firstAssigned_ge`,
  `ncard_setOf_thresholdMeasure_firstAssigned_ge_le`,
  `tendsto_toReal_thresholdMeasure_firstAssigned_div_atTop`,
  `tendsto_thresholdMeasure_firstAssigned_div_atTop`,
  `firstAssigned_eq_self_of_pairwise_disjoint`, `firstAssigned_eq_self_of_time_disjoint`
* `persistentReuseCore`, `persistentReuseCore_eq_iInter_iUnion`, `measure_persistentReuseCore_ge`,
  `thresholdMeasure_persistentReuseCore_ge`,
  `tendsto_map_thresholdMeasure_two_parabolicCyl_nhdsGT_zero`,
  `map_thresholdMeasure_two_singleton_eq_zero`,
  `not_exists_tendsto_zero_map_thresholdMeasure_two_parabolicCyl_ge`

## Source correspondence
* `\label{prop:threshold-measure}` — `thresholdMeasure`, `ambientThresholdRadonMeasure`,
  `thresholdMeasure_apply`, `thresholdMeasure_toReal_apply`, `thresholdMeasure_isCompact_lt_top`,
  `thresholdMeasure_univ_eq_dissipativeLayerCake`, `map_thresholdMeasure_two_spacetime_eq`
* `\label{thm:first-assigned}` — `firstAssigned`, `pairwise_disjoint_firstAssigned`,
  `tsum_thresholdMeasure_firstAssigned`, `ncard_setOf_thresholdMeasure_firstAssigned_ge_le`,
  `tendsto_toReal_thresholdMeasure_firstAssigned_div_atTop`
* `\label{cor:reuse-core}` — `persistentReuseCore`, `thresholdMeasure_persistentReuseCore_ge`,
  `tendsto_map_thresholdMeasure_two_parabolicCyl_nhdsGT_zero`,
  `not_exists_tendsto_zero_map_thresholdMeasure_two_parabolicCyl_ge`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open EuclideanSpace Function IncompressibleNavierStokes MeasureTheory Metric Set Filter
  TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Threshold phase-space slab and threshold-dissipation measure -/

/-- Threshold phase-space slab $\mathcal{X}_I = [t_0, t_1] \times \mathbb{R}^3 \times (0, \infty)$
of triples $(t, x, a)$ with time $t \in [t_0, t_1]$, position $x \in \mathbb{R}^3$, and $a > 0$. -/
abbrev ThresholdSlab (t₀ t₁ : ℝ) : Type := Set.Icc t₀ t₁ × Vec3 × Set.Ioi (0 : ℝ)

/-- Local compactness of `ThresholdSlab t₀ t₁`. -/
instance instLocallyCompactSpaceThresholdSlab (t₀ t₁ : ℝ) :
    LocallyCompactSpace (ThresholdSlab t₀ t₁) := by
  have := isClosed_Icc (a := t₀) (b := t₁) |>.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := isOpen_Ioi (a := (0 : ℝ)) |>.isOpenEmbedding_subtypeVal.locallyCompactSpace
  infer_instance

/-- Canonical inclusion $(t, x, a) \mapsto (t, x, a)$ of `ThresholdSlab t₀ t₁` into
$\mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}$. -/
def thresholdSlabToReal (t₀ t₁ : ℝ) (q : ThresholdSlab t₀ t₁) : ℝ × Vec3 × ℝ :=
  ((q.1 : ℝ), q.2.1, (q.2.2 : ℝ))
lemma thresholdSlabToReal_def (t₀ t₁ : ℝ) (q : ThresholdSlab t₀ t₁) :
    thresholdSlabToReal t₀ t₁ q = ((q.1 : ℝ), q.2.1, (q.2.2 : ℝ)) := rfl
@[simp, grind =] lemma thresholdSlabToReal_apply (t₀ t₁ : ℝ) (q : ThresholdSlab t₀ t₁) :
    thresholdSlabToReal t₀ t₁ q = ((q.1 : ℝ), q.2.1, (q.2.2 : ℝ)) := rfl
private lemma measurableEmbedding_thresholdSlabToReal (t₀ t₁ : ℝ) :
    MeasurableEmbedding (thresholdSlabToReal t₀ t₁) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap
    (MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ioi))
/-- Membership in `thresholdSlabToReal t₀ t₁ '' B` characterized via slab and threshold bounds. -/
lemma mem_image_thresholdSlabToReal_iff {t₀ t₁ : ℝ}
    {B : Set (ThresholdSlab t₀ t₁)} {t : ℝ} {x : Vec3} {a : ℝ} :
    (t, x, a) ∈ thresholdSlabToReal t₀ t₁ '' B ↔
      ∃ (ht : t ∈ Icc t₀ t₁) (ha : 0 < a), (⟨t, ht⟩, x, ⟨a, ha⟩) ∈ B := by
  refine ⟨?_, fun ⟨ht, ha, hm⟩ ↦ ⟨(⟨t, ht⟩, x, ⟨a, ha⟩), hm, rfl⟩⟩
  rintro ⟨⟨⟨t', ht'⟩, x', ⟨a', ha'⟩⟩, hm, heq⟩
  simp only [thresholdSlabToReal_apply, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨ht', ha', hm⟩

/-- Canonical closed embedding $(t, x, a) \mapsto (x, t, a)$ from `ThresholdSlab t₀ t₁` into
`ThresholdPhaseSpace = Vec3 × ℝ × Set.Ioi (0 : ℝ)`. -/
def thresholdSlabToAmbient (t₀ t₁ : ℝ) : ThresholdSlab t₀ t₁ → ThresholdPhaseSpace :=
  fun q ↦ (q.2.1, (q.1 : ℝ), q.2.2)
lemma thresholdSlabToAmbient_def (t₀ t₁ : ℝ) :
    thresholdSlabToAmbient t₀ t₁ = fun q ↦ (q.2.1, (q.1 : ℝ), q.2.2) := rfl
@[simp, grind =] lemma thresholdSlabToAmbient_apply (t₀ t₁ : ℝ) (q : ThresholdSlab t₀ t₁) :
    thresholdSlabToAmbient t₀ t₁ q = (q.2.1, (q.1 : ℝ), q.2.2) := rfl

/-- `thresholdSlabToAmbient t₀ t₁` is a topological closed embedding into `ThresholdPhaseSpace`. -/
theorem isClosedEmbedding_thresholdSlabToAmbient (t₀ t₁ : ℝ) :
    Topology.IsClosedEmbedding (thresholdSlabToAmbient t₀ t₁) := by
  let swapHomeo : ThresholdSlab t₀ t₁ ≃ₜ Vec3 × Set.Icc t₀ t₁ × Set.Ioi (0 : ℝ) :=
    ((Homeomorph.prodAssoc (Set.Icc t₀ t₁) Vec3 (Set.Ioi (0 : ℝ))).symm.trans
      ((Homeomorph.prodComm (Set.Icc t₀ t₁) Vec3).prodCongr (Homeomorph.refl _))).trans
      (Homeomorph.prodAssoc Vec3 (Set.Icc t₀ t₁) (Set.Ioi (0 : ℝ)))
  exact (Topology.IsClosedEmbedding.id.prodMap
    (isClosed_Icc.isClosedEmbedding_subtypeVal.prodMap Topology.IsClosedEmbedding.id)).comp
    swapHomeo.isClosedEmbedding

/-- Continuity of `thresholdSlabToAmbient`. -/
theorem continuous_thresholdSlabToAmbient (t₀ t₁ : ℝ) : Continuous (thresholdSlabToAmbient t₀ t₁) :=
  (isClosedEmbedding_thresholdSlabToAmbient t₀ t₁).continuous

/-- Borel measurable embedding property of `thresholdSlabToAmbient`. -/
theorem measurableEmbedding_thresholdSlabToAmbient (t₀ t₁ : ℝ) :
    MeasurableEmbedding (thresholdSlabToAmbient t₀ t₁) :=
  (isClosedEmbedding_thresholdSlabToAmbient t₀ t₁).measurableEmbedding

/-- Product Lebesgue reference measure $dt \otimes dx \otimes da$ on `ThresholdSlab t₀ t₁`. -/
def thresholdSlabVolume (t₀ t₁ : ℝ) : Measure (ThresholdSlab t₀ t₁) :=
  (volume.comap (Subtype.val : Set.Icc t₀ t₁ → ℝ)).prod
    (volume.prod (volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)))
lemma thresholdSlabVolume_def (t₀ t₁ : ℝ) :
    thresholdSlabVolume t₀ t₁ = (volume.comap (Subtype.val : Set.Icc t₀ t₁ → ℝ)).prod
      (volume.prod (volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))) := rfl

/-- Directional threshold-dissipation density on $\mathcal{X}_I$. -/
def dirThresholdDensity (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) (q : ThresholdSlab t₀ t₁) : ℝ≥0∞ :=
  if (q.2.2 : ℝ) < vorticityMag u (q.2.1, (q.1 : ℝ)) then
    ENNReal.ofReal (ν * (q.2.2 : ℝ) ^ (p - 2) * vorticityMag u (q.2.1, (q.1 : ℝ)) *
      velGradNormSq (spatialVelGrad (vorticityDir u) (q.2.1, (q.1 : ℝ))))
  else 0
lemma dirThresholdDensity_def (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) (q : ThresholdSlab t₀ t₁) :
    dirThresholdDensity ν p t₀ t₁ u q = if (q.2.2 : ℝ) < vorticityMag u (q.2.1, (q.1 : ℝ)) then
        ENNReal.ofReal (ν * (q.2.2 : ℝ) ^ (p - 2) * vorticityMag u (q.2.1, (q.1 : ℝ)) *
          velGradNormSq (spatialVelGrad (vorticityDir u) (q.2.1, (q.1 : ℝ))))
      else 0 := rfl
@[simp, grind =] lemma dirThresholdDensity_apply (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3)
    (q : ThresholdSlab t₀ t₁) :
    dirThresholdDensity ν p t₀ t₁ u q = if (q.2.2 : ℝ) < vorticityMag u (q.2.1, (q.1 : ℝ)) then
        ENNReal.ofReal (ν * (q.2.2 : ℝ) ^ (p - 2) * vorticityMag u (q.2.1, (q.1 : ℝ)) *
          velGradNormSq (spatialVelGrad (vorticityDir u) (q.2.1, (q.1 : ℝ))))
      else 0 := rfl

/-- Directional threshold-dissipation measure $\mathfrak{m}_p^{\mathrm{dir}}$ on $\mathcal{X}_I$. -/
def dirThresholdMeasure (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) : Measure (ThresholdSlab t₀ t₁) :=
  (thresholdSlabVolume t₀ t₁).withDensity (dirThresholdDensity ν p t₀ t₁ u)
lemma dirThresholdMeasure_def (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) :
    dirThresholdMeasure ν p t₀ t₁ u =
      (thresholdSlabVolume t₀ t₁).withDensity (dirThresholdDensity ν p t₀ t₁ u) := rfl

/-- Amplitude graph map $(x, t) \mapsto (t, x, f(x, t))$ on $\{f > 0\} \cap I$. -/
def ampGraphMap (t₀ t₁ : ℝ) (u : Spacetime3 → Vec3)
    (z : superlevelSlab u t₀ t₁ 0) : ThresholdSlab t₀ t₁ :=
  (⟨z.1.2, (mem_superlevelSlab_iff.mp z.2).1⟩, z.1.1,
    ⟨vorticityMag u z.1, (mem_superlevelSlab_iff.mp z.2).2⟩)
lemma ampGraphMap_def (t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) (z : superlevelSlab u t₀ t₁ 0) :
    ampGraphMap t₀ t₁ u z = (⟨z.1.2, (mem_superlevelSlab_iff.mp z.2).1⟩, z.1.1,
      ⟨vorticityMag u z.1, (mem_superlevelSlab_iff.mp z.2).2⟩) := rfl
@[simp, grind =] lemma ampGraphMap_apply (t₀ t₁ : ℝ) (u : Spacetime3 → Vec3)
    (z : superlevelSlab u t₀ t₁ 0) :
    ampGraphMap t₀ t₁ u z = (⟨z.1.2, (mem_superlevelSlab_iff.mp z.2).1⟩, z.1.1,
      ⟨vorticityMag u z.1, (mem_superlevelSlab_iff.mp z.2).2⟩) := rfl

/-- Amplitude threshold-dissipation measure $\mathfrak{m}_p^{\mathrm{amp}}$ on $\mathcal{X}_I$. -/
def ampThresholdMeasure (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) : Measure (ThresholdSlab t₀ t₁) :=
  Measure.map (ampGraphMap t₀ t₁ u)
    ((volume.comap (Subtype.val : superlevelSlab u t₀ t₁ 0 → Spacetime3)).withDensity
      fun z ↦ ENNReal.ofReal (ν * vorticityMag u z.1 ^ (p - 2) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.1.2)) z.1.1‖ ^ 2))
lemma ampThresholdMeasure_def (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) :
    ampThresholdMeasure ν p t₀ t₁ u = Measure.map (ampGraphMap t₀ t₁ u)
        ((volume.comap (Subtype.val : superlevelSlab u t₀ t₁ 0 → Spacetime3)).withDensity
          fun z ↦ ENNReal.ofReal (ν * vorticityMag u z.1 ^ (p - 2) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.1.2)) z.1.1‖ ^ 2)) := rfl

/-- Nonnegative threshold-dissipation measure
$\mathfrak{m}_p = \mathfrak{m}_p^{\mathrm{dir}} + \mathfrak{m}_p^{\mathrm{amp}}$. -/
def thresholdMeasure (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) : Measure (ThresholdSlab t₀ t₁) :=
  dirThresholdMeasure ν p t₀ t₁ u + ampThresholdMeasure ν p t₀ t₁ u
lemma thresholdMeasure_def (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) : thresholdMeasure ν p t₀ t₁ u =
      dirThresholdMeasure ν p t₀ t₁ u + ampThresholdMeasure ν p t₀ t₁ u := rfl
@[simp, grind =] lemma thresholdMeasure_apply_add (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3)
    (B : Set (ThresholdSlab t₀ t₁)) :
    thresholdMeasure ν p t₀ t₁ u B =
      dirThresholdMeasure ν p t₀ t₁ u B + ampThresholdMeasure ν p t₀ t₁ u B := add_apply _ _ B

/-- Ambient pushforward of `thresholdMeasure ν p t₀ t₁ u` into `ThresholdPhaseSpace` along
`thresholdSlabToAmbient t₀ t₁`. -/
def ambientThresholdMeasure (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) : Measure ThresholdPhaseSpace :=
  Measure.map (thresholdSlabToAmbient t₀ t₁) (thresholdMeasure ν p t₀ t₁ u)
lemma ambientThresholdMeasure_def (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) :
    ambientThresholdMeasure ν p t₀ t₁ u =
      Measure.map (thresholdSlabToAmbient t₀ t₁) (thresholdMeasure ν p t₀ t₁ u) := rfl

/-! ### 2. Radon property, evaluation formula, total mass, and $p = 2$ palinstrophy marginal -/
private lemma measurable_slabSpacetimeProj (t₀ t₁ : ℝ) :
    Measurable (fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ))) :=
  (measurable_fst.comp measurable_snd).prodMk (measurable_subtype_coe.comp measurable_fst)
private lemma contDiff_one_vorticity {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (vorticity u) := by
  rw [show vorticity u = fun w : Spacetime3 ↦ WithLp.toLp 2 fun m ↦
      fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).2) w.1 (single (curlIndexPair m).1 1) -
        fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).1) w.1 (single (curlIndexPair m).2 1) from
    funext fun w ↦ (vorticity_def u w).trans (vecCurl_def (fun x ↦ u (x, w.2)) w.1)]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun m ↦ ?_)
  have hsf : ∀ (k a : Fin 3) (w : Spacetime3), fderiv ℝ (fun y ↦ u (y, w.2) k) w.1 (single a 1) =
      fderiv ℝ (fun q : Spacetime3 ↦ u q k) w (single a 1, 0) := fun k a w ↦ by
    have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    exact congr_arg (· (single a 1)) (((((proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hu).differentiable
      (by norm_num) w).hasFDerivAt).comp w.1 hc).fderiv
  simp_rw [hsf]; exact (((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const).sub
    ((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const))
private lemma continuous_vorticityMag {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Continuous (vorticityMag u) := by
  rw [show vorticityMag u = fun z ↦ ‖vorticity u z‖ from funext (vorticityMag_def u)]
  exact (contDiff_one_vorticity hu).continuous.norm
private lemma continuous_spatialVelGrad_vorticity {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u)
    (i j : Fin 3) : Continuous (fun z ↦ spatialVelGrad (vorticity u) z i j) := by
  have hω := contDiff_one_vorticity hu
  rw [show (fun z : Spacetime3 ↦ spatialVelGrad (vorticity u) z i j) =
      fun z ↦ fderiv ℝ (fun p : Spacetime3 ↦ vorticity u p i) z (single j 1, 0) from
    funext fun z ↦ by
      rw [spatialVelGrad_apply, gradient_apply_eq_fderiv]
      have hc : HasFDerivAt (fun y : Vec3 ↦ (y, z.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
      exact congr_arg (· (single j 1))
        (((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hω).differentiable one_ne_zero z).hasFDerivAt)
          |>.comp z.1 hc).fderiv]
  exact ((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hω).fderiv_right (m := 0)
    (by norm_num)).clm_apply contDiff_const).continuous
private lemma continuous_velGradNormSq_vorticity {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Continuous (fun z ↦ velGradNormSq (spatialVelGrad (vorticity u) z)) := by
  rw [show (fun z ↦ velGradNormSq (spatialVelGrad (vorticity u) z)) =
      fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, spatialVelGrad (vorticity u) z i j ^ 2 from
    funext fun _ ↦ velGradNormSq_apply _]
  simp_rw [Fin.sum_univ_three]
  have h : ∀ i j : Fin 3, Continuous (fun z ↦ spatialVelGrad (vorticity u) z i j ^ 2) :=
    fun i j ↦ (continuous_spatialVelGrad_vorticity hu i j).pow 2
  exact (((h 0 0).add (h 0 1)).add (h 0 2)).add (((h 1 0).add (h 1 1)).add (h 1 2))
    |>.add (((h 2 0).add (h 2 1)).add (h 2 2))
private lemma grad_vorticityMag_eq_zero_of_mag_eq_zero {u : Spacetime3 → Vec3} {z : Spacetime3}
    (hz : vorticityMag u z = 0) : ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 = 0 := by
  have hω0 : vorticity u (z.1, z.2) = 0 := norm_eq_zero.mp (by simpa [vorticityMag_def] using hz)
  rw [show (fun y ↦ vorticityMag u (y, z.2)) = fun y ↦ ‖vorticity u (y, z.2)‖ from
    funext fun y ↦ vorticityMag_def u (y, z.2)]
  exact gradient_norm_eq_zero_of_eq_zero (w := fun y ↦ vorticity u (y, z.2)) hω0
private lemma measurable_grad_vorticityMag_norm_sq {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Measurable (fun z : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := by
  have hcoord : ∀ j : Fin 3,
      Measurable (fun z : Spacetime3 ↦ ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 j) := fun j ↦ by
    have heq : ∀ z : Spacetime3, ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 j =
        (vorticityMag u z)⁻¹ * ∑ i : Fin 3, vorticity u z i * spatialVelGrad (vorticity u) z i j :=
      fun z ↦ by
        by_cases hfz : vorticityMag u z = 0
        · rw [grad_vorticityMag_eq_zero_of_mag_eq_zero hfz, PiLp.zero_apply, hfz, inv_zero,
            zero_mul]
        · let ωs : Vec3 → Vec3 := fun y ↦ vorticity u (y, z.2)
          have hωs : ContDiff ℝ 1 ωs :=
            (contDiff_one_vorticity hu).comp (contDiff_id.prodMk contDiff_const)
          have hωd : DifferentiableAt ℝ ωs z.1 := (hωs.differentiable one_ne_zero) z.1
          have hnz : ωs z.1 ≠ 0 := norm_ne_zero_iff.mp (by simpa [ωs, vorticityMag_def] using hfz)
          rw [show (fun y ↦ vorticityMag u (y, z.2)) = fun y ↦ ‖ωs y‖ from
            funext fun y ↦ vorticityMag_def u (y, z.2), gradient_apply_eq_fderiv,
            (hasFDerivAt_norm_comp_of_ne_zero hωd hnz).fderiv]
          simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          rw [(vorticityMag_def u z).symm]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← spatialGradVec_apply_eq_fderiv hωd i j, ← spatialVelGrad_eq_spatialGradVec,
              show ωs z.1 i = vorticity u z i from rfl, mul_comm]
    simp_rw [heq]
    have hω := (contDiff_one_vorticity hu).continuous.measurable
    exact (continuous_vorticityMag hu).measurable.inv.mul (Finset.measurable_sum _ fun i _ ↦
      ((proj i : Vec3 →L[ℝ] ℝ).measurable.comp hω).mul
        (continuous_spatialVelGrad_vorticity hu i j).measurable)
  rw [show (fun z : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
      fun z ↦ ∑ j : Fin 3, (∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 j) ^ 2 from
    funext fun z ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
  exact Finset.measurable_sum _ fun j _ ↦ (hcoord j).pow_const 2
private lemma polar_eq_of_pos {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) {z : Spacetime3}
    (hz : 0 < vorticityMag u z) :
    velGradNormSq (spatialVelGrad (vorticity u) z) =
      ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 +
        vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
  let ωs : Vec3 → Vec3 := fun y ↦ vorticity u (y, z.2)
  have hωs : ContDiff ℝ 1 ωs :=
    (contDiff_one_vorticity hu).comp (contDiff_id.prodMk contDiff_const)
  have hωz_ne : ωs z.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [← vorticityMag_def]; exact hz.ne')
  have hpolar := velGradNormSq_eq_grad_norm_sq_add_dir_sq hωs hωz_ne
  rw [spatialVelGrad_eq_spatialGradVec,
    show (fun y ↦ vorticityMag u (y, z.2)) = fun y ↦ ‖ωs y‖ from
      funext fun y ↦ vorticityMag_def u (y, z.2),
    vorticityMag_def u z, spatialVelGrad_eq_spatialGradVec,
    show (fun x ↦ vorticityDir u (x, z.2)) = vorticityDirVec ωs from
      funext fun x ↦ vorticityDir_eq_vorticityDirVec u (x, z.2)]
  exact hpolar
private lemma measurable_rpow_mul_velGradNormSq_vorticityDir {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) {r : ℝ} (hr : 0 < r) :
    Measurable (fun z ↦
      vorticityMag u z ^ r * velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
  have heq : ∀ z, vorticityMag u z ^ r * velGradNormSq (spatialVelGrad (vorticityDir u) z) =
      vorticityMag u z ^ r * ((velGradNormSq (spatialVelGrad (vorticity u) z) -
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) / vorticityMag u z ^ 2) := fun z ↦ by
    rcases eq_or_lt_of_le (by rw [vorticityMag_def]; positivity : 0 ≤ vorticityMag u z) with h0 | hp
    · rw [← h0, Real.zero_rpow hr.ne', zero_mul, zero_mul]
    · have hp_eq := polar_eq_of_pos hu hp; congr 1; rw [eq_div_iff (pow_ne_zero 2 hp.ne')]; linarith
  simp_rw [heq]; exact ((continuous_vorticityMag hu).measurable.pow_const r).mul
    (((continuous_velGradNormSq_vorticity hu).measurable.sub
      (measurable_grad_vorticityMag_norm_sq hu)).div
      ((continuous_vorticityMag hu).measurable.pow_const 2))
private def dirRealIntegrand (p : ℝ) (u : Spacetime3 → Vec3) (S : Set (ℝ × Vec3 × ℝ))
    (r : ℝ × Vec3 × ℝ) : ℝ :=
  if 0 < r.2.2 ∧ r.2.2 < vorticityMag u (r.2.1, r.1) then
    S.indicator 1 r * (r.2.2 ^ (p - 2) * vorticityMag u (r.2.1, r.1) *
      velGradNormSq (spatialVelGrad (vorticityDir u) (r.2.1, r.1)))
  else 0
private lemma dirRealIntegrand_nonneg {p : ℝ} {u : Spacetime3 → Vec3} {S : Set (ℝ × Vec3 × ℝ)}
    (r : ℝ × Vec3 × ℝ) : 0 ≤ dirRealIntegrand p u S r := by
  dsimp only [dirRealIntegrand]; split_ifs with hlt
  · exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) r)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hlt.1.le _) (lt_trans hlt.1 hlt.2).le)
        (velGradNormSq_nonneg _))
  · exact le_rfl
private lemma measurable_dirRealIntegrand {p : ℝ} {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u)
    {S : Set (ℝ × Vec3 × ℝ)} (hS : MeasurableSet S) : Measurable (dirRealIntegrand p u S) := by
  have heq : dirRealIntegrand p u S = fun r ↦
      if 0 < r.2.2 ∧ r.2.2 < vorticityMag u (r.2.1, r.1) then
        S.indicator (1 : ℝ × Vec3 × ℝ → ℝ) r * (r.2.2 ^ (p - 2) *
          (vorticityMag u (r.2.1, r.1) ^ (1 : ℝ) *
            velGradNormSq (spatialVelGrad (vorticityDir u) (r.2.1, r.1))))
      else 0 := funext fun r ↦ by dsimp only [dirRealIntegrand]; rw [Real.rpow_one, mul_assoc]
  rw [heq]
  have hzp : Measurable (fun r : ℝ × Vec3 × ℝ ↦ (r.2.1, r.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  exact Measurable.ite
    ((measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd)
        ((continuous_vorticityMag hu).measurable.comp hzp)))
    ((measurable_const.indicator hS).mul <|
      ((measurable_snd.comp measurable_snd).pow_const (p - 2)).mul
        ((measurable_rpow_mul_velGradNormSq_vorticityDir hu one_pos).comp hzp))
    measurable_const
private lemma ofReal_dirRealIntegrand_eq {p : ℝ} {u : Spacetime3 → Vec3} {S : Set (ℝ × Vec3 × ℝ)}
    (t : ℝ) (x : Vec3) (a : ℝ) :
    ENNReal.ofReal (dirRealIntegrand p u S (t, x, a)) =
      (Ioo 0 (vorticityMag u (x, t))).indicator (fun a' ↦ S.indicator 1 (t, x, a') *
        ENNReal.ofReal (a' ^ (p - 2) * vorticityMag u (x, t) *
          velGradNormSq (spatialVelGrad (vorticityDir u) (x, t)))) a := by
  dsimp only [dirRealIntegrand] at *; split_ifs with hc
  · rw [Set.indicator_of_mem (s := Ioo 0 (vorticityMag u (x, t))) hc]
    by_cases hm : (t, x, a) ∈ S
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Pi.one_apply, Pi.one_apply, one_mul,
        one_mul]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul, zero_mul,
        ENNReal.ofReal_zero]
  · rw [Set.indicator_of_notMem (s := Ioo 0 (vorticityMag u (x, t))) hc, ENNReal.ofReal_zero]
private lemma isFiniteMeasure_comap_Icc (t₀ t₁ : ℝ) :
    IsFiniteMeasure (volume.comap (Subtype.val : Set.Icc t₀ t₁ → ℝ)) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ,
    Subtype.range_coe]
  exact measure_Icc_lt_top
private lemma sigmaFinite_comap_Ioi :
    SigmaFinite (volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
  refine ⟨⟨⟨fun n : ℕ ↦ Subtype.val ⁻¹' Metric.ball (0 : ℝ) (n + 1), fun _ ↦ trivial,
    fun n ↦ ?_, ?_⟩⟩⟩
  · rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
    exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _)) measure_ball_lt_top
  · ext ⟨a, _⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_univ,
      iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖a‖; exact ⟨n, hn.trans (by linarith)⟩
private lemma lintegral_thresholdSlabVolume_eq {t₀ t₁ : ℝ} {g : ℝ × Vec3 × ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ q, g (thresholdSlabToReal t₀ t₁ q) ∂thresholdSlabVolume t₀ t₁ =
      ∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3, ∫⁻ a in Ioi (0 : ℝ), g (t, x, a) := by
  have := isFiniteMeasure_comap_Icc t₀ t₁
  have := sigmaFinite_comap_Ioi
  rw [thresholdSlabVolume_def,
    lintegral_prod (fun q : ThresholdSlab t₀ t₁ ↦ g (thresholdSlabToReal t₀ t₁ q))
      (hg.comp (measurableEmbedding_thresholdSlabToReal t₀ t₁).measurable).aemeasurable]
  have hinner : ∀ t : Set.Icc t₀ t₁, ∫⁻ xa : Vec3 × Set.Ioi (0 : ℝ), g ((t : ℝ), xa.1, (xa.2 : ℝ))
        ∂(volume.prod (volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))) =
      ∫⁻ x : Vec3, ∫⁻ a in Ioi (0 : ℝ), g ((t : ℝ), x, a) := fun t ↦ by
    rw [lintegral_prod (fun xa : Vec3 × Set.Ioi (0 : ℝ) ↦ g ((t : ℝ), xa.1, (xa.2 : ℝ)))
      (hg.comp (measurable_const.prodMk
        (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)))).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hemb := MeasurableEmbedding.subtype_coe (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    have hmp := measurePreserving_subtype_coe (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
      (μa := volume)
    dsimp only; rw [← hemb.lintegral_map (f := fun a : ℝ ↦ g ((t : ℝ), x, a)), hmp.map_eq]
  simp_rw [thresholdSlabToReal_apply, hinner]
  have hembI := MeasurableEmbedding.subtype_coe (s := Set.Icc t₀ t₁) measurableSet_Icc
  have hmpI := measurePreserving_subtype_coe (s := Set.Icc t₀ t₁) measurableSet_Icc (μa := volume)
  rw [← hembI.lintegral_map (f := fun t : ℝ ↦ ∫⁻ x : Vec3, ∫⁻ a in Ioi (0 : ℝ), g (t, x, a)),
    hmpI.map_eq]
private lemma setLIntegral_spacetimeSlab_eq {t₀ t₁ : ℝ} {h : Spacetime3 → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ z in spacetimeSlab t₀ t₁, h z = ∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3, h (x, t) := by
  rw [spacetimeSlab_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm _ hh.aemeasurable]
private lemma continuous_ampGraphMap {t₀ t₁ : ℝ} {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Continuous (ampGraphMap t₀ t₁ u) :=
  Continuous.prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk fun z ↦
      (mem_superlevelSlab_iff.mp z.2).1)
    (Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (((continuous_vorticityMag hu).comp continuous_subtype_val).subtype_mk fun z ↦
        (mem_superlevelSlab_iff.mp z.2).2))
private lemma measurableSet_superlevelSlab_zero {t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) : MeasurableSet (superlevelSlab u t₀ t₁ 0) := by
  rw [show superlevelSlab u t₀ t₁ 0 = (univ ×ˢ Icc t₀ t₁) ∩ (vorticityMag u ⁻¹' Ioi 0) by
    ext z; simp [mem_superlevelSlab_iff]]
  exact (MeasurableSet.univ.prod measurableSet_Icc).inter
    (measurableSet_Ioi.preimage (continuous_vorticityMag hu).measurable)

private lemma dirThresholdMeasure_apply {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) {B : Set (ThresholdSlab t₀ t₁)} (hB : MeasurableSet B) :
    dirThresholdMeasure ν p t₀ t₁ u B = ENNReal.ofReal ν * ∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3,
        ∫⁻ a in Ioo 0 (vorticityMag u (x, t)),
          (thresholdSlabToReal t₀ t₁ '' B).indicator 1 (t, x, a) *
            ENNReal.ofReal (a ^ (p - 2) * vorticityMag u (x, t) *
              velGradNormSq (spatialVelGrad (vorticityDir u) (x, t))) := by
  have hF_meas := measurable_dirRealIntegrand (p := p) hu
    ((measurableEmbedding_thresholdSlabToReal t₀ t₁).measurableSet_image.mpr hB)
  rw [dirThresholdMeasure_def, withDensity_apply _ hB, ← lintegral_indicator hB]
  have hpoint : ∀ q : ThresholdSlab t₀ t₁, B.indicator (dirThresholdDensity ν p t₀ t₁ u) q =
      ENNReal.ofReal (ν * dirRealIntegrand p u (thresholdSlabToReal t₀ t₁ '' B)
        (thresholdSlabToReal t₀ t₁ q)) := fun q ↦ by
    have hinj := (measurableEmbedding_thresholdSlabToReal t₀ t₁).injective
    by_cases hqB : q ∈ B
    · have hqB' : thresholdSlabToReal t₀ t₁ q ∈ thresholdSlabToReal t₀ t₁ '' B := ⟨q, hqB, rfl⟩
      dsimp only [dirRealIntegrand]
      rw [Set.indicator_of_mem hqB, Set.indicator_of_mem hqB', Pi.one_apply, one_mul,
        dirThresholdDensity_apply, thresholdSlabToReal_apply]
      dsimp only; split_ifs with hlt hc hc
      · congr 1; ring
      · exact absurd ⟨q.2.2.2, hlt⟩ hc
      · exact absurd hc.2 hlt
      · rw [mul_zero, ENNReal.ofReal_zero]
    · have hqB' : thresholdSlabToReal t₀ t₁ q ∉ thresholdSlabToReal t₀ t₁ '' B := by
        rintro ⟨q', hq', heq⟩; exact hqB (hinj heq ▸ hq')
      dsimp only [dirRealIntegrand]
      rw [Set.indicator_of_notMem hqB, Set.indicator_of_notMem hqB', zero_mul]
      split_ifs <;> rw [mul_zero, ENNReal.ofReal_zero]
  simp_rw [hpoint]; rw [lintegral_thresholdSlabVolume_eq
    (g := fun r ↦ ENNReal.ofReal (ν * dirRealIntegrand p u (thresholdSlabToReal t₀ t₁ '' B) r))
    (ENNReal.measurable_ofReal.comp (measurable_const.mul hF_meas))]
  have hslice : ∀ (t : ℝ) (x : Vec3), ∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal (ν * dirRealIntegrand p u (thresholdSlabToReal t₀ t₁ '' B) (t, x, a)) =
        ENNReal.ofReal ν * ∫⁻ a in Ioo 0 (vorticityMag u (x, t)),
          (thresholdSlabToReal t₀ t₁ '' B).indicator 1 (t, x, a) *
            ENNReal.ofReal (a ^ (p - 2) * vorticityMag u (x, t) *
              velGradNormSq (spatialVelGrad (vorticityDir u) (x, t))) := fun t x ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      show volume.restrict (Ioo 0 (vorticityMag u (x, t))) =
        (volume.restrict (Ioi (0 : ℝ))).restrict (Ioo 0 (vorticityMag u (x, t))) by
        rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self],
      ← lintegral_indicator measurableSet_Ioo]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
    rw [ENNReal.ofReal_mul hν, ofReal_dirRealIntegrand_eq]
    by_cases ha : a ∈ Ioo 0 (vorticityMag u (x, t))
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha, mul_zero]
  simp_rw [hslice, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
private lemma ampThresholdMeasure_apply {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) {B : Set (ThresholdSlab t₀ t₁)} (hB : MeasurableSet B) :
    ampThresholdMeasure ν p t₀ t₁ u B = ENNReal.ofReal ν * ∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3,
        (thresholdSlabToReal t₀ t₁ '' B).indicator 1 (t, x, vorticityMag u (x, t)) *
          ENNReal.ofReal (vorticityMag u (x, t) ^ (p - 2) *
            ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) := by
  have hB' : MeasurableSet (thresholdSlabToReal t₀ t₁ '' B) :=
    (measurableEmbedding_thresholdSlabToReal t₀ t₁).measurableSet_image.mpr hB
  have hΨ_meas : Measurable (ampGraphMap t₀ t₁ u) := (continuous_ampGraphMap hu).measurable
  have hsup_meas : MeasurableSet (superlevelSlab u t₀ t₁ 0) := measurableSet_superlevelSlab_zero hu
  rw [ampThresholdMeasure_def, Measure.map_apply hΨ_meas hB, withDensity_apply _ (hΨ_meas hB),
    ← lintegral_indicator (hΨ_meas hB)]
  have hemb := MeasurableEmbedding.subtype_coe hsup_meas
  have hmp := measurePreserving_subtype_coe hsup_meas (μa := volume)
  let h : Spacetime3 → ℝ≥0∞ := fun z ↦
    (thresholdSlabToReal t₀ t₁ '' B).indicator 1 (z.2, z.1, vorticityMag u z) *
      ENNReal.ofReal (vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)
  have hh_meas : Measurable h := ((measurable_const.indicator hB').comp
      (measurable_snd.prodMk (measurable_fst.prodMk (continuous_vorticityMag hu).measurable))).mul
      (ENNReal.measurable_ofReal.comp
        (((continuous_vorticityMag hu).measurable.pow_const (p - 2)).mul
          (measurable_grad_vorticityMag_norm_sq hu)))
  have hsub_eq : ∀ z : superlevelSlab u t₀ t₁ 0,
      (ampGraphMap t₀ t₁ u ⁻¹' B).indicator (fun w : superlevelSlab u t₀ t₁ 0 ↦ ENNReal.ofReal
        (ν * vorticityMag u w.1 ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, w.1.2)) w.1.1‖ ^ 2)) z =
      ENNReal.ofReal ν * h z.1 := fun z ↦ by
    have hmem_iff : ampGraphMap t₀ t₁ u z ∈ B ↔
        (z.1.2, z.1.1, vorticityMag u z.1) ∈ thresholdSlabToReal t₀ t₁ '' B := by
      rw [mem_image_thresholdSlabToReal_iff]
      exact ⟨fun hm ↦ ⟨(mem_superlevelSlab_iff.mp z.2).1, (mem_superlevelSlab_iff.mp z.2).2, hm⟩,
        fun ⟨_, _, hm⟩ ↦ hm⟩
    by_cases hzB : z ∈ ampGraphMap t₀ t₁ u ⁻¹' B
    · dsimp only [h]
      rw [Set.indicator_of_mem hzB, Set.indicator_of_mem (hmem_iff.mp hzB), Pi.one_apply, one_mul,
        mul_assoc, ENNReal.ofReal_mul hν]
    · dsimp only [h]
      rw [Set.indicator_of_notMem hzB, Set.indicator_of_notMem (fun hc ↦ hzB (hmem_iff.mpr hc)),
        zero_mul, mul_zero]
  simp_rw [hsub_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hemb.lintegral_map (f := h), hmp.map_eq]
  have hsup_eq_slab : ∫⁻ z in superlevelSlab u t₀ t₁ 0, h z = ∫⁻ z in spacetimeSlab t₀ t₁, h z := by
    rw [← lintegral_indicator hsup_meas, spacetimeSlab_def,
      ← lintegral_indicator (MeasurableSet.univ.prod measurableSet_Icc)]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzt : z.2 ∈ Icc t₀ t₁
    · have hzs : z ∈ univ ×ˢ Icc t₀ t₁ := ⟨trivial, hzt⟩
      by_cases hzf : 0 < vorticityMag u z
      · rw [Set.indicator_of_mem (mem_superlevelSlab_iff.mpr ⟨hzt, hzf⟩), Set.indicator_of_mem hzs]
      · have hnotB' : (z.2, z.1, vorticityMag u z) ∉ thresholdSlabToReal t₀ t₁ '' B := by
          rw [mem_image_thresholdSlabToReal_iff]; rintro ⟨_, ha, _⟩; exact hzf ha
        dsimp only [h]
        rw [Set.indicator_of_notMem (fun hc ↦ hzf (mem_superlevelSlab_iff.mp hc).2),
          Set.indicator_of_mem hzs, Set.indicator_of_notMem hnotB', zero_mul]
    · rw [Set.indicator_of_notMem (fun hc ↦ hzt (mem_superlevelSlab_iff.mp hc).1),
        Set.indicator_of_notMem (fun hc : z ∈ univ ×ˢ Icc t₀ t₁ ↦ hzt hc.2)]
  rw [hsup_eq_slab, setLIntegral_spacetimeSlab_eq hh_meas]

/-- Explicit Borel evaluation formula for the threshold-dissipation measure $\mathfrak{m}_p(B)$. -/
theorem thresholdMeasure_apply {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) {B : Set (ThresholdSlab t₀ t₁)} (hB : MeasurableSet B) :
    thresholdMeasure ν p t₀ t₁ u B = ENNReal.ofReal ν * (∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3,
          ∫⁻ a in Ioo 0 (vorticityMag u (x, t)),
            (thresholdSlabToReal t₀ t₁ '' B).indicator 1 (t, x, a) *
              ENNReal.ofReal (a ^ (p - 2) * vorticityMag u (x, t) *
                velGradNormSq (spatialVelGrad (vorticityDir u) (x, t)))) +
        ENNReal.ofReal ν * ∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3,
          (thresholdSlabToReal t₀ t₁ '' B).indicator 1 (t, x, vorticityMag u (x, t)) *
            ENNReal.ofReal (vorticityMag u (x, t) ^ (p - 2) *
              ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) := by
  rw [thresholdMeasure_apply_add, dirThresholdMeasure_apply hν hu hB,
    ampThresholdMeasure_apply hν hu hB]

/-- Real-valued Bochner evaluation formula for `(thresholdMeasure ν p t₀ t₁ u B).toReal` on any
Borel set `B` of finite threshold measure. -/
theorem thresholdMeasure_toReal_apply {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) {B : Set (ThresholdSlab t₀ t₁)} (hB : MeasurableSet B)
    (hfin : thresholdMeasure ν p t₀ t₁ u B ≠ ⊤) :
    (thresholdMeasure ν p t₀ t₁ u B).toReal =
      ν * (∫ t in Icc t₀ t₁, ∫ x : Vec3, ∫ a in Ioo 0 (vorticityMag u (x, t)),
          (thresholdSlabToReal t₀ t₁ '' B).indicator (1 : ℝ × Vec3 × ℝ → ℝ) (t, x, a) *
            (a ^ (p - 2) * vorticityMag u (x, t) *
              velGradNormSq (spatialVelGrad (vorticityDir u) (x, t)))) +
        ν * ∫ t in Icc t₀ t₁, ∫ x : Vec3,
          (thresholdSlabToReal t₀ t₁ '' B).indicator (1 : ℝ × Vec3 × ℝ → ℝ)
              (t, x, vorticityMag u (x, t)) *
            (vorticityMag u (x, t) ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · rw [thresholdMeasure_apply le_rfl hu hB, ENNReal.ofReal_zero, zero_mul, zero_mul, zero_add,
      ENNReal.toReal_zero, zero_mul, zero_mul, zero_add]
  · rw [thresholdMeasure_apply_add] at hfin ⊢
    obtain ⟨hdir_top, hamp_top⟩ := ENNReal.add_ne_top.mp hfin
    rw [ENNReal.toReal_add hdir_top hamp_top]
    let B' : Set (ℝ × Vec3 × ℝ) := thresholdSlabToReal t₀ t₁ '' B
    have hB' := (measurableEmbedding_thresholdSlabToReal t₀ t₁).measurableSet_image.mpr hB
    have hν_ne : ENNReal.ofReal ν ≠ 0 := (ENNReal.ofReal_pos.mpr hν_pos).ne'
    refine congr_arg₂ (· + ·) ?_ ?_
    · rw [dirThresholdMeasure_apply hν hu hB] at hdir_top ⊢
      have hI1_top := fun hc ↦ hdir_top
        ((congr_arg (ENNReal.ofReal ν * ·) hc).trans (ENNReal.mul_top hν_ne))
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hν]; congr 1
      have hF_meas := measurable_dirRealIntegrand (p := p) hu hB'
      let μ3 : Measure (ℝ × Vec3 × ℝ) :=
        (volume.restrict (Icc t₀ t₁)).prod (volume.prod (volume : Measure ℝ))
      have hlint_eq : ∫⁻ r, ENNReal.ofReal (dirRealIntegrand p u B' r) ∂μ3 =
          ∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3, ∫⁻ a in Ioo 0 (vorticityMag u (x, t)),
            B'.indicator 1 (t, x, a) * ENNReal.ofReal (a ^ (p - 2) * vorticityMag u (x, t) *
              velGradNormSq (spatialVelGrad (vorticityDir u) (x, t))) := by
        rw [lintegral_prod (fun r ↦ ENNReal.ofReal (dirRealIntegrand p u B' r))
          (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        have hm_xa : Measurable (fun xa : Vec3 × ℝ ↦
            ENNReal.ofReal (dirRealIntegrand p u B' (t, xa.1, xa.2))) :=
          (ENNReal.measurable_ofReal.comp hF_meas).comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
        rw [lintegral_prod (fun xa : Vec3 × ℝ ↦
          ENNReal.ofReal (dirRealIntegrand p u B' (t, xa.1, xa.2))) hm_xa.aemeasurable]
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_indicator measurableSet_Ioo]
        exact lintegral_congr fun a ↦ ofReal_dirRealIntegrand_eq t x a
      have hF_int : Integrable (dirRealIntegrand p u B') μ3 :=
        ⟨hF_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
          (ae_of_all _ dirRealIntegrand_nonneg)).mpr (hlint_eq.trans_lt (Ne.lt_top hI1_top))⟩
      rw [← hlint_eq, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ dirRealIntegrand_nonneg)
        hF_meas.aestronglyMeasurable, integral_prod (dirRealIntegrand p u B') hF_int]
      refine integral_congr_ae (hF_int.prod_right_ae.mono fun t ht ↦ ?_)
      dsimp only; rw [integral_prod (fun xa : Vec3 × ℝ ↦ dirRealIntegrand p u B' (t, xa)) ht]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      dsimp only [dirRealIntegrand]; split_ifs with hc
      · rw [Set.indicator_of_mem (s := Ioo 0 (vorticityMag u (x, t))) hc]
      · rw [Set.indicator_of_notMem (s := Ioo 0 (vorticityMag u (x, t))) hc]
    · rw [ampThresholdMeasure_apply hν hu hB] at hamp_top ⊢
      have hI2_top := fun hc ↦ hamp_top
        ((congr_arg (ENNReal.ofReal ν * ·) hc).trans (ENNReal.mul_top hν_ne))
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hν]; congr 1; let G : Spacetime3 → ℝ := fun z ↦
        B'.indicator (1 : ℝ × Vec3 × ℝ → ℝ) (z.2, z.1, vorticityMag u z) *
          (vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)
      have hG_nn : ∀ z, 0 ≤ G z := fun z ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (mul_nonneg (Real.rpow_nonneg (by rw [vorticityMag_def]; positivity) _) (sq_nonneg _))
      have hG_meas : Measurable G := ((measurable_const.indicator hB').comp
          (measurable_snd.prodMk (measurable_fst.prodMk (continuous_vorticityMag hu).measurable)))
          |>.mul (((continuous_vorticityMag hu).measurable.pow_const (p - 2)).mul
            (measurable_grad_vorticityMag_norm_sq hu))
      have hG_lint : ∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal (G z) =
          ∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3, B'.indicator 1 (t, x, vorticityMag u (x, t)) *
            ENNReal.ofReal (vorticityMag u (x, t) ^ (p - 2) *
              ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ^ 2) := by
        rw [setLIntegral_spacetimeSlab_eq (h := fun z ↦ ENNReal.ofReal (G z))
          (ENNReal.measurable_ofReal.comp hG_meas)]
        refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ lintegral_congr fun x ↦ ?_
        dsimp only [G]
        by_cases hm : (t, x, vorticityMag u (x, t)) ∈ B'
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Pi.one_apply, Pi.one_apply, one_mul,
            one_mul]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul, zero_mul,
            ENNReal.ofReal_zero]
      have hG_int : Integrable G (volume.restrict (spacetimeSlab t₀ t₁)) :=
        ⟨hG_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
          (ae_of_all _ hG_nn)).mpr (hG_lint.trans_lt (Ne.lt_top hI2_top))⟩
      have hG_int_prod : Integrable G (volume.prod (volume.restrict (Icc t₀ t₁))) := by
        rwa [spacetimeSlab_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
          Measure.restrict_univ] at hG_int
      rw [← hG_lint, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG_nn)
        hG_meas.aestronglyMeasurable, spacetimeSlab_def, Measure.volume_eq_prod,
        ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm G hG_int_prod]

/-- Evaluation of `ambientThresholdMeasure` on any Borel subset `E : Set ThresholdPhaseSpace`. -/
theorem ambientThresholdMeasure_apply {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {E : Set ThresholdPhaseSpace} (hE : MeasurableSet E) :
    ambientThresholdMeasure ν p t₀ t₁ u E =
      thresholdMeasure ν p t₀ t₁ u (thresholdSlabToAmbient t₀ t₁ ⁻¹' E) := by
  rw [ambientThresholdMeasure_def,
    Measure.map_apply (continuous_thresholdSlabToAmbient t₀ t₁).measurable hE]
private lemma rpow_le_max_of_mem_Icc {a_min a_max a q : ℝ} (ha_min : 0 < a_min)
    (h1 : a_min ≤ a) (h2 : a ≤ a_max) : a ^ q ≤ max (a_min ^ q) (a_max ^ q) := by
  rcases le_or_gt 0 q with hq | hq
  · exact (Real.rpow_le_rpow (ha_min.le.trans h1) h2 hq).trans (le_max_right _ _)
  · have hinv : a_min ^ (-q) ≤ a ^ (-q) := Real.rpow_le_rpow ha_min.le h1 (by linarith)
    have hle : a ^ q ≤ a_min ^ q := by
      rw [show q = -(-q) by ring, Real.rpow_neg (ha_min.le.trans h1), Real.rpow_neg ha_min.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha_min _) hinv
    exact hle.trans (le_max_left _ _)
private lemma polar_bounds_of_pos {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u)
    {z : Spacetime3} {a_min Cgrad : ℝ} (ha_min : 0 < a_min) (hf_ge : a_min ≤ vorticityMag u z)
    (hCgrad : velGradNormSq (spatialVelGrad (vorticity u) z) ≤ Cgrad) :
    vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z) ≤ Cgrad / a_min ∧
      ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 ≤ Cgrad := by
  have hf_pos : 0 < vorticityMag u z := lt_of_lt_of_le ha_min hf_ge
  have hpolar := polar_eq_of_pos hu hf_pos
  have hd_nn := mul_nonneg (sq_nonneg (vorticityMag u z))
    (velGradNormSq_nonneg (spatialVelGrad (vorticityDir u) z))
  refine ⟨?_, by linarith⟩
  rw [le_div_iff₀ ha_min]
  calc vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z) * a_min
      ≤ vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z) * vorticityMag u z :=
        mul_le_mul_of_nonneg_left hf_ge (mul_nonneg hf_pos.le (velGradNormSq_nonneg _))
    _ = vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by ring
    _ ≤ Cgrad := by linarith [sq_nonneg ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖]
private lemma thresholdMeasure_le_abs (ν p t₀ t₁ : ℝ) {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) {B : Set (ThresholdSlab t₀ t₁)} (hB : MeasurableSet B) :
    thresholdMeasure ν p t₀ t₁ u B ≤ thresholdMeasure |ν| p t₀ t₁ u B := by
  rw [thresholdMeasure_apply_add, thresholdMeasure_apply_add]; refine add_le_add ?_ ?_
  · rw [dirThresholdMeasure_def, dirThresholdMeasure_def]
    refine (withDensity_mono (ae_of_all _ fun q ↦ ?_)) B
    rw [dirThresholdDensity_apply, dirThresholdDensity_apply]; split_ifs with hlt
    · refine ENNReal.ofReal_le_ofReal ?_
      have hnn : 0 ≤ (q.2.2 : ℝ) ^ (p - 2) * (vorticityMag u (q.2.1, (q.1 : ℝ)) *
          velGradNormSq (spatialVelGrad (vorticityDir u) (q.2.1, (q.1 : ℝ)))) :=
        mul_nonneg (Real.rpow_nonneg q.2.2.2.le _)
          (mul_nonneg (lt_trans q.2.2.2 hlt).le (velGradNormSq_nonneg _))
      rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self ν) hnn
    · exact le_rfl
  · have hΨ := (continuous_ampGraphMap (t₀ := t₀) (t₁ := t₁) hu).measurable
    rw [ampThresholdMeasure_def, ampThresholdMeasure_def, Measure.map_apply hΨ hB,
      Measure.map_apply hΨ hB]
    refine (withDensity_mono (ae_of_all _ fun z ↦ ENNReal.ofReal_le_ofReal ?_))
      (ampGraphMap t₀ t₁ u ⁻¹' B)
    have hnn : 0 ≤ vorticityMag u z.1 ^ (p - 2) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.1.2)) z.1.1‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (mem_superlevelSlab_iff.mp z.2).2.le _) (sq_nonneg _)
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self ν) hnn
private lemma double_lintegral_lt_top_of_le {t₀ t₁ R : ℝ} {c : ℝ≥0∞} (hc : c < ⊤)
    {G : ℝ → Vec3 → ℝ≥0∞} (hG : ∀ t ∈ Icc t₀ t₁, ∀ x : Vec3,
      G t x ≤ (Metric.closedBall (0 : Vec3) R).indicator (fun _ ↦ c) x) :
    (∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3, G t x) < ⊤ := by
  have hx : ∫⁻ x : Vec3, (Metric.closedBall (0 : Vec3) R).indicator (fun _ ↦ c) x =
      c * volume (Metric.closedBall (0 : Vec3) R) := by
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc fun t ht ↦
    (lintegral_mono (hG t ht)).trans_eq hx) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hc measure_closedBall_lt_top) measure_Icc_lt_top
private lemma triple_lintegral_lt_top_of_le {t₀ t₁ a_min a_max R : ℝ} {c : ℝ≥0∞} (hc : c < ⊤)
    {b : ℝ → Vec3 → ℝ} {F : ℝ → Vec3 → ℝ → ℝ≥0∞}
    (h0 : ∀ t ∈ Icc t₀ t₁, ∀ x : Vec3, x ∉ Metric.closedBall (0 : Vec3) R →
      ∀ a ∈ Ioo 0 (b t x), F t x a = 0)
    (hle : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Metric.closedBall (0 : Vec3) R, ∀ a ∈ Ioo 0 (b t x),
      F t x a ≤ (Icc a_min a_max).indicator (fun _ ↦ c) a) :
    (∫⁻ t in Icc t₀ t₁, ∫⁻ x : Vec3, ∫⁻ a in Ioo 0 (b t x), F t x a) < ⊤ := by
  have ha_eq : ∫⁻ a : ℝ, (Icc a_min a_max).indicator (fun _ ↦ c) a =
      c * volume (Icc a_min a_max) := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
  refine double_lintegral_lt_top_of_le (R := R) (c := c * volume (Icc a_min a_max))
    (ENNReal.mul_lt_top hc
      (measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := a_min) (b := a_max))) fun t ht x ↦ ?_
  by_cases hxR : x ∈ Metric.closedBall (0 : Vec3) R
  · rw [Set.indicator_of_mem hxR, ← lintegral_indicator measurableSet_Ioo, ← ha_eq]
    refine lintegral_mono fun a ↦ ?_
    by_cases ha : a ∈ Ioo 0 (b t x)
    · rw [Set.indicator_of_mem ha]; exact hle t ht x hxR a ha
    · rw [Set.indicator_of_notMem ha]; exact bot_le
  · rw [Set.indicator_of_notMem hxR, nonpos_iff_eq_zero]
    exact (setLIntegral_congr_fun measurableSet_Ioo (h0 t ht x hxR)).trans lintegral_zero

/-- Every compact subset $K \subseteq \mathcal{X}_I$ has strictly finite threshold-dissipation
measure $\mathfrak{m}_p(K) < \infty$ whenever $u$ is $C^2$. -/
theorem thresholdMeasure_isCompact_lt_top {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) {K : Set (ThresholdSlab t₀ t₁)} (hK : IsCompact K) :
    thresholdMeasure ν p t₀ t₁ u K < ⊤ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · rw [measure_empty]; exact ENNReal.zero_lt_top
  · have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    refine lt_of_le_of_lt (thresholdMeasure_le_abs ν p t₀ t₁ hu hK_meas) ?_
    have ha_cont : Continuous (fun q : ThresholdSlab t₀ t₁ ↦ (q.2.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    obtain ⟨q_min, _, hq_min⟩ := hK.exists_isMinOn hK_ne ha_cont.continuousOn
    obtain ⟨q_max, _, hq_max⟩ := hK.exists_isMaxOn hK_ne ha_cont.continuousOn
    let a_min : ℝ := (q_min.2.2 : ℝ); let a_max : ℝ := (q_max.2.2 : ℝ)
    have ha_min_pos : 0 < a_min := q_min.2.2.2
    obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn
      ((continuous_fst.comp continuous_snd).norm).continuousOn
    let R : ℝ := max R₀ 0
    have hR_mem : ∀ {q : ThresholdSlab t₀ t₁}, q ∈ K → q.2.1 ∈ Metric.closedBall (0 : Vec3) R :=
      fun hq ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((Real.le_norm_self _).trans (hR₀ _ hq)).trans (le_max_left R₀ 0)
    have hScpt : IsCompact (Metric.closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁) :=
      (isCompact_closedBall (0 : Vec3) R).prod isCompact_Icc
    obtain ⟨C₀, hC₀⟩ := hScpt.exists_bound_of_continuousOn
      (continuous_velGradNormSq_vorticity hu).continuousOn
    let Cgrad : ℝ := max C₀ 0
    have hCgrad_bound : ∀ z ∈ Metric.closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁,
        velGradNormSq (spatialVelGrad (vorticity u) z) ≤ Cgrad :=
      fun z hz ↦ ((Real.le_norm_self _).trans (hC₀ z hz)).trans (le_max_left C₀ 0)
    let Cp : ℝ := max (a_min ^ (p - 2)) (a_max ^ (p - 2))
    have hCp_nn : 0 ≤ Cp := le_max_of_le_left (Real.rpow_nonneg ha_min_pos.le _)
    rw [thresholdMeasure_apply (abs_nonneg ν) hu hK_meas]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
    · apply triple_lintegral_lt_top_of_le (a_min := a_min) (a_max := a_max) (R := R)
        (c := ENNReal.ofReal (Cp * (Cgrad / a_min))) ENNReal.ofReal_lt_top
      · intro t _ x hxR a _
        have hnot : (t, x, a) ∉ thresholdSlabToReal t₀ t₁ '' K := by
          rintro hm; obtain ⟨_, _, hqK⟩ := mem_image_thresholdSlabToReal_iff.mp hm
          have hmem := hR_mem hqK; dsimp only at hmem; exact hxR hmem
        rw [Set.indicator_of_notMem hnot, zero_mul]
      · intro t _ x hxR a ha
        by_cases hm : (t, x, a) ∈ thresholdSlabToReal t₀ t₁ '' K
        · obtain ⟨ht', _, hqK⟩ := mem_image_thresholdSlabToReal_iff.mp hm
          have hIcc : a ∈ Icc a_min a_max := ⟨hq_min hqK, hq_max hqK⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hIcc, Pi.one_apply, one_mul, mul_assoc]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul
            (rpow_le_max_of_mem_Icc ha_min_pos hIcc.1 hIcc.2)
            ((polar_bounds_of_pos hu ha_min_pos (hIcc.1.trans ha.2.le)
              (hCgrad_bound (x, t) ⟨hxR, ht'⟩)).1)
            (mul_nonneg (lt_trans ha.1 ha.2).le (velGradNormSq_nonneg _)) hCp_nn)
        · rw [Set.indicator_of_notMem hm, zero_mul]; exact bot_le
    · apply double_lintegral_lt_top_of_le (R := R) (c := ENNReal.ofReal (Cp * Cgrad))
        ENNReal.ofReal_lt_top
      intro t _ x
      by_cases hm : (t, x, vorticityMag u (x, t)) ∈ thresholdSlabToReal t₀ t₁ '' K
      · obtain ⟨ht', _, hqK⟩ := mem_image_thresholdSlabToReal_iff.mp hm
        have hxR := hR_mem hqK; dsimp only at hxR
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hxR, Pi.one_apply, one_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul
          (rpow_le_max_of_mem_Icc ha_min_pos (hq_min hqK) (hq_max hqK))
          ((polar_bounds_of_pos hu ha_min_pos (hq_min hqK)
            (hCgrad_bound (x, t) ⟨hxR, ht'⟩)).2) (sq_nonneg _) hCp_nn)
      · rw [Set.indicator_of_notMem hm, zero_mul]; exact bot_le

/-- Local finiteness of `thresholdMeasure ν p t₀ t₁ u` on `ThresholdSlab t₀ t₁` for $C^2$ $u$. -/
theorem isLocallyFiniteMeasure_thresholdMeasure {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) : IsLocallyFiniteMeasure (thresholdMeasure ν p t₀ t₁ u) :=
  ⟨fun q ↦ let ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds q
    ⟨K, hKn, thresholdMeasure_isCompact_lt_top hu hKc⟩⟩

/-- Outer and compact-inner Borel regularity of `thresholdMeasure ν p t₀ t₁ u` for $C^2$ $u$. -/
theorem regular_thresholdMeasure {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) : (thresholdMeasure ν p t₀ t₁ u).Regular := by
  have := isLocallyFiniteMeasure_thresholdMeasure (ν := ν) (p := p) (t₀ := t₀) (t₁ := t₁) hu
  infer_instance

/-- Compact subsets of `ThresholdPhaseSpace` have strictly finite `ambientThresholdMeasure`. -/
theorem ambientThresholdMeasure_isCompact_lt_top {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) {K : Set ThresholdPhaseSpace} (hK : IsCompact K) :
    ambientThresholdMeasure ν p t₀ t₁ u K < ⊤ := by
  rw [ambientThresholdMeasure_apply hK.isClosed.measurableSet]
  exact thresholdMeasure_isCompact_lt_top hu
    ((isClosedEmbedding_thresholdSlabToAmbient t₀ t₁).isCompact_preimage hK)

/-- Local finiteness of `ambientThresholdMeasure ν p t₀ t₁ u` on `ThresholdPhaseSpace`. -/
theorem isLocallyFiniteMeasure_ambientThresholdMeasure {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) : IsLocallyFiniteMeasure (ambientThresholdMeasure ν p t₀ t₁ u) :=
  ⟨fun q ↦ let ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds q
    ⟨K, hKn, ambientThresholdMeasure_isCompact_lt_top hu hKc⟩⟩

/-- Outer and compact-inner Borel regularity of `ambientThresholdMeasure ν p t₀ t₁ u`. -/
theorem regular_ambientThresholdMeasure {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) : (ambientThresholdMeasure ν p t₀ t₁ u).Regular := by
  have := isLocallyFiniteMeasure_ambientThresholdMeasure (ν := ν) (p := p) (t₀ := t₀) (t₁ := t₁) hu
  infer_instance

/-- Ambient threshold-dissipation measure bundled as a nonnegative `RadonMeasure` on
`ThresholdPhaseSpace = Vec3 × ℝ × Set.Ioi (0 : ℝ)`. -/
def ambientThresholdRadonMeasure (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3)
    (hu : ContDiff ℝ 2 u) : RadonMeasure ThresholdPhaseSpace :=
  ⟨ambientThresholdMeasure ν p t₀ t₁ u, isLocallyFiniteMeasure_ambientThresholdMeasure hu,
    regular_ambientThresholdMeasure hu⟩
lemma ambientThresholdRadonMeasure_def (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3)
    (hu : ContDiff ℝ 2 u) : ambientThresholdRadonMeasure ν p t₀ t₁ u hu =
      ⟨ambientThresholdMeasure ν p t₀ t₁ u, isLocallyFiniteMeasure_ambientThresholdMeasure hu,
        regular_ambientThresholdMeasure hu⟩ := rfl
@[simp, grind =] lemma toMeasure_ambientThresholdRadonMeasure (ν p t₀ t₁ : ℝ)
    (u : Spacetime3 → Vec3) (hu : ContDiff ℝ 2 u) :
    (ambientThresholdRadonMeasure ν p t₀ t₁ u hu).toMeasure =
      ambientThresholdMeasure ν p t₀ t₁ u := rfl
private lemma lintegral_Ioo_rpow_sub_two {p F : ℝ} (hp : 1 < p) (hF : 0 ≤ F) :
    ∫⁻ a in Ioo 0 F, ENNReal.ofReal (a ^ (p - 2)) = ENNReal.ofReal (F ^ (p - 1) / (p - 1)) := by
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hm1 : -1 < p - 2 := by linarith
    have hint_Ioc : IntegrableOn (fun a : ℝ ↦ a ^ (p - 2)) (Ioc 0 F) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hF_pos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hm1)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 F)] fun a : ℝ ↦ a ^ (p - 2) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with a ha
      exact Real.rpow_nonneg ha.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_Ioc.congr_set_ae Ioo_ae_eq_Ioc) hnn,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hF_pos.le,
      integral_rpow (Or.inl hm1), show p - 2 + 1 = p - 1 by ring,
      Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
private lemma indicator_preimage_spacetimeProj_eq {t₀ t₁ : ℝ} {S : Set Spacetime3}
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (x : Vec3) {a : ℝ} (ha : 0 < a) :
    (thresholdSlabToReal t₀ t₁ ''
      ((fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ))) ⁻¹' S)).indicator
        (1 : ℝ × Vec3 × ℝ → ℝ≥0∞) (t, x, a) = S.indicator 1 (x, t) := by
  by_cases hxS : (x, t) ∈ S
  · rw [Set.indicator_of_mem (mem_image_thresholdSlabToReal_iff.mpr ⟨ht, ha, hxS⟩),
      Set.indicator_of_mem hxS, Pi.one_apply, Pi.one_apply]
  · have hnot : (t, x, a) ∉ thresholdSlabToReal t₀ t₁ ''
        ((fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ))) ⁻¹' S) := by
      rw [mem_image_thresholdSlabToReal_iff]; rintro ⟨_, _, hm⟩; exact hxS hm
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hxS]
private lemma dirThresholdMeasure_preimage_spacetime_eq {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hp : 1 < p) (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) {S : Set Spacetime3} (hS : MeasurableSet S) :
    dirThresholdMeasure ν p t₀ t₁ u ((fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ))) ⁻¹' S) =
      ENNReal.ofReal (ν / (p - 1)) * ∫⁻ z in S ∩ spacetimeSlab t₀ t₁,
        ENNReal.ofReal (vorticityMag u z ^ p *
          velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  rw [dirThresholdMeasure_apply hν hu (measurable_slabSpacetimeProj t₀ t₁ hS)]
  have hinner : ∀ t ∈ Icc t₀ t₁, ∀ x : Vec3, ∫⁻ a in Ioo 0 (vorticityMag u (x, t)),
        (thresholdSlabToReal t₀ t₁ ''
          ((fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ))) ⁻¹' S)).indicator 1 (t, x, a) *
          ENNReal.ofReal (a ^ (p - 2) * vorticityMag u (x, t) *
            velGradNormSq (spatialVelGrad (vorticityDir u) (x, t))) =
      ENNReal.ofReal ((p - 1)⁻¹) * S.indicator (fun z ↦ ENNReal.ofReal
        (vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z))) (x, t) := by
    intro t ht x
    have hf_nn : 0 ≤ vorticityMag u (x, t) := by rw [vorticityMag_def]; positivity
    have hcongr : ∫⁻ a in Ioo 0 (vorticityMag u (x, t)), (thresholdSlabToReal t₀ t₁ ''
          ((fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ))) ⁻¹' S)).indicator 1 (t, x, a) *
          ENNReal.ofReal (a ^ (p - 2) * vorticityMag u (x, t) *
            velGradNormSq (spatialVelGrad (vorticityDir u) (x, t))) =
        S.indicator 1 (x, t) *
          (∫⁻ a in Ioo 0 (vorticityMag u (x, t)), ENNReal.ofReal (a ^ (p - 2)) *
            ENNReal.ofReal (vorticityMag u (x, t) *
              velGradNormSq (spatialVelGrad (vorticityDir u) (x, t)))) := by
      rw [← lintegral_const_mul' _ _ (by by_cases h : (x, t) ∈ S <;> simp [h])]
      refine setLIntegral_congr_fun measurableSet_Ioo fun a ha ↦ ?_
      rw [indicator_preimage_spacetimeProj_eq ht x ha.1, mul_assoc,
        ENNReal.ofReal_mul (Real.rpow_nonneg ha.1.le _)]
    rw [hcongr, lintegral_mul_const _ (f := fun a : ℝ ↦ ENNReal.ofReal (a ^ (p - 2)))
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 2))),
      lintegral_Ioo_rpow_sub_two hp hf_nn,
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hf_nn _) hp1_pos.le)]
    have hpow : vorticityMag u (x, t) ^ (p - 1) / (p - 1) *
        (vorticityMag u (x, t) * velGradNormSq (spatialVelGrad (vorticityDir u) (x, t))) =
        (p - 1)⁻¹ * (vorticityMag u (x, t) ^ p *
          velGradNormSq (spatialVelGrad (vorticityDir u) (x, t))) := by
      have hp_mul : vorticityMag u (x, t) ^ (p - 1) * vorticityMag u (x, t) =
          vorticityMag u (x, t) ^ p := by
        rcases eq_or_lt_of_le hf_nn with h0 | hf_pos
        · rw [← h0, mul_zero, Real.zero_rpow hp_pos.ne']
        · calc vorticityMag u (x, t) ^ (p - 1) * vorticityMag u (x, t)
              = vorticityMag u (x, t) ^ (p - 1) * vorticityMag u (x, t) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = vorticityMag u (x, t) ^ p := by
                rw [← Real.rpow_add hf_pos]; congr 1; ring
      calc vorticityMag u (x, t) ^ (p - 1) / (p - 1) *
            (vorticityMag u (x, t) * velGradNormSq (spatialVelGrad (vorticityDir u) (x, t)))
          = (p - 1)⁻¹ * ((vorticityMag u (x, t) ^ (p - 1) * vorticityMag u (x, t)) *
              velGradNormSq (spatialVelGrad (vorticityDir u) (x, t))) := by ring
        _ = _ := by rw [hp_mul]
    rw [hpow, ENNReal.ofReal_mul (inv_nonneg.mpr hp1_pos.le)]
    by_cases hxS : (x, t) ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, zero_mul, mul_zero]
  have hm_ind : Measurable (fun z : Spacetime3 ↦ S.indicator (fun w ↦ ENNReal.ofReal
      (vorticityMag u w ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) w))) z) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_rpow_mul_velGradNormSq_vorticityDir hu hp_pos)).indicator hS
  rw [setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
      simp_rw [hinner t ht]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top],
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul hν,
    ← div_eq_mul_inv, ← setLIntegral_spacetimeSlab_eq hm_ind, lintegral_indicator hS,
    Measure.restrict_restrict hS]
private lemma ampThresholdMeasure_preimage_spacetime_eq {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) {S : Set Spacetime3} (hS : MeasurableSet S) :
    ampThresholdMeasure ν p t₀ t₁ u ((fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ))) ⁻¹' S) =
      ENNReal.ofReal ν * ∫⁻ z in S ∩ spacetimeSlab t₀ t₁,
        ENNReal.ofReal (vorticityMag u z ^ (p - 2) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := by
  rw [ampThresholdMeasure_apply hν hu (measurable_slabSpacetimeProj t₀ t₁ hS)]
  have hm_ind : Measurable (fun z : Spacetime3 ↦ S.indicator (fun w ↦ ENNReal.ofReal
      (vorticityMag u w ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, w.2)) w.1‖ ^ 2)) z) :=
    (ENNReal.measurable_ofReal.comp
      (((continuous_vorticityMag hu).measurable.pow_const (p - 2)).mul
        (measurable_grad_vorticityMag_norm_sq hu))).indicator hS
  rw [← Measure.restrict_restrict hS, ← lintegral_indicator hS,
    setLIntegral_spacetimeSlab_eq hm_ind]
  congr 1; refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ lintegral_congr fun x ↦ ?_
  rcases eq_or_lt_of_le (by rw [vorticityMag_def]; positivity : 0 ≤ vorticityMag u (x, t))
    with h0 | hf_pos
  · have hg0 : ∇ (fun y ↦ vorticityMag u (y, t)) x = 0 :=
      grad_vorticityMag_eq_zero_of_mag_eq_zero (z := (x, t)) h0.symm
    by_cases hxS : (x, t) ∈ S
    · rw [Set.indicator_of_mem hxS]; dsimp only
      rw [hg0, norm_zero, sq, mul_zero, mul_zero, ENNReal.ofReal_zero, mul_zero]
    · rw [Set.indicator_of_notMem hxS, hg0, norm_zero, sq, mul_zero, mul_zero,
        ENNReal.ofReal_zero, mul_zero]
  · rw [indicator_preimage_spacetimeProj_eq ht x hf_pos]
    by_cases hxS : (x, t) ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, zero_mul]

/-- Exact total-mass identity $\mathfrak{m}_p(\mathcal{X}_I) = \widehat{\mathfrak{Q}}_{p,I}$
valid in $[0, \infty]$ for every $p > 1$, $\nu \ge 0$, and $C^2$ velocity field $u$. -/
theorem thresholdMeasure_univ_eq_dissipativeLayerCake {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hp : 1 < p) (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) :
    thresholdMeasure ν p t₀ t₁ u univ = dissipativeLayerCake ν p u t₀ t₁ := by
  have hd := dirThresholdMeasure_preimage_spacetime_eq (t₀ := t₀) (t₁ := t₁) hp hν hu
    MeasurableSet.univ
  have ha := ampThresholdMeasure_preimage_spacetime_eq (p := p) (t₀ := t₀) (t₁ := t₁) hν hu
    MeasurableSet.univ
  rw [preimage_univ, univ_inter] at hd ha
  rw [thresholdMeasure_apply_add, hd, ha, dissipativeLayerCake_def]

/-- Total mass of `ambientThresholdMeasure` on `ThresholdPhaseSpace` equals
`dissipativeLayerCake ν p u t₀ t₁` in $[0, \infty]$ for $p > 1$, $\nu \ge 0$, and $C^2$ $u$. -/
theorem ambientThresholdMeasure_univ_eq_dissipativeLayerCake {ν p t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} (hp : 1 < p) (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) :
    ambientThresholdMeasure ν p t₀ t₁ u univ = dissipativeLayerCake ν p u t₀ t₁ := by
  rw [ambientThresholdMeasure_apply MeasurableSet.univ, preimage_univ,
    thresholdMeasure_univ_eq_dissipativeLayerCake hp hν hu]

/-- Real-valued total-mass identity `(thresholdMeasure ν p t₀ t₁ u univ).toReal =
dissipativeLayerCakeReal ν p u t₀ t₁` whenever $\mathfrak{m}_p(\mathcal{X}_I) < \infty$. -/
theorem thresholdMeasure_univ_toReal_eq_dissipativeLayerCakeReal {ν p t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} (hp : 1 < p) (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u)
    (hfin : thresholdMeasure ν p t₀ t₁ u univ ≠ ⊤) :
    (thresholdMeasure ν p t₀ t₁ u univ).toReal = dissipativeLayerCakeReal ν p u t₀ t₁ := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · rw [thresholdMeasure_univ_eq_dissipativeLayerCake hp le_rfl hu, dissipativeLayerCake_def,
      dissipativeLayerCakeReal_def, zero_div, ENNReal.ofReal_zero, zero_mul, zero_mul, zero_add,
      ENNReal.toReal_zero, zero_mul, zero_mul, zero_add]
  · rw [thresholdMeasure_univ_eq_dissipativeLayerCake hp hν hu] at hfin ⊢
    rw [dissipativeLayerCake_def] at hfin ⊢; rw [dissipativeLayerCakeReal_def]
    obtain ⟨ht1, ht2⟩ := ENNReal.add_ne_top.mp hfin
    rw [ENNReal.toReal_add ht1 ht2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg hν (by linarith)), ENNReal.toReal_ofReal hν]
    have hm1 := measurable_rpow_mul_velGradNormSq_vorticityDir hu (by linarith : 0 < p)
    have hm2 := ((continuous_vorticityMag hu).measurable.pow_const (p - 2)).mul
      (measurable_grad_vorticityMag_norm_sq hu)
    have hnn1 : ∀ z : Spacetime3,
        0 ≤ vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z) := fun z ↦
      mul_nonneg (Real.rpow_nonneg (by rw [vorticityMag_def]; positivity) _)
        (velGradNormSq_nonneg _)
    have hnn2 : ∀ z : Spacetime3,
        0 ≤ vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := fun z ↦
      mul_nonneg (Real.rpow_nonneg (by rw [vorticityMag_def]; positivity) _) (sq_nonneg _)
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn1) hm1.aestronglyMeasurable,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn2) hm2.aestronglyMeasurable]
private lemma ae_spacetime_velGradNormSq_vorticity_eq {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) :
    ∀ᵐ z : Spacetime3 ∂volume, velGradNormSq (spatialVelGrad (vorticity u) z) =
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 +
          vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
  have hmeas_set : MeasurableSet {z : Spacetime3 | velGradNormSq (spatialVelGrad (vorticity u) z) =
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 +
          vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z)} := by
    have hm_dir : Measurable (fun z : Spacetime3 ↦
        vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
      simpa only [Real.rpow_two] using measurable_rpow_mul_velGradNormSq_vorticityDir hu two_pos
    exact measurableSet_eq_fun (continuous_velGradNormSq_vorticity hu).measurable
      ((measurable_grad_vorticityMag_norm_sq hu).add hm_dir)
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae hmeas_set).mpr ((Measure.ae_ae_comm hmeas_set).mpr ?_)
  refine ae_of_all _ fun t ↦ ?_
  let ωs : Vec3 → Vec3 := fun y ↦ vorticity u (y, t)
  filter_upwards [ae_velGradNormSq_eq_grad_norm_sq_add_dir_sq
    ((contDiff_one_vorticity hu).comp (contDiff_id.prodMk contDiff_const))] with x hx
  rw [spatialVelGrad_eq_spatialGradVec, show (fun y ↦ vorticityMag u (y, t)) = fun y ↦ ‖ωs y‖ from
      funext fun y ↦ vorticityMag_def u (y, t),
    vorticityMag_def u (x, t), spatialVelGrad_eq_spatialGradVec,
    show (fun y ↦ vorticityDir u (y, t)) = vorticityDirVec ωs from
      funext fun y ↦ vorticityDir_eq_vorticityDirVec u (y, t)]
  exact hx

/-- At $p = 2$, the spacetime marginal of `thresholdMeasure ν 2 t₀ t₁ u` on
`Spacetime3 = Vec3 × ℝ` under $(t, x, a) \mapsto (x, t)$ equals the viscous palinstrophy measure
$\nu \|\nabla \omega\|_{\mathrm{HS}}^2 \,dx\,dt$ restricted to `spacetimeSlab t₀ t₁`. -/
theorem map_thresholdMeasure_two_spacetime_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) :
    Measure.map (fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ))) (thresholdMeasure ν 2 t₀ t₁ u) =
      (volume.restrict (spacetimeSlab t₀ t₁)).withDensity
        (fun z ↦ ENNReal.ofReal (ν * velGradNormSq (spatialVelGrad (vorticity u) z))) := by
  ext S hS
  rw [Measure.map_apply (measurable_slabSpacetimeProj t₀ t₁) hS, thresholdMeasure_apply_add,
    dirThresholdMeasure_preimage_spacetime_eq one_lt_two hν hu hS,
    ampThresholdMeasure_preimage_spacetime_eq hν hu hS, withDensity_apply _ hS,
    Measure.restrict_restrict hS, show (2 : ℝ) - 1 = 1 by ring, div_one]
  simp_rw [Real.rpow_two, sub_self, Real.rpow_zero, one_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm_d : Measurable (fun z : Spacetime3 ↦ ENNReal.ofReal ν * ENNReal.ofReal
      (vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z))) := by
    simp_rw [← Real.rpow_two]; exact measurable_const.mul
      (ENNReal.measurable_ofReal.comp (measurable_rpow_mul_velGradNormSq_vorticityDir hu two_pos))
  rw [← lintegral_add_left hm_d]; refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_spacetime_velGradNormSq_vorticity_eq hu] with z hz
  rw [← ENNReal.ofReal_mul hν, ← ENNReal.ofReal_mul hν,
    ← ENNReal.ofReal_add (mul_nonneg hν (mul_nonneg (sq_nonneg _) (velGradNormSq_nonneg _)))
      (mul_nonneg hν (sq_nonneg _)), hz]
  congr 1; ring

/-- At $p = 2$, the total mass of `thresholdMeasure ν 2 t₀ t₁ u` equals the spacetime palinstrophy
$\nu \iint_I \|\nabla \omega\|_{\mathrm{HS}}^2 \,dx\,dt$. -/
theorem thresholdMeasure_two_univ_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) :
    thresholdMeasure ν 2 t₀ t₁ u univ = ENNReal.ofReal ν * ∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (vorticity u) z)) := by
  have hmap := congr_arg (fun μ : Measure Spacetime3 ↦ μ univ)
    (map_thresholdMeasure_two_spacetime_eq (t₀ := t₀) (t₁ := t₁) hν hu)
  rw [Measure.map_apply (measurable_slabSpacetimeProj t₀ t₁) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmap
  rw [hmap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ ↦ ENNReal.ofReal_mul hν

/-! ### 3. Exact first assignment for arbitrary overlap -/

/-- Canonical first-assignment disjointification $F_j = E_j \setminus \bigcup_{i < j} E_i$ of an
ordered sequence of sets $E : \mathbb{N} \to \mathrm{Set}\,\alpha$. -/
def firstAssigned {α : Type*} (E : ℕ → Set α) (j : ℕ) : Set α := E j \ ⋃ i < j, E i
lemma firstAssigned_def {α : Type*} (E : ℕ → Set α) (j : ℕ) :
    firstAssigned E j = E j \ ⋃ i < j, E i := rfl
@[simp, grind =] lemma mem_firstAssigned_iff {α : Type*} {E : ℕ → Set α} {j : ℕ} {x : α} :
    x ∈ firstAssigned E j ↔ x ∈ E j ∧ ∀ i < j, x ∉ E i := by simp [firstAssigned_def]
lemma firstAssigned_subset {α : Type*} (E : ℕ → Set α) (j : ℕ) : firstAssigned E j ⊆ E j :=
  sdiff_subset
@[simp, grind =] lemma firstAssigned_zero {α : Type*} (E : ℕ → Set α) :
    firstAssigned E 0 = E 0 := by ext x; simp

/-- Agreement of `firstAssigned E` with `disjointed E`. -/
theorem firstAssigned_eq_disjointed {α : Type*} (E : ℕ → Set α) :
    firstAssigned E = disjointed E := by
  ext j x; simp [mem_firstAssigned_iff, disjointed_eq_inter_compl]

/-- Pairwise disjointness of `firstAssigned E`. -/
theorem pairwise_disjoint_firstAssigned {α : Type*} (E : ℕ → Set α) :
    Pairwise (Disjoint on firstAssigned E) :=
  firstAssigned_eq_disjointed E ▸ disjoint_disjointed E

/-- First assignment preserves the countable union: $\bigcup_j F_j = \bigcup_j E_j$. -/
theorem iUnion_firstAssigned {α : Type*} (E : ℕ → Set α) :
    (⋃ j, firstAssigned E j) = ⋃ j, E j := by
  simp_rw [congr_fun (firstAssigned_eq_disjointed E)]; exact iUnion_disjointed

/-- Borel measurability of `firstAssigned E j` for any measurable family `E`. -/
theorem MeasurableSet.firstAssigned {α : Type*} [MeasurableSpace α] {E : ℕ → Set α}
    (hE : ∀ j, MeasurableSet (E j)) (j : ℕ) :
    MeasurableSet (firstAssigned E j) :=
  (hE j).diff (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hE i)

/-- Countable additivity $\sum_j \mathfrak{m}_p(F_j) = \mathfrak{m}_p(\bigcup_j E_j)$. -/
theorem tsum_thresholdMeasure_firstAssigned {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {E : ℕ → Set (ThresholdSlab t₀ t₁)} (hE : ∀ j, MeasurableSet (E j)) :
    (∑' j, thresholdMeasure ν p t₀ t₁ u (firstAssigned E j)) =
      thresholdMeasure ν p t₀ t₁ u (⋃ j, E j) := by
  rw [← iUnion_firstAssigned E,
    measure_iUnion (pairwise_disjoint_firstAssigned E) (MeasurableSet.firstAssigned hE)]

/-- Total-mass bound $\mathfrak{m}_p(\bigcup_j E_j) \le \mathfrak{m}_p(\mathcal{X}_I)$. -/
theorem thresholdMeasure_iUnion_le_univ (ν p t₀ t₁ : ℝ) (u : Spacetime3 → Vec3)
    (E : ℕ → Set (ThresholdSlab t₀ t₁)) :
    thresholdMeasure ν p t₀ t₁ u (⋃ j, E j) ≤ thresholdMeasure ν p t₀ t₁ u univ :=
  measure_mono (subset_univ _)
private lemma card_subset_setOf_measure_firstAssigned_ge_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : ℕ → Set α} (hE : ∀ j, MeasurableSet (E j))
    (hM : μ univ ≠ ⊤) {qstar η : ℝ} (hq : 0 < qstar) (hη : 0 < η) {s : Finset ℕ}
    (hs : (s : Set ℕ) ⊆ {j : ℕ | ENNReal.ofReal (η * qstar) ≤ μ (firstAssigned E j)}) :
    (s.card : ℝ) ≤ (μ univ).toReal / (η * qstar) := by
  have hηq_pos : 0 < η * qstar := mul_pos hη hq
  have hdisj := (pairwise_disjoint_firstAssigned E).set_pairwise (s : Set ℕ)
  have hsum_le : ENNReal.ofReal ((s.card : ℝ) * (η * qstar)) ≤ μ univ := by
    calc ENNReal.ofReal ((s.card : ℝ) * (η * qstar))
        = ∑ _ ∈ s, ENNReal.ofReal (η * qstar) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg s.card)]
      _ ≤ ∑ j ∈ s, μ (firstAssigned E j) := Finset.sum_le_sum fun j hj ↦ hs hj
      _ = μ (⋃ j ∈ s, firstAssigned E j) :=
          (measure_biUnion_finset hdisj fun j _ ↦ MeasurableSet.firstAssigned hE j).symm
      _ ≤ μ univ := measure_mono (subset_univ _)
  have hreal := ENNReal.toReal_mono hM hsum_le
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg s.card) hηq_pos.le)] at hreal
  rwa [le_div_iff₀ hηq_pos]
private lemma finite_setOf_measure_firstAssigned_ge {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : ℕ → Set α} (hE : ∀ j, MeasurableSet (E j))
    (hM : μ univ ≠ ⊤) {qstar η : ℝ} (hq : 0 < qstar) (hη : 0 < η) :
    {j : ℕ | ENNReal.ofReal (η * qstar) ≤ μ (firstAssigned E j)}.Finite := by
  by_contra hinf
  have hInf : {j : ℕ | ENNReal.ofReal (η * qstar) ≤ μ (firstAssigned E j)}.Infinite := hinf
  obtain ⟨s, hs_sub, hs_card⟩ := hInf.exists_subset_card_eq
    (Nat.floor ((μ univ).toReal / (η * qstar)) + 1)
  have hle_floor := Nat.le_floor (card_subset_setOf_measure_firstAssigned_ge_le hE hM hq hη hs_sub)
  omega

/-- Finiteness of $\{j \in \mathbb{N} \mid \mathfrak{m}_p(F_j) \ge \eta q_*\}$ under finite total
threshold mass, $q_* > 0$, and $\eta > 0$. -/
theorem finite_setOf_thresholdMeasure_firstAssigned_ge {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {E : ℕ → Set (ThresholdSlab t₀ t₁)} (hE : ∀ j, MeasurableSet (E j))
    (hM : thresholdMeasure ν p t₀ t₁ u univ ≠ ⊤) {qstar η : ℝ} (hq : 0 < qstar) (hη : 0 < η) :
    {j : ℕ |
      ENNReal.ofReal (η * qstar) ≤ thresholdMeasure ν p t₀ t₁ u (firstAssigned E j)}.Finite :=
  finite_setOf_measure_firstAssigned_ge hE hM hq hη

/-- Packing bound $\#\{j \in \mathbb{N} \mid \mathfrak{m}_p(F_j) \ge \eta q_*\} \le
\mathfrak{m}_p(\mathcal{X}_I) / (\eta q_*)$. -/
theorem ncard_setOf_thresholdMeasure_firstAssigned_ge_le {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {E : ℕ → Set (ThresholdSlab t₀ t₁)} (hE : ∀ j, MeasurableSet (E j))
    (hM : thresholdMeasure ν p t₀ t₁ u univ ≠ ⊤) {qstar η : ℝ} (hq : 0 < qstar) (hη : 0 < η) :
    (({j : ℕ | ENNReal.ofReal (η * qstar) ≤
        thresholdMeasure ν p t₀ t₁ u (firstAssigned E j)}.ncard : ℝ)) ≤
      (thresholdMeasure ν p t₀ t₁ u univ).toReal / (η * qstar) := by
  have hfin := finite_setOf_measure_firstAssigned_ge (μ := thresholdMeasure ν p t₀ t₁ u) hE hM hq hη
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_subset_setOf_measure_firstAssigned_ge_le hE hM hq hη (by simp)
private lemma tendsto_toReal_measure_firstAssigned_div_atTop {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : ℕ → Set α} (hE : ∀ j, MeasurableSet (E j))
    (hM : μ univ ≠ ⊤) {qstar : ℝ} (hq : 0 < qstar)
    (hE_ge : ∀ j, ENNReal.ofReal qstar ≤ μ (E j)) :
    Tendsto (fun j ↦ (μ (firstAssigned E j)).toReal / (μ (E j)).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; let η : ℝ := ε / 2; have hη : 0 < η := half_pos hε
  obtain ⟨N₀, hN₀⟩ := (finite_setOf_measure_firstAssigned_ge hE hM hq hη).bddAbove
  refine ⟨N₀ + 1, fun j hj ↦ ?_⟩
  have hj_lt : μ (firstAssigned E j) < ENNReal.ofReal (η * qstar) :=
    lt_of_not_ge fun hj_mem ↦ by have := hN₀ hj_mem; omega
  have hEj_top : μ (E j) ≠ ⊤ := ne_top_of_le_ne_top hM (measure_mono (subset_univ _))
  have hFj_top : μ (firstAssigned E j) ≠ ⊤ :=
    ne_top_of_le_ne_top hEj_top (measure_mono (firstAssigned_subset E j))
  have hq_le_Ej : qstar ≤ (μ (E j)).toReal := by
    have := ENNReal.toReal_mono hEj_top (hE_ge j); rwa [ENNReal.toReal_ofReal hq.le] at this
  have hEj_pos : 0 < (μ (E j)).toReal := lt_of_lt_of_le hq hq_le_Ej
  have hFj_lt : (μ (firstAssigned E j)).toReal < η * qstar := by
    have hlt := (ENNReal.toReal_lt_toReal hFj_top ENNReal.ofReal_ne_top).mpr hj_lt
    rwa [ENNReal.toReal_ofReal (mul_pos hη hq).le] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hEj_pos.le),
    div_lt_iff₀ hEj_pos]
  calc (μ (firstAssigned E j)).toReal < η * qstar := hFj_lt
    _ ≤ η * (μ (E j)).toReal := mul_le_mul_of_nonneg_left hq_le_Ej hη.le
    _ < ε * (μ (E j)).toReal := mul_lt_mul_of_pos_right (half_lt_self hε) hEj_pos
private lemma tendsto_measure_firstAssigned_div_atTop {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : ℕ → Set α} (hE : ∀ j, MeasurableSet (E j))
    (hM : μ univ ≠ ⊤) {qstar : ℝ} (hq : 0 < qstar)
    (hE_ge : ∀ j, ENNReal.ofReal qstar ≤ μ (E j)) :
    Tendsto (fun j ↦ μ (firstAssigned E j) / μ (E j)) atTop (𝓝 0) := by
  have hcont := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_toReal_measure_firstAssigned_div_atTop hE hM hq hE_ge)
  rw [ENNReal.ofReal_zero] at hcont
  refine hcont.congr fun j ↦ ?_; dsimp only [Function.comp_apply]
  have hEj_top : μ (E j) ≠ ⊤ := ne_top_of_le_ne_top hM (measure_mono (subset_univ _))
  have hFj_top : μ (firstAssigned E j) ≠ ⊤ :=
    ne_top_of_le_ne_top hEj_top (measure_mono (firstAssigned_subset E j))
  have hEj_pos_real : 0 < (μ (E j)).toReal := by
    have := ENNReal.toReal_mono hEj_top (hE_ge j)
    rw [ENNReal.toReal_ofReal hq.le] at this; exact lt_of_lt_of_le hq this
  rw [ENNReal.ofReal_div_of_pos hEj_pos_real, ENNReal.ofReal_toReal hFj_top,
    ENNReal.ofReal_toReal hEj_top]

/-- Asymptotic vanishing $\mathfrak{m}_p(F_j) / \mathfrak{m}_p(E_j) \to 0$ in $\mathbb{R}$. -/
theorem tendsto_toReal_thresholdMeasure_firstAssigned_div_atTop {ν p t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} {E : ℕ → Set (ThresholdSlab t₀ t₁)}
    (hE : ∀ j, MeasurableSet (E j)) (hM : thresholdMeasure ν p t₀ t₁ u univ ≠ ⊤)
    {qstar : ℝ} (hq : 0 < qstar)
    (hE_ge : ∀ j, ENNReal.ofReal qstar ≤ thresholdMeasure ν p t₀ t₁ u (E j)) :
    Tendsto (fun j ↦ (thresholdMeasure ν p t₀ t₁ u (firstAssigned E j)).toReal /
        (thresholdMeasure ν p t₀ t₁ u (E j)).toReal) atTop (𝓝 0) :=
  tendsto_toReal_measure_firstAssigned_div_atTop hE hM hq hE_ge

/-- Asymptotic vanishing $\mathfrak{m}_p(F_j) / \mathfrak{m}_p(E_j) \to 0$ in $[0, \infty]$. -/
theorem tendsto_thresholdMeasure_firstAssigned_div_atTop {ν p t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} {E : ℕ → Set (ThresholdSlab t₀ t₁)}
    (hE : ∀ j, MeasurableSet (E j)) (hM : thresholdMeasure ν p t₀ t₁ u univ ≠ ⊤)
    {qstar : ℝ} (hq : 0 < qstar)
    (hE_ge : ∀ j, ENNReal.ofReal qstar ≤ thresholdMeasure ν p t₀ t₁ u (E j)) :
    Tendsto (fun j ↦ thresholdMeasure ν p t₀ t₁ u (firstAssigned E j) /
        thresholdMeasure ν p t₀ t₁ u (E j)) atTop (𝓝 0) :=
  tendsto_measure_firstAssigned_div_atTop hE hM hq hE_ge

/-- When `E` is already pairwise disjoint, `firstAssigned E = E`. -/
theorem firstAssigned_eq_self_of_pairwise_disjoint {α : Type*} {E : ℕ → Set α}
    (hdisj : Pairwise (Disjoint on E)) : firstAssigned E = E := by
  rw [firstAssigned_eq_disjointed]; ext j x; rw [disjointed_eq_self fun i hi ↦ hdisj hi.ne]

/-- Time-disjoint specialization: disjoint `Prod.fst '' E j` implies `firstAssigned E = E`. -/
theorem firstAssigned_eq_self_of_time_disjoint {t₀ t₁ : ℝ} {E : ℕ → Set (ThresholdSlab t₀ t₁)}
    (htime : Pairwise (Disjoint on fun j ↦ Prod.fst '' E j)) : firstAssigned E = E := by
  refine firstAssigned_eq_self_of_pairwise_disjoint fun i j hij ↦ ?_
  rw [Function.onFun, Set.disjoint_left]
  exact fun q hqi hqj ↦ Set.disjoint_left.mp (htime hij) ⟨q, hqi, rfl⟩ ⟨q, hqj, rfl⟩

/-! ### 4. Persistent-reuse core and smooth interior non-atom -/

/-- Persistent-reuse core $\mathcal{R} = \limsup_{j \to \infty} E_j$. -/
def persistentReuseCore {α : Type*} (E : ℕ → Set α) : Set α := Filter.limsup E Filter.atTop
lemma persistentReuseCore_def {α : Type*} (E : ℕ → Set α) :
    persistentReuseCore E = Filter.limsup E Filter.atTop := rfl

/-- Tail-intersection formula $\mathcal{R} = \bigcap_{N=0}^\infty \bigcup_{j \ge N} E_j$. -/
theorem persistentReuseCore_eq_iInter_iUnion {α : Type*} (E : ℕ → Set α) :
    persistentReuseCore E = ⋂ N : ℕ, ⋃ j ≥ N, E j := by
  rw [persistentReuseCore_def, Filter.limsup_eq_iInf_iSup_of_nat]; simp
@[simp, grind =] lemma mem_persistentReuseCore_iff {α : Type*} {E : ℕ → Set α} {x : α} :
    x ∈ persistentReuseCore E ↔ ∀ N : ℕ, ∃ j ≥ N, x ∈ E j := by
  rw [persistentReuseCore_eq_iInter_iUnion]; simp

/-- Borel measurability of `persistentReuseCore E` for any measurable family `E`. -/
theorem MeasurableSet.persistentReuseCore {α : Type*} [MeasurableSpace α] {E : ℕ → Set α}
    (hE : ∀ j, MeasurableSet (E j)) :
    MeasurableSet (persistentReuseCore E) := by
  rw [persistentReuseCore_eq_iInter_iUnion]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hE j

/-- Lower bound $\mu(\limsup_{j \to \infty} E_j) \ge q_*$ under $\mu(\alpha) < \infty$. -/
theorem measure_persistentReuseCore_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : ℕ → Set α} (hE : ∀ j, MeasurableSet (E j)) (hM : μ univ ≠ ⊤) {qstar : ℝ}
    (hE_ge : ∀ j, ENNReal.ofReal qstar ≤ μ (E j)) :
    ENNReal.ofReal qstar ≤ μ (persistentReuseCore E) := by
  let A : ℕ → Set α := fun N ↦ ⋃ j ≥ N, E j
  have hA_anti : Antitone A := fun M N hMN x hx ↦ by
    simp only [A, mem_iUnion] at hx ⊢; obtain ⟨j, hjN, hxj⟩ := hx; exact ⟨j, le_trans hMN hjN, hxj⟩
  have hA_meas : ∀ N, NullMeasurableSet (A N) μ := fun _ ↦
    (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hE j).nullMeasurableSet
  have htend := tendsto_measure_iInter_atTop hA_meas hA_anti
    ⟨0, ne_top_of_le_ne_top hM (measure_mono (subset_univ _))⟩
  rw [persistentReuseCore_eq_iInter_iUnion]; exact ge_of_tendsto' htend fun N ↦
    (hE_ge N).trans (measure_mono fun _ hx ↦ mem_iUnion₂.mpr ⟨N, le_refl N, hx⟩)

/-- Persistent-reuse core lower bound $\mathfrak{m}_p(\mathcal{R}) \ge q_*$. -/
theorem thresholdMeasure_persistentReuseCore_ge {ν p t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {E : ℕ → Set (ThresholdSlab t₀ t₁)} (hE : ∀ j, MeasurableSet (E j))
    (hM : thresholdMeasure ν p t₀ t₁ u univ ≠ ⊤) {qstar : ℝ}
    (hE_ge : ∀ j, ENNReal.ofReal qstar ≤ thresholdMeasure ν p t₀ t₁ u (E j)) :
    ENNReal.ofReal qstar ≤ thresholdMeasure ν p t₀ t₁ u (persistentReuseCore E) :=
  measure_persistentReuseCore_ge hE hM hE_ge
private lemma tendsto_volume_parabolicCyl_nhdsGT_zero (zStar : Spacetime3) :
    Tendsto (fun r : ℝ ↦ volume (parabolicCyl zStar r)) (𝓝[>] 0) (𝓝 0) := by
  let B1 : ℝ≥0∞ := volume (Metric.ball zStar.1 1)
  have hpow : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun r : ℝ ↦ B1 * ENNReal.ofReal (r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hpow)
      (Or.inr measure_ball_lt_top.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (measure_mono (μ := (volume : Measure Vec3)) (Metric.ball_subset_ball (x := zStar.1) hr.2.le))
    bot_le

/-- Parabolic-cylinder $p = 2$ spacetime marginal mass tends to $0$ as $r \to 0^+$. -/
theorem tendsto_map_thresholdMeasure_two_parabolicCyl_nhdsGT_zero {ν t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) (zStar : Spacetime3) :
    Tendsto (fun r : ℝ ↦ (Measure.map (fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ)))
        (thresholdMeasure ν 2 t₀ t₁ u)) (parabolicCyl zStar r)) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [map_thresholdMeasure_two_spacetime_eq hν hu]
  let K : Set Spacetime3 := Metric.closedBall zStar.1 1 ×ˢ Icc (zStar.2 - 1) zStar.2
  have hKc : IsCompact K := (isCompact_closedBall zStar.1 1).prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hKc.exists_bound_of_continuousOn
    (continuous_const.mul (continuous_velGradNormSq_vorticity hu)).continuousOn
  let C : ℝ := max C₀ 0
  have hC_bound : ∀ z ∈ K, ν * velGradNormSq (spatialVelGrad (vorticity u) z) ≤ C :=
    fun z hz ↦ ((Real.le_norm_self _).trans (hC₀ z hz)).trans (le_max_left C₀ 0)
  have hupper : Tendsto (fun r : ℝ ↦ ENNReal.ofReal C * volume (parabolicCyl zStar r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_volume_parabolicCyl_nhdsGT_zero zStar)
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hsub_K : parabolicCyl zStar r ⊆ K := fun z hz ↦ by
    obtain ⟨hx, _, ht2⟩ := mem_parabolicCyl_iff.mp hz
    exact ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball hr.2.le hx),
      ⟨by nlinarith [hr.1, hr.2], ht2.le⟩⟩
  rw [withDensity_apply _ (measurableSet_parabolicCyl zStar r),
    Measure.restrict_restrict (measurableSet_parabolicCyl zStar r)]
  calc ∫⁻ z in parabolicCyl zStar r ∩ spacetimeSlab t₀ t₁,
          ENNReal.ofReal (ν * velGradNormSq (spatialVelGrad (vorticity u) z))
      ≤ ∫⁻ z in parabolicCyl zStar r,
          ENNReal.ofReal (ν * velGradNormSq (spatialVelGrad (vorticity u) z)) :=
        lintegral_mono_set inter_subset_left
    _ ≤ ∫⁻ _ in parabolicCyl zStar r, ENNReal.ofReal C :=
        setLIntegral_mono' (measurableSet_parabolicCyl zStar r) fun z hz ↦
          ENNReal.ofReal_le_ofReal (hC_bound z (hsub_K hz))
    _ = ENNReal.ofReal C * volume (parabolicCyl zStar r) := setLIntegral_const _ _

/-- Smooth non-atom property: `{zStar}` has zero $p = 2$ spacetime marginal mass. -/
theorem map_thresholdMeasure_two_singleton_eq_zero {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) (zStar : Spacetime3) :
    (Measure.map (fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ)))
      (thresholdMeasure ν 2 t₀ t₁ u)) {zStar} = 0 := by
  rw [map_thresholdMeasure_two_spacetime_eq hν hu, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_restrict (measurableSet_singleton _)]
  have hsing : volume ({zStar} : Set Spacetime3) = 0 := by
    rw [show ({zStar} : Set Spacetime3) = {zStar.1} ×ˢ {zStar.2} by ext z; simp [Prod.ext_iff],
      Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left hsing),
    lintegral_zero_measure]

/-- Shrinking parabolic cylinders $Q(z_*, r_j)$ with $r_j \to 0^+$ cannot retain mass $\ge q_*$. -/
theorem not_exists_tendsto_zero_map_thresholdMeasure_two_parabolicCyl_ge {ν t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) (zStar : Spacetime3)
    {qstar : ℝ} (hq : 0 < qstar) :
    ¬∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ j, ENNReal.ofReal qstar ≤
        (Measure.map (fun q : ThresholdSlab t₀ t₁ ↦ (q.2.1, (q.1 : ℝ)))
          (thresholdMeasure ν 2 t₀ t₁ u)) (parabolicCyl zStar (r j)) := by
  rintro ⟨r, hr_pos, hr_lim, hr_ge⟩
  have hr_gt : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim, Eventually.of_forall hr_pos⟩
  have hlim0 := (tendsto_map_thresholdMeasure_two_parabolicCyl_nhdsGT_zero
    (t₀ := t₀) (t₁ := t₁) hν hu zStar).comp hr_gt
  exact not_lt_of_ge (ge_of_tendsto' hlim0 hr_ge) (ENNReal.ofReal_pos.mpr hq)

end Papers.arxiv_2605_01873
