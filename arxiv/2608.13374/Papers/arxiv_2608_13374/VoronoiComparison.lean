module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13374.Defs
public import Papers.arxiv_2608_13374.StiefelAntiConcentration

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Comparison Bounds Under the Voronoi Nearest-Neighbor Condition

This module establishes the comparison inequalities between full, `k`-sliced, `1`-sliced, and
max-sliced `p`-Wasserstein distances on `EuclideanSpace ℝ (Fin d)` under the Voronoi
nearest-neighbor coupling condition (`VoronoiCondition`), together with the
`W_∞`-separation sufficient condition and Cramér–Wold separation for `k`-sliced Wasserstein
distances:

1. **Separated-support sufficient condition for `VoronoiCondition`**: if distinct points of
   `ν.support` are at distance `≥ δ > 0` and `W_∞(μ, ν) < δ / 2` (or `< δ / (4 C_d N)` for
   `1 ≤ C_d`, `1 ≤ N`), then `VoronoiCondition μ ν` holds.
2. **Voronoi transport reduction and projected distance lower bounds**: `ν.support` is nonempty;
   `VoronoiCondition μ ν` with `μ ν.support = 1` implies `μ = ν`; for `1 ≤ p < ∞`,
   `VoronoiCondition μ ν` gives `W_p(μ, ν) ^ p = ∫⁻ x, infEDist x ν.support ^ p ∂μ`; and Stiefel
   and sphere projections bound projected `W_p ^ p` below by `∫⁻ x, infEDist (U x) (U '' Y) ^ p`.
3. **Stiefel small-ball anti-concentration**: pushing forward the orthogonal prefix bounds along
   `orthToStiefel` yields small-ball bounds for `stiefelUniformMeasure` with explicit universal
   constant `stiefelAntiConcConst` (`<` for all `v`, `≤` for `v ≠ 0`) and its existential form.
4. **Cramér–Wold separation for `k`-sliced Wasserstein distances**: for `1 ≤ k ≤ d` and `p ≠ 0`,
   `sphericalSlicedWassersteinEDist p μ ν ≤ slicedWassersteinKEDist d k hkd p μ ν` and
   `MeasureTheory.sphericalSlicedWassersteinEDist_eq_zero_iff` yield
   `slicedWassersteinKEDist d k hkd p μ ν = 0 ↔ μ = ν`.
5. **Voronoi comparison bounds**: for `1 ≤ p < ∞`, `1 ≤ k < d`, countable `ν.support`, and
   `VoronoiCondition μ ν`, Fubini–Tonelli and the Stiefel small-ball union bound yield
   `W_p(μ, ν) ≤ 4 C_0 √(d / k) K^{(k)}_{μ, ν} SW_{p, k}(μ, ν)`, its `k = 1`
   (`MeasureTheory.sphericalSlicedWassersteinEDist`) and max-sliced specializations (`2 ≤ d`), and
   finite-moment real-valued corollaries.

## Main declarations

- `voronoiCondition_of_wassersteinEDist_top_lt_half`,
  `voronoiCondition_of_wassersteinEDist_top_lt_div_four_mul`
- `nonempty_support_of_isProbabilityMeasure`,
  `eq_of_voronoiCondition_of_measure_support_eq_one`,
  `wassersteinEDist_rpow_eq_lintegral_infEDist`,
  `wassersteinEDist_eq_lintegral_infEDist_rpow`
- `lintegral_infEDist_stiefelProjMap_le_wassersteinEDist_rpow`,
  `lintegral_infEDist_euclideanSliceMap_le_wassersteinEDist_rpow`
- `stiefelUniformMeasure_norm_stiefelProjMap_lt_le`,
  `stiefelUniformMeasure_norm_stiefelProjMap_le_le`,
  `exists_stiefelUniformMeasure_norm_stiefelProjMap_lt_le`
- `sphericalSlicedWassersteinEDist_le_slicedWassersteinKEDist`,
  `slicedWassersteinKEDist_eq_zero_iff`
- `voronoiComparisonConst`,
  `wassersteinEDist_le_voronoiComplexityK_mul_slicedWassersteinKEDist`,
  `exists_wassersteinEDist_le_voronoiComplexityK_mul_slicedWassersteinKEDist`,
  `wassersteinEDist_toReal_le_voronoiComplexityK_mul_slicedWassersteinKEDist`,
  `wassersteinEDist_le_voronoiComplexity_mul_sphericalSlicedWassersteinEDist`,
  `exists_wassersteinEDist_le_voronoiComplexity_mul_sphericalSlicedWassersteinEDist`,
  `wassersteinEDist_toReal_le_voronoiComplexity_mul_sphericalSlicedWassersteinEDist`,
  `wassersteinEDist_le_voronoiComplexity_mul_maxSlicedWassersteinEDist`,
  `exists_wassersteinEDist_le_voronoiComplexity_mul_maxSlicedWassersteinEDist`

## Source correspondence (`arXiv:2608.13374v1`)

- `main_ams.tex`, Section 1 (`lines 151–153`), Section 3
  (`line 586`), `\label{lem:voronoi_reduction}` (`lines 592–605`), `\label{lem:projected_lb}`
  (`lines 607–619`), `\label{lem: anti conc}` (`lines 633–638`), `\label{thm:kdim_bound}`
  (`lines 206–213, 623–664`), `\label{thm:discrete_bound}` (`lines 168–175`), and max-sliced remark
  (`line 179`).

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2608_13374

/-! ### 1. Support nonemptiness and `W_∞` sufficient conditions for `VoronoiCondition` -/

section VoronoiSufficient

/-- Every probability measure on `EuclideanSpace ℝ (Fin d)` has nonempty topological support. -/
theorem nonempty_support_of_isProbabilityMeasure {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] : ν.support.Nonempty := by
  by_contra hemp
  have hmem : ν.support ∈ ae ν := ν.support_mem_ae
  rw [Set.not_nonempty_iff_eq_empty.mp hemp, mem_ae_iff, compl_empty] at hmem
  exact IsProbabilityMeasure.ne_zero ν (Measure.measure_univ_eq_zero.mp hmem)

/-- If the distinct points of `ν.support` are pairwise at distance at least `δ > 0` and
`W_∞(μ, ν) < ENNReal.ofReal (δ / 2)`, then `VoronoiCondition μ ν` holds: any `W_∞`-optimal coupling
matches almost every pair `(x, y)` within `< δ / 2`, making `y` the nearest point of `ν.support` to
`x`. -/
theorem voronoiCondition_of_wassersteinEDist_top_lt_half {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : (ν.support : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun y₁ y₂ ↦ δ ≤ dist y₁ y₂)
    (hW : TauCeti.wassersteinEDist ∞ μ ν < ENNReal.ofReal (δ / 2)) :
    VoronoiCondition μ ν := by
  obtain ⟨γ, hγ, hval⟩ := TauCeti.exists_isCoupling_eLpNorm_top_eq_wassersteinEDist μ ν
    ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
  have hess : eLpNormEssSup (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2) γ < ENNReal.ofReal (δ / 2) := by
    rwa [← eLpNorm_exponent_top measurable_edist.aestronglyMeasurable, hval]
  have hae_edist : ∀ᵐ z ∂γ, edist z.1 z.2 < ENNReal.ofReal (δ / 2) :=
    (ae_le_eLpNormEssSup (f := fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2) (μ := γ)).mono fun _ hz ↦ (eNorm_eq_self _ ▸ hz).trans_lt hess
  have hae_supp : ∀ᵐ z ∂γ, z.2 ∈ ν.support :=
    hγ.measurePreserving_snd.quasiMeasurePreserving.ae
      (Filter.eventually_mem_set.mpr ν.support_mem_ae)
  rw [voronoiCondition_def]
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hae_edist, hae_supp] with z hzed hzsupp
  have hzdist : dist z.1 z.2 < δ / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (half_pos hδ)).mp (edist_dist z.1 z.2 ▸ hzed)
  refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hzsupp)
  refine Metric.le_infDist (nonempty_support_of_isProbabilityMeasure ν) |>.mpr fun y hy ↦ ?_
  by_cases hyz : y = z.2
  · subst hyz; exact le_rfl
  · have hsep_yz : δ ≤ dist z.2 y := hsep hzsupp hy (Ne.symm hyz)
    have htri : dist z.2 y ≤ dist z.1 z.2 + dist z.1 y := by
      simpa only [dist_comm z.1 z.2] using dist_triangle z.2 z.1 y
    linarith

/-- Corollary of `voronoiCondition_of_wassersteinEDist_top_lt_half` under the Park–Slepčev
neighborhood condition `W_∞(μ, ν) < ENNReal.ofReal (δ / (4 * C_d * N))` with `1 ≤ C_d` and
`1 ≤ (N : ℝ)`. -/
theorem voronoiCondition_of_wassersteinEDist_top_lt_div_four_mul {d N : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ C_d : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C_d) (hN : 1 ≤ (N : ℝ))
    (hsep : (ν.support : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun y₁ y₂ ↦ δ ≤ dist y₁ y₂)
    (hW : TauCeti.wassersteinEDist ∞ μ ν < ENNReal.ofReal (δ / (4 * C_d * N))) :
    VoronoiCondition μ ν :=
  voronoiCondition_of_wassersteinEDist_top_lt_half μ ν hδ hsep <| hW.trans_le <|
    ENNReal.ofReal_le_ofReal <| div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith)

end VoronoiSufficient

/-! ### 2. Voronoi transport reduction and projected distance lower bounds -/

section VoronoiReduction

/-- If `VoronoiCondition μ ν` holds for a probability measure `μ` and a measure `ν` on
`EuclideanSpace ℝ (Fin d)` and `μ ν.support = 1`, then `μ = ν`. -/
theorem eq_of_voronoiCondition_of_measure_support_eq_one {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hvor : VoronoiCondition μ ν) (hμ : μ ν.support = 1) : μ = ν := by
  obtain ⟨γ, hγ, hae_dist⟩ := voronoiCondition_def μ ν |>.mp hvor
  have hcompl : μ ν.supportᶜ = 0 := by
    rw [prob_compl_eq_one_sub ν.isClosed_support.measurableSet, hμ, tsub_self]
  have hae_fst : ∀ᵐ z ∂γ, z.1 ∈ ν.support :=
    hγ.measurePreserving_fst.quasiMeasurePreserving.ae (mem_ae_iff.mpr hcompl)
  have hdiag : (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → _) =ᵐ[γ]
      Prod.snd := by
    filter_upwards [hae_dist, hae_fst] with z hzd hzs
    rw [Metric.infDist_zero_of_mem hzs, dist_eq_zero] at hzd
    exact hzd
  rw [← hγ.fst_eq, ← hγ.snd_eq, Measure.fst, Measure.snd, Measure.map_congr hdiag]

private lemma ae_edist_eq_infEDist_of_voronoiCondition {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (h : ∀ᵐ z ∂γ, dist z.1 z.2 = Metric.infDist z.1 ν.support) :
    ∀ᵐ z ∂γ, edist z.1 z.2 = Metric.infEDist z.1 ν.support := by
  have hne : ν.support.Nonempty := nonempty_support_of_isProbabilityMeasure ν
  filter_upwards [h] with z hz
  rw [edist_dist, hz, Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)]

private lemma lintegral_infEDist_rpow_le_coupling {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ} (hp : 0 ≤ p) {μ ν : Measure X}
    {γ : Measure (X × X)} (hγ : TauCeti.IsCoupling γ μ ν) :
    ∫⁻ x, Metric.infEDist x ν.support ^ p ∂μ ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂γ := by
  have hm_inf : Measurable fun x : X ↦ Metric.infEDist x ν.support ^ p :=
    (ENNReal.continuous_rpow_const.comp Metric.continuous_infEDist).measurable
  have hae_supp : ∀ᵐ z ∂γ, z.2 ∈ ν.support :=
    hγ.measurePreserving_snd.quasiMeasurePreserving.ae
      (Filter.eventually_mem_set.mpr ν.support_mem_ae)
  rw [← hγ.fst_eq, Measure.fst, lintegral_map hm_inf measurable_fst]
  refine lintegral_mono_ae ?_
  filter_upwards [hae_supp] with z hz
  exact ENNReal.rpow_le_rpow (Metric.infEDist_le_edist_of_mem hz) hp

/-- **Voronoi reduction of `W_p ^ p`.** Under `VoronoiCondition μ ν`, for any `1 ≤ p < ∞`,
measure `μ`, and probability measure `ν` on `EuclideanSpace ℝ (Fin d)`, `W_p(μ, ν) ^ p` equals
`∫⁻ x, Metric.infEDist x ν.support ^ p ∂μ`. -/
theorem wassersteinEDist_rpow_eq_lintegral_infEDist {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hvor : VoronoiCondition μ ν) :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal =
      ∫⁻ x, Metric.infEDist x ν.support ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp_top]
  refine le_antisymm ?_ (TauCeti.le_transportCost fun _ hγ ↦
    lintegral_infEDist_rpow_le_coupling ENNReal.toReal_nonneg hγ)
  obtain ⟨γ, hγ, hae⟩ := voronoiCondition_def μ ν |>.mp hvor
  have hae_ed := ae_edist_eq_infEDist_of_voronoiCondition (ν := ν) hae
  have hm_inf : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      Metric.infEDist x ν.support ^ p.toReal :=
    (ENNReal.continuous_rpow_const.comp Metric.continuous_infEDist).measurable
  refine (TauCeti.transportCost_le_lintegral hγ _).trans (le_of_eq ?_)
  calc ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂γ
      = ∫⁻ z, Metric.infEDist z.1 ν.support ^ p.toReal ∂γ :=
        lintegral_congr_ae (hae_ed.mono fun z hz ↦ by dsimp only; rw [hz])
    _ = ∫⁻ x, Metric.infEDist x ν.support ^ p.toReal ∂μ := by
        rw [← hγ.fst_eq, Measure.fst, lintegral_map hm_inf measurable_fst]

/-- Root form of `wassersteinEDist_rpow_eq_lintegral_infEDist`: for `1 ≤ p < ∞`, measure `μ`,
probability measure `ν` on `EuclideanSpace ℝ (Fin d)`, and `VoronoiCondition μ ν`, `W_p(μ, ν)`
equals `(∫⁻ x, Metric.infEDist x ν.support ^ p ∂μ) ^ (1 / p)`. -/
theorem wassersteinEDist_eq_lintegral_infEDist_rpow {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hvor : VoronoiCondition μ ν) :
    TauCeti.wassersteinEDist p μ ν =
      (∫⁻ x, Metric.infEDist x ν.support ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [← wassersteinEDist_rpow_eq_lintegral_infEDist hp hp_top μ ν hvor, ← ENNReal.rpow_mul,
    mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- Projected distance lower bound along any continuous map into a Polish metric space. -/
private theorem lintegral_infEDist_image_le_wassersteinEDist_map_rpow
    {X Z : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [PseudoMetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
    [BorelSpace Z] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Z} (hf : Continuous f) :
    ∫⁻ x, Metric.infEDist (f x) (f '' ν.support) ^ p.toReal ∂μ ≤
      TauCeti.wassersteinEDist p (μ.map f) (ν.map f) ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance
  have hsupp : (ν.map f).support = closure (f '' ν.support) :=
    Measure.support_map_eq_closure_image ν ν.support_mem_ae hf
  have hm_z : Measurable fun z : Z ↦ Metric.infEDist z (f '' ν.support) ^ p.toReal :=
    (ENNReal.continuous_rpow_const.comp Metric.continuous_infEDist).measurable
  rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp_top]
  refine TauCeti.le_transportCost fun γ hγ ↦ ?_
  calc ∫⁻ x, Metric.infEDist (f x) (f '' ν.support) ^ p.toReal ∂μ
      = ∫⁻ z, Metric.infEDist z (f '' ν.support) ^ p.toReal ∂(μ.map f) :=
        (lintegral_map hm_z hf.measurable).symm
    _ = ∫⁻ z, Metric.infEDist z (ν.map f).support ^ p.toReal ∂(μ.map f) := by
        simp_rw [hsupp, Metric.infEDist_closure]
    _ ≤ ∫⁻ w, edist w.1 w.2 ^ p.toReal ∂γ :=
        lintegral_infEDist_rpow_le_coupling ENNReal.toReal_nonneg hγ

/-- **Projected distance lower bound on the Stiefel manifold.** For `1 ≤ p < ∞`, probability
measures `μ, ν` on `EuclideanSpace ℝ (Fin d)`, and any `k`-frame `U ∈ G_{d, k}`,
`∫⁻ x, infEDist (U x) (U '' ν.support) ^ p ∂μ ≤ W_p(U_# μ, U_# ν) ^ p`. -/
theorem lintegral_infEDist_stiefelProjMap_le_wassersteinEDist_rpow {d k : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) :
    ∫⁻ x, Metric.infEDist (stiefelProjMap d k U x) (stiefelProjMap d k U '' ν.support) ^ p.toReal
        ∂μ ≤
      TauCeti.wassersteinEDist p (μ.map (stiefelProjMap d k U))
        (ν.map (stiefelProjMap d k U)) ^ p.toReal :=
  lintegral_infEDist_image_le_wassersteinEDist_map_rpow hp hp_top μ ν
    ((continuous_uncurry_stiefelProjMap d k).comp (Continuous.prodMk_right U))

/-- **Projected distance lower bound on the unit sphere.** For `1 ≤ p < ∞`, probability measures
`μ, ν` on `EuclideanSpace ℝ (Fin d)`, and any unit vector `θ ∈ S^{d-1}`,
`∫⁻ x, infEDist (⟪θ, x⟫) ((⟪θ, ·⟫) '' ν.support) ^ p ∂μ ≤ W_p(θ_# μ, θ_# ν) ^ p`. -/
theorem lintegral_infEDist_euclideanSliceMap_le_wassersteinEDist_rpow {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫⁻ x, Metric.infEDist (euclideanSliceMap d θ x) (euclideanSliceMap d θ '' ν.support) ^ p.toReal
        ∂μ ≤
      TauCeti.wassersteinEDist p (μ.map (euclideanSliceMap d θ))
        (ν.map (euclideanSliceMap d θ)) ^ p.toReal :=
  lintegral_infEDist_image_le_wassersteinEDist_map_rpow hp hp_top μ ν
    ((continuous_uncurry_euclideanSliceMap d).comp (Continuous.prodMk_right θ))

end VoronoiReduction

/-! ### 3. Stiefel small-ball anti-concentration -/

section StiefelAntiConcentration

private lemma norm_stiefelProjMap_orthToStiefel {d k : ℕ} (hkd : k ≤ d)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖stiefelProjMap d k (orthToStiefel d k hkd g) v‖ =
      Real.sqrt (∑ i : Fin k,
        ((g : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) ^ 2) := by
  rw [stiefelProjMap_def, orthToStiefel_def]
  exact norm_toLp_inner_row_eq_sqrt_sum_mulVec_sq hkd
    (g : Matrix (Fin d) (Fin d) ℝ) v

/-- **Stiefel small-ball anti-concentration (strict inequality, explicit constant).** For
`1 ≤ k < d`, any `v : EuclideanSpace ℝ (Fin d)`, and `0 < t`, the `stiefelUniformMeasure` mass of
`{U | ‖stiefelProjMap d k U v‖ < t * √(k / d) * ‖v‖}` is at most
`ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k)`. -/
theorem stiefelUniformMeasure_norm_stiefelProjMap_lt_le {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    (v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    stiefelUniformMeasure d k hkd.le
        {U | ‖stiefelProjMap d k U v‖ < t * Real.sqrt ((k : ℝ) / d) * ‖v‖} ≤
      ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k) := by
  have hmeas_set : MeasurableSet {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k |
      ‖stiefelProjMap d k U v‖ < t * Real.sqrt ((k : ℝ) / d) * ‖v‖} :=
    measurableSet_lt (((continuous_uncurry_stiefelProjMap d k).comp
      (Continuous.prodMk_left v)).norm).measurable measurable_const
  rw [stiefelUniformMeasure_def, Measure.map_apply (measurable_orthToStiefel d k hkd.le) hmeas_set]
  have hpre : orthToStiefel d k hkd.le ⁻¹'
      {U | ‖stiefelProjMap d k U v‖ < t * Real.sqrt ((k : ℝ) / d) * ‖v‖} =
      {g : Matrix.orthogonalGroup (Fin d) ℝ | Real.sqrt (∑ i : Fin k,
        ((g : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2) <
          t * Real.sqrt ((k : ℝ) / d) * ‖v‖} := by
    ext g; simp only [mem_preimage, Set.mem_ofPred_eq, norm_stiefelProjMap_orthToStiefel]
  rw [hpre]
  exact orthogonalGroup_prefix_norm_lt_le hk hkd v ht

/-- **Stiefel small-ball anti-concentration (closed ball, nonzero vector, explicit constant).** For
`1 ≤ k < d`, any nonzero `v : EuclideanSpace ℝ (Fin d)`, and `0 < t`, the `stiefelUniformMeasure`
mass of `{U | ‖stiefelProjMap d k U v‖ ≤ t * √(k / d) * ‖v‖}` is at most
`ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k)`. -/
theorem stiefelUniformMeasure_norm_stiefelProjMap_le_le {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) :
    stiefelUniformMeasure d k hkd.le
        {U | ‖stiefelProjMap d k U v‖ ≤ t * Real.sqrt ((k : ℝ) / d) * ‖v‖} ≤
      ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k) := by
  have hmeas_set : MeasurableSet {U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k |
      ‖stiefelProjMap d k U v‖ ≤ t * Real.sqrt ((k : ℝ) / d) * ‖v‖} :=
    measurableSet_le (((continuous_uncurry_stiefelProjMap d k).comp
      (Continuous.prodMk_left v)).norm).measurable measurable_const
  rw [stiefelUniformMeasure_def, Measure.map_apply (measurable_orthToStiefel d k hkd.le) hmeas_set]
  have hpre : orthToStiefel d k hkd.le ⁻¹'
      {U | ‖stiefelProjMap d k U v‖ ≤ t * Real.sqrt ((k : ℝ) / d) * ‖v‖} =
      {g : Matrix.orthogonalGroup (Fin d) ℝ | Real.sqrt (∑ i : Fin k,
        ((g : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2) ≤
          t * Real.sqrt ((k : ℝ) / d) * ‖v‖} := by
    ext g; simp only [mem_preimage, Set.mem_ofPred_eq, norm_stiefelProjMap_orthToStiefel]
  rw [hpre]
  exact orthogonalGroup_prefix_norm_le_le hk hkd hv ht

/-- **Universal-constant Stiefel small-ball anti-concentration.** There exists a universal constant
`C₀ > 0` such that for all `1 ≤ k < d`, `v ∈ ℝ^d`, and `0 < t`,
`σ_{d, k} {U | ‖U v‖ < t * √(k / d) * ‖v‖} ≤ (C₀ * t) ^ k`. -/
theorem exists_stiefelUniformMeasure_norm_stiefelProjMap_lt_le :
    ∃ C₀ > (0 : ℝ), ∀ ⦃d k : ℕ⦄, 1 ≤ k → ∀ (hkd : k < d) (v : EuclideanSpace ℝ (Fin d))
      ⦃t : ℝ⦄, 0 < t →
        stiefelUniformMeasure d k hkd.le
          {U | ‖stiefelProjMap d k U v‖ < t * Real.sqrt ((k : ℝ) / d) * ‖v‖} ≤
        ENNReal.ofReal ((C₀ * t) ^ k) :=
  ⟨stiefelAntiConcConst, stiefelAntiConcConst_pos,
    fun {_ _} hk hkd v {_} ht ↦ stiefelUniformMeasure_norm_stiefelProjMap_lt_le hk hkd v ht⟩

end StiefelAntiConcentration

/-! ### 4. Cramér–Wold separation for `1`-sliced and `k`-sliced Wasserstein distances -/

section CramerWoldSliced

/-- Pushing `stiefelUniformMeasure d k hkd` (`1 ≤ k ≤ d`) forward to the zeroth frame vector
recovers the uniform probability measure on the unit sphere `𝕊^{d-1}`. -/
theorem map_stiefelProj_zero_stiefelUniformMeasure {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    (stiefelUniformMeasure d k hkd).map
        (TauCeti.stiefelProj (EuclideanSpace ℝ (Fin d)) k ⟨0, hk⟩) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have h1d : 1 ≤ d := hk.trans hkd
  let res : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k →
      TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 1 :=
    fun U ↦ ⟨fun _ : Fin 1 ↦ U.1 ⟨0, hk⟩, by
      rw [TauCeti.mem_stiefel_iff]
      exact (TauCeti.mem_stiefel_iff.mp U.2).comp (fun _ ↦ ⟨0, hk⟩)
        (fun i j _ ↦ Subsingleton.elim i j)⟩
  have hcont_res : Continuous res := by
    refine Continuous.subtype_mk (continuous_pi fun _ ↦ ?_) _
    exact (continuous_apply (⟨0, hk⟩ : Fin k)).comp continuous_subtype_val
  have hcomp_orth : res ∘ orthToStiefel d k hkd = orthToStiefel d 1 h1d := by
    funext g; apply Subtype.ext; funext i; fin_cases i
    ext j; simp [res, orthToStiefel_apply_ofLp, Fin.castLE]
  have hmap_res : (stiefelUniformMeasure d k hkd).map res = stiefelUniformMeasure d 1 h1d := by
    rw [stiefelUniformMeasure_def, stiefelUniformMeasure_def,
      Measure.map_map hcont_res.measurable (measurable_orthToStiefel d k hkd), hcomp_orth]
  have hcomp_proj : TauCeti.stiefelProj (EuclideanSpace ℝ (Fin d)) 1 0 ∘ res =
      TauCeti.stiefelProj (EuclideanSpace ℝ (Fin d)) k ⟨0, hk⟩ := by
    funext U; apply Subtype.ext; simp [res]
  rw [← hcomp_proj, ← Measure.map_map (TauCeti.continuous_stiefelProj 0).measurable
    hcont_res.measurable, hmap_res]
  exact map_stiefelProj_stiefelUniformMeasure_one h1d

/-- For `1 ≤ k ≤ d` and probability measures `μ, ν` on `EuclideanSpace ℝ (Fin d)`, the canonical
uniform-sphere `1`-sliced Wasserstein distance `MeasureTheory.sphericalSlicedWassersteinEDist` is
bounded above by the `k`-sliced Wasserstein distance. -/
theorem sphericalSlicedWassersteinEDist_le_slicedWassersteinKEDist {d k : ℕ} (hk : 1 ≤ k)
    (hkd : k ≤ d) (p : ℝ≥0∞) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sphericalSlicedWassersteinEDist p μ ν ≤ slicedWassersteinKEDist d k hkd p μ ν := by
  let i₀ : Fin k := ⟨0, hk⟩
  let π₀ := TauCeti.stiefelProj (EuclideanSpace ℝ (Fin d)) k i₀
  let coord₀ : EuclideanSpace ℝ (Fin k) → ℝ := fun y ↦ y.ofLp i₀
  have hcont_coord : Continuous coord₀ := PiLp.continuous_apply 2 _ i₀
  have hlip_coord : LipschitzWith 1 coord₀ := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hsq : |y₁.ofLp i₀ - y₂.ofLp i₀| ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
      rw [sq_abs, PiLp.norm_sq_eq_of_L2]
      have hterm : ((y₁ - y₂).ofLp i₀) ^ 2 ≤
          ∑ i : Fin k, ‖(y₁ - y₂).ofLp i‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (fun i _ ↦ sq_nonneg ((y₁ - y₂).ofLp i)) (Finset.mem_univ i₀)
      simpa using hterm
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
  have hslice :
      (fun (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (x : EuclideanSpace ℝ (Fin d)) ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) =
        euclideanSliceMap d :=
    funext fun u ↦ funext fun x ↦ (euclideanSliceMap_apply d u x).symm
  have hcomp : ∀ U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k,
      coord₀ ∘ stiefelProjMap d k U = euclideanSliceMap d (π₀ U) := by
    intro U; funext x; simp [coord₀, π₀]
  rw [sphericalSlicedWassersteinEDist_def, hslice, slicedWassersteinKEDist_def,
    slicedWassersteinEDist_def, slicedWassersteinEDist_def,
    ← map_stiefelProj_zero_stiefelUniformMeasure hk hkd,
    eLpNorm_map_measure (measurable_projectedWassersteinEDist
      (measurable_uncurry_euclideanSliceMap d) p μ ν).aestronglyMeasurable
      (TauCeti.continuous_stiefelProj i₀).measurable.aemeasurable]
  refine eLpNorm_mono_eNorm
    ((measurable_projectedWassersteinEDist (measurable_uncurry_euclideanSliceMap d) p μ ν).comp
      (TauCeti.continuous_stiefelProj i₀).measurable).aestronglyMeasurable fun U ↦ ?_
  have : IsProbabilityMeasure (μ.map (stiefelProjMap d k U)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stiefelProjMap d k U).aemeasurable).2
      inferInstance
  have : IsProbabilityMeasure (ν.map (stiefelProjMap d k U)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stiefelProjMap d k U).aemeasurable).2
      inferInstance
  simp only [eNorm_eq_self, Function.comp_apply, projectedWassersteinEDist_def]
  rw [← hcomp U, ← Measure.map_map hcont_coord.measurable (measurable_stiefelProjMap d k U),
    ← Measure.map_map hcont_coord.measurable (measurable_stiefelProjMap d k U)]
  simpa only [ENNReal.coe_one, one_mul] using
    TauCeti.wassersteinEDist_map_le_mul (p := p) measurable_edist hcont_coord.measurable hlip_coord
      (μ.map (stiefelProjMap d k U)) (ν.map (stiefelProjMap d k U))

/-- **Cramér–Wold separation for the `k`-sliced Wasserstein distance.** For `1 ≤ k ≤ d`, `p ≠ 0`,
and probability measures `μ, ν` on `EuclideanSpace ℝ (Fin d)`,
`slicedWassersteinKEDist d k hkd p μ ν = 0 ↔ μ = ν`. -/
theorem slicedWassersteinKEDist_eq_zero_iff {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {p : ℝ≥0∞} (hp : p ≠ 0) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    slicedWassersteinKEDist d k hkd p μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ slicedWassersteinKEDist_self d k hkd p μ⟩
  have h1 : sphericalSlicedWassersteinEDist p μ ν = 0 :=
    nonpos_iff_eq_zero.mp
      ((sphericalSlicedWassersteinEDist_le_slicedWassersteinKEDist hk hkd p μ ν).trans_eq h0)
  exact (sphericalSlicedWassersteinEDist_eq_zero_iff hp μ ν).mp h1

end CramerWoldSliced

/-! ### 5. `k`-dimensional, `1`-dimensional, and max-sliced Voronoi comparison bounds -/

section VoronoiComparisonBounds

/-- Explicit universal constant `4 * stiefelAntiConcConst` (`= 8 * exp (1 / 2)`)
in the Voronoi comparison theorems. -/
def voronoiComparisonConst : ℝ := 4 * stiefelAntiConcConst

/-- Definitional equation for `voronoiComparisonConst`. -/
theorem voronoiComparisonConst_def :
    voronoiComparisonConst = 4 * stiefelAntiConcConst := (rfl)

/-- `voronoiComparisonConst` is strictly positive. -/
theorem voronoiComparisonConst_pos : 0 < voronoiComparisonConst := by
  rw [voronoiComparisonConst_def]
  exact mul_pos (by norm_num) stiefelAntiConcConst_pos

private lemma infEDist_image_eq_iInf_of_nonempty {Z : Type*} [PseudoEMetricSpace Z]
    {X : Type*} {Y : Set X} (hne : Y.Nonempty) (f : X → Z) (z : Z) :
    Metric.infEDist z (f '' Y) = ⨅ y : Y, edist z (f y.1) := by
  have : Nonempty Y := hne.to_subtype
  rw [Metric.infEDist, iInf_image, iInf_subtype']

private lemma measurable_uncurry_infEDist_stiefelProjMap {d k : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY_cnt : Y.Countable) (hY_ne : Y.Nonempty)
    {q : ℝ} :
    Measurable fun p : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k × EuclideanSpace ℝ (Fin d) ↦
      Metric.infEDist (stiefelProjMap d k p.1 p.2) (stiefelProjMap d k p.1 '' Y) ^ q := by
  have : Countable Y := hY_cnt.to_subtype
  have heq : (fun p : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k × EuclideanSpace ℝ (Fin d) ↦
      Metric.infEDist (stiefelProjMap d k p.1 p.2) (stiefelProjMap d k p.1 '' Y)) =
      fun p ↦ ⨅ y : Y, edist (stiefelProjMap d k p.1 p.2) (stiefelProjMap d k p.1 y.1) :=
    funext fun p ↦ infEDist_image_eq_iInf_of_nonempty hY_ne (stiefelProjMap d k p.1) _
  refine ENNReal.continuous_rpow_const.measurable.comp ?_
  rw [heq]
  refine Measurable.iInf fun y ↦ ?_
  have hc1 : Continuous fun p : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k ×
      EuclideanSpace ℝ (Fin d) ↦ stiefelProjMap d k p.1 p.2 :=
    continuous_uncurry_stiefelProjMap d k
  have hc2 : Continuous fun p : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k ×
      EuclideanSpace ℝ (Fin d) ↦ stiefelProjMap d k p.1 y.1 :=
    (continuous_uncurry_stiefelProjMap d k).comp (continuous_fst.prodMk continuous_const)
  exact (hc1.edist hc2).measurable

/-- Pointwise Stiefel expectation lower bound at `x ∉ Y` when the `k`-power inverse-distance sum
is finite (`S_k(x) < ∞`). -/
private lemma pointwise_lintegral_infEDist_stiefelProjMap_ge {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY_closed : IsClosed Y) (hY_cnt : Y.Countable)
    (hY_ne : Y.Nonempty) {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Y)
    (hsum_top : (∑' y : Y, (edist x y.1)⁻¹ ^ k) ≠ ∞) :
    (2 : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal ((2 : ℝ) ^ (1 / (k : ℝ)) * stiefelAntiConcConst *
          Real.sqrt ((d : ℝ) / k)) * (∑' y : Y, (edist x y.1)⁻¹ ^ k) ^ (1 / (k : ℝ)))⁻¹ ^ p ≤
      ∫⁻ U, Metric.infEDist (stiefelProjMap d k U x) (stiefelProjMap d k U '' Y) ^ p
        ∂stiefelUniformMeasure d k hkd.le := by
  have : Countable Y := hY_cnt.to_subtype
  obtain ⟨y₀, hy₀, _⟩ := exists_edist_eq_infEDist hY_closed hY_ne x
  have hsum_pos : 0 < ∑' y : Y, (edist x y.1)⁻¹ ^ k :=
    (ENNReal.pow_pos (ENNReal.inv_pos.mpr (edist_ne_top x y₀)) k).trans_le
      (le_tsum (fun y : Y ↦ (edist x y.1)⁻¹ ^ k) ⟨y₀, hy₀⟩)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set Sk : ℝ≥0∞ := (∑' y : Y, (edist x y.1)⁻¹ ^ k) ^ (1 / (k : ℝ))
  have hSk_pos : 0 < Sk := ENNReal.rpow_pos hsum_pos hsum_top
  have hSk_top : Sk ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hsum_top
  set c : ℝ := (2 : ℝ) ^ (1 / (k : ℝ)) * stiefelAntiConcConst *
    Real.sqrt ((d : ℝ) / k)
  have hc_pos : 0 < c := by have := stiefelAntiConcConst_pos; positivity
  set A : ℝ≥0∞ := ENNReal.ofReal c * Sk
  have hA_pos : 0 < A := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hSk_pos.ne'
  have hA_top : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSk_top
  set τ : ℝ := A⁻¹.toReal
  have hτ_pos : 0 < τ := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hA_top)
    (ENNReal.inv_ne_top.mpr hA_pos.ne')
  have hofReal_τ : ENNReal.ofReal τ = A⁻¹ :=
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hA_pos.ne')
  let σ := stiefelUniformMeasure d k hkd.le
  set E_lt : Set (TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k) :=
    {U | Metric.infEDist (stiefelProjMap d k U x) (stiefelProjMap d k U '' Y) < ENNReal.ofReal τ}
  have hsub_union : E_lt ⊆ ⋃ y : Y, {U | ‖stiefelProjMap d k U (x - y.1)‖ < τ} := fun U hU ↦ by
    obtain ⟨_, ⟨y, hy, rfl⟩, hed⟩ := Metric.infEDist_lt_iff.mp hU
    rw [edist_dist, dist_eq_norm, ← stiefelProjMap_sub, ENNReal.ofReal_lt_ofReal_iff hτ_pos] at hed
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hed⟩
  have hprob_lt : σ E_lt ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (measure_mono hsub_union).trans ((measure_iUnion_le _).trans ?_)
    have hterm_le (y : Y) : σ {U | ‖stiefelProjMap d k U (x - y.1)‖ < τ} ≤
        ENNReal.ofReal ((stiefelAntiConcConst * τ *
          Real.sqrt ((d : ℝ) / k)) ^ k) * (edist x y.1)⁻¹ ^ k := by
      have hnorm_pos : 0 < ‖x - y.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx (h ▸ y.2))
      set t : ℝ := τ * Real.sqrt ((d : ℝ) / k) / ‖x - y.1‖
      have hrhs_eq : t * Real.sqrt ((k : ℝ) / d) * ‖x - y.1‖ = τ := by
        simp only [t]
        rw [div_mul_eq_mul_div, mul_right_comm _ _ (Real.sqrt ((k : ℝ) / d)),
          div_mul_cancel₀ _ hnorm_pos.ne', mul_assoc, ← Real.sqrt_mul (by positivity),
          div_mul_div_cancel₀ hd_pos.ne', div_self hk_pos.ne', Real.sqrt_one, mul_one]
      refine (hrhs_eq ▸ stiefelUniformMeasure_norm_stiefelProjMap_lt_le hk hkd (x - y.1)
        (by positivity : 0 < t)).trans_eq ?_
      have hc₀_nn : 0 ≤ stiefelAntiConcConst * τ * Real.sqrt ((d : ℝ) / k) := by
        have := stiefelAntiConcConst_pos; positivity
      rw [show stiefelAntiConcConst * t =
          (stiefelAntiConcConst * τ * Real.sqrt ((d : ℝ) / k)) * ‖x - y.1‖⁻¹ by
            simp only [t]; ring,
        mul_pow, ENNReal.ofReal_mul (pow_nonneg hc₀_nn k),
        ENNReal.ofReal_pow (inv_nonneg.mpr hnorm_pos.le), edist_dist, dist_eq_norm,
        ENNReal.ofReal_inv_of_pos hnorm_pos]
    refine (tsum_le_tsum hterm_le).trans ?_
    rw [ENNReal.tsum_mul_left, show ∑' y : Y, (edist x y.1)⁻¹ ^ k = Sk ^ k by
      simp only [Sk, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hk_pos.ne',
        ENNReal.rpow_one]]
    have h2k_pow : ((2 : ℝ) ^ (1 / (k : ℝ))) ^ k = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, one_div_mul_cancel hk_pos.ne',
        Real.rpow_one]
    have hfactor : ENNReal.ofReal ((stiefelAntiConcConst * τ *
        Real.sqrt ((d : ℝ) / k)) ^ k) = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal c * A⁻¹) ^ k := by
      have hrew : (stiefelAntiConcConst * τ * Real.sqrt ((d : ℝ) / k)) ^ k =
          2⁻¹ * (c * τ) ^ k := by
        simp only [c, mul_pow, h2k_pow]; ring
      rw [hrew, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul hc_pos.le,
        hofReal_τ]
    rw [hfactor, mul_assoc, ← mul_pow, show ENNReal.ofReal c * A⁻¹ * Sk = (ENNReal.ofReal c * Sk) *
      A⁻¹ by ring, ENNReal.mul_inv_cancel hA_pos.ne' hA_top, one_pow, mul_one]
  have hm_inf_U : Measurable fun U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k ↦
      Metric.infEDist (stiefelProjMap d k U x) (stiefelProjMap d k U '' Y) := by
    have heq : (fun U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) k ↦
        Metric.infEDist (stiefelProjMap d k U x) (stiefelProjMap d k U '' Y)) =
        fun U ↦ ⨅ y : Y, edist (stiefelProjMap d k U x) (stiefelProjMap d k U y.1) :=
      funext fun U ↦ infEDist_image_eq_iInf_of_nonempty hY_ne (stiefelProjMap d k U) _
    rw [heq]
    exact Measurable.iInf fun y ↦
      (((continuous_uncurry_stiefelProjMap d k).comp (Continuous.prodMk_left x)).edist
        ((continuous_uncurry_stiefelProjMap d k).comp (Continuous.prodMk_left y.1))).measurable
  have hm_Elt : MeasurableSet E_lt := measurableSet_lt hm_inf_U measurable_const
  have hprob_ge : (2 : ℝ≥0∞)⁻¹ ≤ σ E_ltᶜ := by
    rw [prob_compl_eq_one_sub hm_Elt]
    refine le_of_eq_of_le ?_ (tsub_le_tsub_left hprob_lt 1)
    rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by norm_num)]
  calc (2 : ℝ≥0∞)⁻¹ * A⁻¹ ^ p ≤ σ E_ltᶜ * A⁻¹ ^ p := mul_le_mul_left hprob_ge _
    _ = A⁻¹ ^ p * σ E_ltᶜ := mul_comm _ _
    _ = ∫⁻ _ in E_ltᶜ, ENNReal.ofReal τ ^ p ∂σ := by rw [hofReal_τ, setLIntegral_const]
    _ ≤ ∫⁻ U in E_ltᶜ,
          Metric.infEDist (stiefelProjMap d k U x) (stiefelProjMap d k U '' Y) ^ p ∂σ :=
        setLIntegral_mono' hm_Elt.compl fun U hU ↦ ENNReal.rpow_le_rpow (not_lt.mp hU) hp.le
    _ ≤ ∫⁻ U, Metric.infEDist (stiefelProjMap d k U x) (stiefelProjMap d k U '' Y) ^ p ∂σ :=
        setLIntegral_le_lintegral _ _

private lemma ae_lintegral_infEDist_stiefelProjMap_ge_of_complexity {d k : ℕ}
    (hk : 1 ≤ k) (hkd : k < d) {p : ℝ} (hr : 0 < p) {c : ℝ}
    (hc : c = (2 : ℝ) ^ (1 / (k : ℝ)) * stiefelAntiConcConst *
      Real.sqrt ((d : ℝ) / k)) {B : ℝ≥0∞}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hB : B = ENNReal.ofReal c * voronoiComplexityK k μ ν)
    (hν : ν.support.Countable) (hcompl_ne : μ ν.supportᶜ ≠ 0)
    (hK_top : voronoiComplexityK k μ ν ≠ ∞) :
    ∀ᵐ x ∂μ, (2 : ℝ≥0∞)⁻¹ * B⁻¹ ^ p * Metric.infEDist x ν.support ^ p ≤
      ∫⁻ U, Metric.infEDist (stiefelProjMap d k U x) (stiefelProjMap d k U '' ν.support) ^ p
        ∂stiefelUniformMeasure d k hkd.le := by
  have hY_ne : ν.support.Nonempty := nonempty_support_of_isProbabilityMeasure ν
  set K := voronoiComplexityK k μ ν
  have hK_pos : 0 < K := zero_lt_one.trans_le (one_le_voronoiComplexityK hk μ hY_ne)
  have hc_pos : 0 < c := by
    rw [hc]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) stiefelAntiConcConst_pos)
      (Real.sqrt_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hk)))
  have hB_pos : 0 < B := hB ▸ ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hK_pos.ne'
  have hB_top : B ≠ ∞ := hB ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_top
  have hae_le_K : ∀ᵐ x ∂μ.restrict ν.supportᶜ, voronoiComplexityAt k ν.support x ≤ K := by
    have hK_ess : K = essSup (voronoiComplexityAt k ν.support) (μ.restrict ν.supportᶜ) := by
      change voronoiComplexityK k μ ν = _
      rw [voronoiComplexityK_def, ite_eq_right_iff.mpr fun h0 ↦ (hcompl_ne h0).elim]
    rw [hK_ess]; exact ae_le_essSup
  filter_upwards [ae_imp_of_ae_restrict
    (hae_le_K.and (ae_restrict_mem ν.isClosed_support.measurableSet.compl))] with x hx_compl
  by_cases hxY : x ∈ ν.support
  · rw [(Metric.mem_iff_infEDist_zero_of_closed ν.isClosed_support).mp hxY,
      ENNReal.zero_rpow_of_pos hr, mul_zero]; exact zero_le
  · obtain ⟨hx_K, -⟩ := hx_compl hxY
    have hd_pos_x : 0 < Metric.infEDist x ν.support := pos_iff_ne_zero.mpr fun h0 ↦
      hxY ((Metric.mem_iff_infEDist_zero_of_closed ν.isClosed_support).mpr h0)
    set Sk : ℝ≥0∞ := (∑' y : ν.support, (edist x y.1)⁻¹ ^ k) ^ (1 / (k : ℝ))
    have hSk_le : Metric.infEDist x ν.support * Sk ≤ K := by rwa [← voronoiComplexityAt_def]
    have hSk_top : Sk ≠ ∞ := fun htop ↦ hK_top <| top_unique <| by
      rwa [htop, ENNReal.mul_top hd_pos_x.ne'] at hSk_le
    have hsum_top : (∑' y : ν.support, (edist x y.1)⁻¹ ^ k) ≠ ∞ := fun htop ↦ hSk_top <| by
      simp only [Sk, htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr hk))]
    have hpt := pointwise_lintegral_infEDist_stiefelProjMap_ge hk hkd ν.isClosed_support
      hν hY_ne hr hxY hsum_top
    rw [← hc] at hpt
    refine le_trans ?_ hpt
    rw [mul_assoc]; gcongr
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    refine ENNReal.rpow_le_rpow ?_ hr.le
    have hmul_le : ENNReal.ofReal c * Sk * (B⁻¹ * Metric.infEDist x ν.support) ≤ 1 :=
      calc ENNReal.ofReal c * Sk * (B⁻¹ * Metric.infEDist x ν.support)
          = (ENNReal.ofReal c * (Metric.infEDist x ν.support * Sk)) * B⁻¹ := by ring
        _ ≤ (ENNReal.ofReal c * K) * B⁻¹ := by gcongr
        _ = 1 := hB ▸ ENNReal.mul_inv_cancel hB_pos.ne' hB_top
    obtain ⟨y₀, hy₀, _⟩ := exists_edist_eq_infEDist ν.isClosed_support hY_ne x
    have hsum_pos : 0 < ∑' y : ν.support, (edist x y.1)⁻¹ ^ k :=
      (ENNReal.pow_pos (ENNReal.inv_pos.mpr (edist_ne_top x y₀)) k).trans_le
        (le_tsum (fun y : ν.support ↦ (edist x y.1)⁻¹ ^ k) ⟨y₀, hy₀⟩)
    have hcSk_pos : 0 < ENNReal.ofReal c * Sk :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' (ENNReal.rpow_pos hsum_pos hsum_top).ne'
    have hcSk_top : ENNReal.ofReal c * Sk ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSk_top
    calc B⁻¹ * Metric.infEDist x ν.support
        = (ENNReal.ofReal c * Sk)⁻¹ *
            ((ENNReal.ofReal c * Sk) * (B⁻¹ * Metric.infEDist x ν.support)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcSk_pos.ne' hcSk_top, one_mul]
      _ ≤ (ENNReal.ofReal c * Sk)⁻¹ * 1 := by gcongr
      _ = (ENNReal.ofReal c * Sk)⁻¹ := mul_one _

/-- **Comparison bound for the `k`-sliced Wasserstein distance under `VoronoiCondition` (explicit
universal constant).** For `1 ≤ p < ∞`, `1 ≤ k < d`, probability measures `μ, ν` on
`EuclideanSpace ℝ (Fin d)` with `ν.support.Countable`, and `VoronoiCondition μ ν`,
`W_p(μ, ν) ≤ ENNReal.ofReal (voronoiComparisonConst * √(d / k)) * K^{(k)}_{μ, ν} * SW_{p, k}(μ, ν)`.
-/
theorem wassersteinEDist_le_voronoiComplexityK_mul_slicedWassersteinKEDist {d k : ℕ}
    (hk : 1 ≤ k) (hkd : k < d) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ν.support.Countable) (hvor : VoronoiCondition μ ν) :
    TauCeti.wassersteinEDist p μ ν ≤
      ENNReal.ofReal (voronoiComparisonConst * Real.sqrt ((d : ℝ) / k)) *
        voronoiComplexityK k μ ν * slicedWassersteinKEDist d k hkd.le p μ ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hμν : μ = ν
  · subst hμν; simp
  have hSW_pos : 0 < slicedWassersteinKEDist d k hkd.le p μ ν :=
    pos_iff_ne_zero.mpr fun h0 ↦ hμν ((slicedWassersteinKEDist_eq_zero_iff hk hkd.le hp0 μ ν).mp h0)
  have hY_ne : ν.support.Nonempty := nonempty_support_of_isProbabilityMeasure ν
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) / k) :=
    Real.sqrt_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) hk_pos)
  by_cases hK_top : voronoiComplexityK k μ ν = ∞
  · have hc_pos : 0 < ENNReal.ofReal (voronoiComparisonConst * Real.sqrt ((d : ℝ) / k)) :=
      ENNReal.ofReal_pos.mpr (mul_pos voronoiComparisonConst_pos hsqrt_pos)
    rw [hK_top, ENNReal.mul_top hc_pos.ne', ENNReal.top_mul hSW_pos.ne']; exact le_top
  have hcompl_ne : μ ν.supportᶜ ≠ 0 := fun h0 ↦ hμν <|
    eq_of_voronoiCondition_of_measure_support_eq_one hvor <| le_antisymm prob_le_one <|
      tsub_eq_zero_iff_le.mp <| (h0 ▸ prob_compl_eq_one_sub ν.isClosed_support.measurableSet).symm
  set K := voronoiComplexityK k μ ν
  have hK_pos : 0 < K := zero_lt_one.trans_le (one_le_voronoiComplexityK hk μ hY_ne)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hr_ge_one : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  set c : ℝ := (2 : ℝ) ^ (1 / (k : ℝ)) * stiefelAntiConcConst *
    Real.sqrt ((d : ℝ) / k)
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) stiefelAntiConcConst_pos) hsqrt_pos
  set B : ℝ≥0∞ := ENNReal.ofReal c * K
  have hB_pos : 0 < B := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hK_pos.ne'
  have hB_top : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_top
  have hFubini :
      ∫⁻ x, (∫⁻ U, Metric.infEDist (stiefelProjMap d k U x)
          (stiefelProjMap d k U '' ν.support) ^ p.toReal ∂stiefelUniformMeasure d k hkd.le) ∂μ ≤
        slicedWassersteinKEDist d k hkd.le p μ ν ^ p.toReal := by
    have hm_prod : Measurable (Function.uncurry fun U x ↦
        Metric.infEDist (stiefelProjMap d k U x) (stiefelProjMap d k U '' ν.support) ^ p.toReal) :=
      measurable_uncurry_infEDist_stiefelProjMap (d := d) (k := k) hν hY_ne (q := p.toReal)
    rw [slicedWassersteinKEDist_eq_lintegral_rpow hkd.le hp0 hp_top μ ν, one_div,
      ENNReal.rpow_inv_rpow hr.ne']
    refine le_of_eq_of_le
      (lintegral_lintegral_swap (μ := stiefelUniformMeasure d k hkd.le) (ν := μ)
        hm_prod.aemeasurable).symm ?_
    exact lintegral_mono fun U ↦
      lintegral_infEDist_stiefelProjMap_le_wassersteinEDist_rpow hp hp_top μ ν U
  have hint_lb :
      (2 : ℝ≥0∞)⁻¹ * B⁻¹ ^ p.toReal * TauCeti.wassersteinEDist p μ ν ^ p.toReal ≤
        slicedWassersteinKEDist d k hkd.le p μ ν ^ p.toReal := by
    rw [wassersteinEDist_rpow_eq_lintegral_infEDist hp hp_top μ ν hvor,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.rpow_ne_top_of_nonneg hr.le (ENNReal.inv_ne_top.mpr hB_pos.ne')))]
    exact (lintegral_mono_ae (ae_lintegral_infEDist_stiefelProjMap_ge_of_complexity hk hkd hr rfl
      rfl hν hcompl_ne hK_top)).trans hFubini
  have hroot := ENNReal.rpow_le_rpow hint_lb (one_div_nonneg.mpr hr.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
    ← ENNReal.rpow_mul B⁻¹, ← ENNReal.rpow_mul (TauCeti.wassersteinEDist p μ ν),
    ← ENNReal.rpow_mul (slicedWassersteinKEDist d k hkd.le p μ ν),
    mul_one_div_cancel hr.ne', ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.inv_rpow 2 (1 / p.toReal)] at hroot
  set two_p : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / p.toReal)
  have htwo_p_pos : 0 < two_p := ENNReal.rpow_pos zero_lt_two ENNReal.ofNat_ne_top
  have htwo_p_top : two_p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr.le) ENNReal.ofNat_ne_top
  have hW_le : TauCeti.wassersteinEDist p μ ν ≤
      two_p * B * slicedWassersteinKEDist d k hkd.le p μ ν :=
    calc TauCeti.wassersteinEDist p μ ν
        = (two_p * two_p⁻¹) * (B * B⁻¹) * TauCeti.wassersteinEDist p μ ν := by
          rw [ENNReal.mul_inv_cancel htwo_p_pos.ne' htwo_p_top,
            ENNReal.mul_inv_cancel hB_pos.ne' hB_top, one_mul, one_mul]
      _ = (two_p * B) * (two_p⁻¹ * B⁻¹ * TauCeti.wassersteinEDist p μ ν) := by ring
      _ ≤ (two_p * B) * slicedWassersteinKEDist d k hkd.le p μ ν := by gcongr
  refine hW_le.trans ?_
  have htwo_p_le : two_p ≤ 2 :=
    (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_one_of_le₀ hr_ge_one hr.le)).trans_eq (ENNReal.rpow_one 2)
  have h2k_le : (2 : ℝ) ^ (1 / (k : ℝ)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le)).trans_eq (Real.rpow_one 2)
  have h2c_le : 2 * ENNReal.ofReal c ≤
      ENNReal.ofReal (voronoiComparisonConst * Real.sqrt ((d : ℝ) / k)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat (n := 2)).symm,
      ← ENNReal.ofReal_mul zero_le_two, voronoiComparisonConst_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos_const : 0 ≤ stiefelAntiConcConst * Real.sqrt ((d : ℝ) / k) := by
      have := stiefelAntiConcConst_pos; positivity
    calc 2 * ((2 : ℝ) ^ (1 / (k : ℝ)) * stiefelAntiConcConst *
          Real.sqrt ((d : ℝ) / k))
        = (2 * (2 : ℝ) ^ (1 / (k : ℝ))) *
            (stiefelAntiConcConst * Real.sqrt ((d : ℝ) / k)) := by ring
      _ ≤ (2 * 2) * (stiefelAntiConcConst * Real.sqrt ((d : ℝ) / k)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2k_le zero_le_two) hpos_const
      _ = 4 * stiefelAntiConcConst * Real.sqrt ((d : ℝ) / k) := by ring
  calc two_p * B * slicedWassersteinKEDist d k hkd.le p μ ν
      ≤ 2 * (ENNReal.ofReal c * K) * slicedWassersteinKEDist d k hkd.le p μ ν := by gcongr
    _ = (2 * ENNReal.ofReal c) * K * slicedWassersteinKEDist d k hkd.le p μ ν := by ring
    _ ≤ ENNReal.ofReal (voronoiComparisonConst * Real.sqrt ((d : ℝ) / k)) * K *
          slicedWassersteinKEDist d k hkd.le p μ ν := by gcongr

/-- **Universal-constant `k`-sliced Wasserstein comparison under `VoronoiCondition`.** -/
theorem exists_wassersteinEDist_le_voronoiComplexityK_mul_slicedWassersteinKEDist :
    ∃ C > (0 : ℝ), ∀ ⦃d k : ℕ⦄, 1 ≤ k → ∀ (hkd : k < d) ⦃p : ℝ≥0∞⦄, 1 ≤ p → p ≠ ∞ →
      ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        ν.support.Countable → VoronoiCondition μ ν →
          TauCeti.wassersteinEDist p μ ν ≤
            ENNReal.ofReal (C * Real.sqrt ((d : ℝ) / k)) *
              voronoiComplexityK k μ ν * slicedWassersteinKEDist d k hkd.le p μ ν :=
  ⟨voronoiComparisonConst, voronoiComparisonConst_pos,
    fun {_ _} hk hkd {_} hp hp_top μ ν _ _ hν hvor ↦
      wassersteinEDist_le_voronoiComplexityK_mul_slicedWassersteinKEDist hk hkd hp hp_top μ ν hν
        hvor⟩

private lemma wassersteinEDist_ne_top_of_hasFiniteMoment_of_voronoiCondition {d : ℕ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment p μ) (hvor : VoronoiCondition μ ν) :
    TauCeti.wassersteinEDist p μ ν ≠ ∞ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨y₀, hy₀⟩ := nonempty_support_of_isProbabilityMeasure ν
  have hm_fin : ∫⁻ x, edist y₀ x ^ p.toReal ∂μ ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp_top y₀ μ).mp hμ
  rw [wassersteinEDist_eq_lintegral_infEDist_rpow hp hp_top μ ν hvor]
  refine ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr.le) (ne_top_of_le_ne_top hm_fin ?_)
  exact lintegral_mono fun x ↦ edist_comm y₀ x ▸
    ENNReal.rpow_le_rpow (Metric.infEDist_le_edist_of_mem hy₀) hr.le

/-- Real-valued (`toReal`) form of the `k`-sliced Voronoi comparison bound for `μ ∈ P_p(ℝ^d)` when
`voronoiComplexityK k μ ν ≠ ∞`. -/
theorem wassersteinEDist_toReal_le_voronoiComplexityK_mul_slicedWassersteinKEDist {d k : ℕ}
    (hk : 1 ≤ k) (hkd : k < d) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : ν.support.Countable) (hvor : VoronoiCondition μ ν)
    (hK : voronoiComplexityK k μ ν ≠ ∞) :
    (TauCeti.wassersteinEDist p μ ν).toReal ≤
      voronoiComparisonConst * Real.sqrt ((d : ℝ) / k) *
        (voronoiComplexityK k μ ν).toReal *
        (slicedWassersteinKEDist d k hkd.le p μ ν).toReal := by
  have hSW_top : slicedWassersteinKEDist d k hkd.le p μ ν ≠ ∞ :=
    ne_top_of_le_ne_top
      (wassersteinEDist_ne_top_of_hasFiniteMoment_of_voronoiCondition hp hp_top hμ hvor)
      (slicedWassersteinKEDist_le_wassersteinEDist hkd.le p μ ν)
  have hrhs_top : ENNReal.ofReal (voronoiComparisonConst * Real.sqrt ((d : ℝ) / k)) *
      voronoiComplexityK k μ ν * slicedWassersteinKEDist d k hkd.le p μ ν ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) hSW_top
  have htr := ENNReal.toReal_mono hrhs_top
    (wassersteinEDist_le_voronoiComplexityK_mul_slicedWassersteinKEDist hk hkd hp hp_top μ ν hν
      hvor)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg voronoiComparisonConst_pos.le (Real.sqrt_nonneg _))] at htr

/-- **Comparison bound for the `1`-sliced Wasserstein distance under `VoronoiCondition` (explicit
universal constant).** -/
theorem wassersteinEDist_le_voronoiComplexity_mul_sphericalSlicedWassersteinEDist {d : ℕ}
    (hd : 2 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ν.support.Countable) (hvor : VoronoiCondition μ ν) :
    TauCeti.wassersteinEDist p μ ν ≤
      ENNReal.ofReal (voronoiComparisonConst * Real.sqrt d) *
        voronoiComplexity μ ν * sphericalSlicedWassersteinEDist p μ ν := by
  have h1d : 1 < d := by omega
  simpa only [Nat.cast_one, div_one, voronoiComplexity_eq_voronoiComplexityK_one,
    slicedWassersteinKEDist_one_eq_sphericalSlicedWassersteinEDist h1d.le] using
    wassersteinEDist_le_voronoiComplexityK_mul_slicedWassersteinKEDist le_rfl h1d hp hp_top μ ν hν
      hvor

/-- **Universal-constant `1`-sliced Wasserstein comparison under `VoronoiCondition`.** -/
theorem exists_wassersteinEDist_le_voronoiComplexity_mul_sphericalSlicedWassersteinEDist :
    ∃ C > (0 : ℝ), ∀ ⦃d : ℕ⦄, 2 ≤ d → ∀ ⦃p : ℝ≥0∞⦄, 1 ≤ p → p ≠ ∞ →
      ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], ν.support.Countable → VoronoiCondition μ ν →
          TauCeti.wassersteinEDist p μ ν ≤ ENNReal.ofReal (C * Real.sqrt d) *
            voronoiComplexity μ ν * sphericalSlicedWassersteinEDist p μ ν :=
  ⟨voronoiComparisonConst, voronoiComparisonConst_pos, fun {_} hd {_} hp hp_top μ ν _ _ hν hvor ↦
    wassersteinEDist_le_voronoiComplexity_mul_sphericalSlicedWassersteinEDist hd hp hp_top μ ν hν
      hvor⟩

/-- Real-valued (`toReal`) form of the `1`-sliced Voronoi comparison bound for `μ ∈ P_p(ℝ^d)` when
`voronoiComplexity μ ν ≠ ∞`. -/
theorem wassersteinEDist_toReal_le_voronoiComplexity_mul_sphericalSlicedWassersteinEDist {d : ℕ}
    (hd : 2 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : ν.support.Countable) (hvor : VoronoiCondition μ ν)
    (hK : voronoiComplexity μ ν ≠ ∞) :
    (TauCeti.wassersteinEDist p μ ν).toReal ≤ voronoiComparisonConst * Real.sqrt d *
      (voronoiComplexity μ ν).toReal * (sphericalSlicedWassersteinEDist p μ ν).toReal := by
  have h1d : 1 < d := by omega
  rw [voronoiComplexity_eq_voronoiComplexityK_one] at hK ⊢
  rw [← slicedWassersteinKEDist_one_eq_sphericalSlicedWassersteinEDist h1d.le]
  simpa only [Nat.cast_one, div_one] using
    wassersteinEDist_toReal_le_voronoiComplexityK_mul_slicedWassersteinKEDist le_rfl h1d hp hp_top
      μ ν hμ hν hvor hK

/-- **Max-sliced Wasserstein comparison bound under `VoronoiCondition` (explicit constant).** -/
theorem wassersteinEDist_le_voronoiComplexity_mul_maxSlicedWassersteinEDist {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ν.support.Countable) (hvor : VoronoiCondition μ ν) :
    TauCeti.wassersteinEDist p μ ν ≤ ENNReal.ofReal (voronoiComparisonConst * Real.sqrt d) *
      voronoiComplexity μ ν * maxSlicedWassersteinEDist p μ ν := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  refine (wassersteinEDist_le_voronoiComplexity_mul_sphericalSlicedWassersteinEDist hd hp hp_top μ ν
    hν hvor).trans ?_
  gcongr; exact sphericalSlicedWassersteinEDist_le_maxSlicedWassersteinEDist p μ ν

/-- **Universal-constant max-sliced Wasserstein comparison under `VoronoiCondition`.** -/
theorem exists_wassersteinEDist_le_voronoiComplexity_mul_maxSlicedWassersteinEDist :
    ∃ C > (0 : ℝ), ∀ ⦃d : ℕ⦄, 2 ≤ d → ∀ ⦃p : ℝ≥0∞⦄, 1 ≤ p → p ≠ ∞ →
      ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
        [IsProbabilityMeasure ν], ν.support.Countable → VoronoiCondition μ ν →
          TauCeti.wassersteinEDist p μ ν ≤ ENNReal.ofReal (C * Real.sqrt d) *
            voronoiComplexity μ ν * maxSlicedWassersteinEDist p μ ν :=
  ⟨voronoiComparisonConst, voronoiComparisonConst_pos, fun {_} hd {_} hp hp_top μ ν _ _ hν hvor ↦
    wassersteinEDist_le_voronoiComplexity_mul_maxSlicedWassersteinEDist hd hp hp_top μ ν hν hvor⟩

end VoronoiComparisonBounds

end Papers.arxiv_2608_13374
