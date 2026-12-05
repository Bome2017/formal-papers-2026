module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.BallCoveringDensity
public import PaperLib.MeasureTheory.EuclideanConfiguration.Defs
public import Papers.arxiv_2606_25854.SphericalGeometry

/-!
# Equatorial Stereographic Metric, Volume, and Grid-Cube Covering Transfers

Equatorial stereographic conformal weight, hemisphere metric-volume estimates, Euclidean grid-cube
decompositions, and upper/lower hemisphere covering transfers supporting
`Papers.arxiv_2606_25854.AsymptoticCovering` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.stereoWeight`,
  `Papers.arxiv_2606_25854.stereoWeight_pos`,
  `Papers.arxiv_2606_25854.stereoWeight_bounds`,
  `Papers.arxiv_2606_25854.univ_eq_union_hemispheres`,
  `Papers.arxiv_2606_25854.setLIntegral_stereoWeight_closedBall_one_add_le`,
  `Papers.arxiv_2606_25854.le_setLIntegral_stereoWeight_closedBall_one_sub`:
  conformal factor and weighted-volume estimates on thickened/shrunk closed unit balls.
- `Papers.arxiv_2606_25854.intVec`,
  `Papers.arxiv_2606_25854.gridClosedCube`,
  `Papers.arxiv_2606_25854.mem_gridClosedCube`,
  `Papers.arxiv_2606_25854.center_mem_gridClosedCube`,
  `Papers.arxiv_2606_25854.gridHalfOpenCube`,
  `Papers.arxiv_2606_25854.norm_sub_le_of_mem_gridClosedCube`,
  `Papers.arxiv_2606_25854.gridHalfOpenCube_subset_gridClosedCube`,
  `Papers.arxiv_2606_25854.exists_mem_gridHalfOpenCube`,
  `Papers.arxiv_2606_25854.measurableSet_gridHalfOpenCube`,
  `Papers.arxiv_2606_25854.volume_gridHalfOpenCube`,
  `Papers.arxiv_2606_25854.disjoint_gridHalfOpenCube`,
  `Papers.arxiv_2606_25854.finite_gridClosedCube_inter_closedBall`,
  `Papers.arxiv_2606_25854.tendsto_ballCoveringNumber_closedCube_scaled`,
  `Papers.arxiv_2606_25854.hemisphere_cover_upper_bound`,
  `Papers.arxiv_2606_25854.hemisphere_cover_lower_bound`:
  grid-cube partition primitives, scaled cube covering-number limits, and hemisphere covering
  transfers.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`, Section 5.1 &
  Appendix B.2): chart and grid-cube estimates for `\label{lem:covering_density}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter MeasureTheory Metric Topology
open scoped ENNReal Manifold Pointwise RealInnerProductSpace

/-! ### 1. Equatorial stereographic metric and volume estimates -/

/-- Equatorial stereographic conformal factor $2 / (1 + \lVert y \rVert^2)$ on $\mathbb{R}^d$. -/
noncomputable def stereoWeight {d : ℕ} (y : EucSpace d) : ℝ := 2 / (1 + ‖y‖ ^ 2)

/-- Positivity of the stereographic conformal factor `stereoWeight y`. -/
theorem stereoWeight_pos {d : ℕ} (y : EucSpace d) : 0 < stereoWeight y := by
  unfold stereoWeight; positivity

private theorem stereoWeight_le_two {d : ℕ} (y : EucSpace d) : stereoWeight y ≤ 2 := by
  unfold stereoWeight; exact div_le_self zero_le_two (le_add_of_nonneg_right (sq_nonneg _))

private theorem one_le_stereoWeight_of_norm_le_one {d : ℕ} {y : EucSpace d} (hy : ‖y‖ ≤ 1) :
    1 ≤ stereoWeight y := by
  unfold stereoWeight; exact (one_le_div (by positivity)).mpr (by nlinarith [norm_nonneg y])

private theorem sin_sphereDist_half_equatorialStereoInv {d : ℕ}
    [Fact (Module.finrank ℝ (EucSpace (d + 1)) = d + 1)] (z : SpherePt d)
    (y₁ y₂ : EucSpace d) :
    Real.sin (TauCeti.sphereDist (TauCeti.equatorialStereoInv d z y₁)
        (TauCeti.equatorialStereoInv d z y₂) / 2) =
      ‖y₁ - y₂‖ / Real.sqrt ((1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)) := by
  let φ := TauCeti.equatorialStereoInv d z
  have hsq : (2 * Real.sin (TauCeti.sphereDist (φ y₁) (φ y₂) / 2)) ^ 2 =
      (2 * (‖y₁ - y₂‖ / Real.sqrt ((1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)))) ^ 2 := by
    have hnorm : ‖(φ y₁ : EucSpace (d + 1)) - (φ y₂ : EucSpace (d + 1))‖ ^ 2 =
        2 * (1 - ⟪(φ y₁ : EucSpace (d + 1)), (φ y₂ : EucSpace (d + 1))⟫) := by
      rw [norm_sub_sq_real, norm_coe_spherePt, norm_coe_spherePt]; ring
    rw [← TauCeti.norm_sub_eq_two_mul_sin, hnorm,
      TauCeti.one_sub_inner_equatorialStereoInv_equatorialStereoInv, mul_pow, div_pow,
      Real.sq_sqrt (by positivity)]; ring
  exact mul_left_cancel₀ two_ne_zero ((sq_eq_sq₀
    (mul_nonneg zero_le_two (TauCeti.sin_sphereDist_half_nonneg (φ y₁) (φ y₂)))
    (mul_nonneg zero_le_two (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))).mp hsq)

private theorem norm_sub_equatorialStereoInv_eq {d : ℕ}
    [Fact (Module.finrank ℝ (EucSpace (d + 1)) = d + 1)] (z : SpherePt d)
    (y₁ y₂ : EucSpace d) :
    ‖y₁ - y₂‖ = Real.sqrt ((1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)) *
      Real.sin (TauCeti.sphereDist (TauCeti.equatorialStereoInv d z y₁)
        (TauCeti.equatorialStereoInv d z y₂) / 2) := by
  have hden : 0 < Real.sqrt ((1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)) := Real.sqrt_pos.mpr (by positivity)
  rw [sin_sphereDist_half_equatorialStereoInv, mul_div_cancel₀ _ hden.ne']

private theorem one_add_norm_sq_bounds {d : ℕ} {y₀ y : EucSpace d} {η : ℝ}
    (hy₀ : ‖y₀‖ ≤ 1) (hy : ‖y - y₀‖ ≤ η) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (1 - 3 * η) * (1 + ‖y₀‖ ^ 2) ≤ 1 + ‖y‖ ^ 2 ∧
      1 + ‖y‖ ^ 2 ≤ (1 + 3 * η) * (1 + ‖y₀‖ ^ 2) := by
  have hy_norm : ‖y‖ ≤ 2 := by
    calc ‖y‖ = ‖y₀ + (y - y₀)‖ := by abel_nf
      _ ≤ ‖y₀‖ + ‖y - y₀‖ := norm_add_le _ _
      _ ≤ 1 + η := add_le_add hy₀ hy
      _ ≤ 2 := by linarith
  have hdiff : |‖y‖ ^ 2 - ‖y₀‖ ^ 2| ≤ 3 * η * (1 + ‖y₀‖ ^ 2) := by
    have h1 : |‖y‖ - ‖y₀‖| ≤ η := (abs_norm_sub_norm_le y y₀).trans hy
    have h2 : 0 ≤ ‖y‖ + ‖y₀‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have h4 : |‖y‖ ^ 2 - ‖y₀‖ ^ 2| = |‖y‖ - ‖y₀‖| * (‖y‖ + ‖y₀‖) := by
      rw [show ‖y‖ ^ 2 - ‖y₀‖ ^ 2 = (‖y‖ - ‖y₀‖) * (‖y‖ + ‖y₀‖) by ring, abs_mul,
        abs_of_nonneg h2]
    have h5 : |‖y‖ - ‖y₀‖| * (‖y‖ + ‖y₀‖) ≤ η * 3 := mul_le_mul h1 (by linarith) h2 hη0
    have h6 : 1 ≤ 1 + ‖y₀‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    nlinarith
  obtain ⟨hl, hr⟩ := abs_le.mp hdiff; exact ⟨by linarith, by linarith⟩

private theorem sqrt_mul_one_add_norm_sq_bounds {d : ℕ} {y₀ y₁ y₂ : EucSpace d} {η : ℝ}
    (hy₀ : ‖y₀‖ ≤ 1) (hy₁ : ‖y₁ - y₀‖ ≤ η) (hy₂ : ‖y₂ - y₀‖ ≤ η)
    (hη0 : 0 ≤ η) (hη3 : 3 * η < 1) :
    (1 - 3 * η) * (1 + ‖y₀‖ ^ 2) ≤ Real.sqrt ((1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)) ∧
      Real.sqrt ((1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)) ≤ (1 + 3 * η) * (1 + ‖y₀‖ ^ 2) := by
  obtain ⟨hl₁, hr₁⟩ := one_add_norm_sq_bounds hy₀ hy₁ hη0 (by linarith)
  obtain ⟨hl₂, hr₂⟩ := one_add_norm_sq_bounds hy₀ hy₂ hη0 (by linarith)
  have hpos : 0 ≤ (1 - 3 * η) * (1 + ‖y₀‖ ^ 2) := by positivity
  have hpos2 : 0 ≤ (1 + 3 * η) * (1 + ‖y₀‖ ^ 2) := by positivity
  constructor
  · rw [← Real.sqrt_sq hpos]
    refine Real.sqrt_le_sqrt ?_
    calc ((1 - 3 * η) * (1 + ‖y₀‖ ^ 2)) ^ 2
        = ((1 - 3 * η) * (1 + ‖y₀‖ ^ 2)) * ((1 - 3 * η) * (1 + ‖y₀‖ ^ 2)) := by ring
      _ ≤ (1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2) := mul_le_mul hl₁ hl₂ hpos (by positivity)
  · rw [← Real.sqrt_sq hpos2]
    refine Real.sqrt_le_sqrt ?_
    calc (1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)
        ≤ ((1 + 3 * η) * (1 + ‖y₀‖ ^ 2)) * ((1 + 3 * η) * (1 + ‖y₀‖ ^ 2)) :=
          mul_le_mul hr₁ hr₂ (by positivity) hpos2
      _ = ((1 + 3 * η) * (1 + ‖y₀‖ ^ 2)) ^ 2 := by ring

/-- Local oscillation bounds for `stereoWeight` near `y₀` with `‖y₀‖ ≤ 1`. -/
theorem stereoWeight_bounds {d : ℕ} {y₀ y : EucSpace d} {η : ℝ}
    (hy₀ : ‖y₀‖ ≤ 1) (hy : ‖y - y₀‖ ≤ η) (hη0 : 0 ≤ η) (hη3 : 3 * η < 1) :
    (1 - 3 * η) * stereoWeight y ≤ stereoWeight y₀ ∧
      stereoWeight y₀ ≤ (1 + 3 * η) * stereoWeight y := by
  obtain ⟨hl, hr⟩ := one_add_norm_sq_bounds hy₀ hy hη0 (by linarith)
  unfold stereoWeight
  have hp₀ : 0 < 1 + ‖y₀‖ ^ 2 := by positivity
  have hp : 0 < 1 + ‖y‖ ^ 2 := by positivity
  exact ⟨by rw [mul_div_assoc', div_le_div_iff₀ hp hp₀]; nlinarith,
    by rw [mul_div_assoc', div_le_div_iff₀ hp₀ hp]; nlinarith⟩

private theorem equatorialStereoInv_image_closedBall {d : ℕ}
    [Fact (Module.finrank ℝ (EucSpace (d + 1)) = d + 1)] (z : SpherePt d) :
    TauCeti.equatorialStereoInv d z '' Metric.closedBall 0 1 =
      {x : SpherePt d | Real.pi / 2 ≤ TauCeti.sphereDist x z} := by
  ext x; simp only [mem_image, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hinner : ⟪(TauCeti.equatorialStereoInv d z y : EucSpace (d + 1)),
        (z : EucSpace (d + 1))⟫ ≤ 0 := by
      rw [TauCeti.inner_equatorialStereoInv_pole]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg y]) (by positivity)
    rw [← TauCeti.cos_sphereDist] at hinner
    have hpi2 : Real.cos (TauCeti.sphereDist (TauCeti.equatorialStereoInv d z y) z) ≤
        Real.cos (Real.pi / 2) := by simpa [Real.cos_pi_div_two] using hinner
    exact (Real.strictAntiOn_cos.le_iff_ge
      ⟨TauCeti.sphereDist_nonneg _ _, TauCeti.sphereDist_le_pi _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mp hpi2
  · intro hx
    have hxz : x ≠ z := fun heq ↦ by
      subst heq; rw [TauCeti.sphereDist_self] at hx; linarith [Real.pi_pos]
    refine ⟨TauCeti.equatorialStereo d z x, ?_, TauCeti.equatorialStereoInv_equatorialStereo d hxz⟩
    have hcos : Real.cos (TauCeti.sphereDist x z) ≤ Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨TauCeti.sphereDist_nonneg x z, TauCeti.sphereDist_le_pi x z⟩ hx
    rw [TauCeti.cos_sphereDist, Real.cos_pi_div_two] at hcos
    have hpole := TauCeti.inner_equatorialStereoInv_pole d z (TauCeti.equatorialStereo d z x)
    rw [TauCeti.equatorialStereoInv_equatorialStereo d hxz] at hpole
    have hdiv : (‖TauCeti.equatorialStereo d z x‖ ^ 2 - 1) /
        (1 + ‖TauCeti.equatorialStereo d z x‖ ^ 2) ≤ 0 := hpole ▸ hcos
    have hsq : ‖TauCeti.equatorialStereo d z x‖ ^ 2 - 1 ≤ 0 := by
      rcases div_nonpos_iff.mp hdiv with ⟨_, _⟩ | ⟨hnum, _⟩
      · linarith [sq_nonneg ‖TauCeti.equatorialStereo d z x‖]
      · exact hnum
    nlinarith [norm_nonneg (TauCeti.equatorialStereo d z x)]

/-- Two opposite stereographic unit-ball charts cover the whole sphere `S^d`. -/
theorem univ_eq_union_hemispheres {d : ℕ} (z₀ : SpherePt d) :
    @TauCeti.equatorialStereoInv (EucSpace (d + 1)) _ _ d ⟨finrank_euclideanSpace_fin⟩
        (-z₀) '' Metric.closedBall 0 1 ∪
      @TauCeti.equatorialStereoInv (EucSpace (d + 1)) _ _ d ⟨finrank_euclideanSpace_fin⟩
        z₀ '' Metric.closedBall 0 1 = Set.univ := by
  have _ : Fact (Module.finrank ℝ (EucSpace (d + 1)) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [equatorialStereoInv_image_closedBall (-z₀), equatorialStereoInv_image_closedBall z₀]
  ext x; simp only [mem_union, mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [TauCeti.sphereDist_neg_right]
  exact (le_total (TauCeti.sphereDist x z₀) (Real.pi / 2)).imp (fun h ↦ by linarith) id

private theorem setLIntegral_stereoWeight_closedBall {d : ℕ} (hd : 1 ≤ d) :
    ∫⁻ y in Metric.closedBall (0 : EucSpace d) 1,
        ENNReal.ofReal (stereoWeight y ^ d) ∂volume =
      ENNReal.ofReal (TauCeti.roundSphereVolume d / 2) := by
  have _ : Fact (Module.finrank ℝ (EucSpace (d + 1)) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  let z₀ := northPole d; let φ := TauCeti.equatorialStereoInv d z₀
  have hmap := TauCeti.map_withDensity_equatorialStereoInv d hd z₀
  have hemb := TauCeti.measurableEmbedding_equatorialStereoInv d z₀
  have hinj := TauCeti.equatorialStereoInv_injective d z₀
  have him_meas : MeasurableSet (φ '' Metric.closedBall 0 1) :=
    hemb.measurableSet_image.mpr measurableSet_closedBall
  have hhemi := TauCeti.riemannianVolume_sphere_hemisphere hd z₀
  rw [← equatorialStereoInv_image_closedBall z₀] at hhemi
  have hlhs :
      (volume.withDensity fun y : EucSpace d ↦ ENNReal.ofReal (stereoWeight y ^ d)).map φ
        (φ '' Metric.closedBall 0 1) =
      ∫⁻ y in Metric.closedBall (0 : EucSpace d) 1,
        ENNReal.ofReal (stereoWeight y ^ d) ∂volume := by
    rw [Measure.map_apply hemb.measurable him_meas, hinj.preimage_image,
      withDensity_apply _ measurableSet_closedBall]
  have hmap' : (volume.withDensity fun y : EucSpace d ↦
      ENNReal.ofReal (stereoWeight y ^ d)).map φ =
      TauCeti.riemannianVolume (𝓡 d) (Metric.sphere (0 : EucSpace (d + 1)) 1) := by
    simpa only [stereoWeight, φ] using hmap
  rw [← hlhs, hmap', hhemi]

private theorem volume_closedBall_eq_ofReal {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : EucSpace d) R) =
      ENNReal.ofReal (R ^ d * volume.real (Metric.closedBall (0 : EucSpace d) 1)) := by
  have hfin : volume (Metric.closedBall (0 : EucSpace d) 1) < ⊤ :=
    Metric.isBounded_closedBall.measure_lt_top
  rw [Measure.addHaar_closedBall' volume (0 : EucSpace d) hR, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul (pow_nonneg hR d)]
  rfl

private theorem setLIntegral_stereoWeight_sdiff_le {d : ℕ} {A B : Set (EucSpace d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ y in A \ B, ENNReal.ofReal (stereoWeight y ^ d) ∂volume ≤
      ENNReal.ofReal (2 ^ d) * volume (A \ B) := by
  calc ∫⁻ y in A \ B, ENNReal.ofReal (stereoWeight y ^ d) ∂volume
      ≤ ∫⁻ _y in A \ B, ENNReal.ofReal (2 ^ d) ∂volume :=
        setLIntegral_mono' (hA.diff hB) fun y _ ↦ ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (stereoWeight_pos y).le (stereoWeight_le_two y) d)
    _ = ENNReal.ofReal (2 ^ d) * volume (A \ B) := setLIntegral_const _ _

/-- Upper bound on the weighted stereographic integral over `closedBall 0 (1 + η)`. -/
theorem setLIntegral_stereoWeight_closedBall_one_add_le {d : ℕ} (hd : 1 ≤ d)
    {η : ℝ} (hη : 0 ≤ η) :
    ∫⁻ y in Metric.closedBall (0 : EucSpace d) (1 + η),
        ENNReal.ofReal (stereoWeight y ^ d) ∂volume ≤
      ENNReal.ofReal (TauCeti.roundSphereVolume d / 2 +
        2 ^ d * (((1 + η) ^ d - 1) * volume.real (Metric.closedBall (0 : EucSpace d) 1))) := by
  let B₁ := Metric.closedBall (0 : EucSpace d) 1
  let B₂ := Metric.closedBall (0 : EucSpace d) (1 + η)
  let VB := volume.real B₁
  have hdiff_vol : volume (B₂ \ B₁) = ENNReal.ofReal (((1 + η) ^ d - 1) * VB) := by
    rw [measure_sdiff (Metric.closedBall_subset_closedBall (by linarith))
        measurableSet_closedBall.nullMeasurableSet Metric.isBounded_closedBall.measure_lt_top.ne]
    change volume B₂ - volume B₁ = _
    have hV1 : volume B₁ = ENNReal.ofReal VB := by
      rw [volume_closedBall_eq_ofReal zero_le_one, one_pow, one_mul]
    have hV2 : volume B₂ = ENNReal.ofReal ((1 + η) ^ d * VB) :=
      volume_closedBall_eq_ofReal (by linarith)
    have hVB_nn : 0 ≤ VB := ENNReal.toReal_nonneg
    rw [hV1, hV2, ← ENNReal.ofReal_sub ((1 + η) ^ d * VB) hVB_nn]
    congr 1; ring
  have hle_diff := (setLIntegral_stereoWeight_sdiff_le measurableSet_closedBall
    measurableSet_closedBall (A := B₂) (B := B₁)).trans_eq (by
      rw [hdiff_vol, ← ENNReal.ofReal_mul (by positivity)])
  have hnn1 : 0 ≤ TauCeti.roundSphereVolume d / 2 := by linarith [TauCeti.roundSphereVolume_pos d]
  have hnn2 : 0 ≤ 2 ^ d * (((1 + η) ^ d - 1) * VB) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
      ENNReal.toReal_nonneg)
  calc ∫⁻ y in B₂, ENNReal.ofReal (stereoWeight y ^ d) ∂volume
      ≤ ∫⁻ y in B₁ ∪ (B₂ \ B₁), ENNReal.ofReal (stereoWeight y ^ d) ∂volume :=
        lintegral_mono_set fun y hy ↦ by
          by_cases hy₁ : y ∈ B₁
          · exact Or.inl hy₁
          · exact Or.inr ⟨hy, hy₁⟩
    _ = ∫⁻ y in B₁, ENNReal.ofReal (stereoWeight y ^ d) ∂volume +
          ∫⁻ y in B₂ \ B₁, ENNReal.ofReal (stereoWeight y ^ d) ∂volume :=
        lintegral_union (measurableSet_closedBall.diff measurableSet_closedBall)
          disjoint_sdiff_self_right
    _ ≤ ENNReal.ofReal (TauCeti.roundSphereVolume d / 2) +
          ENNReal.ofReal (2 ^ d * (((1 + η) ^ d - 1) * VB)) :=
        add_le_add (setLIntegral_stereoWeight_closedBall hd).le hle_diff
    _ = ENNReal.ofReal (TauCeti.roundSphereVolume d / 2 + 2 ^ d * (((1 + η) ^ d - 1) * VB)) :=
        (ENNReal.ofReal_add hnn1 hnn2).symm

/-- Lower bound on the weighted stereographic integral over `closedBall 0 (1 - 2 * σ)`. -/
theorem le_setLIntegral_stereoWeight_closedBall_one_sub {d : ℕ} (hd : 1 ≤ d)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ2 : 2 * σ ≤ 1) :
    ENNReal.ofReal (TauCeti.roundSphereVolume d / 2 -
        2 ^ d * ((1 - (1 - 2 * σ) ^ d) * volume.real (Metric.closedBall (0 : EucSpace d) 1))) ≤
      ∫⁻ y in Metric.closedBall (0 : EucSpace d) (1 - 2 * σ),
        ENNReal.ofReal (stereoWeight y ^ d) ∂volume := by
  let B₁ := Metric.closedBall (0 : EucSpace d) 1
  let B₀ := Metric.closedBall (0 : EucSpace d) (1 - 2 * σ)
  let VB := volume.real B₁
  have hdiff_vol : volume (B₁ \ B₀) = ENNReal.ofReal ((1 - (1 - 2 * σ) ^ d) * VB) := by
    rw [measure_sdiff (Metric.closedBall_subset_closedBall (by linarith))
        measurableSet_closedBall.nullMeasurableSet Metric.isBounded_closedBall.measure_lt_top.ne]
    change volume B₁ - volume B₀ = _
    have hV1 : volume B₁ = ENNReal.ofReal VB := by
      rw [volume_closedBall_eq_ofReal zero_le_one, one_pow, one_mul]
    have hV0 : volume B₀ = ENNReal.ofReal ((1 - 2 * σ) ^ d * VB) :=
      volume_closedBall_eq_ofReal (by linarith)
    have hnn0 : 0 ≤ (1 - 2 * σ) ^ d * VB :=
      mul_nonneg (pow_nonneg (by linarith) d) ENNReal.toReal_nonneg
    rw [hV1, hV0, ← ENNReal.ofReal_sub VB hnn0]
    congr 1; ring
  have hle_diff := (setLIntegral_stereoWeight_sdiff_le measurableSet_closedBall
    measurableSet_closedBall (A := B₁) (B := B₀)).trans_eq (by
      rw [hdiff_vol, ← ENNReal.ofReal_mul (by positivity)])
  have hsum : ENNReal.ofReal (TauCeti.roundSphereVolume d / 2) ≤
      ∫⁻ y in B₀, ENNReal.ofReal (stereoWeight y ^ d) ∂volume +
        ENNReal.ofReal (2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB)) := by
    calc ENNReal.ofReal (TauCeti.roundSphereVolume d / 2)
        = ∫⁻ y in B₁, ENNReal.ofReal (stereoWeight y ^ d) ∂volume :=
          (setLIntegral_stereoWeight_closedBall hd).symm
      _ ≤ ∫⁻ y in B₀ ∪ (B₁ \ B₀), ENNReal.ofReal (stereoWeight y ^ d) ∂volume :=
          lintegral_mono_set fun y hy ↦ by
            by_cases hy₀ : y ∈ B₀
            · exact Or.inl hy₀
            · exact Or.inr ⟨hy, hy₀⟩
      _ = ∫⁻ y in B₀, ENNReal.ofReal (stereoWeight y ^ d) ∂volume +
            ∫⁻ y in B₁ \ B₀, ENNReal.ofReal (stereoWeight y ^ d) ∂volume :=
          lintegral_union (measurableSet_closedBall.diff measurableSet_closedBall)
            disjoint_sdiff_self_right
      _ ≤ ∫⁻ y in B₀, ENNReal.ofReal (stereoWeight y ^ d) ∂volume +
            ENNReal.ofReal (2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB)) :=
          add_le_add le_rfl hle_diff
  have hnn2 : 0 ≤ 2 ^ d * ((1 - (1 - 2 * σ) ^ d) * VB) :=
    mul_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))) ENNReal.toReal_nonneg)
  rw [ENNReal.ofReal_sub _ hnn2]; exact tsub_le_iff_right.mpr hsum

/-! ### 2. Grid cubes and hemisphere covering transfers -/

/-- Integer lattice vector embedded into `EucSpace d`. -/
def intVec {d : ℕ} (z : Fin d → ℤ) : EucSpace d := WithLp.toLp 2 (fun i ↦ (z i : ℝ))

private def intBox (d : ℕ) (M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)

private theorem mem_intBox_of_abs_le {d : ℕ} {B : ℝ} {z : Fin d → ℤ}
    (hz : ∀ i, |(z i : ℝ)| ≤ B) : z ∈ intBox d ⌊B⌋₊ := by
  rw [intBox, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc, ← abs_le]
  have hnat : (|z i|).toNat ≤ ⌊B⌋₊ := Nat.le_floor (by
    have hcast : ((|z i|.toNat : ℝ)) = |(z i : ℝ)| := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg (z i)), Int.cast_abs]
    rw [hcast]; exact hz i)
  omega

/-- Closed axis-aligned grid cube of side `δ` centered at `δ • intVec z`. -/
noncomputable def gridClosedCube {d : ℕ} (δ : ℝ) (z : Fin d → ℤ) : Set (EucSpace d) :=
  (δ • intVec z) +ᵥ MeasureTheory.closedCube d (δ / 2)

/-- Membership in `gridClosedCube δ z` via coordinate distances to `δ * z i`. -/
theorem mem_gridClosedCube {d : ℕ} {δ : ℝ} {z : Fin d → ℤ} {x : EucSpace d} :
    x ∈ gridClosedCube δ z ↔ ∀ i, |x i - δ * (z i : ℝ)| ≤ δ / 2 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simpa [intVec, vadd_eq_add, add_sub_cancel_left] using
      (MeasureTheory.mem_closedCube_iff_abs.mp hy) i
  · intro hx
    refine ⟨x - δ • intVec z, MeasureTheory.mem_closedCube_iff_abs.mpr fun i ↦ ?_,
      by simp [vadd_eq_add]⟩
    simpa [intVec] using hx i

/-- Center `δ • intVec z` belongs to `gridClosedCube δ z` whenever `0 ≤ δ`. -/
theorem center_mem_gridClosedCube {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (z : Fin d → ℤ) :
    δ • intVec z ∈ gridClosedCube δ z :=
  ⟨0, MeasureTheory.zero_mem_closedCube (by linarith), by simp [vadd_eq_add]⟩

/-- Euclidean diameter bound `‖x - y‖ ≤ √d * δ` for points in the same `gridClosedCube δ z`. -/
theorem norm_sub_le_of_mem_gridClosedCube {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {z : Fin d → ℤ} {x y : EucSpace d} (hx : x ∈ gridClosedCube δ z)
    (hy : y ∈ gridClosedCube δ z) : ‖x - y‖ ≤ Real.sqrt d * δ := by
  refine MeasureTheory.norm_le_of_mem_closedCube hδ
    (MeasureTheory.mem_closedCube_iff_abs.mpr fun i ↦ ?_)
  have hxi := mem_gridClosedCube.mp hx i; have hyi := mem_gridClosedCube.mp hy i
  have htri := abs_sub_le (x i) (δ * (z i : ℝ)) (y i)
  rw [abs_sub_comm (δ * (z i : ℝ)) (y i)] at htri
  change |x i - y i| ≤ δ; linarith

/-- Half-open axis-aligned grid cube `[δzᵢ - δ/2, δzᵢ + δ/2)` partitioning `EucSpace d`. -/
def gridHalfOpenCube {d : ℕ} (δ : ℝ) (z : Fin d → ℤ) : Set (EucSpace d) :=
  {x | ∀ i, δ * (z i : ℝ) - δ / 2 ≤ x i ∧ x i < δ * (z i : ℝ) + δ / 2}

/-- Inclusion `gridHalfOpenCube δ z ⊆ gridClosedCube δ z`. -/
theorem gridHalfOpenCube_subset_gridClosedCube {d : ℕ} (δ : ℝ) (z : Fin d → ℤ) :
    gridHalfOpenCube δ z ⊆ gridClosedCube δ z := fun _ hx ↦
  mem_gridClosedCube.mpr fun i ↦ abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- Every point of `EucSpace d` lies in some `gridHalfOpenCube δ z` for `0 < δ`. -/
theorem exists_mem_gridHalfOpenCube {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : EucSpace d) :
    ∃ z : Fin d → ℤ, x ∈ gridHalfOpenCube δ z := by
  refine ⟨fun i ↦ ⌊x i / δ + 1 / 2⌋, fun i ↦ ?_⟩
  have h1 : (⌊x i / δ + 1 / 2⌋ : ℝ) * δ ≤ (x i / δ + 1 / 2) * δ :=
    mul_le_mul_of_nonneg_right (Int.floor_le _) hδ.le
  have h2 : (x i / δ + 1 / 2) * δ < ((⌊x i / δ + 1 / 2⌋ : ℝ) + 1) * δ :=
    mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hδ
  have h3 : (x i / δ + 1 / 2) * δ = x i + δ / 2 := by field_simp [hδ.ne']
  exact ⟨by linarith, by linarith⟩

private theorem gridHalfOpenCube_eq_preimage {d : ℕ} (δ : ℝ) (z : Fin d → ℤ) :
    gridHalfOpenCube δ z = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.pi Set.univ (fun i : Fin d ↦
        Set.Ico (δ * (z i : ℝ) - δ / 2) (δ * (z i : ℝ) + δ / 2)) := by
  ext x; simp [gridHalfOpenCube]

/-- Measurability of `gridHalfOpenCube δ z`. -/
theorem measurableSet_gridHalfOpenCube {d : ℕ} (δ : ℝ) (z : Fin d → ℤ) :
    MeasurableSet (gridHalfOpenCube δ z) := by
  rw [gridHalfOpenCube_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (ι := Fin d)).measurable

/-- Lebesgue volume `δ ^ d` of `gridHalfOpenCube δ z` for `0 ≤ δ`. -/
theorem volume_gridHalfOpenCube {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (z : Fin d → ℤ) :
    volume (gridHalfOpenCube δ z) = ENNReal.ofReal (δ ^ d) := by
  rw [gridHalfOpenCube_eq_preimage,
    (PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  have hterm : ∀ i : Fin d,
      volume (Set.Ico (δ * (z i : ℝ) - δ / 2) (δ * (z i : ℝ) + δ / 2)) = ENNReal.ofReal δ :=
    fun i ↦ by rw [Real.volume_Ico]; congr 1; ring
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hδ]

/-- Pairwise disjointness of distinct `gridHalfOpenCube δ z`. -/
theorem disjoint_gridHalfOpenCube {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {z₁ z₂ : Fin d → ℤ}
    (hne : z₁ ≠ z₂) : Disjoint (gridHalfOpenCube δ z₁) (gridHalfOpenCube δ z₂) := by
  rw [Set.disjoint_left]; intro x hx1 hx2; refine hne (funext fun i ↦ ?_)
  obtain ⟨h1a, h1b⟩ := hx1 i; obtain ⟨h2a, h2b⟩ := hx2 i
  have hz1 : z₁ i - z₂ i < 1 := by
    exact_mod_cast lt_of_mul_lt_mul_left (by linarith : δ * ((z₁ i : ℝ) - (z₂ i : ℝ)) < δ * 1) hδ.le
  have hz2 : z₂ i - z₁ i < 1 := by
    exact_mod_cast lt_of_mul_lt_mul_left (by linarith : δ * ((z₂ i : ℝ) - (z₁ i : ℝ)) < δ * 1) hδ.le
  omega

/-- Only finitely many `gridClosedCube δ z` meet `Metric.closedBall 0 1` when `0 < δ`. -/
theorem finite_gridClosedCube_inter_closedBall {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    {z : Fin d → ℤ | (gridClosedCube δ z ∩ Metric.closedBall 0 1).Nonempty}.Finite := by
  refine (Finset.finite_toSet (intBox d ⌊(1 + δ / 2) / δ⌋₊)).subset ?_
  rintro z ⟨y, hyQ, hyB⟩; refine Finset.mem_coe.mpr (mem_intBox_of_abs_le fun i ↦ ?_)
  have hyi : |y i| ≤ 1 := by
    calc |y i| = ‖y i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖y‖ := PiLp.norm_apply_le y i
      _ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hyB
  have hqi : |y i - δ * (z i : ℝ)| ≤ δ / 2 := mem_gridClosedCube.mp hyQ i
  have htri := abs_sub_le (δ * (z i : ℝ)) (y i) 0
  rw [sub_zero, sub_zero, abs_sub_comm, abs_mul, abs_of_pos hδ] at htri
  exact (le_div_iff₀ hδ).mpr (by linarith)

private theorem dist_ge_of_mem_shrunkGridCube {d : ℕ} {δ σ : ℝ} (hδ : 0 < δ)
    {z₁ z₂ : Fin d → ℤ} (hne : z₁ ≠ z₂) {x y : EucSpace d}
    (hx : x ∈ (δ • intVec z₁) +ᵥ MeasureTheory.closedCube d ((1 - σ) * δ / 2))
    (hy : y ∈ (δ • intVec z₂) +ᵥ MeasureTheory.closedCube d ((1 - σ) * δ / 2)) :
    σ * δ ≤ dist x y := by
  obtain ⟨i, hzi⟩ := Function.ne_iff.mp hne; obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
  have h1 : 1 ≤ |(z₁ i : ℝ) - (z₂ i : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hzi)
  have hdiff : δ ≤ |δ * (z₁ i : ℝ) - δ * (z₂ i : ℝ)| := by
    calc δ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * |(z₁ i : ℝ) - (z₂ i : ℝ)| := mul_le_mul_of_nonneg_left h1 hδ.le
      _ = |δ * (z₁ i : ℝ) - δ * (z₂ i : ℝ)| := by rw [← mul_sub, abs_mul, abs_of_pos hδ]
  have hui : |u i| ≤ (1 - σ) * δ / 2 := (MeasureTheory.mem_closedCube_iff_abs.mp hu) i
  have hvi : |v i| ≤ (1 - σ) * δ / 2 := (MeasureTheory.mem_closedCube_iff_abs.mp hv) i
  have heq : δ * (z₁ i : ℝ) - δ * (z₂ i : ℝ) =
      ((δ • intVec z₁ +ᵥ u) - (δ • intVec z₂ +ᵥ v)) i - u i + v i := by
    simp only [intVec, vadd_eq_add]
    change _ = (δ * (z₁ i : ℝ) + u i) - (δ * (z₂ i : ℝ) + v i) - u i + v i; ring
  have htri1 := abs_add_le (((δ • intVec z₁ +ᵥ u) - (δ • intVec z₂ +ᵥ v)) i - u i) (v i)
  have htri2 := abs_sub_le (((δ • intVec z₁ +ᵥ u) - (δ • intVec z₂ +ᵥ v)) i) 0 (u i)
  rw [sub_zero, zero_sub, abs_neg] at htri2; rw [heq] at hdiff
  have hcoord : σ * δ ≤ |((δ • intVec z₁ +ᵥ u) - (δ • intVec z₂ +ᵥ v)) i| := by linarith
  rw [dist_eq_norm]; exact hcoord.trans ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le _ i)

/-- Scaled asymptotic ball covering number for concentric cubes `MeasureTheory.closedCube d a`. -/
theorem tendsto_ballCoveringNumber_closedCube_scaled {d : ℕ} {a κ : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) :
    Tendsto
      (fun r : ℝ ↦
        (EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d a) (κ * r) : ℝ) * r ^ d)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((((2 * a) ^ d / κ ^ d) /
        volume.real (Metric.closedBall (0 : EucSpace d) 1)) *
        EuclideanSpace.ballCoveringDensity d)) := by
  have hscaled : Tendsto (fun r : ℝ ↦ κ * r) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun r : ℝ ↦ κ * r) := continuous_const.mul continuous_id
      have ht : Tendsto (fun r : ℝ ↦ κ * r) (nhds (0 : ℝ)) (nhds (κ * (0 : ℝ))) :=
        hcont.continuousAt.tendsto
      rw [mul_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); exact mul_pos hκ hr
  have hcomp :=
    ((EuclideanSpace.tendsto_ballCoveringNumber_closedCube d ha).comp hscaled).mul_const (κ ^ d)⁻¹
  have hrew : ((((2 * a) ^ d / volume.real (Metric.closedBall (0 : EucSpace d) 1)) *
      EuclideanSpace.ballCoveringDensity d) * (κ ^ d)⁻¹) =
      (((2 * a) ^ d / κ ^ d) / volume.real (Metric.closedBall (0 : EucSpace d) 1)) *
        EuclideanSpace.ballCoveringDensity d := by ring
  rw [hrew] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_apply, mul_pow]; field_simp [(pow_pos hκ d).ne']

/-- Upper covering-number transfer onto a stereographic hemisphere via grid cubes. -/
theorem hemisphere_cover_upper_bound {d : ℕ} (z : SpherePt d)
    {τ δ r : ℝ} (hτ0 : 0 < τ) (hτ3 : 3 * τ < 1) (hδ : 0 < δ)
    (hη_le : 2 * (Real.sqrt d * δ) ≤ τ)
    (hr0 : 0 < r) (hr_pi : r ≤ Real.pi) (hr_η : 2 * r ≤ Real.sqrt d * δ)
    (hsin : (1 - τ) * (r / 2) ≤ Real.sin (r / 2))
    (S : Finset (Fin d → ℤ)) (y₀ : (Fin d → ℤ) → EucSpace d)
    (hy₀_mem : ∀ p ∈ S, y₀ p ∈ gridClosedCube δ p ∩ Metric.closedBall 0 1)
    (hcov_ball : Metric.closedBall (0 : EucSpace d) 1 ⊆ ⋃ p ∈ S, gridClosedCube δ p) :
    ∃ P : Finset (SpherePt d),
      P.card ≤ ∑ p ∈ S, EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2))
        (((1 - τ) * (1 - 6 * (Real.sqrt d * δ)) / stereoWeight (y₀ p)) * r) ∧
      @TauCeti.equatorialStereoInv (EucSpace (d + 1)) _ _ d ⟨finrank_euclideanSpace_fin⟩
        z '' Metric.closedBall 0 1 ⊆
        ⋃ c ∈ P, {x : SpherePt d | TauCeti.sphereDist c x ≤ r} := by
  classical
  have _ : Fact (Module.finrank ℝ (EucSpace (d + 1)) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  let η := Real.sqrt d * δ; have h6η : 6 * η < 1 := by linarith
  let ρ : (Fin d → ℤ) → ℝ := fun p ↦ ((1 - τ) * (1 - 6 * η) / stereoWeight (y₀ p)) * r
  have hρ_pos : ∀ p ∈ S, 0 < ρ p := fun p _ ↦
    mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (stereoWeight_pos _)) hr0
  have hex : ∀ p : S, ∃ C : Finset (EucSpace d),
      C.card = EuclideanSpace.ballCoveringNumber (gridClosedCube δ p.1) (ρ p.1) ∧
      gridClosedCube δ p.1 ⊆ ⋃ c ∈ C, Metric.closedBall c (ρ p.1) :=
    fun p ↦ EuclideanSpace.exists_finset_card_eq_ballCoveringNumber
      ((MeasureTheory.isBounded_closedCube d (δ / 2)).vadd _) (hρ_pos p.1 p.2)
  choose C hCcard hCcov using hex
  let φ := TauCeti.equatorialStereoInv d z
  let P : Finset (SpherePt d) := S.attach.biUnion fun p ↦ (C p).image φ
  refine ⟨P, ?_, ?_⟩
  · calc P.card ≤ ∑ p ∈ S.attach, ((C p).image φ).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ S.attach, (C p).card := Finset.sum_le_sum fun p _ ↦ Finset.card_image_le
      _ = ∑ p ∈ S.attach, EuclideanSpace.ballCoveringNumber (gridClosedCube δ p.1) (ρ p.1) :=
        Finset.sum_congr rfl fun p _ ↦ hCcard p
      _ = ∑ p ∈ S.attach,
          EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2)) (ρ p.1) :=
        Finset.sum_congr rfl fun p _ ↦ EuclideanSpace.ballCoveringNumber_vadd _ _ _
      _ = ∑ p ∈ S,
          EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2)) (ρ p) :=
        Finset.sum_attach S fun p ↦
          EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d (δ / 2)) (ρ p)
  · rintro _ ⟨y, hyB, rfl⟩
    obtain ⟨p, hpS, hyp⟩ := mem_iUnion₂.mp (hcov_ball hyB)
    obtain ⟨c, hcC, hcy⟩ := mem_iUnion₂.mp (hCcov ⟨p, hpS⟩ hyp)
    refine mem_iUnion₂.mpr ⟨φ c, Finset.mem_biUnion.mpr
      ⟨⟨p, hpS⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem φ hcC⟩, ?_⟩
    have hy₀B : ‖y₀ p‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hy₀_mem p hpS).2
    have hρ_le_r : ρ p ≤ r := by
      have hfac1 : (1 - τ) * (1 - 6 * η) ≤ 1 := by nlinarith [show 0 ≤ η from by positivity]
      have hfac2 : (1 - τ) * (1 - 6 * η) / stereoWeight (y₀ p) ≤ 1 :=
        (div_le_one (stereoWeight_pos _)).mpr
          (hfac1.trans (one_le_stereoWeight_of_norm_le_one hy₀B))
      nlinarith
    have hy_dist : ‖y - y₀ p‖ ≤ 2 * η :=
      (norm_sub_le_of_mem_gridClosedCube hδ.le hyp (hy₀_mem p hpS).1).trans
        (by linarith [show 0 ≤ η from by positivity])
    have hcy_norm : ‖c - y‖ ≤ ρ p := by
      rw [← norm_neg (c - y), neg_sub]; simpa [Metric.mem_closedBall, dist_eq_norm] using hcy
    have hc_dist : ‖c - y₀ p‖ ≤ 2 * η := by
      calc ‖c - y₀ p‖ = ‖(c - y) + (y - y₀ p)‖ := by abel_nf
        _ ≤ ‖c - y‖ + ‖y - y₀ p‖ := norm_add_le _ _
        _ ≤ ρ p + η := add_le_add hcy_norm (norm_sub_le_of_mem_gridClosedCube hδ.le hyp
          (hy₀_mem p hpS).1)
        _ ≤ r + η := add_le_add hρ_le_r le_rfl
        _ ≤ 2 * η := by linarith
    obtain ⟨hsqrt_lo, _⟩ := sqrt_mul_one_add_norm_sq_bounds hy₀B hc_dist hy_dist
      (by positivity) (by linarith)
    have hsin_le : Real.sin (TauCeti.sphereDist (φ c) (φ y) / 2) ≤ Real.sin (r / 2) := by
      rw [sin_sphereDist_half_equatorialStereoInv]
      have hden_pos : 0 < (1 - 6 * η) * (1 + ‖y₀ p‖ ^ 2) := by positivity
      calc ‖c - y‖ / Real.sqrt ((1 + ‖c‖ ^ 2) * (1 + ‖y‖ ^ 2))
          ≤ ρ p / ((1 - 6 * η) * (1 + ‖y₀ p‖ ^ 2)) :=
            div_le_div₀ (hρ_pos p hpS).le hcy_norm hden_pos (by linarith)
        _ = (1 - τ) * (r / 2) := by
            simp only [ρ, stereoWeight]
            have hne1 : 1 - 6 * η ≠ 0 := by linarith
            have hne2 : 1 + ‖y₀ p‖ ^ 2 ≠ 0 := by positivity
            field_simp [hne1, hne2]
        _ ≤ Real.sin (r / 2) := hsin
    change TauCeti.sphereDist (φ c) (φ y) ≤ r; by_contra! hgt
    have hsin_lt : Real.sin (r / 2) < Real.sin (TauCeti.sphereDist (φ c) (φ y) / 2) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [TauCeti.sphereDist_nonneg (φ c) (φ y), Real.pi_pos],
         by linarith [TauCeti.sphereDist_le_pi (φ c) (φ y)]⟩ (by linarith)
    linarith

/-- Lower covering-number bound on a stereographic hemisphere via shrunk grid cubes. -/
theorem hemisphere_cover_lower_bound {d : ℕ} (z : SpherePt d)
    {σ δ r : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 1 / 2) (hδ : 0 < δ)
    (_hη_lt : Real.sqrt d * δ < σ) (h6η : 6 * (Real.sqrt d * δ) < 1)
    (hr0 : 0 < r) (_hrσ : r < σ / 4) (hrδ : r < σ * δ / 4) (hrη : r ≤ Real.sqrt d * δ)
    (S : Finset (Fin d → ℤ))
    (hS : ∀ p ∈ S, gridClosedCube δ p ⊆ Metric.ball 0 (1 - σ))
    {C : Finset (SpherePt d)}
    (hC : ∀ x : SpherePt d, ∃ c ∈ C, TauCeti.sphereDist c x ≤ r) :
    ∑ p ∈ S, EuclideanSpace.ballCoveringNumber
        (MeasureTheory.closedCube d ((1 - σ) * δ / 2))
        (((1 + 6 * (Real.sqrt d * δ)) / stereoWeight (δ • intVec p)) * r) ≤
      (C.filter fun x : SpherePt d ↦
        ⟪(x : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫ < 0).card := by
  classical
  have _ : Fact (Module.finrank ℝ (EucSpace (d + 1)) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  let η := Real.sqrt d * δ; let φ := TauCeti.equatorialStereoInv d z
  let C_hem : Finset (SpherePt d) :=
    C.filter fun x : SpherePt d ↦ ⟪(x : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫ < 0
  let E_hem : Finset (EucSpace d) := C_hem.image (TauCeti.equatorialStereo d z)
  let Q' : (Fin d → ℤ) → Set (EucSpace d) :=
    fun p ↦ (δ • intVec p) +ᵥ MeasureTheory.closedCube d ((1 - σ) * δ / 2)
  let ρ : (Fin d → ℤ) → ℝ := fun p ↦ ((1 + 6 * η) / stereoWeight (δ • intVec p)) * r
  let Ez : (Fin d → ℤ) → Finset (EucSpace d) :=
    fun p ↦ E_hem.filter fun u ↦ (Metric.closedBall u (ρ p) ∩ Q' p).Nonempty
  have hQ'_sub : ∀ p ∈ S, Q' p ⊆ gridClosedCube δ p := fun p _ y ⟨v, hv, hy⟩ ↦
    hy ▸ ⟨v, MeasureTheory.mem_closedCube_iff_abs.mpr fun i ↦ by
      have := (MeasureTheory.mem_closedCube_iff_abs.mp hv) i; nlinarith, rfl⟩
  have hρ_bound : ∀ p ∈ S, ρ p < σ * δ / 2 := fun p hp ↦ by
    have hyp_ball : δ • intVec p ∈ Metric.ball (0 : EucSpace d) (1 - σ) :=
      hS p hp ⟨0, MeasureTheory.zero_mem_closedCube (by linarith), by simp [vadd_eq_add]⟩
    have hyp_le : ‖δ • intVec p‖ ≤ 1 := by
      have h1 : ‖δ • intVec p‖ < 1 - σ := by
        simpa [Metric.mem_ball, dist_zero_right] using hyp_ball
      linarith
    have hdiv : (1 + 6 * η) / stereoWeight (δ • intVec p) ≤ 1 + 6 * η :=
      div_le_self (by positivity) (one_le_stereoWeight_of_norm_le_one hyp_le)
    calc ρ p = ((1 + 6 * η) / stereoWeight (δ • intVec p)) * r := rfl
      _ ≤ (1 + 6 * η) * r := mul_le_mul_of_nonneg_right hdiv hr0.le
      _ < 2 * r := mul_lt_mul_of_pos_right (by linarith) hr0
      _ < σ * δ / 2 := by linarith
  have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint Ez := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    obtain ⟨_, y₁, hy₁B, hy₁Q⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, y₂, hy₂B, hy₂Q⟩ := Finset.mem_filter.mp hu₂
    have hsep := dist_ge_of_mem_shrunkGridCube hδ hne hy₁Q hy₂Q
    have hd12 : dist y₁ y₂ ≤ ρ p₁ + ρ p₂ := by
      calc dist y₁ y₂ ≤ dist y₁ u + dist u y₂ := dist_triangle y₁ u y₂
        _ = dist y₁ u + dist y₂ u := by rw [dist_comm u y₂]
        _ ≤ ρ p₁ + ρ p₂ := add_le_add (Metric.mem_closedBall.mp hy₁B)
          (Metric.mem_closedBall.mp hy₂B)
    linarith [hρ_bound p₁ hp₁, hρ_bound p₂ hp₂]
  have hEz_ge : ∀ p ∈ S,
      EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d ((1 - σ) * δ / 2)) (ρ p) ≤
        (Ez p).card := by
    intro p hpS; rw [← EuclideanSpace.ballCoveringNumber_vadd (δ • intVec p)]
    refine EuclideanSpace.ballCoveringNumber_le_card fun y hy ↦ ?_
    have hyB : y ∈ Metric.ball (0 : EucSpace d) (1 - σ) := hS p hpS (hQ'_sub p hpS hy)
    have hy_norm : ‖y‖ < 1 - σ := by simpa [Metric.mem_ball, dist_zero_right] using hyB
    have hpole : ⟪(φ y : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫ < -(σ / 2) := by
      rw [TauCeti.inner_equatorialStereoInv_pole]
      have hnum : ‖y‖ ^ 2 - 1 < -σ := by nlinarith [norm_nonneg y]
      have hden_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
      have hden_le : 1 + ‖y‖ ^ 2 < 2 := by nlinarith [norm_nonneg y]
      have hpos : σ / 2 < (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) := by
        rw [div_lt_div_iff₀ zero_lt_two hden_pos]; nlinarith
      linarith [show (‖y‖ ^ 2 - 1) / (1 + ‖y‖ ^ 2) = -((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)) by ring]
    obtain ⟨c, hcC, hcy⟩ := hC (φ y)
    have hinner_diff : |⟪(c : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫ -
        ⟪(φ y : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫| ≤ r := by
      calc |⟪(c : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫ -
            ⟪(φ y : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫|
          = |⟪(c : EucSpace (d + 1)) - (φ y : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫| := by
            rw [inner_sub_left]
        _ ≤ ‖(c : EucSpace (d + 1)) - (φ y : EucSpace (d + 1))‖ *
            ‖(z : EucSpace (d + 1))‖ := abs_real_inner_le_norm _ _
        _ = ‖(c : EucSpace (d + 1)) - (φ y : EucSpace (d + 1))‖ := by
            rw [norm_coe_spherePt, mul_one]
        _ ≤ TauCeti.sphereDist c (φ y) := TauCeti.norm_sub_le_sphereDist c (φ y)
        _ ≤ r := hcy
    have hc_neg : ⟪(c : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫ < 0 := by
      linarith [(abs_le.mp hinner_diff).2]
    have hc_hem : c ∈ C_hem := Finset.mem_filter.mpr ⟨hcC, hc_neg⟩
    have hc_ne : c ≠ z := fun heq ↦ by
      subst heq; rw [inner_coe_spherePt_self] at hc_neg; linarith
    let u := TauCeti.equatorialStereo d z c
    have huE : u ∈ E_hem := Finset.mem_image_of_mem _ hc_hem
    have hφu : φ u = c := TauCeti.equatorialStereoInv_equatorialStereo d hc_ne
    have hu_norm : ‖u‖ < 1 := by
      have hpole_u : ⟪(φ u : EucSpace (d + 1)), (z : EucSpace (d + 1))⟫ =
          (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2) := TauCeti.inner_equatorialStereoInv_pole d z u
      rw [hφu] at hpole_u
      have hdiv : (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2) < 0 := hpole_u ▸ hc_neg
      have hsq : ‖u‖ ^ 2 - 1 < 0 := by
        rcases div_neg_iff.mp hdiv with ⟨_, _⟩ | ⟨hnum, _⟩
        · linarith [sq_nonneg ‖u‖]
        · exact hnum
      nlinarith [norm_nonneg u]
    have hsin_le : Real.sin (TauCeti.sphereDist (φ u) (φ y) / 2) ≤ r / 2 := by
      have hs1 := Real.sin_le (x := TauCeti.sphereDist (φ u) (φ y) / 2)
        (by linarith [TauCeti.sphereDist_nonneg (φ u) (φ y)])
      have hs2 : TauCeti.sphereDist (φ u) (φ y) ≤ r := hφu.symm ▸ hcy
      linarith
    have huy_glob : ‖u - y‖ ≤ r := by
      have hsqrt_le : Real.sqrt ((1 + ‖u‖ ^ 2) * (1 + ‖y‖ ^ 2)) ≤ 2 := by
        rw [← Real.sqrt_sq zero_le_two]; refine Real.sqrt_le_sqrt ?_
        have h1 : 1 + ‖u‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg u]
        have h2 : 1 + ‖y‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg y]
        nlinarith
      rw [norm_sub_equatorialStereoInv_eq z u y]
      have := mul_le_mul hsqrt_le hsin_le (TauCeti.sin_sphereDist_half_nonneg _ _) zero_le_two
      linarith
    let y₀ := δ • intVec p
    have hy₀_mem : y₀ ∈ gridClosedCube δ p :=
      ⟨0, MeasureTheory.zero_mem_closedCube (by linarith), by simp [y₀, vadd_eq_add]⟩
    have hy₀_norm : ‖y₀‖ ≤ 1 := by
      have h1 : ‖y₀‖ < 1 - σ := by
        simpa [Metric.mem_ball, dist_zero_right] using hS p hpS hy₀_mem
      linarith
    have hy_dist : ‖y - y₀‖ ≤ 2 * η :=
      (norm_sub_le_of_mem_gridClosedCube hδ.le (hQ'_sub p hpS hy) hy₀_mem).trans
        (by linarith [show 0 ≤ η from by positivity])
    have hu_dist : ‖u - y₀‖ ≤ 2 * η := by
      calc ‖u - y₀‖ = ‖(u - y) + (y - y₀)‖ := by abel_nf
        _ ≤ ‖u - y‖ + ‖y - y₀‖ := norm_add_le _ _
        _ ≤ r + η := add_le_add huy_glob (norm_sub_le_of_mem_gridClosedCube hδ.le
          (hQ'_sub p hpS hy) hy₀_mem)
        _ ≤ 2 * η := by linarith
    obtain ⟨_, hsqrt_hi⟩ := sqrt_mul_one_add_norm_sq_bounds hy₀_norm hu_dist hy_dist
      (by positivity) (by linarith)
    have huy_loc : ‖u - y‖ ≤ ρ p := by
      rw [norm_sub_equatorialStereoInv_eq z u y]
      calc Real.sqrt ((1 + ‖u‖ ^ 2) * (1 + ‖y‖ ^ 2)) *
            Real.sin (TauCeti.sphereDist (φ u) (φ y) / 2)
          ≤ ((1 + 3 * (2 * η)) * (1 + ‖y₀‖ ^ 2)) * (r / 2) :=
            mul_le_mul hsqrt_hi hsin_le (TauCeti.sin_sphereDist_half_nonneg _ _) (by positivity)
        _ = ρ p := by
            simp only [ρ, stereoWeight, y₀]
            have hne : 1 + ‖δ • intVec p‖ ^ 2 ≠ 0 := by positivity
            field_simp [hne]; ring
    have hyu_mem : y ∈ Metric.closedBall u (ρ p) := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg (y - u), neg_sub]; exact huy_loc
    exact mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨huE, y, hyu_mem, hy⟩, hyu_mem⟩
  calc ∑ p ∈ S, EuclideanSpace.ballCoveringNumber (MeasureTheory.closedCube d ((1 - σ) * δ / 2))
        (ρ p)
      ≤ ∑ p ∈ S, (Ez p).card := Finset.sum_le_sum hEz_ge
    _ = (S.biUnion Ez).card := (Finset.card_biUnion hdisj).symm
    _ ≤ E_hem.card := Finset.card_le_card
        (Finset.biUnion_subset.mpr fun p _ ↦ Finset.filter_subset _ E_hem)
    _ ≤ C_hem.card := Finset.card_image_le

end Papers.arxiv_2606_25854
