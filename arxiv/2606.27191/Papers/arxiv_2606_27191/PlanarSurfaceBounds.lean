module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.PlanarSurfaceCoords

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Spherical Surface-Area Bounds, Dyadic Frame Integrals, and Cylinder Coverings

Spherical surface-area estimates on $S^2_{+,\epsilon}$ and Euclidean-cylinder parabolic-ball
coverings for the planar theorem in $n = 2$, $m = 2$ under standard Lean axioms:
1. Evaluation of `frameV1` and `frameV2` along `meridianCircle`, single-slab surface-area bound
   for `frameV2`, and unified joint two-slab surface-area bound for `(frameV1, frameV2)`.
2. Integrated single-slab and joint two-slab dyadic inverse-max bounds over $S^2_{+,\epsilon}$.
3. Parabolic-ball covering bound for Euclidean cylinders under `parabolicGrowth α μ ≤ 1`.

## Main declarations

- `Papers.arxiv_2606_27191.frameV1_meridianCircle`,
  `Papers.arxiv_2606_27191.frameV2_meridianCircle`,
  `Papers.arxiv_2606_27191.planarSphereCollar_abs_inner_frameV2_le`,
  `Papers.arxiv_2606_27191.planarSphereCollar_abs_inner_frameV1_frameV2_le`,
  `Papers.arxiv_2606_27191.integral_planarSphereCollar_inv_max_frameV2_le`,
  `Papers.arxiv_2606_27191.integral_planarSphereCollar_inv_max_frameV1_frameV2_le`: spherical
  slab measure bounds and dyadic inverse-max integrals over $S^2_{+,\epsilon}$.
- `Papers.arxiv_2606_27191.measure_cylinder_le_of_parabolicGrowth`: parabolic-ball covering
  measure bound for Euclidean cylinders.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`): Section 6 (`lines 679–699`,
  `lines 714–718`, `lines 768–787`, `\eqref{pause}`, `\eqref{pause2}`, `\eqref{pause3}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)
private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Sph3 := sphere (0 : Euc3) 1
private abbrev Sph2 := sphere (0 : Euc2) 1
local notation "σ[" d "]" =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

private lemma le_of_sq_le_sq_psb {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)

private lemma lintegral_sum_range_psb {α : Type*} [MeasurableSpace α] (μ : Measure α) (N : ℕ)
    {g : ℕ → α → ℝ≥0∞} (hg : ∀ j, Measurable (g j)) :
    ∫⁻ x, (∑ j ∈ Finset.range N, g j x) ∂μ = ∑ j ∈ Finset.range N, ∫⁻ x, g j x ∂μ := by
  induction N with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ, add_comm _ (g m _)]
    rw [lintegral_add_left (hg m), ih, add_comm]

private lemma measurable_abs_inner_frame (z : Euc3) {F : Euc3 → Euc3} (hF : Measurable F) :
    Measurable fun v : Sph3 ↦ |⟪z, F v.1⟫_ℝ| := by
  have heq : (fun v : Sph3 ↦ ⟪z, F v.1⟫_ℝ) =
      fun v : Sph3 ↦ ⟪spatialPart z, spatialPart (F v.1)⟫_ℝ +
        timePart z * timePart (F v.1) := funext fun v ↦ inner_eq_spatial_add_time _ _
  have hsp : Measurable fun v : Sph3 ↦ ⟪z, F v.1⟫_ℝ := by
    rw [heq]
    have hFv : Measurable fun v : Sph3 ↦ F v.1 := hF.comp continuous_subtype_val.measurable
    exact (((continuous_const.inner (spatialPart (n := 2)).continuous).measurable).comp hFv).add
      (measurable_const.mul ((timePart (n := 2)).continuous.measurable.comp hFv))
  exact continuous_abs.measurable.comp hsp

/-! ### 1. Spherical Surface-Area Bounds on $S^2_{+,\epsilon}$ -/

section SphericalSurfaceBounds

private def swap2D : Euc2 ≃ₗᵢ[ℝ] Euc2 where
  toFun u := WithLp.toLp 2 ![u.ofLp 1, u.ofLp 0]
  invFun u := WithLp.toLp 2 ![u.ofLp 1, u.ofLp 0]
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv u := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c u := by ext i; fin_cases i <;> simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg u), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, add_comm]

private def swapSphere2 (u : Sph2) : Sph2 :=
  ⟨swap2D u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩

private def negSphere2 (w : Sph2) : Sph2 :=
  ⟨-w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩

/-- Evaluation of `frameV1` along the meridian circle `meridianCircle w u` ($u_0 > 0$). -/
theorem frameV1_meridianCircle (w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} (hu : 0 < u.1.ofLp 0) :
    frameV1 (meridianCircle w u).1 = mkSpaceTime (perp2D w.1) 0 := by
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  rw [frameV1_def, spatialPart_meridianCircle, norm_smul, hw, mul_one,
    Real.norm_of_nonneg hu.le, map_smul, smul_smul, inv_mul_cancel₀ hu.ne', one_smul]

/-- Evaluation of `frameV2` along the meridian circle `meridianCircle w u` ($u_0 > 0$). -/
theorem frameV2_meridianCircle (w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} (hu : 0 < u.1.ofLp 0) :
    frameV2 (meridianCircle w u).1 = mkSpaceTime (-u.1.ofLp 1 • w.1) (u.1.ofLp 0) := by
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  rw [frameV2_def, spatialPart_meridianCircle, timePart_meridianCircle, norm_smul, hw, mul_one,
    Real.norm_of_nonneg hu.le, smul_smul]
  congr 2; rw [neg_mul, mul_assoc, inv_mul_cancel₀ hu.ne', mul_one]

private lemma frameV2_meridianCircle_eq_swap (w : Sph2) {u : Sph2} (hu : 0 < u.1.ofLp 0) :
    frameV2 (meridianCircle w u).1 = (meridianCircle (negSphere2 w) (swapSphere2 u)).1 := by
  rw [frameV2_meridianCircle w hu, coe_meridianCircle]
  have h0 : (swapSphere2 u).1.ofLp 0 = u.1.ofLp 1 := rfl
  have h1 : (swapSphere2 u).1.ofLp 1 = u.1.ofLp 0 := rfl
  rw [h0, h1]; dsimp [negSphere2]; rw [smul_neg, neg_smul]

private lemma measurableSet_posFirst_sphere2 :
    MeasurableSet {u : Sph2 | 0 < u.1.ofLp 0} :=
  (isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
    continuous_subtype_val)).measurableSet

/-- Single-slab spherical surface-area bound for `frameV2` on $S^2_{+,\epsilon}$. -/
theorem planarSphereCollar_abs_inner_frameV2_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r →
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        {v ∈ planarSphereCollar ε | |⟪z, frameV2 v.1⟫_ℝ| ≤ r} ≤
          ENNReal.ofReal C * ENNReal.ofReal r * (ENNReal.ofReal ‖z‖)⁻¹ := by
  obtain ⟨C₀, hC₀, hbound⟩ := sphere_abs_inner_le_le (E := Euc3) (by simp)
  refine ⟨ε⁻¹ * C₀, mul_pos (inv_pos.mpr hε) hC₀, fun z r hr ↦ ?_⟩
  let B : Set Sph3 := {v ∈ planarSphereCollar ε | |⟪z, frameV2 v.1⟫_ℝ| ≤ r}
  let B' : Set Sph3 := {v' : Sph3 | |⟪z, v'.1⟫_ℝ| ≤ r}
  have hm2 : Measurable fun v : Sph3 ↦ |⟪z, frameV2 v.1⟫_ℝ| :=
    measurable_abs_inner_frame z measurable_frameV2
  have hB : MeasurableSet B :=
    (measurableSet_planarSphereCollar ε).inter (measurableSet_Iic.preimage hm2)
  have hB' : MeasurableSet B' :=
    (isClosed_le ((continuous_const.inner continuous_subtype_val).abs)
      continuous_const).measurableSet
  have hswap_mp : (σ[2]).map swapSphere2 = σ[2] := swap2D.map_uniformSphereMeasure
  have hneg_mp : (σ[2]).map negSphere2 = σ[2] :=
    (LinearIsometryEquiv.neg ℝ : Euc2 ≃ₗᵢ[ℝ] Euc2).map_uniformSphereMeasure
  have hswap_meas : Measurable swapSphere2 :=
    ((swap2D.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hneg_meas : Measurable negSphere2 := (continuous_subtype_val.neg.subtype_mk _).measurable
  let U : Sph2 → Set Sph2 := fun w ↦ {u | 0 < u.1.ofLp 0 ∧ meridianCircle w u ∈ B}
  let U' : Sph2 → Set Sph2 := fun w' ↦ {u' | 0 < u'.1.ofLp 0 ∧ meridianCircle w' u' ∈ B'}
  have hU'_meas : ∀ w', MeasurableSet (U' w') := fun w' ↦
    measurableSet_posFirst_sphere2.inter ((continuous_meridianCircle w').measurable hB')
  have hstep_inner : ∀ w : Sph2,
      (∫⁻ u in U w, ENNReal.ofReal (u.1.ofLp 0) ∂σ[2]) ≤
        ENNReal.ofReal ε⁻¹ * ∫⁻ u' in U' (negSphere2 w), ENNReal.ofReal (u'.1.ofLp 0) ∂σ[2] := by
    intro w
    have hsub : U w ⊆ swapSphere2 ⁻¹' U' (negSphere2 w) := by
      rintro u ⟨hu0, huB⟩
      have hu1 : ε < u.1.ofLp 1 := by
        simpa [timePart_meridianCircle] using
          (timePart_and_norm_spatialPart_of_mem_planarSphereCollar huB.1).1
      refine ⟨hε.trans hu1, ?_⟩
      change |⟪z, (meridianCircle (negSphere2 w) (swapSphere2 u)).1⟫_ℝ| ≤ r
      rw [← frameV2_meridianCircle_eq_swap w hu0]; exact huB.2
    have hle_on : ∀ u ∈ U w, ENNReal.ofReal (u.1.ofLp 0) ≤
        ENNReal.ofReal ε⁻¹ * ENNReal.ofReal ((swapSphere2 u).1.ofLp 0) := by
      rintro u ⟨hu0, huB⟩
      have hu1 : ε < u.1.ofLp 1 := by
        simpa [timePart_meridianCircle] using
          (timePart_and_norm_spatialPart_of_mem_planarSphereCollar huB.1).1
      have hu0_le1 : u.1.ofLp 0 ≤ 1 := by
        simpa [Real.norm_of_nonneg hu0.le, mem_sphere_zero_iff_norm.mp u.2] using
          PiLp.norm_apply_le u.1 0
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      change u.1.ofLp 0 ≤ ε⁻¹ * u.1.ofLp 1
      calc u.1.ofLp 0 ≤ 1 := hu0_le1
        _ = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
        _ ≤ ε⁻¹ * u.1.ofLp 1 := mul_le_mul_of_nonneg_left hu1.le (inv_nonneg.mpr hε.le)
    have hU_meas : MeasurableSet (U w) :=
      measurableSet_posFirst_sphere2.inter ((continuous_meridianCircle w).measurable hB)
    have hm_proj0 : Measurable fun u' : Sph2 ↦ ENNReal.ofReal (u'.1.ofLp 0) :=
      ENNReal.measurable_ofReal.comp
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).measurable
    calc ∫⁻ u in U w, ENNReal.ofReal (u.1.ofLp 0) ∂σ[2]
        ≤ ∫⁻ u in U w, ENNReal.ofReal ε⁻¹ * ENNReal.ofReal ((swapSphere2 u).1.ofLp 0) ∂σ[2] :=
          setLIntegral_mono' hU_meas hle_on
      _ ≤ ∫⁻ u in swapSphere2 ⁻¹' U' (negSphere2 w),
            ENNReal.ofReal ε⁻¹ * ENNReal.ofReal ((swapSphere2 u).1.ofLp 0) ∂σ[2] :=
          MeasureTheory.lintegral_mono_set hsub
      _ = ENNReal.ofReal ε⁻¹ * ∫⁻ u in swapSphere2 ⁻¹' U' (negSphere2 w),
            ENNReal.ofReal ((swapSphere2 u).1.ofLp 0) ∂σ[2] :=
          lintegral_const_mul _ (hm_proj0.comp hswap_meas)
      _ = ENNReal.ofReal ε⁻¹ *
            ∫⁻ u' in U' (negSphere2 w), ENNReal.ofReal (u'.1.ofLp 0) ∂((σ[2]).map swapSphere2) :=
          by rw [← setLIntegral_map (hU'_meas _) hm_proj0 hswap_meas]
      _ = ENNReal.ofReal ε⁻¹ * ∫⁻ u' in U' (negSphere2 w), ENNReal.ofReal (u'.1.ofLp 0) ∂σ[2] :=
          by rw [hswap_mp]
  have hm_U' : Measurable fun w' : Sph2 ↦
      ∫⁻ u' in U' w', ENNReal.ofReal (u'.1.ofLp 0) ∂σ[2] := by
    have heq : (fun w' : Sph2 ↦ ∫⁻ u' in U' w', ENNReal.ofReal (u'.1.ofLp 0) ∂σ[2]) =
        fun w' : Sph2 ↦ ∫⁻ u' : Sph2,
          {p : Sph2 × Sph2 | 0 < p.2.1.ofLp 0 ∧ meridianCircle p.1 p.2 ∈ B'}.indicator
            (fun p ↦ ENNReal.ofReal (p.2.1.ofLp 0)) (w', u') ∂σ[2] := by
      ext w'; rw [← lintegral_indicator (hU'_meas w')]
      refine lintegral_congr fun u' ↦ ?_
      by_cases h : 0 < u'.1.ofLp 0 ∧ meridianCircle w' u' ∈ B' <;> simp [U', h]
    rw [heq]
    have hS : MeasurableSet {p : Sph2 × Sph2 | 0 < p.2.1.ofLp 0 ∧ meridianCircle p.1 p.2 ∈ B'} :=
      (measurableSet_posFirst_sphere2.preimage measurable_snd).inter
        ((continuous_meridianCircle_uncurry 2).measurable hB')
    have hm_snd : Measurable fun p : Sph2 × Sph2 ↦ ENNReal.ofReal (p.2.1.ofLp 0) :=
      ENNReal.measurable_ofReal.comp
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
          continuous_subtype_val).measurable.comp measurable_snd)
    exact (Measurable.indicator hm_snd hS).lintegral_prod_right'
  have houter : (∫⁻ w, ∫⁻ u in U w, ENNReal.ofReal (u.1.ofLp 0) ∂σ[2] ∂σ[2]) ≤
      ENNReal.ofReal ε⁻¹ * ∫⁻ w', ∫⁻ u' in U' w', ENNReal.ofReal (u'.1.ofLp 0) ∂σ[2] ∂σ[2] := by
    calc (∫⁻ w, ∫⁻ u in U w, ENNReal.ofReal (u.1.ofLp 0) ∂σ[2] ∂σ[2])
        ≤ ∫⁻ w, ENNReal.ofReal ε⁻¹ *
            ∫⁻ u' in U' (negSphere2 w), ENNReal.ofReal (u'.1.ofLp 0) ∂σ[2] ∂σ[2] :=
          lintegral_mono hstep_inner
      _ = ENNReal.ofReal ε⁻¹ *
            ∫⁻ w, ∫⁻ u' in U' (negSphere2 w), ENNReal.ofReal (u'.1.ofLp 0) ∂σ[2] ∂σ[2] :=
          lintegral_const_mul _ (hm_U'.comp hneg_meas)
      _ = ENNReal.ofReal ε⁻¹ *
            ∫⁻ w', ∫⁻ u' in U' w', ENNReal.ofReal (u'.1.ofLp 0) ∂σ[2] ∂((σ[2]).map negSphere2) :=
          by rw [← lintegral_map hm_U' hneg_meas]
      _ = ENNReal.ofReal ε⁻¹ * ∫⁻ w', ∫⁻ u' in U' w', ENNReal.ofReal (u'.1.ofLp 0) ∂σ[2] ∂σ[2] :=
          by rw [hneg_mp]
  have hB_mer := uniformSphereMeasure_eq_lintegral_meridian (k := 2) (by decide) hB
  have hB'_mer := uniformSphereMeasure_eq_lintegral_meridian (k := 2) (by decide) hB'
  simp only [Nat.add_one_sub_one, pow_one] at hB_mer hB'_mer
  have hB'_bound : σ[3] B' ≤ ENNReal.ofReal C₀ * ENNReal.ofReal r * (ENNReal.ofReal ‖z‖)⁻¹ := by
    convert hbound z r hr using 2; ext v'; simp [B', real_inner_comm]
  calc σ[3] B
      ≤ ENNReal.ofReal (sphericalMeridianConst 2) *
          (ENNReal.ofReal ε⁻¹ *
            ∫⁻ w', ∫⁻ u' in U' w', ENNReal.ofReal (u'.1.ofLp 0) ∂σ[2] ∂σ[2]) := by
        rw [hB_mer]; exact mul_le_mul_right houter _
    _ = ENNReal.ofReal ε⁻¹ * σ[3] B' := by rw [hB'_mer]; ring
    _ ≤ ENNReal.ofReal ε⁻¹ * (ENNReal.ofReal C₀ * ENNReal.ofReal r * (ENNReal.ofReal ‖z‖)⁻¹) :=
        mul_le_mul_right hB'_bound _
    _ = ENNReal.ofReal (ε⁻¹ * C₀) * ENNReal.ofReal r * (ENNReal.ofReal ‖z‖)⁻¹ := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]; ring

/-- Unified joint two-slab spherical surface-area bound on $S^2_{+,\epsilon}$. -/
theorem planarSphereCollar_abs_inner_frameV1_frameV2_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : EuclideanSpace ℝ (Fin 3)), spatialPart z ≠ 0 →
      ∀ (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
          {v ∈ planarSphereCollar ε |
            |⟪z, frameV1 v.1⟫_ℝ| ≤ r₁ ∧ |⟪z, frameV2 v.1⟫_ℝ| ≤ r₂} ≤
          ENNReal.ofReal (C * (r₁ / ‖spatialPart z‖) * (r₂ / ‖z‖)) := by
  obtain ⟨C₀, hC₀, hV2⟩ := planarSphereCollar_abs_inner_frameV2_le hε
  obtain ⟨C₁, hC₁, hS2⟩ :=
    sphere_abs_inner_le_le (E := Euc2) (by rw [finrank_euclideanSpace_fin]; norm_num)
  set κ := sphericalMeridianConst 2
  have hκ : 0 < κ := sphericalMeridianConst_pos (by decide)
  set C : ℝ := max (2 * C₀) (κ * C₁ * (2 * C₁ / √3))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z hz r₁ r₂ hr₁ hr₂ ↦ ?_⟩
  have hsp_pos : 0 < ‖spatialPart z‖ := norm_pos_iff.mpr hz
  have hz_pos : 0 < ‖z‖ := hsp_pos.trans_le (norm_spatialPart_le z)
  let B : Set Sph3 :=
    {v ∈ planarSphereCollar ε | |⟪z, frameV1 v.1⟫_ℝ| ≤ r₁ ∧ |⟪z, frameV2 v.1⟫_ℝ| ≤ r₂}
  by_cases hr_large : ‖z‖ / 2 < r₁
  · have hsub : B ⊆ {v ∈ planarSphereCollar ε | |⟪z, frameV2 v.1⟫_ℝ| ≤ r₂} :=
      fun _ hv ↦ ⟨hv.1, hv.2.2⟩
    refine (measure_mono hsub).trans ((hV2 z r₂ hr₂).trans ?_)
    have hfac : 1 ≤ 2 * (r₁ / ‖spatialPart z‖) := by
      have hsp_le : ‖spatialPart z‖ ≤ 2 * r₁ := (norm_spatialPart_le z).trans (by linarith)
      rw [mul_div_assoc', one_le_div hsp_pos]; exact hsp_le
    rw [← ENNReal.ofReal_inv_of_pos hz_pos, ← ENNReal.ofReal_mul hC₀.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hC0_le : 2 * C₀ ≤ C := le_max_left _ _
    have hr2_nn : 0 ≤ r₂ / ‖z‖ := by positivity
    calc C₀ * r₂ * ‖z‖⁻¹ = C₀ * 1 * (r₂ / ‖z‖) := by ring
      _ ≤ C₀ * (2 * (r₁ / ‖spatialPart z‖)) * (r₂ / ‖z‖) := by gcongr
      _ = (2 * C₀) * (r₁ / ‖spatialPart z‖) * (r₂ / ‖z‖) := by ring
      _ ≤ C * (r₁ / ‖spatialPart z‖) * (r₂ / ‖z‖) := by gcongr
  · push Not at hr_large
    have hm1 := measurable_abs_inner_frame z measurable_frameV1
    have hm2 := measurable_abs_inner_frame z measurable_frameV2
    have hB : MeasurableSet B := (measurableSet_planarSphereCollar ε).inter
      ((measurableSet_Iic.preimage hm1).inter (measurableSet_Iic.preimage hm2))
    have hmer := uniformSphereMeasure_eq_lintegral_meridian (k := 2) (by decide) hB
    simp only [Nat.add_one_sub_one, pow_one] at hmer
    let W : Set Sph2 := {w | |⟪spatialPart z, perp2D w.1⟫_ℝ| ≤ r₁}
    have hW_meas : MeasurableSet W :=
      (isClosed_le ((continuous_const.inner (perp2D.continuous.comp
        continuous_subtype_val)).abs) continuous_const).measurableSet
    have hW_bound : σ[2] W ≤ ENNReal.ofReal (C₁ * (r₁ / ‖spatialPart z‖)) := by
      have hWeq : W = {w : Sph2 | |⟪w.1, perp2D (spatialPart z)⟫_ℝ| ≤ r₁} := by
        ext w; simp only [W, mem_ofPred_eq, inner_perp2D_right, abs_neg, real_inner_comm]
      rw [hWeq]
      have hb := hS2 (perp2D (spatialPart z)) r₁ hr₁
      rw [perp2D.norm_map, ← ENNReal.ofReal_inv_of_pos hsp_pos, ← ENNReal.ofReal_mul hC₁.le,
        ← ENNReal.ofReal_mul (by positivity)] at hb
      simpa [mul_div_assoc', div_eq_mul_inv, mul_assoc] using hb
    let c₂ : ℝ := (2 * C₁ / √3) * (r₂ / ‖z‖)
    have hc₂ : 0 ≤ c₂ := by positivity
    have hinner : ∀ w : Sph2,
        (∫⁻ u in {u : Sph2 | 0 < u.1.ofLp 0 ∧ meridianCircle w u ∈ B},
          ENNReal.ofReal (u.1.ofLp 0) ∂σ[2]) ≤ W.indicator (fun _ ↦ ENNReal.ofReal c₂) w := by
      intro w
      by_cases hw : w ∈ W
      · rw [indicator_of_mem hw]
        let ζ : Euc2 := WithLp.toLp 2 ![timePart z, -⟪spatialPart z, w.1⟫_ℝ]
        have hζ_norm : (√3 / 2) * ‖z‖ ≤ ‖ζ‖ := by
          have hw_norm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
          have hsq : ‖ζ‖ ^ 2 = ‖z‖ ^ 2 - ⟪spatialPart z, perp2D w.1⟫_ℝ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, norm_sq_eq_spatial_add_time,
              ← inner_sq_add_inner_perp2D_sq hw_norm (spatialPart z)]
            simp [ζ, Real.norm_eq_abs, sq_abs]; ring
          have hp_sq : ⟪spatialPart z, perp2D w.1⟫_ℝ ^ 2 ≤ (‖z‖ / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw.trans hr_large) 2
          have h34 : ((√3 / 2) * ‖z‖) ^ 2 ≤ ‖ζ‖ ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; linarith
          exact le_of_sq_le_sq_psb (norm_nonneg _) h34
        have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le (by positivity) hζ_norm
        have hsub_u : {u : Sph2 | 0 < u.1.ofLp 0 ∧ meridianCircle w u ∈ B} ⊆
            {u : Sph2 | |⟪u.1, ζ⟫_ℝ| ≤ r₂} := by
          rintro u ⟨hu0, huB⟩
          have heq : ⟪z, frameV2 (meridianCircle w u).1⟫_ℝ = ⟪u.1, ζ⟫_ℝ := by
            rw [frameV2_meridianCircle w hu0, inner_eq_spatial_add_time, spatialPart_mkSpaceTime,
              timePart_mkSpaceTime, real_inner_smul_right]
            simp [ζ, PiLp.inner_apply, Fin.sum_univ_two, spatialPart_apply, timePart_apply]
            ring
          simpa [← heq] using huB.2.2
        have h1_le : ∫⁻ u in {u : Sph2 | 0 < u.1.ofLp 0 ∧ meridianCircle w u ∈ B},
            ENNReal.ofReal (u.1.ofLp 0) ∂σ[2] ≤
            σ[2] {u : Sph2 | 0 < u.1.ofLp 0 ∧ meridianCircle w u ∈ B} := by
          rw [← setLIntegral_one]
          refine setLIntegral_mono' (measurableSet_posFirst_sphere2.inter
            ((continuous_meridianCircle w).measurable hB)) fun u ⟨hu0, _⟩ ↦
            ENNReal.ofReal_le_one.mpr ?_
          simpa [Real.norm_of_nonneg hu0.le, mem_sphere_zero_iff_norm.mp u.2] using
            PiLp.norm_apply_le u.1 0
        refine h1_le.trans ((measure_mono hsub_u).trans ((hS2 ζ r₂ hr₂).trans ?_))
        rw [← ENNReal.ofReal_inv_of_pos hζ_pos, ← ENNReal.ofReal_mul hC₁.le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv : ‖ζ‖⁻¹ ≤ ((√3 / 2) * ‖z‖)⁻¹ := inv_anti₀ (by positivity) hζ_norm
        calc C₁ * r₂ * ‖ζ‖⁻¹ ≤ C₁ * r₂ * ((√3 / 2) * ‖z‖)⁻¹ := by gcongr
          _ = c₂ := by dsimp [c₂]; ring
      · rw [indicator_of_notMem hw]
        have hemp : {u : Sph2 | 0 < u.1.ofLp 0 ∧ meridianCircle w u ∈ B} = ∅ := by
          ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨hu0, huB⟩; apply hw
          have heq1 : ⟪z, frameV1 (meridianCircle w u).1⟫_ℝ = ⟪spatialPart z, perp2D w.1⟫_ℝ := by
            rw [frameV1_meridianCircle w hu0, inner_eq_spatial_add_time, spatialPart_mkSpaceTime,
              timePart_mkSpaceTime, mul_zero, add_zero]
          simpa [W, ← heq1] using huB.2.1
        rw [hemp, setLIntegral_empty]
    have houter : (∫⁻ w, ∫⁻ u in {u : Sph2 | 0 < u.1.ofLp 0 ∧ meridianCircle w u ∈ B},
        ENNReal.ofReal (u.1.ofLp 0) ∂σ[2] ∂σ[2]) ≤ ENNReal.ofReal c₂ * σ[2] W :=
      (lintegral_mono hinner).trans_eq (lintegral_indicator_const hW_meas _)
    calc σ[3] B
        ≤ ENNReal.ofReal κ * (ENNReal.ofReal c₂ * σ[2] W) := by
          rw [hmer]; exact mul_le_mul_right houter _
      _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal c₂ * ENNReal.ofReal (C₁ * (r₁ / ‖spatialPart z‖))) :=
          mul_le_mul_right (mul_le_mul_right hW_bound _) _
      _ = ENNReal.ofReal ((κ * C₁ * (2 * C₁ / √3)) * (r₁ / ‖spatialPart z‖) * (r₂ / ‖z‖)) := by
          rw [← ENNReal.ofReal_mul hc₂, ← ENNReal.ofReal_mul hκ.le]; congr 1; dsimp [c₂]; ring
      _ ≤ ENNReal.ofReal (C * (r₁ / ‖spatialPart z‖) * (r₂ / ‖z‖)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hC_ge : κ * C₁ * (2 * C₁ / √3) ≤ C := le_max_right _ _
          gcongr

private def dyadShellR (M m : ℕ) : ℝ := (2 : ℝ) ^ (-(M : ℤ) + (m : ℤ))

private lemma dyadShellR_pos (M m : ℕ) : 0 < dyadShellR M m := by dsimp [dyadShellR]; positivity

private lemma exists_dyadic_shell_cover (M : ℕ) {t : ℝ} (ht2 : t ≤ 2) :
    ∃ m ∈ Finset.range (M + 2),
      t ≤ dyadShellR M m ∧ (max ((2 : ℝ) ^ (-(M : ℤ))) t)⁻¹ ≤ 2 * (dyadShellR M m)⁻¹ := by
  by_cases hbase : t ≤ (2 : ℝ) ^ (-(M : ℤ))
  · exact ⟨0, Finset.mem_range.mpr (by omega), by simpa [dyadShellR] using hbase, by
      rw [max_eq_left hbase]; dsimp [dyadShellR]; simp⟩
  · push Not at hbase
    have hind : ∀ K : ℕ, (2 : ℝ) ^ (-(M : ℤ)) < t → t ≤ (2 : ℝ) ^ (-(M : ℤ) + (K : ℤ)) →
        ∃ m ∈ Finset.range (K + 1), m ≥ 1 ∧
          (2 : ℝ) ^ (-(M : ℤ) + ((m - 1 : ℕ) : ℤ)) < t ∧ t ≤ dyadShellR M m := by
      intro K hlo hhi
      induction K with
      | zero => simp only [CharP.cast_eq_zero, add_zero] at hhi; linarith
      | succ k ih =>
        by_cases hle : t ≤ (2 : ℝ) ^ (-(M : ℤ) + (k : ℤ))
        · obtain ⟨m, hm, hm1, h1, h2⟩ := ih hle
          exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)),
            hm1, h1, h2⟩
        · exact ⟨k + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), by omega,
            by simpa using not_le.mp hle, by simpa [dyadShellR] using hhi⟩
    have htop : t ≤ (2 : ℝ) ^ (-(M : ℤ) + ((M + 1 : ℕ) : ℤ)) := by
      have hexp : -(M : ℤ) + ((M + 1 : ℕ) : ℤ) = (1 : ℤ) := by push_cast; ring
      simpa [hexp] using ht2
    obtain ⟨m, hm_range, hm1, hm_lo, hm_hi⟩ := hind (M + 1) hbase htop
    refine ⟨m, hm_range, hm_hi, ?_⟩
    rw [max_eq_right hbase.le]
    have hm_lo' : (dyadShellR M m) / 2 < t := by
      dsimp [dyadShellR]
      rw [div_eq_mul_inv, ← zpow_neg_one (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -(M : ℤ) + (m : ℤ) + -1 = -(M : ℤ) + ((m - 1 : ℕ) : ℤ) := by omega
      rwa [hexp]
    calc t⁻¹ ≤ (dyadShellR M m / 2)⁻¹ :=
          inv_anti₀ (div_pos (dyadShellR_pos M m) two_pos) hm_lo'.le
      _ = 2 * (dyadShellR M m)⁻¹ := by rw [inv_div, div_eq_mul_inv, mul_comm]

/-- Integrated single-slab dyadic bound on $S^2_{+,\epsilon}$ for `frameV2`. -/
theorem integral_planarSphereCollar_inv_max_frameV2_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), 1 ≤ j →
      ∀ (z : EuclideanSpace ℝ (Fin 3)), z ≠ 0 → ‖z‖ ≤ 2 →
        ∫ v in planarSphereCollar ε,
            (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≤
          C * (j : ℝ) * ‖z‖⁻¹ := by
  obtain ⟨C₀, hC₀, hV2⟩ := planarSphereCollar_abs_inner_frameV2_le hε
  refine ⟨8 * C₀, by positivity, fun j hj z hz0 hz2 ↦ ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let f : Sph3 → ℝ := fun v ↦ (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹
  have hm2 := measurable_abs_inner_frame z measurable_frameV2
  have hf_meas : Measurable f := (measurable_const.max hm2).inv
  have hf_nn : 0 ≤ᵐ[(σ[3]).restrict (planarSphereCollar ε)] f :=
    Filter.Eventually.of_forall fun v ↦ inv_nonneg.mpr (le_max_of_le_left (by positivity))
  rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  let S : ℕ → Set Sph3 := fun m ↦
    {v ∈ planarSphereCollar ε | |⟪z, frameV2 v.1⟫_ℝ| ≤ dyadShellR (2 * j) m}
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦
    (measurableSet_planarSphereCollar ε).inter (measurableSet_Iic.preimage hm2)
  have hdom : ∀ v ∈ planarSphereCollar ε, ENNReal.ofReal (f v) ≤
      ∑ m ∈ Finset.range (2 * j + 2),
        (S m).indicator (fun _ ↦ ENNReal.ofReal (2 * (dyadShellR (2 * j) m)⁻¹)) v := by
    intro v hv
    have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hv_sp : spatialPart v.1 ≠ 0 := spatialPart_ne_zero_of_mem_planarSphereCollar hε.le hv
    have hy_le : |⟪z, frameV2 v.1⟫_ℝ| ≤ 2 := by
      have hcs := abs_real_inner_le_norm z (frameV2 v.1)
      rw [norm_frameV2 hv_norm hv_sp, mul_one] at hcs; exact hcs.trans hz2
    obtain ⟨m, hm_range, hm_r, hm_val⟩ := exists_dyadic_shell_cover (2 * j) hy_le
    refine (ENNReal.ofReal_le_ofReal hm_val).trans ?_
    rw [← indicator_of_mem (show v ∈ S m from ⟨hv, hm_r⟩)
      (fun _ ↦ ENNReal.ofReal (2 * (dyadShellR (2 * j) m)⁻¹))]
    exact Finset.single_le_sum
      (f := fun m ↦ (S m).indicator (fun _ ↦ ENNReal.ofReal (2 * (dyadShellR (2 * j) m)⁻¹)) v)
      (fun _ _ ↦ zero_le) hm_range
  have hlint : (∫⁻ v in planarSphereCollar ε, ENNReal.ofReal (f v) ∂σ[3]) ≤
      ∑ _m ∈ Finset.range (2 * j + 2), ENNReal.ofReal (2 * C₀ * ‖z‖⁻¹) := by
    calc (∫⁻ v in planarSphereCollar ε, ENNReal.ofReal (f v) ∂σ[3])
        = ∫⁻ v, (planarSphereCollar ε).indicator (fun x ↦ ENNReal.ofReal (f x)) v ∂σ[3] :=
          (lintegral_indicator (measurableSet_planarSphereCollar ε) _).symm
      _ ≤ ∫⁻ v, ∑ m ∈ Finset.range (2 * j + 2),
            (S m).indicator (fun _ ↦ ENNReal.ofReal (2 * (dyadShellR (2 * j) m)⁻¹)) v ∂σ[3] := by
          refine lintegral_mono fun v ↦ ?_
          by_cases hv : v ∈ planarSphereCollar ε
          · rw [indicator_of_mem hv]; exact hdom v hv
          · rw [indicator_of_notMem hv]; exact zero_le
      _ = ∑ m ∈ Finset.range (2 * j + 2),
            ENNReal.ofReal (2 * (dyadShellR (2 * j) m)⁻¹) * σ[3] (S m) := by
          rw [lintegral_sum_range_psb _ _ fun m ↦ measurable_const.indicator (hS_meas m)]
          exact Finset.sum_congr rfl fun m _ ↦ lintegral_indicator_const (hS_meas m) _
      _ ≤ ∑ _m ∈ Finset.range (2 * j + 2), ENNReal.ofReal (2 * C₀ * ‖z‖⁻¹) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hpos : 0 < dyadShellR (2 * j) m := dyadShellR_pos (2 * j) m
          have hsm := hV2 z (dyadShellR (2 * j) m) hpos
          refine (mul_le_mul_right hsm _).trans ?_
          rw [← ENNReal.ofReal_inv_of_pos hzn, ← ENNReal.ofReal_mul hC₀.le,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          field_simp [hpos.ne']; rfl
  refine hlint.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hj_le : ((2 * j + 2 : ℕ) : ℝ) ≤ 4 * (j : ℝ) := by
    push_cast
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  calc ((2 * j + 2 : ℕ) : ℝ) * (2 * C₀ * ‖z‖⁻¹) ≤ (4 * (j : ℝ)) * (2 * C₀ * ‖z‖⁻¹) := by gcongr
    _ = 8 * C₀ * (j : ℝ) * ‖z‖⁻¹ := by ring

/-- Integrated joint two-slab dyadic bound on $S^2_{+,\epsilon}$ for $(v_1, v_2)$. -/
theorem integral_planarSphereCollar_inv_max_frameV1_frameV2_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ), 1 ≤ j →
      ∀ (z : EuclideanSpace ℝ (Fin 3)), spatialPart z ≠ 0 → ‖z‖ ≤ 2 →
        ∫ v in planarSphereCollar ε,
            ((max ((2 : ℝ) ^ (-(j : ℤ))) |⟪z, frameV1 v.1⟫_ℝ|)⁻¹ *
              (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹)
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ≤
          C * (j : ℝ) ^ 2 * ‖spatialPart z‖⁻¹ * ‖z‖⁻¹ := by
  obtain ⟨C₁, hC₁, hV12⟩ := planarSphereCollar_abs_inner_frameV1_frameV2_le hε
  refine ⟨48 * C₁, by positivity, fun j hj z hz hz2 ↦ ?_⟩
  have hsp_pos : 0 < ‖spatialPart z‖ := norm_pos_iff.mpr hz
  have hz_pos : 0 < ‖z‖ := hsp_pos.trans_le (norm_spatialPart_le z)
  let f : Sph3 → ℝ := fun v ↦
    (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪z, frameV1 v.1⟫_ℝ|)⁻¹ *
      (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹
  have hm1 := measurable_abs_inner_frame z measurable_frameV1
  have hm2 := measurable_abs_inner_frame z measurable_frameV2
  have hf_meas : Measurable f :=
    ((measurable_const.max hm1).inv).mul ((measurable_const.max hm2).inv)
  have hf_nn : 0 ≤ᵐ[(σ[3]).restrict (planarSphereCollar ε)] f :=
    Filter.Eventually.of_forall fun v ↦
      mul_nonneg (inv_nonneg.mpr (le_max_of_le_left (by positivity)))
        (inv_nonneg.mpr (le_max_of_le_left (by positivity)))
  rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  let S : ℕ × ℕ → Set Sph3 := fun p ↦
    {v ∈ planarSphereCollar ε |
      |⟪z, frameV1 v.1⟫_ℝ| ≤ dyadShellR j p.1 ∧ |⟪z, frameV2 v.1⟫_ℝ| ≤ dyadShellR (2 * j) p.2}
  have hS_meas : ∀ p, MeasurableSet (S p) := fun p ↦ (measurableSet_planarSphereCollar ε).inter
    ((measurableSet_Iic.preimage hm1).inter (measurableSet_Iic.preimage hm2))
  let w : ℕ × ℕ → ℝ := fun p ↦ 4 * (dyadShellR j p.1)⁻¹ * (dyadShellR (2 * j) p.2)⁻¹
  let idx : Finset (ℕ × ℕ) := Finset.range (j + 2) ×ˢ Finset.range (2 * j + 2)
  have hdom : ∀ v ∈ planarSphereCollar ε, ENNReal.ofReal (f v) ≤
      ∑ p ∈ idx, (S p).indicator (fun _ ↦ ENNReal.ofReal (w p)) v := by
    intro v hv
    have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hv_sp : spatialPart v.1 ≠ 0 := spatialPart_ne_zero_of_mem_planarSphereCollar hε.le hv
    have hy1_le : |⟪z, frameV1 v.1⟫_ℝ| ≤ 2 := by
      have hcs := abs_real_inner_le_norm z (frameV1 v.1)
      rw [norm_frameV1 hv_sp, mul_one] at hcs; exact hcs.trans hz2
    have hy2_le : |⟪z, frameV2 v.1⟫_ℝ| ≤ 2 := by
      have hcs := abs_real_inner_le_norm z (frameV2 v.1)
      rw [norm_frameV2 hv_norm hv_sp, mul_one] at hcs; exact hcs.trans hz2
    obtain ⟨m₁, hm₁_range, hm₁_r, hm₁_val⟩ := exists_dyadic_shell_cover j hy1_le
    obtain ⟨m₂, hm₂_range, hm₂_r, hm₂_val⟩ := exists_dyadic_shell_cover (2 * j) hy2_le
    have hprod_le : f v ≤ w (m₁, m₂) :=
      (mul_le_mul hm₁_val hm₂_val (inv_nonneg.mpr (le_max_of_le_left (by positivity)))
        (by have := dyadShellR_pos j m₁; positivity)).trans_eq (by dsimp [w]; ring)
    refine (ENNReal.ofReal_le_ofReal hprod_le).trans ?_
    rw [← indicator_of_mem (show v ∈ S (m₁, m₂) from ⟨hv, hm₁_r, hm₂_r⟩)
      (fun _ ↦ ENNReal.ofReal (w (m₁, m₂)))]
    exact Finset.single_le_sum (f := fun p ↦ (S p).indicator (fun _ ↦ ENNReal.ofReal (w p)) v)
      (fun _ _ ↦ zero_le)
      (show (m₁, m₂) ∈ idx from Finset.mem_product.mpr ⟨hm₁_range, hm₂_range⟩)
  have hsum_int : ∀ t : Finset (ℕ × ℕ),
      ∫⁻ v, (∑ p ∈ t, (S p).indicator (fun _ ↦ ENNReal.ofReal (w p)) v) ∂σ[3] =
        ∑ p ∈ t, ENNReal.ofReal (w p) * σ[3] (S p) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      simp_rw [Finset.sum_cons]
      rw [lintegral_add_left (measurable_const.indicator (hS_meas a)), ih,
        lintegral_indicator_const (hS_meas a)]
  have hlint : (∫⁻ v in planarSphereCollar ε, ENNReal.ofReal (f v) ∂σ[3]) ≤
      ∑ _p ∈ idx, ENNReal.ofReal (4 * C₁ * ‖spatialPart z‖⁻¹ * ‖z‖⁻¹) := by
    calc (∫⁻ v in planarSphereCollar ε, ENNReal.ofReal (f v) ∂σ[3])
        = ∫⁻ v, (planarSphereCollar ε).indicator (fun x ↦ ENNReal.ofReal (f x)) v ∂σ[3] :=
          (lintegral_indicator (measurableSet_planarSphereCollar ε) _).symm
      _ ≤ ∫⁻ v, ∑ p ∈ idx, (S p).indicator (fun _ ↦ ENNReal.ofReal (w p)) v ∂σ[3] := by
          refine lintegral_mono fun v ↦ ?_
          by_cases hv : v ∈ planarSphereCollar ε
          · rw [indicator_of_mem hv]; exact hdom v hv
          · rw [indicator_of_notMem hv]; exact zero_le
      _ = ∑ p ∈ idx, ENNReal.ofReal (w p) * σ[3] (S p) := hsum_int idx
      _ ≤ ∑ _p ∈ idx, ENNReal.ofReal (4 * C₁ * ‖spatialPart z‖⁻¹ * ‖z‖⁻¹) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hsp := hV12 z hz (dyadShellR j p.1) (dyadShellR (2 * j) p.2)
            (dyadShellR_pos j p.1) (dyadShellR_pos (2 * j) p.2)
          refine (mul_le_mul_right hsp _).trans ?_
          rw [← ENNReal.ofReal_mul (by
            have := dyadShellR_pos j p.1; have := dyadShellR_pos (2 * j) p.2
            dsimp [w]; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr1 := (dyadShellR_pos j p.1).ne'
          have hr2 := (dyadShellR_pos (2 * j) p.2).ne'
          dsimp [w]; field_simp; rfl
  refine hlint.trans ?_
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hj1 : ((j + 2 : ℕ) : ℝ) ≤ 3 * (j : ℝ) := by
    push_cast
    have hj_pos : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hj2 : ((2 * j + 2 : ℕ) : ℝ) ≤ 4 * (j : ℝ) := by
    push_cast
    have hj_pos : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hcard : (((j + 2) * (2 * j + 2) : ℕ) : ℝ) ≤ 12 * (j : ℝ) ^ 2 := by
    push_cast at hj1 hj2 ⊢
    calc ((j : ℝ) + 2) * (2 * (j : ℝ) + 2) ≤ (3 * (j : ℝ)) * (4 * (j : ℝ)) := by gcongr
      _ = 12 * (j : ℝ) ^ 2 := by ring
  calc (((j + 2) * (2 * j + 2) : ℕ) : ℝ) * (4 * C₁ * ‖spatialPart z‖⁻¹ * ‖z‖⁻¹)
      ≤ (12 * (j : ℝ) ^ 2) * (4 * C₁ * ‖spatialPart z‖⁻¹ * ‖z‖⁻¹) := by gcongr
    _ = 48 * C₁ * (j : ℝ) ^ 2 * ‖spatialPart z‖⁻¹ * ‖z‖⁻¹ := by ring

end SphericalSurfaceBounds

/-! ### 2. Euclidean Cylinder Parabolic-Ball Covering Bound -/

section CylinderCovering

/-- Parabolic-ball covering measure bound for Euclidean cylinders
$\{x \in \mathbb{R}^3 : |x' - y'| \le r,\ |x_3 - y_3| \le R\}$ with $r^2 \le R$ under
`parabolicGrowth α μ ≤ 1`. -/
theorem measure_cylinder_le_of_parabolicGrowth
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) {α : ℝ}
    (hgrowth : parabolicGrowth α μ ≤ 1) (y : EuclideanSpace ℝ (Fin 3))
    {r R : ℝ} (hr : 0 < r) (hrR : r ^ 2 ≤ R) :
    μ {x : EuclideanSpace ℝ (Fin 3) | ‖spatialPart (x - y)‖ ≤ r ∧ |timePart (x - y)| ≤ R} ≤
      ENNReal.ofReal (4 * (2 : ℝ) ^ α * (R / r ^ 2) * r ^ α) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hR0 : 0 ≤ R := hr2.le.trans hrR
  let N : ℕ := ⌊R / r ^ 2⌋₊ + 1
  have hN_le : (N : ℝ) ≤ 2 * (R / r ^ 2) := by
    have h1 : 1 ≤ R / r ^ 2 := (one_le_div hr2).mpr hrR
    have hfl : (⌊R / r ^ 2⌋₊ : ℝ) ≤ R / r ^ 2 := Nat.floor_le (by positivity)
    push_cast [N]; linarith
  have hR_lt : R < (N : ℝ) * r ^ 2 := by
    have hlt : R / r ^ 2 < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hr2).mp hlt
  let t : ℕ → ℝ := fun m ↦ timePart y - R + (2 * (m : ℝ) + 1) * r ^ 2
  let q : ℕ → Euc3 := fun m ↦ mkSpaceTime (spatialPart y) (t m)
  have hcov : {x : Euc3 | ‖spatialPart (x - y)‖ ≤ r ∧ |timePart (x - y)| ≤ R} ⊆
      ⋃ m ∈ Finset.range N, parabolicBall (q m) (2 * r) := by
    intro x ⟨hx_sp, hx_t⟩
    rw [map_sub, abs_sub_le_iff] at hx_t
    let u : ℝ := timePart x - (timePart y - R)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [hx_t.2]
    have hu2R : u ≤ 2 * R := by dsimp [u]; linarith [hx_t.1]
    let m : ℕ := ⌊u / (2 * r ^ 2)⌋₊
    have hm_lt : m < N := by
      refine (Nat.floor_lt (div_nonneg hu0 (by positivity))).mpr ?_
      rw [div_lt_iff₀ (by positivity)]; linarith [hR_lt]
    have hm_lo : (m : ℝ) ≤ u / (2 * r ^ 2) := Nat.floor_le (div_nonneg hu0 (by positivity))
    have hm_hi : u / (2 * r ^ 2) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff_t : |timePart x - t m| ≤ r ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hm_lo; rw [div_lt_iff₀ (by positivity)] at hm_hi
      refine abs_le.mpr ⟨?_, ?_⟩ <;> dsimp [t, u] at hm_lo hm_hi ⊢ <;> linarith
    refine mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
    rw [mem_parabolicBall_iff]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [parabolicNorm_sq, map_sub, map_sub, spatialPart_mkSpaceTime, timePart_mkSpaceTime,
      ← map_sub spatialPart x y]
    have hx_sq : ‖spatialPart (x - y)‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_sp 2
    nlinarith [sq_pos_of_pos hr]
  calc μ {x : Euc3 | ‖spatialPart (x - y)‖ ≤ r ∧ |timePart (x - y)| ≤ R}
      ≤ μ (⋃ m ∈ Finset.range N, parabolicBall (q m) (2 * r)) := measure_mono hcov
    _ ≤ ∑ m ∈ Finset.range N, μ (parabolicBall (q m) (2 * r)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _m ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ) ^ α * r ^ α) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hb :=
          measure_parabolicBall_le_parabolicGrowth (s := α) μ (q m) (by positivity : 0 < 2 * r)
        refine hb.trans ?_
        calc parabolicGrowth α μ * ENNReal.ofReal ((2 * r) ^ α)
            ≤ 1 * ENNReal.ofReal ((2 * r) ^ α) := mul_le_mul_left hgrowth _
          _ = ENNReal.ofReal ((2 : ℝ) ^ α * r ^ α) := by
              rw [one_mul, Real.mul_rpow zero_le_two hr.le]
    _ = ENNReal.ofReal ((N : ℝ) * ((2 : ℝ) ^ α * r ^ α)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ α * (R / r ^ 2) * r ^ α) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos : 0 ≤ (2 : ℝ) ^ α * r ^ α := by positivity
        have hRdiv : 0 ≤ R / r ^ 2 := by positivity
        calc (N : ℝ) * ((2 : ℝ) ^ α * r ^ α)
            ≤ 2 * (R / r ^ 2) * ((2 : ℝ) ^ α * r ^ α) := mul_le_mul_of_nonneg_right hN_le hpos
          _ = 2 * ((2 : ℝ) ^ α * (R / r ^ 2) * r ^ α) := by ring
          _ ≤ 4 * ((2 : ℝ) ^ α * (R / r ^ 2) * r ^ α) := by
              have hprod : 0 ≤ (2 : ℝ) ^ α * (R / r ^ 2) * r ^ α :=
                mul_nonneg (mul_nonneg (by positivity) hRdiv) (by positivity)
              linarith
          _ = 4 * (2 : ℝ) ^ α * (R / r ^ 2) * r ^ α := by ring

end CylinderCovering

end Papers.arxiv_2606_27191
