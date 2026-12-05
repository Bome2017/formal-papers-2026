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

public import Papers.arxiv_2606_27191.GrassmannianLemmas

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Planar Sphere Collar, Moving Orthonormal Frame, and Parabolic-Quartic Comparison

Planar collar geometry and anisotropic coordinate comparison for $n = 2$, $m = 2$ under standard
Lean axioms:
1. The upper-hemisphere collar $S^2_{+,\epsilon}$ (`planarSphereCollar`), the Grassmannian collar
   $G_\epsilon(3, 2)$ (`planarGrassmannianCollar`) under `normalPlaneProj`, pushforward to
   $\gamma_{3, 2}$, two-to-one collar integral identity, and full-measure exhaustion.
2. The rotating orthonormal frame $(v_1(v), v_2(v))$ on $v^\perp$, the coordinate map
   `planarCoordMap` ($\pi_v$), exact projected parabolic norm formula, bounded-domain two-sided
   parabolic-quartic equivalence, and `parabolicKernel` upper comparison.

## Main declarations

- `Papers.arxiv_2606_27191.planarSphereCollar`,
  `Papers.arxiv_2606_27191.normalPlaneProj`,
  `Papers.arxiv_2606_27191.planarGrassmannianCollar`,
  `Papers.arxiv_2606_27191.map_normalPlaneProj_uniformSphereMeasure`,
  `Papers.arxiv_2606_27191.lintegral_planarGrassmannianCollar_eq`,
  `Papers.arxiv_2606_27191.lintegral_planarGrassmannianCollar_le`,
  `Papers.arxiv_2606_27191.grassmannianMeasure_compl_iUnion_planarGrassmannianCollar_eq_zero`:
  spherical and Grassmannian collars, Haar pushforward, and exhaustion.
- `Papers.arxiv_2606_27191.perp2D`, `Papers.arxiv_2606_27191.frameV1`,
  `Papers.arxiv_2606_27191.frameV2`, `Papers.arxiv_2606_27191.planarCoordMap`,
  `Papers.arxiv_2606_27191.parabolicNorm_sq_normalPlaneProj`,
  `Papers.arxiv_2606_27191.parabolicNorm_normalPlaneProj_equiv`,
  `Papers.arxiv_2606_27191.parabolicKernel_normalPlaneProj_le`: orthonormal frame on $v^\perp$
  and parabolic-quartic comparison.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`): Section 6 (`lines 627–643`,
  `\eqref{energybound}`, `\eqref{energybound2}`).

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
private abbrev Grass32 := projectionGrassmannian Euc3 2
local notation "σ[" d "]" =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

private lemma le_of_sq_le_sq_psc {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)

/-! ### 1. Planar Sphere Collar $S^2_{+,\epsilon}$, $G_\epsilon(3, 2)$, and Exhaustion -/

section Collars

/-- Upper-hemisphere sphere collar
$S^2_{+,\epsilon} = \{v \in S^2_+ : d_E(v, (0, 0, 1)) > \epsilon,\ |v_3| > \epsilon\}$. -/
def planarSphereCollar (ε : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {v | 0 < timePart v.1 ∧ ε < dist v.1 (verticalUnit 2) ∧
    ε < Metric.infDist v.1 (horizontalPlane 2 : Set (EuclideanSpace ℝ (Fin 3)))}

/-- Unfolding identity for `planarSphereCollar`. -/
theorem planarSphereCollar_def (ε : ℝ) :
    planarSphereCollar ε =
      {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < timePart v.1 ∧ ε < dist v.1 (verticalUnit 2) ∧
          ε < Metric.infDist v.1 (horizontalPlane 2 : Set (EuclideanSpace ℝ (Fin 3)))} := by
  rfl

/-- Membership characterization for `planarSphereCollar`. -/
@[simp, grind =]
theorem mem_planarSphereCollar_iff {ε : ℝ} {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    v ∈ planarSphereCollar ε ↔
      0 < timePart v.1 ∧ ε < dist v.1 (verticalUnit 2) ∧
        ε < Metric.infDist v.1 (horizontalPlane 2 : Set (EuclideanSpace ℝ (Fin 3))) := by
  rfl

/-- `planarSphereCollar ε` is open in the unit sphere $S^2$. -/
theorem isOpen_planarSphereCollar (ε : ℝ) : IsOpen (planarSphereCollar ε) := by
  have hc1 : Continuous fun v : Sph3 ↦ timePart v.1 :=
    (timePart (n := 2)).continuous.comp continuous_subtype_val
  have hc2 : Continuous fun v : Sph3 ↦ dist v.1 (verticalUnit 2) :=
    continuous_subtype_val.dist continuous_const
  have hc3 : Continuous fun v : Sph3 ↦ Metric.infDist v.1 (horizontalPlane 2 : Set Euc3) :=
    (Metric.continuous_infDist_pt (s := (horizontalPlane 2 : Set Euc3))).comp
      continuous_subtype_val
  exact (isOpen_lt continuous_const hc1).inter
    ((isOpen_lt continuous_const hc2).inter (isOpen_lt continuous_const hc3))

/-- `planarSphereCollar ε` is Borel measurable in $S^2$. -/
theorem measurableSet_planarSphereCollar (ε : ℝ) : MeasurableSet (planarSphereCollar ε) :=
  (isOpen_planarSphereCollar ε).measurableSet

/-- Exact Euclidean distance from $p \in \mathbb{R}^3$ to the horizontal plane $H_2$:
$d_E(p, \mathbb{R}^2 \times \{0\}) = |p_3|$. -/
theorem infDist_horizontalPlane_eq (p : EuclideanSpace ℝ (Fin 3)) :
    Metric.infDist p (horizontalPlane 2 : Set (EuclideanSpace ℝ (Fin 3))) = |timePart p| := by
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem (x := p) (y := horizontalProj 2 p) ?_).trans_eq ?_
    · rw [SetLike.mem_coe, mem_horizontalPlane_iff, horizontalProj_apply, timePart_mkSpaceTime]
    · have hdiff : p - mkSpaceTime (spatialPart p) 0 = timePart p • verticalUnit 2 := by
        nth_rw 1 [← mkSpaceTime_spatialPart_timePart p]
        simp only [mkSpaceTime_def, zero_smul, add_zero]; abel
      rw [dist_eq_norm, horizontalProj_apply, hdiff, norm_smul, norm_verticalUnit, mul_one,
        Real.norm_eq_abs]
  · rw [Metric.le_infDist ⟨0, Submodule.zero_mem _⟩]
    intro q hq
    rw [SetLike.mem_coe, mem_horizontalPlane_iff] at hq
    rw [dist_eq_norm, show |timePart p| = |timePart (p - q)| by rw [map_sub, hq, sub_zero]]
    exact abs_timePart_le (p - q)

/-- Squared Euclidean distance from a unit sphere point $v \in S^2$ to $(0, 0, 1)$. -/
theorem dist_verticalUnit_sq_eq (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    dist v.1 (verticalUnit 2) ^ 2 = 2 * (1 - timePart v.1) := by
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  rw [dist_eq_norm, norm_sub_sq_real, hv_norm, norm_verticalUnit, inner_verticalUnit_right]
  ring

/-- Lower bounds on vertical and spatial coordinates for $v \in S^2_{+,\epsilon}$. -/
theorem timePart_and_norm_spatialPart_of_mem_planarSphereCollar {ε : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv : v ∈ planarSphereCollar ε) :
    ε < timePart v.1 ∧ ε / √2 < ‖spatialPart v.1‖ := by
  obtain ⟨ht0, hdv, hdh⟩ := mem_planarSphereCollar_iff.mp hv
  rw [infDist_horizontalPlane_eq, abs_of_pos ht0] at hdh
  refine ⟨hdh, ?_⟩
  by_cases hε0 : 0 ≤ ε
  · have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hsq1 : ‖spatialPart v.1‖ ^ 2 + (timePart v.1) ^ 2 = 1 := by
      rw [← norm_sq_eq_spatial_add_time, hv_norm, one_pow]
    have hε_sq : ε ^ 2 < 2 * (1 - timePart v.1) :=
      (pow_lt_pow_left₀ hdv hε0 (by norm_num)).trans_eq (dist_verticalUnit_sq_eq v)
    have ht_le : timePart v.1 ≤ 1 :=
      (le_abs_self _).trans ((abs_timePart_le v.1).trans_eq hv_norm)
    have hsp_sq : (ε / √2) ^ 2 < ‖spatialPart v.1‖ ^ 2 := by
      have : 1 - timePart v.1 ≤ (1 - timePart v.1) * (1 + timePart v.1) := by nlinarith
      have hs2 : (ε / √2) ^ 2 = ε ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsp_sq
  · exact (div_neg_of_neg_of_pos (not_le.mp hε0) (Real.sqrt_pos.mpr zero_lt_two)).trans_le
      (norm_nonneg _)

/-- Every point of `planarSphereCollar ε` with `0 ≤ ε` has nonzero spatial projection. -/
theorem spatialPart_ne_zero_of_mem_planarSphereCollar {ε : ℝ} (hε : 0 ≤ ε)
    {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv : v ∈ planarSphereCollar ε) :
    spatialPart v.1 ≠ 0 := by
  obtain ⟨ht0, hdv, _⟩ := mem_planarSphereCollar_iff.mp hv
  have h1mt : 0 < 2 * (1 - timePart v.1) := by
    rw [← dist_verticalUnit_sq_eq v]; exact sq_pos_of_pos (hε.trans_lt hdv)
  have hsq1 : ‖spatialPart v.1‖ ^ 2 + (timePart v.1) ^ 2 = 1 := by
    rw [← norm_sq_eq_spatial_add_time, mem_sphere_zero_iff_norm.mp v.2, one_pow]
  exact norm_ne_zero_iff.mp (sq_pos_iff.mp (by nlinarith))

private lemma rankOneProj_mem (v : Sph3) :
    ContinuousLinearMap.smulRight (innerSL ℝ v.1) v.1 ∈ projectionGrassmannian Euc3 1 := by
  have hvv : ⟪v.1, v.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2, one_pow]
  set P := ContinuousLinearMap.smulRight (innerSL ℝ v.1) v.1
  refine ⟨?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪⟪v.1, x⟫_ℝ • v.1, y⟫_ℝ = ⟪x, ⟪v.1, y⟫_ℝ • v.1⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x v.1, mul_comm]
  · ext x : 1
    change ⟪v.1, ⟪v.1, x⟫_ℝ • v.1⟫_ℝ • v.1 = ⟪v.1, x⟫_ℝ • v.1
    rw [real_inner_smul_right, hvv, mul_one]
  · have hP : P.toLinearMap =
        (LinearMap.toSpanSingleton ℝ Euc3 v.1).comp (innerSL ℝ v.1).toLinearMap := by
      ext x : 1; simp [P]
    have hid : (innerSL ℝ v.1).toLinearMap.comp (LinearMap.toSpanSingleton ℝ Euc3 v.1) =
        LinearMap.id := by
      ext : 1; simp
    rw [hP, LinearMap.trace_comp_comm', hid, LinearMap.trace_id]; simp

/-- Orthogonal projection $P_{v^\perp} \in G(3, 2)$ onto the plane $v^\perp$ normal to
$v \in S^2$. -/
def normalPlaneProj (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin 3)) 2 :=
  ⟨(ℝ ∙ v.1)ᗮ.starProjection, by
    have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hsp : (ℝ ∙ v.1).starProjection =
        ContinuousLinearMap.smulRight (innerSL ℝ v.1) v.1 := by
      ext w : 1; rw [Submodule.starProjection_unit_singleton ℝ hv_norm w]; simp
    have hP := orthCompl_mem_projectionGrassmannian (rankOneProj_mem v)
    rwa [← hsp, ContinuousLinearMap.starProjection_orthCompl, finrank_euclideanSpace_fin] at hP⟩

/-- Unfolding identity for `normalPlaneProj`. -/
theorem normalPlaneProj_def (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (normalPlaneProj v : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (ℝ ∙ v.1)ᗮ.starProjection := by rfl

/-- Explicit operator formula $P_{v^\perp} = \mathrm{id} - v \otimes v$ for `normalPlaneProj`. -/
theorem normalPlaneProj_eq_id_sub_smulRight (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (normalPlaneProj v : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
        ContinuousLinearMap.smulRight (innerSL ℝ v.1) v.1 := by
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  rw [normalPlaneProj_def, ← ContinuousLinearMap.starProjection_orthCompl,
    ContinuousLinearMap.orthCompl_def]
  congr 1; ext w : 1; rw [Submodule.starProjection_unit_singleton ℝ hv_norm w]; simp

/-- Pointwise evaluation formula $P_{v^\perp}(x) = x - \langle v, x \rangle v$. -/
@[simp, grind =]
theorem normalPlaneProj_apply (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (normalPlaneProj v).1 x = x - ⟪v.1, x⟫_ℝ • v.1 := by
  rw [normalPlaneProj_eq_id_sub_smulRight]; simp

/-- Continuity of `normalPlaneProj`. -/
@[continuity, fun_prop]
theorem continuous_normalPlaneProj : Continuous normalPlaneProj := by
  refine continuous_induced_rng.2 ?_
  have hc_fun : Continuous fun v : Sph3 ↦
      ContinuousLinearMap.id ℝ Euc3 - ContinuousLinearMap.smulRight (innerSL ℝ v.1) v.1 :=
    continuous_const.sub (isBoundedBilinearMap_smulRight.continuous.comp
      (((innerSL ℝ).continuous.comp continuous_subtype_val).prodMk continuous_subtype_val))
  exact hc_fun.congr fun v ↦ (normalPlaneProj_eq_id_sub_smulRight v).symm

/-- Borel measurability of `normalPlaneProj`. -/
@[fun_prop]
theorem measurable_normalPlaneProj : Measurable normalPlaneProj :=
  continuous_normalPlaneProj.measurable

private def antipodalSphere3 (v : Sph3) : Sph3 :=
  ⟨-v.1, by simp [mem_sphere_zero_iff_norm.mp v.2]⟩

/-- Antipodal invariance `normalPlaneProj (-v) = normalPlaneProj v`. -/
theorem normalPlaneProj_neg (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    normalPlaneProj ⟨-v.1, by simp [mem_sphere_zero_iff_norm.mp v.2]⟩ = normalPlaneProj v := by
  apply Subtype.ext; ext x : 1; simp

/-- Equivalence characterizing fibers of `normalPlaneProj`. -/
theorem normalPlaneProj_eq_iff {u v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    normalPlaneProj u = normalPlaneProj v ↔
      u = v ∨ u = ⟨-v.1, by simp [mem_sphere_zero_iff_norm.mp v.2]⟩ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hx := congrArg (fun P : Grass32 ↦ P.1 u.1) h
    simp only [normalPlaneProj_apply, real_inner_self_eq_norm_sq, hu_norm, one_pow, one_smul,
      sub_self] at hx
    have hu_eq : u.1 = ⟪v.1, u.1⟫_ℝ • v.1 := sub_eq_zero.mp hx.symm
    have hnorm : |⟪v.1, u.1⟫_ℝ| = 1 := by
      have := congrArg norm hu_eq
      rwa [hu_norm, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, eq_comm] at this
    rcases abs_eq zero_le_one |>.mp hnorm with h1 | hm1
    · left; exact Subtype.ext (by rw [hu_eq, h1, one_smul])
    · right; exact Subtype.ext (by rw [hu_eq, hm1, neg_one_smul])
  · rintro (rfl | rfl)
    · rfl
    · exact normalPlaneProj_neg v

private lemma starProjection_congr_sub_psc {W₁ W₂ : Submodule ℝ Euc3} (h : W₁ = W₂) :
    W₁.starProjection = W₂.starProjection := by
  subst h; rfl

/-- Surjectivity of `normalPlaneProj` onto $G(3, 2)$. -/
theorem surjective_normalPlaneProj : Function.Surjective normalPlaneProj := by
  intro P
  set Q := (orthComplProjEquiv 3 2 (by decide)) P
  have hfin : Module.finrank ℝ (LinearMap.range Q.1.toLinearMap) = 1 :=
    finrank_range_of_mem_projectionGrassmannian Q.2
  have hne : LinearMap.range Q.1.toLinearMap ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hfin; omega
  obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let v : Sph3 := ⟨‖u‖⁻¹ • u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]⟩
  have hspan : ℝ ∙ v.1 = LinearMap.range Q.1.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.smul_mem _ _ hu_mem)) ?_
    rw [hfin, finrank_span_singleton (norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp v.2]; norm_num))]
  refine ⟨v, Subtype.ext ?_⟩
  rw [normalPlaneProj_def, ← ContinuousLinearMap.starProjection_orthCompl,
    starProjection_congr_sub_psc hspan,
    starProjection_range_eq_self_of_mem_projectionGrassmannian Q.2]
  dsimp [Q]; rw [coe_orthComplProjEquiv, ContinuousLinearMap.orthCompl_orthCompl]

/-- $O(3)$-equivariance of `normalPlaneProj` with respect to `orthConjProj`. -/
theorem normalPlaneProj_orthConjProj (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    normalPlaneProj ⟨orthToLinearIsometryEquiv Q v.1, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp v.2⟩ = orthConjProj Q (normalPlaneProj v) := by
  apply Subtype.ext; ext x : 1
  set U := orthToLinearIsometryEquiv Q
  simp only [normalPlaneProj_apply, orthConjProj_apply, map_sub, map_smul]
  rw [LinearIsometryEquiv.apply_symm_apply, U.inner_map_eq_flip v.1 x]

/-- Pushforward of the uniform sphere probability measure on $S^2$ under `normalPlaneProj`
equals the $O(3)$-invariant Grassmannian Haar probability measure $\gamma_{3, 2}$. -/
theorem map_normalPlaneProj_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map normalPlaneProj =
      grassmannianMeasure 3 2 (by decide) := by
  have : Nontrivial Euc3 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have : IsProbabilityMeasure ((σ[3]).map normalPlaneProj) :=
    (Measure.isProbabilityMeasure_map_iff measurable_normalPlaneProj.aemeasurable).2 inferInstance
  refine eq_grassmannianMeasure_of_orthInvariant 3 2 (by decide) _ fun Q ↦ ?_
  set U := orthToLinearIsometryEquiv Q
  let fQ : Sph3 → Sph3 := Subtype.map U fun x hx ↦ by simpa using hx
  have hfQ_meas : Measurable fQ := (U.continuous.subtype_map _).measurable
  have hcomp : orthConjProj Q ∘ normalPlaneProj = normalPlaneProj ∘ fQ :=
    funext fun v ↦ (normalPlaneProj_orthConjProj Q v).symm
  rw [Measure.map_map (measurable_orthConjProj_right Q) measurable_normalPlaneProj, hcomp,
    ← Measure.map_map measurable_normalPlaneProj hfQ_meas, U.map_uniformSphereMeasure]

/-- Grassmannian collar
$G_\epsilon(3, 2) = \{v^\perp : v \in S^2_{+,\epsilon}\} \subseteq G(3, 2)$. -/
def planarGrassmannianCollar (ε : ℝ) :
    Set (projectionGrassmannian (EuclideanSpace ℝ (Fin 3)) 2) :=
  normalPlaneProj '' planarSphereCollar ε

/-- Unfolding identity for `planarGrassmannianCollar`. -/
theorem planarGrassmannianCollar_def (ε : ℝ) :
    planarGrassmannianCollar ε = normalPlaneProj '' planarSphereCollar ε := by rfl

/-- Membership characterization for `planarGrassmannianCollar`. -/
@[simp, grind =]
theorem mem_planarGrassmannianCollar_iff {ε : ℝ}
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin 3)) 2} :
    P ∈ planarGrassmannianCollar ε ↔
      ∃ v ∈ planarSphereCollar ε, normalPlaneProj v = P := by rfl

private lemma preimage_normalPlaneProj_planarGrassmannianCollar (ε : ℝ) :
    normalPlaneProj ⁻¹' planarGrassmannianCollar ε =
      planarSphereCollar ε ∪ antipodalSphere3 ⁻¹' planarSphereCollar ε := by
  ext v; simp only [mem_preimage, mem_planarGrassmannianCollar_iff, mem_union]
  refine ⟨fun ⟨w, hw, hvw⟩ ↦ ?_, fun h ↦ h.elim (fun hv ↦ ⟨v, hv, rfl⟩)
    (fun hv ↦ ⟨antipodalSphere3 v, hv, normalPlaneProj_neg v⟩)⟩
  rcases normalPlaneProj_eq_iff.mp hvw.symm with rfl | hneg
  · exact Or.inl hw
  · right; convert hw using 2; exact Subtype.ext (by simp [antipodalSphere3, hneg])

/-- `planarGrassmannianCollar ε` is open in $G(3, 2)$. -/
theorem isOpen_planarGrassmannianCollar (ε : ℝ) : IsOpen (planarGrassmannianCollar ε) := by
  have hU : IsOpen (planarSphereCollar ε ∪ antipodalSphere3 ⁻¹' planarSphereCollar ε) :=
    (isOpen_planarSphereCollar ε).union
      ((isOpen_planarSphereCollar ε).preimage (continuous_subtype_val.neg.subtype_mk _))
  have hK : IsCompact (planarSphereCollar ε ∪ antipodalSphere3 ⁻¹' planarSphereCollar ε)ᶜ :=
    (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Euc3) 1)).of_isClosed_subset
      hU.isClosed_compl (subset_univ _)
  have hcomp_eq : (planarGrassmannianCollar ε)ᶜ =
      normalPlaneProj '' (planarSphereCollar ε ∪ antipodalSphere3 ⁻¹' planarSphereCollar ε)ᶜ := by
    ext P; simp only [mem_compl_iff, mem_image]
    refine ⟨fun hP ↦ ?_, fun ⟨v, hv, hPv⟩ hP ↦ hv ?_⟩
    · obtain ⟨v, rfl⟩ := surjective_normalPlaneProj P
      exact ⟨v, by rwa [← preimage_normalPlaneProj_planarGrassmannianCollar], rfl⟩
    · rwa [← preimage_normalPlaneProj_planarGrassmannianCollar, mem_preimage, hPv]
  rw [← isClosed_compl_iff, hcomp_eq]
  exact (hK.image continuous_normalPlaneProj).isClosed

/-- `planarGrassmannianCollar ε` is Borel measurable in $G(3, 2)$. -/
theorem measurableSet_planarGrassmannianCollar (ε : ℝ) :
    MeasurableSet (planarGrassmannianCollar ε) :=
  (isOpen_planarGrassmannianCollar ε).measurableSet

/-- Exact 2-to-1 relation between integrals over $G_\epsilon(3, 2)$ under $\gamma_{3, 2}$ and
integrals over $S^2_{+,\epsilon}$ under $\sigma_3$. -/
theorem lintegral_planarGrassmannianCollar_eq (ε : ℝ)
    {F : projectionGrassmannian (EuclideanSpace ℝ (Fin 3)) 2 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ P in planarGrassmannianCollar ε, F P ∂(grassmannianMeasure 3 2 (by decide)) =
      2 * ∫⁻ v in planarSphereCollar ε, F (normalPlaneProj v)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  have hneg_map : (σ[3]).map antipodalSphere3 = σ[3] :=
    (LinearIsometryEquiv.neg ℝ : Euc3 ≃ₗᵢ[ℝ] Euc3).map_uniformSphereMeasure
  have hneg_meas : Measurable antipodalSphere3 :=
    (continuous_subtype_val.neg.subtype_mk _).measurable
  have hpre_disj :
      Disjoint (planarSphereCollar ε) (antipodalSphere3 ⁻¹' planarSphereCollar ε) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have h1 := (mem_planarSphereCollar_iff.mp hv1).1
    have h2 : 0 < timePart (-v.1) := (mem_planarSphereCollar_iff.mp hv2).1
    rw [map_neg] at h2; linarith
  have hneg_int :
      ∫⁻ v in antipodalSphere3 ⁻¹' planarSphereCollar ε, F (normalPlaneProj v) ∂σ[3] =
        ∫⁻ v in planarSphereCollar ε, F (normalPlaneProj v) ∂σ[3] := by
    have hcongr :
        ∫⁻ v in antipodalSphere3 ⁻¹' planarSphereCollar ε, F (normalPlaneProj v) ∂σ[3] =
          ∫⁻ v in antipodalSphere3 ⁻¹' planarSphereCollar ε,
            (F ∘ normalPlaneProj) (antipodalSphere3 v) ∂σ[3] :=
      setLIntegral_congr_fun ((measurableSet_planarSphereCollar ε).preimage hneg_meas)
        fun v _ ↦ by rw [Function.comp_apply, antipodalSphere3, normalPlaneProj_neg]
    rw [hcongr, ← setLIntegral_map (measurableSet_planarSphereCollar ε)
      (hF.comp measurable_normalPlaneProj) hneg_meas, hneg_map]; rfl
  rw [← map_normalPlaneProj_uniformSphereMeasure,
    setLIntegral_map (measurableSet_planarGrassmannianCollar ε) hF measurable_normalPlaneProj,
    preimage_normalPlaneProj_planarGrassmannianCollar,
    Measure.restrict_union hpre_disj ((measurableSet_planarSphereCollar ε).preimage hneg_meas),
    lintegral_add_measure, hneg_int, two_mul]

/-- Integral upper bound over $G_\epsilon(3, 2)$ in terms of $S^2_{+,\epsilon}$. -/
theorem lintegral_planarGrassmannianCollar_le (ε : ℝ)
    {F : projectionGrassmannian (EuclideanSpace ℝ (Fin 3)) 2 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ P in planarGrassmannianCollar ε, F P ∂(grassmannianMeasure 3 2 (by decide)) ≤
      2 * ∫⁻ v in planarSphereCollar ε, F (normalPlaneProj v)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
  (lintegral_planarGrassmannianCollar_eq ε hF).le

private lemma uniformSphereMeasure_inner_eq_zero {x : Euc3} (hx : x ≠ 0) :
    σ[3] {v : Sph3 | ⟪v.1, x⟫_ℝ = 0} = 0 := by
  obtain ⟨C, hC, hbound⟩ := sphere_abs_inner_le_le (E := Euc3) (by simp)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  by_contra hne
  have : Nontrivial Euc3 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  set μ0 := σ[3] {v : Sph3 | ⟪v.1, x⟫_ℝ = 0}
  have hpos : 0 < μ0.toReal := ENNReal.toReal_pos hne (measure_ne_top _ _)
  set δ := μ0.toReal * ‖x‖ / (2 * C)
  have hsub : {v : Sph3 | ⟪v.1, x⟫_ℝ = 0} ⊆ {v : Sph3 | |⟪v.1, x⟫_ℝ| ≤ δ} := fun v hv ↦ by
    simp only [mem_ofPred_eq] at hv ⊢; rw [hv, abs_zero]; positivity
  have hle : μ0 ≤ ENNReal.ofReal (C * δ / ‖x‖) :=
    (measure_mono hsub).trans ((hbound x δ (by positivity)).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos hnx, ENNReal.ofReal_mul hC.le, div_eq_mul_inv]))
  have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hval : C * δ / ‖x‖ = μ0.toReal / 2 := by
    dsimp [δ]; have := hC.ne'; have := hnx.ne'; field_simp
  linarith

/-- Exhaustion: $\bigcup_{m \in \mathbb{N}} G_{1/(m+2)}(3, 2)$ has full $\gamma_{3, 2}$-measure.
-/
theorem grassmannianMeasure_compl_iUnion_planarGrassmannianCollar_eq_zero :
    grassmannianMeasure 3 2 (by decide)
      (Set.univ \ ⋃ m : ℕ, planarGrassmannianCollar (1 / ((m : ℝ) + 2))) = 0 := by
  let U : Set Grass32 := ⋃ m : ℕ, planarGrassmannianCollar (1 / ((m : ℝ) + 2))
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun m ↦ measurableSet_planarGrassmannianCollar _
  rw [← map_normalPlaneProj_uniformSphereMeasure,
    Measure.map_apply measurable_normalPlaneProj (MeasurableSet.univ.diff hU_meas)]
  let e₀ : Euc3 := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrArg (fun z : Euc3 ↦ z.ofLp 0) h0
  have hv2 : verticalUnit 2 ≠ 0 := fun h0 ↦ by have := norm_verticalUnit 2; simp [h0] at this
  have hsub : normalPlaneProj ⁻¹' (Set.univ \ U) ⊆
      {v : Sph3 | ⟪v.1, verticalUnit 2⟫_ℝ = 0} ∪ {v : Sph3 | ⟪v.1, e₀⟫_ℝ = 0} := by
    intro v hv
    simp only [mem_preimage, Set.mem_sdiff, mem_univ, true_and, mem_iUnion, not_exists, U] at hv
    by_cases ht : timePart v.1 = 0
    · left; simpa [inner_verticalUnit_right] using ht
    · right
      let w : Sph3 := if 0 < timePart v.1 then v else antipodalSphere3 v
      have hw_pos : 0 < timePart w.1 := by
        dsimp [w]; split_ifs with hpos
        · exact hpos
        · rw [antipodalSphere3, map_neg]; linarith [lt_of_le_of_ne (not_lt.mp hpos) ht]
      have hw_proj : normalPlaneProj w = normalPlaneProj v := by
        dsimp [w]; split_ifs <;> [rfl; exact normalPlaneProj_neg v]
      have hw_hd : 0 < Metric.infDist w.1 (horizontalPlane 2 : Set Euc3) := by
        rw [infDist_horizontalPlane_eq, abs_of_pos hw_pos]; exact hw_pos
      have hw_eq : w.1 = verticalUnit 2 := by
        by_contra hne
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (dist_pos.mpr hne) hw_hd)
        have hlt : 1 / ((m : ℝ) + 2) < min (dist w.1 (verticalUnit 2))
            (Metric.infDist w.1 (horizontalPlane 2 : Set Euc3)) :=
          (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hm
        exact hv m ⟨w, ⟨hw_pos, hlt.trans_le (min_le_left _ _), hlt.trans_le (min_le_right _ _)⟩,
          hw_proj⟩
      have hvw : v.1 = verticalUnit 2 ∨ v.1 = -verticalUnit 2 := by
        dsimp [w] at hw_eq; split_ifs at hw_eq
        · exact Or.inl hw_eq
        · right; rw [← neg_neg v.1, show -v.1 = (antipodalSphere3 v).1 from rfl, hw_eq]
      have hve : ⟪verticalUnit 2, e₀⟫_ℝ = 0 := by
        rw [inner_verticalUnit_left]; simp [e₀, timePart_apply]
      rcases hvw with h1 | h2
      · simp [h1, hve]
      · simp [h2, hve]
  exact measure_mono_null hsub
    (measure_union_null (uniformSphereMeasure_inner_eq_zero hv2)
      (uniformSphereMeasure_inner_eq_zero he₀))

end Collars

/-! ### 2. Orthonormal Frame $(v_1, v_2)$, $\pi_v$, and Parabolic-Quartic Comparison -/

section FrameAndComparison

/-- Quarter-turn linear isometry $(w_0, w_1) \mapsto (-w_1, w_0)$ on $\mathbb{R}^2$. -/
def perp2D : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun w := WithLp.toLp 2 ![-w.ofLp 1, w.ofLp 0]
  map_add' w₁ w₂ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c w := by ext i; fin_cases i <;> simp [mul_neg]
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg w), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring

/-- Unfolding identity for `perp2D`. -/
theorem perp2D_def (w : EuclideanSpace ℝ (Fin 2)) :
    perp2D w = WithLp.toLp 2 ![-w.ofLp 1, w.ofLp 0] := by rfl

/-- First coordinate of `perp2D w`. -/
@[simp, grind =]
theorem perp2D_apply_zero (w : EuclideanSpace ℝ (Fin 2)) :
    (perp2D w).ofLp 0 = -w.ofLp 1 := by rfl

/-- Second coordinate of `perp2D w`. -/
@[simp, grind =]
theorem perp2D_apply_one (w : EuclideanSpace ℝ (Fin 2)) :
    (perp2D w).ofLp 1 = w.ofLp 0 := by rfl

/-- Orthogonality $\langle w^\perp, w \rangle = 0$. -/
@[simp, grind =]
theorem inner_perp2D_self (w : EuclideanSpace ℝ (Fin 2)) : ⟪perp2D w, w⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Orthogonality $\langle w, w^\perp \rangle = 0$. -/
@[simp, grind =]
theorem inner_self_perp2D (w : EuclideanSpace ℝ (Fin 2)) : ⟪w, perp2D w⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_perp2D_self]

/-- Skew-symmetry of `perp2D` in the inner product on $\mathbb{R}^2$. -/
theorem inner_perp2D_right (x w : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, perp2D w⟫_ℝ = -⟪perp2D x, w⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- Parseval identity for $\{w, w^\perp\}$: for $\|w\| = 1$,
$\langle x, w \rangle^2 + \langle x, w^\perp \rangle^2 = |x|^2$. -/
theorem inner_sq_add_inner_perp2D_sq {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, w⟫_ℝ ^ 2 + ⟪x, perp2D w⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have h1 : ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have h2 : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [hw, one_pow] at h1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    perp2D_apply_zero, perp2D_apply_one]
  rw [h2]; nlinarith [h1]

/-- First orthonormal frame vector $v_1(v) = (|v'|^{-1} (v')^\perp, 0) \in v^\perp \cap H_2$. -/
def frameV1 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mkSpaceTime (‖spatialPart v‖⁻¹ • perp2D (spatialPart v)) 0

/-- Unfolding identity for `frameV1`. -/
theorem frameV1_def (v : EuclideanSpace ℝ (Fin 3)) :
    frameV1 v = mkSpaceTime (‖spatialPart v‖⁻¹ • perp2D (spatialPart v)) 0 := by rfl

/-- Spatial part of `frameV1 v`. -/
@[simp, grind =]
theorem spatialPart_frameV1 (v : EuclideanSpace ℝ (Fin 3)) :
    spatialPart (frameV1 v) = ‖spatialPart v‖⁻¹ • perp2D (spatialPart v) := by
  rw [frameV1_def, spatialPart_mkSpaceTime]

/-- Time part of `frameV1 v` vanishes. -/
@[simp, grind =]
theorem timePart_frameV1 (v : EuclideanSpace ℝ (Fin 3)) :
    timePart (frameV1 v) = 0 := by
  rw [frameV1_def, timePart_mkSpaceTime]

/-- Second orthonormal frame vector
$v_2(v) = (-v_3 |v'|^{-1} v', |v'|) \in v^\perp$. -/
def frameV2 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mkSpaceTime (-(timePart v * ‖spatialPart v‖⁻¹) • spatialPart v) ‖spatialPart v‖

/-- Unfolding identity for `frameV2`. -/
theorem frameV2_def (v : EuclideanSpace ℝ (Fin 3)) :
    frameV2 v =
      mkSpaceTime (-(timePart v * ‖spatialPart v‖⁻¹) • spatialPart v) ‖spatialPart v‖ := by
  rfl

/-- Spatial part of `frameV2 v`. -/
@[simp, grind =]
theorem spatialPart_frameV2 (v : EuclideanSpace ℝ (Fin 3)) :
    spatialPart (frameV2 v) = -(timePart v * ‖spatialPart v‖⁻¹) • spatialPart v := by
  rw [frameV2_def, spatialPart_mkSpaceTime]

/-- Time part of `frameV2 v`. -/
@[simp, grind =]
theorem timePart_frameV2 (v : EuclideanSpace ℝ (Fin 3)) :
    timePart (frameV2 v) = ‖spatialPart v‖ := by
  rw [frameV2_def, timePart_mkSpaceTime]

/-- Borel measurability of `frameV1`. -/
@[fun_prop]
theorem measurable_frameV1 : Measurable frameV1 := by
  have heq : frameV1 =
      fun v : Euc3 ↦ spatialIncl (‖spatialPart v‖⁻¹ • perp2D (spatialPart v)) := by
    ext v : 1; rw [frameV1_def, mkSpaceTime_def, zero_smul, add_zero]
  rw [heq]
  exact spatialIncl.continuous.measurable.comp
    (((continuous_norm.comp (spatialPart (n := 2)).continuous).measurable.inv).smul
      (perp2D.continuous.comp (spatialPart (n := 2)).continuous).measurable)

/-- Borel measurability of `frameV2`. -/
@[fun_prop]
theorem measurable_frameV2 : Measurable frameV2 := by
  have heq : frameV2 = fun v : Euc3 ↦
      spatialIncl (-(timePart v * ‖spatialPart v‖⁻¹) • spatialPart v) +
        ‖spatialPart v‖ • verticalUnit 2 := by
    ext v : 1; rw [frameV2_def, mkSpaceTime_def]
  rw [heq]
  have hsp : Measurable fun v : Euc3 ↦ ‖spatialPart v‖ :=
    (continuous_norm.comp (spatialPart (n := 2)).continuous).measurable
  have ht : Measurable fun v : Euc3 ↦ timePart v := (timePart (n := 2)).continuous.measurable
  exact (spatialIncl.continuous.measurable.comp
    ((ht.mul hsp.inv).neg.smul (spatialPart (n := 2)).continuous.measurable)).add
    (hsp.smul measurable_const)

/-- `frameV1 v` has unit norm whenever `spatialPart v ≠ 0`. -/
theorem norm_frameV1 {v : EuclideanSpace ℝ (Fin 3)} (hv : spatialPart v ≠ 0) :
    ‖frameV1 v‖ = 1 := by
  rw [frameV1_def, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_spatial_add_time,
    spatialPart_mkSpaceTime, timePart_mkSpaceTime, zero_pow two_ne_zero, add_zero, norm_smul,
    perp2D.norm_map, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_pow]

/-- `frameV2 v` has unit norm whenever `‖v‖ = 1` and `spatialPart v ≠ 0`. -/
theorem norm_frameV2 {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    (hv_sp : spatialPart v ≠ 0) :
    ‖frameV2 v‖ = 1 := by
  have hn : ‖spatialPart v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_sp
  rw [frameV2_def, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_spatial_add_time,
    spatialPart_mkSpaceTime, timePart_mkSpaceTime, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, neg_sq, mul_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hn), mul_one,
    add_comm, ← norm_sq_eq_spatial_add_time, hv, one_pow]

/-- Orthogonality $\langle v_1(v), v_2(v) \rangle = 0$. -/
@[simp]
theorem inner_frameV1_frameV2 (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪frameV1 v, frameV2 v⟫_ℝ = 0 := by
  rw [inner_eq_spatial_add_time, spatialPart_frameV1, timePart_frameV1, spatialPart_frameV2,
    zero_mul, add_zero, real_inner_smul_left, real_inner_smul_right, inner_perp2D_self,
    mul_zero, mul_zero]

/-- Orthogonality $\langle v_1(v), v \rangle = 0$. -/
@[simp]
theorem inner_frameV1_self (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪frameV1 v, v⟫_ℝ = 0 := by
  rw [inner_eq_spatial_add_time, spatialPart_frameV1, timePart_frameV1, zero_mul, add_zero,
    real_inner_smul_left, inner_perp2D_self, mul_zero]

/-- Orthogonality $\langle v_2(v), v \rangle = 0$. -/
@[simp]
theorem inner_frameV2_self (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪frameV2 v, v⟫_ℝ = 0 := by
  rw [inner_eq_spatial_add_time, spatialPart_frameV2, timePart_frameV2, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  by_cases h : ‖spatialPart v‖ = 0
  · simp [h]
  · field_simp; ring

/-- Coordinate map $\pi_v(x) = (\langle x, v_1(v) \rangle, \langle x, v_2(v) \rangle)$. -/
def planarCoordMap (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![⟪x, frameV1 v⟫_ℝ, ⟪x, frameV2 v⟫_ℝ]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [inner_smul_left] }

/-- Unfolding identity for `planarCoordMap`. -/
theorem planarCoordMap_def (v x : EuclideanSpace ℝ (Fin 3)) :
    planarCoordMap v x = WithLp.toLp 2 ![⟪x, frameV1 v⟫_ℝ, ⟪x, frameV2 v⟫_ℝ] := by rfl

/-- First coordinate of `planarCoordMap v x`. -/
@[simp, grind =]
theorem planarCoordMap_apply_zero (v x : EuclideanSpace ℝ (Fin 3)) :
    (planarCoordMap v x).ofLp 0 = ⟪x, frameV1 v⟫_ℝ := by rfl

/-- Second coordinate of `planarCoordMap v x`. -/
@[simp, grind =]
theorem planarCoordMap_apply_one (v x : EuclideanSpace ℝ (Fin 3)) :
    (planarCoordMap v x).ofLp 1 = ⟪x, frameV2 v⟫_ℝ := by rfl

/-- Expansion of the orthogonal projection onto $v^\perp$ in the orthonormal frame
$(v_1, v_2)$. -/
theorem normalPlaneProj_apply_eq_frame {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv_sp : spatialPart v.1 ≠ 0) (z : EuclideanSpace ℝ (Fin 3)) :
    (normalPlaneProj v).1 z =
      ⟪z, frameV1 v.1⟫_ℝ • frameV1 v.1 + ⟪z, frameV2 v.1⟫_ℝ • frameV2 v.1 := by
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hb : Orthonormal ℝ ![v.1, frameV1 v.1, frameV2 v.1] := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact hv_norm
      · exact norm_frameV1 hv_sp
      · exact norm_frameV2 hv_norm hv_sp
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact inner_frameV1_self v.1
        | exact inner_frameV2_self v.1
        | exact inner_frameV1_frameV2 v.1
        | (rw [real_inner_comm]
           first
           | exact inner_frameV1_self v.1
           | exact inner_frameV2_self v.1
           | exact inner_frameV1_frameV2 v.1)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![v.1, frameV1 v.1, frameV2 v.1]) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hb.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
  let B : OrthonormalBasis (Fin 3) ℝ Euc3 := OrthonormalBasis.mk hb hspan
  have hrepr : ∑ i : Fin 3, ⟪B i, z⟫_ℝ • B i = z := B.sum_repr' z
  simp only [B, OrthonormalBasis.coe_mk, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons] at hrepr
  have hz_eq : z = ⟪v.1, z⟫_ℝ • v.1 + ⟪frameV1 v.1, z⟫_ℝ • frameV1 v.1 +
      ⟪frameV2 v.1, z⟫_ℝ • frameV2 v.1 := hrepr.symm
  conv_lhs => rw [normalPlaneProj_apply, hz_eq]
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
    show ⟪v.1, frameV1 v.1⟫_ℝ = 0 by rw [real_inner_comm, inner_frameV1_self], mul_zero,
    show ⟪v.1, frameV2 v.1⟫_ℝ = 0 by rw [real_inner_comm, inner_frameV2_self], mul_zero,
    add_zero, add_zero, real_inner_comm (frameV1 v.1) z, real_inner_comm (frameV2 v.1) z]
  abel

/-- Exact parabolic norm squared on $V = v^\perp$ in $(v_1, v_2)$ coordinates. -/
theorem parabolicNorm_sq_normalPlaneProj {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv_sp : spatialPart v.1 ≠ 0) (z : EuclideanSpace ℝ (Fin 3)) :
    parabolicNorm ((normalPlaneProj v).1 z) ^ 2 =
      ⟪z, frameV1 v.1⟫_ℝ ^ 2 + ⟪z, frameV2 v.1⟫_ℝ ^ 2 * (timePart v.1) ^ 2 +
        |⟪z, frameV2 v.1⟫_ℝ| * ‖spatialPart v.1‖ := by
  rw [normalPlaneProj_apply_eq_frame hv_sp z, parabolicNorm_sq, map_add, map_smul, map_smul,
    map_add, map_smul, map_smul, timePart_frameV1, timePart_frameV2, smul_eq_mul, smul_eq_mul,
    mul_zero, zero_add, abs_mul, abs_of_nonneg (norm_nonneg _), norm_add_sq_real]
  have hsp1 : ‖spatialPart (frameV1 v.1)‖ = 1 := by
    rw [spatialPart_frameV1, norm_smul, perp2D.norm_map,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_sp)]
  have hsp2 : ‖spatialPart (frameV2 v.1)‖ = |timePart v.1| := by
    rw [spatialPart_frameV2, norm_smul, norm_neg, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_sp), mul_one]
  have horth : ⟪spatialPart (frameV1 v.1), spatialPart (frameV2 v.1)⟫_ℝ = 0 := by
    rw [spatialPart_frameV1, spatialPart_frameV2, real_inner_smul_left, real_inner_smul_right,
      inner_perp2D_self, mul_zero, mul_zero]
  rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, horth, mul_zero,
    mul_zero, mul_zero, add_zero, hsp1, hsp2, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, sq_abs, one_pow, mul_one]

private lemma parabolicNorm_normalPlaneProj_pow4_lo {ε : ℝ} (hε : 0 < ε)
    {v : Sph3} (hv : v ∈ planarSphereCollar ε) (z : Euc3) :
    (min 1 (ε / √2)) ^ 2 *
        ((planarCoordMap v.1 z).ofLp 0 ^ 4 + (planarCoordMap v.1 z).ofLp 1 ^ 2) ≤
      parabolicNorm ((normalPlaneProj v).1 z) ^ 4 := by
  let a₁ : ℝ := min 1 (ε / √2)
  have hv_sp : spatialPart v.1 ≠ 0 := spatialPart_ne_zero_of_mem_planarSphereCollar hε.le hv
  have hsp_gt : ε / √2 < ‖spatialPart v.1‖ :=
    (timePart_and_norm_spatialPart_of_mem_planarSphereCollar hv).2
  set z₁ : ℝ := (planarCoordMap v.1 z).ofLp 0
  set z₂ : ℝ := (planarCoordMap v.1 z).ofLp 1
  have hz1 : z₁ = ⟪z, frameV1 v.1⟫_ℝ := rfl
  have hz2 : z₂ = ⟪z, frameV2 v.1⟫_ℝ := rfl
  have hlo2 : a₁ * (z₁ ^ 2 + |z₂|) ≤ parabolicNorm ((normalPlaneProj v).1 z) ^ 2 := by
    rw [parabolicNorm_sq_normalPlaneProj hv_sp z, ← hz1, ← hz2]
    have ha1_le1 : a₁ ≤ 1 := min_le_left _ _
    have ha1_le2 : a₁ ≤ ‖spatialPart v.1‖ := (min_le_right _ _).trans hsp_gt.le
    nlinarith [sq_nonneg z₁, abs_nonneg z₂, sq_nonneg (z₂ * timePart v.1)]
  have hsum_sq : z₁ ^ 4 + z₂ ^ 2 ≤ (z₁ ^ 2 + |z₂|) ^ 2 := by
    rw [add_sq, show (z₁ ^ 2) ^ 2 = z₁ ^ 4 by ring, sq_abs]
    linarith [mul_nonneg (sq_nonneg z₁) (abs_nonneg z₂)]
  have ha₁ : 0 ≤ a₁ := (lt_min zero_lt_one (div_pos hε (Real.sqrt_pos.mpr zero_lt_two))).le
  calc a₁ ^ 2 * (z₁ ^ 4 + z₂ ^ 2)
      ≤ a₁ ^ 2 * (z₁ ^ 2 + |z₂|) ^ 2 := mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg a₁)
    _ = (a₁ * (z₁ ^ 2 + |z₂|)) ^ 2 := by ring
    _ ≤ (parabolicNorm ((normalPlaneProj v).1 z) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlo2 2
    _ = parabolicNorm ((normalPlaneProj v).1 z) ^ 4 := by ring

/-- Bounded-domain two-sided equivalence between the parabolic distance on $V = v^\perp$ and the
anisotropic quartic gauge $(|z_1|^4 + |z_2|^2)^{1/4}$ for $v \in S^2_{+,\epsilon}$. -/
theorem parabolicNorm_normalPlaneProj_equiv {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ v ∈ planarSphereCollar ε, ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ ≤ R →
        c₁ * ((planarCoordMap v.1 z).ofLp 0 ^ 4 + (planarCoordMap v.1 z).ofLp 1 ^ 2) ^
            (1 / 4 : ℝ) ≤
          parabolicNorm ((normalPlaneProj v).1 z) ∧
        parabolicNorm ((normalPlaneProj v).1 z) ≤
          c₂ * ((planarCoordMap v.1 z).ofLp 0 ^ 4 + (planarCoordMap v.1 z).ofLp 1 ^ 2) ^
            (1 / 4 : ℝ) := by
  let a₁ : ℝ := min 1 (ε / √2)
  have ha₁ : 0 < a₁ := lt_min zero_lt_one (div_pos hε (Real.sqrt_pos.mpr zero_lt_two))
  let a₂ : ℝ := √2 * max 1 (R + 1)
  have ha₂ : 0 < a₂ :=
    mul_pos (Real.sqrt_pos.mpr zero_lt_two) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨a₁ ^ (1 / 2 : ℝ), a₂ ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos ha₁ _,
    Real.rpow_pos_of_pos ha₂ _, fun v hv z hzR ↦ ?_⟩
  have hv_sp : spatialPart v.1 ≠ 0 := spatialPart_ne_zero_of_mem_planarSphereCollar hε.le hv
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  set z₁ : ℝ := (planarCoordMap v.1 z).ofLp 0
  set z₂ : ℝ := (planarCoordMap v.1 z).ofLp 1
  have hz1 : z₁ = ⟪z, frameV1 v.1⟫_ℝ := rfl
  have hz2 : z₂ = ⟪z, frameV2 v.1⟫_ℝ := rfl
  have hq_nn : 0 ≤ z₁ ^ 4 + z₂ ^ 2 := by positivity
  have hhi4 : parabolicNorm ((normalPlaneProj v).1 z) ^ 4 ≤ a₂ ^ 2 * (z₁ ^ 4 + z₂ ^ 2) := by
    have hz2_le : |z₂| ≤ R := by
      have hcs := abs_real_inner_le_norm z (frameV2 v.1)
      rw [norm_frameV2 hv_norm hv_sp, mul_one] at hcs; exact hcs.trans hzR
    have ht_le : (timePart v.1) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_timePart_le v.1).trans_eq hv_norm) 2).trans_eq
        (one_pow 2)
    have hsp_le : ‖spatialPart v.1‖ ≤ 1 := (norm_spatialPart_le v.1).trans_eq hv_norm
    have h1 : parabolicNorm ((normalPlaneProj v).1 z) ^ 2 ≤ max 1 (R + 1) * (z₁ ^ 2 + |z₂|) := by
      rw [parabolicNorm_sq_normalPlaneProj hv_sp z, ← hz1, ← hz2]
      have h11 : 1 ≤ max 1 (R + 1) := le_max_left _ _
      have h12 : R + 1 ≤ max 1 (R + 1) := le_max_right _ _
      have hsq_z2 : z₂ ^ 2 * (timePart v.1) ^ 2 ≤ R * |z₂| := by
        calc z₂ ^ 2 * (timePart v.1) ^ 2 ≤ z₂ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left ht_le (sq_nonneg _)
          _ = |z₂| * |z₂| := by rw [mul_one, ← sq_abs, sq]
          _ ≤ R * |z₂| := mul_le_mul_of_nonneg_right hz2_le (abs_nonneg _)
      nlinarith [sq_nonneg z₁, abs_nonneg z₂, mul_le_mul_of_nonneg_left hsp_le (abs_nonneg z₂)]
    have h2 : z₁ ^ 2 + |z₂| ≤ √2 * √(z₁ ^ 4 + z₂ ^ 2) := by
      refine le_of_sq_le_sq_psc (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hq_nn]
      nlinarith [sq_nonneg (z₁ ^ 2 - |z₂|), sq_abs z₂]
    have hhi2 : parabolicNorm ((normalPlaneProj v).1 z) ^ 2 ≤ a₂ * √(z₁ ^ 4 + z₂ ^ 2) :=
      (h1.trans (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (le_max_left _ _)))).trans_eq
        (by dsimp [a₂]; ring)
    calc parabolicNorm ((normalPlaneProj v).1 z) ^ 4
        = (parabolicNorm ((normalPlaneProj v).1 z) ^ 2) ^ 2 := by ring
      _ ≤ (a₂ * √(z₁ ^ 4 + z₂ ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hhi2 2
      _ = a₂ ^ 2 * (z₁ ^ 4 + z₂ ^ 2) := by rw [mul_pow, Real.sq_sqrt hq_nn]
  have hpow4 : ∀ {c : ℝ}, 0 ≤ c →
      (c ^ (1 / 2 : ℝ) * (z₁ ^ 4 + z₂ ^ 2) ^ (1 / 4 : ℝ)) ^ 4 = c ^ 2 * (z₁ ^ 4 + z₂ ^ 2) := by
    intro c hc
    rw [mul_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hc,
      ← Real.rpow_mul hq_nn]
    norm_num [Real.rpow_two, Real.rpow_one]
  refine ⟨le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (parabolicNorm_nonneg _) ?_,
    le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_⟩
  · rw [hpow4 ha₁.le]; exact parabolicNorm_normalPlaneProj_pow4_lo hε hv z
  · rw [hpow4 ha₂.le]; exact hhi4

/-- Global upper comparison between `parabolicKernel` on $V = v^\perp$ and
`quarticKernelENNReal` in $(\langle z, v_1 \rangle, \langle z, v_2 \rangle)$ coordinates for
$v \in S^2_{+,\epsilon}$. -/
theorem parabolicKernel_normalPlaneProj_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ v ∈ planarSphereCollar ε, ∀ z : EuclideanSpace ℝ (Fin 3),
        parabolicKernel s ((normalPlaneProj v).1 z) ≤
          ENNReal.ofReal C * quarticKernelENNReal (n := 1) s
            (EuclideanSpace.single 0 ((planarCoordMap v.1 z).ofLp 0),
              (planarCoordMap v.1 z).ofLp 1) := by
  let a₁ : ℝ := min 1 (ε / √2)
  have ha₁ : 0 < a₁ := lt_min zero_lt_one (div_pos hε (Real.sqrt_pos.mpr zero_lt_two))
  refine ⟨a₁ ^ (-s / 2), Real.rpow_pos_of_pos ha₁ _, fun v hv z ↦ ?_⟩
  set z₁ : ℝ := (planarCoordMap v.1 z).ofLp 0
  set z₂ : ℝ := (planarCoordMap v.1 z).ofLp 1
  have hsingle : ‖EuclideanSpace.single (0 : Fin 1) z₁‖ ^ 4 + z₂ ^ 2 = z₁ ^ 4 + z₂ ^ 2 := by
    have hz1 : ‖EuclideanSpace.single (0 : Fin 1) z₁‖ = |z₁| := by simp [Real.norm_eq_abs]
    rw [hz1, show |z₁| ^ 4 = (|z₁| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [parabolicKernel_def, quarticKernelENNReal_apply, hsingle]
  have hpow_pn : ENNReal.ofReal (parabolicNorm ((normalPlaneProj v).1 z)) ^ (-s) =
      ENNReal.ofReal (parabolicNorm ((normalPlaneProj v).1 z) ^ 4) ^ (-s / 4) := by
    rw [ENNReal.ofReal_pow (parabolicNorm_nonneg _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1; ring
  have hpow_a₁ : ENNReal.ofReal (a₁ ^ (-s / 2)) = ENNReal.ofReal (a₁ ^ 2) ^ (-s / 4) := by
    rw [ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos ha₁), ← Real.rpow_natCast a₁ 2,
      ← Real.rpow_mul ha₁.le]
    congr 2; push_cast; ring
  rw [hpow_pn, hpow_a₁, ← ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (sq_nonneg a₁)]
  exact ENNReal.rpow_le_rpow_of_nonpos
    (ENNReal.ofReal_le_ofReal (parabolicNorm_normalPlaneProj_pow4_lo hε hv z)) (by linarith)

end FrameAndComparison

end Papers.arxiv_2606_27191
