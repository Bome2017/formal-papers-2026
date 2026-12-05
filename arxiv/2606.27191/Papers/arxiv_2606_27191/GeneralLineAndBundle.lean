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
public import Papers.arxiv_2606_27191.ParabolicFrostman

/-!
# Generic Line Projections and Sphere-Bundle Plane Parameterization

Almost-everywhere non-horizontality in $G(n + 1, m)$, generic parabolic dimension lower bounds and
positive $1$-dimensional measure for orthogonal projections onto lines, and the sphere-bundle
parameterization $P_{W, e}$ of non-horizontal/non-vertical $m$-planes ($1 \le m \le n$) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_27191.ae_not_isHorizontalSubspace`: almost every $V \in G(n + 1, m)$ is
  non-horizontal for $1 \le m \le n + 1$.
- `Papers.arxiv_2606_27191.projlines_parabolicDim_ge`,
  `Papers.arxiv_2606_27191.projlines_hausdorffMeasure_pos`,
  `Papers.arxiv_2606_27191.projlines_volume_pos`: parabolic dimension and positive measure
  bounds for orthogonal projections onto generic lines in $G(n + 1, 1)$.
- `Papers.arxiv_2606_27191.orthSubspace`, `Papers.arxiv_2606_27191.orthSubspaceIso`,
  `Papers.arxiv_2606_27191.planeFromPair`,
  `Papers.arxiv_2606_27191.exists_planeFromPair_eq_of_norm_proj_verticalUnit_lt`: vertical
  orthogonal complement $(W \times \{0\})^\perp$ and plane projection
  $P_{W, e}(p) = P_W(p) + \langle e, p \rangle e$.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`):
  - Section 5 (`\label{Projections onto general subspaces}`, `lines 431–457`): Theorem 5.1
    (`\label{projlines}`, `lines 437–452`) and sphere-bundle parameterization $P_{W, e}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Grass (n m : ℕ) := projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m

private lemma starProjection_congr_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W₁ W₂ : Submodule ℝ E} (h : W₁ = W₂) :
    W₁.starProjection = W₂.starProjection := by
  subst h; rfl

/-! ### 1. Almost-Everywhere Non-Horizontality and Generic Line Projections -/

section LineProjections

private lemma apply_verticalUnit_eq_zero_of_isHorizontalSubspace {n m : ℕ}
    (P : Grass (n + 1) m) (hP : IsHorizontalSubspace (LinearMap.range P.1.toLinearMap)) :
    P.1 (verticalUnit n) = 0 := by
  have hsq : ‖P.1 (verticalUnit n)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hPP : P.1 (P.1 (verticalUnit n)) = P.1 (verticalUnit n) := congr($(P.2.2.1.eq) _)
    calc ⟪P.1 (verticalUnit n), P.1 (verticalUnit n)⟫_ℝ
        = ⟪verticalUnit n, P.1 (P.1 (verticalUnit n))⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, P.2.1.adjoint_eq]
      _ = timePart (P.1 (verticalUnit n)) := by rw [hPP, inner_verticalUnit_left]
      _ = 0 := isHorizontalSubspace_iff.mp hP _ (LinearMap.mem_range_self _ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Every horizontal $m$-plane projection kills `verticalUnit n`. -/
theorem apply_verticalUnit_eq_zero_of_isHorizontal {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m)
    (hP : IsHorizontalSubspace (LinearMap.range P.1.toLinearMap)) :
    P.1 (verticalUnit n) = 0 :=
  apply_verticalUnit_eq_zero_of_isHorizontalSubspace P hP

/-- The set of planes killing `verticalUnit n` is $\gamma_{n+1, m}$-null for `1 ≤ m ≤ n + 1`. -/
theorem grassmannianMeasure_apply_verticalUnit_eq_zero {n m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ n + 1) :
    grassmannianMeasure (n + 1) m hm {P | P.1 (verticalUnit n) = 0} = 0 := by
  obtain ⟨C, _, htail⟩ := grassmannian_norm_proj_lt_le hm
  have hsub : {P : Grass (n + 1) m | P.1 (verticalUnit n) = 0} ⊆
      ⋂ k : ℕ, {P : Grass (n + 1) m | ‖P.1 (verticalUnit n)‖ < 1 / ((k : ℝ) + 1)} := by
    intro P hP
    refine mem_iInter.mpr fun k ↦ ?_
    change ‖P.1 (verticalUnit n)‖ < 1 / ((k : ℝ) + 1)
    rw [hP, norm_zero]
    positivity
  have hle_k : ∀ k : ℕ,
      grassmannianMeasure (n + 1) m hm {P | P.1 (verticalUnit n) = 0} ≤
        ENNReal.ofReal C * ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ m) := fun k ↦ by
    refine (measure_mono (hsub.trans (iInter_subset _ k))).trans ?_
    have hlt := htail (verticalUnit n) (1 / ((k : ℝ) + 1)) (by positivity)
    simpa [norm_verticalUnit] using hlt
  have htend : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal C * ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ m) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [zero_pow (by omega : m ≠ 0)] using h0.pow m
    have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ m)) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp h1
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle_k)

/-- Almost every $m$-plane $V \in G(n + 1, m)$ ($1 \le m \le n + 1$) is non-horizontal. -/
theorem ae_not_isHorizontalSubspace {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n + 1) :
    ∀ᵐ P ∂(grassmannianMeasure (n + 1) m hm),
      ¬ IsHorizontalSubspace (LinearMap.range P.1.toLinearMap) := by
  rw [ae_iff]
  refine measure_mono_null ?_ (grassmannianMeasure_apply_verticalUnit_eq_zero hm1 hm)
  intro P hP
  exact apply_verticalUnit_eq_zero_of_isHorizontalSubspace P (Classical.not_not.mp hP)

/-- Parabolic Hausdorff dimension does not decrease under orthogonal projection onto almost every
line $L \in G(n + 1, 1)$ when $\dim A \le 2$. -/
theorem projlines_parabolicDim_ge {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hA : MeasurableSet A) (hdim : parabolicDim A ≤ 2) :
    ∀ᵐ L ∂(grassmannianMeasure (n + 1) 1 (Nat.le_add_left 1 n)),
      parabolicDim A ≤ parabolicDim (L.1 '' A) := by
  have hae_nh := ae_not_isHorizontalSubspace (n := n) (m := 1) le_rfl (Nat.le_add_left 1 n)
  rcases le_or_gt (dimH A) 1 with hE_le | hE_gt
  · have hae_m := marstrand_projection_dimH (Nat.le_add_left 1 n) hA (by simpa using hE_le)
    filter_upwards [hae_nh, hae_m] with L hL hdimE
    have himg : L.1 '' A ⊆ (LinearMap.range L.1.toLinearMap : Set _) := by
      rintro _ ⟨p, _, rfl⟩; exact LinearMap.mem_range_self _ p
    have h2 := parabolicDim_eq_two_mul_dimH_of_nonHorizontal_line L hL himg
    rw [h2, hdimE]
    exact parabolicDim_le_two_mul_dimH A
  · have hae_pos :=
      marstrand_projection_hausdorffMeasure_pos (Nat.le_add_left 1 n) hA (by simpa using hE_gt)
    filter_upwards [hae_nh, hae_pos] with L hL hpos
    have himg : L.1 '' A ⊆ (LinearMap.range L.1.toLinearMap : Set _) := by
      rintro _ ⟨p, _, rfl⟩; exact LinearMap.mem_range_self _ p
    have h2 := parabolicDim_eq_two_mul_dimH_of_nonHorizontal_line L hL himg
    have hdim_ge1 : (1 : ℝ≥0∞) ≤ dimH (L.1 '' A) := by
      have hne : μH[((1 : ℝ≥0) : ℝ)] (L.1 '' A) ≠ 0 := by simpa using hpos.ne'
      simpa using le_dimH_of_hausdorffMeasure_ne_zero hne
    calc parabolicDim A ≤ 2 := hdim
      _ = 2 * 1 := (mul_one _).symm
      _ ≤ 2 * dimH (L.1 '' A) := by gcongr
      _ = parabolicDim (L.1 '' A) := h2.symm

/-- When $\dim A > 2$, orthogonal projections onto almost every line $L \in G(n + 1, 1)$ have
strictly positive $1$-dimensional Hausdorff measure. -/
theorem projlines_hausdorffMeasure_pos {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hA : MeasurableSet A) (hdim : 2 < parabolicDim A) :
    ∀ᵐ L ∂(grassmannianMeasure (n + 1) 1 (Nat.le_add_left 1 n)),
      0 < μH[(1 : ℝ)] (L.1 '' A) := by
  have hE : ((1 : ℕ) : ℝ≥0∞) < dimH A := by
    have hle : (2 : ℝ≥0∞) * 1 < 2 * dimH A := by
      rw [mul_one]; exact hdim.trans_le (parabolicDim_le_two_mul_dimH A)
    rw [Nat.cast_one]
    exact (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hle
  have hae := marstrand_projection_hausdorffMeasure_pos (Nat.le_add_left 1 n) hA hE
  rwa [Nat.cast_one] at hae

/-- When $\dim A > 2$, orthogonal projections onto almost every line $L \in G(n + 1, 1)$ have
strictly positive $1$-dimensional Lebesgue measure on $\mathrm{range}(L)$. -/
theorem projlines_volume_pos {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hA : MeasurableSet A) (hdim : 2 < parabolicDim A) :
    ∀ᵐ L ∂(grassmannianMeasure (n + 1) 1 (Nat.le_add_left 1 n)),
      0 < (volume : Measure (LinearMap.range L.1.toLinearMap))
        (L.1.toLinearMap.rangeRestrict '' A) := by
  filter_upwards [projlines_hausdorffMeasure_pos hA hdim] with L hL
  refine (volume_range_proj_pos_iff_hausdorffMeasure_pos L A).mpr ?_
  simpa using hL

end LineProjections

/-! ### 2. Sphere-Bundle Parameterization $P_{W, e}$ and Orthogonal Splitting -/

section BundleParameterization

/-- Continuity of `W ↦ (liftHorizontalProj W).1`. -/
@[continuity, fun_prop]
theorem continuous_liftHorizontalProj_val (n k : ℕ) :
    Continuous fun W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦
      (liftHorizontalProj W).1 := by
  have heq : (fun W : Grass n k ↦ (liftHorizontalProj W).1) =
      fun W ↦ spatialIncl.toContinuousLinearMap.comp (W.1.comp spatialPart) := by
    funext W; exact liftHorizontalProj_def W
  rw [heq]
  have h1 : Continuous fun W : Grass n k ↦ W.1.comp (spatialPart (n := n)) :=
    (ContinuousLinearMap.compL ℝ (Euc (n + 1)) (Euc n) (Euc n)).continuous₂.comp₂
      continuous_subtype_val continuous_const
  exact (ContinuousLinearMap.compL ℝ (Euc (n + 1)) (Euc n) (Euc (n + 1))).continuous₂.comp₂
    continuous_const h1

/-- The vertical orthogonal complement $(W \times \{0\})^\perp \subseteq \mathbb{P}^n$ associated
with a horizontal plane $W \in G(\mathbb{R}^n, k)$. -/
def orthSubspace {n k : ℕ} (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (LinearMap.range (liftHorizontalProj W).1.toLinearMap)ᗮ

/-- Unfolding identity for `orthSubspace`. -/
theorem orthSubspace_def {n k : ℕ} (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    orthSubspace W = (LinearMap.range (liftHorizontalProj W).1.toLinearMap)ᗮ := by rfl

/-- Membership in `orthSubspace W` is equivalent to `W.1 (spatialPart p) = 0`. -/
@[simp, grind =]
theorem mem_orthSubspace_iff {n k : ℕ}
    {W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k}
    {p : EuclideanSpace ℝ (Fin (n + 1))} :
    p ∈ orthSubspace W ↔ W.1 (spatialPart p) = 0 := by
  rw [orthSubspace_def, Submodule.mem_orthogonal]
  constructor
  · intro hp
    have h0 := hp ((liftHorizontalProj W).1 p) (LinearMap.mem_range_self _ p)
    have hsq : ‖W.1 (spatialPart p)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hWPP : W.1 (W.1 (spatialPart p)) = W.1 (spatialPart p) := congr($(W.2.2.1.eq) _)
      calc ⟪W.1 (spatialPart p), W.1 (spatialPart p)⟫_ℝ
          = ⟪spatialPart p, W.1 (W.1 (spatialPart p))⟫_ℝ := by
              rw [← ContinuousLinearMap.adjoint_inner_right, W.2.1.adjoint_eq]
        _ = ⟪W.1 (spatialPart p), spatialPart p⟫_ℝ := by rw [hWPP, real_inner_comm]
        _ = ⟪(liftHorizontalProj W).1 p, p⟫_ℝ := by
              rw [liftHorizontalProj_apply, inner_eq_spatial_add_time,
                spatialPart_mkSpaceTime, timePart_mkSpaceTime, zero_mul, add_zero]
        _ = 0 := h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro hp _ ⟨q, rfl⟩
    rw [ContinuousLinearMap.coe_coe, liftHorizontalProj_apply, inner_eq_spatial_add_time,
      spatialPart_mkSpaceTime, timePart_mkSpaceTime, zero_mul, add_zero,
      ← ContinuousLinearMap.adjoint_inner_right, W.2.1.adjoint_eq, hp, inner_zero_right]

/-- The vertical unit vector `verticalUnit n` belongs to `orthSubspace W` for every `W`. -/
theorem verticalUnit_mem_orthSubspace {n k : ℕ}
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    verticalUnit n ∈ orthSubspace W := by
  simp

/-- The orthogonal projection `(orthSubspace W).starProjection` equals
`(liftHorizontalProj W).1.orthCompl`. -/
theorem starProjection_orthSubspace {n k : ℕ}
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    (orthSubspace W).starProjection = (liftHorizontalProj W).1.orthCompl := by
  rw [orthSubspace_def, ← ContinuousLinearMap.starProjection_orthCompl,
    starProjection_range_eq_self_of_mem_projectionGrassmannian (liftHorizontalProj W).2]

/-- Dimension formula `Module.finrank ℝ (orthSubspace W) = n + 1 - k` for `k ≤ n`. -/
theorem finrank_orthSubspace {n k : ℕ} (hk : k ≤ n)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    Module.finrank ℝ (orthSubspace W) = n + 1 - k := by
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.range (liftHorizontalProj W).1.toLinearMap)
  rw [finrank_range_of_mem_projectionGrassmannian (liftHorizontalProj W).2,
    finrank_euclideanSpace_fin] at hsum
  rw [orthSubspace_def]
  omega

/-- Coordinate formula for `(orthSubspace W).starProjection`. -/
theorem starProjection_orthSubspace_apply {n k : ℕ}
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    (orthSubspace W).starProjection p =
      mkSpaceTime (W.1.orthCompl (spatialPart p)) (timePart p) := by
  calc (orthSubspace W).starProjection p
      = p - (liftHorizontalProj W).1 p := by
          rw [starProjection_orthSubspace, ContinuousLinearMap.orthCompl_apply]
    _ = mkSpaceTime (spatialPart p) (timePart p) - mkSpaceTime (W.1 (spatialPart p)) 0 := by
          rw [mkSpaceTime_spatialPart_timePart, liftHorizontalProj_apply]
    _ = mkSpaceTime (W.1.orthCompl (spatialPart p)) (timePart p) := by
          rw [← mkSpaceTime_sub, sub_zero, ContinuousLinearMap.orthCompl_apply]

/-- Spatial part of any vector in `orthSubspace W` lies in `(range W)ᗮ`. -/
theorem spatialPart_mem_orth_range_of_mem_orthSubspace {n k : ℕ}
    {W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ orthSubspace W) :
    spatialPart p ∈ (LinearMap.range W.1.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨x, rfl⟩
  have h0 := mem_orthSubspace_iff.mp hp
  rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_right,
    W.2.1.adjoint_eq, h0, inner_zero_right]

private lemma mkSpaceTime_mem_orthSubspace_of_mem_orth_range {n k : ℕ}
    {W : Grass n k} {x : Euc n} (hx : x ∈ (LinearMap.range W.1.toLinearMap)ᗮ) (t : ℝ) :
    mkSpaceTime x t ∈ orthSubspace W := by
  rw [mem_orthSubspace_iff, spatialPart_mkSpaceTime]
  have hsq : ‖W.1 x‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hWPP : W.1 (W.1 x) = W.1 x := congr($(W.2.2.1.eq) x)
    calc ⟪W.1 x, W.1 x⟫_ℝ = ⟪x, W.1 (W.1 x)⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, W.2.1.adjoint_eq]
      _ = ⟪W.1 x, x⟫_ℝ := by rw [hWPP, real_inner_comm]
      _ = 0 := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma finrank_orth_range {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (W : Grass n (m - 1)) :
    Module.finrank ℝ (LinearMap.range W.1.toLinearMap)ᗮ = n - m + 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range W.1.toLinearMap)
  rw [finrank_range_of_mem_projectionGrassmannian W.2, finrank_euclideanSpace_fin] at hsum
  omega

private def spatialOrthIso {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (W : Grass n (m - 1)) :
    ↥(LinearMap.range W.1.toLinearMap)ᗮ ≃ₗᵢ[ℝ] Euc (n - m + 1) :=
  ((stdOrthonormalBasis ℝ (LinearMap.range W.1.toLinearMap)ᗮ).reindex
    (finCongr (finrank_orth_range hm1 hmn W))).repr

/-- Linear isometric identification of `orthSubspace W` with $\mathbb{R}^{(n - m + 1) + 1}$ that
preserves `timePart` and `‖spatialPart ·‖`. -/
def orthSubspaceIso {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1)) :
    ↥(orthSubspace W) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((n - m + 1) + 1)) where
  toFun p :=
    mkSpaceTime (spatialOrthIso hm1 hmn W
      ⟨spatialPart p.1, spatialPart_mem_orth_range_of_mem_orthSubspace p.2⟩) (timePart p.1)
  invFun q :=
    ⟨mkSpaceTime ((spatialOrthIso hm1 hmn W).symm (spatialPart q)).1 (timePart q),
      mkSpaceTime_mem_orthSubspace_of_mem_orth_range
        ((spatialOrthIso hm1 hmn W).symm (spatialPart q)).2 _⟩
  left_inv p := by
    ext1
    change mkSpaceTime ((spatialOrthIso hm1 hmn W).symm (spatialPart (mkSpaceTime _ _))).1
      (timePart (mkSpaceTime _ _)) = p.1
    rw [spatialPart_mkSpaceTime, timePart_mkSpaceTime, LinearIsometryEquiv.symm_apply_apply,
      mkSpaceTime_spatialPart_timePart]
  right_inv q := by
    change mkSpaceTime (spatialOrthIso hm1 hmn W
      ⟨spatialPart (mkSpaceTime _ _), _⟩) (timePart (mkSpaceTime _ _)) = q
    have hsp_eq : (⟨spatialPart (mkSpaceTime
        ((spatialOrthIso hm1 hmn W).symm (spatialPart q)).1 (timePart q)),
        spatialPart_mem_orth_range_of_mem_orthSubspace
          (mkSpaceTime_mem_orthSubspace_of_mem_orth_range
            ((spatialOrthIso hm1 hmn W).symm (spatialPart q)).2 (timePart q))⟩ :
        ↥(LinearMap.range W.1.toLinearMap)ᗮ) =
        (spatialOrthIso hm1 hmn W).symm (spatialPart q) := by
      ext1
      exact spatialPart_mkSpaceTime ((spatialOrthIso hm1 hmn W).symm (spatialPart q)).1 (timePart q)
    rw [hsp_eq, timePart_mkSpaceTime, LinearIsometryEquiv.apply_symm_apply,
      mkSpaceTime_spatialPart_timePart]
  map_add' p q := by
    have hsub : (⟨spatialPart (p.1 + q.1),
        spatialPart_mem_orth_range_of_mem_orthSubspace (p + q).2⟩ :
        ↥(LinearMap.range W.1.toLinearMap)ᗮ) =
        ⟨spatialPart p.1, spatialPart_mem_orth_range_of_mem_orthSubspace p.2⟩ +
          ⟨spatialPart q.1, spatialPart_mem_orth_range_of_mem_orthSubspace q.2⟩ := by
      ext1; exact map_add spatialPart p.1 q.1
    change mkSpaceTime (spatialOrthIso hm1 hmn W ⟨spatialPart (p.1 + q.1), _⟩)
      (timePart (p.1 + q.1)) = _
    rw [congrArg (spatialOrthIso hm1 hmn W) hsub, map_add, map_add, mkSpaceTime_add]
  map_smul' c p := by
    have hsub : (⟨spatialPart (c • p.1),
        spatialPart_mem_orth_range_of_mem_orthSubspace (c • p).2⟩ :
        ↥(LinearMap.range W.1.toLinearMap)ᗮ) =
        c • ⟨spatialPart p.1, spatialPart_mem_orth_range_of_mem_orthSubspace p.2⟩ := by
      ext1; exact map_smul spatialPart c p.1
    change mkSpaceTime (spatialOrthIso hm1 hmn W ⟨spatialPart (c • p.1), _⟩)
      (timePart (c • p.1)) = _
    rw [congrArg (spatialOrthIso hm1 hmn W) hsub, map_smul, map_smul, smul_eq_mul,
      mkSpaceTime_smul, RingHom.id_apply]
  norm_map' p := by
    have hp : (⟨spatialPart p.1, spatialPart_mem_orth_range_of_mem_orthSubspace p.2⟩ :
        ↥(LinearMap.range W.1.toLinearMap)ᗮ).1 = spatialPart p.1 := by rfl
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg p)]
    change ‖mkSpaceTime (spatialOrthIso hm1 hmn W
      ⟨spatialPart p.1, spatialPart_mem_orth_range_of_mem_orthSubspace p.2⟩) (timePart p.1)‖ ^ 2 =
      ‖p‖ ^ 2
    rw [norm_sq_eq_spatial_add_time, spatialPart_mkSpaceTime, timePart_mkSpaceTime,
      LinearIsometryEquiv.norm_map, ← Submodule.norm_coe, hp]
    exact (norm_sq_eq_spatial_add_time p.1).symm

/-- `timePart` is preserved by `orthSubspaceIso`. -/
@[simp]
theorem timePart_orthSubspaceIso {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (p : ↥(orthSubspace W)) :
    timePart (orthSubspaceIso hm1 hmn W p) = timePart p.1 := by
  change timePart (mkSpaceTime _ (timePart p.1)) = timePart p.1
  exact timePart_mkSpaceTime _ _

/-- `‖spatialPart ·‖` is preserved by `orthSubspaceIso`. -/
@[simp]
theorem norm_spatialPart_orthSubspaceIso {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (p : ↥(orthSubspace W)) :
    ‖spatialPart (orthSubspaceIso hm1 hmn W p)‖ = ‖spatialPart p.1‖ := by
  change ‖spatialPart (mkSpaceTime (spatialOrthIso hm1 hmn W
    ⟨spatialPart p.1, _⟩) (timePart p.1))‖ = ‖spatialPart p.1‖
  rw [spatialPart_mkSpaceTime, LinearIsometryEquiv.norm_map]
  rfl

/-- Constructs the $m$-plane orthogonal projection
$P_{W, e}(p) = P_W(p) + \langle e, p \rangle e$ from a horizontal $(m - 1)$-plane
$W \in G(\mathbb{R}^n, m - 1)$ and unit vector $e \in (W \times \{0\})^\perp \cap S^n$. -/
def planeFromPair {n m : ℕ} (hm : 1 ≤ m)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m :=
  ⟨(liftHorizontalProj W).1 + ContinuousLinearMap.smulRight (innerSL ℝ e.1.1) e.1.1, by
    let Q : Euc (n + 1) →L[ℝ] Euc (n + 1) :=
      ContinuousLinearMap.smulRight (innerSL ℝ e.1.1) e.1.1
    have he_norm : ‖e.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
    have he_sq : ⟪e.1.1, e.1.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
    have hQ_sa : IsSelfAdjoint Q := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro p q
      simp only [Q, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm p e.1.1, mul_comm]
    have hQ_idemp : IsIdempotentElem Q := by
      ext p : 1
      simp only [Q, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, he_sq, mul_one]
    have he_orth : (liftHorizontalProj W).1 e.1.1 = 0 := by
      have hW0 := mem_orthSubspace_iff.mp e.1.2
      simp [hW0]
    have hPQ : (liftHorizontalProj W).1.comp Q = 0 := by
      ext p : 1
      change (liftHorizontalProj W).1 (⟪e.1.1, p⟫_ℝ • e.1.1) = 0
      rw [map_smul, he_orth, smul_zero]
    have hQP : Q.comp (liftHorizontalProj W).1 = 0 := by
      ext p : 1
      have h0 : ⟪e.1.1, (liftHorizontalProj W).1 p⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp e.1.2 _ (LinearMap.mem_range_self _ p)
      change ⟪e.1.1, (liftHorizontalProj W).1 p⟫_ℝ • e.1.1 = 0
      rw [h0, zero_smul]
    have hQ_tr : LinearMap.trace ℝ (Euc (n + 1)) Q.toLinearMap = 1 := by
      have hQ_eq : Q.toLinearMap =
          (LinearMap.toSpanSingleton ℝ (Euc (n + 1)) e.1.1).comp (innerSL ℝ e.1.1).toLinearMap := by
        ext p : 1; simp [Q]
      have hid : (innerSL ℝ e.1.1).toLinearMap.comp
          (LinearMap.toSpanSingleton ℝ (Euc (n + 1)) e.1.1) = LinearMap.id := by
        ext : 1
        change ⟪e.1.1, (1 : ℝ) • e.1.1⟫_ℝ = 1
        rw [one_smul, he_sq]
      rw [hQ_eq, LinearMap.trace_comp_comm', hid, LinearMap.trace_id]
      simp
    refine ⟨(liftHorizontalProj W).2.1.add hQ_sa, ?_, ?_⟩
    · rw [IsIdempotentElem, add_mul, mul_add, mul_add, (liftHorizontalProj W).2.2.1.eq,
        hQ_idemp.eq]
      change (liftHorizontalProj W).1 + (liftHorizontalProj W).1.comp Q +
        (Q.comp (liftHorizontalProj W).1 + Q) = (liftHorizontalProj W).1 + Q
      rw [hPQ, hQP, add_zero, zero_add]
    · rw [ContinuousLinearMap.toLinearMap_add, map_add, (liftHorizontalProj W).2.2.2, hQ_tr]
      norm_cast; omega⟩

/-- Unfolding identity for `planeFromPair`. -/
theorem planeFromPair_def {n m : ℕ} (hm : 1 ≤ m)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1) :
    (planeFromPair hm W e).1 =
      (liftHorizontalProj W).1 + ContinuousLinearMap.smulRight (innerSL ℝ e.1.1) e.1.1 := by rfl

/-- Evaluation formula for `planeFromPair`. -/
@[simp, grind =]
theorem planeFromPair_apply {n m : ℕ} (hm : 1 ≤ m)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    (planeFromPair hm W e).1 p = (liftHorizontalProj W).1 p + ⟪e.1.1, p⟫_ℝ • e.1.1 := by rfl

/-- Action of `planeFromPair` on the vertical unit vector `verticalUnit n`. -/
theorem planeFromPair_apply_verticalUnit {n m : ℕ} (hm : 1 ≤ m)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1) :
    (planeFromPair hm W e).1 (verticalUnit n) = (timePart e.1.1) • e.1.1 := by
  simp [planeFromPair_apply]

/-- Norm of `(planeFromPair hm W e).1 (verticalUnit n)` equals `|timePart e.1.1|`. -/
theorem norm_planeFromPair_verticalUnit {n m : ℕ} (hm : 1 ≤ m)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1) :
    ‖(planeFromPair hm W e).1 (verticalUnit n)‖ = |timePart e.1.1| := by
  rw [planeFromPair_apply_verticalUnit, norm_smul, Real.norm_eq_abs,
    show ‖e.1.1‖ = 1 from mem_sphere_zero_iff_norm.mp e.2, mul_one]

/-- Identity `1 - ‖(planeFromPair hm W e).1 (verticalUnit n)‖ ^ 2 = ‖spatialPart e.1.1‖ ^ 2`. -/
theorem one_sub_norm_planeFromPair_verticalUnit_sq {n m : ℕ} (hm : 1 ≤ m)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1) :
    1 - ‖(planeFromPair hm W e).1 (verticalUnit n)‖ ^ 2 = ‖spatialPart e.1.1‖ ^ 2 := by
  have he_sq : ‖spatialPart e.1.1‖ ^ 2 + (timePart e.1.1) ^ 2 = 1 := by
    rw [← norm_sq_eq_spatial_add_time, show ‖e.1.1‖ = 1 from mem_sphere_zero_iff_norm.mp e.2,
      one_pow]
  rw [norm_planeFromPair_verticalUnit, sq_abs]
  linarith

/-- Continuity of `e ↦ planeFromPair hm W e` for fixed `W`. -/
@[continuity, fun_prop]
theorem continuous_planeFromPair {n m : ℕ} (hm : 1 ≤ m)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1)) :
    Continuous (planeFromPair hm W) := by
  refine Continuous.subtype_mk ?_ _
  have hval : Continuous fun e : sphere (0 : orthSubspace W) 1 ↦ e.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hlin : Continuous fun e : sphere (0 : orthSubspace W) 1 ↦ innerSL ℝ e.1.1 :=
    (innerSL ℝ : Euc (n + 1) →L[ℝ] Euc (n + 1) →L[ℝ] ℝ).continuous.comp hval
  exact continuous_const.add
    ((ContinuousLinearMap.smulRightL ℝ (Euc (n + 1)) (Euc (n + 1))).continuous₂.comp₂ hlin hval)

/-- Any $m$-plane $P \in G(n + 1, m)$ ($1 \le m$) with $0 < |P(e^v)| < 1$ arises canonically as
`planeFromPair hm W e` with `timePart e = |P(e^v)|`, `0 < ‖spatialPart e‖`, and
`‖spatialPart e‖ ^ 2 = 1 - |P(e^v)| ^ 2`. -/
theorem exists_planeFromPair_eq_of_norm_proj_verticalUnit_lt {n m : ℕ} (hm : 1 ≤ m)
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m}
    (h0 : 0 < ‖P.1 (verticalUnit n)‖) (h1 : ‖P.1 (verticalUnit n)‖ < 1) :
    ∃ (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
      (e : Metric.sphere (0 : orthSubspace W) 1),
      P = planeFromPair hm W e ∧
      timePart e.1.1 = ‖P.1 (verticalUnit n)‖ ∧
      0 < ‖spatialPart e.1.1‖ ∧
      ‖spatialPart e.1.1‖ ^ 2 = 1 - ‖P.1 (verticalUnit n)‖ ^ 2 := by
  let V : Submodule ℝ (Euc (n + 1)) := LinearMap.range P.1.toLinearMap
  have hV_nh : ¬ IsHorizontalSubspace V := fun hH ↦
    h0.ne' (by rw [apply_verticalUnit_eq_zero_of_isHorizontalSubspace P hH, norm_zero])
  let W_int : Submodule ℝ (Euc (n + 1)) := V ⊓ horizontalPlane n
  have hW_int_fin : Module.finrank ℝ W_int = m - 1 := by
    rw [finrank_inf_horizontalPlane_of_not_isHorizontalSubspace hV_nh,
      finrank_range_of_mem_projectionGrassmannian P.2]
  let W_sp : Submodule ℝ (Euc n) := W_int.map (spatialPart (n := n)).toLinearMap
  have hW_sp_fin : Module.finrank ℝ W_sp = m - 1 := by
    let f : W_int →ₗ[ℝ] Euc n := (spatialPart (n := n)).toLinearMap.comp W_int.subtype
    have hker : LinearMap.ker f = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨q, hq⟩ hq0
      have hsp0 : spatialPart q = 0 := hq0
      have htm0 : timePart q = 0 := mem_horizontalPlane_iff.mp hq.2
      ext1
      change q = 0
      rw [← mkSpaceTime_spatialPart_timePart q, hsp0, htm0, mkSpaceTime_zero]
    have hrange : LinearMap.range f = W_sp := by ext x; simp [f, W_sp]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker, finrank_bot, add_zero, hW_int_fin] at hrn
    exact hrn
  let W : Grass n (m - 1) :=
    ⟨W_sp.starProjection, starProjection_mem_projectionGrassmannian_iff.mpr hW_sp_fin⟩
  have hrange_lift : LinearMap.range (liftHorizontalProj W).1.toLinearMap = W_int := by
    ext q
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, liftHorizontalProj_apply]
    constructor
    · rintro ⟨p, rfl⟩
      have hmem : W.1 (spatialPart p) ∈ W_sp := by
        change W_sp.starProjection (spatialPart p) ∈ W_sp
        exact Submodule.starProjection_apply_mem _ _
      rcases hmem with ⟨w, hw, hwx⟩
      change spatialPart w = W.1 (spatialPart p) at hwx
      rw [← hwx, show mkSpaceTime (spatialPart w) 0 = w by
        conv_rhs => rw [← mkSpaceTime_spatialPart_timePart w, mem_horizontalPlane_iff.mp hw.2]]
      exact hw
    · intro hq
      refine ⟨q, ?_⟩
      have hsp_mem : spatialPart q ∈ W_sp := ⟨q, hq, rfl⟩
      have hW_fix : W.1 (spatialPart q) = spatialPart q :=
        (Submodule.starProjection_eq_self_iff (K := W_sp)).mpr hsp_mem
      rw [hW_fix]
      conv_rhs => rw [← mkSpaceTime_spatialPart_timePart q, mem_horizontalPlane_iff.mp hq.2]
  let e_vec : Euc (n + 1) := ‖P.1 (verticalUnit n)‖⁻¹ • P.1 (verticalUnit n)
  have he_norm : ‖e_vec‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp h0)
  have he_V : e_vec ∈ V := V.smul_mem _ (LinearMap.mem_range_self _ _)
  have he_orth : e_vec ∈ orthSubspace W := by
    rw [orthSubspace_def, hrange_lift, Submodule.mem_orthogonal]
    intro w hw
    have hw_V : P.1 w = w := (Submodule.starProjection_eq_self_iff (K := V)).mpr hw.1 |> fun h ↦ by
      rwa [starProjection_range_eq_self_of_mem_projectionGrassmannian P.2] at h
    have hinner : ⟪w, P.1 (verticalUnit n)⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, P.2.1.adjoint_eq, hw_V,
        inner_verticalUnit_right, mem_horizontalPlane_iff.mp hw.2]
    rw [real_inner_smul_right, hinner, mul_zero]
  let e : sphere (0 : orthSubspace W) 1 := ⟨⟨e_vec, he_orth⟩, by simpa⟩
  have htime : timePart e.1.1 = ‖P.1 (verticalUnit n)‖ := by
    have hPP : P.1 (P.1 (verticalUnit n)) = P.1 (verticalUnit n) := congr($(P.2.2.1.eq) _)
    have hinner : ⟪P.1 (verticalUnit n), verticalUnit n⟫_ℝ = ‖P.1 (verticalUnit n)‖ ^ 2 := by
      calc ⟪P.1 (verticalUnit n), verticalUnit n⟫_ℝ
          = ⟪P.1 (P.1 (verticalUnit n)), verticalUnit n⟫_ℝ := by rw [hPP]
        _ = ⟪P.1 (verticalUnit n), P.1 (verticalUnit n)⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, P.2.1.adjoint_eq]
        _ = ‖P.1 (verticalUnit n)‖ ^ 2 := real_inner_self_eq_norm_sq _
    change timePart e_vec = _
    rw [map_smul, smul_eq_mul, ← inner_verticalUnit_right, hinner, sq, ← mul_assoc,
      inv_mul_cancel₀ h0.ne', one_mul]
  have hrange_pair : LinearMap.range (planeFromPair hm W e).1.toLinearMap = V := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨p, rfl⟩
      change (liftHorizontalProj W).1 p + ⟪e.1.1, p⟫_ℝ • e.1.1 ∈ V
      have h1 : (liftHorizontalProj W).1 p ∈ W_int := by
        rw [← hrange_lift]; exact LinearMap.mem_range_self _ p
      exact V.add_mem h1.1 (V.smul_mem _ he_V)
    · rw [finrank_range_of_mem_projectionGrassmannian (planeFromPair hm W e).2,
        finrank_range_of_mem_projectionGrassmannian P.2]
  have hP_eq : P = planeFromPair hm W e := by
    apply Subtype.ext
    rw [← starProjection_range_eq_self_of_mem_projectionGrassmannian (planeFromPair hm W e).2,
      starProjection_congr_sub hrange_pair,
      starProjection_range_eq_self_of_mem_projectionGrassmannian P.2]
  have hsp_sq : ‖spatialPart e.1.1‖ ^ 2 = 1 - ‖P.1 (verticalUnit n)‖ ^ 2 := by
    have hnorm_eq := congrArg (fun R : Grass (n + 1) m ↦ ‖R.1 (verticalUnit n)‖) hP_eq
    rw [hnorm_eq, ← one_sub_norm_planeFromPair_verticalUnit_sq hm W e]
  have hsp_pos : 0 < ‖spatialPart e.1.1‖ := by
    have hsq_pos : 0 < ‖spatialPart e.1.1‖ ^ 2 := by
      rw [hsp_sq]
      nlinarith [norm_nonneg (P.1 (verticalUnit n)), h1]
    exact (sq_pos_iff.mp hsq_pos).symm.lt_of_le (norm_nonneg _)
  exact ⟨W, e, hP_eq, htime, hsp_pos, hsp_sq⟩

end BundleParameterization

end Papers.arxiv_2606_27191
