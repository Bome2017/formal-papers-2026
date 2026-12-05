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

public import Papers.arxiv_2606_27191.GrassmannianBundleEquiv

/-!
# Sublevel Measure Estimates on Bundle Planes

Inclusion and sublevel measure estimates for the sphere-bundle Grassmannian measure
$\lambda_{n+1, m}$ on open collars $G_c \subseteq G(n + 1, m)$ for $2 \le m \le n$ under standard
Lean axioms:

1. Pointwise projection bounds and sublevel collar inclusion `\eqref{incl}` for
   $\|P_{W, e}(p)\| < \delta$.
2. Euclidean-denominator sublevel estimate `\eqref{sigmaest}`:
   $\lambda_{n+1, m}(\{(W, e) \in G_c : \|P_{W, e}(p)\| < \delta\}) \lesssim
   \delta^\alpha |p|^{-1}$ for $\alpha < 2$ and $|p| < 1$.
3. Parabolic-denominator sublevel estimate `\eqref{sigmaest1}`:
   $\lambda_{n+1, m}(\{(W, e) \in G_c : \|P_{W, e}(p)\| < \delta\}) \lesssim \delta^\alpha
   \|p\|^{-2}$ for $\alpha < 2$ and $|p| < 1$ (and for $\|p\| < 1$).

## Main declarations

- `Papers.arxiv_2606_27191.parabolicNorm_planeFromPair_sq`,
  `Papers.arxiv_2606_27191.norm_proj_spatialPart_le_parabolicNorm_planeFromPair`,
  `Papers.arxiv_2606_27191.planeFromPair_mem_bundleCollar_iff`,
  `Papers.arxiv_2606_27191.planeFromPair_parabolicNorm_lt_bounds`,
  `Papers.arxiv_2606_27191.bundleCollar_sublevel_subset`: projection splitting and sublevel
  collar inclusion `\eqref{incl}`.
- `Papers.arxiv_2606_27191.bundleGrassmannianMeasure_parabolicNorm_lt_le`: sublevel measure
  estimate `\eqref{sigmaest}`.
- `Papers.arxiv_2606_27191.bundleGrassmannianMeasure_parabolicNorm_lt_le_parabolicNorm_sq`,
  `Papers.arxiv_2606_27191.bundleGrassmannianMeasure_parabolicNorm_lt_le_of_parabolicNorm_lt_one`
  : parabolic-denominator sublevel estimate `\eqref{sigmaest1}`.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`):
  - Section 5 (`\label{Projections onto general subspaces}`, `lines 496–582`): `\eqref{incl}`
    (`lines 501–511`), `\eqref{sigmaest}` (`lines 513–516, 521–581`), and `\eqref{sigmaest1}`
    (`lines 517–519`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Sph (d : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
private abbrev Grass (n m : ℕ) := projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m
local notation "σ[" d "]" =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

private lemma le_of_sq_le_sq_gps {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)

private lemma lt_one_of_two_mul_sq_lt_one {c : ℝ} (hcsq : 2 * c ^ 2 < 1) : c < 1 :=
  lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)

private lemma starProjection_congr_gps {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W₁ W₂ : Submodule ℝ E} (h : W₁ = W₂) :
    W₁.starProjection = W₂.starProjection := by
  subst h; rfl

private lemma ofReal_inv_le_mul_ofReal_inv {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K)
    (h : b ≤ K * a) :
    (ENNReal.ofReal a)⁻¹ ≤ ENNReal.ofReal K * (ENNReal.ofReal b)⁻¹ := by
  have h1 : a⁻¹ ≤ K * b⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ ha hb]
    linarith
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal h1

private lemma inner_orthSubspace_starProjection_right {n k : ℕ} {W : Grass n k}
    {e p : Euc (n + 1)} (he : e ∈ orthSubspace W) :
    ⟪e, (orthSubspace W).starProjection p⟫_ℝ = ⟪e, p⟫_ℝ := by
  calc ⟪e, (orthSubspace W).starProjection p⟫_ℝ
      = ⟪e, (orthSubspace W).starProjection.adjoint p⟫_ℝ := by
        rw [(isSelfAdjoint_starProjection _).adjoint_eq]
    _ = ⟪(orthSubspace W).starProjection e, p⟫_ℝ := ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪e, p⟫_ℝ := by rw [Submodule.starProjection_eq_self_iff.mpr he]

private lemma norm_liftHorizontalProj_eq {n k : ℕ} (W : Grass n k) (p : Euc (n + 1)) :
    ‖(liftHorizontalProj W).1 p‖ = ‖W.1 (spatialPart p)‖ := by
  refine le_antisymm (le_of_sq_le_sq_gps (norm_nonneg _) ?_)
    (le_of_sq_le_sq_gps (norm_nonneg _) ?_) <;>
  · rw [liftHorizontalProj_apply, norm_sq_eq_spatial_add_time, spatialPart_mkSpaceTime,
      timePart_mkSpaceTime, zero_pow two_ne_zero, add_zero]

private lemma continuous_parabolicNorm_proj {n m : ℕ} (p : Euc (n + 1)) :
    Continuous fun P : Grass (n + 1) m ↦ parabolicNorm (P.1 p) :=
  (continuous_parabolicNorm n).comp
    (isBoundedBilinearMap_apply.continuous.comp (continuous_subtype_val.prodMk continuous_const))

private lemma continuous_norm_orthCompl_apply {n k : ℕ} (x : Euc n) :
    Continuous fun W : Grass n k ↦ ‖W.1.orthCompl x‖ := by
  have hcomp : Continuous fun W : Grass n k ↦ W.1.orthCompl :=
    continuous_const.sub continuous_subtype_val
  exact (isBoundedBilinearMap_apply.continuous.comp (hcomp.prodMk continuous_const)).norm

private lemma measurableSet_sublevel_bundleCollar {n m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (p : Euc (n + 1)) (δ : ℝ) :
    MeasurableSet {P : Grass (n + 1) m | P ∈ bundleCollar n m c ∧ parabolicNorm (P.1 p) < δ} :=
  (measurableSet_bundleCollar hc).inter
    (isOpen_lt (continuous_parabolicNorm_proj p) continuous_const).measurableSet

private lemma norm_proj_sq_add_orthCompl_sq {n k : ℕ} (W : Grass n k) (x : Euc n) :
    ‖W.1 x‖ ^ 2 + ‖W.1.orthCompl x‖ ^ 2 = ‖x‖ ^ 2 := by
  have horth : ⟪W.1 x, W.1.orthCompl x⟫_ℝ = 0 := by
    have hcomp : W.1 (W.1.orthCompl x) = 0 := by
      have h := congr($(ContinuousLinearMap.comp_orthCompl_of_isIdempotentElem W.2.2.1) x)
      simpa using h
    rw [← ContinuousLinearMap.adjoint_inner_right, W.2.1.adjoint_eq, hcomp, inner_zero_right]
  have hsum : W.1 x + W.1.orthCompl x = x := congr($(ContinuousLinearMap.add_orthCompl W.1) x)
  have hsq := norm_add_sq_real (W.1 x) (W.1.orthCompl x)
  rw [hsum, horth, mul_zero, add_zero] at hsq
  exact hsq.symm

private lemma pythagoras_liftHorizontalProj_orthSubspace {n k : ℕ} (W : Grass n k)
    (p : Euc (n + 1)) :
    ‖(liftHorizontalProj W).1 p‖ ^ 2 + ‖(orthSubspace W).starProjection p‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [liftHorizontalProj_apply, norm_sq_eq_spatial_add_time, spatialPart_mkSpaceTime,
    timePart_mkSpaceTime, zero_pow two_ne_zero, add_zero, starProjection_orthSubspace_apply,
    norm_sq_eq_spatial_add_time, spatialPart_mkSpaceTime, timePart_mkSpaceTime,
    norm_sq_eq_spatial_add_time p]
  linarith [norm_proj_sq_add_orthCompl_sq W (spatialPart p)]

private lemma uniformSphereMeasure_orthSubspace_abs_inner_lt_le {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Grass n (m - 1)) (x : orthSubspace W) (r : ℝ), 0 < r →
      TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          {e : sphere (0 : orthSubspace W) 1 | |⟪(e : orthSubspace W), x⟫_ℝ| < r} ≤
        ENNReal.ofReal C * ENNReal.ofReal r * (ENNReal.ofReal ‖x‖)⁻¹ := by
  have hd : 1 ≤ Module.finrank ℝ (Euc ((n - m + 1) + 1)) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨C, hC, hsph⟩ := sphere_abs_inner_lt_le (E := Euc ((n - m + 1) + 1)) hd
  refine ⟨C, hC, fun W x r hr ↦ ?_⟩
  let Φ := orthSubspaceIso hm1 hmn W
  let mapΦ : sphere (0 : orthSubspace W) 1 → Sph ((n - m + 1) + 1) :=
    Subtype.map Φ fun _ h ↦ by simpa using h
  let T : Set (Sph ((n - m + 1) + 1)) := {e' | |⟪e'.1, Φ x⟫_ℝ| < r}
  have hT_meas : MeasurableSet T :=
    (isOpen_lt (continuous_abs.comp (continuous_subtype_val.inner continuous_const))
      continuous_const).measurableSet
  have hpre : {e : sphere (0 : orthSubspace W) 1 | |⟪(e : orthSubspace W), x⟫_ℝ| < r} =
      mapΦ ⁻¹' T := by
    ext e
    change |⟪(e : orthSubspace W), x⟫_ℝ| < r ↔ |⟪Φ e.1, Φ x⟫_ℝ| < r
    rw [Φ.inner_map_map]
  rw [hpre, ← Measure.map_apply (Φ.continuous.subtype_map _).measurable hT_meas,
    Φ.map_uniformSphereMeasure]
  simpa only [Φ.norm_map] using hsph (Φ x) r hr

private lemma rpow_two_mul_log_two_div_sq_le {α : ℝ} (hα : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → δ ^ 2 * Real.log (2 / δ ^ 2) ≤ C * δ ^ α := by
  let γ : ℝ := (2 - α) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let C : ℝ := γ⁻¹ * (2 : ℝ) ^ γ
  refine ⟨C, by positivity, fun {δ} hδ ↦ ?_⟩
  have hy : 0 < 2 / δ ^ 2 := by positivity
  have hlog : Real.log (2 / δ ^ 2) ≤ γ⁻¹ * (2 / δ ^ 2) ^ γ := by
    have h1 : Real.log ((2 / δ ^ 2) ^ γ) ≤ (2 / δ ^ 2) ^ γ := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy γ)]
    rw [Real.log_rpow hy] at h1
    exact (le_inv_mul_iff₀ hγ).mpr h1
  have hpow : (2 / δ ^ 2) ^ γ = (2 : ℝ) ^ γ * δ ^ (α - 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr (sq_nonneg δ)),
      Real.inv_rpow (sq_nonneg δ), ← Real.rpow_neg (sq_nonneg δ), ← Real.rpow_two δ,
      ← Real.rpow_mul hδ.le]
    congr 2; dsimp [γ]; ring
  calc δ ^ 2 * Real.log (2 / δ ^ 2)
      ≤ δ ^ 2 * (γ⁻¹ * (2 / δ ^ 2) ^ γ) := mul_le_mul_of_nonneg_left hlog (sq_nonneg δ)
    _ = C * (δ ^ (2 : ℝ) * δ ^ (α - 2)) := by
        rw [hpow, Real.rpow_two δ]; dsimp [C]; ring
    _ = C * δ ^ α := by rw [← Real.rpow_add hδ, show (2 : ℝ) + (α - 2) = α by ring]

/-! ### 1. Projection Splitting and Sublevel Collar Inclusion -/

section SublevelInclusion

/-- Squared parabolic norm decomposition for a bundle plane projection $P_{W, e}(p)$. -/
theorem parabolicNorm_planeFromPair_sq {n m : ℕ} (hm : 1 ≤ m)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicNorm ((planeFromPair hm W e).1 p) ^ 2 =
      ‖W.1 (spatialPart p)‖ ^ 2 + ‖⟪e.1.1, p⟫_ℝ • spatialPart e.1.1‖ ^ 2 +
        |⟪e.1.1, p⟫_ℝ * timePart e.1.1| := by
  have horth : ⟪W.1 (spatialPart p), ⟪e.1.1, p⟫_ℝ • spatialPart e.1.1⟫_ℝ = 0 := by
    have hmem : W.1 (spatialPart p) ∈ LinearMap.range W.1.toLinearMap :=
      LinearMap.mem_range_self _ _
    rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal hmem
      (spatialPart_mem_orth_range_of_mem_orthSubspace e.1.2), mul_zero]
  have hsp : spatialPart ((planeFromPair hm W e).1 p) =
      W.1 (spatialPart p) + ⟪e.1.1, p⟫_ℝ • spatialPart e.1.1 := by
    rw [planeFromPair_apply, map_add, map_smul, liftHorizontalProj_apply, spatialPart_mkSpaceTime]
  have htm : timePart ((planeFromPair hm W e).1 p) = ⟪e.1.1, p⟫_ℝ * timePart e.1.1 := by
    rw [planeFromPair_apply, map_add, map_smul, smul_eq_mul, liftHorizontalProj_apply,
      timePart_mkSpaceTime, zero_add]
  rw [parabolicNorm_sq, hsp, htm, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Horizontal projection norm `‖W.1 (spatialPart p)‖` is bounded above by the parabolic norm of
`planeFromPair hm W e p`. -/
theorem norm_proj_spatialPart_le_parabolicNorm_planeFromPair {n m : ℕ} (hm : 1 ≤ m)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖W.1 (spatialPart p)‖ ≤ parabolicNorm ((planeFromPair hm W e).1 p) := by
  refine le_of_sq_le_sq_gps (parabolicNorm_nonneg _) ?_
  rw [parabolicNorm_planeFromPair_sq]
  linarith [sq_nonneg ‖⟪e.1.1, p⟫_ℝ • spatialPart e.1.1‖,
    abs_nonneg (⟪e.1.1, p⟫_ℝ * timePart e.1.1)]

/-- Membership of `planeFromPair hm W e` in `bundleCollar n m c` is equivalent to the collar
bounds on `e`. -/
theorem planeFromPair_mem_bundleCollar_iff {n m : ℕ} (hm : 1 ≤ m) (c : ℝ)
    (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
    (e : Metric.sphere (0 : orthSubspace W) 1) :
    planeFromPair hm W e ∈ bundleCollar n m c ↔
      c < ‖spatialPart e.1.1‖ ∧ c < |timePart e.1.1| := by
  refine ⟨fun h ↦ ?_, fun ⟨hsp, htm⟩ ↦ (mem_bundleCollar_iff hm).mpr ⟨W, e, hsp, htm, rfl⟩⟩
  by_cases hc : 0 ≤ c
  · rw [bundleCollar_eq hm hc, mem_ofPred_eq, one_sub_norm_planeFromPair_verticalUnit_sq,
      norm_planeFromPair_verticalUnit] at h
    exact ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h.2, h.1⟩
  · push Not at hc
    exact ⟨hc.trans_le (norm_nonneg _), hc.trans_le (abs_nonneg _)⟩

/-- Pointwise bounds on `‖W.1 (spatialPart p)‖`, `‖(liftHorizontalProj W).1 p‖`, and
`|⟪e.1.1, p⟫_ℝ|` from `parabolicNorm ((planeFromPair hm W e).1 p) < δ`. -/
theorem planeFromPair_parabolicNorm_lt_bounds {n m : ℕ} (hm : 1 ≤ m) {c δ : ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδc : δ < c / 2)
    {W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1)}
    {e : Metric.sphere (0 : orthSubspace W) 1} (htm : c < |timePart e.1.1|)
    {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : parabolicNorm ((planeFromPair hm W e).1 p) < δ) :
    ‖W.1 (spatialPart p)‖ < δ ∧ ‖(liftHorizontalProj W).1 p‖ < 2 * δ ∧
      |⟪e.1.1, p⟫_ℝ| < δ ^ 2 / c ∧ |⟪e.1.1, p⟫_ℝ| < δ / 2 := by
  have hw_lt : ‖W.1 (spatialPart p)‖ < δ :=
    (norm_proj_spatialPart_le_parabolicNorm_planeFromPair hm W e p).trans_lt hp
  have hlift_lt : ‖(liftHorizontalProj W).1 p‖ < 2 * δ := by
    rw [norm_liftHorizontalProj_eq]; linarith
  have hinner_prod : |⟪e.1.1, p⟫_ℝ| * |timePart e.1.1| < δ ^ 2 := by
    have htm_eq : timePart ((planeFromPair hm W e).1 p) = ⟪e.1.1, p⟫_ℝ * timePart e.1.1 := by
      rw [planeFromPair_apply, map_add, map_smul, smul_eq_mul, liftHorizontalProj_apply,
        timePart_mkSpaceTime, zero_add]
    rw [← abs_mul, ← htm_eq]
    exact (abs_timePart_le_parabolicNorm_sq _).trans_lt
      (pow_lt_pow_left₀ hp (parabolicNorm_nonneg _) two_ne_zero)
  have hinner_lt : |⟪e.1.1, p⟫_ℝ| < δ ^ 2 / c := by
    rw [lt_div_iff₀ hc]
    exact (mul_le_mul_of_nonneg_left htm.le (abs_nonneg _)).trans_lt hinner_prod
  have hinner_half : |⟪e.1.1, p⟫_ℝ| < δ / 2 := by
    refine hinner_lt.trans ?_
    rw [div_lt_iff₀ hc]
    calc δ ^ 2 = δ * δ := sq δ
      _ < δ * (c / 2) := mul_lt_mul_of_pos_left hδc hδ0
      _ = δ / 2 * c := by ring
  exact ⟨hw_lt, hlift_lt, hinner_lt, hinner_half⟩

/-- Sublevel collar inclusion `\eqref{incl}` for $0 < \delta < c / 2$. -/
theorem bundleCollar_sublevel_subset {n m : ℕ} (hm : 1 ≤ m) {c δ : ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδc : δ < c / 2) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} ⊆
      {P | ∃ (W : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (m - 1))
        (e : Metric.sphere (0 : orthSubspace W) 1),
        c < ‖spatialPart e.1.1‖ ∧ c < |timePart e.1.1| ∧ P = planeFromPair hm W e ∧
          ‖(liftHorizontalProj W).1 p‖ < 2 * δ ∧ |⟪e.1.1, p⟫_ℝ| < δ ^ 2 / c} := by
  rintro P ⟨hcol, hp⟩
  obtain ⟨W, e, hsp, htm, rfl⟩ := (mem_bundleCollar_iff hm).mp hcol
  have hb := planeFromPair_parabolicNorm_lt_bounds hm hc hδ0 hδc htm hp
  exact ⟨W, e, hsp, htm, rfl, hb.2.1, hb.2.2.1⟩

end SublevelInclusion

/-! ### 2. Sublevel Measure Estimates `\eqref{sigmaest}` and `\eqref{sigmaest1}` -/

section SublevelMeasure

private def collarSublevelFiber {n m : ℕ} (hm : 1 ≤ m) (c : ℝ) (p : Euc (n + 1)) (δ : ℝ)
    (W : Grass n (m - 1)) : Set (sphere (0 : orthSubspace W) 1) :=
  {e | planeFromPair hm W e ∈ bundleCollar n m c ∧ parabolicNorm ((planeFromPair hm W e).1 p) < δ}

private lemma lintegral_collarSublevelFiber_eq {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {c : ℝ} (hc : 0 < c) (p : Euc (n + 1)) (δ : ℝ) :
    bundleGrassmannianMeasure n m hm2 hmn
        {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} =
      ∫⁻ W : Grass n (m - 1),
        TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber (by omega) c p δ W)
        ∂(grassmannianMeasure n (m - 1) (by omega)) :=
  bundleGrassmannianMeasure_apply hm2 hmn (measurableSet_sublevel_bundleCollar hc.le p δ)

private lemma uniformSphereMeasure_collarSublevelFiber_le {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Grass n (m - 1)) (p : Euc (n + 1)) (δ : ℝ),
      0 < δ → δ < c / 2 →
        TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
            (collarSublevelFiber hm1 c p δ W) ≤
          ENNReal.ofReal (C / c) * ENNReal.ofReal (δ ^ 2) *
            (ENNReal.ofReal ‖(orthSubspace W).starProjection p‖)⁻¹ := by
  obtain ⟨Csph, hCsph, hsph⟩ := uniformSphereMeasure_orthSubspace_abs_inner_lt_le hm1 hmn
  refine ⟨Csph, hCsph, fun W p δ hδ0 hδc ↦ ?_⟩
  let xW : orthSubspace W :=
    ⟨(orthSubspace W).starProjection p, Submodule.starProjection_apply_mem _ _⟩
  have hsub : collarSublevelFiber hm1 c p δ W ⊆
      {e : sphere (0 : orthSubspace W) 1 | |⟪(e : orthSubspace W), xW⟫_ℝ| < δ ^ 2 / c} := by
    intro e ⟨he_col, he_par⟩
    have htm : c < |timePart e.1.1| :=
      ((planeFromPair_mem_bundleCollar_iff hm1 c W e).mp he_col).2
    have hb := planeFromPair_parabolicNorm_lt_bounds hm1 hc hδ0 hδc htm he_par
    have hinner_eq : ⟪(e : orthSubspace W), xW⟫_ℝ = ⟪e.1.1, p⟫_ℝ :=
      inner_orthSubspace_starProjection_right e.1.2
    simpa only [mem_ofPred_eq, hinner_eq] using hb.2.2.1
  have hconst : ENNReal.ofReal Csph * ENNReal.ofReal (δ ^ 2 / c) =
      ENNReal.ofReal (Csph / c) * ENNReal.ofReal (δ ^ 2) := by
    rw [← ENNReal.ofReal_mul hCsph.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  calc TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber hm1 c p δ W)
      ≤ TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          {e : sphere (0 : orthSubspace W) 1 | |⟪(e : orthSubspace W), xW⟫_ℝ| < δ ^ 2 / c} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal Csph * ENNReal.ofReal (δ ^ 2 / c) * (ENNReal.ofReal ‖xW‖)⁻¹ :=
        hsph W xW (δ ^ 2 / c) (by positivity)
    _ = ENNReal.ofReal (Csph / c) * ENNReal.ofReal (δ ^ 2) *
          (ENNReal.ofReal ‖(orthSubspace W).starProjection p‖)⁻¹ := by
        rw [hconst]; rfl

private lemma norm_orthSubspace_starProjection_add_le {n k : ℕ} (W : Grass n k)
    (p : Euc (n + 1)) :
    ‖W.1.orthCompl (spatialPart p)‖ + |timePart p| ≤ 2 * ‖(orthSubspace W).starProjection p‖ := by
  have h1 : ‖W.1.orthCompl (spatialPart p)‖ ≤ ‖(orthSubspace W).starProjection p‖ := by
    refine le_of_sq_le_sq_gps (norm_nonneg _) ?_
    rw [starProjection_orthSubspace_apply, norm_sq_eq_spatial_add_time, spatialPart_mkSpaceTime,
      timePart_mkSpaceTime]
    linarith [sq_nonneg (timePart p)]
  have h2 : |timePart p| ≤ ‖(orthSubspace W).starProjection p‖ := by
    refine le_of_sq_le_sq_gps (norm_nonneg _) ?_
    rw [starProjection_orthSubspace_apply, norm_sq_eq_spatial_add_time, spatialPart_mkSpaceTime,
      timePart_mkSpaceTime, sq_abs]
    linarith [sq_nonneg ‖W.1.orthCompl (spatialPart p)‖]
  linarith

private lemma rpow_two_le_of_lt_one {α δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : α < 2) :
    δ ^ 2 ≤ δ ^ α := by
  simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le hα.le

private lemma bundleGrassmannianMeasure_case_two_mul_lt {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {c α : ℝ} (hc : 0 < c) (hcsq : 2 * c ^ 2 < 1) (hα : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Euc (n + 1)) (δ : ℝ),
      0 < δ → δ < c / 2 → 2 * δ < ‖p‖ →
        bundleGrassmannianMeasure n m hm2 hmn
            {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} ≤
          ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
  obtain ⟨Csph, hCsph, hfib⟩ :=
    uniformSphereMeasure_collarSublevelFiber_le (n := n) (by omega) hmn hc
  have hc1 := lt_one_of_two_mul_sq_lt_one hcsq
  refine ⟨2 * (Csph / c), by positivity, fun p δ hδ0 hδc hp_gt ↦ ?_⟩
  have hδ1 : δ < 1 := hδc.trans (by linarith)
  have hnp : 0 < ‖p‖ := by linarith
  rw [lintegral_collarSublevelFiber_eq hm2 hmn hc p δ]
  have hfiber : ∀ W : Grass n (m - 1),
      TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber (by omega) c p δ W) ≤
        ENNReal.ofReal (2 * (Csph / c)) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
    intro W
    rcases (collarSublevelFiber (by omega) c p δ W).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · simp [hemp]
    have hw_lt : ‖(liftHorizontalProj W).1 p‖ < δ := by
      rw [norm_liftHorizontalProj_eq]
      exact (norm_proj_spatialPart_le_parabolicNorm_planeFromPair (by omega) W e₀ p).trans_lt
        he₀.2
    have hproj_gt : ‖p‖ / 2 < ‖(orthSubspace W).starProjection p‖ := by
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      have hpy := pythagoras_liftHorizontalProj_orthSubspace W p
      have hwsq : ‖(liftHorizontalProj W).1 p‖ ^ 2 < (‖p‖ / 2) ^ 2 :=
        pow_lt_pow_left₀ (hw_lt.trans (by linarith)) (norm_nonneg _) two_ne_zero
      nlinarith [sq_nonneg ‖p‖]
    have hinv_le : (ENNReal.ofReal ‖(orthSubspace W).starProjection p‖)⁻¹ ≤
        ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹ :=
      ofReal_inv_le_mul_ofReal_inv (by linarith) hnp zero_le_two (by linarith)
    have hδα := ENNReal.ofReal_le_ofReal (rpow_two_le_of_lt_one hδ0 hδ1 hα)
    have hconst : ENNReal.ofReal (Csph / c) * ENNReal.ofReal (δ ^ α) *
          (ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹) =
        ENNReal.ofReal (2 * (Csph / c)) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
      calc ENNReal.ofReal (Csph / c) * ENNReal.ofReal (δ ^ α) *
            (ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹)
          = (ENNReal.ofReal 2 * ENNReal.ofReal (Csph / c)) *
              ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by ac_rfl
        _ = ENNReal.ofReal (2 * (Csph / c)) * ENNReal.ofReal (δ ^ α) *
              (ENNReal.ofReal ‖p‖)⁻¹ := by rw [← ENNReal.ofReal_mul zero_le_two]
    calc TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
            (collarSublevelFiber (by omega) c p δ W)
        ≤ ENNReal.ofReal (Csph / c) * ENNReal.ofReal (δ ^ 2) *
            (ENNReal.ofReal ‖(orthSubspace W).starProjection p‖)⁻¹ :=
          hfib W p δ hδ0 hδc
      _ ≤ ENNReal.ofReal (Csph / c) * ENNReal.ofReal (δ ^ α) *
            (ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹) := by gcongr
      _ = ENNReal.ofReal (2 * (Csph / c)) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ :=
          hconst
  calc ∫⁻ W : Grass n (m - 1), TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber (by omega) c p δ W) ∂(grassmannianMeasure n (m - 1) (by omega))
      ≤ ∫⁻ _W : Grass n (m - 1),
          ENNReal.ofReal (2 * (Csph / c)) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹
          ∂(grassmannianMeasure n (m - 1) (by omega)) := lintegral_mono hfiber
    _ = ENNReal.ofReal (2 * (Csph / c)) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
        simp

private lemma bundleGrassmannianMeasure_case_time_ge {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {c α : ℝ} (hc : 0 < c) (hcsq : 2 * c ^ 2 < 1) (hα : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Euc (n + 1)) (δ : ℝ),
      0 < δ → δ < c / 2 → δ ^ 2 ≤ ‖p‖ → ‖p‖ ≤ 2 * δ → δ ^ 3 ≤ |timePart p| →
        bundleGrassmannianMeasure n m hm2 hmn
            {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} ≤
          ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
  obtain ⟨Csph, hCsph, hfib⟩ :=
    uniformSphereMeasure_collarSublevelFiber_le (n := n) (by omega) hmn hc
  obtain ⟨Cg1, hCg1, hg1⟩ :=
    gamma1_inv_norm_proj_add_le (n := n) (k := n - (m - 1)) (by omega) (by omega)
  obtain ⟨Clog, hClog, hlog_bound⟩ := rpow_two_mul_log_two_div_sq_le hα
  have hc1 := lt_one_of_two_mul_sq_lt_one hcsq
  let K : ℝ := 2 * (Csph / c)
  let C : ℝ := max (3 * K) (2 * K * Cg1 * Clog)
  refine ⟨C, by positivity, fun p δ hδ0 hδc hp_lo hp_hi htp ↦ ?_⟩
  have hδ1 : δ < 1 := hδc.trans (by linarith)
  have hnp : 0 < ‖p‖ := lt_of_lt_of_le (sq_pos_of_pos hδ0) hp_lo
  have htp_pos : 0 < |timePart p| := lt_of_lt_of_le (pow_pos hδ0 3) htp
  rw [lintegral_collarSublevelFiber_eq hm2 hmn hc p δ]
  have hfiber : ∀ W : Grass n (m - 1),
      TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber (by omega) c p δ W) ≤
        (ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2)) *
          (ENNReal.ofReal (‖W.1.orthCompl (spatialPart p)‖ + |timePart p|))⁻¹ := by
    intro W
    have hsum_le := norm_orthSubspace_starProjection_add_le W p
    have hsum_pos : 0 < ‖W.1.orthCompl (spatialPart p)‖ + |timePart p| :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) htp_pos
    have hinv_le : (ENNReal.ofReal ‖(orthSubspace W).starProjection p‖)⁻¹ ≤
        ENNReal.ofReal 2 * (ENNReal.ofReal (‖W.1.orthCompl (spatialPart p)‖ + |timePart p|))⁻¹ :=
      ofReal_inv_le_mul_ofReal_inv (by linarith) hsum_pos zero_le_two hsum_le
    have hconst : ENNReal.ofReal (Csph / c) * ENNReal.ofReal (δ ^ 2) *
          (ENNReal.ofReal 2 *
            (ENNReal.ofReal (‖W.1.orthCompl (spatialPart p)‖ + |timePart p|))⁻¹) =
        (ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2)) *
          (ENNReal.ofReal (‖W.1.orthCompl (spatialPart p)‖ + |timePart p|))⁻¹ := by
      calc ENNReal.ofReal (Csph / c) * ENNReal.ofReal (δ ^ 2) *
            (ENNReal.ofReal 2 *
              (ENNReal.ofReal (‖W.1.orthCompl (spatialPart p)‖ + |timePart p|))⁻¹)
          = (ENNReal.ofReal 2 * ENNReal.ofReal (Csph / c)) * ENNReal.ofReal (δ ^ 2) *
              (ENNReal.ofReal (‖W.1.orthCompl (spatialPart p)‖ + |timePart p|))⁻¹ := by ac_rfl
        _ = (ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2)) *
              (ENNReal.ofReal (‖W.1.orthCompl (spatialPart p)‖ + |timePart p|))⁻¹ := by
            rw [← ENNReal.ofReal_mul zero_le_two]
    calc TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
            (collarSublevelFiber (by omega) c p δ W)
        ≤ ENNReal.ofReal (Csph / c) * ENNReal.ofReal (δ ^ 2) *
            (ENNReal.ofReal ‖(orthSubspace W).starProjection p‖)⁻¹ :=
          hfib W p δ hδ0 hδc
      _ ≤ ENNReal.ofReal (Csph / c) * ENNReal.ofReal (δ ^ 2) *
            (ENNReal.ofReal 2 *
              (ENNReal.ofReal (‖W.1.orthCompl (spatialPart p)‖ + |timePart p|))⁻¹) := by gcongr
      _ = (ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2)) *
            (ENNReal.ofReal (‖W.1.orthCompl (spatialPart p)‖ + |timePart p|))⁻¹ := hconst
  have hm_int : Measurable fun W : Grass n (m - 1) ↦
      (ENNReal.ofReal (‖W.1.orthCompl (spatialPart p)‖ + |timePart p|))⁻¹ :=
    (ENNReal.measurable_ofReal.comp
      ((continuous_norm_orthCompl_apply (spatialPart p)).add continuous_const).measurable).inv
  have hlint_le : ∫⁻ W : Grass n (m - 1),
        TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber (by omega) c p δ W) ∂(grassmannianMeasure n (m - 1) (by omega)) ≤
      ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2) *
        ∫⁻ V : Grass n (n - (m - 1)),
          (ENNReal.ofReal (‖V.1 (spatialPart p)‖ + |timePart p|))⁻¹
          ∂(grassmannianMeasure n (n - (m - 1)) (Nat.sub_le n (m - 1))) := by
    refine (lintegral_mono hfiber).trans_eq ?_
    rw [lintegral_const_mul _ hm_int]
    congr 1
    exact lintegral_grassmannianMeasure_orthCompl (n := n) (m := m - 1) (by omega)
      (fun A ↦ (ENNReal.ofReal (‖A (spatialPart p)‖ + |timePart p|))⁻¹)
  refine hlint_le.trans ?_
  by_cases hxt : ‖spatialPart p‖ ≤ 2 * |timePart p|
  · have hp_le_3t : ‖p‖ ≤ 3 * |timePart p| := by
      refine le_of_sq_le_sq_gps (by positivity) ?_
      rw [norm_sq_eq_spatial_add_time, ← sq_abs (timePart p)]
      have hsq : ‖spatialPart p‖ ^ 2 ≤ (2 * |timePart p|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxt 2
      nlinarith [abs_nonneg (timePart p)]
    have hV_le : ∀ V : Grass n (n - (m - 1)),
        (ENNReal.ofReal (‖V.1 (spatialPart p)‖ + |timePart p|))⁻¹ ≤
          ENNReal.ofReal 3 * (ENNReal.ofReal ‖p‖)⁻¹ := fun V ↦
      ofReal_inv_le_mul_ofReal_inv (add_pos_of_nonneg_of_pos (norm_nonneg _) htp_pos) hnp
        zero_le_three (by linarith [norm_nonneg (V.1 (spatialPart p))])
    have hV_int : ∫⁻ V : Grass n (n - (m - 1)),
          (ENNReal.ofReal (‖V.1 (spatialPart p)‖ + |timePart p|))⁻¹
          ∂(grassmannianMeasure n (n - (m - 1)) (Nat.sub_le n (m - 1))) ≤
        ENNReal.ofReal 3 * (ENNReal.ofReal ‖p‖)⁻¹ := by
      calc ∫⁻ V : Grass n (n - (m - 1)),
            (ENNReal.ofReal (‖V.1 (spatialPart p)‖ + |timePart p|))⁻¹
            ∂(grassmannianMeasure n (n - (m - 1)) (Nat.sub_le n (m - 1)))
          ≤ ∫⁻ _V : Grass n (n - (m - 1)), ENNReal.ofReal 3 * (ENNReal.ofReal ‖p‖)⁻¹
            ∂(grassmannianMeasure n (n - (m - 1)) (Nat.sub_le n (m - 1))) := lintegral_mono hV_le
        _ = ENNReal.ofReal 3 * (ENNReal.ofReal ‖p‖)⁻¹ := by simp
    have hδα := ENNReal.ofReal_le_ofReal (rpow_two_le_of_lt_one hδ0 hδ1 hα)
    have hK3 : 3 * K ≤ C := le_max_left _ _
    have hconst : ENNReal.ofReal K * ENNReal.ofReal (δ ^ α) *
          (ENNReal.ofReal 3 * (ENNReal.ofReal ‖p‖)⁻¹) =
        ENNReal.ofReal (3 * K) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
      calc ENNReal.ofReal K * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal 3 * (ENNReal.ofReal ‖p‖)⁻¹)
          = (ENNReal.ofReal 3 * ENNReal.ofReal K) * ENNReal.ofReal (δ ^ α) *
              (ENNReal.ofReal ‖p‖)⁻¹ := by ac_rfl
        _ = ENNReal.ofReal (3 * K) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
            rw [← ENNReal.ofReal_mul zero_le_three]
    calc ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2) *
          ∫⁻ V : Grass n (n - (m - 1)),
            (ENNReal.ofReal (‖V.1 (spatialPart p)‖ + |timePart p|))⁻¹
            ∂(grassmannianMeasure n (n - (m - 1)) (Nat.sub_le n (m - 1)))
        ≤ ENNReal.ofReal K * ENNReal.ofReal (δ ^ α) *
            (ENNReal.ofReal 3 * (ENNReal.ofReal ‖p‖)⁻¹) := by gcongr
      _ = ENNReal.ofReal (3 * K) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := hconst
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by gcongr
  · push Not at hxt
    have htx : |timePart p| < ‖spatialPart p‖ / 2 := by linarith
    have hnx : 0 < ‖spatialPart p‖ := by linarith
    have hV_int := hg1 (spatialPart p) |timePart p| htp_pos htx
    have hp_le_2x : ‖p‖ ≤ 2 * ‖spatialPart p‖ := by
      refine le_of_sq_le_sq_gps (by positivity) ?_
      rw [norm_sq_eq_spatial_add_time, ← sq_abs (timePart p)]
      have hsq : |timePart p| ^ 2 ≤ (‖spatialPart p‖ / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) htx.le 2
      nlinarith [sq_nonneg ‖spatialPart p‖]
    have hx_inv : ‖spatialPart p‖⁻¹ ≤ 2 * ‖p‖⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hnx hnp]
      linarith
    have hxt_le : ‖spatialPart p‖ / |timePart p| ≤ 2 / δ ^ 2 := by
      have hx_le_2δ : ‖spatialPart p‖ ≤ 2 * δ := (norm_spatialPart_le p).trans hp_hi
      calc ‖spatialPart p‖ / |timePart p|
          ≤ (2 * δ) / δ ^ 3 := div_le_div₀ (by positivity) hx_le_2δ (by positivity) htp
        _ = 2 / δ ^ 2 := by field_simp
    have hlog_pos : 0 < Real.log (‖spatialPart p‖ / |timePart p|) :=
      Real.log_pos ((one_lt_div htp_pos).mpr (by linarith))
    have hlog_le : Real.log (‖spatialPart p‖ / |timePart p|) ≤ Real.log (2 / δ ^ 2) :=
      Real.log_le_log (by positivity) hxt_le
    have hprod_le : K * δ ^ 2 * (Cg1 * ‖spatialPart p‖⁻¹ *
        Real.log (‖spatialPart p‖ / |timePart p|)) ≤ C * δ ^ α * ‖p‖⁻¹ := by
      have h1 : K * Cg1 * ‖spatialPart p‖⁻¹ *
          (δ ^ 2 * Real.log (‖spatialPart p‖ / |timePart p|)) ≤
          K * Cg1 * (2 * ‖p‖⁻¹) * (Clog * δ ^ α) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hx_inv (by positivity))
          ((mul_le_mul_of_nonneg_left hlog_le (sq_nonneg δ)).trans (hlog_bound hδ0))
          (mul_nonneg (sq_nonneg δ) hlog_pos.le) (by positivity)
      have hKC : 2 * K * Cg1 * Clog ≤ C := le_max_right _ _
      have hδα_pos : 0 ≤ δ ^ α := (Real.rpow_pos_of_pos hδ0 α).le
      calc K * δ ^ 2 * (Cg1 * ‖spatialPart p‖⁻¹ * Real.log (‖spatialPart p‖ / |timePart p|))
          = K * Cg1 * ‖spatialPart p‖⁻¹ *
              (δ ^ 2 * Real.log (‖spatialPart p‖ / |timePart p|)) := by ring
        _ ≤ K * Cg1 * (2 * ‖p‖⁻¹) * (Clog * δ ^ α) := h1
        _ = (2 * K * Cg1 * Clog) * δ ^ α * ‖p‖⁻¹ := by ring
        _ ≤ C * δ ^ α * ‖p‖⁻¹ := by gcongr
    calc ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2) *
          ∫⁻ V : Grass n (n - (m - 1)),
            (ENNReal.ofReal (‖V.1 (spatialPart p)‖ + |timePart p|))⁻¹
            ∂(grassmannianMeasure n (n - (m - 1)) (Nat.sub_le n (m - 1)))
        ≤ ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2) *
            ENNReal.ofReal (Cg1 * ‖spatialPart p‖⁻¹ *
              Real.log (‖spatialPart p‖ / |timePart p|)) := by gcongr
      _ = ENNReal.ofReal (K * δ ^ 2 *
            (Cg1 * ‖spatialPart p‖⁻¹ * Real.log (‖spatialPart p‖ / |timePart p|))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (C * δ ^ α * ‖p‖⁻¹) := ENNReal.ofReal_le_ofReal hprod_le
      _ = ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos hnp]

private lemma norm_spatialPart_gt_half_and_abs_inner_spatialPart_lt {n m : ℕ} (hm1 : 1 ≤ m)
    {c δ : ℝ} (hc : 0 < c) (hcsq : 2 * c ^ 2 < 1) (hδ0 : 0 < δ) (hδc : δ < c / 2)
    {p : Euc (n + 1)} (hp_lo : δ ^ 2 ≤ ‖p‖) (htp : |timePart p| < δ ^ 3) :
    ‖p‖ / 2 < ‖spatialPart p‖ ∧
      ∀ (W : Grass n (m - 1)) (e : sphere (0 : orthSubspace W) 1),
        planeFromPair hm1 W e ∈ bundleCollar n m c →
          parabolicNorm ((planeFromPair hm1 W e).1 p) < δ →
            |⟪spatialPart e.1.1, spatialPart p⟫_ℝ| < 2 * δ ^ 2 / c := by
  have hc1 := lt_one_of_two_mul_sq_lt_one hcsq
  have hδ_half : δ < 1 / 2 := hδc.trans (by linarith)
  have hsp_gt : ‖p‖ / 2 < ‖spatialPart p‖ := by
    have ht_lt : |timePart p| < ‖p‖ / 2 := by
      have hδ3 : δ ^ 3 < δ ^ 2 / 2 := by
        calc δ ^ 3 = δ * δ ^ 2 := by ring
          _ < (1 / 2) * δ ^ 2 := mul_lt_mul_of_pos_right hδ_half (sq_pos_of_pos hδ0)
          _ = δ ^ 2 / 2 := by ring
      linarith
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have hnsq := norm_sq_eq_spatial_add_time p
    have htsq : (timePart p) ^ 2 < (‖p‖ / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ ht_lt (abs_nonneg _) two_ne_zero
    nlinarith [sq_nonneg ‖p‖]
  refine ⟨hsp_gt, fun W e he_col he_par ↦ ?_⟩
  have htm : c < |timePart e.1.1| :=
    ((planeFromPair_mem_bundleCollar_iff hm1 c W e).mp he_col).2
  have hb := planeFromPair_parabolicNorm_lt_bounds hm1 hc hδ0 hδc htm he_par
  have hinner_eq :
      ⟪e.1.1, p⟫_ℝ = ⟪spatialPart e.1.1, spatialPart p⟫_ℝ + timePart e.1.1 * timePart p :=
    inner_eq_spatial_add_time _ _
  have he2_le : |timePart e.1.1| ≤ 1 :=
    (abs_timePart_le e.1.1).trans_eq (mem_sphere_zero_iff_norm.mp e.2)
  have hδ3_lt : δ ^ 3 < δ ^ 2 / c := by
    rw [lt_div_iff₀ hc]
    calc δ ^ 3 * c = δ ^ 2 * (δ * c) := by ring
      _ < δ ^ 2 * 1 := mul_lt_mul_of_pos_left (by nlinarith) (sq_pos_of_pos hδ0)
      _ = δ ^ 2 := mul_one _
  have hprod : |timePart e.1.1 * timePart p| < δ ^ 2 / c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) he2_le).trans_lt (htp.trans hδ3_lt)
  have hsub_eq :
      ⟪spatialPart e.1.1, spatialPart p⟫_ℝ = ⟪e.1.1, p⟫_ℝ - timePart e.1.1 * timePart p := by
    linarith
  calc |⟪spatialPart e.1.1, spatialPart p⟫_ℝ|
      ≤ |⟪e.1.1, p⟫_ℝ| + |timePart e.1.1 * timePart p| := by
        rw [hsub_eq]; exact abs_sub _ _
    _ < δ ^ 2 / c + δ ^ 2 / c := add_lt_add hb.2.2.1 hprod
    _ = 2 * δ ^ 2 / c := by ring

private lemma bundleGrassmannianMeasure_case_time_lt_eq {n : ℕ} (hn2 : 2 ≤ n)
    {c α : ℝ} (hc : 0 < c) (hcsq : 2 * c ^ 2 < 1) (hα : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Euc (n + 1)) (δ : ℝ),
      0 < δ → δ < c / 2 → δ ^ 2 ≤ ‖p‖ → |timePart p| < δ ^ 3 →
        bundleGrassmannianMeasure n n hn2 le_rfl
            {P ∈ bundleCollar n n c | parabolicNorm (P.1 p) < δ} ≤
          ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
  obtain ⟨C1, hC1, hg1⟩ := grassmannian_norm_proj_lt_le (n := n) (m := 1) (by omega)
  have hc1 := lt_one_of_two_mul_sq_lt_one hcsq
  refine ⟨4 * C1 / c ^ 2, by positivity, fun p δ hδ0 hδc hp_lo htp ↦ ?_⟩
  have hδ1 : δ < 1 := hδc.trans (by linarith)
  have hnp : 0 < ‖p‖ := lt_of_lt_of_le (sq_pos_of_pos hδ0) hp_lo
  obtain ⟨hsp_gt, hinner_sp⟩ :=
    norm_spatialPart_gt_half_and_abs_inner_spatialPart_lt (n := n) (m := n) (by omega) hc hcsq
      hδ0 hδc hp_lo htp
  rw [lintegral_collarSublevelFiber_eq hn2 le_rfl hc p δ]
  let r : ℝ := 2 * δ ^ 2 / c ^ 2
  have hr_pos : 0 < r := by positivity
  let F : Set (Grass n (n - 1)) := {W | ‖W.1.orthCompl (spatialPart p)‖ < r}
  have hF_meas : MeasurableSet F :=
    (isOpen_lt (continuous_norm_orthCompl_apply (spatialPart p)) continuous_const).measurableSet
  have hfiber : ∀ W : Grass n (n - 1),
      TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber (by omega) c p δ W) ≤ F.indicator 1 W := by
    intro W
    have hnt_W : Nontrivial (orthSubspace W) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_orthSubspace (by omega) W]; omega)
    rcases (collarSublevelFiber (by omega) c p δ W).eq_empty_or_nonempty with hemp | ⟨e, he⟩
    · simp [hemp]
    have hsp_c : c < ‖spatialPart e.1.1‖ :=
      ((planeFromPair_mem_bundleCollar_iff (by omega) c W e).mp he.1).1
    have hsp_ne : spatialPart e.1.1 ≠ 0 := norm_pos_iff.mp (hc.trans hsp_c)
    let v : Euc n := ‖spatialPart e.1.1‖⁻¹ • spatialPart e.1.1
    have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hsp_ne
    have hv_orth : v ∈ (LinearMap.range W.1.toLinearMap)ᗮ :=
      Submodule.smul_mem _ _ (spatialPart_mem_orth_range_of_mem_orthSubspace e.1.2)
    have hfin_orth : Module.finrank ℝ (LinearMap.range W.1.toLinearMap)ᗮ = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range W.1.toLinearMap)
      rw [finrank_range_of_mem_projectionGrassmannian W.2, finrank_euclideanSpace_fin] at hsum
      omega
    have hspan_eq : ℝ ∙ v = (LinearMap.range W.1.toLinearMap)ᗮ := by
      refine Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_orth) ?_
      rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hv_norm]; norm_num)), hfin_orth]
    have horth_eq : W.1.orthCompl = (ℝ ∙ v).starProjection := by
      rw [← starProjection_range_eq_self_of_mem_projectionGrassmannian W.2,
        ContinuousLinearMap.starProjection_orthCompl, starProjection_congr_gps hspan_eq.symm]
    have hstar_v : (ℝ ∙ v).starProjection (spatialPart p) = ⟪v, spatialPart p⟫_ℝ • v := by
      refine (ℝ ∙ v).eq_starProjection_of_mem_of_inner_eq_zero (u := spatialPart p)
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) fun y hy ↦ ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      simp only [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
        hv_norm, one_pow, mul_one, conj_trivial]
      rw [real_inner_comm v (spatialPart p), sub_self, mul_zero]
    have hw_orth_norm : ‖W.1.orthCompl (spatialPart p)‖ = |⟪v, spatialPart p⟫_ℝ| := by
      rw [horth_eq, hstar_v, norm_smul, hv_norm, mul_one, Real.norm_eq_abs]
    have hv_inner : |⟪v, spatialPart p⟫_ℝ| < r := by
      have hsp_pos : 0 < ‖spatialPart e.1.1‖ := hc.trans hsp_c
      have h1 : |⟪v, spatialPart p⟫_ℝ| =
          ‖spatialPart e.1.1‖⁻¹ * |⟪spatialPart e.1.1, spatialPart p⟫_ℝ| := by
        rw [show v = ‖spatialPart e.1.1‖⁻¹ • spatialPart e.1.1 from rfl, real_inner_smul_left,
          abs_mul, abs_of_nonneg (inv_nonneg.mpr hsp_pos.le)]
      rw [h1]
      have h2 := hinner_sp W e he.1 he.2
      calc ‖spatialPart e.1.1‖⁻¹ * |⟪spatialPart e.1.1, spatialPart p⟫_ℝ|
          < c⁻¹ * (2 * δ ^ 2 / c) := by
            have hinv_lt : ‖spatialPart e.1.1‖⁻¹ < c⁻¹ := inv_strictAnti₀ hc hsp_c
            exact mul_lt_mul' hinv_lt.le h2 (abs_nonneg _) (inv_pos.mpr hc)
        _ = r := by dsimp [r]; ring
    have hWF : W ∈ F := by
      change ‖W.1.orthCompl (spatialPart p)‖ < r; rw [hw_orth_norm]; exact hv_inner
    rw [indicator_of_mem hWF, Pi.one_apply]
    exact prob_le_one
  have hmeas_F : ∫⁻ W : Grass n (n - 1), TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
        (collarSublevelFiber (by omega) c p δ W) ∂(grassmannianMeasure n (n - 1) (by omega)) ≤
      grassmannianMeasure n (n - 1) (by omega) F :=
    (lintegral_mono hfiber).trans_eq (lintegral_indicator_one hF_meas)
  have hF_pre : grassmannianMeasure n (n - 1) (by omega) F =
      grassmannianMeasure n 1 (by omega) {Q : Grass n 1 | ‖Q.1 (spatialPart p)‖ < r} := by
    rw [grassmannianMeasure_orthCompl_preimage (n := n) (m := 1) (by omega)]
    rfl
  have hbound := hg1 (spatialPart p) r hr_pos
  rw [pow_one, pow_one] at hbound
  have hinv_le : (ENNReal.ofReal ‖spatialPart p‖)⁻¹ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹ :=
    ofReal_inv_le_mul_ofReal_inv (by linarith) hnp zero_le_two (by linarith)
  have hr_le : ENNReal.ofReal r ≤ ENNReal.ofReal (2 / c ^ 2) * ENNReal.ofReal (δ ^ α) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hδα := rpow_two_le_of_lt_one hδ0 hδ1 hα
    dsimp [r]; rw [show 2 * δ ^ 2 / c ^ 2 = (2 / c ^ 2) * δ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hδα (by positivity)
  have hconst : ENNReal.ofReal C1 * (ENNReal.ofReal (2 / c ^ 2) * ENNReal.ofReal (δ ^ α)) *
        (ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹) =
      ENNReal.ofReal (4 * C1 / c ^ 2) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
    calc ENNReal.ofReal C1 * (ENNReal.ofReal (2 / c ^ 2) * ENNReal.ofReal (δ ^ α)) *
          (ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹)
        = (ENNReal.ofReal 2 * ENNReal.ofReal C1 * ENNReal.ofReal (2 / c ^ 2)) *
            ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by ac_rfl
      _ = ENNReal.ofReal (4 * C1 / c ^ 2) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
          rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; congr 1; ring
  calc ∫⁻ W : Grass n (n - 1), TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber (by omega) c p δ W) ∂(grassmannianMeasure n (n - 1) (by omega))
      ≤ grassmannianMeasure n 1 (by omega) {Q : Grass n 1 | ‖Q.1 (spatialPart p)‖ < r} :=
        hF_pre ▸ hmeas_F
    _ ≤ ENNReal.ofReal C1 * ENNReal.ofReal r * (ENNReal.ofReal ‖spatialPart p‖)⁻¹ := hbound
    _ ≤ ENNReal.ofReal C1 * (ENNReal.ofReal (2 / c ^ 2) * ENNReal.ofReal (δ ^ α)) *
          (ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹) := by gcongr
    _ = ENNReal.ofReal (4 * C1 / c ^ 2) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ :=
        hconst

private lemma bundleGrassmannianMeasure_case_time_lt_lt {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n - 1)
    {c α : ℝ} (hc : 0 < c) (hcsq : 2 * c ^ 2 < 1) (hα : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Euc (n + 1)) (δ : ℝ),
      0 < δ → δ < c / 2 → δ ^ 2 ≤ ‖p‖ → |timePart p| < δ ^ 3 →
        bundleGrassmannianMeasure n m hm2 (by omega)
            {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} ≤
          ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
  let k : ℕ := n - m + 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨_, C2, _, hC2, hspherele⟩ := spherele_collarSphere hk1 hc
  have hdk : 1 ≤ Module.finrank ℝ (Euc k) := by rw [finrank_euclideanSpace_fin]; exact hk1
  obtain ⟨Csph, hCsph, hsph⟩ := sphere_abs_inner_lt_le (E := Euc k) hdk
  obtain ⟨Cg2, hCg2, hg2⟩ :=
    gamma1_inv_norm_proj_le (n := n) (k := n - (m - 1)) (by omega) (by omega)
  have hc1 := lt_one_of_two_mul_sq_lt_one hcsq
  let K : ℝ := 2 * C2 * Csph / c ^ 2
  refine ⟨2 * K * Cg2, by positivity, fun p δ hδ0 hδc hp_lo htp ↦ ?_⟩
  have hδ1 : δ < 1 := hδc.trans (by linarith)
  have hnp : 0 < ‖p‖ := lt_of_lt_of_le (sq_pos_of_pos hδ0) hp_lo
  obtain ⟨hsp_gt, hinner_sp⟩ :=
    norm_spatialPart_gt_half_and_abs_inner_spatialPart_lt (n := n) (m := m) (by omega) hc hcsq
      hδ0 hδc hp_lo htp
  rw [lintegral_collarSublevelFiber_eq hm2 (by omega) hc p δ]
  let r : ℝ := 2 * δ ^ 2 / c ^ 2
  have hr_pos : 0 < r := by positivity
  have hfiber : ∀ W : Grass n (m - 1),
      TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber (by omega) c p δ W) ≤
        (ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2)) *
          (ENNReal.ofReal ‖W.1.orthCompl (spatialPart p)‖)⁻¹ := by
    intro W
    let S := collarSublevelFiber (by omega : 1 ≤ m) c p δ W
    let Φ := orthSubspaceIso (by omega : 1 ≤ m) (by omega : m ≤ n) W
    let mapΦ : sphere (0 : orthSubspace W) 1 → Sph (k + 1) :=
      Subtype.map Φ fun _ h ↦ by simpa using h
    let invΦ : Sph (k + 1) → sphere (0 : orthSubspace W) 1 :=
      Subtype.map Φ.symm fun _ h ↦ by simpa using h
    let B : Set (Sph (k + 1)) := invΦ ⁻¹' S
    have hS_meas : MeasurableSet S :=
      (continuous_planeFromPair (by omega) W).measurable
        (measurableSet_sublevel_bundleCollar (m := m) hc.le p δ)
    have hB_meas : MeasurableSet B := (Φ.symm.continuous.subtype_map _).measurable hS_meas
    have hB_sub : B ⊆ collarSphere k c := by
      intro e' he'
      have hcol_e := (planeFromPair_mem_bundleCollar_iff (by omega) c W (invΦ e')).mp he'.1
      have he'_eq : Φ (invΦ e').1 = e'.1 := Φ.apply_symm_apply e'.1
      have hsp_eq : ‖spatialPart e'.1‖ = ‖spatialPart (invΦ e').1.1‖ := by
        rw [← he'_eq]
        exact norm_spatialPart_orthSubspaceIso (by omega) (by omega) W (invΦ e').1
      have htm_eq : timePart e'.1 = timePart (invΦ e').1.1 := by
        rw [← he'_eq]
        exact timePart_orthSubspaceIso (by omega) (by omega) W (invΦ e').1
      rw [mem_collarSphere_iff, hsp_eq, htm_eq]
      exact hcol_e
    have hSB_eq : TauCeti.Probability.uniformSphereMeasure (orthSubspace W) S = σ[k + 1] B := by
      have hinv_map : ∀ e : sphere (0 : orthSubspace W) 1, invΦ (mapΦ e) = e := fun e ↦
        Subtype.ext (Φ.symm_apply_apply e.1)
      have hpre : S = mapΦ ⁻¹' B := by ext e; simp [B, hinv_map]
      rw [hpre, ← Measure.map_apply (Φ.continuous.subtype_map _).measurable hB_meas,
        Φ.map_uniformSphereMeasure]
    have hx_orth_mem : mkSpaceTime (W.1.orthCompl (spatialPart p)) 0 ∈ orthSubspace W := by
      rw [mem_orthSubspace_iff, spatialPart_mkSpaceTime, ContinuousLinearMap.orthCompl_apply,
        map_sub]
      have hWW : W.1 (W.1 (spatialPart p)) = W.1 (spatialPart p) := congr($(W.2.2.1.eq) _)
      rw [hWW, sub_self]
    let xhor : orthSubspace W := ⟨mkSpaceTime (W.1.orthCompl (spatialPart p)) 0, hx_orth_mem⟩
    let yW : Euc k := spatialPart (Φ xhor)
    have hyW_norm : ‖yW‖ = ‖W.1.orthCompl (spatialPart p)‖ := by
      dsimp [yW]; rw [norm_spatialPart_orthSubspaceIso]; simp [xhor]
    have hΦx_tm : timePart (Φ xhor) = 0 := by
      rw [timePart_orthSubspaceIso]; simp [xhor]
    have hv_bound : ∀ v : Sph k,
        σ[2] {u : Sph 2 | 0 < u.1.ofLp 0 ∧ meridianCircle v u ∈ B} ≤
          ({v : Sph k | |⟪v.1, yW⟫_ℝ| < r}).indicator 1 v := fun v ↦ by
      let Uv := {u : Sph 2 | 0 < u.1.ofLp 0 ∧ meridianCircle v u ∈ B}
      rcases Uv.eq_empty_or_nonempty with hemp | ⟨u, hu0, huB⟩
      · change σ[2] Uv ≤ _; simp [hemp]
      let e := invΦ (meridianCircle v u)
      have heS : e ∈ S := huB
      have hΦx_eq : Φ xhor = mkSpaceTime yW 0 := by
        conv_lhs => rw [← mkSpaceTime_spatialPart_timePart (Φ xhor), hΦx_tm]
      have hinner_id : u.1.ofLp 0 * ⟪v.1, yW⟫_ℝ = ⟪spatialPart e.1.1, spatialPart p⟫_ℝ := by
        have h1 : ⟪(meridianCircle v u).1, Φ xhor⟫_ℝ = u.1.ofLp 0 * ⟪v.1, yW⟫_ℝ := by
          rw [coe_meridianCircle, hΦx_eq, inner_eq_spatial_add_time, spatialPart_mkSpaceTime,
            spatialPart_mkSpaceTime, timePart_mkSpaceTime, timePart_mkSpaceTime, mul_zero,
            add_zero, real_inner_smul_left]
        have h2 : ⟪(meridianCircle v u).1, Φ xhor⟫_ℝ = ⟪e.1.1, xhor.1⟫_ℝ := by
          have he_val : Φ e.1 = (meridianCircle v u).1 := Φ.apply_symm_apply _
          change ⟪(meridianCircle v u).1, Φ xhor⟫_ℝ = ⟪e.1, xhor⟫_ℝ
          rw [← he_val, Φ.inner_map_map]
        have h3 : ⟪e.1.1, xhor.1⟫_ℝ = ⟪spatialPart e.1.1, spatialPart p⟫_ℝ := by
          rw [show xhor.1 = mkSpaceTime (W.1.orthCompl (spatialPart p)) 0 from rfl,
            inner_eq_spatial_add_time, spatialPart_mkSpaceTime, timePart_mkSpaceTime, mul_zero,
            add_zero, ContinuousLinearMap.orthCompl_apply, inner_sub_right]
          have hor0 : ⟪spatialPart e.1.1, W.1 (spatialPart p)⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _)
              (spatialPart_mem_orth_range_of_mem_orthSubspace e.1.2)
          rw [hor0, sub_zero]
        linarith
      have hu_gt_c : c < u.1.ofLp 0 := by
        have hcol := hB_sub huB
        rw [mem_collarSphere_iff, spatialPart_meridianCircle, norm_smul,
          mem_sphere_zero_iff_norm.mp v.2, mul_one, Real.norm_of_nonneg hu0.le] at hcol
        exact hcol.1
      have hv_lt : |⟪v.1, yW⟫_ℝ| < r := by
        have habs : |u.1.ofLp 0 * ⟪v.1, yW⟫_ℝ| < 2 * δ ^ 2 / c :=
          hinner_id ▸ hinner_sp W e heS.1 heS.2
        rw [abs_mul, abs_of_pos hu0] at habs
        have hprod : c * |⟪v.1, yW⟫_ℝ| < 2 * δ ^ 2 / c :=
          (mul_le_mul_of_nonneg_right hu_gt_c.le (abs_nonneg _)).trans_lt habs
        rw [lt_div_iff₀ hc] at hprod
        dsimp [r]; rw [lt_div_iff₀ (sq_pos_of_pos hc)]
        linarith
      rw [indicator_of_mem (show v ∈ {v : Sph k | |⟪v.1, yW⟫_ℝ| < r} from hv_lt), Pi.one_apply]
      exact prob_le_one
    have hV_meas : MeasurableSet {v : Sph k | |⟪v.1, yW⟫_ℝ| < r} :=
      (isOpen_lt (continuous_abs.comp (continuous_subtype_val.inner continuous_const))
        continuous_const).measurableSet
    have hB_le := (hspherele B hB_meas hB_sub).2
    have hsph_y := hsph yW r hr_pos
    rw [hyW_norm] at hsph_y
    have hconst : ENNReal.ofReal C2 * (ENNReal.ofReal Csph * ENNReal.ofReal r *
          (ENNReal.ofReal ‖W.1.orthCompl (spatialPart p)‖)⁻¹) =
        (ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2)) *
          (ENNReal.ofReal ‖W.1.orthCompl (spatialPart p)‖)⁻¹ := by
      have hr_split : ENNReal.ofReal r = ENNReal.ofReal (2 / c ^ 2) * ENNReal.ofReal (δ ^ 2) := by
        dsimp [r]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      rw [hr_split]
      calc ENNReal.ofReal C2 *
            (ENNReal.ofReal Csph * (ENNReal.ofReal (2 / c ^ 2) * ENNReal.ofReal (δ ^ 2)) *
              (ENNReal.ofReal ‖W.1.orthCompl (spatialPart p)‖)⁻¹)
          = (ENNReal.ofReal C2 * ENNReal.ofReal Csph * ENNReal.ofReal (2 / c ^ 2)) *
              ENNReal.ofReal (δ ^ 2) * (ENNReal.ofReal ‖W.1.orthCompl (spatialPart p)‖)⁻¹ := by
            ac_rfl
        _ = (ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2)) *
              (ENNReal.ofReal ‖W.1.orthCompl (spatialPart p)‖)⁻¹ := by
            rw [← ENNReal.ofReal_mul hC2.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; congr 1; dsimp [K]; ring
    calc TauCeti.Probability.uniformSphereMeasure (orthSubspace W) S
        = σ[k + 1] B := hSB_eq
      _ ≤ ENNReal.ofReal C2 *
            ∫⁻ v, σ[2] {u | 0 < u.1.ofLp 0 ∧ meridianCircle v u ∈ B} ∂σ[k] := hB_le
      _ ≤ ENNReal.ofReal C2 *
            ∫⁻ v, ({v : Sph k | |⟪v.1, yW⟫_ℝ| < r}).indicator 1 v ∂σ[k] := by
          gcongr with v; exact hv_bound v
      _ = ENNReal.ofReal C2 * σ[k] {v : Sph k | |⟪v.1, yW⟫_ℝ| < r} := by
          rw [lintegral_indicator_one hV_meas]
      _ ≤ ENNReal.ofReal C2 *
            (ENNReal.ofReal Csph * ENNReal.ofReal r *
              (ENNReal.ofReal ‖W.1.orthCompl (spatialPart p)‖)⁻¹) := by gcongr
      _ = (ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2)) *
            (ENNReal.ofReal ‖W.1.orthCompl (spatialPart p)‖)⁻¹ := hconst
  have hm_orth : Measurable fun W : Grass n (m - 1) ↦
      (ENNReal.ofReal ‖W.1.orthCompl (spatialPart p)‖)⁻¹ :=
    (ENNReal.measurable_ofReal.comp
      (continuous_norm_orthCompl_apply (spatialPart p)).measurable).inv
  have hlint_le : ∫⁻ W : Grass n (m - 1),
        TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber (by omega) c p δ W) ∂(grassmannianMeasure n (m - 1) (by omega)) ≤
      ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2) *
        (ENNReal.ofReal Cg2 * (ENNReal.ofReal ‖spatialPart p‖)⁻¹) := by
    refine (lintegral_mono hfiber).trans ?_
    rw [lintegral_const_mul _ hm_orth]
    gcongr
    rw [lintegral_grassmannianMeasure_orthCompl (n := n) (m := m - 1) (by omega)
      (fun A ↦ (ENNReal.ofReal ‖A (spatialPart p)‖)⁻¹)]
    exact hg2 (spatialPart p)
  have hinv_le : (ENNReal.ofReal ‖spatialPart p‖)⁻¹ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹ :=
    ofReal_inv_le_mul_ofReal_inv (by linarith) hnp zero_le_two (by linarith)
  have hδα := ENNReal.ofReal_le_ofReal (rpow_two_le_of_lt_one hδ0 hδ1 hα)
  have hconst : ENNReal.ofReal K * ENNReal.ofReal (δ ^ α) *
        (ENNReal.ofReal Cg2 * (ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹)) =
      ENNReal.ofReal (2 * K * Cg2) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
    calc ENNReal.ofReal K * ENNReal.ofReal (δ ^ α) *
          (ENNReal.ofReal Cg2 * (ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹))
        = (ENNReal.ofReal 2 * ENNReal.ofReal K * ENNReal.ofReal Cg2) *
            ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by ac_rfl
      _ = ENNReal.ofReal (2 * K * Cg2) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
          rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ W : Grass n (m - 1), TauCeti.Probability.uniformSphereMeasure (orthSubspace W)
          (collarSublevelFiber (by omega) c p δ W) ∂(grassmannianMeasure n (m - 1) (by omega))
      ≤ ENNReal.ofReal K * ENNReal.ofReal (δ ^ 2) *
          (ENNReal.ofReal Cg2 * (ENNReal.ofReal ‖spatialPart p‖)⁻¹) := hlint_le
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (δ ^ α) *
          (ENNReal.ofReal Cg2 * (ENNReal.ofReal 2 * (ENNReal.ofReal ‖p‖)⁻¹)) := by gcongr
    _ = ENNReal.ofReal (2 * K * Cg2) * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := hconst

private lemma bundleGrassmannianMeasure_case_time_lt {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {c α : ℝ} (hc : 0 < c) (hcsq : 2 * c ^ 2 < 1) (hα : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Euc (n + 1)) (δ : ℝ),
      0 < δ → δ < c / 2 → δ ^ 2 ≤ ‖p‖ → |timePart p| < δ ^ 3 →
        bundleGrassmannianMeasure n m hm2 hmn
            {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} ≤
          ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
  rcases eq_or_lt_of_le hmn with rfl | hmn_lt
  · exact bundleGrassmannianMeasure_case_time_lt_eq hm2 hc hcsq hα
  · exact bundleGrassmannianMeasure_case_time_lt_lt hm2 (Nat.le_pred_of_lt hmn_lt) hc hcsq hα

/-- Sublevel measure bound `\eqref{sigmaest}` on the sphere-bundle Grassmannian collar $G_c$. -/
theorem bundleGrassmannianMeasure_parabolicNorm_lt_le {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {c α : ℝ} (hc : 0 < c) (hα : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ),
      ‖p‖ < 1 → 0 < δ → δ < c / 2 →
        bundleGrassmannianMeasure n m hm2 hmn
            {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} ≤
          ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
  by_cases hcsq : 1 ≤ 2 * c ^ 2
  · refine ⟨1, zero_lt_one, fun p δ _ hδ0 _ ↦ ?_⟩
    have hemp : bundleCollar n m c = ∅ := by
      ext P
      simp only [mem_empty_iff_false, iff_false]
      intro hP
      rw [bundleCollar_eq (by omega) hc.le, mem_ofPred_eq] at hP
      nlinarith [pow_lt_pow_left₀ hP.1 hc.le two_ne_zero]
    have hsub_empty : {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} = ∅ := by
      simp [hemp]
    simp [hsub_empty]
  push Not at hcsq
  have hc1 := lt_one_of_two_mul_sq_lt_one hcsq
  obtain ⟨C2, hC2, hcase2⟩ := bundleGrassmannianMeasure_case_two_mul_lt hm2 hmn hc hcsq hα
  obtain ⟨C3, hC3, hcase3⟩ := bundleGrassmannianMeasure_case_time_ge hm2 hmn hc hcsq hα
  obtain ⟨C4, hC4, hcase4⟩ := bundleGrassmannianMeasure_case_time_lt hm2 hmn hc hcsq hα
  let C : ℝ := max 1 (max C2 (max C3 C4))
  refine ⟨C, by positivity, fun p δ _ hδ0 hδc ↦ ?_⟩
  have hδ1 : δ < 1 := hδc.trans (by linarith)
  by_cases hp0 : p = 0
  · subst hp0
    have hδα_pos : ENNReal.ofReal (δ ^ α) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ0 α)).ne'
    have hC_pos : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    simp only [norm_zero, ENNReal.ofReal_zero, ENNReal.inv_zero]
    rw [ENNReal.mul_top (mul_ne_zero hC_pos hδα_pos)]
    exact le_top
  have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  by_cases h1 : ‖p‖ < δ ^ 2
  · have hprob : bundleGrassmannianMeasure n m hm2 hmn
        {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} ≤ 1 :=
      (measure_mono (subset_univ _)).trans_eq measure_univ
    have h1_le : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := by
      have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
      have hp_le_δα : ‖p‖ ≤ δ ^ α := h1.le.trans (rpow_two_le_of_lt_one hδ0 hδ1 hα)
      have hdiv : 1 ≤ δ ^ α * ‖p‖⁻¹ := (le_mul_inv_iff₀ hnp).mpr (by simpa using hp_le_δα)
      rw [← ENNReal.ofReal_inv_of_pos hnp, mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ0.le α), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    exact hprob.trans h1_le
  push Not at h1
  by_cases h2 : 2 * δ < ‖p‖
  · have hC2_le : C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact (hcase2 p δ hδ0 hδc h2).trans (by gcongr)
  push Not at h2
  by_cases h3 : δ ^ 3 ≤ |timePart p|
  · have hC3_le : C3 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    exact (hcase3 p δ hδ0 hδc h1 h2 h3).trans (by gcongr)
  push Not at h3
  have hC4_le : C4 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  exact (hcase4 p δ hδ0 hδc h1 h3).trans (by gcongr)

/-- Parabolic-denominator sublevel measure bound `\eqref{sigmaest1}` for `‖p‖ < 1`. -/
theorem bundleGrassmannianMeasure_parabolicNorm_lt_le_parabolicNorm_sq {n m : ℕ}
    (hm2 : 2 ≤ m) (hmn : m ≤ n) {c α : ℝ} (hc : 0 < c) (hα : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ),
      ‖p‖ < 1 → 0 < δ → δ < c / 2 →
        bundleGrassmannianMeasure n m hm2 hmn
            {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} ≤
          ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) *
            (ENNReal.ofReal (parabolicNorm p ^ 2))⁻¹ := by
  obtain ⟨C₀, hC₀, hbound⟩ := bundleGrassmannianMeasure_parabolicNorm_lt_le hm2 hmn hc hα
  refine ⟨4 * C₀, by positivity, fun p δ hp1 hδ0 hδc ↦ ?_⟩
  have hle := hbound p δ hp1 hδ0 hδc
  by_cases hp0 : p = 0
  · subst hp0
    have hδα_pos : ENNReal.ofReal (δ ^ α) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ0 α)).ne'
    have hC_pos : ENNReal.ofReal (4 * C₀) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    simp only [parabolicNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, ENNReal.inv_zero]
    rw [ENNReal.mul_top (mul_ne_zero hC_pos hδα_pos)]
    exact le_top
  have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hpar_pos : 0 < parabolicNorm p ^ 2 := by
    have hp_ne : parabolicNorm p ≠ 0 := mt parabolicNorm_eq_zero_iff.mp hp0
    exact sq_pos_of_pos (lt_of_le_of_ne (parabolicNorm_nonneg p) hp_ne.symm)
  have hpar_le : parabolicNorm p ^ 2 ≤ 4 * ‖p‖ := by
    have h1 := parabolicNorm_le_two_mul_sqrt_norm hp1.le
    have hsq := pow_le_pow_left₀ (parabolicNorm_nonneg p) h1 2
    rwa [mul_pow, Real.sq_sqrt (norm_nonneg p), show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  have hinv_le : (ENNReal.ofReal ‖p‖)⁻¹ ≤
      ENNReal.ofReal 4 * (ENNReal.ofReal (parabolicNorm p ^ 2))⁻¹ :=
    ofReal_inv_le_mul_ofReal_inv hnp hpar_pos (by norm_num) hpar_le
  have hconst : ENNReal.ofReal C₀ * ENNReal.ofReal (δ ^ α) *
        (ENNReal.ofReal 4 * (ENNReal.ofReal (parabolicNorm p ^ 2))⁻¹) =
      ENNReal.ofReal (4 * C₀) * ENNReal.ofReal (δ ^ α) *
        (ENNReal.ofReal (parabolicNorm p ^ 2))⁻¹ := by
    calc ENNReal.ofReal C₀ * ENNReal.ofReal (δ ^ α) *
          (ENNReal.ofReal 4 * (ENNReal.ofReal (parabolicNorm p ^ 2))⁻¹)
        = (ENNReal.ofReal 4 * ENNReal.ofReal C₀) * ENNReal.ofReal (δ ^ α) *
            (ENNReal.ofReal (parabolicNorm p ^ 2))⁻¹ := by ac_rfl
      _ = ENNReal.ofReal (4 * C₀) * ENNReal.ofReal (δ ^ α) *
            (ENNReal.ofReal (parabolicNorm p ^ 2))⁻¹ := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
  calc bundleGrassmannianMeasure n m hm2 hmn
        {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ}
      ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal ‖p‖)⁻¹ := hle
    _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (δ ^ α) *
          (ENNReal.ofReal 4 * (ENNReal.ofReal (parabolicNorm p ^ 2))⁻¹) := by gcongr
    _ = ENNReal.ofReal (4 * C₀) * ENNReal.ofReal (δ ^ α) *
          (ENNReal.ofReal (parabolicNorm p ^ 2))⁻¹ := hconst

/-- Parabolic-denominator sublevel measure bound `\eqref{sigmaest1}` under
`parabolicNorm p < 1`. -/
theorem bundleGrassmannianMeasure_parabolicNorm_lt_le_of_parabolicNorm_lt_one {n m : ℕ}
    (hm2 : 2 ≤ m) (hmn : m ≤ n) {c α : ℝ} (hc : 0 < c) (hα : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : EuclideanSpace ℝ (Fin (n + 1))) (δ : ℝ),
      parabolicNorm p < 1 → 0 < δ → δ < c / 2 →
        bundleGrassmannianMeasure n m hm2 hmn
            {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} ≤
          ENNReal.ofReal C * ENNReal.ofReal (δ ^ α) *
            (ENNReal.ofReal (parabolicNorm p ^ 2))⁻¹ := by
  obtain ⟨C, hC, hbound⟩ :=
    bundleGrassmannianMeasure_parabolicNorm_lt_le_parabolicNorm_sq hm2 hmn hc hα
  exact ⟨C, hC, fun p δ hp1 hδ0 hδc ↦
    hbound p δ ((norm_le_parabolicNorm_of_parabolicNorm_le_one hp1.le).trans_lt hp1) hδ0 hδc⟩

end SublevelMeasure

end Papers.arxiv_2606_27191
