module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Baweja, "Earth-baseline VLBI
   restores the observability of a lunar surface station in joint orbit-and-clock
   determination", arXiv:2607.02566 (v1), https://arxiv.org/abs/2607.02566. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02566.EarthBaselineModel

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Earth-Frame Ties, Far-Field Plane-of-Sky Ceiling, and Restore-vs-Sharpen Law

This module proves the observability theorems for the indirect (Earth-to-satellite ranging) and
direct (Earth-baseline geodetic VLBI) Earth-frame ties, the exact far-field Δ-DOR delay and
scaled baseline-gradient limits, the plane-of-sky rank-2 ceiling, and the restore-versus-sharpen
design dichotomy from `arXiv:2607.02566v1`:

1. **Indirect tie — satellite anchoring and look-direction propagation**: non-collinear Earth
   stations anchor every off-plane lunar satellite (`earthSatRangeJacobian_pins_satellite`,
   `earthSatRangeJacobian_pins_satellites`), reducing `ker (indirectTieFisher p rE w_int w_es)`
   isomorphically to `(span (range (stationLookDir p)))ᗮ` (`kerIndirectTieEquiv`,
   `finrank_ker_indirectTieFisher`, `isBlockObservable_indirectTieFisher_iff`,
   `not_isBlockObservable_indirectTie_of_rank_lt_three`, `posDef_indirectTieFisher_of_span_eq_top`).
2. **Direct tie — far-field Δ-DOR limit and plane-of-sky rank-2 ceiling**: as lunar range `R → ∞`
   along unit direction `s`, exact near-field VLBI delays converge to `⟪s, y₂ - y₁⟫_ℝ`
   (`tendsto_vlbiDelay_farField`) and `R`-scaled baseline gradients converge to
   `-planeOfSkyProj s (y₁ - y₂)` (`tendsto_scaled_vlbiGrad_planeOfSky`), annihilating `s` and
   capping single-epoch far-field VLBI rank at `2` (`rank_farFieldVlbi_le_two`,
   `rank_farFieldVlbi_le_one_of_le_two`, `ker_farFieldVlbi_eq_span_los_of_three`).
3. **Restore-vs-sharpen design law**: VLBI restores 3-D station observability when the
   station-to-satellite look-direction cone is rank-deficient (`vlbi_restores_sparse_station`),
   and sharpens the positive-definite Cramér–Rao covariance bound when the indirect tie already
   spans `ℝ³` (`vlbi_sharpens_rich_station`).

## Main declarations

* `Papers.«arxiv-2607.02566».span_sat_sub_earthStation_eq_top`,
  `Papers.«arxiv-2607.02566».earthSatRangeJacobian_pins_satellite`,
  `Papers.«arxiv-2607.02566».earthSatRangeJacobian_pins_satellites`: non-collinear Earth stations
  anchor off-plane lunar satellites.
* `Papers.«arxiv-2607.02566».stationLookDir`,
  `Papers.«arxiv-2607.02566».ker_indirectTieFisher_iff`,
  `Papers.«arxiv-2607.02566».kerIndirectTieEquiv`,
  `Papers.«arxiv-2607.02566».finrank_ker_indirectTieFisher`,
  `Papers.«arxiv-2607.02566».isBlockObservable_indirectTieFisher_iff`,
  `Papers.«arxiv-2607.02566».not_isBlockObservable_indirectTie_of_rank_lt_three`,
  `Papers.«arxiv-2607.02566».finrank_ker_indirectTieFisher_of_rank_eq_two`,
  `Papers.«arxiv-2607.02566».posDef_indirectTieFisher_of_span_eq_top`: exact kernel, nullity
  formula `3 - finrank (span (stationLookDir p))`, and indirect-tie observability dichotomy.
* `Papers.«arxiv-2607.02566».planeOfSkyProj`, `Papers.«arxiv-2607.02566».inner_planeOfSkyProj_self`,
  `Papers.«arxiv-2607.02566».tendsto_vlbiDelay_farField`,
  `Papers.«arxiv-2607.02566».tendsto_scaled_vlbiGrad_planeOfSky`,
  `Papers.«arxiv-2607.02566».farFieldVlbiStationJacobian`,
  `Papers.«arxiv-2607.02566».los_mem_ker_farFieldVlbi`,
  `Papers.«arxiv-2607.02566».rank_farFieldVlbi_le_two`,
  `Papers.«arxiv-2607.02566».rank_farFieldVlbi_le_one_of_le_two`,
  `Papers.«arxiv-2607.02566».ker_farFieldVlbi_eq_span_los_of_three`: far-field Δ-DOR limit and
  plane-of-sky rank-2 ceiling.
* `Papers.«arxiv-2607.02566».vlbi_restores_sparse_station`,
  `Papers.«arxiv-2607.02566».vlbi_sharpens_rich_station`: restore-versus-sharpen design law.

## Source correspondence

* `sections/02b-theory.tex`, §3.3: `span_sat_sub_earthStation_eq_top`,
  `earthSatRangeJacobian_pins_satellite`, `earthSatRangeJacobian_pins_satellites`,
  `stationLookDir`, `ker_indirectTieFisher_iff`, `kerIndirectTieEquiv`,
  `finrank_ker_indirectTieFisher`, `isBlockObservable_indirectTieFisher_iff`,
  `not_isBlockObservable_indirectTie_of_rank_lt_three`,
  `finrank_ker_indirectTieFisher_of_rank_eq_two`, `posDef_indirectTieFisher_of_span_eq_top`,
  `planeOfSkyProj`, `farFieldVlbiStationJacobian`, `los_mem_ker_farFieldVlbi`,
  `rank_farFieldVlbi_le_two`, `rank_farFieldVlbi_le_one_of_le_two`,
  `ker_farFieldVlbi_eq_span_los_of_three`.
* `sections/02b-theory.tex`, §3.3 & Table 1 (`\label{tab:restore}`):
  `vlbi_restores_sparse_station`, `vlbi_sharpens_rich_station`.
* `sections/04-results.tex`, §4.7 (`\label{fig:cross_suite}`):
  `tendsto_vlbiDelay_farField`, `tendsto_vlbiDelay_cluster_farField`,
  `tendsto_scaled_vlbiGrad_planeOfSky`.
-/

public section

noncomputable section

open Matrix EuclideanGeometry Filter
open scoped Matrix MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2607_02566

/-! ### 1. Indirect Tie: Satellite Anchoring and Look-Direction Propagation -/

/-- A positive-semidefinite real matrix with trivial null space is positive definite. -/
private lemma posDef_of_posSemidef_of_mulVec_eq_zero {σ : Type*} [Fintype σ]
    {M : Matrix σ σ ℝ} (hpsd : M.PosSemidef) (hker : ∀ v : σ → ℝ, M *ᵥ v = 0 → v = 0) :
    M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  have hnn : 0 ≤ star x ⬝ᵥ (M *ᵥ x) := hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnn fun hz ↦ hx ?_
  exact hker x (hpsd.dotProduct_mulVec_zero_iff.mp hz.symm)

/-- Cluster velocity supported purely on the lunar surface station (`0` on all satellites). -/
private def stationOnlyVel {K : ℕ} (d : EuclideanSpace ℝ (Fin 3)) : ClusterPos K :=
  Sum.elim (fun _ : Unit ↦ d) (fun _ : Fin K ↦ 0)

private lemma stationOnlyVel_stationIdx {K : ℕ} (d : EuclideanSpace ℝ (Fin 3)) :
    stationOnlyVel (K := K) d stationIdx = d := rfl

private lemma stationOnlyVel_satIdx {K : ℕ} (d : EuclideanSpace ℝ (Fin 3)) (k : Fin K) :
    stationOnlyVel (K := K) d (satIdx k) = 0 := rfl

private lemma stationOnlyVel_eq_of_satIdx_eq_zero {K : ℕ} {u : ClusterPos K}
    (hu : ∀ k : Fin K, u (satIdx k) = 0) :
    stationOnlyVel (u stationIdx) = u := by
  ext q a
  rcases q with ⟨⟩ | k
  · rfl
  · change (0 : EuclideanSpace ℝ (Fin 3)) a = u (satIdx k) a
    rw [hu k]

/-- If the Earth stations span at least an affine plane in `ℝ³` and lunar satellite `k` lies
outside that affine span, the Earth-to-satellite displacement vectors `p (satIdx k) - rE e`
span all of `ℝ³`. -/
theorem span_sat_sub_earthStation_eq_top {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3))
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    {k : Fin K} (hk : p (satIdx k) ∉ affineSpan ℝ (Set.range rE)) :
    Submodule.span ℝ (Set.range fun e : Fin nE ↦ p (satIdx k) - rE e) = ⊤ := by
  rcases Nat.eq_zero_or_pos nE with rfl | hnE_pos
  · have hrng : Set.range rE = ∅ := by ext z; simp
    rw [hrng, direction_affineSpan, vectorSpan_empty, finrank_bot] at hrE
    omega
  let e₀ : Fin nE := ⟨0, hnE_pos⟩
  let S : Set (EuclideanSpace ℝ (Fin 3)) := Set.range rE
  let x : EuclideanSpace ℝ (Fin 3) := p (satIdx k)
  let D₁ := (affineSpan ℝ S).direction
  let D₂ := (affineSpan ℝ (insert x S)).direction
  have hrE' : 2 ≤ Module.finrank ℝ D₁ := hrE
  have hle : D₁ ≤ D₂ :=
    AffineSubspace.direction_le (affineSpan_mono ℝ (Set.subset_insert x S))
  have hx_mem : x -ᵥ rE e₀ ∈ D₂ :=
    AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (insert x S) (Set.mem_insert x S))
      (subset_affineSpan ℝ (insert x S) (Set.mem_insert_of_mem x ⟨e₀, rfl⟩))
  have hx_not_mem : x -ᵥ rE e₀ ∉ D₁ := by
    intro hmem
    have he₀ : rE e₀ ∈ affineSpan ℝ S := subset_affineSpan ℝ S ⟨e₀, rfl⟩
    have hx_in : (x -ᵥ rE e₀) +ᵥ rE e₀ ∈ affineSpan ℝ S :=
      AffineSubspace.vadd_mem_of_mem_direction hmem he₀
    rw [vsub_vadd] at hx_in
    exact hk hx_in
  have hlt : D₁ < D₂ := lt_of_le_of_ne hle fun heq ↦ hx_not_mem (heq ▸ hx_mem)
  have hfin_lt : Module.finrank ℝ D₁ < Module.finrank ℝ D₂ :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hfin_le : Module.finrank ℝ D₂ ≤ 3 := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le D₂
  have hD₂_top : D₂ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_euclideanSpace_fin]
    omega
  refine top_unique ?_
  rw [← hD₂_top]
  dsimp only [D₂]
  rw [direction_affineSpan, vectorSpan_def]
  refine Submodule.span_le.mpr ?_
  rintro v ⟨a, ha, b, hb, rfl⟩
  change a - b ∈ Submodule.span ℝ (Set.range fun e : Fin nE ↦ x - rE e)
  rcases ha with rfl | ⟨e₁, rfl⟩ <;> rcases hb with rfl | ⟨e₂, rfl⟩
  · rw [sub_self]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨e₂, rfl⟩
  · rw [show rE e₁ - x = -(x - rE e₁) by abel]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨e₁, rfl⟩)
  · rw [show rE e₁ - rE e₂ = (x - rE e₂) - (x - rE e₁) by abel]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨e₂, rfl⟩)
      (Submodule.subset_span ⟨e₁, rfl⟩)

/-- Non-collinear Earth-to-satellite ranging pins the 3-D velocity of any lunar satellite lying
outside the affine span of the Earth stations. -/
theorem earthSatRangeJacobian_pins_satellite {nE K : ℕ} (p u : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3))
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    {k : Fin K} (hk : p (satIdx k) ∉ affineSpan ℝ (Set.range rE))
    (hJ : earthSatRangeJacobian p rE *ᵥ posFlatEquiv K u = 0) :
    u (satIdx k) = 0 := by
  have horth : ∀ e : Fin nE, ⟪p (satIdx k) - rE e, u (satIdx k)⟫_ℝ = 0 := fun e ↦ by
    have hrow := congrFun hJ (e, k)
    rw [earthSatRangeJacobian_mulVec, Pi.zero_apply, unitDir_def, real_inner_smul_left,
      mul_eq_zero] at hrow
    have hne : p (satIdx k) ≠ rE e := fun heq ↦
      hk (heq ▸ subset_affineSpan ℝ (Set.range rE) ⟨e, rfl⟩)
    have hnorm : ‖p (satIdx k) - rE e‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    exact hrow.resolve_left hnorm
  have hsub : Submodule.span ℝ (Set.range fun e : Fin nE ↦ p (satIdx k) - rE e) ≤
      LinearMap.ker (innerSL ℝ (u (satIdx k))).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, rfl⟩
    change ⟪u (satIdx k), p (satIdx k) - rE e⟫_ℝ = 0
    rw [real_inner_comm]
    exact horth e
  rw [span_sat_sub_earthStation_eq_top p rE hrE hk] at hsub
  have hself : ⟪u (satIdx k), u (satIdx k)⟫_ℝ = 0 := hsub Submodule.mem_top
  exact inner_self_eq_zero.mp hself

/-- Non-collinear Earth-to-satellite ranging simultaneously pins the 3-D velocities of all lunar
satellites outside the Earth-station affine span. -/
theorem earthSatRangeJacobian_pins_satellites {nE K : ℕ} (p u : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3))
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    (hsat : ∀ k : Fin K, p (satIdx k) ∉ affineSpan ℝ (Set.range rE))
    (hJ : earthSatRangeJacobian p rE *ᵥ posFlatEquiv K u = 0) :
    ∀ k : Fin K, u (satIdx k) = 0 := fun k ↦
  earthSatRangeJacobian_pins_satellite p u rE hrE (hsat k) hJ

/-- Unit look-direction vector from the lunar surface station to the `k`-th lunar satellite. -/
def stationLookDir {K : ℕ} (p : ClusterPos K) (k : Fin K) : EuclideanSpace ℝ (Fin 3) :=
  unitDir (p stationIdx) (p (satIdx k))

/-- Definitional unfolding of `stationLookDir`. -/
theorem stationLookDir_def {K : ℕ} (p : ClusterPos K) :
    stationLookDir p = fun k ↦ unitDir (p stationIdx) (p (satIdx k)) := by rfl

@[simp, grind =]
theorem stationLookDir_apply {K : ℕ} (p : ClusterPos K) (k : Fin K) :
    stationLookDir p k = unitDir (p stationIdx) (p (satIdx k)) := by rfl

private lemma mem_orthogonal_span_stationLookDir_iff {K : ℕ} (p : ClusterPos K)
    (d : EuclideanSpace ℝ (Fin 3)) :
    d ∈ (Submodule.span ℝ (Set.range (stationLookDir p)))ᗮ ↔
      ∀ k : Fin K, ⟪stationLookDir p k, d⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h k
    exact h (stationLookDir p k) (Submodule.subset_span ⟨k, rfl⟩)
  · intro h y hy
    have hle : Submodule.span ℝ (Set.range (stationLookDir p)) ≤
        LinearMap.ker (innerSL ℝ d).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      change ⟪d, stationLookDir p k⟫_ℝ = 0
      rw [real_inner_comm]
      exact h k
    have hy' : ⟪d, y⟫_ℝ = 0 := hle hy
    rwa [real_inner_comm] at hy'

/-- Any pure station displacement orthogonal to every station-to-satellite look direction lies in
the null space of `indirectTieFisher` for arbitrary Earth stations and arbitrary weights. -/
private lemma indirectTieFisher_mulVec_stationOnlyVel_eq_zero {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w_int : PairIdx K → ℝ)
    (w_es : EarthSatIdx nE K → ℝ) {d : EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ k : Fin K, ⟪stationLookDir p k, d⟫_ℝ = 0) :
    indirectTieFisher p rE w_int w_es *ᵥ posFlatEquiv K (stationOnlyVel d) = 0 := by
  have hint : internalRangeJacobian p *ᵥ posFlatEquiv K (stationOnlyVel d) = 0 := by
    ext e
    rw [Pi.zero_apply, internalRangeJacobian_mulVec]
    rcases e with k | e'
    · rw [pairEndpoints_inl, stationOnlyVel_stationIdx, stationOnlyVel_satIdx, sub_zero,
        ← stationLookDir_apply]
      exact hd k
    · rw [pairEndpoints_inr, stationOnlyVel_satIdx, stationOnlyVel_satIdx, sub_zero,
        inner_zero_right]
  have hes : earthSatRangeJacobian p rE *ᵥ posFlatEquiv K (stationOnlyVel d) = 0 := by
    ext ek
    rw [Pi.zero_apply, earthSatRangeJacobian_mulVec, stationOnlyVel_satIdx, inner_zero_right]
  rw [indirectTieFisher_def, Matrix.add_mulVec, internalRangeFisher_def, earthSatRangeFisher_def,
    fisherMatrix_def, fisherMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hint,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hes]
  simp only [Matrix.mulVec_zero, add_zero]

/-- Under non-collinear Earth-station anchoring and strictly positive range weights, a cluster
velocity `u` lies in `ker (indirectTieFisher p rE w_int w_es)` if and only if all satellite
velocities vanish and `u stationIdx` is orthogonal to every station-to-satellite look direction. -/
theorem ker_indirectTieFisher_iff {nE K : ℕ} (p u : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w_int : PairIdx K → ℝ}
    {w_es : EarthSatIdx nE K → ℝ}
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    (hsat : ∀ k : Fin K, p (satIdx k) ∉ affineSpan ℝ (Set.range rE))
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek) :
    indirectTieFisher p rE w_int w_es *ᵥ posFlatEquiv K u = 0 ↔
      (∀ k : Fin K, u (satIdx k) = 0) ∧
        (∀ k : Fin K, ⟪stationLookDir p k, u stationIdx⟫_ℝ = 0) := by
  constructor
  · intro hv
    have hpsd_int : (internalRangeFisher p w_int).PosSemidef := by
      rw [internalRangeFisher_def]
      exact posSemidef_fisherMatrix _ fun e ↦ (hw_int e).le
    have hpsd_es : (earthSatRangeFisher p rE w_es).PosSemidef := by
      rw [earthSatRangeFisher_def]
      exact posSemidef_fisherMatrix _ fun ek ↦ (hw_es ek).le
    have hmem : posFlatEquiv K u ∈
        LinearMap.ker (internalRangeFisher p w_int + earthSatRangeFisher p rE w_es).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← indirectTieFisher_def]
      exact hv
    rw [ker_add_of_posSemidef hpsd_int hpsd_es, Submodule.mem_inf, LinearMap.mem_ker,
      LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, internalRangeFisher_def,
      earthSatRangeFisher_def, fisherMatrix_mulVec_eq_zero_iff _ hw_int,
      fisherMatrix_mulVec_eq_zero_iff _ hw_es] at hmem
    have hpins := earthSatRangeJacobian_pins_satellites p u rE hrE hsat hmem.2
    refine ⟨hpins, fun k ↦ ?_⟩
    have hrow := congrFun hmem.1 (Sum.inl k)
    rw [internalRangeJacobian_mulVec, pairEndpoints_inl, hpins k, sub_zero, Pi.zero_apply,
      ← stationLookDir_apply] at hrow
    exact hrow
  · rintro ⟨hu_sat, hu_st⟩
    rw [← stationOnlyVel_eq_of_satIdx_eq_zero hu_sat]
    exact indirectTieFisher_mulVec_stationOnlyVel_eq_zero p rE w_int w_es hu_st

/-- Linear isomorphism between the null space of `indirectTieFisher` and the orthogonal complement
of the station-to-satellite look-direction span in `ℝ³`. -/
def kerIndirectTieEquiv {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w_int : PairIdx K → ℝ}
    {w_es : EarthSatIdx nE K → ℝ}
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    (hsat : ∀ k : Fin K, p (satIdx k) ∉ affineSpan ℝ (Set.range rE))
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek) :
    LinearMap.ker (indirectTieFisher p rE w_int w_es).mulVecLin ≃ₗ[ℝ]
      (Submodule.span ℝ (Set.range (stationLookDir p)))ᗮ where
  toFun v :=
    ⟨(posFlatEquiv K).symm v.1 stationIdx, by
      rw [mem_orthogonal_span_stationLookDir_iff]
      have hv0 : indirectTieFisher p rE w_int w_es *ᵥ v.1 = 0 := by
        simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using v.2
      have hv : indirectTieFisher p rE w_int w_es *ᵥ
          posFlatEquiv K ((posFlatEquiv K).symm v.1) = 0 := by
        rwa [(posFlatEquiv K).apply_symm_apply]
      exact ((ker_indirectTieFisher_iff p _ rE hrE hsat hw_int hw_es).mp hv).2⟩
  map_add' _ _ := by ext a; simp
  map_smul' _ _ := by ext a; simp
  invFun d :=
    ⟨posFlatEquiv K (stationOnlyVel d.1), by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact indirectTieFisher_mulVec_stationOnlyVel_eq_zero p rE w_int w_es
        ((mem_orthogonal_span_stationLookDir_iff p d.1).mp d.2)⟩
  left_inv v := by
    ext qa
    let u := (posFlatEquiv K).symm v.1
    have hv0 : indirectTieFisher p rE w_int w_es *ᵥ v.1 = 0 := by
      simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using v.2
    have hv : indirectTieFisher p rE w_int w_es *ᵥ posFlatEquiv K u = 0 := by
      rwa [(posFlatEquiv K).apply_symm_apply]
    have hu_sat := ((ker_indirectTieFisher_iff p u rE hrE hsat hw_int hw_es).mp hv).1
    have heq : posFlatEquiv K (stationOnlyVel (u stationIdx)) = v.1 := by
      rw [stationOnlyVel_eq_of_satIdx_eq_zero hu_sat]
      exact (posFlatEquiv K).apply_symm_apply v.1
    exact congrFun heq qa
  right_inv d := by
    ext a
    simp only [posFlatEquiv_symm_apply, posFlatEquiv_apply]
    rfl

/-- Exact nullity formula for the indirect-tie Fisher matrix:
`finrank (ker M_indirect) = 3 - finrank (span (range (stationLookDir p)))`. -/
theorem finrank_ker_indirectTieFisher {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w_int : PairIdx K → ℝ}
    {w_es : EarthSatIdx nE K → ℝ}
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    (hsat : ∀ k : Fin K, p (satIdx k) ∉ affineSpan ℝ (Set.range rE))
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek) :
    Module.finrank ℝ (LinearMap.ker (indirectTieFisher p rE w_int w_es).mulVecLin) =
      3 - Module.finrank ℝ (Submodule.span ℝ (Set.range (stationLookDir p))) := by
  rw [(kerIndirectTieEquiv p rE hrE hsat hw_int hw_es).finrank_eq]
  have hsum :=
    Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range (stationLookDir p)))
  rw [finrank_euclideanSpace_fin] at hsum
  omega

/-- Whenever `span (range (stationLookDir p))` has dimension strictly less than `3`, the lunar
surface station's 3-D position is unobservable under `indirectTieFisher` for all range weights,
no matter how precise the ranges are. -/
theorem not_isBlockObservable_indirectTie_of_rank_lt_three {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (w_int : PairIdx K → ℝ)
    (w_es : EarthSatIdx nE K → ℝ)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range (stationLookDir p))) < 3) :
    ¬ IsBlockObservable stationPosEmbed (indirectTieFisher p rE w_int w_es) := by
  let W := Submodule.span ℝ (Set.range (stationLookDir p))
  have hrank' : Module.finrank ℝ W < 3 := hrank
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at hsum
  have hne_bot : Wᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    omega
  obtain ⟨d, hd_mem, hd_ne⟩ := (Submodule.ne_bot_iff Wᗮ).mp hne_bot
  rw [isBlockObservable_stationPosEmbed_iff]
  intro hobs
  have hker : indirectTieFisher p rE w_int w_es *ᵥ posFlatEquiv K (stationOnlyVel d) = 0 :=
    indirectTieFisher_mulVec_stationOnlyVel_eq_zero p rE w_int w_es
      ((mem_orthogonal_span_stationLookDir_iff p d).mp hd_mem)
  exact hd_ne (by simpa only [stationOnlyVel_stationIdx] using hobs (stationOnlyVel d) hker)

/-- Under satellite anchoring and positive weights, a planar look-direction cone (`finrank = 2`)
leaves a 1-dimensional positional datum defect and fails to observe the surface station. -/
theorem finrank_ker_indirectTieFisher_of_rank_eq_two {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w_int : PairIdx K → ℝ}
    {w_es : EarthSatIdx nE K → ℝ}
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    (hsat : ∀ k : Fin K, p (satIdx k) ∉ affineSpan ℝ (Set.range rE))
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range (stationLookDir p))) = 2) :
    Module.finrank ℝ (LinearMap.ker (indirectTieFisher p rE w_int w_es).mulVecLin) = 1 ∧
      ¬ IsBlockObservable stationPosEmbed (indirectTieFisher p rE w_int w_es) := by
  refine ⟨?_, not_isBlockObservable_indirectTie_of_rank_lt_three p rE w_int w_es (by omega)⟩
  rw [finrank_ker_indirectTieFisher p rE hrE hsat hw_int hw_es, hrank]

/-- Under satellite anchoring and positive weights, `indirectTieFisher` is positive definite when
the station-to-satellite look directions span `ℝ³`. -/
theorem posDef_indirectTieFisher_of_span_eq_top {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w_int : PairIdx K → ℝ}
    {w_es : EarthSatIdx nE K → ℝ}
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    (hsat : ∀ k : Fin K, p (satIdx k) ∉ affineSpan ℝ (Set.range rE))
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek)
    (hspan : Submodule.span ℝ (Set.range (stationLookDir p)) = ⊤) :
    (indirectTieFisher p rE w_int w_es).PosDef := by
  refine posDef_of_posSemidef_of_mulVec_eq_zero
    (posSemidef_indirectTieFisher p rE (fun e ↦ (hw_int e).le) (fun ek ↦ (hw_es ek).le))
    fun v hv ↦ ?_
  let u := (posFlatEquiv K).symm v
  have hv_eq : posFlatEquiv K u = v := (posFlatEquiv K).apply_symm_apply v
  rw [← hv_eq] at hv
  obtain ⟨hu_sat, hu_st⟩ := (ker_indirectTieFisher_iff p u rE hrE hsat hw_int hw_es).mp hv
  have hsub : Submodule.span ℝ (Set.range (stationLookDir p)) ≤
      LinearMap.ker (innerSL ℝ (u stationIdx)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change ⟪u stationIdx, stationLookDir p k⟫_ℝ = 0
    rw [real_inner_comm]
    exact hu_st k
  rw [hspan] at hsub
  have hself : ⟪u stationIdx, u stationIdx⟫_ℝ = 0 := hsub Submodule.mem_top
  have hst0 : u stationIdx = 0 := inner_self_eq_zero.mp hself
  have hu0 : u = 0 := by
    rw [← stationOnlyVel_eq_of_satIdx_eq_zero hu_sat, hst0]
    ext q a
    rcases q with ⟨⟩ | k <;> rfl
  rw [← hv_eq, hu0, map_zero]

/-- Exact observability criterion for the indirect Earth-frame tie: under satellite anchoring and
positive weights, the lunar surface station's 3-D position is observable if and only if the
station-to-satellite look directions span `ℝ³`. -/
theorem isBlockObservable_indirectTieFisher_iff {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w_int : PairIdx K → ℝ}
    {w_es : EarthSatIdx nE K → ℝ}
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    (hsat : ∀ k : Fin K, p (satIdx k) ∉ affineSpan ℝ (Set.range rE))
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek) :
    IsBlockObservable stationPosEmbed (indirectTieFisher p rE w_int w_es) ↔
      Submodule.span ℝ (Set.range (stationLookDir p)) = ⊤ := by
  constructor
  · intro hobs
    by_contra hne_top
    have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range (stationLookDir p))) ≤ 3 := by
      simpa only [finrank_euclideanSpace_fin] using
        Submodule.finrank_le (Submodule.span ℝ (Set.range (stationLookDir p)))
    have hlt : Module.finrank ℝ (Submodule.span ℝ (Set.range (stationLookDir p))) < 3 := by
      refine lt_of_le_of_ne hle fun heq ↦ hne_top ?_
      apply Submodule.eq_top_of_finrank_eq
      rwa [finrank_euclideanSpace_fin]
    exact not_isBlockObservable_indirectTie_of_rank_lt_three p rE w_int w_es hlt hobs
  · intro hspan
    have hpd := posDef_indirectTieFisher_of_span_eq_top p rE hrE hsat hw_int hw_es hspan
    rw [isBlockObservable_iff]
    intro v hv i
    have hv0 : v = 0 := by
      by_contra hvne
      have hpos := hpd.dotProduct_mulVec_pos hvne
      rw [hv, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [hv0, Pi.zero_apply]

/-! ### 2. Direct Tie: Far-Field Δ-DOR Limit and Plane-of-Sky Rank-2 Ceiling -/

/-- Orthogonal projection `x - ⟪s, x⟫_ℝ • s` onto the plane of the sky perpendicular to unit
line-of-sight vector `s`. -/
def planeOfSkyProj (s x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x - ⟪s, x⟫_ℝ • s

/-- Definitional unfolding of `planeOfSkyProj`. -/
theorem planeOfSkyProj_def (s x : EuclideanSpace ℝ (Fin 3)) :
    planeOfSkyProj s x = x - ⟪s, x⟫_ℝ • s := by rfl

@[simp, grind =]
theorem planeOfSkyProj_apply (s x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    planeOfSkyProj s x a = x a - ⟪s, x⟫_ℝ * s a := by rfl

/-- For unit line-of-sight vector `s` (`‖s‖ = 1`), `planeOfSkyProj s x` is orthogonal to `s`. -/
theorem inner_planeOfSkyProj_self {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪s, planeOfSkyProj s x⟫_ℝ = 0 := by
  rw [planeOfSkyProj_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hs, one_pow, mul_one, sub_self]

private lemma planeOfSkyProj_sub (s x y : EuclideanSpace ℝ (Fin 3)) :
    planeOfSkyProj s (x - y) = planeOfSkyProj s x - planeOfSkyProj s y := by
  simp only [planeOfSkyProj_def, inner_sub_right, sub_smul]
  abel

private lemma inner_planeOfSkyProj_left (s x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪planeOfSkyProj s x, y⟫_ℝ = ⟪x, planeOfSkyProj s y⟫_ℝ := by
  simp only [planeOfSkyProj_def, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm s]
  ring

private lemma tendsto_sub_inv_smul_norm {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    (y : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun R : ℝ ↦ ‖s - R⁻¹ • y‖) atTop (𝓝 1) := by
  have hsub : Tendsto (fun R : ℝ ↦ s - R⁻¹ • y) atTop (𝓝 (s - (0 : ℝ) • y)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.smul_const y)
  rw [zero_smul, sub_zero] at hsub
  simpa only [hs] using hsub.norm

private lemma tendsto_norm_smul_sub_sub {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    (y : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun R : ℝ ↦ ‖R • s - y‖ - R) atTop (𝓝 (-⟪s, y⟫_ℝ)) := by
  have hnum : Tendsto (fun R : ℝ ↦ -2 * ⟪s, y⟫_ℝ + R⁻¹ * ‖y‖ ^ 2) atTop
      (𝓝 (-2 * ⟪s, y⟫_ℝ + 0 * ‖y‖ ^ 2)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul tendsto_const_nhds)
  have hden : Tendsto (fun R : ℝ ↦ ‖s - R⁻¹ • y‖ + 1) atTop (𝓝 (1 + 1)) :=
    (tendsto_sub_inv_smul_norm hs y).add tendsto_const_nhds
  have hdiv := hnum.div hden (by norm_num)
  have hlim_eq : (-2 * ⟪s, y⟫_ℝ + 0 * ‖y‖ ^ 2) / (1 + 1) = -⟪s, y⟫_ℝ := by ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hR_ne : R ≠ 0 := hR.ne'
  have hscale : R • s - y = R • (s - R⁻¹ • y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hR_ne, one_smul]
  have hnorm_scale : ‖R • s - y‖ = R * ‖s - R⁻¹ • y‖ := by
    rw [hscale, norm_smul, Real.norm_of_nonneg hR.le]
  have hsq : ‖R • s - y‖ ^ 2 - R ^ 2 = R * (-2 * ⟪s, y⟫_ℝ + R⁻¹ * ‖y‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hR.le, hs, mul_one,
      real_inner_smul_left]
    field_simp [hR_ne]
    ring
  have hpos_den : ‖s - R⁻¹ • y‖ + 1 ≠ 0 := by positivity
  have hprod : (‖R • s - y‖ - R) * (R * (‖s - R⁻¹ • y‖ + 1)) =
      R * (-2 * ⟪s, y⟫_ℝ + R⁻¹ * ‖y‖ ^ 2) := by
    calc (‖R • s - y‖ - R) * (R * (‖s - R⁻¹ • y‖ + 1))
        = (‖R • s - y‖ - R) * (‖R • s - y‖ + R) := by rw [hnorm_scale]; ring
      _ = ‖R • s - y‖ ^ 2 - R ^ 2 := by ring
      _ = R * (-2 * ⟪s, y⟫_ℝ + R⁻¹ * ‖y‖ ^ 2) := hsq
  have hprod' : (‖R • s - y‖ - R) * (‖s - R⁻¹ • y‖ + 1) =
      -2 * ⟪s, y⟫_ℝ + R⁻¹ * ‖y‖ ^ 2 :=
    mul_left_cancel₀ hR_ne (by linear_combination hprod)
  change (-2 * ⟪s, y⟫_ℝ + R⁻¹ * ‖y‖ ^ 2) / (‖s - R⁻¹ • y‖ + 1) = ‖R • s - y‖ - R
  exact (div_eq_iff hpos_den).mpr hprod'.symm

/-- **Far-field Δ-DOR delay limit**: as range `R → ∞` along a unit direction `s` (`‖s‖ = 1`),
the exact near-field range difference `‖R • s - y₁‖ - ‖R • s - y₂‖` converges to the classical
plane-wave projection `⟪s, y₂ - y₁⟫_ℝ`. -/
theorem tendsto_vlbiDelay_farField {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    (y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun R : ℝ ↦ ‖R • s - y₁‖ - ‖R • s - y₂‖) atTop (𝓝 ⟪s, y₂ - y₁⟫_ℝ) := by
  have hsub := (tendsto_norm_smul_sub_sub hs y₁).sub (tendsto_norm_smul_sub_sub hs y₂)
  have hlim : -⟪s, y₁⟫_ℝ - -⟪s, y₂⟫_ℝ = ⟪s, y₂ - y₁⟫_ℝ := by
    rw [inner_sub_right]
    ring
  rw [hlim] at hsub
  refine hsub.congr fun R ↦ ?_
  ring

/-- Far-field Δ-DOR limit specialized directly to the cluster observable `vlbiDelay rE b`. -/
theorem tendsto_vlbiDelay_cluster_farField {nE K : ℕ} {s : EuclideanSpace ℝ (Fin 3)}
    (hs : ‖s‖ = 1) (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (b : EarthPairIdx nE)
    (q : ℝ → ClusterPos K) (hq : ∀ R : ℝ, q R stationIdx = R • s) :
    Tendsto (fun R : ℝ ↦ vlbiDelay rE b (q R)) atTop (𝓝 ⟪s, rE b.1.2 - rE b.1.1⟫_ℝ) := by
  have heq : (fun R : ℝ ↦ vlbiDelay rE b (q R)) =
      fun R : ℝ ↦ ‖R • s - rE b.1.1‖ - ‖R • s - rE b.1.2‖ := by
    ext R
    rw [vlbiDelay_def, hq R]
  rw [heq]
  exact tendsto_vlbiDelay_farField hs (rE b.1.1) (rE b.1.2)

private lemma tendsto_scaled_unitDir_sub_self {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    (y : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun R : ℝ ↦ R • (unitDir (R • s) y - s)) atTop (𝓝 (-planeOfSkyProj s y)) := by
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun R ↦ s - R⁻¹ • y
  have hu_norm : Tendsto (fun R : ℝ ↦ ‖u R‖) atTop (𝓝 1) := tendsto_sub_inv_smul_norm hs y
  have hnum : Tendsto (fun R : ℝ ↦ 2 * ⟪s, y⟫_ℝ - R⁻¹ * ‖y‖ ^ 2) atTop
      (𝓝 (2 * ⟪s, y⟫_ℝ - 0 * ‖y‖ ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.mul tendsto_const_nhds)
  have hden : Tendsto (fun R : ℝ ↦ ‖u R‖ * (1 + ‖u R‖)) atTop (𝓝 (1 * (1 + 1))) :=
    hu_norm.mul (tendsto_const_nhds.add hu_norm)
  have hcoef : Tendsto (fun R : ℝ ↦ (2 * ⟪s, y⟫_ℝ - R⁻¹ * ‖y‖ ^ 2) / (‖u R‖ * (1 + ‖u R‖)))
      atTop (𝓝 ⟪s, y⟫_ℝ) := by
    have hd := hnum.div hden (by norm_num)
    have hval : (2 * ⟪s, y⟫_ℝ - 0 * ‖y‖ ^ 2) / (1 * (1 + 1)) = ⟪s, y⟫_ℝ := by ring
    rwa [hval] at hd
  have hinv : Tendsto (fun R : ℝ ↦ ‖u R‖⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hu_norm.inv₀ one_ne_zero
  have hvec : Tendsto
      (fun R : ℝ ↦ ((2 * ⟪s, y⟫_ℝ - R⁻¹ * ‖y‖ ^ 2) / (‖u R‖ * (1 + ‖u R‖))) • s - ‖u R‖⁻¹ • y)
      atTop (𝓝 (-planeOfSkyProj s y)) := by
    have hv := (hcoef.smul_const s).sub (hinv.smul_const y)
    have hlim : ⟪s, y⟫_ℝ • s - (1 : ℝ) • y = -planeOfSkyProj s y := by
      rw [one_smul, planeOfSkyProj_def]
      abel
    rwa [hlim] at hv
  refine hvec.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 ‖y‖)] with R hR
  have hR_pos : 0 < R := lt_of_le_of_lt (le_max_left 0 ‖y‖) hR
  have hR_gt_y : ‖y‖ < R := lt_of_le_of_lt (le_max_right 0 ‖y‖) hR
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hscale : R • s - y = R • u R := by
    dsimp only [u]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hR_ne, one_smul]
  have hu_pos : 0 < ‖u R‖ := by
    have htri : ‖R • s‖ - ‖y‖ ≤ ‖R • s - y‖ := norm_sub_norm_le (R • s) y
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hs, mul_one, hscale, norm_smul,
      Real.norm_of_nonneg hR_pos.le] at htri
    nlinarith
  have hu_ne : ‖u R‖ ≠ 0 := hu_pos.ne'
  have hden_ne : ‖u R‖ * (1 + ‖u R‖) ≠ 0 := by positivity
  have hunit : unitDir (R • s) y = ‖u R‖⁻¹ • u R := by
    rw [unitDir_def, hscale, norm_smul, Real.norm_of_nonneg hR_pos.le, mul_inv, smul_smul]
    congr 1
    field_simp [hR_ne, hu_ne]
  have hu_sq : 1 - ‖u R‖ ^ 2 = 2 * R⁻¹ * ⟪s, y⟫_ℝ - R⁻¹ ^ 2 * ‖y‖ ^ 2 := by
    have hnsq : ‖u R‖ ^ 2 = 1 - 2 * R⁻¹ * ⟪s, y⟫_ℝ + R⁻¹ ^ 2 * ‖y‖ ^ 2 := by
      dsimp only [u]
      rw [norm_sub_sq_real, hs, one_pow, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    linarith
  have hscalar : R * (‖u R‖⁻¹ - 1) =
      (2 * ⟪s, y⟫_ℝ - R⁻¹ * ‖y‖ ^ 2) / (‖u R‖ * (1 + ‖u R‖)) := by
    rw [eq_div_iff hden_ne]
    have hmul1 : (‖u R‖⁻¹ - 1) * (‖u R‖ * (1 + ‖u R‖)) = 1 - ‖u R‖ ^ 2 := by
      field_simp [hu_ne]
      ring
    calc R * (‖u R‖⁻¹ - 1) * (‖u R‖ * (1 + ‖u R‖))
        = R * ((‖u R‖⁻¹ - 1) * (‖u R‖ * (1 + ‖u R‖))) := by ring
      _ = R * (1 - ‖u R‖ ^ 2) := by rw [hmul1]
      _ = R * (2 * R⁻¹ * ⟪s, y⟫_ℝ - R⁻¹ ^ 2 * ‖y‖ ^ 2) := by rw [hu_sq]
      _ = 2 * ⟪s, y⟫_ℝ - R⁻¹ * ‖y‖ ^ 2 := by field_simp [hR_ne]
  change ((2 * ⟪s, y⟫_ℝ - R⁻¹ * ‖y‖ ^ 2) / (‖u R‖ * (1 + ‖u R‖))) • s - ‖u R‖⁻¹ • y =
    R • (unitDir (R • s) y - s)
  rw [hunit, ← hscalar]
  ext a
  dsimp only [u]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hR_ne]
  ring

/-- **Far-field scaled baseline gradient limit**: as range `R → ∞` along unit direction `s`
(`‖s‖ = 1`), the `R`-scaled VLBI look-direction difference
`R • (unitDir (R • s) y₁ - unitDir (R • s) y₂)` converges to `-planeOfSkyProj s (y₁ - y₂)`. -/
theorem tendsto_scaled_vlbiGrad_planeOfSky {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    (y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun R : ℝ ↦ R • (unitDir (R • s) y₁ - unitDir (R • s) y₂))
      atTop (𝓝 (-planeOfSkyProj s (y₁ - y₂))) := by
  have hsub := (tendsto_scaled_unitDir_sub_self hs y₁).sub
    (tendsto_scaled_unitDir_sub_self hs y₂)
  have hlim : -planeOfSkyProj s y₁ - -planeOfSkyProj s y₂ = -planeOfSkyProj s (y₁ - y₂) := by
    rw [planeOfSkyProj_sub]
    abel
  rw [hlim] at hsub
  refine hsub.congr fun R ↦ ?_
  rw [← smul_sub]
  congr 1
  abel

/-- Far-field `R`-scaled station VLBI Jacobian on `Fin 3`, whose row for baseline `b` is
`-planeOfSkyProj s (rE b.1.1 - rE b.1.2)`. -/
def farFieldVlbiStationJacobian {nE : ℕ} (s : EuclideanSpace ℝ (Fin 3))
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) : Matrix (EarthPairIdx nE) (Fin 3) ℝ :=
  fun b a ↦ -(planeOfSkyProj s (rE b.1.1 - rE b.1.2)) a

/-- Definitional unfolding of `farFieldVlbiStationJacobian`. -/
theorem farFieldVlbiStationJacobian_def {nE : ℕ} (s : EuclideanSpace ℝ (Fin 3))
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) :
    farFieldVlbiStationJacobian s rE =
      fun b a ↦ -(planeOfSkyProj s (rE b.1.1 - rE b.1.2)) a := by rfl

/-- Action of `farFieldVlbiStationJacobian s rE` on a 3-D station displacement `v : Fin 3 → ℝ`. -/
@[simp, grind =]
theorem farFieldVlbiStationJacobian_mulVec {nE : ℕ} (s : EuclideanSpace ℝ (Fin 3))
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℝ) (b : EarthPairIdx nE) :
    (farFieldVlbiStationJacobian s rE *ᵥ v) b =
      -⟪planeOfSkyProj s (rE b.1.1 - rE b.1.2), vec3ToEucl v⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, farFieldVlbiStationJacobian_def,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_vec3ToEucl, dotProduct,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- The Earth–Moon line-of-sight vector `s` (`‖s‖ = 1`) lies in the null space of the far-field
station VLBI Jacobian for every Earth network `rE`. -/
theorem los_mem_ker_farFieldVlbi {nE : ℕ} {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) :
    farFieldVlbiStationJacobian s rE *ᵥ s.ofLp = 0 := by
  ext b
  rw [Pi.zero_apply, farFieldVlbiStationJacobian_mulVec, vec3ToEucl_ofLp, real_inner_comm,
    inner_planeOfSkyProj_self hs, neg_zero]

/-- **Plane-of-sky rank-2 ceiling**: for any unit line-of-sight vector `s` (`‖s‖ = 1`) and any
number `nE` of Earth stations, single-epoch far-field VLBI has rank at most `2` on the surface
station's 3-D position. -/
theorem rank_farFieldVlbi_le_two {nE : ℕ} {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (LinearMap.range (farFieldVlbiStationJacobian s rE).mulVecLin) ≤ 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (farFieldVlbiStationJacobian s rE).mulVecLin
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 3)), Fintype.card_fin]
  rw [hdim] at hrn
  have hs_ne : s.ofLp ≠ 0 := fun h0 ↦ by
    have hs0 : s = 0 := by ext i; exact congrFun h0 i
    rw [hs0, norm_zero] at hs
    exact zero_ne_one hs
  have hle : Submodule.span ℝ {s.ofLp} ≤
      LinearMap.ker (farFieldVlbiStationJacobian s rE).mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact los_mem_ker_farFieldVlbi hs rE
  have hker : 1 ≤ Module.finrank ℝ
      (LinearMap.ker (farFieldVlbiStationJacobian s rE).mulVecLin) := by
    rw [← finrank_span_singleton (K := ℝ) hs_ne]
    exact Submodule.finrank_mono hle
  omega

/-- With at most two Earth stations (`nE ≤ 2`), single-epoch far-field VLBI informs at most `1`
station axis. -/
theorem rank_farFieldVlbi_le_one_of_le_two {nE : ℕ} (hn : nE ≤ 2)
    (s : EuclideanSpace ℝ (Fin 3)) (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (LinearMap.range (farFieldVlbiStationJacobian s rE).mulVecLin) ≤ 1 := by
  have hle : Module.finrank ℝ (LinearMap.range (farFieldVlbiStationJacobian s rE).mulVecLin) ≤
      Module.finrank ℝ (EarthPairIdx nE → ℝ) :=
    Submodule.finrank_le _
  have hdim : Module.finrank ℝ (EarthPairIdx nE → ℝ) = Fintype.card (EarthPairIdx nE) :=
    Module.finrank_eq_card_basis (Pi.basisFun ℝ (EarthPairIdx nE))
  rw [hdim] at hle
  have hcard : Fintype.card (EarthPairIdx nE) ≤ 1 := by
    interval_cases nE <;> decide
  exact hle.trans hcard

/-- Three affinely independent Earth stations whose plane does not contain the line of sight `s`
achieve the exact plane-of-sky ceiling: `ker = span {s}` and `rank = 2`. -/
theorem ker_farFieldVlbi_eq_span_los_of_three {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    {rE : Fin 3 → EuclideanSpace ℝ (Fin 3)} (haff : AffineIndependent ℝ rE)
    (hs_not_mem : s ∉ (affineSpan ℝ (Set.range rE)).direction) :
    LinearMap.ker (farFieldVlbiStationJacobian s rE).mulVecLin = Submodule.span ℝ {s.ofLp} ∧
      Module.finrank ℝ (LinearMap.range (farFieldVlbiStationJacobian s rE).mulVecLin) = 2 := by
  have hs_ne : s.ofLp ≠ 0 := fun h0 ↦ by
    have hs0 : s = 0 := by ext i; exact congrFun h0 i
    rw [hs0, norm_zero] at hs
    exact zero_ne_one hs
  have hker_eq : LinearMap.ker (farFieldVlbiStationJacobian s rE).mulVecLin =
      Submodule.span ℝ {s.ofLp} := by
    refine le_antisymm ?_ ?_
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      let x : EuclideanSpace ℝ (Fin 3) := vec3ToEucl v
      let w : EuclideanSpace ℝ (Fin 3) := planeOfSkyProj s x
      have hw_pair : ∀ b : EarthPairIdx 3, ⟪rE b.1.1 - rE b.1.2, w⟫_ℝ = 0 := fun b ↦ by
        have hb := congrFun hv b
        rw [farFieldVlbiStationJacobian_mulVec, Pi.zero_apply, neg_eq_zero,
          inner_planeOfSkyProj_left] at hb
        exact hb
      have hw_vsub : ∀ i : Fin 3, ⟪rE i - rE 0, w⟫_ℝ = 0 := fun i ↦ by
        fin_cases i
        · change ⟪rE 0 - rE 0, w⟫_ℝ = 0
          rw [sub_self, inner_zero_left]
        · change ⟪rE 1 - rE 0, w⟫_ℝ = 0
          have hb := hw_pair ⟨(0, 1), by decide⟩
          dsimp only at hb
          rw [show rE 1 - rE 0 = -(rE 0 - rE 1) by abel, inner_neg_left, hb, neg_zero]
        · change ⟪rE 2 - rE 0, w⟫_ℝ = 0
          have hb := hw_pair ⟨(0, 2), by decide⟩
          dsimp only at hb
          rw [show rE 2 - rE 0 = -(rE 0 - rE 2) by abel, inner_neg_left, hb, neg_zero]
      let D := (affineSpan ℝ (Set.range rE)).direction
      have hD_le_ker : D ≤ LinearMap.ker (innerSL ℝ w).toLinearMap := by
        dsimp only [D]
        rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ rE 0]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        change ⟪w, rE i - rE 0⟫_ℝ = 0
        rw [real_inner_comm]
        exact hw_vsub i
      have hli := (affineIndependent_iff_linearIndependent_vsub ℝ rE 0).mp haff
      have hspan_le_D : Submodule.span ℝ (Set.range fun i : {i : Fin 3 // i ≠ 0} ↦ rE i -ᵥ rE 0) ≤
          D := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ (Set.range rE) ⟨i.1, rfl⟩)
          (subset_affineSpan ℝ (Set.range rE) ⟨0, rfl⟩)
      have hfin_D : 2 ≤ Module.finrank ℝ D := by
        have hcard : Fintype.card {i : Fin 3 // i ≠ 0} = 2 := by decide
        rw [← hcard, ← finrank_span_eq_card hli]
        exact Submodule.finrank_mono hspan_le_D
      let E : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := D ⊔ Submodule.span ℝ {s}
      have hlt_sup : D < E := by
        refine lt_of_le_of_ne le_sup_left fun heq ↦ hs_not_mem ?_
        have hs_mem : s ∈ E :=
          Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton s))
        rwa [← heq] at hs_mem
      have hfin_lt : Module.finrank ℝ D < Module.finrank ℝ E :=
        Submodule.finrank_lt_finrank_of_lt hlt_sup
      have hfin_le : Module.finrank ℝ E ≤ 3 := by
        simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le E
      have hsup_top : E = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_euclideanSpace_fin]
        omega
      have hs_le_ker : Submodule.span ℝ {s} ≤ LinearMap.ker (innerSL ℝ w).toLinearMap := by
        rw [Submodule.span_singleton_le_iff_mem]
        change ⟪w, s⟫_ℝ = 0
        rw [real_inner_comm]
        exact inner_planeOfSkyProj_self hs x
      have htop_le : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤
          LinearMap.ker (innerSL ℝ w).toLinearMap := by
        rw [← hsup_top]
        exact sup_le hD_le_ker hs_le_ker
      have hw_self : ⟪w, w⟫_ℝ = 0 := htop_le Submodule.mem_top
      have hw0 : planeOfSkyProj s x = 0 := inner_self_eq_zero.mp hw_self
      let c : ℝ := ⟪s, x⟫_ℝ
      have hx_eq : x = c • s := sub_eq_zero.mp (by rwa [planeOfSkyProj_def] at hw0)
      have hv_eq : v = c • s.ofLp := by
        change x.ofLp = c • s.ofLp
        rw [hx_eq, WithLp.ofLp_smul]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton s.ofLp))
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact los_mem_ker_farFieldVlbi hs rE
  refine ⟨hker_eq, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (farFieldVlbiStationJacobian s rE).mulVecLin
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 3)), Fintype.card_fin]
  rw [hdim, hker_eq, finrank_span_singleton hs_ne] at hrn
  omega

/-! ### 3. Restore-vs-Sharpen Design Law -/

/-- **Sparse restoration**: when the station-to-satellite look-direction cone has rank `< 3`,
range-only tracking leaves the lunar surface station unobservable, whereas adding Earth-baseline
VLBI baselines that close the residual station null space makes `jointPositionalFisher` positive
definite and restores 3-D station observability. -/
theorem vlbi_restores_sparse_station {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w_int : PairIdx K → ℝ}
    {w_es : EarthSatIdx nE K → ℝ} {w_vlbi : EarthPairIdx nE → ℝ}
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    (hsat : ∀ k : Fin K, p (satIdx k) ∉ affineSpan ℝ (Set.range rE))
    (hsparse : Module.finrank ℝ (Submodule.span ℝ (Set.range (stationLookDir p))) < 3)
    (hclose : ∀ d : EuclideanSpace ℝ (Fin 3),
      (∀ k : Fin K, ⟪stationLookDir p k, d⟫_ℝ = 0) →
      (∀ b : EarthPairIdx nE,
        ⟪unitDir (p stationIdx) (rE b.1.1) - unitDir (p stationIdx) (rE b.1.2), d⟫_ℝ = 0) →
      d = 0)
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek)
    (hw_vlbi : ∀ b, 0 < w_vlbi b) :
    ¬ IsBlockObservable stationPosEmbed (indirectTieFisher p rE w_int w_es) ∧
      (jointPositionalFisher p rE w_int w_es w_vlbi).PosDef ∧
      IsBlockObservable stationPosEmbed (jointPositionalFisher p rE w_int w_es w_vlbi) := by
  have hunobs := not_isBlockObservable_indirectTie_of_rank_lt_three p rE w_int w_es hsparse
  have hpsd_ind :=
    posSemidef_indirectTieFisher p rE (fun e ↦ (hw_int e).le) (fun ek ↦ (hw_es ek).le)
  have hpsd_vlbi := posSemidef_vlbiFisher p rE (fun b ↦ (hw_vlbi b).le)
  have hpd_joint : (jointPositionalFisher p rE w_int w_es w_vlbi).PosDef := by
    refine posDef_of_posSemidef_of_mulVec_eq_zero
      (posSemidef_jointPositionalFisher p rE (fun e ↦ (hw_int e).le) (fun ek ↦ (hw_es ek).le)
        (fun b ↦ (hw_vlbi b).le))
      fun v hv ↦ ?_
    let u := (posFlatEquiv K).symm v
    have hv_eq : posFlatEquiv K u = v := (posFlatEquiv K).apply_symm_apply v
    have hmem : posFlatEquiv K u ∈ LinearMap.ker
        (indirectTieFisher p rE w_int w_es + vlbiFisher p rE w_vlbi).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← jointPositionalFisher_def, hv_eq]
      exact hv
    rw [ker_add_of_posSemidef hpsd_ind hpsd_vlbi, Submodule.mem_inf, LinearMap.mem_ker,
      LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hmem
    obtain ⟨hu_sat, hu_look⟩ :=
      (ker_indirectTieFisher_iff p u rE hrE hsat hw_int hw_es).mp hmem.1
    have hvlbi_ker : vlbiJacobian p rE *ᵥ posFlatEquiv K u = 0 := by
      have hv2 := hmem.2
      rwa [vlbiFisher_def, fisherMatrix_mulVec_eq_zero_iff _ hw_vlbi] at hv2
    have hst0 : u stationIdx = 0 :=
      hclose (u stationIdx) hu_look fun b ↦ by
        simpa only [vlbiJacobian_mulVec, Pi.zero_apply] using congrFun hvlbi_ker b
    have hu0 : u = 0 := by
      rw [← stationOnlyVel_eq_of_satIdx_eq_zero hu_sat, hst0]
      ext q a
      rcases q with ⟨⟩ | k <;> rfl
    rw [← hv_eq, hu0, map_zero]
  refine ⟨hunobs, hpd_joint, ?_⟩
  rw [isBlockObservable_iff]
  intro v hv i
  have hv0 : v = 0 := by
    by_contra hvne
    have hpos := hpd_joint.dotProduct_mulVec_pos hvne
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [hv0, Pi.zero_apply]

/-- **Rich sharpening**: when the station-to-satellite look directions already span `ℝ³`, the
indirect tie alone makes `indirectTieFisher` positive definite and observes the station, while
adding Earth-baseline VLBI preserves positive definiteness and tightens both the inverse Fisher
matrix in Loewner order and the 3-D station Cramér–Rao variance trace. -/
theorem vlbi_sharpens_rich_station {nE K : ℕ} (p : ClusterPos K)
    (rE : Fin nE → EuclideanSpace ℝ (Fin 3)) {w_int : PairIdx K → ℝ}
    {w_es : EarthSatIdx nE K → ℝ} {w_vlbi : EarthPairIdx nE → ℝ}
    (hrE : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range rE)).direction)
    (hsat : ∀ k : Fin K, p (satIdx k) ∉ affineSpan ℝ (Set.range rE))
    (hrich : Submodule.span ℝ (Set.range (stationLookDir p)) = ⊤)
    (hw_int : ∀ e, 0 < w_int e) (hw_es : ∀ ek, 0 < w_es ek)
    (hw_vlbi : ∀ b, 0 ≤ w_vlbi b) :
    (indirectTieFisher p rE w_int w_es).PosDef ∧
      IsBlockObservable stationPosEmbed (indirectTieFisher p rE w_int w_es) ∧
      (jointPositionalFisher p rE w_int w_es w_vlbi).PosDef ∧
      (jointPositionalFisher p rE w_int w_es w_vlbi)⁻¹ ≤
        (indirectTieFisher p rE w_int w_es)⁻¹ ∧
      (∑ a : Fin 3,
          (jointPositionalFisher p rE w_int w_es w_vlbi)⁻¹
            (stationPosEmbed a) (stationPosEmbed a) ≤
        ∑ a : Fin 3,
          (indirectTieFisher p rE w_int w_es)⁻¹
            (stationPosEmbed a) (stationPosEmbed a)) := by
  have hpd_ind := posDef_indirectTieFisher_of_span_eq_top p rE hrE hsat hw_int hw_es hrich
  have hobs_ind := (isBlockObservable_indirectTieFisher_iff p rE hrE hsat hw_int hw_es).mpr hrich
  have hpsd_vlbi := posSemidef_vlbiFisher p rE hw_vlbi
  have hpd_joint : (jointPositionalFisher p rE w_int w_es w_vlbi).PosDef := by
    refine posDef_of_posSemidef_of_mulVec_eq_zero
      (posSemidef_jointPositionalFisher p rE (fun e ↦ (hw_int e).le) (fun ek ↦ (hw_es ek).le)
        hw_vlbi)
      fun v hv ↦ ?_
    have hmem : v ∈ LinearMap.ker
        (indirectTieFisher p rE w_int w_es + vlbiFisher p rE w_vlbi).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← jointPositionalFisher_def]
      exact hv
    rw [ker_add_of_posSemidef hpd_ind.posSemidef hpsd_vlbi, Submodule.mem_inf, LinearMap.mem_ker,
      Matrix.mulVecLin_apply] at hmem
    by_contra hvne
    have hpos := hpd_ind.dotProduct_mulVec_pos hvne
    rw [hmem.1, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hinv_le : (jointPositionalFisher p rE w_int w_es w_vlbi)⁻¹ ≤
      (indirectTieFisher p rE w_int w_es)⁻¹ := by
    rw [jointPositionalFisher_def]
    exact inv_le_inv_of_append_posDef hpd_ind hpsd_vlbi
  refine ⟨hpd_ind, hobs_ind, hpd_joint, hinv_le, Finset.sum_le_sum fun a _ ↦ ?_⟩
  have hdiff : ((indirectTieFisher p rE w_int w_es)⁻¹ -
      (jointPositionalFisher p rE w_int w_es w_vlbi)⁻¹).PosSemidef :=
    Matrix.le_iff.mp hinv_le
  let e : PosCoord K → ℝ := Pi.single (stationPosEmbed a) 1
  have hnn : 0 ≤ star e ⬝ᵥ (((indirectTieFisher p rE w_int w_es)⁻¹ -
      (jointPositionalFisher p rE w_int w_es w_vlbi)⁻¹) *ᵥ e) :=
    hdiff.dotProduct_mulVec_nonneg e
  have heval : star e ⬝ᵥ (((indirectTieFisher p rE w_int w_es)⁻¹ -
      (jointPositionalFisher p rE w_int w_es w_vlbi)⁻¹) *ᵥ e) =
      (indirectTieFisher p rE w_int w_es)⁻¹ (stationPosEmbed a) (stationPosEmbed a) -
      (jointPositionalFisher p rE w_int w_es w_vlbi)⁻¹
        (stationPosEmbed a) (stationPosEmbed a) := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
  linarith

end Papers.arxiv_2607_02566
