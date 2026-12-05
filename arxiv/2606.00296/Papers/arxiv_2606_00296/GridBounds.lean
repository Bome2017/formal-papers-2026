module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Unique Subedi and Ambuj Tewari, "Is Zero-Shot Super-Resolution Possible in Operator Learning?",
arXiv:2606.00296 (v1), https://arxiv.org/abs/2606.00296. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_00296.Defs
public import Papers.arxiv_2606_00296.UpperBound

/-!
# Uniform Grid Zero-Shot Super-Resolution Generalization Bounds

This module specializes the zero-shot super-resolution generalization framework of Unique Subedi
and Ambuj Tewari, *"Is Zero-Shot Super-Resolution Possible in Operator Learning?"*
(`arXiv:2606.00296v1`), to uniform grids on `[0, 1)^d`:

1. **Uniform grid nearest-neighbor specialization** (Section 5.1, Corollary 1, and Appendix C):
   coordinate-wise nearest-neighbor index rounding
   `Papers.arxiv_2606_00296.uniformNearestCoord` and grid map
   `Papers.arxiv_2606_00296.uniformNearestMap`, nearest-neighbor optimality
   `Papers.arxiv_2606_00296.uniformNearestMap_isNearestNeighbor`, directed Hausdorff coverage
   bound `Papers.arxiv_2606_00296.directedHausdorffDist_uniformGrid_le`, load bounds
   `Papers.arxiv_2606_00296.nnLoad_uniformNearestMap_le` and
   `Papers.arxiv_2606_00296.loadBalancingFactor_uniformGrid_le`, and the uniform-grid
   generalization bound `Papers.arxiv_2606_00296.uniformGrid_generalization_bound`.
2. **Refined uniform grid bound** (Section 5.1 and Appendix D):
   coordinate-wise floor-rounding map `Papers.arxiv_2606_00296.uniformFloorMap`, pointwise
   distance bound `Papers.arxiv_2606_00296.dist_uniformFloorMap_le`, exact unseen fiber
   cardinality `Papers.arxiv_2606_00296.card_filter_uniformFloorMap`, refined uniform-grid bound
   `Papers.arxiv_2606_00296.uniformGrid_generalization_bound_refined`, and resolution-explicit
   simplified bound `Papers.arxiv_2606_00296.uniformGrid_generalization_bound_simplified`.

## Main declarations

* `Papers.arxiv_2606_00296.uniformNearestCoord`, `Papers.arxiv_2606_00296.uniformNearestMap`,
  `Papers.arxiv_2606_00296.uniformNearestMap_isNearestNeighbor`
* `Papers.arxiv_2606_00296.directedHausdorffDist_uniformGrid_le`,
  `Papers.arxiv_2606_00296.nnLoad_uniformNearestMap_le`,
  `Papers.arxiv_2606_00296.loadBalancingFactor_uniformGrid_le`,
  `Papers.arxiv_2606_00296.uniformGrid_generalization_bound`
* `Papers.arxiv_2606_00296.uniformFloorMap`,
  `Papers.arxiv_2606_00296.dist_uniformFloorMap_le`,
  `Papers.arxiv_2606_00296.card_filter_uniformFloorMap`,
  `Papers.arxiv_2606_00296.uniformGrid_generalization_bound_refined`,
  `Papers.arxiv_2606_00296.uniformGrid_generalization_bound_simplified`

## Source correspondence

* Section 5.1 and Appendix C:
  `uniformNearestCoord`, `uniformNearestMap`, `uniformNearestMap_isNearestNeighbor`,
  `directedHausdorffDist_uniformGrid_le`, `nnLoad_uniformNearestMap_le`,
  `loadBalancingFactor_uniformGrid_le`, `uniformGrid_generalization_bound`.
* Section 5.1 (refined uniform-grid bounds) and Appendix D:
  `uniformFloorMap`, `dist_uniformFloorMap_le`, `card_filter_uniformFloorMap`,
  `uniformGrid_generalization_bound_refined`, `uniformGrid_generalization_bound_simplified`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_00296

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Uniform Grid Specialization -/

/-- Coordinate-wise nearest-neighbor index map sending `r` to the closest index to `r / m` in
`{0, ..., N₁ - 1}` (rounding half-integer ties down and clamping at `N₁ - 1`). -/
def uniformNearestCoord (N₁ m : ℕ) (r : ℕ) : ℕ :=
  min (N₁ - 1) ((2 * r + m - 1) / (2 * m))

/-- Definitional equation for `uniformNearestCoord`. -/
theorem uniformNearestCoord_eq (N₁ m r : ℕ) :
    uniformNearestCoord N₁ m r = min (N₁ - 1) ((2 * r + m - 1) / (2 * m)) := rfl

/-- When `0 < N₁`, `uniformNearestCoord N₁ m r` lies strictly below `N₁`. -/
theorem uniformNearestCoord_lt {N₁ : ℕ} (hN₁ : 0 < N₁) (m r : ℕ) :
    uniformNearestCoord N₁ m r < N₁ := by
  rw [uniformNearestCoord_eq]
  exact lt_of_le_of_lt (min_le_left _ _) (Nat.pred_lt hN₁.ne')

/-- Explicit nearest-neighbor map from the fine uniform grid `uniformGrid d (m * N₁)` to the
coarse uniform grid `uniformGrid d N₁`, rounding each coordinate `r_j / m` to its nearest coarse
index with ties rounded down and boundary values clamped to `N₁ - 1`. -/
noncomputable def uniformNearestMap (d N₁ m : ℕ) (hN₁ : 0 < N₁) (_hm : 0 < m)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  uniformGridPoint d N₁ (fun j ↦
    ⟨uniformNearestCoord N₁ m (Nat.floor (((m * N₁ : ℕ) : ℝ) * y j)),
      uniformNearestCoord_lt hN₁ m _⟩)

/-- Definitional equation for `uniformNearestMap`. -/
theorem uniformNearestMap_eq (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    (y : EuclideanSpace ℝ (Fin d)) :
    uniformNearestMap d N₁ m hN₁ hm y =
      uniformGridPoint d N₁ (fun j ↦
        ⟨uniformNearestCoord N₁ m (Nat.floor (((m * N₁ : ℕ) : ℝ) * y j)),
          uniformNearestCoord_lt hN₁ m _⟩) := rfl

/-- Action of `uniformNearestMap` on a fine uniform grid point `uniformGridPoint d (m * N₁) r`. -/
@[simp]
theorem uniformNearestMap_uniformGridPoint (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    (r : Fin d → Fin (m * N₁)) :
    uniformNearestMap d N₁ m hN₁ hm (uniformGridPoint d (m * N₁) r) =
      uniformGridPoint d N₁ (fun j ↦
        ⟨uniformNearestCoord N₁ m (r j).val, uniformNearestCoord_lt hN₁ m _⟩) := by
  rw [uniformNearestMap_eq]
  congr 1
  ext j
  simp only [uniformGridPoint_apply]
  have hpos : (0 : ℝ) < ((m * N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (mul_pos hm hN₁)
  rw [mul_div_cancel₀ _ hpos.ne', Nat.floor_natCast]

/-- Every image point of `uniformNearestMap` belongs to `uniformGrid d N₁ hN₁`. -/
theorem uniformNearestMap_mem (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    (y : EuclideanSpace ℝ (Fin d)) :
    uniformNearestMap d N₁ m hN₁ hm y ∈ uniformGrid d N₁ hN₁ := by
  rw [uniformNearestMap_eq, mem_uniformGrid_iff]
  exact ⟨_, rfl⟩

private lemma abs_sub_mul_uniformNearestCoord_le {N₁ m : ℕ} (hm : 0 < m) (r : ℕ)
    (t : Fin N₁) :
    |(r : ℝ) - (m : ℝ) * (uniformNearestCoord N₁ m r : ℝ)| ≤
      |(r : ℝ) - (m : ℝ) * (t : ℝ)| := by
  rw [uniformNearestCoord_eq]
  set q : ℕ := (2 * r + m - 1) / (2 * m)
  have h2m_pos : 0 < 2 * m := by positivity
  have ht_le : t.val ≤ N₁ - 1 := Nat.le_pred_of_lt t.isLt
  rcases le_total q (N₁ - 1) with hq_le | hq_ge
  · rw [min_eq_right hq_le]
    have hq1 : q * (2 * m) ≤ 2 * r + m - 1 := (Nat.le_div_iff_mul_le h2m_pos).mp le_rfl
    have hq_lt : (2 * r + m - 1) / (2 * m) < q + 1 := Nat.lt_succ_self q
    have hq2 : 2 * r + m - 1 < (q + 1) * (2 * m) :=
      (Nat.div_lt_iff_lt_mul h2m_pos).mp hq_lt
    have hq1_nat : 2 * m * q + 1 ≤ 2 * r + m := by
      rw [mul_comm q (2 * m)] at hq1
      omega
    have hq2_nat : 2 * r + m ≤ 2 * m * (q + 1) := by
      rw [mul_comm (q + 1) (2 * m)] at hq2
      omega
    have hq1_r : 2 * (m : ℝ) * (q : ℝ) + 1 ≤ 2 * (r : ℝ) + (m : ℝ) := by
      exact_mod_cast hq1_nat
    have hq2_r : 2 * (r : ℝ) + (m : ℝ) ≤ 2 * (m : ℝ) * ((q : ℝ) + 1) := by
      exact_mod_cast hq2_nat
    have hmid : |(r : ℝ) - (m : ℝ) * (q : ℝ)| ≤ (m : ℝ) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rcases lt_trichotomy t.val q with htq | hteq | hqt
    · have ht_succ : (t : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast htq
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hle_t : (m : ℝ) * (t : ℝ) ≤ (r : ℝ) - (m : ℝ) / 2 := by nlinarith
      have hge_abs : (m : ℝ) / 2 ≤ |(r : ℝ) - (m : ℝ) * (t : ℝ)| :=
        le_trans (by linarith) (le_abs_self _)
      exact le_trans hmid hge_abs
    · have ht_r : (t : ℝ) = (q : ℝ) := congrArg Nat.cast hteq
      rw [ht_r]
    · have hq_succ : (q : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hqt
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hge_t : (r : ℝ) + (m : ℝ) / 2 ≤ (m : ℝ) * (t : ℝ) := by nlinarith
      have hge_abs : (m : ℝ) / 2 ≤ |(r : ℝ) - (m : ℝ) * (t : ℝ)| :=
        le_trans (by linarith) (neg_le_abs _)
      exact le_trans hmid hge_abs
  · rw [min_eq_left hq_ge]
    have hq1 : (N₁ - 1) * (2 * m) ≤ 2 * r + m - 1 :=
      (Nat.le_div_iff_mul_le h2m_pos).mp hq_ge
    have hq1_nat : 2 * m * (N₁ - 1) + 1 ≤ 2 * r + m := by
      rw [mul_comm (N₁ - 1) (2 * m)] at hq1
      omega
    have hq1_r : 2 * (m : ℝ) * ((N₁ - 1 : ℕ) : ℝ) + 1 ≤ 2 * (r : ℝ) + (m : ℝ) := by
      exact_mod_cast hq1_nat
    rcases eq_or_lt_of_le ht_le with ht_eq | ht_lt
    · have ht_r : (t : ℝ) = ((N₁ - 1 : ℕ) : ℝ) := congrArg Nat.cast ht_eq
      rw [ht_r]
    · have ht_succ : (t : ℝ) + 1 ≤ ((N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast ht_lt
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hpos_rt : 0 < (r : ℝ) - (m : ℝ) * (t : ℝ) := by nlinarith
      rw [abs_of_pos hpos_rt, abs_le]
      constructor <;> nlinarith

private lemma abs_sub_mul_uniformNearestCoord_le_self {N₁ m : ℕ} (hm : 0 < m)
    {r : ℕ} (hr : r < m * N₁) :
    |(r : ℝ) - (m : ℝ) * (uniformNearestCoord N₁ m r : ℝ)| ≤ (m : ℝ) := by
  let t0 : Fin N₁ := ⟨r / m, Nat.div_lt_of_lt_mul hr⟩
  have hopt := abs_sub_mul_uniformNearestCoord_le hm r t0
  have hdiv_mod : m * (r / m) + r % m = r := Nat.div_add_mod r m
  have hmod_lt : r % m < m := Nat.mod_lt r hm
  have hsub_eq : (r : ℝ) - (m : ℝ) * (t0 : ℝ) = ((r % m : ℕ) : ℝ) := by
    have hcast : (m : ℝ) * ((r / m : ℕ) : ℝ) + ((r % m : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast hdiv_mod
    simp only [t0]
    linarith
  have hbound : |(r : ℝ) - (m : ℝ) * (t0 : ℝ)| ≤ (m : ℝ) := by
    rw [hsub_eq, abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_of_lt (Nat.cast_lt.mpr hmod_lt)
  exact le_trans hopt hbound

private lemma dist_uniformGridPoint_le_of_coord {d N₁ m : ℕ} (hN₁ : 0 < N₁) (hm : 0 < m)
    (r : Fin d → Fin (m * N₁)) (t : Fin d → Fin N₁)
    (hcoord : ∀ j : Fin d, |((r j : ℕ) : ℝ) - (m : ℝ) * ((t j : ℕ) : ℝ)| ≤ (m : ℝ)) :
    dist (uniformGridPoint d (m * N₁) r) (uniformGridPoint d N₁ t) ≤
      Real.sqrt d / (N₁ : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hsq_coord : ∀ j : Fin d,
      dist (uniformGridPoint d (m * N₁) r j) (uniformGridPoint d N₁ t j) ^ 2 ≤
        (1 / (N₁ : ℝ)) ^ 2 := by
    intro j
    rw [uniformGridPoint_apply, uniformGridPoint_apply, Real.dist_eq]
    have hdiff : ((r j : ℕ) : ℝ) / ((m * N₁ : ℕ) : ℝ) - ((t j : ℕ) : ℝ) / (N₁ : ℝ) =
        (((r j : ℕ) : ℝ) - (m : ℝ) * ((t j : ℕ) : ℝ)) / ((m : ℝ) * (N₁ : ℝ)) := by
      push_cast
      field_simp [hm_pos.ne', hN₁_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hm_pos hN₁_pos)]
    have habs_le : |((r j : ℕ) : ℝ) - (m : ℝ) * ((t j : ℕ) : ℝ)| / ((m : ℝ) * (N₁ : ℝ)) ≤
        1 / (N₁ : ℝ) := by
      calc
        |((r j : ℕ) : ℝ) - (m : ℝ) * ((t j : ℕ) : ℝ)| / ((m : ℝ) * (N₁ : ℝ))
            ≤ (m : ℝ) / ((m : ℝ) * (N₁ : ℝ)) :=
          div_le_div_of_nonneg_right (hcoord j) (by positivity)
        _ = 1 / (N₁ : ℝ) := by
          field_simp [hm_pos.ne', hN₁_pos.ne']
    exact pow_le_pow_left₀ (by positivity) habs_le 2
  have hdist_sq : dist (uniformGridPoint d (m * N₁) r) (uniformGridPoint d N₁ t) ^ 2 ≤
      (Real.sqrt d / (N₁ : ℝ)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      ∑ j : Fin d, dist (uniformGridPoint d (m * N₁) r j) (uniformGridPoint d N₁ t j) ^ 2
          ≤ ∑ _j : Fin d, (1 / (N₁ : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hsq_coord j
      _ = (d : ℝ) * (1 / (N₁ : ℝ)) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Real.sqrt d / (N₁ : ℝ)) ^ 2 := by
        rw [div_pow (Real.sqrt d) (N₁ : ℝ), Real.sq_sqrt (Nat.cast_nonneg d)]
        ring
  exact le_of_sq_le_sq hdist_sq (by positivity)

/-- `uniformNearestMap` is a nearest-neighbor map from the fine uniform grid
`uniformGrid d (m * N₁)` to the coarse uniform grid `uniformGrid d N₁`. -/
theorem uniformNearestMap_isNearestNeighbor (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m) :
    IsNearestNeighborMap (uniformGrid d N₁ hN₁)
      (uniformGrid d (m * N₁) (mul_pos hm hN₁))
      (uniformNearestMap d N₁ m hN₁ hm) := by
  intro y hy
  refine ⟨uniformNearestMap_mem d N₁ m hN₁ hm y, fun z hz ↦ ?_⟩
  obtain ⟨r, rfl⟩ := (mem_uniformGrid_iff d (m * N₁) (mul_pos hm hN₁) y).mp hy
  obtain ⟨t, rfl⟩ := (mem_uniformGrid_iff d N₁ hN₁ z).mp hz
  rw [uniformNearestMap_uniformGridPoint]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hsq :
      dist (uniformGridPoint d (m * N₁) r)
          (uniformGridPoint d N₁ (fun j ↦
            ⟨uniformNearestCoord N₁ m (r j).val, uniformNearestCoord_lt hN₁ m _⟩)) ^ 2 ≤
        dist (uniformGridPoint d (m * N₁) r) (uniformGridPoint d N₁ t) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [uniformGridPoint_apply, Real.dist_eq]
    have hdiff1 :
        ((r j : ℕ) : ℝ) / ((m * N₁ : ℕ) : ℝ) -
          (uniformNearestCoord N₁ m (r j).val : ℝ) / (N₁ : ℝ) =
        (((r j : ℕ) : ℝ) - (m : ℝ) * (uniformNearestCoord N₁ m (r j).val : ℝ)) /
          ((m : ℝ) * (N₁ : ℝ)) := by
      push_cast
      field_simp [hm_pos.ne', hN₁_pos.ne']
    have hdiff2 :
        ((r j : ℕ) : ℝ) / ((m * N₁ : ℕ) : ℝ) - ((t j : ℕ) : ℝ) / (N₁ : ℝ) =
        (((r j : ℕ) : ℝ) - (m : ℝ) * ((t j : ℕ) : ℝ)) / ((m : ℝ) * (N₁ : ℝ)) := by
      push_cast
      field_simp [hm_pos.ne', hN₁_pos.ne']
    rw [hdiff1, hdiff2, abs_div, abs_div, abs_of_pos (mul_pos hm_pos hN₁_pos)]
    have hopt := div_le_div_of_nonneg_right
      (abs_sub_mul_uniformNearestCoord_le hm (r j).val (t j))
      (mul_pos hm_pos hN₁_pos).le
    exact pow_le_pow_left₀ (by positivity) hopt 2
  exact le_of_sq_le_sq hsq dist_nonneg

/-- Every point of `uniformGrid d (m * N₁)` is within Euclidean distance `√d / N₁` of its
`uniformNearestMap` image in `uniformGrid d N₁`. -/
theorem dist_uniformNearestMap_le (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ uniformGrid d (m * N₁) (mul_pos hm hN₁)) :
    dist y (uniformNearestMap d N₁ m hN₁ hm y) ≤ Real.sqrt d / (N₁ : ℝ) := by
  obtain ⟨r, rfl⟩ := (mem_uniformGrid_iff d (m * N₁) (mul_pos hm hN₁) y).mp hy
  rw [uniformNearestMap_uniformGridPoint]
  exact dist_uniformGridPoint_le_of_coord hN₁ hm r _ fun j ↦
    abs_sub_mul_uniformNearestCoord_le_self hm (r j).isLt

/-- The directed Hausdorff coverage from `uniformGrid d (m * N₁)` to `uniformGrid d N₁` is at
most `√d / N₁`. -/
theorem directedHausdorffDist_uniformGrid_le (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m) :
    Metric.directedHausdorffDist
      (uniformGrid d (m * N₁) (mul_pos hm hN₁) : Set (EuclideanSpace ℝ (Fin d)))
      (uniformGrid d N₁ hN₁ : Set (EuclideanSpace ℝ (Fin d))) ≤
      Real.sqrt d / (N₁ : ℝ) := by
  rw [directedHausdorffDist_finset_le_iff (uniformGrid_nonempty d N₁ hN₁)
    (uniformGrid_nonempty d (m * N₁) (mul_pos hm hN₁))]
  intro y hy
  exact ⟨uniformNearestMap d N₁ m hN₁ hm y, uniformNearestMap_mem d N₁ m hN₁ hm y,
    dist_uniformNearestMap_le d N₁ m hN₁ hm hy⟩

private lemma card_filter_uniformNearestCoord_le (N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    (t : Fin N₁) :
    ((Finset.univ.filter (fun x : Fin (m * N₁) ↦
      uniformNearestCoord N₁ m x.val = t.val)).card : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) := by
  set F : Finset (Fin (m * N₁)) :=
    Finset.univ.filter (fun x : Fin (m * N₁) ↦ uniformNearestCoord N₁ m x.val = t.val)
  set S : Finset ℕ :=
    (Finset.range (m * N₁)).filter (fun x ↦ uniformNearestCoord N₁ m x = t.val)
  have hF_le_S : F.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ Fin.ext h)
    simp only [F, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at hx ⊢
    exact ⟨x.isLt, hx⟩
  have h2m_pos : 0 < 2 * m := by positivity
  have hS_nat : 2 * S.card ≤ 3 * m := by
    rcases lt_or_eq_of_le (Nat.le_pred_of_lt t.isLt) with ht_lt | ht_eq
    · set M : ℕ := m * t.val
      have hsub : S ⊆ Finset.Ico (M - (m - 1) / 2) (M + m / 2 + 1) := by
        intro x hx
        dsimp only [S] at hx
        rw [Finset.mem_filter, uniformNearestCoord_eq] at hx
        have hdiv : (2 * x + m - 1) / (2 * m) = t.val := by
          rcases min_cases (N₁ - 1) ((2 * x + m - 1) / (2 * m)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · exact False.elim (lt_irrefl _ (hmin ▸ hx.2 ▸ ht_lt))
          · exact hmin ▸ hx.2
        have hlo : t.val * (2 * m) ≤ 2 * x + m - 1 :=
          (Nat.le_div_iff_mul_le h2m_pos).mp (le_of_eq hdiv.symm)
        have hdiv_lt : (2 * x + m - 1) / (2 * m) < t.val + 1 :=
          hdiv ▸ Nat.lt_succ_self t.val
        have hhi : 2 * x + m - 1 < (t.val + 1) * (2 * m) :=
          (Nat.div_lt_iff_lt_mul h2m_pos).mp hdiv_lt
        have hM1 : 2 * M ≤ 2 * x + m - 1 := by
          simpa [M, mul_comm, mul_left_comm, mul_assoc] using hlo
        have hM2 : 2 * x + m - 1 < 2 * (M + m) := by
          have hmul : (t.val + 1) * (2 * m) = 2 * (M + m) := by
            dsimp [M]
            ring
          simpa [hmul] using hhi
        rw [Finset.mem_Ico]
        omega
      have hcard_le : S.card ≤ (M + m / 2 + 1) - (M - (m - 1) / 2) := by
        simpa [Nat.card_Ico] using Finset.card_le_card hsub
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht_pos
      · have hM0 : M = 0 := by simp [M, ht0]
        rw [hM0] at hcard_le
        omega
      · have hm_le_M : m ≤ M := Nat.le_mul_of_pos_right m ht_pos
        omega
    · rcases eq_or_ne N₁ 1 with rfl | hN₁_ne
      · have hsub : S ⊆ Finset.range (m * 1) := Finset.filter_subset _ _
        have hcard_le : S.card ≤ m := by simpa using Finset.card_le_card hsub
        omega
      · have hN₁_ge2 : 2 ≤ N₁ := by omega
        set P : ℕ := m * (N₁ - 1)
        have hm_le_P : m ≤ P := Nat.le_mul_of_pos_right m (by omega)
        have hmN₁_eq : m * N₁ = P + m := by
          have hsub1 : (N₁ - 1) + 1 = N₁ := Nat.sub_add_cancel hN₁
          calc
            m * N₁ = m * ((N₁ - 1) + 1) := by rw [hsub1]
            _ = P + m := by dsimp [P]; ring
        have hsub : S ⊆ Finset.Ico (P - (m - 1) / 2) (P + m) := by
          intro x hx
          dsimp only [S] at hx
          rw [Finset.mem_filter, Finset.mem_range, uniformNearestCoord_eq] at hx
          have hdiv_ge : N₁ - 1 ≤ (2 * x + m - 1) / (2 * m) := by
            have hmin : min (N₁ - 1) ((2 * x + m - 1) / (2 * m)) = N₁ - 1 := by
              rw [hx.2, ht_eq, Nat.pred_eq_sub_one]
            exact hmin ▸ min_le_right _ _
          have hlo : (N₁ - 1) * (2 * m) ≤ 2 * x + m - 1 :=
            (Nat.le_div_iff_mul_le h2m_pos).mp hdiv_ge
          have hP_lo : 2 * P ≤ 2 * x + m - 1 := by
            simpa [P, mul_comm, mul_left_comm, mul_assoc] using hlo
          rw [Finset.mem_Ico]
          omega
        have hcard_le : S.card ≤ (P + m) - (P - (m - 1) / 2) := by
          simpa [Nat.card_Ico] using Finset.card_le_card hsub
        have hbound_nat : 2 * ((P + m) - (P - (m - 1) / 2)) ≤ 3 * m := by omega
        omega
  have h2F : (2 : ℝ) * (F.card : ℝ) ≤ 3 * (m : ℝ) := by
    have hnat : 2 * F.card ≤ 3 * m := le_trans (Nat.mul_le_mul_left 2 hF_le_S) hS_nat
    exact_mod_cast hnat
  linarith

/-- The nearest-neighbor load of `uniformNearestMap` from `uniformGrid d (m * N₁)` to
`uniformGrid d N₁` is at most `((3 / 2) * m) ^ d`. -/
theorem nnLoad_uniformNearestMap_le (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    [DecidableEq (EuclideanSpace ℝ (Fin d))] :
    (nnLoad (uniformGrid d N₁ hN₁) (uniformGrid d (m * N₁) (mul_pos hm hN₁))
      (uniformGrid_nonempty d N₁ hN₁) (uniformNearestMap d N₁ m hN₁ hm) : ℝ) ≤
      ((3 / 2 : ℝ) * (m : ℝ)) ^ d := by
  obtain ⟨z, hz, hsup⟩ := Finset.exists_mem_eq_sup' (uniformGrid_nonempty d N₁ hN₁)
    (fun z ↦ ((uniformGrid d (m * N₁) (mul_pos hm hN₁)).filter
      (fun y ↦ uniformNearestMap d N₁ m hN₁ hm y = z)).card)
  rw [nnLoad_eq, hsup]
  obtain ⟨t, rfl⟩ := (mem_uniformGrid_iff d N₁ hN₁ z).mp hz
  have hfilt_eq :
      (uniformGrid d (m * N₁) (mul_pos hm hN₁)).filter
          (fun y ↦ uniformNearestMap d N₁ m hN₁ hm y = uniformGridPoint d N₁ t) =
        (Finset.univ.filter (fun r : Fin d → Fin (m * N₁) ↦
          ∀ j : Fin d, uniformNearestCoord N₁ m (r j).val = (t j).val)).image
          (uniformGridPoint d (m * N₁)) := by
    rw [uniformGrid_eq, Finset.filter_image]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [uniformNearestMap_uniformGridPoint]
    constructor
    · intro h j
      have hinj := uniformGridPoint_injective d N₁ hN₁ h
      exact congrArg Fin.val (congrFun hinj j)
    · intro h
      congr 1
      ext j
      exact h j
  have hcard_prod :
      ((uniformGrid d (m * N₁) (mul_pos hm hN₁)).filter
          (fun y ↦ uniformNearestMap d N₁ m hN₁ hm y = uniformGridPoint d N₁ t)).card =
        ∏ j : Fin d, (Finset.univ.filter (fun x : Fin (m * N₁) ↦
          uniformNearestCoord N₁ m x.val = (t j).val)).card := by
    rw [hfilt_eq, Finset.card_image_of_injective _
      (uniformGridPoint_injective d (m * N₁) (mul_pos hm hN₁))]
    have hpi :
        Finset.univ.filter (fun r : Fin d → Fin (m * N₁) ↦
            ∀ j : Fin d, uniformNearestCoord N₁ m (r j).val = (t j).val) =
          Fintype.piFinset (fun j : Fin d ↦ Finset.univ.filter (fun x : Fin (m * N₁) ↦
            uniformNearestCoord N₁ m x.val = (t j).val)) := by
      ext r
      simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
  rw [hcard_prod, Nat.cast_prod]
  calc
    ∏ j : Fin d, ((Finset.univ.filter (fun x : Fin (m * N₁) ↦
        uniformNearestCoord N₁ m x.val = (t j).val)).card : ℝ)
        ≤ ∏ _j : Fin d, ((3 / 2 : ℝ) * (m : ℝ)) := by
      gcongr with j _
      exact card_filter_uniformNearestCoord_le N₁ m hN₁ hm (t j)
    _ = ((3 / 2 : ℝ) * (m : ℝ)) ^ d := by
      simp [Finset.prod_const]

/-- The load-balancing factor between `uniformGrid d N₁` and `uniformGrid d (m * N₁)` is at
most `((3 / 2) * m) ^ d`. -/
theorem loadBalancingFactor_uniformGrid_le (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m) :
    (loadBalancingFactor (uniformGrid d N₁ hN₁)
      (uniformGrid d (m * N₁) (mul_pos hm hN₁))
      (uniformGrid_nonempty d N₁ hN₁) : ℝ) ≤
      ((3 / 2 : ℝ) * (m : ℝ)) ^ d := by
  classical
  have hle : loadBalancingFactor (uniformGrid d N₁ hN₁)
      (uniformGrid d (m * N₁) (mul_pos hm hN₁))
      (uniformGrid_nonempty d N₁ hN₁) ≤
      nnLoad (uniformGrid d N₁ hN₁) (uniformGrid d (m * N₁) (mul_pos hm hN₁))
        (uniformGrid_nonempty d N₁ hN₁) (uniformNearestMap d N₁ m hN₁ hm) :=
    loadBalancingFactor_le_nnLoad (uniformGrid_nonempty d N₁ hN₁)
      (uniformNearestMap_isNearestNeighbor d N₁ m hN₁ hm)
  exact le_trans (Nat.cast_le.mpr hle) (nnLoad_uniformNearestMap_le d N₁ m hN₁ hm)

private lemma card_uniformGrid_div (d N₁ N₂ m : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hEq : N₂ = m * N₁) :
    ((uniformGrid d N₁ hN₁).card : ℝ) / ((uniformGrid d N₂ hN₂).card : ℝ) =
      1 / (m : ℝ) ^ d := by
  rw [card_uniformGrid, card_uniformGrid, hEq, mul_pow]
  push_cast
  have hN₁_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
  field_simp [hN₁_ne]

/-- Specialization of the zero-shot generalization bound to uniform grids on `[0, 1)^d` with
`N₂ = m * N₁` (`0 < N₁`, `0 < m`). -/
theorem uniformGrid_generalization_bound {V : Type*} {d : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set (EuclideanSpace ℝ (Fin d))} {N₁ N₂ m : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m) (hEq : N₂ = m * N₁)
    (hTrainY : (uniformGrid d N₁ hN₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hTestY : (uniformGrid d N₂ hN₂ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    {Fhat G : V → EuclideanSpace ℝ (Fin d) → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) (uniformGrid d N₁ hN₁)) μ)
    (hmeasTest :
      AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) (uniformGrid d N₂ hN₂)) μ) :
    gridError μ Fhat G (uniformGrid d N₂ hN₂) ≤
      (2 : ℝ) ^ (d + 1) * gridError μ Fhat G (uniformGrid d N₁ hN₁) +
      (1 - 1 / (m : ℝ) ^ d) *
        (8 * (c : ℝ) ^ 2 * (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ))) := by
  have hSub : uniformGrid d N₁ hN₁ ⊆ uniformGrid d N₂ hN₂ :=
    uniformGrid_subset_of_dvd d hN₁ hN₂ hm hEq
  have hub := zeroShot_generalization_bound μ (uniformGrid_nonempty d N₁ hN₁) hSub
    hTrainY hTestY hα hFhat hG hint hmeasTest
  have hratio : ((uniformGrid d N₁ hN₁).card : ℝ) / ((uniformGrid d N₂ hN₂).card : ℝ) =
      1 / (m : ℝ) ^ d := card_uniformGrid_div d N₁ N₂ m hN₁ hN₂ hEq
  have hload : (loadBalancingFactor (uniformGrid d N₁ hN₁) (uniformGrid d N₂ hN₂)
      (uniformGrid_nonempty d N₁ hN₁) : ℝ) ≤ ((3 / 2 : ℝ) * (m : ℝ)) ^ d := by
    subst hEq
    exact loadBalancingFactor_uniformGrid_le d N₁ m hN₁ hm
  have hcov :
      Metric.directedHausdorffDist
        (uniformGrid d N₂ hN₂ : Set (EuclideanSpace ℝ (Fin d)))
        (uniformGrid d N₁ hN₁ : Set (EuclideanSpace ℝ (Fin d))) ≤
        Real.sqrt d / (N₁ : ℝ) := by
    subst hEq
    exact directedHausdorffDist_uniformGrid_le d N₁ m hN₁ hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
  have hterm1 :
      ((uniformGrid d N₁ hN₁).card : ℝ) / ((uniformGrid d N₂ hN₂).card : ℝ) *
        (2 * (loadBalancingFactor (uniformGrid d N₁ hN₁) (uniformGrid d N₂ hN₂)
          (uniformGrid_nonempty d N₁ hN₁) : ℝ) - 1) *
        gridError μ Fhat G (uniformGrid d N₁ hN₁) ≤
        (2 : ℝ) ^ (d + 1) * gridError μ Fhat G (uniformGrid d N₁ hN₁) := by
    have hcoeff_le :
        (1 / (m : ℝ) ^ d) * (2 * ((3 / 2 : ℝ) * (m : ℝ)) ^ d - 1) ≤ (2 : ℝ) ^ (d + 1) := by
      have hpow_le : (3 / 2 : ℝ) ^ d ≤ (2 : ℝ) ^ d :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) d
      have hinv_pos : 0 < 1 / (m : ℝ) ^ d := div_pos zero_lt_one hmd_pos
      calc
        (1 / (m : ℝ) ^ d) * (2 * ((3 / 2 : ℝ) * (m : ℝ)) ^ d - 1)
            = 2 * (3 / 2 : ℝ) ^ d - 1 / (m : ℝ) ^ d := by
          rw [mul_pow]
          field_simp [hmd_pos.ne']
        _ ≤ 2 * (2 : ℝ) ^ d - 0 := by linarith
        _ = (2 : ℝ) ^ (d + 1) := by ring
    have hcoeff_le' :
        ((uniformGrid d N₁ hN₁).card : ℝ) / ((uniformGrid d N₂ hN₂).card : ℝ) *
          (2 * (loadBalancingFactor (uniformGrid d N₁ hN₁) (uniformGrid d N₂ hN₂)
            (uniformGrid_nonempty d N₁ hN₁) : ℝ) - 1) ≤ (2 : ℝ) ^ (d + 1) := by
      rw [hratio]
      refine le_trans ?_ hcoeff_le
      gcongr
    exact mul_le_mul_of_nonneg_right hcoeff_le' (gridError_nonneg μ Fhat G _)
  have hterm2 :
      (1 - ((uniformGrid d N₁ hN₁).card : ℝ) / ((uniformGrid d N₂ hN₂).card : ℝ)) *
        (8 * (c : ℝ) ^ 2 *
          Metric.directedHausdorffDist
            (uniformGrid d N₂ hN₂ : Set (EuclideanSpace ℝ (Fin d)))
            (uniformGrid d N₁ hN₁ : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ))) ≤
        (1 - 1 / (m : ℝ) ^ d) *
          (8 * (c : ℝ) ^ 2 * (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ))) := by
    rw [hratio]
    have h1_nonneg : 0 ≤ 1 - 1 / (m : ℝ) ^ d := by
      have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      have hmd_ge : (1 : ℝ) ≤ (m : ℝ) ^ d := one_le_pow₀ hm_ge
      rw [sub_nonneg, div_le_one hmd_pos]
      exact hmd_ge
    have hrpow :
        Metric.directedHausdorffDist
            (uniformGrid d N₂ hN₂ : Set (EuclideanSpace ℝ (Fin d)))
            (uniformGrid d N₁ hN₁ : Set (EuclideanSpace ℝ (Fin d))) ^ (2 * (α : ℝ)) ≤
          (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ)) :=
      Real.rpow_le_rpow Metric.directedHausdorffDist_nonneg hcov (by positivity)
    gcongr
  linarith

/-! ### 2. Refined Uniform Grid Bound -/

/-- Coordinate-wise floor-rounding assignment map sending each point of
`uniformGrid d (m * N₁)` with coordinate `r_j / (m * N₁)` to the coarse grid point in
`uniformGrid d N₁` with coordinate `⌊r_j / m⌋ / N₁`. -/
noncomputable def uniformFloorMap (d N₁ m : ℕ) (hN₁ : 0 < N₁) (_hm : 0 < m)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  uniformGridPoint d N₁ (fun j ↦
    ⟨min (N₁ - 1) (Nat.floor (((m * N₁ : ℕ) : ℝ) * y j) / m),
      lt_of_le_of_lt (min_le_left _ _) (Nat.pred_lt hN₁.ne')⟩)

/-- Definitional equation for `uniformFloorMap`. -/
theorem uniformFloorMap_eq (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    (y : EuclideanSpace ℝ (Fin d)) :
    uniformFloorMap d N₁ m hN₁ hm y =
      uniformGridPoint d N₁ (fun j ↦
        ⟨min (N₁ - 1) (Nat.floor (((m * N₁ : ℕ) : ℝ) * y j) / m),
          lt_of_le_of_lt (min_le_left _ _) (Nat.pred_lt hN₁.ne')⟩) := rfl

/-- Action of `uniformFloorMap` on a fine uniform grid point `uniformGridPoint d (m * N₁) r`. -/
@[simp]
theorem uniformFloorMap_uniformGridPoint (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    (r : Fin d → Fin (m * N₁)) :
    uniformFloorMap d N₁ m hN₁ hm (uniformGridPoint d (m * N₁) r) =
      uniformGridPoint d N₁ (fun j ↦
        ⟨(r j).val / m, Nat.div_lt_of_lt_mul (r j).isLt⟩) := by
  rw [uniformFloorMap_eq]
  congr 1
  ext j
  simp only [uniformGridPoint_apply]
  have hpos : (0 : ℝ) < ((m * N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (mul_pos hm hN₁)
  rw [mul_div_cancel₀ _ hpos.ne', Nat.floor_natCast]
  have hlt : (r j).val / m < N₁ := Nat.div_lt_of_lt_mul (r j).isLt
  exact min_eq_right (Nat.le_pred_of_lt hlt)

/-- Every image point of `uniformFloorMap` belongs to `uniformGrid d N₁ hN₁`. -/
theorem uniformFloorMap_mem (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    (y : EuclideanSpace ℝ (Fin d)) :
    uniformFloorMap d N₁ m hN₁ hm y ∈ uniformGrid d N₁ hN₁ := by
  rw [uniformFloorMap_eq, mem_uniformGrid_iff]
  exact ⟨_, rfl⟩

/-- `uniformFloorMap` fixes every coarse grid point in `uniformGrid d N₁ hN₁`. -/
theorem uniformFloorMap_self (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ uniformGrid d N₁ hN₁) :
    uniformFloorMap d N₁ m hN₁ hm z = z := by
  obtain ⟨t, rfl⟩ := (mem_uniformGrid_iff d N₁ hN₁ z).mp hz
  let r : Fin d → Fin (m * N₁) :=
    fun j ↦ ⟨m * (t j).val, Nat.mul_lt_mul_of_pos_left (t j).isLt hm⟩
  have hr_eq : uniformGridPoint d N₁ t = uniformGridPoint d (m * N₁) r := by
    ext j
    simp only [uniformGridPoint_apply, r]
    push_cast
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm_ne]
  have hmap : uniformFloorMap d N₁ m hN₁ hm (uniformGridPoint d (m * N₁) r) =
      uniformGridPoint d N₁ t := by
    rw [uniformFloorMap_uniformGridPoint]
    congr 1
    funext j
    ext
    simp [r, hm]
  rw [hr_eq, hmap, hr_eq]

/-- Every point of `uniformGrid d (m * N₁)` is within Euclidean distance `√d / N₁` of its
`uniformFloorMap` image in `uniformGrid d N₁`. -/
theorem dist_uniformFloorMap_le (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ uniformGrid d (m * N₁) (mul_pos hm hN₁)) :
    dist y (uniformFloorMap d N₁ m hN₁ hm y) ≤ Real.sqrt d / (N₁ : ℝ) := by
  obtain ⟨r, rfl⟩ := (mem_uniformGrid_iff d (m * N₁) (mul_pos hm hN₁) y).mp hy
  rw [uniformFloorMap_uniformGridPoint]
  refine dist_uniformGridPoint_le_of_coord hN₁ hm r _ fun j ↦ ?_
  have hdiv_mod : m * ((r j).val / m) + (r j).val % m = (r j).val :=
    Nat.div_add_mod (r j).val m
  have hmod_lt : (r j).val % m < m := Nat.mod_lt (r j).val hm
  have hsub_eq : ((r j : ℕ) : ℝ) - (m : ℝ) * (((r j).val / m : ℕ) : ℝ) =
      (((r j).val % m : ℕ) : ℝ) := by
    have hcast : (m : ℝ) * (((r j).val / m : ℕ) : ℝ) + (((r j).val % m : ℕ) : ℝ) =
        ((r j : ℕ) : ℝ) := by
      exact_mod_cast hdiv_mod
    linarith
  rw [hsub_eq, abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_of_lt (Nat.cast_lt.mpr hmod_lt)

private lemma card_filter_floorCoord_eq (N₁ m : ℕ) (hm : 0 < m) (t : Fin N₁) :
    (Finset.univ.filter (fun x : Fin (m * N₁) ↦ x.val / m = t.val)).card = m := by
  set F : Finset (Fin (m * N₁)) :=
    Finset.univ.filter (fun x : Fin (m * N₁) ↦ x.val / m = t.val)
  have hbij : F = Finset.univ.image (fun k : Fin m ↦
      ⟨m * t.val + k.val, by
        have h1 : m * t.val + k.val < m * t.val + m := Nat.add_lt_add_left k.isLt _
        have h2 : m * t.val + m = m * (t.val + 1) := by ring
        exact lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_left m t.isLt)⟩) := by
    ext x
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    constructor
    · intro hx
      refine ⟨⟨x.val % m, Nat.mod_lt x.val hm⟩, ?_⟩
      rw [← hx]
      exact Nat.div_add_mod x.val m
    · rintro ⟨k, hk⟩
      rw [← hk, Nat.mul_add_div hm, Nat.div_eq_of_lt k.isLt, add_zero]
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ hk
    ext
    have hval : m * t.val + k₁.val = m * t.val + k₂.val := congrArg Fin.val hk
    omega

/-- For every coarse grid point `z ∈ uniformGrid d N₁`, the number of unseen fine grid points
in `uniformGrid d (m * N₁) \ uniformGrid d N₁` mapped to `z` by `uniformFloorMap` is
`m ^ d - 1`. -/
theorem card_filter_uniformFloorMap (d N₁ m : ℕ) (hN₁ : 0 < N₁) (hm : 0 < m)
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ uniformGrid d N₁ hN₁) :
    ((uniformGrid d (m * N₁) (mul_pos hm hN₁)).filter
      (fun y ↦ y ∉ uniformGrid d N₁ hN₁ ∧
        uniformFloorMap d N₁ m hN₁ hm y = z)).card = m ^ d - 1 := by
  set Ytrain := uniformGrid d N₁ hN₁
  set Ytest := uniformGrid d (m * N₁) (mul_pos hm hN₁)
  set F := Ytest.filter (fun y ↦ uniformFloorMap d N₁ m hN₁ hm y = z)
  set F' := Ytest.filter (fun y ↦ y ∉ Ytrain ∧ uniformFloorMap d N₁ m hN₁ hm y = z)
  have hF_card : F.card = m ^ d := by
    obtain ⟨t, rfl⟩ := (mem_uniformGrid_iff d N₁ hN₁ z).mp hz
    have hfilt_eq :
        F = (Finset.univ.filter (fun r : Fin d → Fin (m * N₁) ↦
            ∀ j : Fin d, (r j).val / m = (t j).val)).image
          (uniformGridPoint d (m * N₁)) := by
      simp only [F, Ytest]
      rw [uniformGrid_eq, Finset.filter_image]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [uniformFloorMap_uniformGridPoint]
      constructor
      · intro h j
        exact congrArg Fin.val (congrFun (uniformGridPoint_injective d N₁ hN₁ h) j)
      · intro h
        congr 1
        ext j
        exact h j
    rw [hfilt_eq, Finset.card_image_of_injective _
      (uniformGridPoint_injective d (m * N₁) (mul_pos hm hN₁))]
    have hpi :
        Finset.univ.filter (fun r : Fin d → Fin (m * N₁) ↦
            ∀ j : Fin d, (r j).val / m = (t j).val) =
          Fintype.piFinset (fun j : Fin d ↦
            Finset.univ.filter (fun x : Fin (m * N₁) ↦ x.val / m = (t j).val)) := by
      ext r
      simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    simp only [card_filter_floorCoord_eq N₁ m hm, Finset.prod_const, Finset.card_fin]
  have hz_mem_test : z ∈ Ytest :=
    uniformGrid_subset_of_dvd d hN₁ (mul_pos hm hN₁) hm rfl hz
  have hz_mem_F : z ∈ F :=
    Finset.mem_filter.mpr ⟨hz_mem_test, uniformFloorMap_self d N₁ m hN₁ hm hz⟩
  have hF_eq : F = insert z F' := by
    ext y
    simp only [F, F', Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hyTest, hyz⟩
      by_cases hyTrain : y ∈ Ytrain
      · left
        have hy_self : uniformFloorMap d N₁ m hN₁ hm y = y :=
          uniformFloorMap_self d N₁ m hN₁ hm hyTrain
        exact hy_self.symm.trans hyz
      · right
        exact ⟨hyTest, hyTrain, hyz⟩
    · rintro (rfl | ⟨hyTest, _, hyz⟩)
      · exact ⟨hz_mem_test, uniformFloorMap_self d N₁ m hN₁ hm hz⟩
      · exact ⟨hyTest, hyz⟩
  have hz_not_F' : z ∉ F' := by
    simp [F', hz]
  rw [hF_eq, Finset.card_insert_of_notMem hz_not_F'] at hF_card
  omega

/-- Refined zero-shot generalization bound on uniform grids obtained via the floor-rounding
assignment map `uniformFloorMap`, improving the leading training-error multiplier from
`2 ^ (d + 1)` to `2`. -/
theorem uniformGrid_generalization_bound_refined {V : Type*} {d : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set (EuclideanSpace ℝ (Fin d))} {N₁ N₂ m : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m) (hEq : N₂ = m * N₁)
    (hTrainY : (uniformGrid d N₁ hN₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hTestY : (uniformGrid d N₂ hN₂ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    {Fhat G : V → EuclideanSpace ℝ (Fin d) → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) (uniformGrid d N₁ hN₁)) μ)
    (hmeasTest :
      AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) (uniformGrid d N₂ hN₂)) μ) :
    gridError μ Fhat G (uniformGrid d N₂ hN₂) ≤
      2 * gridError μ Fhat G (uniformGrid d N₁ hN₁) +
      (1 - 1 / (m : ℝ) ^ d) *
        (8 * (c : ℝ) ^ 2 * (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ))) := by
  classical
  subst hEq
  have hSub : uniformGrid d N₁ hN₁ ⊆ uniformGrid d (m * N₁) (mul_pos hm hN₁) :=
    uniformGrid_subset_of_dvd d hN₁ (mul_pos hm hN₁) hm rfl
  have hassign := gridError_le_of_assign μ (uniformGrid_nonempty d (m * N₁) (mul_pos hm hN₁))
    hSub hTrainY hTestY hα hFhat hG hint hmeasTest (uniformFloorMap d N₁ m hN₁ hm)
    (B := Real.sqrt d / (N₁ : ℝ)) (K := m ^ d - 1)
    (fun y _ ↦ uniformFloorMap_mem d N₁ m hN₁ hm y)
    (fun y hy ↦ dist_uniformFloorMap_le d N₁ m hN₁ hm (Finset.mem_sdiff.mp hy).1)
    (fun z hz ↦ le_of_eq (card_filter_uniformFloorMap d N₁ m hN₁ hm hz))
  have hratio : ((uniformGrid d N₁ hN₁).card : ℝ) /
      ((uniformGrid d (m * N₁) (mul_pos hm hN₁)).card : ℝ) = 1 / (m : ℝ) ^ d :=
    card_uniformGrid_div d N₁ (m * N₁) m hN₁ (mul_pos hm hN₁) rfl
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
  have hmd_ge : 1 ≤ m ^ d := Nat.one_le_pow d m hm
  have hcoeff_eq :
      (1 / (m : ℝ) ^ d) * (1 + 2 * ((m ^ d - 1 : ℕ) : ℝ)) = 2 - 1 / (m : ℝ) ^ d := by
    rw [Nat.cast_sub hmd_ge, Nat.cast_one]
    push_cast
    field_simp [hmd_pos.ne']
    ring
  have hterm1 :
      ((uniformGrid d N₁ hN₁).card : ℝ) /
          ((uniformGrid d (m * N₁) (mul_pos hm hN₁)).card : ℝ) *
        (1 + 2 * ((m ^ d - 1 : ℕ) : ℝ)) *
        gridError μ Fhat G (uniformGrid d N₁ hN₁) ≤
        2 * gridError μ Fhat G (uniformGrid d N₁ hN₁) := by
    rw [hratio, hcoeff_eq]
    have hcoeff_le : 2 - 1 / (m : ℝ) ^ d ≤ 2 := by
      have hinv_pos : 0 < 1 / (m : ℝ) ^ d := div_pos zero_lt_one hmd_pos
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff_le (gridError_nonneg μ Fhat G _)
  rw [hratio] at hassign hterm1
  linarith

/-- Simplified resolution-explicit generalization bound on uniform grids obtained by bounding
`1 - 1 / m ^ d ≤ 1` and rewriting `(√d / N₁) ^ (2 * α) = d ^ α * N₁ ^ (-(2 * α))`. -/
theorem uniformGrid_generalization_bound_simplified {V : Type*} {d : ℕ} [MeasurableSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ]
    {Y : Set (EuclideanSpace ℝ (Fin d))} {N₁ N₂ m : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m) (hEq : N₂ = m * N₁)
    (hTrainY : (uniformGrid d N₁ hN₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    (hTestY : (uniformGrid d N₂ hN₂ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y)
    {Fhat G : V → EuclideanSpace ℝ (Fin d) → ℝ} {c α : ℝ≥0} (hα : 0 < α)
    (hFhat : ∀ v, HolderOnWith c α (Fhat v) Y)
    (hG : ∀ v, HolderOnWith c α (G v) Y)
    (hint : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) (uniformGrid d N₁ hN₁)) μ)
    (hmeasTest :
      AEStronglyMeasurable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) (uniformGrid d N₂ hN₂)) μ) :
    gridError μ Fhat G (uniformGrid d N₂ hN₂) ≤
      2 * gridError μ Fhat G (uniformGrid d N₁ hN₁) +
      8 * (c : ℝ) ^ 2 * (d : ℝ) ^ (α : ℝ) * (N₁ : ℝ) ^ (-(2 * (α : ℝ))) := by
  have href := uniformGrid_generalization_bound_refined μ hN₁ hN₂ hm hEq hTrainY hTestY
    hα hFhat hG hint hmeasTest
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
  have h1_le : 1 - 1 / (m : ℝ) ^ d ≤ 1 := by
    have hinv_pos : 0 < 1 / (m : ℝ) ^ d := div_pos zero_lt_one hmd_pos
    linarith
  have hrpow_eq :
      (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ)) =
        (d : ℝ) ^ (α : ℝ) * (N₁ : ℝ) ^ (-(2 * (α : ℝ))) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv,
      Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) (inv_nonneg.mpr (Nat.cast_nonneg N₁)),
      ← Real.rpow_mul (Nat.cast_nonneg d), Real.inv_rpow (Nat.cast_nonneg N₁),
      ← Real.rpow_neg (Nat.cast_nonneg N₁)]
    have hexp : (1 / 2 : ℝ) * (2 * (α : ℝ)) = (α : ℝ) := by ring
    rw [hexp]
  have hterm2_le :
      (1 - 1 / (m : ℝ) ^ d) *
          (8 * (c : ℝ) ^ 2 * (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ))) ≤
        8 * (c : ℝ) ^ 2 * (d : ℝ) ^ (α : ℝ) * (N₁ : ℝ) ^ (-(2 * (α : ℝ))) := by
    calc
      (1 - 1 / (m : ℝ) ^ d) *
          (8 * (c : ℝ) ^ 2 * (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ)))
          ≤ 1 * (8 * (c : ℝ) ^ 2 * (Real.sqrt d / (N₁ : ℝ)) ^ (2 * (α : ℝ))) :=
        mul_le_mul_of_nonneg_right h1_le (by positivity)
      _ = 8 * (c : ℝ) ^ 2 * (d : ℝ) ^ (α : ℝ) * (N₁ : ℝ) ^ (-(2 * (α : ℝ))) := by
        rw [one_mul, hrpow_eq]
        ring
  linarith

end Papers.arxiv_2606_00296

end
