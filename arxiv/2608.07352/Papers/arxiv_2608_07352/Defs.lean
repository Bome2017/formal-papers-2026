module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Core Definitions for Learning Nearest-Neighbor Maps from Adaptive Queries

This module defines the mathematical objects underlying arXiv:2608.07352 ("Learning Nearest-Neighbor
Maps from Adaptive Queries" by Hadley Black and Geelon So):

* Nearest-neighbor maps / oracles `IsNearestNeighborMap` (Section 1.1).
* Kissing configurations `IsKissingConfig`, the kissing number `kissingNumber` of a normed space
  (`def:kissing`), and the Euclidean kissing number `euclideanKissingNumber`, together with
  Hadwiger's upper bound `≤ 3 ^ d`, attainment, isometric invariance, and dimension monotonicity.
* Voronoi cells `voronoiCell` (Eq. `eq:Voronoi`) and the Voronoi query observation `obs:alg`.
* Finite sequences `FinSeq`, deterministic batched adaptive query algorithms `AdaptiveQueryAlg`,
  and randomized adaptive query algorithms `RandomizedQueryAlg` with Borel measurability
  `RandomizedQueryAlg.IsMeasurable`.
-/

public section

open Metric Set MeasureTheory Module
open scoped ENNReal

namespace Papers.arxiv_2608_07352

/-! ### Nearest-Neighbor Maps -/

section NearestNeighbor

variable {E : Type*} [PseudoMetricSpace E]

/-- A map `f : K → E` is a nearest-neighbor map (oracle) for a hidden set `H` on domain `K` if
for every query `q ∈ K`, `f q ∈ H` and `f q` minimizes distance to `q` among all points of `H`. -/
def IsNearestNeighborMap (K H : Set E) (f : K → E) : Prop :=
  ∀ q : K, f q ∈ H ∧ ∀ h ∈ H, dist (q : E) (f q) ≤ dist (q : E) h

/-- Characterization of `IsNearestNeighborMap` in terms of `dist`. -/
theorem isNearestNeighborMap_iff {K H : Set E} {f : K → E} :
    IsNearestNeighborMap K H f ↔
      ∀ q : K, f q ∈ H ∧ ∀ h ∈ H, dist (q : E) (f q) ≤ dist (q : E) h :=
  Iff.rfl

/-- Every answer of a nearest-neighbor map lies in the hidden set `H`. -/
theorem IsNearestNeighborMap.mem_hidden {K H : Set E} {f : K → E}
    (hf : IsNearestNeighborMap K H f) (q : K) : f q ∈ H :=
  (hf q).1

/-- A nearest-neighbor map minimizes distance over `H`. -/
theorem IsNearestNeighborMap.dist_le {K H : Set E} {f : K → E}
    (hf : IsNearestNeighborMap K H f) (q : K) {h : E} (hh : h ∈ H) :
    dist (q : E) (f q) ≤ dist (q : E) h :=
  (hf q).2 h hh

/-- Norm formulation of `IsNearestNeighborMap` in a seminormed group. -/
theorem isNearestNeighborMap_iff_norm {F : Type*} [SeminormedAddCommGroup F]
    {K H : Set F} {f : K → F} :
    IsNearestNeighborMap K H f ↔
      ∀ q : K, f q ∈ H ∧ ∀ h ∈ H, ‖(q : F) - f q‖ ≤ ‖(q : F) - h‖ := by
  simp only [IsNearestNeighborMap, dist_eq_norm]

/-- Every finite nonempty hidden set `H` admits at least one nearest-neighbor map on any domain
`K`. -/
theorem exists_isNearestNeighborMap_of_finite {K H : Set E} (hHfin : H.Finite)
    (hHne : H.Nonempty) : ∃ f : K → E, IsNearestNeighborMap K H f := by
  classical
  have hmin : ∀ q : K, ∃ h ∈ H, ∀ h' ∈ H, dist (q : E) h ≤ dist (q : E) h' := fun q ↦ by
    obtain ⟨h, hh, hle⟩ :=
      hHfin.toFinset.exists_min_image (fun h ↦ dist (q : E) h) (by simpa using hHne)
    exact ⟨h, hHfin.mem_toFinset.mp hh, fun h' hh' ↦ hle h' (hHfin.mem_toFinset.mpr hh')⟩
  exact ⟨fun q ↦ (hmin q).choose, fun q ↦ (hmin q).choose_spec⟩

end NearestNeighbor

/-! ### Kissing Number (Definition `def:kissing`) -/

section KissingNumber

variable {E : Type*} [NormedAddCommGroup E]

/-- A subset `U` of a normed space is a kissing configuration (`1`-packing of the unit sphere) if
every point lies on the unit sphere and distinct points are at distance at least `1`. -/
def IsKissingConfig (U : Set E) : Prop :=
  U ⊆ Metric.sphere (0 : E) 1 ∧ U.Pairwise fun u v ↦ (1 : ℝ) ≤ dist u v

/-- Norm characterization of `IsKissingConfig` (`def:kissing`). -/
theorem isKissingConfig_iff {U : Set E} :
    IsKissingConfig U ↔
      (∀ u ∈ U, ‖u‖ = 1) ∧ ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (1 : ℝ) ≤ ‖u - v‖ := by
  simp only [IsKissingConfig, subset_def, mem_sphere_zero_iff_norm, Set.Pairwise, dist_eq_norm]

/-- The set of cardinalities of finite kissing configurations is always nonempty (contains `0`). -/
theorem nonempty_kissingConfig_cards :
    {k : ℕ | ∃ U : Finset E, IsKissingConfig (U : Set E) ∧ U.card = k}.Nonempty :=
  ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩

end KissingNumber

/-- The kissing number (Hadwiger number) of a real normed space (`def:kissing`): the maximum size
of a finite set of unit vectors with pairwise distance at least `1`. -/
noncomputable def kissingNumber (E : Type*) [NormedAddCommGroup E] : ℕ :=
  sSup {k : ℕ | ∃ U : Finset E, IsKissingConfig (U : Set E) ∧ U.card = k}

/-- The Euclidean kissing number `κ_{2, d}` of `ℝ^d` with the `ℓ₂` norm. -/
noncomputable abbrev euclideanKissingNumber (d : ℕ) : ℕ :=
  kissingNumber (EuclideanSpace ℝ (Fin d))

section KissingNumberBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hadwiger's volumetric bound: every finite kissing configuration in a finite-dimensional real
normed space has cardinality at most `3 ^ dim E`. -/
theorem card_le_three_pow_of_isKissingConfig [FiniteDimensional ℝ E] {U : Finset E}
    (hU : IsKissingConfig (U : Set E)) : U.card ≤ 3 ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hdisj : (U : Set E).PairwiseDisjoint fun u ↦ Metric.ball u (1 / 2 : ℝ) := by
    intro u hu v hv huv
    change Disjoint (Metric.ball u (1 / 2 : ℝ)) (Metric.ball v (1 / 2 : ℝ))
    rw [Set.disjoint_left]
    intro z hzu hzv
    have h1 : (1 : ℝ) ≤ dist u v := hU.2 hu hv huv
    have h2 : dist u v < 1 := calc
      dist u v ≤ dist u z + dist z v := dist_triangle u z v
      _ = dist z u + dist z v := by rw [dist_comm u z]
      _ < 1 / 2 + 1 / 2 := add_lt_add hzu hzv
      _ = 1 := by norm_num
    linarith
  have hsub : (⋃ u ∈ U, Metric.ball u (1 / 2 : ℝ)) ⊆ Metric.ball (0 : E) (3 / 2 : ℝ) := by
    intro z hz
    simp only [mem_iUnion, Metric.mem_ball] at hz ⊢
    obtain ⟨u, hu, hzu⟩ := hz
    have hu1 : dist u 0 = 1 := by
      have := hU.1 hu
      simpa [mem_sphere_zero_iff_norm, dist_zero_right] using this
    calc
      dist z 0 ≤ dist z u + dist u 0 := dist_triangle z u 0
      _ < 1 / 2 + 1 := by linarith
      _ = 3 / 2 := by norm_num
  have hmeas_union :
      μ (⋃ u ∈ U, Metric.ball u (1 / 2 : ℝ)) =
        (U.card : ℝ≥0∞) * μ (Metric.ball (0 : E) (1 / 2 : ℝ)) := by
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    have hball : ∀ u ∈ U, μ (Metric.ball u (1 / 2 : ℝ)) = μ (Metric.ball (0 : E) (1 / 2 : ℝ)) :=
      fun u _ ↦ μ.addHaar_ball_center u (1 / 2)
    rw [Finset.sum_congr rfl hball, Finset.sum_const, nsmul_eq_mul]
  have hscale :
      μ (Metric.ball (0 : E) (3 / 2 : ℝ)) =
        ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) (1 / 2 : ℝ)) := by
    have h1 := μ.addHaar_ball_of_pos (0 : E) (by norm_num : (0 : ℝ) < 3 / 2)
    have h2 := μ.addHaar_ball_of_pos (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← mul_pow]
    norm_num
  have hle :
      (U.card : ℝ≥0∞) * μ (Metric.ball (0 : E) (1 / 2 : ℝ)) ≤
        ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) (1 / 2 : ℝ)) := by
    rw [← hmeas_union, ← hscale]
    exact measure_mono hsub
  have hpos : μ (Metric.ball (0 : E) (1 / 2 : ℝ)) ≠ 0 :=
    (measure_ball_pos μ (0 : E) (by norm_num)).ne'
  have hfin : μ (Metric.ball (0 : E) (1 / 2 : ℝ)) ≠ ∞ := measure_ball_lt_top.ne
  have hcard : (U.card : ℝ≥0∞) ≤ ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left hpos hfin).1 hle
  have hcast :
      ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ E) = ((3 ^ Module.finrank ℝ E : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_pow, ENNReal.ofReal_natCast]
  rw [hcast] at hcard
  exact_mod_cast hcard

/-- The set of cardinalities of finite kissing configurations is bounded above in finite
dimensions. -/
theorem bddAbove_kissingConfig_cards [FiniteDimensional ℝ E] :
    BddAbove {k : ℕ | ∃ U : Finset E, IsKissingConfig (U : Set E) ∧ U.card = k} :=
  ⟨3 ^ Module.finrank ℝ E, by rintro k ⟨U, hU, rfl⟩; exact card_le_three_pow_of_isKissingConfig hU⟩

/-- Hadwiger's bound on the kissing number: `κ ≤ 3 ^ dim E`. -/
theorem kissingNumber_le_three_pow [FiniteDimensional ℝ E] :
    kissingNumber E ≤ 3 ^ Module.finrank ℝ E :=
  csSup_le nonempty_kissingConfig_cards (by
    rintro k ⟨U, hU, rfl⟩
    exact card_le_three_pow_of_isKissingConfig hU)

/-- Every finite kissing configuration has cardinality at most `kissingNumber E`. -/
theorem card_le_kissingNumber [FiniteDimensional ℝ E] {U : Finset E}
    (hU : IsKissingConfig (U : Set E)) : U.card ≤ kissingNumber E :=
  le_csSup bddAbove_kissingConfig_cards ⟨U, hU, rfl⟩

/-- In any finite-dimensional real normed space, the kissing number is attained by a finite
kissing configuration. -/
theorem exists_finset_isKissingConfig_card_eq [FiniteDimensional ℝ E] :
    ∃ U : Finset E, IsKissingConfig (U : Set E) ∧ U.card = kissingNumber E :=
  Nat.sSup_mem nonempty_kissingConfig_cards bddAbove_kissingConfig_cards

/-- Every nontrivial finite-dimensional real normed space has kissing number at least `2`
(witnessed by `{e, -e}` for any unit vector `e`). -/
theorem two_le_kissingNumber [FiniteDimensional ℝ E] [Nontrivial E] :
    2 ≤ kissingNumber E := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hne : e ≠ -e := by
    intro h
    have h2 : ‖e + e‖ = 0 := by
      have : e + e = 0 := eq_neg_iff_add_eq_zero.mp h
      rw [this, norm_zero]
    rw [← two_smul ℝ e, norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one] at h2
    norm_num at h2
  have hcfg : IsKissingConfig (({e, -e} : Finset E) : Set E) := by
    rw [isKissingConfig_iff]
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with rfl | rfl <;> simp [he]
    · intro u hu v' hv' huv
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hu hv'
      rcases hu with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact (huv rfl).elim
      · rw [sub_neg_eq_add, ← two_smul ℝ e, norm_smul, Real.norm_of_nonneg (by norm_num), he]
        norm_num
      · rw [show -e - e = -((2 : ℝ) • e) by rw [two_smul]; abel, norm_neg, norm_smul,
          Real.norm_of_nonneg (by norm_num), he]
        norm_num
      · exact (huv rfl).elim
  have hcard : ({e, -e} : Finset E).card = 2 := Finset.card_pair hne
  simpa [hcard] using card_le_kissingNumber hcfg

/-- A linear isometry preserves kissing configurations and cannot decrease the kissing number. -/
theorem kissingNumber_le_of_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (f : E →ₗᵢ[ℝ] F) :
    kissingNumber E ≤ kissingNumber F := by
  classical
  obtain ⟨U, hU, hcard⟩ := exists_finset_isKissingConfig_card_eq (E := E)
  have himg : IsKissingConfig ((U.image f : Finset F) : Set F) := by
    rw [isKissingConfig_iff] at hU ⊢
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [f.norm_map]
      exact hU.1 x hx
    · intro y₁ hy₁ y₂ hy₂ hne
      simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hy₁ hy₂
      obtain ⟨x₁, hx₁, rfl⟩ := hy₁
      obtain ⟨x₂, hx₂, rfl⟩ := hy₂
      have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg f h)
      rw [← map_sub, f.norm_map]
      exact hU.2 x₁ hx₁ x₂ hx₂ hxne
  have hle := card_le_kissingNumber himg
  rwa [Finset.card_image_of_injective U f.injective, hcard] at hle

/-- Linearly isometric finite-dimensional normed spaces have the same kissing number. -/
theorem kissingNumber_eq_of_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    kissingNumber E = kissingNumber F :=
  le_antisymm (kissingNumber_le_of_linearIsometry e.toLinearIsometry)
    (kissingNumber_le_of_linearIsometry e.symm.toLinearIsometry)

/-- The Euclidean kissing number is monotone in the ambient dimension. -/
theorem euclideanKissingNumber_mono {k d : ℕ} (hkd : k ≤ d) :
    euclideanKissingNumber k ≤ euclideanKissingNumber d := by
  let f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
        if h : i.val < k then x.ofLp ⟨i.val, h⟩ else 0
      map_add' := fun x y ↦ by
        ext i
        change (if h : i.val < k then (x + y).ofLp ⟨i.val, h⟩ else 0) =
          (if h : i.val < k then x.ofLp ⟨i.val, h⟩ else 0) +
          (if h : i.val < k then y.ofLp ⟨i.val, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i
        change (if h : i.val < k then (c • x).ofLp ⟨i.val, h⟩ else 0) =
          c * (if h : i.val < k then x.ofLp ⟨i.val, h⟩ else 0)
        split_ifs <;> simp }
  let fi : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearMap := f
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        let e : Fin k ↪ Fin d := Fin.castLEEmb hkd
        have hsub :
            ∑ i ∈ Finset.univ.map e, ‖(f x).ofLp i‖ ^ 2 = ∑ i : Fin d, ‖(f x).ofLp i‖ ^ 2 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have hnot : ¬ i.val < k := by
            intro hlt
            apply hi
            rw [Finset.mem_map]
            exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          simp [f, hnot]
        rw [← hsub, Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [e, f] }
  exact kissingNumber_le_of_linearIsometry fi

/-- In dimension `0`, the unit sphere is empty so the Euclidean kissing number is `0`. -/
theorem euclideanKissingNumber_zero : euclideanKissingNumber 0 = 0 := by
  have hle : euclideanKissingNumber 0 ≤ 0 := by
    refine csSup_le nonempty_kissingConfig_cards ?_
    rintro k ⟨U, hU, rfl⟩
    have hUemp : U = ∅ := by
      ext u
      simp only [Finset.notMem_empty, iff_false]
      intro hu
      have h1 : ‖u‖ = 1 := (isKissingConfig_iff.mp hU).1 u hu
      have h0 : u = 0 := Subsingleton.elim u 0
      rw [h0, norm_zero] at h1
      norm_num at h1
    simp [hUemp]
  exact Nat.eq_zero_of_le_zero hle

/-- In dimension `1`, the Euclidean kissing number is `2` (`{-1, +1}`). -/
theorem euclideanKissingNumber_one : euclideanKissingNumber 1 = 2 := by
  have hge : 2 ≤ euclideanKissingNumber 1 := two_le_kissingNumber
  have hle : euclideanKissingNumber 1 ≤ 2 := by
    refine csSup_le nonempty_kissingConfig_cards ?_
    rintro k ⟨U, hU, rfl⟩
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hsub : U ⊆ ({e0, -e0} : Finset (EuclideanSpace ℝ (Fin 1))) := by
      intro u hu
      have h1 : ‖u‖ = 1 := (isKissingConfig_iff.mp hU).1 u hu
      have habs : |u.ofLp 0| = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at h1
        simpa [Real.sqrt_sq_eq_abs] using h1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
      · left
        ext i
        fin_cases i
        simp [e0, hpos]
      · right
        ext i
        fin_cases i
        simp [e0, hneg]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  exact le_antisymm hle hge

end KissingNumberBounds

/-! ### Voronoi Cells and Observation `obs:alg` -/

section Voronoi

variable {E : Type*} [PseudoMetricSpace E]

/-- The Voronoi cell `V_X(x)` of `x` within domain `K` induced by `X` (Eq. `eq:Voronoi`). -/
def voronoiCell (K X : Set E) (x : E) : Set E :=
  {z ∈ K | ∀ x' ∈ X, dist z x ≤ dist z x'}

/-- Membership characterization for `voronoiCell`. -/
theorem mem_voronoiCell_iff {K X : Set E} {x z : E} :
    z ∈ voronoiCell K X x ↔ z ∈ K ∧ ∀ x' ∈ X, dist z x ≤ dist z x' :=
  Iff.rfl

/-- Every Voronoi cell is contained in the domain `K`. -/
theorem voronoiCell_subset (K X : Set E) (x : E) : voronoiCell K X x ⊆ K :=
  fun _ hz ↦ hz.1

/-- Every point `x ∈ K` belongs to its own Voronoi cell `V_X(x)`. -/
theorem self_mem_voronoiCell {K X : Set E} {x : E} (hx : x ∈ K) : x ∈ voronoiCell K X x :=
  ⟨hx, fun _ _ ↦ by simp [dist_nonneg]⟩

/-- Voronoi cells in a closed domain `K` are closed. -/
theorem isClosed_voronoiCell {K X : Set E} {x : E} (hK : IsClosed K) :
    IsClosed (voronoiCell K X x) := by
  have heq : voronoiCell K X x = K ∩ ⋂ x' ∈ X, {z : E | dist z x ≤ dist z x'} := by
    ext z
    simp [voronoiCell]
  rw [heq]
  refine hK.inter (isClosed_biInter fun x' _ ↦ ?_)
  exact isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Voronoi cells in a compact domain `K` are compact. -/
theorem isCompact_voronoiCell {K X : Set E} {x : E} (hK : IsCompact K) :
    IsCompact (voronoiCell K X x) := by
  have heq : voronoiCell K X x = K ∩ ⋂ x' ∈ X, {z : E | dist z x ≤ dist z x'} := by
    ext z
    simp [voronoiCell]
  rw [heq]
  exact hK.inter_right (isClosed_biInter fun x' _ ↦
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))

/-- The Voronoi cells of any finite nonempty set `X` cover the domain `K`. -/
theorem voronoiCell_cover {K X : Set E} (hXfin : X.Finite) (hXne : X.Nonempty)
    {z : E} (hz : z ∈ K) : ∃ x ∈ X, z ∈ voronoiCell K X x := by
  classical
  obtain ⟨x, hxX, hmin⟩ :=
    hXfin.toFinset.exists_min_image (fun x' ↦ dist z x') (by simpa using hXne)
  exact ⟨x, hXfin.mem_toFinset.mp hxX, hz, fun x' hx' ↦ hmin x' (hXfin.mem_toFinset.mpr hx')⟩

/-- **Observation `obs:alg`**: querying any point `q ∈ V_X(x)` either (i) discovers a new hidden
point `f q ∈ H \ X`, or (ii) returns a point `f q ∈ X` equidistant from `q` to `x`, in which case
the open ball `B(q, dist q x)` contains no points of `H`. -/
theorem voronoiCell_query_observation {K X H : Set E} {x : E} {f : K → E}
    (hXH : X ⊆ H) (hxX : x ∈ X) (hf : IsNearestNeighborMap K H f)
    {q : K} (hq : (q : E) ∈ voronoiCell K X x) :
    f q ∈ H \ X ∨
      (f q ∈ X ∧ dist (q : E) (f q) = dist (q : E) x ∧
        Disjoint H (Metric.ball (q : E) (dist (q : E) x))) := by
  obtain ⟨hfH, hfmin⟩ := hf q
  by_cases hfx : f q ∈ X
  · right
    have hle1 : dist (q : E) (f q) ≤ dist (q : E) x := hfmin x (hXH hxX)
    have hle2 : dist (q : E) x ≤ dist (q : E) (f q) := hq.2 (f q) hfx
    have heq : dist (q : E) (f q) = dist (q : E) x := le_antisymm hle1 hle2
    refine ⟨hfx, heq, Set.disjoint_left.mpr fun h hH hball ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm] at hball
    have hge : dist (q : E) (f q) ≤ dist (q : E) h := hfmin h hH
    linarith
  · exact Or.inl ⟨hfH, hfx⟩

end Voronoi

/-! ### Finite Sequences (`FinSeq`) with Canonical Borel Measurability -/

section FinSeq

/-- A finite sequence of elements of `α`, represented as a dependent pair `(m, f : Fin m → α)` so
that it inherits Mathlib's canonical `MeasurableSpace` via `Sigma` and `Pi`. -/
abbrev FinSeq (α : Type*) := Σ m : ℕ, Fin m → α

namespace FinSeq

/-- The empty finite sequence. -/
@[expose] def empty {α : Type*} : FinSeq α := ⟨0, Fin.elim0⟩

/-- A singleton finite sequence. -/
@[expose] def singleton {α : Type*} (a : α) : FinSeq α := ⟨1, fun _ ↦ a⟩

/-- Concatenation of two finite sequences. -/
@[expose] def append {α : Type*} (s t : FinSeq α) : FinSeq α :=
  ⟨s.1 + t.1, Fin.append s.2 t.2⟩

/-- Pointwise map on a finite sequence. -/
@[expose] def map {α β : Type*} (f : α → β) (s : FinSeq α) : FinSeq β :=
  ⟨s.1, f ∘ s.2⟩

/-- The underlying set of elements appearing in a finite sequence. -/
def toSet {α : Type*} (s : FinSeq α) : Set α :=
  Set.range s.2

/-- Convert a `List α` to a `FinSeq α`. -/
def ofList {α : Type*} (l : List α) : FinSeq α :=
  ⟨l.length, l.get⟩

/-- Convert a `FinSeq α` to a `List α`. -/
def toList {α : Type*} (s : FinSeq α) : List α :=
  List.ofFn s.2

/-- Convert a `Finset α` to a `FinSeq α` with no duplicate entries. -/
noncomputable def ofFinset {α : Type*} (s : Finset α) : FinSeq α :=
  ofList s.toList

@[simp]
theorem empty_fst {α : Type*} : (empty : FinSeq α).1 = 0 := by rfl

@[simp]
theorem singleton_fst {α : Type*} (a : α) : (singleton a).1 = 1 := by rfl

@[simp]
theorem append_fst {α : Type*} (s t : FinSeq α) : (append s t).1 = s.1 + t.1 := by rfl

@[simp]
theorem map_fst {α β : Type*} (f : α → β) (s : FinSeq α) : (map f s).1 = s.1 := by rfl

@[simp]
theorem ofList_fst {α : Type*} (l : List α) : (ofList l).1 = l.length := by rfl

@[simp]
theorem toSet_ofList {α : Type*} (l : List α) : (ofList l).toSet = {a | a ∈ l} := by
  ext a
  simp only [toSet, ofList, mem_range, mem_ofPred_eq]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.get_mem l i, fun ha ↦ by
    obtain ⟨i, hi⟩ := List.get_of_mem ha
    exact ⟨i, hi⟩⟩

@[simp]
theorem toSet_ofFinset {α : Type*} (s : Finset α) : (ofFinset s).toSet = (s : Set α) := by
  ext a
  simp [ofFinset]

@[simp]
theorem ofFinset_fst {α : Type*} (s : Finset α) : (ofFinset s).1 = s.card := by
  simp [ofFinset]

theorem mem_toSet_iff {α : Type*} {s : FinSeq α} {a : α} :
    a ∈ s.toSet ↔ ∃ i : Fin s.1, s.2 i = a :=
  Iff.rfl

theorem mem_toSet_self {α : Type*} (s : FinSeq α) (i : Fin s.1) : s.2 i ∈ s.toSet :=
  ⟨i, rfl⟩

@[simp]
theorem toSet_empty {α : Type*} : (empty : FinSeq α).toSet = ∅ := by
  ext a
  simp [toSet, empty]

@[simp]
theorem toSet_singleton {α : Type*} (a : α) : (singleton a).toSet = {a} := by
  ext x
  simp [toSet, singleton, eq_comm]

@[simp]
theorem singleton_snd {α : Type*} (a : α) (i : Fin 1) : (singleton a).2 i = a := by rfl

@[simp]
theorem map_snd {α β : Type*} (f : α → β) (s : FinSeq α) (i : Fin s.1) :
    (map f s).2 i = f (s.2 i) := by rfl

theorem append_snd_castAdd {α : Type*} (s t : FinSeq α) (i : Fin s.1) :
    (append s t).2 (Fin.castAdd t.1 i) = s.2 i := by
  simp [append, Fin.append_left]

theorem append_snd_natAdd {α : Type*} (s t : FinSeq α) (j : Fin t.1) :
    (append s t).2 (Fin.natAdd s.1 j) = t.2 j := by
  simp [append, Fin.append_right]

theorem map_map {α β γ : Type*} (g : β → γ) (f : α → β) (s : FinSeq α) :
    (s.map f).map g = s.map (g ∘ f) := by rfl

theorem map_append {α β : Type*} (f : α → β) (s t : FinSeq α) :
    (append s t).map f = append (s.map f) (t.map f) := by
  rcases s with ⟨m, fs⟩
  rcases t with ⟨n, ft⟩
  refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [map, append]

theorem append_assoc {α : Type*} (a b c : FinSeq α) :
    append (append a b) c = append a (append b c) := by
  rcases a with ⟨ma, fa⟩
  rcases b with ⟨mb, fb⟩
  rcases c with ⟨mc, fc⟩
  refine Sigma.ext (Nat.add_assoc ma mb mc)
    ((Fin.heq_fun_iff (Nat.add_assoc ma mb mc)).mpr fun i ↦ ?_)
  dsimp only [append]
  refine Fin.addCases (fun ab ↦ ?_) (fun ic ↦ ?_) i
  · refine Fin.addCases (fun ia ↦ ?_) (fun ib ↦ ?_) ab
    · have hR : (⟨(Fin.castAdd mc (Fin.castAdd mb ia)).1, by omega⟩ : Fin (ma + (mb + mc))) =
          Fin.castAdd (mb + mc) ia := Fin.ext rfl
      rw [hR, Fin.append_left, Fin.append_left, Fin.append_left]
    · have hR : (⟨(Fin.castAdd mc (Fin.natAdd ma ib)).1, by omega⟩ : Fin (ma + (mb + mc))) =
          Fin.natAdd ma (Fin.castAdd mc ib) := Fin.ext rfl
      rw [hR, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
  · have hR : (⟨(Fin.natAdd (ma + mb) ic).1, by omega⟩ : Fin (ma + (mb + mc))) =
        Fin.natAdd ma (Fin.natAdd mb ic) := Fin.ext (by simp [Nat.add_assoc])
    rw [hR, Fin.append_right, Fin.append_right, Fin.append_right]

theorem toSet_finite {α : Type*} (s : FinSeq α) : s.toSet.Finite :=
  Set.finite_range s.2

theorem mem_toSet_append {α : Type*} {s t : FinSeq α} {a : α} :
    a ∈ (append s t).toSet ↔ a ∈ s.toSet ∨ a ∈ t.toSet := by
  simp only [toSet, append, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j ↦ Or.inl ⟨j, ?_⟩) (fun j ↦ Or.inr ⟨j, ?_⟩) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd t.1 j, by simp [Fin.append_left]⟩
    · exact ⟨Fin.natAdd s.1 j, by simp [Fin.append_right]⟩

private theorem measurableSet_sigma_iff' {ι : Type*} {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] {s : Set (Σ i, π i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet ((Sigma.mk i : π i → Σ j, π j) ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

private theorem measurable_sigmaMk' {ι : Type*} {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] (i : ι) : Measurable (Sigma.mk i : π i → Σ j, π j) :=
  fun _ hs ↦ measurableSet_sigma_iff'.mp hs i

private theorem measurableEmbedding_sigmaMk' {ι : Type*} {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] (i : ι) : MeasurableEmbedding (Sigma.mk i : π i → Σ j, π j) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk' i
  measurableSet_image' s hs := by
    classical
    rw [measurableSet_sigma_iff']
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [sigma_mk_injective.preimage_image] using hs
    · have hemp : (Sigma.mk j : π j → Σ k, π k) ⁻¹' (Sigma.mk i '' s) = ∅ := by
        ext x
        simp [Ne.symm hji]
      rw [hemp]
      exact MeasurableSet.empty

private theorem measurable_from_sigma_aux {ι : Type*} {π : ι → Type*} {β : Type*}
    [∀ i, MeasurableSpace (π i)] [MeasurableSpace β] {f : (Σ i, π i) → β}
    (hf : ∀ i, Measurable fun x : π i ↦ f ⟨i, x⟩) : Measurable f := by
  intro s hs
  rw [measurableSet_sigma_iff']
  intro i
  exact hf i hs

/-- Concatenation of `FinSeq` is jointly measurable. -/
theorem measurable_append {α : Type*} [MeasurableSpace α] :
    Measurable fun p : FinSeq α × FinSeq α ↦ append p.1 p.2 := by
  let e : FinSeq α × FinSeq α ≃ᵐ Σ mn : ℕ × ℕ, (Fin mn.1 → α) × (Fin mn.2 → α) :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩
      invFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun := by
        intro s hs
        let mkM (m : ℕ) : (Fin m → α) → FinSeq α := fun f ↦ ⟨m, f⟩
        have hdecomp :
            (fun p : FinSeq α × FinSeq α ↦
              (⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩ :
                Σ mn : ℕ × ℕ, (Fin mn.1 → α) × (Fin mn.2 → α))) ⁻¹' s =
              ⋃ m : ℕ, ⋃ n : ℕ,
                (Prod.map (mkM m) (mkM n)) ''
                  {q : (Fin m → α) × (Fin n → α) | (⟨(m, n), q⟩ :
                    Σ mn : ℕ × ℕ, (Fin mn.1 → α) × (Fin mn.2 → α)) ∈ s} := by
          ext ⟨⟨m₁, f⟩, ⟨n₁, g⟩⟩
          simp only [mem_preimage, mem_iUnion, mem_image, mem_ofPred_eq, mkM]
          constructor
          · intro h
            exact ⟨m₁, n₁, (f, g), h, rfl⟩
          · rintro ⟨m, n, ⟨f', g'⟩, h, hpair⟩
            rcases Prod.mk.inj hpair with ⟨h1, h2⟩
            cases h1
            cases h2
            exact h
        change MeasurableSet ((fun p : FinSeq α × FinSeq α ↦
          (⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩ :
            Σ mn : ℕ × ℕ, (Fin mn.1 → α) × (Fin mn.2 → α))) ⁻¹' s)
        rw [hdecomp]
        refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun n ↦ ?_
        have hmn :
            MeasurableSet {q : (Fin m → α) × (Fin n → α) |
              (⟨(m, n), q⟩ : Σ mn : ℕ × ℕ, (Fin mn.1 → α) × (Fin mn.2 → α)) ∈ s} :=
          measurableSet_sigma_iff'.mp hs (m, n)
        have hme : MeasurableEmbedding (Prod.map (mkM m) (mkM n)) :=
          (measurableEmbedding_sigmaMk' (π := fun k ↦ Fin k → α) m).prodMap
            (measurableEmbedding_sigmaMk' (π := fun k ↦ Fin k → α) n)
        exact hme.measurableSet_image.mpr hmn
      measurable_invFun := by
        refine measurable_from_sigma_aux fun ⟨m, n⟩ ↦ ?_
        exact ((measurable_sigmaMk' (π := fun k ↦ Fin k → α) m).comp measurable_fst).prodMk
          ((measurable_sigmaMk' (π := fun k ↦ Fin k → α) n).comp measurable_snd) }
  have hcomp :
      (fun p : FinSeq α × FinSeq α ↦ append p.1 p.2) =
        (fun x : Σ mn : ℕ × ℕ, (Fin mn.1 → α) × (Fin mn.2 → α) ↦
          (⟨x.1.1 + x.1.2, Fin.append x.2.1 x.2.2⟩ : FinSeq α)) ∘ e := rfl
  rw [hcomp]
  refine (measurable_from_sigma_aux fun ⟨m, n⟩ ↦ ?_).comp e.measurable
  refine (measurable_sigmaMk' (π := fun k ↦ Fin k → α) (m + n)).comp ?_
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp only [Fin.append_right]
    exact (measurable_pi_apply j).comp measurable_snd

/-- Mapping a jointly measurable parameterized function `g : Θ × α → β` over a `FinSeq α` is
jointly measurable in `(θ, s)`. -/
theorem measurable_map_param {Θ α β : Type*} [MeasurableSpace Θ] [MeasurableSpace α]
    [MeasurableSpace β] {g : Θ × α → β} (hg : Measurable g) :
    Measurable fun p : Θ × FinSeq α ↦ map (fun a ↦ g (p.1, a)) p.2 := by
  let e : Θ × FinSeq α ≃ᵐ Σ m : ℕ, Θ × (Fin m → α) :=
    { toFun := fun p ↦ ⟨p.2.1, (p.1, p.2.2)⟩
      invFun := fun x ↦ (x.2.1, ⟨x.1, x.2.2⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun := by
        intro s hs
        let mkM (m : ℕ) : (Fin m → α) → FinSeq α := fun f ↦ ⟨m, f⟩
        have hdecomp :
            (fun p : Θ × FinSeq α ↦ (⟨p.2.1, (p.1, p.2.2)⟩ : Σ m : ℕ, Θ × (Fin m → α))) ⁻¹' s =
              ⋃ m : ℕ, (Prod.map id (mkM m)) ''
                {q : Θ × (Fin m → α) | (⟨m, q⟩ : Σ m : ℕ, Θ × (Fin m → α)) ∈ s} := by
          ext ⟨θ, ⟨m, f⟩⟩
          simp only [mem_preimage, mem_iUnion, mem_image, mem_ofPred_eq, mkM]
          constructor
          · intro h
            exact ⟨m, (θ, f), h, rfl⟩
          · rintro ⟨m', ⟨θ', f'⟩, h, hpair⟩
            rcases Prod.mk.inj hpair with ⟨rfl, h2⟩
            cases h2
            exact h
        change MeasurableSet ((fun p : Θ × FinSeq α ↦
          (⟨p.2.1, (p.1, p.2.2)⟩ : Σ m : ℕ, Θ × (Fin m → α))) ⁻¹' s)
        rw [hdecomp]
        refine MeasurableSet.iUnion fun m ↦ ?_
        have hm : MeasurableSet {q : Θ × (Fin m → α) | (⟨m, q⟩ : Σ m : ℕ, Θ × (Fin m → α)) ∈ s} :=
          measurableSet_sigma_iff'.mp hs m
        have hme : MeasurableEmbedding (Prod.map (id : Θ → Θ) (mkM m)) :=
          MeasurableEmbedding.id.prodMap (measurableEmbedding_sigmaMk' (π := fun k ↦ Fin k → α) m)
        exact hme.measurableSet_image.mpr hm
      measurable_invFun := by
        refine measurable_from_sigma_aux fun m ↦ ?_
        exact measurable_fst.prodMk
          ((measurable_sigmaMk' (π := fun k ↦ Fin k → α) m).comp measurable_snd) }
  have hcomp :
      (fun p : Θ × FinSeq α ↦ map (fun a ↦ g (p.1, a)) p.2) =
        (fun x : Σ m : ℕ, Θ × (Fin m → α) ↦
          (⟨x.1, fun i ↦ g (x.2.1, x.2.2 i)⟩ : FinSeq β)) ∘ e := rfl
  rw [hcomp]
  refine (measurable_from_sigma_aux fun m ↦ ?_).comp e.measurable
  refine (measurable_sigmaMk' (π := fun k ↦ Fin k → β) m).comp ?_
  refine Measurable.of_eval fun i ↦ ?_
  exact hg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Equality of underlying sets `{s, t | s.toSet = t.toSet}` is a measurable relation on
`FinSeq α × FinSeq α` when `α` is a second-countable Hausdorff Borel space. -/
theorem measurableSet_toSet_eq {α : Type*} [TopologicalSpace α] [T2Space α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] :
    MeasurableSet {p : FinSeq α × FinSeq α | p.1.toSet = p.2.toSet} := by
  let mkM (m : ℕ) : (Fin m → α) → FinSeq α := fun f ↦ ⟨m, f⟩
  have heq :
      {p : FinSeq α × FinSeq α | p.1.toSet = p.2.toSet} =
        ⋃ m : ℕ, ⋃ n : ℕ,
          (Prod.map (mkM m) (mkM n)) ''
            {q : (Fin m → α) × (Fin n → α) |
              (∀ i : Fin m, ∃ j : Fin n, q.1 i = q.2 j) ∧
              (∀ j : Fin n, ∃ i : Fin m, q.2 j = q.1 i)} := by
    ext ⟨⟨m, f⟩, ⟨n, g⟩⟩
    simp only [mem_ofPred_eq, toSet, mem_iUnion, mem_image, mkM]
    constructor
    · intro h
      refine ⟨m, n, (f, g), ⟨?_, ?_⟩, rfl⟩
      · intro i
        have : f i ∈ Set.range g := h ▸ mem_range_self i
        obtain ⟨j, hj⟩ := this
        exact ⟨j, hj.symm⟩
      · intro j
        have : g j ∈ Set.range f := h.symm ▸ mem_range_self j
        obtain ⟨i, hi⟩ := this
        exact ⟨i, hi.symm⟩
    · rintro ⟨m', n', ⟨f', g'⟩, ⟨h1, h2⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨h1', h2'⟩
      cases h1'
      cases h2'
      ext x
      simp only [mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ by obtain ⟨j, hj⟩ := h1 i; exact ⟨j, hj.symm.trans hi⟩,
        fun ⟨j, hj⟩ ↦ by obtain ⟨i, hi⟩ := h2 j; exact ⟨i, hi.symm.trans hj⟩⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun n ↦ ?_
  have hme : MeasurableEmbedding (Prod.map (mkM m) (mkM n)) :=
    (measurableEmbedding_sigmaMk' (π := fun k ↦ Fin k → α) m).prodMap
      (measurableEmbedding_sigmaMk' (π := fun k ↦ Fin k → α) n)
  refine hme.measurableSet_image.mpr ?_
  have h1 :
      MeasurableSet {q : (Fin m → α) × (Fin n → α) | ∀ i : Fin m, ∃ j : Fin n, q.1 i = q.2 j} := by
    simp only [ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
    exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)
  have h2 :
      MeasurableSet {q : (Fin m → α) × (Fin n → α) | ∀ j : Fin n, ∃ i : Fin m, q.2 j = q.1 i} := by
    simp only [ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun i ↦ ?_
    exact measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)
  exact h1.inter h2

/-- Membership `{(s, a) | a ∈ s.toSet}` is a measurable relation on `FinSeq α × α` when `α` is
second-countable Hausdorff Borel. -/
theorem measurableSet_mem_toSet {α : Type*} [TopologicalSpace α] [T2Space α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] :
    MeasurableSet {p : FinSeq α × α | p.2 ∈ p.1.toSet} := by
  let mkM (m : ℕ) : (Fin m → α) → FinSeq α := fun f ↦ ⟨m, f⟩
  have heq :
      {p : FinSeq α × α | p.2 ∈ p.1.toSet} =
        ⋃ m : ℕ, (Prod.map (mkM m) id) ''
          {q : (Fin m → α) × α | ∃ i : Fin m, q.1 i = q.2} := by
    ext ⟨⟨m, f⟩, a⟩
    simp only [mem_ofPred_eq, toSet, mem_range, mem_iUnion, mem_image, mkM]
    constructor
    · intro h
      exact ⟨m, (f, a), h, rfl⟩
    · rintro ⟨m', ⟨f', a'⟩, h, hpair⟩
      rcases Prod.mk.inj hpair with ⟨h1', rfl⟩
      cases h1'
      exact h
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have hme : MeasurableEmbedding (Prod.map (mkM m) (id : α → α)) :=
    (measurableEmbedding_sigmaMk' (π := fun k ↦ Fin k → α) m).prodMap MeasurableEmbedding.id
  refine hme.measurableSet_image.mpr ?_
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_snd

end FinSeq

end FinSeq

/-! ### Deterministic and Randomized Adaptive Query Algorithms -/

section AdaptiveAlgorithms

/-- A deterministic batched adaptive query algorithm issuing queries in `Q`, receiving oracle
answers in `Ans`, and returning an output in `Out`. Given the transcript of `(query, answer)`
pairs collected in prior rounds, `step` either halts with `Sum.inl out` or issues a finite batch
`Sum.inr batch` of queries for the next round. -/
@[ext]
structure AdaptiveQueryAlg (Q Ans Out : Type*) where
  /-- Next-round policy: halt with output or submit a batch of queries. -/
  step : FinSeq (Q × Ans) → Out ⊕ FinSeq Q

namespace AdaptiveQueryAlg

variable {Q Ans Out : Type*}

/-- Execute `alg` against oracle `o` for up to `t` rounds, returning `(transcript, rounds, output)`.
Once the algorithm halts, the state remains stationary for all later `t`. -/
def run (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) :
    ℕ → FinSeq (Q × Ans) × ℕ × Option Out
  | 0 =>
    match alg.step FinSeq.empty with
    | .inl out => (FinSeq.empty, 0, some out)
    | .inr _ => (FinSeq.empty, 0, none)
  | t + 1 =>
    match alg.run o t with
    | (hist, r, some out) => (hist, r, some out)
    | (hist, r, none) =>
      match alg.step hist with
      | .inl out => (hist, r, some out)
      | .inr batch =>
        let hist' := FinSeq.append hist (batch.map fun q ↦ (q, o q))
        match alg.step hist' with
        | .inl out => (hist', r + 1, some out)
        | .inr _ => (hist', r + 1, none)

/-- `alg` terminates on oracle `o` with output `out` using at most `R` rounds and at most `M`
total queries. -/
def TerminatesWith (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) (R M : ℕ) (out : Out) : Prop :=
  ∃ t, (alg.run o t).2.2 = some out ∧ (alg.run o t).2.1 ≤ R ∧ (alg.run o t).1.1 ≤ M

/-- `alg` eventually terminates on oracle `o` with output `out`. -/
def Outputs (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) (out : Out) : Prop :=
  ∃ t, (alg.run o t).2.2 = some out

/-- `alg` never makes more than `M` total queries on oracle `o`. -/
def QueryBound (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) (M : ℕ) : Prop :=
  ∀ t, (alg.run o t).1.1 ≤ M

/-- Round-0 equation lemma for `AdaptiveQueryAlg.run`. -/
theorem run_zero (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) :
    alg.run o 0 =
      match alg.step FinSeq.empty with
      | .inl out => (FinSeq.empty, 0, some out)
      | .inr _ => (FinSeq.empty, 0, none) := by
  rw [run]
  rfl

/-- Successor-round equation lemma for `AdaptiveQueryAlg.run`. -/
theorem run_succ (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) (t : ℕ) :
    alg.run o (t + 1) =
      match alg.run o t with
      | (hist, r, some out) => (hist, r, some out)
      | (hist, r, none) =>
        match alg.step hist with
        | .inl out => (hist, r, some out)
        | .inr batch =>
          let hist' := FinSeq.append hist (batch.map fun q ↦ (q, o q))
          match alg.step hist' with
          | .inl out => (hist', r + 1, some out)
          | .inr _ => (hist', r + 1, none) := by
  rw [run]
  rfl

/-- Characterization of `TerminatesWith`. -/
theorem terminatesWith_iff {alg : AdaptiveQueryAlg Q Ans Out} {o : Q → Ans} {R M : ℕ} {out : Out} :
    alg.TerminatesWith o R M out ↔
      ∃ t, (alg.run o t).2.2 = some out ∧ (alg.run o t).2.1 ≤ R ∧ (alg.run o t).1.1 ≤ M :=
  Iff.rfl

/-- Characterization of `Outputs`. -/
theorem outputs_iff {alg : AdaptiveQueryAlg Q Ans Out} {o : Q → Ans} {out : Out} :
    alg.Outputs o out ↔ ∃ t, (alg.run o t).2.2 = some out :=
  Iff.rfl

/-- Characterization of `QueryBound`. -/
theorem queryBound_iff {alg : AdaptiveQueryAlg Q Ans Out} {o : Q → Ans} {M : ℕ} :
    alg.QueryBound o M ↔ ∀ t, (alg.run o t).1.1 ≤ M :=
  Iff.rfl

/-- Whenever `run` has halted with `some out` at step `t`, `alg.step` on the final transcript
returns `Sum.inl out`. -/
theorem step_eq_inl_of_run_eq_some {alg : AdaptiveQueryAlg Q Ans Out} {o : Q → Ans} {t : ℕ}
    {out : Out} (ht : (alg.run o t).2.2 = some out) :
    alg.step (alg.run o t).1 = Sum.inl out := by
  induction t with
  | zero =>
    rw [run] at ht ⊢
    cases hst : alg.step FinSeq.empty with
    | inl o' =>
      simp only [hst, Option.some.injEq] at ht
      subst ht
      exact hst
    | inr _ => simp [hst] at ht
  | succ k ih =>
    rw [run] at ht ⊢
    rcases hrun : alg.run o k with ⟨hist, r, res⟩
    rw [hrun] at ht
    cases res with
    | some o' =>
      simp only [Option.some.injEq] at ht
      subst ht
      have h' := ih (by rw [hrun])
      rwa [hrun] at h'
    | none =>
      dsimp only at ht ⊢
      cases hst : alg.step hist with
      | inl o' =>
        simp only [hst, Option.some.injEq] at ht
        subst ht
        exact hst
      | inr batch =>
        simp only [hst] at ht ⊢
        cases hst' : alg.step (FinSeq.append hist (batch.map fun q ↦ (q, o q))) with
        | inl o' =>
          simp only [hst', Option.some.injEq] at ht
          subst ht
          exact hst'
        | inr _ => simp [hst'] at ht

/-- Once `run` reaches a halting output at step `t`, it remains identical at `t + 1`. -/
theorem run_succ_of_isSome {alg : AdaptiveQueryAlg Q Ans Out} {o : Q → Ans} {t : ℕ} {out : Out}
    (h : (alg.run o t).2.2 = some out) : alg.run o (t + 1) = alg.run o t := by
  rw [run]
  rcases hrun : alg.run o t with ⟨hist, r, res⟩
  rw [hrun] at h
  simp only at h
  subst h
  rfl

/-- Once `run` reaches a halting output at step `t`, it remains identical for all `s ≥ t`. -/
theorem run_eq_of_isSome_le {alg : AdaptiveQueryAlg Q Ans Out} {o : Q → Ans} {t s : ℕ} {out : Out}
    (h : (alg.run o t).2.2 = some out) (hts : t ≤ s) : alg.run o s = alg.run o t := by
  induction s with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero hts
    subst ht0
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hts with rfl | hlt
    · rfl
    · have hle : t ≤ k := Nat.lt_succ_iff.mp hlt
      have hk : alg.run o k = alg.run o t := ih hle
      rw [run_succ_of_isSome (hk ▸ h), hk]

/-- The output of `alg` on `o` is unique if it terminates. -/
theorem outputs_unique {alg : AdaptiveQueryAlg Q Ans Out} {o : Q → Ans} {out₁ out₂ : Out}
    (h₁ : alg.Outputs o out₁) (h₂ : alg.Outputs o out₂) : out₁ = out₂ := by
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  rcases le_total t₁ t₂ with hle | hle
  · have := congrArg (fun x ↦ x.2.2) (run_eq_of_isSome_le ht₁ hle)
    rw [ht₂, ht₁] at this
    exact Option.some.inj this.symm
  · have := congrArg (fun x ↦ x.2.2) (run_eq_of_isSome_le ht₂ hle)
    rw [ht₁, ht₂] at this
    exact Option.some.inj this

/-- The transcript entries at `t` appear in the transcript at `t + 1`. -/
theorem run_toSet_subset_succ (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) (t : ℕ) :
    (alg.run o t).1.toSet ⊆ (alg.run o (t + 1)).1.toSet := by
  rw [run]
  rcases alg.run o t with ⟨hist, r, res⟩
  cases res with
  | some out => exact Subset.rfl
  | none =>
    dsimp only
    cases alg.step hist with
    | inl out => exact Subset.rfl
    | inr batch =>
      intro p hp
      dsimp only
      cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, o q))) <;>
        exact FinSeq.mem_toSet_append.mpr (Or.inl hp)

/-- The number of rounds `(alg.run o t).2.1` is at most `t`. -/
theorem run_rounds_le (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) (t : ℕ) :
    (alg.run o t).2.1 ≤ t := by
  induction t with
  | zero =>
    rw [run]
    cases alg.step FinSeq.empty <;> simp
  | succ k ih =>
    rw [run]
    rcases hrun : alg.run o k with ⟨hist, r, res⟩
    rw [hrun] at ih
    cases res with
    | some out => exact Nat.le_succ_of_le ih
    | none =>
      dsimp only
      cases alg.step hist with
      | inl out => exact Nat.le_succ_of_le ih
      | inr batch =>
        dsimp only
        cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, o q))) <;>
          exact Nat.succ_le_succ ih

/-- **Invariant of `run`**: whenever `(alg.run o t).2.2 = none`, `alg.step (alg.run o t).1` is a
query batch (never `.inl`). -/
theorem step_isRight_of_run_none (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) {t : ℕ}
    (h : (alg.run o t).2.2 = none) : ∃ batch, alg.step (alg.run o t).1 = Sum.inr batch := by
  cases t with
  | zero =>
    rw [run] at h ⊢
    cases hstep : alg.step FinSeq.empty with
    | inl out => simp [hstep] at h
    | inr batch => exact ⟨batch, hstep⟩
  | succ k =>
    rw [run] at h ⊢
    rcases hrun : alg.run o k with ⟨hist, r, res⟩
    rw [hrun] at h
    cases res with
    | some out => simp at h
    | none =>
      dsimp only at h ⊢
      cases hstep : alg.step hist with
      | inl out => simp [hstep] at h
      | inr batch =>
        simp only [hstep] at h ⊢
        cases hstep' : alg.step (FinSeq.append hist (batch.map fun q ↦ (q, o q))) with
        | inl out => simp [hstep'] at h
        | inr batch' => exact ⟨batch', hstep'⟩

/-- If at step `t` the algorithm has not halted and issues an empty batch, it never halts. -/
theorem run_none_of_empty_batch (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) {t : ℕ}
    (hnone : (alg.run o t).2.2 = none) (hempty : ∃ batch, alg.step (alg.run o t).1 = Sum.inr batch ∧
      batch.1 = 0) : ∀ k, (alg.run o (t + k)).1 = (alg.run o t).1 ∧
        (alg.run o (t + k)).2.2 = none := by
  intro k
  induction k with
  | zero => exact ⟨rfl, hnone⟩
  | succ j ih =>
    have hstep_eq : alg.run o (t + (j + 1)) = alg.run o ((t + j) + 1) := by ring_nf
    rw [hstep_eq, run]
    rcases hrun : alg.run o (t + j) with ⟨hist, r, res⟩
    rw [hrun] at ih
    simp only at ih
    obtain ⟨hhist, hres⟩ := ih
    subst hres
    obtain ⟨batch, hbatch, hlen0⟩ := hempty
    rw [← hhist] at hbatch
    simp only [hbatch]
    have happ : FinSeq.append hist (batch.map fun q ↦ (q, o q)) = hist := by
      rcases hist with ⟨m, f⟩
      rcases batch with ⟨b, g⟩
      simp only at hlen0
      subst hlen0
      refine Sigma.ext (Nat.add_zero m) ?_
      change Fin.append f ((fun q ↦ (q, o q)) ∘ g) ≍ f
      rw [Fin.heq_fun_iff (Nat.add_zero m)]
      intro i
      simpa using Fin.append_left f ((fun q ↦ (q, o q)) ∘ g) i
    rw [happ, hbatch]
    exact ⟨hhist, rfl⟩

/-- If `alg` makes at most `M` queries on `o` and halts with output `out`, then it has already
halted by round `M`: `(alg.run o M).2.2 = some out`. -/
theorem run_eq_some_of_queryBound {alg : AdaptiveQueryAlg Q Ans Out} {o : Q → Ans} {M : ℕ}
    {out : Out} (hM : alg.QueryBound o M) (hout : alg.Outputs o out) :
    (alg.run o M).2.2 = some out := by
  obtain ⟨t, ht⟩ := hout
  have hle : ∀ s, (alg.run o s).2.2 = none → s ≤ (alg.run o s).1.1 := by
    intro s hs
    induction s with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk_none : (alg.run o k).2.2 = none := by
        by_contra hne
        obtain ⟨o', ho'⟩ := Option.ne_none_iff_exists'.mp hne
        have hcontr := congrArg (fun x ↦ x.2.2) (run_succ_of_isSome ho')
        rw [hs, ho'] at hcontr
        simp at hcontr
      have ihk := ih hk_none
      obtain ⟨batch, hbatch⟩ := step_isRight_of_run_none alg o hk_none
      have hbpos : 0 < batch.1 := by
        by_contra h0
        have hb0 : batch.1 = 0 := Nat.eq_zero_of_not_pos h0
        have hnever := run_none_of_empty_batch alg o hk_none ⟨batch, hbatch, hb0⟩
        rcases le_total k t with hkt | htk
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkt
          have hcontr := (hnever d).2
          rw [ht] at hcontr
          simp at hcontr
        · have hcontr := congrArg (fun x ↦ x.2.2) (run_eq_of_isSome_le ht htk)
          rw [hk_none, ht] at hcontr
          simp at hcontr
      have hlen : (alg.run o (k + 1)).1.1 = (alg.run o k).1.1 + batch.1 := by
        rw [run]
        rcases hrun : alg.run o k with ⟨hist, r, res⟩
        rw [hrun] at hk_none hbatch
        simp only at hk_none hbatch
        subst hk_none
        dsimp only
        simp only [hbatch]
        cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, o q))) <;> rfl
      omega
  by_cases hMnone : (alg.run o M).2.2 = none
  · obtain ⟨batch, hbatch⟩ := step_isRight_of_run_none alg o hMnone
    have hbpos : 0 < batch.1 := by
      by_contra h0
      have hb0 : batch.1 = 0 := Nat.eq_zero_of_not_pos h0
      have hnever := run_none_of_empty_batch alg o hMnone ⟨batch, hbatch, hb0⟩
      rcases le_total M t with hMt | htM
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMt
        have hcontr := (hnever d).2
        rw [ht] at hcontr
        simp at hcontr
      · have hcontr := congrArg (fun x ↦ x.2.2) (run_eq_of_isSome_le ht htM)
        rw [hMnone, ht] at hcontr
        simp at hcontr
    have hlen : (alg.run o (M + 1)).1.1 = (alg.run o M).1.1 + batch.1 := by
      rw [run]
      rcases hrun : alg.run o M with ⟨hist, r, res⟩
      rw [hrun] at hMnone hbatch
      simp only at hMnone hbatch
      subst hMnone
      dsimp only
      simp only [hbatch]
      cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, o q))) <;> rfl
    have h1 := hle M hMnone
    have h2 := hM (M + 1)
    omega
  · obtain ⟨out', hout'⟩ := Option.ne_none_iff_exists'.mp hMnone
    have heq : out' = out := outputs_unique ⟨M, hout'⟩ ⟨t, ht⟩
    rwa [heq] at hout'

/-- Under `QueryBound alg o M`, `alg.Outputs o out` is equivalent to
`(alg.run o M).2.2 = some out`. -/
theorem outputs_iff_run_eq_some_of_queryBound {alg : AdaptiveQueryAlg Q Ans Out} {o : Q → Ans}
    {M : ℕ} {out : Out} (hM : alg.QueryBound o M) :
    alg.Outputs o out ↔ (alg.run o M).2.2 = some out :=
  ⟨run_eq_some_of_queryBound hM, fun h ↦ ⟨M, h⟩⟩

/-- **Oracle Agreement Lemma**: if two oracles `o₁` and `o₂` agree on every query appearing in the
transcript `(alg.run o₁ t).1`, then `alg.run o₂ t = alg.run o₁ t`. -/
theorem run_eq_of_agree {alg : AdaptiveQueryAlg Q Ans Out} {o₁ o₂ : Q → Ans} {t : ℕ}
    (hagree : ∀ p ∈ (alg.run o₁ t).1.toSet, o₂ p.1 = o₁ p.1) :
    alg.run o₂ t = alg.run o₁ t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hagree_k : ∀ p ∈ (alg.run o₁ k).1.toSet, o₂ p.1 = o₁ p.1 :=
      fun p hp ↦ hagree p (run_toSet_subset_succ alg o₁ k hp)
    have ihk : alg.run o₂ k = alg.run o₁ k := ih hagree_k
    rw [run, run, ihk]
    rcases hrun : alg.run o₁ k with ⟨hist, r, res⟩
    cases res with
    | some out => rfl
    | none =>
      dsimp only
      cases hstep : alg.step hist with
      | inl out => rfl
      | inr batch =>
        dsimp only
        have hmap : batch.map (fun q ↦ (q, o₂ q)) = batch.map (fun q ↦ (q, o₁ q)) := by
          refine Sigma.ext rfl ?_
          simp only [FinSeq.map, heq_eq_eq]
          funext i
          have hmem : (batch.2 i, o₁ (batch.2 i)) ∈ (alg.run o₁ (k + 1)).1.toSet := by
            rw [run, hrun]
            dsimp only
            simp only [hstep]
            cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, o₁ q))) <;>
              exact FinSeq.mem_toSet_append.mpr (Or.inr ⟨i, rfl⟩)
          exact Prod.ext rfl (hagree _ hmem)
        rw [hmap]

/-- Every entry `(q, a)` in the transcript `(alg.run o t).1` satisfies `a = o q`. -/
theorem run_transcript_sound (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) (t : ℕ) :
    ∀ p ∈ (alg.run o t).1.toSet, p.2 = o p.1 := by
  induction t with
  | zero =>
    rw [run]
    cases alg.step FinSeq.empty <;> simp [FinSeq.toSet, FinSeq.empty]
  | succ k ih =>
    rw [run]
    rcases hrun : alg.run o k with ⟨hist, r, res⟩
    rw [hrun] at ih
    cases res with
    | some out => exact ih
    | none =>
      dsimp only
      cases alg.step hist with
      | inl out => exact ih
      | inr batch =>
        have hboth :
            ∀ p ∈ (FinSeq.append hist (batch.map fun q ↦ (q, o q))).toSet, p.2 = o p.1 := by
          intro p hp
          rcases FinSeq.mem_toSet_append.mp hp with hp1 | hp2
          · exact ih p hp1
          · obtain ⟨i, rfl⟩ := hp2
            rfl
        dsimp only
        cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, o q))) <;> exact hboth

end AdaptiveQueryAlg

/-- A randomized adaptive query algorithm over probability space `(Ω, prob)`. -/
@[ext]
structure RandomizedQueryAlg (Ω : Type*) [MeasurableSpace Ω] (Q Ans Out : Type*) where
  /-- Probability distribution over internal randomness. -/
  prob : Measure Ω
  /-- Proof that `prob` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure prob
  /-- Randomized adaptive policy indexing deterministic algorithms by `ω : Ω`. -/
  step : Ω → FinSeq (Q × Ans) → Out ⊕ FinSeq Q

namespace RandomizedQueryAlg

variable {Ω : Type*} [MeasurableSpace Ω] {Q Ans Out : Type*}

/-- The deterministic adaptive algorithm realized at sample point `ω : Ω`. -/
def alg (R : RandomizedQueryAlg Ω Q Ans Out) (ω : Ω) : AdaptiveQueryAlg Q Ans Out :=
  ⟨R.step ω⟩

@[simp]
theorem alg_step (R : RandomizedQueryAlg Ω Q Ans Out) (ω : Ω) :
    (R.alg ω).step = R.step ω := by rfl

/-- A randomized adaptive query algorithm is Borel-measurable if its policy
`(ω, hist) ↦ step ω hist` is jointly measurable. -/
def IsMeasurable [MeasurableSpace Q] [MeasurableSpace Ans] [MeasurableSpace Out]
    (R : RandomizedQueryAlg Ω Q Ans Out) : Prop :=
  Measurable (Function.uncurry R.step)

/-- Characterization of `RandomizedQueryAlg.IsMeasurable`. -/
theorem isMeasurable_iff [MeasurableSpace Q] [MeasurableSpace Ans] [MeasurableSpace Out]
    {R : RandomizedQueryAlg Ω Q Ans Out} :
    R.IsMeasurable ↔ Measurable (Function.uncurry R.step) :=
  Iff.rfl

/-- A randomized algorithm has uniform query budget `M` on oracle `o` if every deterministic
realization `R.alg ω` satisfies `QueryBound (R.alg ω) o M`. -/
def QueryBound (R : RandomizedQueryAlg Ω Q Ans Out) (o : Q → Ans) (M : ℕ) : Prop :=
  ∀ ω, (R.alg ω).QueryBound o M

/-- Characterization of `RandomizedQueryAlg.QueryBound`. -/
theorem queryBound_iff {R : RandomizedQueryAlg Ω Q Ans Out} {o : Q → Ans} {M : ℕ} :
    R.QueryBound o M ↔ ∀ ω, (R.alg ω).QueryBound o M :=
  Iff.rfl

/-- Joint measurability of `run` for a measurable randomized algorithm interacting with a
jointly measurable parameterized family of oracles `(θ, q) ↦ o θ q`. -/
theorem measurable_run_param {Θ : Type*} [MeasurableSpace Θ] [MeasurableSpace Q]
    [MeasurableSpace Ans] [MeasurableSpace Out]
    (R : RandomizedQueryAlg Ω Q Ans Out) (hR : R.IsMeasurable)
    {o : Θ → Q → Ans} (ho : Measurable (Function.uncurry o)) (t : ℕ) :
    Measurable (fun p : Ω × Θ ↦ ((R.alg p.1).run (o p.2) t).1) ∧
    Measurable (fun p : Ω × Θ ↦ ((R.alg p.1).run (o p.2) t).2.2) := by
  have hstep_meas : ∀ {f : Ω × Θ → FinSeq (Q × Ans)}, Measurable f →
      Measurable (fun p : Ω × Θ ↦ R.step p.1 (f p)) := fun hf ↦
    hR.comp (measurable_fst.prodMk hf)
  have hsum_opt : Measurable (Sum.elim (some : Out → Option Out)
      (fun _ : FinSeq Q ↦ (none : Option Out))) :=
    Measurable.sumElim Option.measurable_some measurable_const
  induction t with
  | zero =>
    constructor
    · have : (fun p : Ω × Θ ↦ ((R.alg p.1).run (o p.2) 0).1) = fun _ ↦ FinSeq.empty := by
        funext p; rw [AdaptiveQueryAlg.run]; dsimp [alg]; cases R.step p.1 FinSeq.empty <;> rfl
      rw [this]
      exact measurable_const
    · have : (fun p : Ω × Θ ↦ ((R.alg p.1).run (o p.2) 0).2.2) =
          fun p ↦ Sum.elim some (fun _ ↦ none) (R.step p.1 FinSeq.empty) := by
        funext p; rw [AdaptiveQueryAlg.run]; dsimp [alg]; cases R.step p.1 FinSeq.empty <;> rfl
      rw [this]
      exact hsum_opt.comp (hstep_meas measurable_const)
  | succ k ih =>
    obtain ⟨ih_hist, ih_res⟩ := ih
    let histK : Ω × Θ → FinSeq (Q × Ans) := fun p ↦ ((R.alg p.1).run (o p.2) k).1
    let resK : Ω × Θ → Option Out := fun p ↦ ((R.alg p.1).run (o p.2) k).2.2
    let sK : Ω × Θ → Out ⊕ FinSeq Q := fun p ↦ R.step p.1 (histK p)
    have hsK : Measurable sK := hstep_meas ih_hist
    have hoq : Measurable (fun p : Θ × Q ↦ (p.2, o p.1 p.2)) :=
      measurable_snd.prodMk ho
    have hmap : Measurable (fun p : Θ × FinSeq Q ↦ p.2.map (fun q ↦ (q, o p.1 q))) :=
      FinSeq.measurable_map_param hoq
    let nextHist : Ω × Θ → FinSeq (Q × Ans) := fun p ↦
      match resK p with
      | some _ => histK p
      | none =>
        match sK p with
        | .inl _ => histK p
        | .inr batch => FinSeq.append (histK p) (batch.map fun q ↦ (q, o p.2 q))
    have hnextHist_eq : (fun p : Ω × Θ ↦ ((R.alg p.1).run (o p.2) (k + 1)).1) = nextHist := by
      funext p
      simp only [nextHist, histK, resK, sK]
      rw [AdaptiveQueryAlg.run]
      rcases ((R.alg p.1).run (o p.2) k) with ⟨h, r, res⟩
      cases res with
      | some out => rfl
      | none =>
        dsimp only [alg]
        cases R.step p.1 h with
        | inl out => rfl
        | inr batch =>
          dsimp only
          cases R.step p.1 (FinSeq.append h (batch.map fun q ↦ (q, o p.2 q))) <;> rfl
    have hset : MeasurableSet {p : Ω × Θ | (resK p).isNone} := by
      have : {p : Ω × Θ | (resK p).isNone} = resK ⁻¹' {none} := by
        ext p; cases resK p <;> simp
      rw [this]
      exact ih_res Option.measurableSet_none
    have hnextHist_meas : Measurable nextHist := by
      let branchNone : Ω × Θ → FinSeq (Q × Ans) := fun p ↦
        Sum.elim (fun _ : Out ↦ histK p)
          (fun batch : FinSeq Q ↦ FinSeq.append (histK p) (batch.map fun q ↦ (q, o p.2 q)))
          (sK p)
      have hbranchNone : Measurable branchNone := by
        let g : ((Ω × Θ) × (Out ⊕ FinSeq Q)) → FinSeq (Q × Ans) := fun x ↦
          match x.2 with
          | .inl _ => histK x.1
          | .inr batch => FinSeq.append (histK x.1) (batch.map fun q ↦ (q, o x.1.2 q))
        have hg : Measurable g := by
          let e := MeasurableEquiv.prodSumDistrib (Ω × Θ) Out (FinSeq Q)
          have hge : g = (Sum.elim (fun z : (Ω × Θ) × Out ↦ histK z.1)
              (fun z : (Ω × Θ) × FinSeq Q ↦
                FinSeq.append (histK z.1) (z.2.map fun q ↦ (q, o z.1.2 q)))) ∘ e := by
            funext ⟨p, s⟩; cases s <;> rfl
          rw [hge]
          refine (Measurable.sumElim (ih_hist.comp measurable_fst) ?_).comp e.measurable
          exact FinSeq.measurable_append.comp
            ((ih_hist.comp measurable_fst).prodMk
              (hmap.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
        have hbn_eq : branchNone = g ∘ fun p ↦ (p, sK p) := by
          funext p
          dsimp only [branchNone, g, Function.comp_apply]
          cases sK p <;> rfl
        rw [hbn_eq]
        exact hg.comp (measurable_id.prodMk hsK)
      have hite : nextHist = Set.piecewise {p | (resK p).isNone} branchNone histK := by
        funext p
        by_cases hp : (resK p).isNone
        · simp only [nextHist, Set.piecewise, mem_ofPred_eq, hp, ite_true, branchNone]
          cases hres : resK p with
          | some _ => simp [hres] at hp
          | none => cases sK p <;> rfl
        · simp only [nextHist, Set.piecewise, mem_ofPred_eq, hp]
          cases hres : resK p with
          | some _ => rfl
          | none => simp [hres] at hp
      rw [hite]
      exact Measurable.piecewise hset hbranchNone ih_hist
    have hnextRes_eq :
        (fun p : Ω × Θ ↦ ((R.alg p.1).run (o p.2) (k + 1)).2.2) =
          Set.piecewise {p | (resK p).isNone}
            (fun p ↦ Sum.elim some (fun _ ↦ none) (R.step p.1 (nextHist p))) resK := by
      funext p
      by_cases hp : (resK p).isNone
      · simp only [Set.piecewise, mem_ofPred_eq, hp, ite_true]
        dsimp only [resK] at hp
        rw [AdaptiveQueryAlg.run]
        rcases hrun : ((R.alg p.1).run (o p.2) k) with ⟨h, r, res⟩
        rw [hrun] at hp
        cases res with
        | some _ => simp at hp
        | none =>
          have hnext : nextHist p =
              match R.step p.1 h with
              | .inl _ => h
              | .inr batch => FinSeq.append h (batch.map fun q ↦ (q, o p.2 q)) := by
            simp only [nextHist, resK, histK, sK, hrun]
          rw [hnext]
          dsimp only [alg]
          cases hst : R.step p.1 h with
          | inl out => simp [hst]
          | inr batch =>
            dsimp only
            cases R.step p.1 (FinSeq.append h (batch.map fun q ↦ (q, o p.2 q))) <;> rfl
      · simp only [Set.piecewise, mem_ofPred_eq, hp]
        dsimp only [resK] at hp ⊢
        rw [AdaptiveQueryAlg.run]
        rcases hrun : ((R.alg p.1).run (o p.2) k) with ⟨h, r, res⟩
        rw [hrun] at hp
        cases res with
        | some _ => rfl
        | none => simp at hp
    refine ⟨hnextHist_eq ▸ hnextHist_meas, ?_⟩
    rw [hnextRes_eq]
    exact Measurable.piecewise hset (hsum_opt.comp (hstep_meas hnextHist_meas)) ih_res

end RandomizedQueryAlg

/-- Embed a deterministic `AdaptiveQueryAlg` as a `RandomizedQueryAlg` over `Unit`. -/
noncomputable def AdaptiveQueryAlg.toRandomized {Q Ans Out : Type*}
    (alg : AdaptiveQueryAlg Q Ans Out) : RandomizedQueryAlg Unit Q Ans Out where
  prob := Measure.dirac ()
  isProbabilityMeasure := Measure.dirac.isProbabilityMeasure
  step := fun _ ↦ alg.step

@[simp]
theorem AdaptiveQueryAlg.toRandomized_prob {Q Ans Out : Type*} (alg : AdaptiveQueryAlg Q Ans Out) :
    alg.toRandomized.prob = Measure.dirac () := by rfl

@[simp]
theorem AdaptiveQueryAlg.toRandomized_step {Q Ans Out : Type*} (alg : AdaptiveQueryAlg Q Ans Out)
    (u : Unit) : alg.toRandomized.step u = alg.step := by rfl

@[simp]
theorem AdaptiveQueryAlg.toRandomized_alg {Q Ans Out : Type*} (alg : AdaptiveQueryAlg Q Ans Out)
    (u : Unit) : alg.toRandomized.alg u = alg := by
  ext; rfl

end AdaptiveAlgorithms

end Papers.arxiv_2608_07352
