module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsu Kokuvi Angélo Passah, Rodrigo C. de
   Lamare, Arsenia Chorti, "Channel Chart Location Privacy Based on Geo-Indistinguishability",
   arXiv:2606.03571 (v1), https://arxiv.org/abs/2606.03571v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.DensityFiltering
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neighborhood Rank Metrics: Trustworthiness, Continuity, and k-NN Cluster Energy

Formalization of the neighborhood-preservation utility metrics from Section V.A of Passah, de
Lamare, and Chorti (`arXiv:2606.03571v1`), together with a canonical bridge to
`ProbabilityTheory.IsKNearestNeighborSet` and `ProbabilityTheory.knnClusterEnergy`, proved under
standard Lean axioms:

1. **Neighbor Ranks and $K$-Nearest Neighbors**: rank normalization `rankNormalization`, tie-broken
   neighbor ranks `neighborRank`, and $K$-nearest neighbor sets `kNearestNeighbors`, with
   positivity of the normalization factor (`rankNormalization_pos`), injectivity and range bounds
   (`neighborRank_injOn`, `neighborRank_mem_Icc`, `neighborRank_pointCloud_injOn`,
   `neighborRank_pointCloud_mem_Icc`), strict distance-rank specialization
   (`neighborRank_eq_card_lt_of_injOn`), and cardinality guarantees (`kNearestNeighbors_card`,
   `kNearestNeighbors_pointCloud_card`).
2. **Trustworthiness and Continuity**: `trustworthiness` and `continuity`, the extremal rank-excess
   bound (`sum_max_rank_sub_le`), unit-interval bounds (`trustworthiness_mem_Icc`,
   `continuity_mem_Icc`, `trustworthiness_pointCloud_mem_Icc`, `continuity_pointCloud_mem_Icc`),
   and unit value under neighborhood preservation (`trustworthiness_eq_one_of_preserved`,
   `continuity_eq_one_of_preserved`).
3. **Canonical `PaperLib` $k$-NN Bridge**: rank-order distance monotonicity
   (`dist_le_of_neighborRank_le`), canonical `ProbabilityTheory.IsKNearestNeighborSet` equivalence
   on injective point clouds (`isKNearestNeighborSet_image_kNearestNeighbors`), and equality with
   `ProbabilityTheory.knnClusterEnergy` (`sum_dist_sq_kNearestNeighbors_eq_knnClusterEnergy`).

## Main declarations

- `Papers.arxiv_2606_03571.rankNormalization`,
  `Papers.arxiv_2606_03571.rankNormalization_pos`
- `Papers.arxiv_2606_03571.neighborRank`, `Papers.arxiv_2606_03571.kNearestNeighbors`
- `Papers.arxiv_2606_03571.neighborRank_injOn`, `Papers.arxiv_2606_03571.neighborRank_mem_Icc`,
  `Papers.arxiv_2606_03571.kNearestNeighbors_card`
- `Papers.arxiv_2606_03571.sum_max_rank_sub_le`
- `Papers.arxiv_2606_03571.trustworthiness`,
  `Papers.arxiv_2606_03571.trustworthiness_mem_Icc`,
  `Papers.arxiv_2606_03571.trustworthiness_eq_one_of_preserved`
- `Papers.arxiv_2606_03571.continuity`, `Papers.arxiv_2606_03571.continuity_mem_Icc`,
  `Papers.arxiv_2606_03571.continuity_eq_one_of_preserved`
- `Papers.arxiv_2606_03571.dist_le_of_neighborRank_le`,
  `Papers.arxiv_2606_03571.isKNearestNeighborSet_image_kNearestNeighbors`,
  `Papers.arxiv_2606_03571.sum_dist_sq_kNearestNeighbors_eq_knnClusterEnergy`

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.03571v1`):

- Section V.A, Eq. (30): `trustworthiness` and `rankNormalization`.
- Section V.A, Eq. (31): `continuity`.
- Section IV.B.2 (`kNearestNeighbors` bridge to `ProbabilityTheory.IsKNearestNeighborSet` and
  `ProbabilityTheory.knnClusterEnergy`).

## Formalization Notes

None. Standard tacit domain hypotheses ($0 < K$ and $2K < U$ for positivity of the rank
normalization $B = K(2U - 3K - 1)/2$, and injectivity of point-cloud maps when passing to finite
metric point sets) are stated explicitly in the theorem signatures.
-/

public section

namespace Papers.arxiv_2606_03571

/-! ### Trustworthiness and Continuity -/

/-- Rank normalization constant $B = K(2U - 3K - 1)/2$ for trustworthiness and continuity on $U$
points with neighborhood size $K$. -/
noncomputable def rankNormalization (U K : ℕ) : ℝ :=
  (K : ℝ) * (2 * (U : ℝ) - 3 * (K : ℝ) - 1) / 2

theorem rankNormalization_def (U K : ℕ) :
    rankNormalization U K = (K : ℝ) * (2 * (U : ℝ) - 3 * (K : ℝ) - 1) / 2 := by
  rfl

@[simp, grind =]
theorem rankNormalization_apply (U K : ℕ) :
    rankNormalization U K = (K : ℝ) * (2 * (U : ℝ) - 3 * (K : ℝ) - 1) / 2 := by
  rfl

private def tieBreakLt {α : Type*} (d : α → α → ℝ) (i u v : α) : Prop :=
  d i u < d i v ∨ (d i u = d i v ∧ WellOrderingRel u v)

private theorem tieBreakLt_irrefl {α : Type*} (d : α → α → ℝ) (i u : α) :
    ¬ tieBreakLt d i u u := by
  rintro (hlt | ⟨_, hwo⟩)
  · exact lt_irrefl _ hlt
  · exact irrefl u hwo

private theorem tieBreakLt_trans {α : Type*} (d : α → α → ℝ) (i u v w : α)
    (huv : tieBreakLt d i u v) (hvw : tieBreakLt d i v w) :
    tieBreakLt d i u w := by
  rcases huv with huv | ⟨heq1, hwo1⟩ <;> rcases hvw with hvw | ⟨heq2, hwo2⟩
  · exact Or.inl (lt_trans huv hvw)
  · exact Or.inl (heq2 ▸ huv)
  · exact Or.inl (heq1 ▸ hvw)
  · exact Or.inr ⟨heq1.trans heq2, Trans.trans hwo1 hwo2⟩

private theorem tieBreakLt_trichotomous {α : Type*} (d : α → α → ℝ) (i u v : α) :
    tieBreakLt d i u v ∨ u = v ∨ tieBreakLt d i v u := by
  rcases lt_trichotomy (d i u) (d i v) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases trichotomous (r := WellOrderingRel) u v with hwo | rfl | hwo
    · exact Or.inl (Or.inr ⟨heq, hwo⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hwo⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Classical decidability instance for `WellOrderingRel` used in neighbor-rank tie-breaking. -/
noncomputable scoped instance instDecidableRelWellOrderingRel {α : Type*} :
    DecidableRel (WellOrderingRel : α → α → Prop) :=
  Classical.decRel WellOrderingRel

/-- Rank of point $u$ with respect to reference point $i$ under distance function $d$, ordered
by distance $d(i, \cdot)$ with deterministic tie-breaking via `WellOrderingRel`. -/
noncomputable def neighborRank {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i u : α) : ℕ :=
  ((Finset.univ.erase i).filter
    (fun v ↦ d i v < d i u ∨ (d i v = d i u ∧ WellOrderingRel v u))).card + 1

theorem neighborRank_def {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i u : α) :
    neighborRank d i u =
      ((Finset.univ.erase i).filter
        (fun v ↦ d i v < d i u ∨ (d i v = d i u ∧ WellOrderingRel v u))).card + 1 := by
  rfl

@[simp, grind =]
theorem neighborRank_apply {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i u : α) :
    neighborRank d i u =
      ((Finset.univ.erase i).filter
        (fun v ↦ d i v < d i u ∨ (d i v = d i u ∧ WellOrderingRel v u))).card + 1 := by
  rfl

/-- Set of $K$ nearest neighbors of reference point $i$ (excluding $i$) under distance $d$. -/
noncomputable def kNearestNeighbors {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i : α) (K : ℕ) : Finset α :=
  (Finset.univ.erase i).filter (fun u ↦ neighborRank d i u ≤ K)

theorem kNearestNeighbors_def {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i : α) (K : ℕ) :
    kNearestNeighbors d i K = (Finset.univ.erase i).filter (fun u ↦ neighborRank d i u ≤ K) := by
  rfl

@[simp, grind =]
theorem kNearestNeighbors_apply {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i : α) (K : ℕ) :
    kNearestNeighbors d i K = (Finset.univ.erase i).filter (fun u ↦ neighborRank d i u ≤ K) := by
  rfl

/-- Membership characterization for `kNearestNeighbors`: $u$ belongs to the $K$ nearest neighbors
of $i$ if and only if $u \ne i$ and `neighborRank d i u ≤ K`. -/
theorem mem_kNearestNeighbors {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i u : α) (K : ℕ) :
    u ∈ kNearestNeighbors d i K ↔ u ≠ i ∧ neighborRank d i u ≤ K := by
  simp only [kNearestNeighbors_def, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]

theorem kNearestNeighbors_subset {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i : α) (K : ℕ) :
    kNearestNeighbors d i K ⊆ Finset.univ.erase i :=
  Finset.filter_subset _ _

private theorem neighborRank_lt_of_tieBreakLt {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i : α) {u v : α} (hu : u ∈ Finset.univ.erase i)
    (huv : tieBreakLt d i u v) :
    neighborRank d i u < neighborRank d i v := by
  rw [neighborRank_def, neighborRank_def]
  refine Nat.succ_lt_succ (Finset.card_lt_card ?_)
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩, ?_⟩
    rw [Finset.mem_filter, not_and]
    intro _
    exact tieBreakLt_irrefl d i u
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, tieBreakLt_trans d i w u v hw.2 huv⟩

/-- `neighborRank d i` is injective on `Finset.univ.erase i`. -/
theorem neighborRank_injOn {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i : α) :
    Set.InjOn (neighborRank d i) (Finset.univ.erase i : Set α) := by
  intro u hu v hv heq
  rcases tieBreakLt_trichotomous d i u v with huv | rfl | hvu
  · exact absurd heq (ne_of_lt (neighborRank_lt_of_tieBreakLt d i hu huv))
  · rfl
  · exact absurd heq.symm (ne_of_lt (neighborRank_lt_of_tieBreakLt d i hv hvu))

/-- Every point $u \ne i$ has `neighborRank d i u` in `Finset.Icc 1 (Fintype.card α - 1)`. -/
theorem neighborRank_mem_Icc {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) {i u : α} (hu : u ∈ Finset.univ.erase i) :
    neighborRank d i u ∈ Finset.Icc 1 (Fintype.card α - 1) := by
  rw [Finset.mem_Icc, neighborRank_def]
  refine ⟨Nat.le_add_left 1 _, ?_⟩
  have hlt : ((Finset.univ.erase i).filter
      (fun v ↦ d i v < d i u ∨ (d i v = d i u ∧ WellOrderingRel v u))).card <
      (Finset.univ.erase i).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ?_)
    refine ⟨u, hu, ?_⟩
    rw [Finset.mem_filter, not_and]
    intro _
    exact tieBreakLt_irrefl d i u
  have hcard : (Finset.univ.erase i).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  omega

private theorem neighborRank_image_eq_Icc {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i : α) :
    (Finset.univ.erase i).image (neighborRank d i) = Finset.Icc 1 (Fintype.card α - 1) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨u, hu, rfl⟩
    exact neighborRank_mem_Icc d hu
  · rw [Finset.card_image_of_injOn (neighborRank_injOn d i),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.card_Icc]
    omega

/-- When $K \le |\alpha| - 1$, `kNearestNeighbors d i K` has cardinality $K$. -/
theorem kNearestNeighbors_card {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (i : α) {K : ℕ} (hK : K ≤ Fintype.card α - 1) :
    (kNearestNeighbors d i K).card = K := by
  have hinj : Set.InjOn (neighborRank d i) (kNearestNeighbors d i K : Set α) :=
    (neighborRank_injOn d i).mono (by exact_mod_cast kNearestNeighbors_subset d i K)
  rw [← Finset.card_image_of_injOn hinj]
  have himg : (kNearestNeighbors d i K).image (neighborRank d i) = Finset.Icc 1 K := by
    ext k
    rw [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [kNearestNeighbors_def, Finset.mem_filter] at hu
      exact ⟨(Finset.mem_Icc.mp (neighborRank_mem_Icc d hu.1)).1, hu.2⟩
    · rintro ⟨hk1, hkK⟩
      have hkIcc : k ∈ Finset.Icc 1 (Fintype.card α - 1) :=
        Finset.mem_Icc.mpr ⟨hk1, le_trans hkK hK⟩
      rw [← neighborRank_image_eq_Icc d i, Finset.mem_image] at hkIcc
      rcases hkIcc with ⟨u, hu, rfl⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hkK⟩, rfl⟩
  rw [himg, Nat.card_Icc]
  omega

/-- When $d(i, \cdot)$ is injective on `Finset.univ.erase i`, `neighborRank d i u` agrees with the
strict distance rank without tie-breaking. -/
theorem neighborRank_eq_card_lt_of_injOn {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) {i u : α} (hd : Set.InjOn (d i) (Finset.univ.erase i : Set α))
    (hu : u ∈ Finset.univ.erase i) :
    neighborRank d i u = ((Finset.univ.erase i).filter (fun v ↦ d i v < d i u)).card + 1 := by
  rw [neighborRank_def]
  congr 2
  refine Finset.filter_congr fun v hv ↦ ?_
  constructor
  · rintro (hlt | ⟨heq, hwo⟩)
    · exact hlt
    · have hvu : v = u := hd hv hu heq
      exact absurd (hvu ▸ hwo) (irrefl u)
  · exact Or.inl

/-- On any point cloud `z : Fin U → E`, `neighborRank` is injective on `Finset.univ.erase i`. -/
theorem neighborRank_pointCloud_injOn {E : Type*} [PseudoMetricSpace E] {U : ℕ}
    (z : Fin U → E) (i : Fin U) :
    Set.InjOn (neighborRank (fun a b ↦ dist (z a) (z b)) i)
      (Finset.univ.erase i : Set (Fin U)) :=
  neighborRank_injOn (fun a b ↦ dist (z a) (z b)) i

/-- On any point cloud `z : Fin U → E`, `neighborRank` maps `Finset.univ.erase i` into
`Finset.Icc 1 (U - 1)`. -/
theorem neighborRank_pointCloud_mem_Icc {E : Type*} [PseudoMetricSpace E] {U : ℕ}
    (z : Fin U → E) {i u : Fin U} (hu : u ∈ Finset.univ.erase i) :
    neighborRank (fun a b ↦ dist (z a) (z b)) i u ∈ Finset.Icc 1 (U - 1) := by
  have h := neighborRank_mem_Icc (fun a b ↦ dist (z a) (z b)) hu
  rwa [Fintype.card_fin] at h

/-- On any point cloud `z : Fin U → E`, `kNearestNeighbors` has cardinality $K$ for
$K \le U - 1$. -/
theorem kNearestNeighbors_pointCloud_card {E : Type*} [PseudoMetricSpace E] {U : ℕ}
    (z : Fin U → E) (i : Fin U) {K : ℕ} (hK : K ≤ U - 1) :
    (kNearestNeighbors (fun a b ↦ dist (z a) (z b)) i K).card = K := by
  refine kNearestNeighbors_card (fun a b ↦ dist (z a) (z b)) i ?_
  rwa [Fintype.card_fin]

/-- Trustworthiness of a $U$-point perturbation with neighborhood size $K$, original ranks
`rankOrig`, and perturbed $K$-nearest neighbor sets `nbrPert`. -/
noncomputable def trustworthiness (U K : ℕ) (rankOrig : Fin U → Fin U → ℕ)
    (nbrPert : Fin U → Finset (Fin U)) : ℝ :=
  1 - (1 / (rankNormalization U K * (U : ℝ))) *
    ∑ i : Fin U, ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0

theorem trustworthiness_def (U K : ℕ) (rankOrig : Fin U → Fin U → ℕ)
    (nbrPert : Fin U → Finset (Fin U)) :
    trustworthiness U K rankOrig nbrPert =
      1 - (1 / (rankNormalization U K * (U : ℝ))) *
        ∑ i : Fin U, ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0 := by
  rfl

@[simp, grind =]
theorem trustworthiness_apply (U K : ℕ) (rankOrig : Fin U → Fin U → ℕ)
    (nbrPert : Fin U → Finset (Fin U)) :
    trustworthiness U K rankOrig nbrPert =
      1 - (1 / (rankNormalization U K * (U : ℝ))) *
        ∑ i : Fin U, ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0 := by
  rfl

/-- Continuity of a $U$-point perturbation with neighborhood size $K$, perturbed ranks `rankPert`,
and original $K$-nearest neighbor sets `nbrOrig`. -/
noncomputable def continuity (U K : ℕ) (rankPert : Fin U → Fin U → ℕ)
    (nbrOrig : Fin U → Finset (Fin U)) : ℝ :=
  trustworthiness U K rankPert nbrOrig

theorem continuity_def (U K : ℕ) (rankPert : Fin U → Fin U → ℕ)
    (nbrOrig : Fin U → Finset (Fin U)) :
    continuity U K rankPert nbrOrig = trustworthiness U K rankPert nbrOrig := by
  rfl

@[simp, grind =]
theorem continuity_apply (U K : ℕ) (rankPert : Fin U → Fin U → ℕ)
    (nbrOrig : Fin U → Finset (Fin U)) :
    continuity U K rankPert nbrOrig = trustworthiness U K rankPert nbrOrig := by
  rfl

/-- Positivity of the rank normalization $B = K(2U - 3K - 1)/2$ when $0 < K$ and $2K < U$. -/
theorem rankNormalization_pos {U K : ℕ} (hK : 0 < K) (hKU : 2 * K < U) :
    0 < rankNormalization U K := by
  rw [rankNormalization_def]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKU_real : 2 * (K : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast hKU
  have hlin : 0 < 2 * (U : ℝ) - 3 * (K : ℝ) - 1 := by linarith
  positivity

private theorem sum_range_nat_cast_real (K : ℕ) :
    ∑ j ∈ Finset.range K, (j : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_max_sub_Ico_top {U K : ℕ} (hKU : 2 * K < U) :
    ∑ y ∈ Finset.Ico (U - K) U, max ((y : ℝ) - (K : ℝ)) 0 = rankNormalization U K := by
  have hKU_le : K ≤ U := by omega
  rw [Finset.sum_Ico_eq_sum_range]
  have hsub : U - (U - K) = K := by omega
  rw [hsub]
  have hterm : ∀ j ∈ Finset.range K,
      max (((U - K + j : ℕ) : ℝ) - (K : ℝ)) 0 = (U : ℝ) - 2 * (K : ℝ) + (j : ℝ) := by
    intro j hj
    have hK_le_y : K ≤ U - K + j := by omega
    have hK_le_real : (K : ℝ) ≤ ((U - K + j : ℕ) : ℝ) := by exact_mod_cast hK_le_y
    rw [max_eq_left (sub_nonneg.mpr hK_le_real)]
    have hcast : ((U - K + j : ℕ) : ℝ) = (U : ℝ) - (K : ℝ) + (j : ℝ) := by
      have h1 : ((U - K + j : ℕ) : ℝ) = ((U - K : ℕ) : ℝ) + (j : ℝ) := by push_cast; rfl
      rw [h1, Nat.cast_sub hKU_le]
    rw [hcast]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_nat_cast_real, rankNormalization_def]
  ring

private theorem sum_max_sub_subset_le {U K : ℕ} (hK : 0 < K) (hKU : 2 * K < U) {t : Finset ℕ}
    (ht_sub : t ⊆ Finset.Icc 1 (U - 1)) (ht_card : t.card = K) :
    ∑ x ∈ t, max ((x : ℝ) - (K : ℝ)) 0 ≤ rankNormalization U K := by
  have hK_le : K ≤ U := by linarith
  let top : Finset ℕ := Finset.Ico (U - K) U
  have htop_card : top.card = K := by
    rw [Nat.card_Ico]
    omega
  have hcard_sdiff : (t \ top).card = (top \ t).card := by
    have h1 := Finset.card_sdiff_add_card_inter t top
    have h2 := Finset.card_sdiff_add_card_inter top t
    rw [Finset.inter_comm] at h2
    omega
  let thresh : ℝ := max (((U - K : ℕ) : ℝ) - (K : ℝ)) 0
  have hleft : ∑ x ∈ t \ top, max ((x : ℝ) - (K : ℝ)) 0 ≤ (t \ top).card * thresh := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_Ico, not_and] at hx
    have hx_mem : x ∈ Finset.Icc 1 (U - 1) := ht_sub hx.1
    rw [Finset.mem_Icc] at hx_mem
    have hx_le : x ≤ U - K := by omega
    have hx_real : (x : ℝ) ≤ ((U - K : ℕ) : ℝ) := by exact_mod_cast hx_le
    exact max_le_max (sub_le_sub_right hx_real _) le_rfl
  have hright : (top \ t).card * thresh ≤ ∑ y ∈ top \ t, max ((y : ℝ) - (K : ℝ)) 0 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_Ico] at hy
    have hy_real : ((U - K : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy.1.1
    exact max_le_max (sub_le_sub_right hy_real _) le_rfl
  have hsdiff_le :
      ∑ x ∈ t \ top, max ((x : ℝ) - (K : ℝ)) 0 ≤ ∑ y ∈ top \ t, max ((y : ℝ) - (K : ℝ)) 0 := by
    calc ∑ x ∈ t \ top, max ((x : ℝ) - (K : ℝ)) 0
        ≤ (t \ top).card * thresh := hleft
      _ = (top \ t).card * thresh := by rw [hcard_sdiff]
      _ ≤ ∑ y ∈ top \ t, max ((y : ℝ) - (K : ℝ)) 0 := hright
  have ht_split :
      ∑ x ∈ t \ top, max ((x : ℝ) - (K : ℝ)) 0 + ∑ x ∈ t ∩ top, max ((x : ℝ) - (K : ℝ)) 0 =
        ∑ x ∈ t, max ((x : ℝ) - (K : ℝ)) 0 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter t top), Finset.sdiff_union_inter]
  have htop_split :
      ∑ y ∈ top \ t, max ((y : ℝ) - (K : ℝ)) 0 + ∑ y ∈ top ∩ t, max ((y : ℝ) - (K : ℝ)) 0 =
        ∑ y ∈ top, max ((y : ℝ) - (K : ℝ)) 0 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter top t), Finset.sdiff_union_inter]
  rw [Finset.inter_comm top t] at htop_split
  rw [← sum_max_sub_Ico_top hKU]
  change ∑ x ∈ t, _ ≤ ∑ y ∈ top, _
  linarith

/-- Extremal rank-excess bound for a $K$-element subset $s \subseteq \mathrm{univ.erase}\ i$:
$\sum_{u \in s} \max(r(u) - K, 0) \le B$. -/
theorem sum_max_rank_sub_le {U K : ℕ} (hK : 0 < K) (hKU : 2 * K < U) (i : Fin U)
    {s : Finset (Fin U)} (hs_sub : s ⊆ Finset.univ.erase i) (hs_card : s.card = K)
    {r : Fin U → ℕ} (hr_inj : Set.InjOn r (Finset.univ.erase i : Set (Fin U)))
    (hr_range : ∀ u ∈ Finset.univ.erase i, 1 ≤ r u ∧ r u ≤ U - 1) :
    ∑ u ∈ s, max ((r u : ℝ) - (K : ℝ)) 0 ≤ rankNormalization U K := by
  have hs_inj : Set.InjOn r (s : Set (Fin U)) := hr_inj.mono (by exact_mod_cast hs_sub)
  have himg :
      ∑ x ∈ s.image r, max ((x : ℝ) - (K : ℝ)) 0 =
        ∑ u ∈ s, max ((r u : ℝ) - (K : ℝ)) 0 :=
    Finset.sum_image hs_inj
  rw [← himg]
  refine sum_max_sub_subset_le hK hKU ?_ ?_
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨u, hu, rfl⟩
    exact Finset.mem_Icc.mpr (hr_range u (hs_sub hu))
  · rw [Finset.card_image_of_injOn hs_inj, hs_card]

/-- Trustworthiness lies in $[0, 1]$ whenever $0 < K$, $2K < U$, and each neighborhood set and
rank map satisfy the standard $K$-nearest neighbor and rank-range conditions. -/
theorem trustworthiness_mem_Icc {U K : ℕ} (hK : 0 < K) (hKU : 2 * K < U)
    {rankOrig : Fin U → Fin U → ℕ} {nbrPert : Fin U → Finset (Fin U)}
    (hnbr : ∀ i : Fin U, nbrPert i ⊆ Finset.univ.erase i)
    (hcard : ∀ i : Fin U, (nbrPert i).card = K)
    (hinj : ∀ i : Fin U, Set.InjOn (rankOrig i) (Finset.univ.erase i : Set (Fin U)))
    (hrange : ∀ i : Fin U, ∀ u ∈ Finset.univ.erase i, 1 ≤ rankOrig i u ∧ rankOrig i u ≤ U - 1) :
    0 ≤ trustworthiness U K rankOrig nbrPert ∧ trustworthiness U K rankOrig nbrPert ≤ 1 := by
  rw [trustworthiness_def]
  have hB : 0 < rankNormalization U K := rankNormalization_pos hK hKU
  have hU : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hBU : 0 < rankNormalization U K * (U : ℝ) := mul_pos hB hU
  have hsum_nonneg :
      0 ≤ ∑ i : Fin U, ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun u _ ↦ le_max_right _ _
  have hsum_le :
      ∑ i : Fin U, ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0 ≤
        rankNormalization U K * (U : ℝ) := by
    calc ∑ i : Fin U, ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0
        ≤ ∑ _i : Fin U, rankNormalization U K :=
          Finset.sum_le_sum fun i _ ↦
            sum_max_rank_sub_le hK hKU i (hnbr i) (hcard i) (hinj i) (hrange i)
      _ = rankNormalization U K * (U : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  constructor
  · have hdiv_le :
        (1 / (rankNormalization U K * (U : ℝ))) *
          ∑ i : Fin U, ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0 ≤ 1 := by
      calc (1 / (rankNormalization U K * (U : ℝ))) *
            ∑ i : Fin U, ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0
          ≤ (1 / (rankNormalization U K * (U : ℝ))) * (rankNormalization U K * (U : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := one_div_mul_cancel (ne_of_gt hBU)
    linarith
  · have hdiv_nonneg :
        0 ≤ (1 / (rankNormalization U K * (U : ℝ))) *
          ∑ i : Fin U, ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0 :=
      mul_nonneg (by positivity) hsum_nonneg
    linarith

/-- Trustworthiness equals $1$ whenever every perturbed $K$-nearest neighbor already has original
rank at most $K$. -/
theorem trustworthiness_eq_one_of_preserved {U K : ℕ} {rankOrig : Fin U → Fin U → ℕ}
    {nbrPert : Fin U → Finset (Fin U)}
    (hpres : ∀ i : Fin U, ∀ u ∈ nbrPert i, rankOrig i u ≤ K) :
    trustworthiness U K rankOrig nbrPert = 1 := by
  rw [trustworthiness_def]
  have hzero :
      ∑ i : Fin U, ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u hu ↦ ?_
    have hle : (rankOrig i u : ℝ) ≤ (K : ℝ) := by exact_mod_cast hpres i u hu
    exact max_eq_right (sub_nonpos.mpr hle)
  rw [hzero, mul_zero, sub_zero]

/-- Continuity lies in $[0, 1]$ whenever $0 < K$, $2K < U$, and each neighborhood set and rank
map satisfy the standard $K$-nearest neighbor and rank-range conditions. -/
theorem continuity_mem_Icc {U K : ℕ} (hK : 0 < K) (hKU : 2 * K < U)
    {rankPert : Fin U → Fin U → ℕ} {nbrOrig : Fin U → Finset (Fin U)}
    (hnbr : ∀ i : Fin U, nbrOrig i ⊆ Finset.univ.erase i)
    (hcard : ∀ i : Fin U, (nbrOrig i).card = K)
    (hinj : ∀ i : Fin U, Set.InjOn (rankPert i) (Finset.univ.erase i : Set (Fin U)))
    (hrange : ∀ i : Fin U, ∀ u ∈ Finset.univ.erase i, 1 ≤ rankPert i u ∧ rankPert i u ≤ U - 1) :
    0 ≤ continuity U K rankPert nbrOrig ∧ continuity U K rankPert nbrOrig ≤ 1 :=
  trustworthiness_mem_Icc hK hKU hnbr hcard hinj hrange

/-- Continuity equals $1$ whenever every original $K$-nearest neighbor remains within rank $K$
in the perturbed representation. -/
theorem continuity_eq_one_of_preserved {U K : ℕ} {rankPert : Fin U → Fin U → ℕ}
    {nbrOrig : Fin U → Finset (Fin U)}
    (hpres : ∀ i : Fin U, ∀ u ∈ nbrOrig i, rankPert i u ≤ K) :
    continuity U K rankPert nbrOrig = 1 :=
  trustworthiness_eq_one_of_preserved hpres

/-- Point-cloud trustworthiness instantiated with `neighborRank` and `kNearestNeighbors` lies in
$[0, 1]$ whenever $0 < K$ and $2K < U$. -/
theorem trustworthiness_pointCloud_mem_Icc {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {U K : ℕ} (hK : 0 < K) (hKU : 2 * K < U)
    (zOrig : Fin U → E₁) (zPert : Fin U → E₂) :
    let dOrig := fun a b ↦ dist (zOrig a) (zOrig b)
    let dPert := fun a b ↦ dist (zPert a) (zPert b)
    0 ≤ trustworthiness U K (neighborRank dOrig) (fun i ↦ kNearestNeighbors dPert i K) ∧
      trustworthiness U K (neighborRank dOrig) (fun i ↦ kNearestNeighbors dPert i K) ≤ 1 := by
  have hK_le : K ≤ U - 1 := by omega
  exact trustworthiness_mem_Icc hK hKU
    (fun i ↦ kNearestNeighbors_subset _ i K)
    (fun i ↦ kNearestNeighbors_pointCloud_card zPert i hK_le)
    (fun i ↦ neighborRank_pointCloud_injOn zOrig i)
    (fun i u hu ↦ Finset.mem_Icc.mp (neighborRank_pointCloud_mem_Icc zOrig hu))

/-- Point-cloud continuity instantiated with `neighborRank` and `kNearestNeighbors` lies in
$[0, 1]$ whenever $0 < K$ and $2K < U$. -/
theorem continuity_pointCloud_mem_Icc {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {U K : ℕ} (hK : 0 < K) (hKU : 2 * K < U)
    (zOrig : Fin U → E₁) (zPert : Fin U → E₂) :
    let dOrig := fun a b ↦ dist (zOrig a) (zOrig b)
    let dPert := fun a b ↦ dist (zPert a) (zPert b)
    0 ≤ continuity U K (neighborRank dPert) (fun i ↦ kNearestNeighbors dOrig i K) ∧
      continuity U K (neighborRank dPert) (fun i ↦ kNearestNeighbors dOrig i K) ≤ 1 := by
  have hK_le : K ≤ U - 1 := by omega
  exact continuity_mem_Icc hK hKU
    (fun i ↦ kNearestNeighbors_subset _ i K)
    (fun i ↦ kNearestNeighbors_pointCloud_card zOrig i hK_le)
    (fun i ↦ neighborRank_pointCloud_injOn zPert i)
    (fun i u hu ↦ Finset.mem_Icc.mp (neighborRank_pointCloud_mem_Icc zPert hu))

/-- When every original $K$-nearest neighbor in `nbrOrig i` has `rankOrig i u ≤ K`, summing
rank excesses over `nbrPert i` coincides with summing over `nbrPert i \ nbrOrig i`. -/
theorem sum_max_rank_sub_eq_sdiff {U K : ℕ} {rankOrig : Fin U → Fin U → ℕ}
    {nbrOrig nbrPert : Fin U → Finset (Fin U)}
    (horig : ∀ i : Fin U, ∀ u ∈ nbrOrig i, rankOrig i u ≤ K) (i : Fin U) :
    ∑ u ∈ nbrPert i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0 =
      ∑ u ∈ nbrPert i \ nbrOrig i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0 := by
  symm
  refine Finset.sum_subset Finset.sdiff_subset fun u hu hu_not ↦ ?_
  have hu_orig : u ∈ nbrOrig i := by
    by_contra hnot
    exact hu_not (Finset.mem_sdiff.mpr ⟨hu, hnot⟩)
  have hle : (rankOrig i u : ℝ) ≤ (K : ℝ) := by exact_mod_cast horig i u hu_orig
  exact max_eq_right (sub_nonpos.mpr hle)

/-- Equivalence of `trustworthiness` with the set-difference form over `nbrPert i \ nbrOrig i`
whenever original $K$-nearest neighbors satisfy `rankOrig i u ≤ K`. -/
theorem trustworthiness_eq_sdiff {U K : ℕ} {rankOrig : Fin U → Fin U → ℕ}
    {nbrOrig nbrPert : Fin U → Finset (Fin U)}
    (horig : ∀ i : Fin U, ∀ u ∈ nbrOrig i, rankOrig i u ≤ K) :
    trustworthiness U K rankOrig nbrPert =
      1 - (1 / (rankNormalization U K * (U : ℝ))) *
        ∑ i : Fin U, ∑ u ∈ nbrPert i \ nbrOrig i, max ((rankOrig i u : ℝ) - (K : ℝ)) 0 := by
  rw [trustworthiness_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ sum_max_rank_sub_eq_sdiff horig i

/-- Point-cloud specialization of `trustworthiness_eq_sdiff` using `neighborRank` and
`kNearestNeighbors`. -/
theorem trustworthiness_pointCloud_eq_sdiff {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {U K : ℕ} (zOrig : Fin U → E₁) (zPert : Fin U → E₂) :
    let dOrig := fun a b ↦ dist (zOrig a) (zOrig b)
    let dPert := fun a b ↦ dist (zPert a) (zPert b)
    trustworthiness U K (neighborRank dOrig) (fun i ↦ kNearestNeighbors dPert i K) =
      1 - (1 / (rankNormalization U K * (U : ℝ))) *
        ∑ i : Fin U, ∑ u ∈ kNearestNeighbors dPert i K \ kNearestNeighbors dOrig i K,
          max ((neighborRank dOrig i u : ℝ) - (K : ℝ)) 0 :=
  trustworthiness_eq_sdiff fun i u hu ↦ ((mem_kNearestNeighbors _ i u K).mp hu).2

/-! ### Bridge to `ProbabilityTheory.IsKNearestNeighborSet` -/

/-- Monotonicity of distance along `neighborRank`: for any `u` and `v ∈ Finset.univ.erase i`,
if `neighborRank d i u ≤ neighborRank d i v`, then `d i u ≤ d i v`. -/
theorem dist_le_of_neighborRank_le {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) {i u v : α} (hv : v ∈ Finset.univ.erase i)
    (h : neighborRank d i u ≤ neighborRank d i v) : d i u ≤ d i v := by
  by_contra hlt
  push Not at hlt
  have hlt_rank := neighborRank_lt_of_tieBreakLt d i hv (Or.inl hlt)
  exact absurd hlt_rank (not_lt_of_ge h)

/-- For an injective point cloud `z : Fin U → E` in a metric space and `K ≤ U - 1`, the image of
`kNearestNeighbors (fun a b ↦ dist (z a) (z b)) i K` under `z` is a canonical
`ProbabilityTheory.IsKNearestNeighborSet` of `z i` in `Finset.univ.image z`. -/
theorem isKNearestNeighborSet_image_kNearestNeighbors {E : Type*} [MetricSpace E]
    [DecidableEq E] {U : ℕ} {z : Fin U → E} (hz : Function.Injective z) (i : Fin U) {K : ℕ}
    (hK : K ≤ U - 1) :
    ProbabilityTheory.IsKNearestNeighborSet (Finset.univ.image z) (z i) K
      ((kNearestNeighbors (fun a b ↦ dist (z a) (z b)) i K).image z) := by
  rw [ProbabilityTheory.isKNearestNeighborSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨u, hu, rfl⟩
    have hu_er : u ∈ Finset.univ.erase i := kNearestNeighbors_subset _ i K hu
    have hui : u ≠ i := (Finset.mem_erase.mp hu_er).1
    exact Finset.mem_erase.mpr
      ⟨fun hzu ↦ hui (hz hzu), Finset.mem_image_of_mem z (Finset.mem_univ u)⟩
  · rw [Finset.card_image_of_injective _ hz, kNearestNeighbors_pointCloud_card z i hK]
  · intro p hp w hw
    rw [Finset.mem_image] at hp
    rcases hp with ⟨u, hu, rfl⟩
    rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image] at hw
    rcases hw with ⟨⟨hwi, v, _, rfl⟩, hv_not⟩
    have hv_er : v ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨fun hvi ↦ hwi (congrArg z hvi), Finset.mem_univ v⟩
    have hv_not_knn : v ∉ kNearestNeighbors (fun a b ↦ dist (z a) (z b)) i K :=
      fun hv_mem ↦ hv_not (Finset.mem_image_of_mem z hv_mem)
    have hu_rank : neighborRank (fun a b ↦ dist (z a) (z b)) i u ≤ K :=
      ((mem_kNearestNeighbors (fun a b ↦ dist (z a) (z b)) i u K).mp hu).2
    have hv_rank : K < neighborRank (fun a b ↦ dist (z a) (z b)) i v := by
      by_contra hle
      push Not at hle
      exact hv_not_knn ((mem_kNearestNeighbors _ i v K).mpr
        ⟨(Finset.mem_erase.mp hv_er).1, hle⟩)
    exact dist_le_of_neighborRank_le (fun a b ↦ dist (z a) (z b)) hv_er
      (le_trans hu_rank hv_rank.le)

/-- For an injective point cloud `z : Fin U → E` and `K ≤ U - 1`, the sum of squared distances over
`kNearestNeighbors (fun a b ↦ dist (z a) (z b)) i K` equals the canonical
`ProbabilityTheory.knnClusterEnergy (Finset.univ.image z) K (z i)`. -/
theorem sum_dist_sq_kNearestNeighbors_eq_knnClusterEnergy {E : Type*} [MetricSpace E]
    [DecidableEq E] {U : ℕ} {z : Fin U → E} (hz : Function.Injective z) (i : Fin U) {K : ℕ}
    (hK : K ≤ U - 1) :
    ∑ u ∈ kNearestNeighbors (fun a b ↦ dist (z a) (z b)) i K, dist (z i) (z u) ^ 2 =
      ProbabilityTheory.knnClusterEnergy (Finset.univ.image z) K (z i) := by
  have hknn := isKNearestNeighborSet_image_kNearestNeighbors hz i hK
  have hsum := hknn.sum_dist_sq_eq
  rw [Finset.sum_image (fun a _ b _ hab ↦ hz hab)] at hsum
  exact hsum

end Papers.arxiv_2606_03571
