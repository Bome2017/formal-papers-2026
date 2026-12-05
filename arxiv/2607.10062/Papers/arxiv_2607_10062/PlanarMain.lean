module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.Tiling
public import Papers.arxiv_2607_10062.PlanarSpanner
public import Papers.arxiv_2607_10062.PlanarStretch
public import Papers.arxiv_2607_10062.PlanarSparsity
public import Papers.arxiv_2607_10062.PlanarSparsityType2

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Augmented Nonatree Size Bound and Main Planar Bichromatic `(3 + ε)`-Spanner Theorems

This module completes the planar bichromatic `(3 + ε)`-spanner analysis from "Bichromatic
Geometric Spanners" (`arXiv:2607.10062v2`, Sections 1, 2.4, and 2.5):

* **Augmented nonatree (`ssec:runtime`)**: `descendantsAtDepth2D`,
  `card_descendantsAtDepth2D_le`, `augmentedNonatree2D`, `card_augmentedNonatree2D_le`,
  `mem_augmentedNonatree2D_of_type2`, `activeType2Nodes2D`,
  `activeType2Nodes2D_subset_tileNodes2D`, `mem_activeType2Nodes2D_of_pair`,
  `mem_augmentedNonatree2D_of_activeType2Pair`, `mem_augmentedNonatree2D_of_type2PairEdges`,
  `card_activeType2Nodes2D_le`, `card_augmentedNonatree2D_activeType2_le`, and
  `literal_runtime_depth_counterexample` (a 5-point planar configuration where an active Type-2
  node has depth `10 > 5` below the nearest anchor).
* **Main planar theorems (`thm:main`)**: `card_bichromaticSpanner_edges_le`,
  `exists_planar_bichromatic_three_add_eps_spanner` (`O(√(1/ε) · n)` edges for `0 < ε < 1`), and
  `exists_planar_bichromatic_three_add_eps_spanner_all` (`O(max 1 (√(1/ε)) · n)` edges for all
  `ε > 0`).

## Main declarations

* `Papers.arxiv_2607_10062.descendantsAtDepth2D`,
  `Papers.arxiv_2607_10062.card_descendantsAtDepth2D_le`
* `Papers.arxiv_2607_10062.augmentedNonatree2D`,
  `Papers.arxiv_2607_10062.card_augmentedNonatree2D_le`,
  `Papers.arxiv_2607_10062.mem_augmentedNonatree2D_of_type2`,
  `Papers.arxiv_2607_10062.activeType2Nodes2D`,
  `Papers.arxiv_2607_10062.mem_augmentedNonatree2D_of_type2PairEdges`,
  `Papers.arxiv_2607_10062.card_activeType2Nodes2D_le`,
  `Papers.arxiv_2607_10062.card_augmentedNonatree2D_activeType2_le`
* `Papers.arxiv_2607_10062.literal_runtime_depth_counterexample`
* `Papers.arxiv_2607_10062.card_bichromaticSpanner_edges_le`,
  `Papers.arxiv_2607_10062.exists_planar_bichromatic_three_add_eps_spanner`,
  `Papers.arxiv_2607_10062.exists_planar_bichromatic_three_add_eps_spanner_all`

## Source correspondence

* Section 2.5 (`ssec:runtime`): `augmentedNonatree2D`, `activeType2Nodes2D`,
  `mem_augmentedNonatree2D_of_type2PairEdges`, `card_activeType2Nodes2D_le`,
  `card_augmentedNonatree2D_activeType2_le`, `literal_runtime_depth_counterexample`.
* Section 1 & Section 2.4 (`thm:main`): `card_bichromaticSpanner_edges_le`,
  `exists_planar_bichromatic_three_add_eps_spanner`,
  `exists_planar_bichromatic_three_add_eps_spanner_all`.
-/

public section

namespace Papers.arxiv_2607_10062

/-! ### Section 2.5 (`ssec:runtime`): Augmented nonatree size bound & depth erratum -/

section RuntimeAugmentedNonatree

/-- Descendants of `v` in `T` at exact depth `m`. -/
def descendantsAtDepth2D (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (v : ℤ × (ℤ × ℤ)) : ℕ → Finset (ℤ × (ℤ × ℤ))
  | 0 => {v}
  | m + 1 => (descendantsAtDepth2D T shift qTop v m).biUnion (childrenOf2D T shift qTop)

@[simp]
theorem descendantsAtDepth2D_zero (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (v : ℤ × (ℤ × ℤ)) :
    descendantsAtDepth2D T shift qTop v 0 = {v} := by
  simp [descendantsAtDepth2D]

@[simp]
theorem descendantsAtDepth2D_succ (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (v : ℤ × (ℤ × ℤ)) (m : ℕ) :
    descendantsAtDepth2D T shift qTop v (m + 1) =
      (descendantsAtDepth2D T shift qTop v m).biUnion (childrenOf2D T shift qTop) := by
  simp [descendantsAtDepth2D]

/-- At most `9 ^ m` descendants of a nonatree node `v` lie at depth `m`. -/
theorem card_descendantsAtDepth2D_le (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (v : ℤ × (ℤ × ℤ)) (m : ℕ) :
    (descendantsAtDepth2D T shift qTop v m).card ≤ 9 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descendantsAtDepth2D_succ]
    calc ((descendantsAtDepth2D T shift qTop v m).biUnion (childrenOf2D T shift qTop)).card
        ≤ ∑ w ∈ descendantsAtDepth2D T shift qTop v m, (childrenOf2D T shift qTop w).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ descendantsAtDepth2D T shift qTop v m, 9 :=
          Finset.sum_le_sum fun w _ ↦ card_childrenOf2D_le T shift qTop w
      _ = (descendantsAtDepth2D T shift qTop v m).card * 9 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 9 ^ m * 9 := Nat.mul_le_mul_right 9 ih
      _ = 9 ^ (m + 1) := by ring

/-- Augmented nonatree `R*_σ` (`ssec:runtime`): compressed-nonatree anchors, their depth-`≤ 4`
descendants in `T`, and the active Type-2 tile nodes `activeNodes ⊆ T`. -/
def augmentedNonatree2D (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (activeNodes : Finset (ℤ × (ℤ × ℤ))) : Finset (ℤ × (ℤ × ℤ)) :=
  ((anchors2D T shift qTop).biUnion fun v ↦
    (Finset.range 5).biUnion fun m ↦ descendantsAtDepth2D T shift qTop v m) ∪ activeNodes

theorem augmentedNonatree2D_def (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (activeNodes : Finset (ℤ × (ℤ × ℤ))) :
    augmentedNonatree2D T shift qTop activeNodes =
      ((anchors2D T shift qTop).biUnion fun v ↦
        (Finset.range 5).biUnion fun m ↦ descendantsAtDepth2D T shift qTop v m) ∪ activeNodes := by
  dsimp [augmentedNonatree2D]

/-- `O(n)` node count bound for `augmentedNonatree2D` (`ssec:runtime`). -/
theorem card_augmentedNonatree2D_le (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (activeNodes : Finset (ℤ × (ℤ × ℤ))) :
    (augmentedNonatree2D T shift qTop activeNodes).card ≤
      7381 * (anchors2D T shift qTop).card + activeNodes.card := by
  rw [augmentedNonatree2D_def]
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine Finset.card_biUnion_le.trans ?_
  have hper : ∀ v ∈ anchors2D T shift qTop,
      ((Finset.range 5).biUnion fun m ↦ descendantsAtDepth2D T shift qTop v m).card ≤ 7381 := by
    intro v _
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ m ∈ Finset.range 5, (descendantsAtDepth2D T shift qTop v m).card
        ≤ ∑ m ∈ Finset.range 5, 9 ^ m :=
          Finset.sum_le_sum fun m _ ↦ card_descendantsAtDepth2D_le T shift qTop v m
      _ = 7381 := by decide
  calc ∑ v ∈ anchors2D T shift qTop,
        ((Finset.range 5).biUnion fun m ↦ descendantsAtDepth2D T shift qTop v m).card
      ≤ ∑ _ ∈ anchors2D T shift qTop, 7381 := Finset.sum_le_sum hper
    _ = 7381 * (anchors2D T shift qTop).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Every active Type-2 node is retained in `augmentedNonatree2D`. -/
theorem mem_augmentedNonatree2D_of_type2 (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (activeNodes : Finset (ℤ × (ℤ × ℤ))) {w : ℤ × (ℤ × ℤ)} (hw : w ∈ activeNodes) :
    w ∈ augmentedNonatree2D T shift qTop activeNodes :=
  Finset.mem_union_right _ hw

/-- Canonical active Type-2 tile nodes in phase `σ : Fin 13`: both endpoints `(q, (i, j))` and
`(q, (i + s, j))` of every active Type-2 horizontal tile pair (`s ∈ {11, 12}`) in
`tileNodes2D (R ∪ B) shift ε θ qMin qTop σ`. -/
noncomputable def activeType2Nodes2D (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (qMin qTop : ℤ) (σ : Fin 13) :
    Finset (ℤ × (ℤ × ℤ)) := by
  classical
  let T := tileNodes2D (R ∪ B) shift ε θ qMin qTop σ
  let pairs := (activeTilePairs2D T).filter fun p ↦
    isType2Pair2D R B ε shift θ (13 * p.1.1 + (σ : ℤ)) p.1.2.1 p.1.2.2 p.2
  exact pairs.image Prod.fst ∪
    pairs.image fun p ↦ (p.1.1, (p.1.2.1 + (p.2 : ℤ), p.1.2.2))

/-- Every canonical active Type-2 node belongs to the phase nonatree `tileNodes2D`. -/
theorem activeType2Nodes2D_subset_tileNodes2D (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (qMin qTop : ℤ) (σ : Fin 13) :
    activeType2Nodes2D R B ε shift θ qMin qTop σ ⊆
      tileNodes2D (R ∪ B) shift ε θ qMin qTop σ := by
  classical
  intro w hw
  dsimp only [activeType2Nodes2D] at hw
  rcases Finset.mem_union.mp hw with hwL | hwR
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hwL
    exact (mem_activeTilePairs2D_iff.mp (Finset.mem_filter.mp hp).1).1
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hwR
    exact (mem_activeTilePairs2D_iff.mp (Finset.mem_filter.mp hp).1).2.2

/-- Both endpoints of any active Type-2 tile pair at level `qMin ≤ q ≤ qTop` belong to
`activeType2Nodes2D`. -/
theorem mem_activeType2Nodes2D_of_pair {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) {qMin qTop q i j : ℤ} {σ : Fin 13} {s : ℕ}
    (hq1 : qMin ≤ q) (hq2 : q ≤ qTop) (hs : s = 11 ∨ s = 12)
    (hx₁ : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (phaseScale2D σ q) i j)).Nonempty)
    (hx₂ : (filterMem (R ∪ B)
      (· ∈ genTile shift ε θ (phaseScale2D σ q) (i + (s : ℤ)) j)).Nonempty)
    (ht2 : isType2Pair2D R B ε shift θ (13 * q + (σ : ℤ)) i j s) :
    (q, (i, j)) ∈ activeType2Nodes2D R B ε shift θ qMin qTop σ ∧
      (q, (i + (s : ℤ), j)) ∈ activeType2Nodes2D R B ε shift θ qMin qTop σ := by
  classical
  obtain ⟨x₁, hx₁F⟩ := hx₁
  obtain ⟨x₂, hx₂F⟩ := hx₂
  obtain ⟨hx₁U, hx₁T⟩ := mem_filterMem.mp hx₁F
  obtain ⟨hx₂U, hx₂T⟩ := mem_filterMem.mp hx₂F
  have hw₁ : (q, (i, j)) ∈ tileNodes2D (R ∪ B) shift ε θ qMin qTop σ :=
    (mem_tileNodes2D_iff hε0).mpr ⟨hq1, hq2, x₁, hx₁U, hx₁T⟩
  have hw₂ : (q, (i + (s : ℤ), j)) ∈ tileNodes2D (R ∪ B) shift ε θ qMin qTop σ :=
    (mem_tileNodes2D_iff hε0).mpr ⟨hq1, hq2, x₂, hx₂U, hx₂T⟩
  have hpair_act : ((q, (i, j)), s) ∈
      activeTilePairs2D (tileNodes2D (R ∪ B) shift ε θ qMin qTop σ) :=
    mem_activeTilePairs2D_iff.mpr ⟨hw₁, hs, hw₂⟩
  dsimp only [activeType2Nodes2D]
  have hpair_mem : ((q, (i, j)), s) ∈
      (activeTilePairs2D (tileNodes2D (R ∪ B) shift ε θ qMin qTop σ)).filter fun p ↦
        isType2Pair2D R B ε shift θ (13 * p.1.1 + (σ : ℤ)) p.1.2.1 p.1.2.2 p.2 :=
    Finset.mem_filter.mpr ⟨hpair_act, ht2⟩
  exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hpair_mem, rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hpair_mem, rfl⟩)⟩

/-- Both endpoints of any active Type-2 tile pair at level `qMin ≤ q ≤ qTop` lie in the
canonical augmented nonatree. -/
theorem mem_augmentedNonatree2D_of_activeType2Pair {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) {qMin qTop q i j : ℤ} {σ : Fin 13} {s : ℕ}
    (hq1 : qMin ≤ q) (hq2 : q ≤ qTop) (hs : s = 11 ∨ s = 12)
    (hx₁ : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (phaseScale2D σ q) i j)).Nonempty)
    (hx₂ : (filterMem (R ∪ B)
      (· ∈ genTile shift ε θ (phaseScale2D σ q) (i + (s : ℤ)) j)).Nonempty)
    (ht2 : isType2Pair2D R B ε shift θ (13 * q + (σ : ℤ)) i j s) :
    let T := tileNodes2D (R ∪ B) shift ε θ qMin qTop σ
    let A := activeType2Nodes2D R B ε shift θ qMin qTop σ
    (q, (i, j)) ∈ augmentedNonatree2D T shift qTop A ∧
      (q, (i + (s : ℤ), j)) ∈ augmentedNonatree2D T shift qTop A := by
  have hmem := mem_activeType2Nodes2D_of_pair hε0 shift θ hq1 hq2 hs hx₁ hx₂ ht2
  exact ⟨mem_augmentedNonatree2D_of_type2 _ _ _ _ hmem.1,
    mem_augmentedNonatree2D_of_type2 _ _ _ _ hmem.2⟩

/-- Every tile pair `(q, (i, j))` and `(q, (i + s, j))` generating a nonempty set of Type-2 edges
in `bichromaticSpanner R B ε` lies in the canonical augmented nonatree over `[qMin, qTop]`. -/
theorem mem_augmentedNonatree2D_of_type2PairEdges {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) {q i j : ℤ} {σ : Fin 13} {s : ℕ}
    (hs : s ∈ ({11, 12} : Finset ℕ))
    (hne : (type2PairEdges R B ε shift θ (13 * q + (σ : ℤ)) i j s).Nonempty) :
    ∃ hSR : (scaleRange2D (R ∪ B) ε).Nonempty,
      let qMin := ((scaleRange2D (R ∪ B) ε).min' hSR) / 13
      let qTop := ((scaleRange2D (R ∪ B) ε).max' hSR) / 13
      let T := tileNodes2D (R ∪ B) shift ε θ qMin qTop σ
      let A := activeType2Nodes2D R B ε shift θ qMin qTop σ
      (q, (i, j)) ∈ augmentedNonatree2D T shift qTop A ∧
        (q, (i + (s : ℤ), j)) ∈ augmentedNonatree2D T shift qTop A := by
  have ht2 : isType2Pair2D R B ε shift θ (13 * q + (σ : ℤ)) i j s := by
    by_contra hnot
    rw [type2PairEdges_eq_empty_of_not_isType2 (h := hnot)] at hne
    exact Finset.not_nonempty_empty hne
  have hact :
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (phaseScale2D σ q) i j)).Nonempty ∧
      (filterMem (R ∪ B)
        (· ∈ genTile shift ε θ (phaseScale2D σ q) (i + (s : ℤ)) j)).Nonempty := by
    by_contra hnot
    rw [type2PairEdges_eq_pairEdges_of_isType2 (h := ht2), pairEdges_def] at hne
    rw [phaseScale2D_def] at hnot
    rw [tilePairEdges_empty_of_inactive hnot] at hne
    exact Finset.not_nonempty_empty hne
  have hp : 13 * q + (σ : ℤ) ∈ scaleRange2D (R ∪ B) ε :=
    mem_scaleRange2D_of_active hε0 hs
      (by simpa [phaseScale2D_def] using hact.1)
      (by simpa [phaseScale2D_def] using hact.2)
  have hSR : (scaleRange2D (R ∪ B) ε).Nonempty := ⟨_, hp⟩
  refine ⟨hSR, ?_⟩
  have hdiv : (13 * q + (σ : ℤ)) / 13 = q := by
    have hσ0 : (0 : ℤ) ≤ (σ : ℤ) := Int.natCast_nonneg _
    have hσ13 : (σ : ℤ) < 13 := by exact_mod_cast σ.isLt
    omega
  have hq1 : ((scaleRange2D (R ∪ B) ε).min' hSR) / 13 ≤ q := by
    simpa [hdiv] using Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 13) (Finset.min'_le _ _ hp)
  have hq2 : q ≤ ((scaleRange2D (R ∪ B) ε).max' hSR) / 13 := by
    simpa [hdiv] using Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 13) (Finset.le_max' _ _ hp)
  have hs' : s = 11 ∨ s = 12 := by simpa using hs
  exact mem_augmentedNonatree2D_of_activeType2Pair hε0 shift θ hq1 hq2 hs' hact.1 hact.2 ht2

/-- Each phase's `activeType2Nodes2D` contains at most `2368 * (R ∪ B).card` nodes. -/
theorem card_activeType2Nodes2D_le (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) (qMin qTop : ℤ) (σ : Fin 13) :
    (activeType2Nodes2D R B ε shift θ qMin qTop σ).card ≤ 2368 * (R ∪ B).card := by
  classical
  let T := tileNodes2D (R ∪ B) shift ε θ qMin qTop σ
  have hcard_u : (activeType2Nodes2D R B ε shift θ qMin qTop σ).card ≤
      2 * (activeTilePairs2D T).card := by
    dsimp only [activeType2Nodes2D]
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    refine (add_le_add ?_ ?_).trans_eq (by ring) <;> exact Finset.card_filter_le _ _
  have hact_le := card_activeTilePairs2D_le (U := R ∪ B) hε0 shift θ
    (qMin := qMin) (qTop := qTop) σ
  have hanc_le := card_anchors2D_le (U := R ∪ B) (shift := shift) hε0 (θ := θ)
    (qMin := qMin) (qTop := qTop) (σ := σ)
  dsimp only at hact_le
  dsimp only [T] at hcard_u
  omega

/-- Connected `O(n)` node count bound (`ssec:runtime`) for `augmentedNonatree2D` instantiated with
canonical `activeType2Nodes2D` on `tileNodes2D`: at most `61416 * (R ∪ B).card` nodes per
`(shift, θ, σ)`. -/
theorem card_augmentedNonatree2D_activeType2_le (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) (qMin qTop : ℤ) (σ : Fin 13) :
    let T := tileNodes2D (R ∪ B) shift ε θ qMin qTop σ
    (augmentedNonatree2D T shift qTop
      (activeType2Nodes2D R B ε shift θ qMin qTop σ)).card ≤ 61416 * (R ∪ B).card := by
  intro T
  have h1 := card_augmentedNonatree2D_le T shift qTop
    (activeType2Nodes2D R B ε shift θ qMin qTop σ)
  have h2 := card_anchors2D_le (U := R ∪ B) (shift := shift) hε0 (θ := θ)
    (qMin := qMin) (qTop := qTop) (σ := σ)
  have h3 := card_activeType2Nodes2D_le R B hε0 shift θ qMin qTop σ
  dsimp only [T] at h1 h2 ⊢
  omega

/-- Erratum witness for Section 2.5 (`ssec:runtime`):
On a 5-point disjoint bichromatic configuration at `ε = 1 / 2`, `θ = 0`, `shift = false`, `σ = 0`,
`scaleRange2D (R ∪ B) ε` yields `qMin ≤ 0` and `10 ≤ qTop`. The Type-2 tile node
`w = (0, (3 ^ 9, 1))` belongs to `T` and forms an active Type-2 pair (`s = 11`), yet none of its
ancestors `ancIter2D false m w` for `m ≤ 9` belong to `anchors2D T false qTop`, while
`ancIter2D false 10 w = (10, (1, 1))` is an anchor at depth `10 > 5`. -/
theorem literal_runtime_depth_counterexample :
    let ε : ℝ := 1 / 2
    let δ : ℝ := delta ε
    let R : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {mkR2 (3 ^ 9 - 1 / 6) (δ / 6), mkR2 (3 ^ 9 + 10 + 1 / 2) (δ / 4),
        mkR2 (-(3 ^ 13 : ℝ) - 1 / 2) (δ / 4)}
    let B : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {mkR2 (3 ^ 9 - 1 / 12) (δ / 12), mkR2 (3 ^ 9 + 10 + 1 / 2) (3 * δ / 4)}
    Disjoint R B ∧
    ∃ hSR : (scaleRange2D (R ∪ B) ε).Nonempty,
      let qMin := ((scaleRange2D (R ∪ B) ε).min' hSR) / 13
      let qTop := ((scaleRange2D (R ∪ B) ε).max' hSR) / 13
      let T := tileNodes2D (R ∪ B) false ε 0 qMin qTop 0
      let w : ℤ × (ℤ × ℤ) := (0, (3 ^ 9, 1))
      qMin ≤ 0 ∧ 10 ≤ qTop ∧ w ∈ T ∧
      isType2Pair2D R B ε false 0 0 (3 ^ 9) 1 11 ∧
      (∀ m : ℕ, m ≤ 9 → ancIter2D false m w ∉ anchors2D T false qTop) ∧
      ancIter2D false 10 w ∈ anchors2D T false qTop := by
  classical
  intro ε δ R B
  have hε0 : 0 < ε := by dsimp [ε]; norm_num
  have hδ0 : 0 < δ := delta_pos hε0
  have hδ1 : δ < 1 := delta_lt_one (by dsimp [ε]; norm_num)
  let r₁ : EuclideanSpace ℝ (Fin 2) := mkR2 (3 ^ 9 - 1 / 6) (δ / 6)
  let r₂ : EuclideanSpace ℝ (Fin 2) := mkR2 (3 ^ 9 + 10 + 1 / 2) (δ / 4)
  let r₃ : EuclideanSpace ℝ (Fin 2) := mkR2 (-(3 ^ 13 : ℝ) - 1 / 2) (δ / 4)
  let b₁ : EuclideanSpace ℝ (Fin 2) := mkR2 (3 ^ 9 - 1 / 12) (δ / 12)
  let b₂ : EuclideanSpace ℝ (Fin 2) := mkR2 (3 ^ 9 + 10 + 1 / 2) (3 * δ / 4)
  have hdisj : Disjoint R B := by
    rw [Finset.disjoint_left]
    intro x hxR hxB
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hxR
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
    rcases hxR with rfl | rfl | rfl <;> rcases hxB with h | h
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at this
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at this; norm_num at this
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at this; norm_num at this
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h; simp at this; linarith
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at this; norm_num at this
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at this; norm_num at this
  have hr₁b₁ : r₁ ≠ b₁ := fun h ↦ by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    dsimp [r₁, b₁] at this; simp at this
  have hr₁r₃ : r₁ ≠ r₃ := fun h ↦ by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    dsimp [r₁, r₃] at this; simp at this; norm_num at this
  let U := R ∪ B
  have hr₁U : r₁ ∈ U := Finset.mem_union_left _ (by simp [R, r₁])
  have hr₂U : r₂ ∈ U := Finset.mem_union_left _ (by simp [R, r₂])
  have hb₁U : b₁ ∈ U := Finset.mem_union_right _ (by simp [B, b₁])
  have hr₃U : r₃ ∈ U := Finset.mem_union_left _ (by simp [R, r₃])
  have hmem_SR : (0 : ℤ) ∈ scaleRange2D U ε ∧ (130 : ℤ) ∈ scaleRange2D U ε := by
    let offDiag := (U ×ˢ U).filter (fun q ↦ q.1 ≠ q.2)
    let dists := offDiag.image (fun q ↦ dist q.1 q.2)
    have hd1_mem : dist r₁ b₁ ∈ dists :=
      Finset.mem_image.mpr ⟨(r₁, b₁), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hr₁U, hb₁U⟩, hr₁b₁⟩, rfl⟩
    have hd2_mem : dist r₁ r₃ ∈ dists :=
      Finset.mem_image.mpr ⟨(r₁, r₃), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hr₁U, hr₃U⟩, hr₁r₃⟩, rfl⟩
    have hd_ne : dists.Nonempty := ⟨dist r₁ b₁, hd1_mem⟩
    have hd1_lt : dist r₁ b₁ < 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' one_pos]
      simp only [Real.dist_eq, sq_abs, r₁, b₁, mkR2_apply_zero, mkR2_apply_one]
      have hδ2 : δ ^ 2 < 1 := by nlinarith
      nlinarith
    have hd2_gt : 10 * (3 : ℝ) ^ 10 < dist r₁ r₃ := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.lt_sqrt (by positivity)]
      simp only [Real.dist_eq, sq_abs, r₁, r₃, mkR2_apply_zero, mkR2_apply_one]
      have hsq : (10 * (3 : ℝ) ^ 10) ^ 2 < ((3 ^ 9 - 1 / 6) - (-(3 ^ 13 : ℝ) - 1 / 2)) ^ 2 := by
        norm_num
      linarith [sq_nonneg (δ / 6 - δ / 4)]
    rw [scaleRange2D_def]
    dsimp only
    split_ifs with h_ne
    · change (0 : ℤ) ∈ Finset.Icc
          (Int.floor (Real.log (dists.min' h_ne / (13 + delta ε)) / Real.log (scaleBase 11)))
          (Int.ceil (Real.log (dists.max' h_ne / 10) / Real.log (scaleBase 11))) ∧
        (130 : ℤ) ∈ Finset.Icc
          (Int.floor (Real.log (dists.min' h_ne / (13 + delta ε)) / Real.log (scaleBase 11)))
          (Int.ceil (Real.log (dists.max' h_ne / 10) / Real.log (scaleBase 11)))
      obtain ⟨qMin_pt, hqMin_mem, hqMin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h_ne)
      have hdMin_pos : 0 < dists.min' h_ne := by
        rw [← hqMin_eq]
        exact dist_pos.mpr (Finset.mem_filter.mp hqMin_mem).2
      have hdMin_le : dists.min' h_ne ≤ dist r₁ b₁ := Finset.min'_le _ _ hd1_mem
      have hdMax_ge : dist r₁ r₃ ≤ dists.max' h_ne := Finset.le_max' _ _ hd2_mem
      have h13δ : 0 < 13 + delta ε := by linarith
      have hlogγ : 0 < Real.log (scaleBase 11) := Real.log_pos (scaleBase_gt_one 11)
      have hpLo_le :
          Int.floor (Real.log (dists.min' h_ne / (13 + delta ε)) / Real.log (scaleBase 11)) ≤
            0 := by
        have hlt1 : dists.min' h_ne / (13 + delta ε) < 1 :=
          (div_lt_one h13δ).mpr (by dsimp [δ] at hδ0; linarith)
        have hlog_neg : Real.log (dists.min' h_ne / (13 + delta ε)) < 0 :=
          Real.log_neg (div_pos hdMin_pos h13δ) hlt1
        have hdiv_neg : Real.log (dists.min' h_ne / (13 + delta ε)) / Real.log (scaleBase 11) <
            0 := div_neg_of_neg_of_pos hlog_neg hlogγ
        have hfl :
            (Int.floor
              (Real.log (dists.min' h_ne / (13 + delta ε)) / Real.log (scaleBase 11)) : ℝ) <
              1 :=
          lt_of_le_of_lt (Int.floor_le _) (by linarith)
        have hflZ :
            Int.floor (Real.log (dists.min' h_ne / (13 + delta ε)) / Real.log (scaleBase 11)) <
              1 := by
          exact_mod_cast hfl
        omega
      have hpHi_ge :
          130 ≤ Int.ceil (Real.log (dists.max' h_ne / 10) / Real.log (scaleBase 11)) := by
        have hbase130 : (scaleBase 11) ^ 130 = (3 : ℝ) ^ 10 := by
          calc (scaleBase 11) ^ 130 = ((scaleBase 11) ^ 13) ^ 10 := by rw [← pow_mul]
            _ = (3 : ℝ) ^ 10 := by rw [scaleBase_pow_add_two 11]
        have hpow_exp : (scaleBase 11) ^ 130 = Real.exp (130 * Real.log (scaleBase 11)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (scaleBase_pos 11), mul_comm]
          norm_cast
        have hdiv_gt : (scaleBase 11) ^ 130 < dists.max' h_ne / 10 := by
          rw [hbase130, lt_div_iff₀ (by norm_num)]
          linarith
        have hlog_gt : 130 * Real.log (scaleBase 11) < Real.log (dists.max' h_ne / 10) := by
          rw [← Real.exp_lt_exp, ← hpow_exp, Real.exp_log (by linarith)]
          exact hdiv_gt
        have hq_gt : (130 : ℝ) < Real.log (dists.max' h_ne / 10) / Real.log (scaleBase 11) :=
          (lt_div_iff₀ hlogγ).mpr hlog_gt
        have hceil :
            (130 : ℝ) <
              (Int.ceil (Real.log (dists.max' h_ne / 10) / Real.log (scaleBase 11)) : ℝ) :=
          lt_of_lt_of_le hq_gt (Int.le_ceil _)
        have hceilZ :
            (130 : ℤ) < Int.ceil (Real.log (dists.max' h_ne / 10) / Real.log (scaleBase 11)) := by
          exact_mod_cast hceil
        omega
      refine ⟨Finset.mem_Icc.mpr ⟨hpLo_le, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, hpHi_ge⟩⟩
    · exact absurd hd_ne h_ne
  have hSR : (scaleRange2D U ε).Nonempty := ⟨0, hmem_SR.1⟩
  refine ⟨hdisj, hSR, ?_⟩
  intro qMin qTop T w
  have hqMin : qMin ≤ 0 := by
    have h : (scaleRange2D U ε).min' hSR / 13 ≤ (0 : ℤ) / 13 :=
      Int.ediv_le_ediv (by norm_num) (Finset.min'_le _ _ hmem_SR.1)
    simpa [qMin] using h
  have hqTop : 10 ≤ qTop := by
    have h : (130 : ℤ) / 13 ≤ (scaleRange2D U ε).max' hSR / 13 :=
      Int.ediv_le_ediv (by norm_num) (Finset.le_max' _ _ hmem_SR.2)
    simpa [qTop] using h
  have hlam_q : ∀ q : ℤ, phaseScale2D 0 q = (3 : ℝ) ^ q := fun q ↦ by
    rw [phaseScale2D_def, show 13 * q + ((0 : Fin 13) : ℤ) = 13 * q by norm_num,
      scaleFactor_zpow, zpow_mul, show (13 : ℤ) = ((11 + 2 : ℕ) : ℤ) by norm_num,
      zpow_natCast, scaleBase_pow_add_two 11]
  have hlam_pos : ∀ q : ℤ, 0 < phaseScale2D 0 q := fun q ↦ by
    rw [hlam_q q]
    positivity
  have hr₁_tile0 : r₁ ∈ genTile false ε 0 (phaseScale2D 0 0) (3 ^ 9) 1 := by
    rw [mem_genTile_iff (hlam_pos 0), hlam_q 0]
    simp only [Bool.false_eq_true, ↓reduceIte, rotCW_zero, r₁, mkR2_apply_zero, mkR2_apply_one,
      zpow_zero]
    push_cast
    refine ⟨by norm_num, by norm_num, by linarith, by dsimp [δ]; linarith⟩
  have hb₁_tile0 : b₁ ∈ genTile false ε 0 (phaseScale2D 0 0) (3 ^ 9) 1 := by
    rw [mem_genTile_iff (hlam_pos 0), hlam_q 0]
    simp only [Bool.false_eq_true, ↓reduceIte, rotCW_zero, b₁, mkR2_apply_zero, mkR2_apply_one,
      zpow_zero]
    push_cast
    refine ⟨by norm_num, by norm_num, by linarith, by dsimp [δ]; linarith⟩
  have hr₂_tile0 : r₂ ∈ genTile false ε 0 (phaseScale2D 0 0) (3 ^ 9 + (11 : ℕ)) 1 := by
    rw [mem_genTile_iff (hlam_pos 0), hlam_q 0]
    simp only [Bool.false_eq_true, ↓reduceIte, rotCW_zero, r₂, mkR2_apply_zero, mkR2_apply_one,
      zpow_zero]
    push_cast
    refine ⟨by norm_num, by norm_num, by linarith, by dsimp [δ]; linarith⟩
  have hb₂_tile0 : b₂ ∈ genTile false ε 0 (phaseScale2D 0 0) (3 ^ 9 + (11 : ℕ)) 1 := by
    rw [mem_genTile_iff (hlam_pos 0), hlam_q 0]
    simp only [Bool.false_eq_true, ↓reduceIte, rotCW_zero, b₂, mkR2_apply_zero, mkR2_apply_one,
      zpow_zero]
    push_cast
    refine ⟨by norm_num, by norm_num, by linarith, by dsimp [δ]; linarith⟩
  have hw_mem : w ∈ T :=
    (mem_tileNodes2D_iff hε0).mpr ⟨hqMin, by dsimp only [w]; omega, r₁, hr₁U, hr₁_tile0⟩
  have ht2 : isType2Pair2D R B ε false 0 0 (3 ^ 9) 1 11 := by
    rw [isType2Pair2D_def]
    have hlam0 : scaleFactor 11 0 = phaseScale2D 0 0 := by
      rw [phaseScale2D_def]; norm_num
    refine ⟨⟨r₁, mem_filterMem.mpr ⟨by simp [R, r₁],
        subset_genTileNeighborhood false ε 0 _ (3 ^ 9) 1 (hlam0 ▸ hr₁_tile0)⟩⟩,
      ⟨b₁, mem_filterMem.mpr ⟨by simp [B, b₁],
        subset_genTileNeighborhood false ε 0 _ (3 ^ 9) 1 (hlam0 ▸ hb₁_tile0)⟩⟩,
      ⟨r₂, mem_filterMem.mpr ⟨by simp [R, r₂],
        subset_genTileNeighborhood false ε 0 _ (3 ^ 9 + (11 : ℕ)) 1 (hlam0 ▸ hr₂_tile0)⟩⟩,
      ⟨b₂, mem_filterMem.mpr ⟨by simp [B, b₂],
        subset_genTileNeighborhood false ε 0 _ (3 ^ 9 + (11 : ℕ)) 1 (hlam0 ▸ hb₂_tile0)⟩⟩⟩
  have hanc_le9 : ∀ m : ℕ, m ≤ 9 →
      ancIter2D false m w = ((m : ℤ), (3 ^ (9 - m), 1)) := by
    intro m hm
    induction m with
    | zero => simpa [w] using ancIter2D_zero false w
    | succ m ih =>
      rw [ancIter2D_succ, ih (by omega)]
      simp only [parentNode2D_def, parentIdx2D_def, parentCoord2D_def,
        Bool.false_eq_true, ↓reduceIte]
      have hexp : 9 - m = (9 - (m + 1)) + 1 := by omega
      have h3 : (3 : ℤ) ^ (9 - m) = 3 * (3 : ℤ) ^ (9 - (m + 1)) := by
        rw [hexp, pow_succ']
      ext
      · simp
      · simp only [h3]; omega
      · norm_num
  have hanc_10 : ancIter2D false 10 w = (10, (1, 1)) := by
    rw [show (10 : ℕ) = 9 + 1 by rfl, ancIter2D_succ, hanc_le9 9 le_rfl]
    simp [parentNode2D_def, parentIdx2D_def, parentCoord2D_def]
  have hnot_anc : ∀ m : ℕ, m ≤ 9 → ancIter2D false m w ∉ anchors2D T false qTop := by
    intro m hm hmemA
    rw [hanc_le9 m hm, mem_anchors2D_iff] at hmemA
    rcases hmemA.2 with hroot | hbr
    · omega
    · have hsub : childrenOf2D T false qTop ((m : ℤ), (3 ^ (9 - m), 1)) ⊆
          {((m : ℤ) - 1, (3 ^ (10 - m), 1))} := by
        intro c hc
        rw [mem_childrenOf2D_iff] at hc
        obtain ⟨hcT, _, hpar⟩ := hc
        simp only [parentNode2D_def, parentIdx2D_def, parentCoord2D_def,
          Bool.false_eq_true, ↓reduceIte] at hpar
        have hcq : c.1 = (m : ℤ) - 1 := by
          have := congrArg Prod.fst hpar; dsimp at this; omega
        have hpar1 : (c.2.1 - 1) / 3 + 1 = (3 : ℤ) ^ (9 - m) := by
          have := congrArg (fun z : ℤ × (ℤ × ℤ) ↦ z.2.1) hpar
          simpa using this
        have hpar2 : (c.2.2 - 1) / 3 + 1 = 1 := by
          have := congrArg (fun z : ℤ × (ℤ × ℤ) ↦ z.2.2) hpar
          simpa using this
        have hexp10 : 10 - m = (9 - m) + 1 := by omega
        have h3_10 : (3 : ℤ) ^ (10 - m) = 3 * (3 : ℤ) ^ (9 - m) := by
          rw [hexp10, pow_succ']
        have hc1_lo : (3 : ℤ) ^ (10 - m) - 2 ≤ c.2.1 := by
          have := Int.mul_ediv_add_emod (c.2.1 - 1) 3
          have := Int.emod_nonneg (c.2.1 - 1) (by norm_num : (3 : ℤ) ≠ 0)
          omega
        have hc1_hi : c.2.1 ≤ (3 : ℤ) ^ (10 - m) := by
          have := Int.mul_ediv_add_emod (c.2.1 - 1) 3
          have := Int.emod_lt_of_pos (c.2.1 - 1) (by norm_num : (0 : ℤ) < 3)
          omega
        have hc2_bds : 1 ≤ c.2.2 ∧ c.2.2 ≤ 3 := by
          have := Int.mul_ediv_add_emod (c.2.2 - 1) 3
          have := Int.emod_nonneg (c.2.2 - 1) (by norm_num : (3 : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos (c.2.2 - 1) (by norm_num : (0 : ℤ) < 3)
          omega
        obtain ⟨_, _, x, hxU, hxT⟩ := (mem_tileNodes2D_iff hε0).mp hcT
        rw [hcq] at hxT
        rw [mem_genTile_iff (hlam_pos ((m : ℤ) - 1)), hlam_q ((m : ℤ) - 1)] at hxT
        simp only [Bool.false_eq_true, ↓reduceIte, rotCW_zero] at hxT
        set lam : ℝ := (3 : ℝ) ^ ((m : ℤ) - 1)
        have hlam_pos' : 0 < lam := by positivity
        have hlam_lb : (1 / 3 : ℝ) ≤ lam := by
          have h13 : (1 / 3 : ℝ) = (3 : ℝ) ^ (-1 : ℤ) := by norm_num
          rw [h13]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hlam_ub : lam ≤ (3 : ℝ) ^ (8 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hpow9 : ((3 : ℤ) ^ (10 - m) : ℝ) * lam = (3 : ℝ) ^ 9 := by
          push_cast [lam]
          rw [← zpow_natCast (3 : ℝ) (10 - m), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
          have hex : ((10 - m : ℕ) : ℤ) + ((m : ℤ) - 1) = 9 := by omega
          rw [hex]
          norm_num
        have hx0_le : x 0 ≤ (3 : ℝ) ^ 9 := by
          have h1 : (c.2.1 : ℝ) * lam ≤ ((3 : ℤ) ^ (10 - m) : ℝ) * lam :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc1_hi) hlam_pos'.le
          linarith [hxT.2.1]
        have hx0_ge : (0 : ℝ) ≤ x 0 := by
          have h1 : ((3 : ℤ) ^ (10 - m) - 3 : ℝ) * lam ≤ (c.2.1 - 1 : ℝ) * lam :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast (by omega : (3 : ℤ) ^ (10 - m) - 3 ≤ c.2.1 - 1)) hlam_pos'.le
          have h3lam : 3 * lam ≤ (3 : ℝ) ^ 9 := by
            have : 3 * (3 : ℝ) ^ (8 : ℤ) = (3 : ℝ) ^ 9 := by norm_num
            linarith
          nlinarith [hxT.1]
        have hrb : x = r₁ ∨ x = b₁ := by
          simp only [R, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with (rfl | rfl | rfl) | (rfl | rfl)
          · exact Or.inl rfl
          · exfalso; simp only [mkR2_apply_zero] at hx0_le; norm_num at hx0_le
          · exfalso; simp only [mkR2_apply_zero] at hx0_ge; norm_num at hx0_ge
          · exact Or.inr rfl
          · exfalso; simp only [mkR2_apply_zero] at hx0_le; norm_num at hx0_le
        have hx1_bds : δ / 12 ≤ x 1 ∧ x 1 ≤ δ / 6 := by
          rcases hrb with rfl | rfl <;>
            simp only [r₁, b₁, mkR2_apply_one] <;> exact ⟨by linarith, by linarith⟩
        have hx0_strict : (3 : ℝ) ^ 9 - lam < x 0 ∧ x 0 < (3 : ℝ) ^ 9 := by
          rcases hrb with rfl | rfl <;>
            simp only [r₁, b₁, mkR2_apply_zero] <;> constructor <;> linarith
        have hc1_eq : c.2.1 = 3 ^ (10 - m) := by
          have hlo : (((3 : ℤ) ^ (10 - m) : ℝ) - 1) * lam < (c.2.1 : ℝ) * lam := by
            linarith [hx0_strict.1, hxT.2.1]
          have hhi : (c.2.1 - 1 : ℝ) * lam < ((3 : ℤ) ^ (10 - m) : ℝ) * lam := by
            linarith [hx0_strict.2, hxT.1]
          have hloR : ((3 : ℤ) ^ (10 - m) : ℝ) - 1 < (c.2.1 : ℝ) :=
            lt_of_mul_lt_mul_right hlo hlam_pos'.le
          have hhiR : (c.2.1 : ℝ) - 1 < ((3 : ℤ) ^ (10 - m) : ℝ) :=
            lt_of_mul_lt_mul_right hhi hlam_pos'.le
          have hloZ : (3 : ℤ) ^ (10 - m) - 1 < c.2.1 := by exact_mod_cast hloR
          have hhiZ : c.2.1 - 1 < (3 : ℤ) ^ (10 - m) := by exact_mod_cast hhiR
          omega
        have hc2_eq : c.2.2 = 1 := by
          have hδlam : 0 < δ * lam := mul_pos hδ0 hlam_pos'
          have hlo : (0 : ℝ) * (δ * lam) < (c.2.2 : ℝ) * (δ * lam) := by
            nlinarith [hx1_bds.1, hxT.2.2.2]
          have hhi : (c.2.2 - 1 : ℝ) * (δ * lam) < (1 : ℝ) * (δ * lam) := by
            have h1 : x 1 < (1 : ℝ) * (δ * lam) := by
              calc x 1 ≤ δ / 6 := hx1_bds.2
                _ < δ * (1 / 3) := by linarith
                _ ≤ δ * lam := mul_le_mul_of_nonneg_left hlam_lb hδ0.le
                _ = (1 : ℝ) * (δ * lam) := by ring
            nlinarith [hxT.2.2.1]
          have hloR : (0 : ℝ) < (c.2.2 : ℝ) := lt_of_mul_lt_mul_right hlo hδlam.le
          have hhiR : (c.2.2 : ℝ) - 1 < 1 := lt_of_mul_lt_mul_right hhi hδlam.le
          have hloZ : (0 : ℤ) < c.2.2 := by exact_mod_cast hloR
          have hhiZ : c.2.2 - 1 < 1 := by exact_mod_cast hhiR
          omega
        simp only [Finset.mem_singleton]
        ext <;> simp [hcq, hc1_eq, hc2_eq]
      have hcard1 : (childrenOf2D T false qTop ((m : ℤ), (3 ^ (9 - m), 1))).card ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (by simp)
      omega
  have hanc10_memA : ancIter2D false 10 w ∈ anchors2D T false qTop := by
    rw [hanc_10, mem_anchors2D_iff]
    have h10T : ((10 : ℤ), ((1 : ℤ), (1 : ℤ))) ∈ T := by
      refine (mem_tileNodes2D_iff hε0).mpr ⟨by omega, hqTop, r₁, hr₁U, ?_⟩
      rw [mem_genTile_iff (hlam_pos 10), hlam_q 10]
      simp only [Bool.false_eq_true, ↓reduceIte, rotCW_zero, r₁, mkR2_apply_zero, mkR2_apply_one]
      push_cast
      have hδ_le : δ / 6 ≤ (3 : ℝ) ^ (10 : ℤ) * δ := by
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (10 : ℤ) := by norm_num
        nlinarith
      refine ⟨by norm_num, by norm_num, by linarith, by dsimp [δ]; linarith⟩
    have hc1_mem : ((9 : ℤ), ((1 : ℤ), (1 : ℤ))) ∈ childrenOf2D T false qTop (10, (1, 1)) := by
      rw [mem_childrenOf2D_iff]
      refine ⟨(mem_tileNodes2D_iff hε0).mpr ⟨by omega, by omega, r₁, hr₁U, ?_⟩, by omega, ?_⟩
      · rw [mem_genTile_iff (hlam_pos 9), hlam_q 9]
        simp only [Bool.false_eq_true, ↓reduceIte, rotCW_zero, r₁, mkR2_apply_zero, mkR2_apply_one]
        push_cast
        have hδ_le : δ / 6 ≤ (3 : ℝ) ^ (9 : ℤ) * δ := by
          have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (9 : ℤ) := by norm_num
          nlinarith
        refine ⟨by norm_num, by norm_num, by linarith, by dsimp [δ]; linarith⟩
      · simp [parentNode2D_def, parentIdx2D_def, parentCoord2D_def]
    have hc2_mem : ((9 : ℤ), ((2 : ℤ), (1 : ℤ))) ∈ childrenOf2D T false qTop (10, (1, 1)) := by
      rw [mem_childrenOf2D_iff]
      refine ⟨(mem_tileNodes2D_iff hε0).mpr ⟨by omega, by omega, r₂, hr₂U, ?_⟩, by omega, ?_⟩
      · rw [mem_genTile_iff (hlam_pos 9), hlam_q 9]
        simp only [Bool.false_eq_true, ↓reduceIte, rotCW_zero, r₂, mkR2_apply_zero, mkR2_apply_one]
        push_cast
        have hδ_le : δ / 4 ≤ (3 : ℝ) ^ (9 : ℤ) * δ := by
          have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (9 : ℤ) := by norm_num
          nlinarith
        refine ⟨by norm_num, by norm_num, by linarith, by dsimp [δ]; linarith⟩
      · simp [parentNode2D_def, parentIdx2D_def, parentCoord2D_def]
    have hsub2 : ({(9, (1, 1)), (9, (2, 1))} : Finset (ℤ × (ℤ × ℤ))) ⊆
        childrenOf2D T false qTop (10, (1, 1)) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact hc1_mem
      · exact hc2_mem
    have hcard2 : 2 ≤ (childrenOf2D T false qTop (10, (1, 1))).card := by
      have hle := Finset.card_le_card hsub2
      have hne : ((9 : ℤ), ((1 : ℤ), (1 : ℤ))) ≠ ((9 : ℤ), ((2 : ℤ), (1 : ℤ))) := by decide
      rw [Finset.card_pair hne] at hle
      exact hle
    exact ⟨h10T, Or.inr hcard2⟩
  exact ⟨hqMin, hqTop, hw_mem, ht2, hnot_anc, hanc10_memA⟩

end RuntimeAugmentedNonatree

/-! ### Main planar theorems (`thm:main`) -/

section PlanarMainTheorem

/-- Total edge bound for `bichromaticSpanner R B ε` for every `0 < ε`. -/
theorem card_bichromaticSpanner_edges_le (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    {ε : ℝ} (hε0 : 0 < ε) [Fintype (bichromaticSpanner R B ε).edgeSet] :
    (bichromaticSpanner R B ε).edgeFinset.card ≤
      63680 * (angleSet ε 11).card * (R ∪ B).card := by
  classical
  set U := R ∪ B
  have hper : ∀ θ ∈ angleSet ε 11, ∀ shift ∈ ({false, true} : Finset Bool),
      (∑ p ∈ scaleRange2D U ε, ∑ c ∈ tileCoordsFor U shift ε θ p,
        ∑ s ∈ ({11, 12} : Finset ℕ), (pairEdges R B ε shift θ p c.1 c.2 s).card) ≤
      31840 * U.card := by
    intro θ _ shift _
    have hsplit : ∀ p ∈ scaleRange2D U ε, ∀ c ∈ tileCoordsFor U shift ε θ p,
        ∑ s ∈ ({11, 12} : Finset ℕ), (pairEdges R B ε shift θ p c.1 c.2 s).card ≤
        (∑ s ∈ ({11, 12} : Finset ℕ), (type1PairEdges R B ε shift θ p c.1 c.2 s).card) +
        (∑ s ∈ ({11, 12} : Finset ℕ), (type2PairEdges R B ε shift θ p c.1 c.2 s).card) := by
      intro p _ c _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [pairEdges_eq_type1_union_type2]
      exact Finset.card_union_le _ _
    have h1 := planar_type1_edges_card_le R B hε0 shift θ
    have h2 := planar_type2_edges_card_le R B hε0 shift θ
    calc ∑ p ∈ scaleRange2D U ε, ∑ c ∈ tileCoordsFor U shift ε θ p,
            ∑ s ∈ ({11, 12} : Finset ℕ), (pairEdges R B ε shift θ p c.1 c.2 s).card
        ≤ ∑ p ∈ scaleRange2D U ε, ∑ c ∈ tileCoordsFor U shift ε θ p,
            ((∑ s ∈ ({11, 12} : Finset ℕ), (type1PairEdges R B ε shift θ p c.1 c.2 s).card) +
             (∑ s ∈ ({11, 12} : Finset ℕ), (type2PairEdges R B ε shift θ p c.1 c.2 s).card)) :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun c hc ↦ hsplit p hp c hc
      _ = (∑ p ∈ scaleRange2D U ε, ∑ c ∈ tileCoordsFor U shift ε θ p,
            ∑ s ∈ ({11, 12} : Finset ℕ), (type1PairEdges R B ε shift θ p c.1 c.2 s).card) +
          (∑ p ∈ scaleRange2D U ε, ∑ c ∈ tileCoordsFor U shift ε θ p,
            ∑ s ∈ ({11, 12} : Finset ℕ), (type2PairEdges R B ε shift θ p c.1 c.2 s).card) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ 1056 * U.card + 30784 * U.card := add_le_add h1 h2
      _ = 31840 * U.card := by ring
  calc (bichromaticSpanner R B ε).edgeFinset.card
      ≤ (bichromaticSpannerEdgeFinset R B ε).card :=
        card_bichromaticSpanner_edgeFinset_le R B hε0
    _ ≤ ∑ θ ∈ angleSet ε 11, ∑ shift ∈ ({false, true} : Finset Bool),
          ∑ p ∈ scaleRange2D U ε, ∑ c ∈ tileCoordsFor U shift ε θ p,
            ∑ s ∈ ({11, 12} : Finset ℕ), (pairEdges R B ε shift θ p c.1 c.2 s).card := by
        rw [bichromaticSpannerEdgeFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hε0 h)]
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun θ _ ↦ ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun shift _ ↦ ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ ↦ ?_)
        exact Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ angleSet ε 11, ∑ _ ∈ ({false, true} : Finset Bool), 31840 * U.card :=
        Finset.sum_le_sum fun θ hθ ↦ Finset.sum_le_sum fun shift hsh ↦ hper θ hθ shift hsh
    _ = 63680 * (angleSet ε 11).card * U.card := by
        have h2 : ({false, true} : Finset Bool).card = 2 := by decide
        simp only [Finset.sum_const, smul_eq_mul, h2]
        ring

/-- Main planar theorem (`thm:main` for `0 < ε < 1`): for every `0 < ε < 1` and disjoint finite
point sets `R, B ⊂ ℝ²`, there exists a bichromatic `(3 + ε)`-spanner of `K(R, B)` with
`O(√(1/ε) · n)` edges. -/
theorem exists_planar_bichromatic_three_add_eps_spanner :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R B : Finset (EuclideanSpace ℝ (Fin 2))), Disjoint R B →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) (_ : Fintype H.edgeSet),
          IsEuclideanSpanner (bipartitePointGraph R B) H (3 + ε) ∧
          (H.edgeFinset.card : ℝ) ≤ C * Real.sqrt (1 / ε) * ((R ∪ B).card : ℝ) := by
  refine ⟨63680 * (52 * Real.pi * Real.sqrt 7 + 1), by positivity, fun R B hdisj {ε} hε0 hε1 ↦ ?_⟩
  let instF : Fintype (bichromaticSpanner R B ε).edgeSet :=
    fintypeEdgeSetBichromaticSpanner R B hε0
  refine ⟨bichromaticSpanner R B ε, instF, bichromaticSpanner_isSpanner hε0 hε1 hdisj, ?_⟩
  have hcard : ((@SimpleGraph.edgeFinset _ (bichromaticSpanner R B ε) instF).card : ℝ) ≤
      63680 * ((angleSet ε 11).card : ℝ) * ((R ∪ B).card : ℝ) := by
    exact_mod_cast @card_bichromaticSpanner_edges_le R B ε hε0 instF
  have hang := card_angleSet_le hε0 hε1
  calc ((@SimpleGraph.edgeFinset _ (bichromaticSpanner R B ε) instF).card : ℝ)
      ≤ 63680 * ((angleSet ε 11).card : ℝ) * ((R ∪ B).card : ℝ) := hcard
    _ ≤ 63680 * ((52 * Real.pi * Real.sqrt 7 + 1) * Real.sqrt (1 / ε)) *
          ((R ∪ B).card : ℝ) := by gcongr
    _ = (63680 * (52 * Real.pi * Real.sqrt 7 + 1)) * Real.sqrt (1 / ε) *
          ((R ∪ B).card : ℝ) := by ring

/-- Unrestricted `ε > 0` planar bichromatic `(3 + ε)`-spanner (`thm:main` for all `ε > 0`):
reducing `ε` via `min ε (1 / 2)` yields `O(max 1 (√(1/ε)) · n)` edges for every `ε > 0`. -/
theorem exists_planar_bichromatic_three_add_eps_spanner_all :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R B : Finset (EuclideanSpace ℝ (Fin 2))), Disjoint R B →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) (_ : Fintype H.edgeSet),
          IsEuclideanSpanner (bipartitePointGraph R B) H (3 + ε) ∧
          (H.edgeFinset.card : ℝ) ≤ C * max 1 (Real.sqrt (1 / ε)) * ((R ∪ B).card : ℝ) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_planar_bichromatic_three_add_eps_spanner
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun R B hdisj {ε} hε0 ↦ ?_⟩
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  obtain ⟨H, instF, hspan, hcard⟩ := hsmall R B hdisj hε'0 hε'1
  refine ⟨H, instF, hspan.mono_stretch (by linarith), ?_⟩
  have hsqrt_le : Real.sqrt (1 / ε') ≤ Real.sqrt 2 * max 1 (Real.sqrt (1 / ε)) := by
    rcases le_total ε (1 / 2) with hle | hge
    · have hε'_eq : ε' = ε := min_eq_left hle
      rw [hε'_eq]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      calc Real.sqrt (1 / ε) ≤ Real.sqrt 2 * Real.sqrt (1 / ε) := by
            nlinarith [Real.sqrt_nonneg (1 / ε)]
        _ ≤ Real.sqrt 2 * max 1 (Real.sqrt (1 / ε)) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg 2)
    · have hε'_eq : ε' = 1 / 2 := min_eq_right hge
      rw [hε'_eq, one_div_one_div]
      calc Real.sqrt 2 = Real.sqrt 2 * 1 := (mul_one _).symm
        _ ≤ Real.sqrt 2 * max 1 (Real.sqrt (1 / ε)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg 2)
  calc (H.edgeFinset.card : ℝ)
      ≤ C₀ * Real.sqrt (1 / ε') * ((R ∪ B).card : ℝ) := hcard
    _ ≤ C₀ * (Real.sqrt 2 * max 1 (Real.sqrt (1 / ε))) * ((R ∪ B).card : ℝ) := by gcongr
    _ = (C₀ * Real.sqrt 2) * max 1 (Real.sqrt (1 / ε)) * ((R ∪ B).card : ℝ) := by ring

end PlanarMainTheorem

end Papers.arxiv_2607_10062

end
