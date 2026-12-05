module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weining Zhu, "Code uniqueness of 4-cell
   connected disjoint clusters in spatial chromatic model", arXiv:2610.37395 (v1),
   https://arxiv.org/abs/2610.37395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Spatial Chromatic Model: Cells, Clusters, Transitions, and Basic Properties

Core definitions and basic properties for Weining Zhu,
*"Code uniqueness of 4-cell connected disjoint clusters in spatial chromatic model"*
(`arXiv:2610.37395v1`).

## Main declarations

- `halfSpaceVote`, `InGeneralPosition`, `chamberCode`: geometric half-plane voting and cellular
  chromatic encoding for a finite point configuration in Euclidean space.
- `chromaticDist`, `clusterCode`, `clusterDist`: $L_1$ chromatic distance between cells and
  componentwise sum chromatic codes of cell clusters.
- `valueTransition`, `locationTransition`: value transitions $TE(a_i, a_j)$ (left swap) and
  location transitions $TL(l_i, l_j)$ (right swap) on cellular permutations.
- `scmAdj`, `scmGraph`, `IsMCCCluster`, `IsMCCDClusters`: cell adjacency ($d(c_1, c_2) = 2$),
  the chromatic adjacency graph, $m$-cell connected ($m$-cc) clusters, and pairwise disjoint
  $m$-cc ($m$-ccd) clusters.
- `property1_adj_dist`, `property1_eq_dist`, `property2_locationTransition_connectivity`:
  fundamental chromatic distance and location-transition invariance properties.

## Source correspondence

- `arXiv:2610.37395v1` (`SCM4CellCode.tex`):
  - Half-plane partitioning and cellular chromatic encoding (Section 2.1, lines 47--68, Fig. 1):
    `halfSpaceVote`, `InGeneralPosition`, `chamberCode`.
  - Base code and cellular chromatic code (Definition 1, lines 83--98): `Equiv.Perm (Fin n)`.
  - Chromatic distance (Definition 2, lines 100--107): `chromaticDist`.
  - Cluster and cluster chromatic code (Definition 3, lines 109--118): `clusterCode`.
  - Value and location transitions (Definition 4, lines 122--126):
    `valueTransition`, `locationTransition`.
  - Neighboring cells, $m$-cc clusters, cell/cluster equality, and $m$-ccd clusters
    (Definitions 5--8, lines 128--144, 162--164):
    `scmAdj`, `scmGraph`, `IsMCCCluster`, `IsMCCDClusters`.
  - Properties 1 and 2 (lines 146--160):
    `property1_adj_dist`, `property1_eq_dist`, `property2_locationTransition_connectivity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37395

section GeometricSCM

/-- Number of entities in `entities` strictly farther from `x` than `entities i` is,
corresponding to the number of bisector half-spaces of color `i` containing `x`. -/
noncomputable def halfSpaceVote {d n : ℕ} (entities : Fin n ↪ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ dist x (entities i) < dist x (entities j)).card

/-- Unfolding lemma for `halfSpaceVote`. -/
lemma halfSpaceVote_def {d n : ℕ} (entities : Fin n ↪ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    halfSpaceVote entities x i =
      (Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ dist x (entities i) < dist x (entities j)).card :=
  rfl

/-- A point `x` lies off all perpendicular bisectors of `entities` when its Euclidean distances
to distinct entities are pairwise distinct. -/
def InGeneralPosition {d n : ℕ} (entities : Fin n ↪ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i j : Fin n, i ≠ j → dist x (entities i) ≠ dist x (entities j)

/-- Unfolding lemma for `InGeneralPosition`. -/
lemma inGeneralPosition_def {d n : ℕ} (entities : Fin n ↪ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    InGeneralPosition entities x ↔
      ∀ i j : Fin n, i ≠ j → dist x (entities i) ≠ dist x (entities j) :=
  Iff.rfl

/-- Every half-space vote is strictly less than `n`. -/
lemma halfSpaceVote_lt {d n : ℕ} (entities : Fin n ↪ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    halfSpaceVote entities x i < n := by
  rw [halfSpaceVote_def]
  have hsub :
      (Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ dist x (entities i) < dist x (entities j)) ⊆
        Finset.univ.erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨hj.1, Finset.mem_univ j⟩
  calc
    (Finset.univ.filter fun j : Fin n ↦ j ≠ i ∧ dist x (entities i) < dist x (entities j)).card ≤
        (Finset.univ.erase i).card := Finset.card_le_card hsub
    _ = n - 1 := by simp
    _ < n := Nat.sub_lt (Fin.pos i) Nat.zero_lt_one

/-- Distinct entities receive distinct half-space vote counts at any general-position point `x`. -/
lemma halfSpaceVote_injective {d n : ℕ} (entities : Fin n ↪ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hx : InGeneralPosition entities x) :
    Function.Injective fun i : Fin n ↦
      (⟨halfSpaceVote entities x i, halfSpaceVote_lt entities x i⟩ : Fin n) := by
  intro i₁ i₂ heq
  by_contra hne
  have hval : halfSpaceVote entities x i₁ = halfSpaceVote entities x i₂ := congrArg Fin.val heq
  rcases lt_or_gt_of_ne (hx i₁ i₂ hne) with hlt | hgt
  · have hsub :
        (Finset.univ.filter fun j : Fin n ↦
          j ≠ i₂ ∧ dist x (entities i₂) < dist x (entities j)) ⊂
        (Finset.univ.filter fun j : Fin n ↦
          j ≠ i₁ ∧ dist x (entities i₁) < dist x (entities j)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨fun hji ↦ by subst hji; linarith, lt_trans hlt hj.2⟩
      · intro hset
        have hmem : i₂ ∈
            Finset.univ.filter fun j : Fin n ↦
              j ≠ i₁ ∧ dist x (entities i₁) < dist x (entities j) := by
          simp [Ne.symm hne, hlt]
        rw [← hset] at hmem
        simp at hmem
    have hlt_card := Finset.card_lt_card hsub
    rw [← halfSpaceVote_def, ← halfSpaceVote_def] at hlt_card
    omega
  · have hsub :
        (Finset.univ.filter fun j : Fin n ↦
          j ≠ i₁ ∧ dist x (entities i₁) < dist x (entities j)) ⊂
        (Finset.univ.filter fun j : Fin n ↦
          j ≠ i₂ ∧ dist x (entities i₂) < dist x (entities j)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨fun hji ↦ by subst hji; linarith, lt_trans hgt hj.2⟩
      · intro hset
        have hmem : i₁ ∈
            Finset.univ.filter fun j : Fin n ↦
              j ≠ i₂ ∧ dist x (entities i₂) < dist x (entities j) := by
          simp [hne, hgt]
        rw [← hset] at hmem
        simp at hmem
    have hlt_card := Finset.card_lt_card hsub
    rw [← halfSpaceVote_def, ← halfSpaceVote_def] at hlt_card
    omega

/-- The cellular chromatic code `Equiv.Perm (Fin n)` of the chamber containing `x` in the
standard SCM generated by `entities`. -/
noncomputable def chamberCode {d n : ℕ} (entities : Fin n ↪ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hx : InGeneralPosition entities x) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i : Fin n ↦ ⟨halfSpaceVote entities x i, halfSpaceVote_lt entities x i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨halfSpaceVote_injective entities x hx, rfl⟩)

/-- Evaluation of `chamberCode` at entity index `i`. -/
@[simp]
lemma chamberCode_apply {d n : ℕ} (entities : Fin n ↪ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hx : InGeneralPosition entities x) (i : Fin n) :
    (chamberCode entities x hx i : ℕ) = halfSpaceVote entities x i :=
  rfl

end GeometricSCM

section CombinatorialSCM

/-- Chromatic distance $d(c_1, c_2) = \sum_{i=0}^{n-1} |a_{1i} - a_{2i}|$ between two cells
represented as permutations of `Fin n`. -/
def chromaticDist {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ))

/-- Unfolding lemma for `chromaticDist`. -/
lemma chromaticDist_def {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n)) :
    chromaticDist c₁ c₂ = ∑ i : Fin n, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) :=
  rfl

/-- Chromatic distance from a cell to itself is `0`. -/
@[simp]
lemma chromaticDist_self {n : ℕ} (c : Equiv.Perm (Fin n)) : chromaticDist c c = 0 := by
  simp [chromaticDist_def]

/-- Symmetry of chromatic distance. -/
lemma chromaticDist_comm {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n)) :
    chromaticDist c₁ c₂ = chromaticDist c₂ c₁ := by
  simp only [chromaticDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- Chromatic distance is `0` if and only if the two cells are equal. -/
lemma chromaticDist_eq_zero_iff {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n)) :
    chromaticDist c₁ c₂ = 0 ↔ c₁ = c₂ := by
  rw [chromaticDist_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rw [Int.natAbs_eq_zero, sub_eq_zero] at hi
    exact Nat.cast_injective hi
  · rintro rfl i _
    simp

/-- Right multiplication by a location permutation preserves chromatic distance. -/
lemma chromaticDist_mul_right {n : ℕ} (c₁ c₂ τ : Equiv.Perm (Fin n)) :
    chromaticDist (c₁ * τ) (c₂ * τ) = chromaticDist c₁ c₂ := by
  simp only [chromaticDist_def, Equiv.Perm.coe_mul, Function.comp_apply]
  exact Equiv.sum_comp τ fun x : Fin n ↦ Int.natAbs ((c₁ x : ℤ) - (c₂ x : ℤ))

/-- Chromatic code of a cluster `z : Finset (Equiv.Perm (Fin n))`, defined as the componentwise
sum of the chromatic codes of its component cells. -/
def clusterCode {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) (i : Fin n) : ℕ :=
  ∑ c ∈ z, (c i : ℕ)

/-- Unfolding lemma for `clusterCode`. -/
lemma clusterCode_def {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) (i : Fin n) :
    clusterCode z i = ∑ c ∈ z, (c i : ℕ) :=
  rfl

/-- Chromatic code of the empty cluster is identically `0`. -/
@[simp]
lemma clusterCode_empty {n : ℕ} (i : Fin n) :
    clusterCode (∅ : Finset (Equiv.Perm (Fin n))) i = 0 := by
  simp [clusterCode_def]

/-- Chromatic code of a singleton cluster `{c}` is `c`. -/
@[simp]
lemma clusterCode_singleton {n : ℕ} (c : Equiv.Perm (Fin n)) (i : Fin n) :
    clusterCode ({c} : Finset (Equiv.Perm (Fin n))) i = (c i : ℕ) := by
  simp [clusterCode_def]

/-- Inserting a fresh cell adds its chromatic code componentwise. -/
lemma clusterCode_insert {n : ℕ} {c : Equiv.Perm (Fin n)} {z : Finset (Equiv.Perm (Fin n))}
    (hc : c ∉ z) (i : Fin n) :
    clusterCode (insert c z) i = (c i : ℕ) + clusterCode z i := by
  simp [clusterCode_def, Finset.sum_insert hc]

/-- Permuting all locations of a cluster by `τ` permutes the coordinates of `clusterCode`. -/
lemma clusterCode_mul_right {n : ℕ} (z : Finset (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    clusterCode (z.map (Equiv.mulRight τ).toEmbedding) i = clusterCode z (τ i) := by
  simp [clusterCode_def]

/-- $L_1$ chromatic distance between two clusters. -/
def clusterDist {n : ℕ} (z₁ z₂ : Finset (Equiv.Perm (Fin n))) : ℕ :=
  ∑ i : Fin n, Int.natAbs ((clusterCode z₁ i : ℤ) - (clusterCode z₂ i : ℤ))

/-- Unfolding lemma for `clusterDist`. -/
lemma clusterDist_def {n : ℕ} (z₁ z₂ : Finset (Equiv.Perm (Fin n))) :
    clusterDist z₁ z₂ = ∑ i : Fin n, Int.natAbs ((clusterCode z₁ i : ℤ) - (clusterCode z₂ i : ℤ)) :=
  rfl

/-- Chromatic distance from a cluster to itself is `0`. -/
@[simp]
lemma clusterDist_self {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) : clusterDist z z = 0 := by
  simp [clusterDist_def]

/-- Chromatic distance between two clusters is `0` iff their chromatic codes are equal. -/
lemma clusterDist_eq_zero_iff {n : ℕ} (z₁ z₂ : Finset (Equiv.Perm (Fin n))) :
    clusterDist z₁ z₂ = 0 ↔ clusterCode z₁ = clusterCode z₂ := by
  rw [clusterDist_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rw [Int.natAbs_eq_zero, sub_eq_zero] at hi
    exact Nat.cast_injective hi
  · intro h i _
    simp [h]

/-- Value transition $c \times TE(u, v)$, swapping subcode values `u` and `v` regardless of
their locations. -/
def valueTransition {n : ℕ} (c : Equiv.Perm (Fin n)) (u v : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap u v * c

/-- Unfolding lemma for `valueTransition`. -/
lemma valueTransition_def {n : ℕ} (c : Equiv.Perm (Fin n)) (u v : Fin n) :
    valueTransition c u v = Equiv.swap u v * c :=
  rfl

/-- Evaluation of `valueTransition c u v` at location `i`. -/
@[simp]
lemma valueTransition_apply {n : ℕ} (c : Equiv.Perm (Fin n)) (u v i : Fin n) :
    valueTransition c u v i = Equiv.swap u v (c i) :=
  rfl

/-- Swapping a value with itself leaves a cell unchanged. -/
@[simp]
lemma valueTransition_self {n : ℕ} (c : Equiv.Perm (Fin n)) (u : Fin n) :
    valueTransition c u u = c := by
  ext i
  simp [valueTransition_def]

/-- Value transition is involutive. -/
lemma valueTransition_involutive {n : ℕ} (c : Equiv.Perm (Fin n)) (u v : Fin n) :
    valueTransition (valueTransition c u v) u v = c := by
  ext i
  simp

/-- Value transitions commute with right location permutations. -/
lemma valueTransition_mul_right {n : ℕ} (c τ : Equiv.Perm (Fin n)) (u v : Fin n) :
    valueTransition (c * τ) u v = valueTransition c u v * τ := by
  ext i
  simp

/-- Location transition $c \times TL(l_i, l_j)$, swapping the subcodes at locations `i` and `j`
regardless of their values. -/
def locationTransition {n : ℕ} (c : Equiv.Perm (Fin n)) (i j : Fin n) : Equiv.Perm (Fin n) :=
  c * Equiv.swap i j

/-- Unfolding lemma for `locationTransition`. -/
lemma locationTransition_def {n : ℕ} (c : Equiv.Perm (Fin n)) (i j : Fin n) :
    locationTransition c i j = c * Equiv.swap i j :=
  rfl

/-- Evaluation of `locationTransition c i j` at location `k`. -/
@[simp]
lemma locationTransition_apply {n : ℕ} (c : Equiv.Perm (Fin n)) (i j k : Fin n) :
    locationTransition c i j k = c (Equiv.swap i j k) :=
  rfl

/-- Swapping a location with itself leaves a cell unchanged. -/
@[simp]
lemma locationTransition_self {n : ℕ} (c : Equiv.Perm (Fin n)) (i : Fin n) :
    locationTransition c i i = c := by
  ext k
  simp [locationTransition_def]

/-- Location transition is involutive. -/
lemma locationTransition_involutive {n : ℕ} (c : Equiv.Perm (Fin n)) (i j : Fin n) :
    locationTransition (locationTransition c i j) i j = c := by
  ext k
  simp

/-- Every value transition $TE(u, v)$ on `c` equals the location transition
$TL(c^{-1}(u), c^{-1}(v))$. -/
lemma valueTransition_eq_locationTransition {n : ℕ} (c : Equiv.Perm (Fin n)) (u v : Fin n) :
    valueTransition c u v = locationTransition c (c.symm u) (c.symm v) := by
  ext k
  simp only [valueTransition_apply, locationTransition_apply]
  by_cases hk1 : k = c.symm u
  · subst hk1
    simp
  · by_cases hk2 : k = c.symm v
    · subst hk2
      simp
    · have hck1 : c k ≠ u := fun h ↦ hk1 (c.injective (h.trans (c.apply_symm_apply u).symm))
      have hck2 : c k ≠ v := fun h ↦ hk2 (c.injective (h.trans (c.apply_symm_apply v).symm))
      rw [Equiv.swap_apply_of_ne_of_ne hck1 hck2, Equiv.swap_apply_of_ne_of_ne hk1 hk2]

/-- Adjacency ($c_1 \leftrightarrow c_2$) of two cells in the standard SCM: `c₂` is obtained
from `c₁` by swapping two consecutive subcode values `a` and `a + 1`. -/
def scmAdj {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (a : ℕ) (ha : a + 1 < n),
    c₂ = valueTransition c₁ ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a + 1, ha⟩

/-- Unfolding lemma for `scmAdj`. -/
lemma scmAdj_def {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n)) :
    scmAdj c₁ c₂ ↔
      ∃ (a : ℕ) (ha : a + 1 < n),
        c₂ = valueTransition c₁ ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a + 1, ha⟩ :=
  Iff.rfl

/-- Symmetry of cell adjacency. -/
lemma scmAdj_symm {n : ℕ} {c₁ c₂ : Equiv.Perm (Fin n)} (h : scmAdj c₁ c₂) :
    scmAdj c₂ c₁ := by
  rcases h with ⟨a, ha, rfl⟩
  exact ⟨a, ha, (valueTransition_involutive c₁ _ _).symm⟩

/-- Irreflexivity of cell adjacency. -/
lemma scmAdj_irrefl {n : ℕ} (c : Equiv.Perm (Fin n)) : ¬ scmAdj c c := by
  rintro ⟨a, ha, h⟩
  have hval := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ (c.symm ⟨a, Nat.lt_of_succ_lt ha⟩)) h
  simp only [valueTransition_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at hval
  have hne : (⟨a + 1, ha⟩ : Fin n) ≠ ⟨a, Nat.lt_of_succ_lt ha⟩ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  exact hne hval.symm

/-- Right multiplication by any location permutation preserves `scmAdj`. -/
lemma scmAdj_mul_right {n : ℕ} (c₁ c₂ τ : Equiv.Perm (Fin n)) :
    scmAdj (c₁ * τ) (c₂ * τ) ↔ scmAdj c₁ c₂ := by
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    rw [valueTransition_mul_right] at h
    exact mul_right_cancel h
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (valueTransition_mul_right c₁ τ _ _).symm⟩

/-- Property 1 (forward direction): adjacent cells have chromatic distance `2`. -/
lemma chromaticDist_eq_two_of_scmAdj {n : ℕ} {c₁ c₂ : Equiv.Perm (Fin n)} (h : scmAdj c₁ c₂) :
    chromaticDist c₁ c₂ = 2 := by
  rcases h with ⟨a, ha, rfl⟩
  let u : Fin n := ⟨a, Nat.lt_of_succ_lt ha⟩
  let v : Fin n := ⟨a + 1, ha⟩
  let iu : Fin n := c₁.symm u
  let iv : Fin n := c₁.symm v
  have hiu : c₁ iu = u := c₁.apply_symm_apply u
  have hiv : c₁ iv = v := c₁.apply_symm_apply v
  have hiuv : iu ≠ iv := by
    intro heq
    have := congrArg c₁ heq
    rw [hiu, hiv] at this
    have := congrArg Fin.val this
    dsimp [u, v] at this
    omega
  rw [chromaticDist_def]
  have hsum :
      (∑ i : Fin n, Int.natAbs ((c₁ i : ℤ) - (valueTransition c₁ u v i : ℤ))) =
        Int.natAbs ((c₁ iu : ℤ) - (valueTransition c₁ u v iu : ℤ)) +
          Int.natAbs ((c₁ iv : ℤ) - (valueTransition c₁ u v iv : ℤ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iu)]
    have hiv_mem : iv ∈ Finset.univ.erase iu :=
      Finset.mem_erase.mpr ⟨hiuv.symm, Finset.mem_univ iv⟩
    rw [← Finset.add_sum_erase _ _ hiv_mem]
    have hrest :
        (∑ i ∈ (Finset.univ.erase iu).erase iv,
          Int.natAbs ((c₁ i : ℤ) - (valueTransition c₁ u v i : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_erase] at hi
      have hne_u : c₁ i ≠ u := fun hci ↦ hi.2.1 (c₁.injective (hci.trans hiu.symm))
      have hne_v : c₁ i ≠ v := fun hci ↦ hi.1 (c₁.injective (hci.trans hiv.symm))
      simp [valueTransition_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
    rw [hrest, add_zero]
  rw [hsum, valueTransition_apply, valueTransition_apply, hiu, hiv,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  dsimp [u, v]
  omega

private lemma perm_sum_int_sub_eq_zero {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ((c₁ i : ℤ) - (c₂ i : ℤ))) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin n, (c₁ i : ℤ)) = ∑ i : Fin n, (i : ℤ) :=
    Equiv.sum_comp c₁ fun i : Fin n ↦ (i : ℤ)
  have h2 : (∑ i : Fin n, (c₂ i : ℤ)) = ∑ i : Fin n, (i : ℤ) :=
    Equiv.sum_comp c₂ fun i : Fin n ↦ (i : ℤ)
  rw [h1, h2, sub_self]

/-- Two cellular permutations have chromatic distance `2` if and only if they are adjacent
via a single adjacent value transition $TE(a, a+1)$. -/
theorem scmAdj_iff_chromaticDist_eq_two {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n)) :
    scmAdj c₁ c₂ ↔ chromaticDist c₁ c₂ = 2 := by
  refine ⟨chromaticDist_eq_two_of_scmAdj, fun hdist ↦ ?_⟩
  let S := Finset.univ.filter fun i : Fin n ↦ c₁ i ≠ c₂ i
  have hpos : ∀ i ∈ S, 1 ≤ Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : (c₁ i : ℤ) ≠ (c₂ i : ℤ) := fun h ↦ hi (Fin.ext (Nat.cast_injective h))
    omega
  have hsumS :
      (∑ i ∈ S, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ))) = 2 := by
    rw [← hdist, chromaticDist_def]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiS
    simp [hiS]
  have hcard_le : S.card ≤ 2 := by
    have hle := Finset.sum_le_sum hpos
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
    omega
  have hsum_zero : (∑ i ∈ S, ((c₁ i : ℤ) - (c₂ i : ℤ))) = 0 := by
    rw [← perm_sum_int_sub_eq_zero c₁ c₂]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiS
    simp [hiS]
  have hcard_eq : S.card = 2 := by
    interval_cases hsc : S.card
    · rw [Finset.card_eq_zero] at hsc
      simp [hsc] at hsumS
    · rw [Finset.card_eq_one] at hsc
      rcases hsc with ⟨i, hi⟩
      rw [hi, Finset.sum_singleton] at hsum_zero hsumS
      omega
    · rfl
  rcases Finset.card_eq_two.mp hcard_eq with ⟨i, j, hij, hSij⟩
  have hi_ne : c₁ i ≠ c₂ i := by
    have : i ∈ S := hSij ▸ Finset.mem_insert_self i {j}
    simpa [S] using this
  have hj_ne : c₁ j ≠ c₂ j := by
    have : j ∈ S := hSij ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    simpa [S] using this
  have houtside : ∀ k : Fin n, k ≠ i → k ≠ j → c₁ k = c₂ k := by
    intro k hki hkj
    by_contra hne
    have hkS : k ∈ S := by simp [S, hne]
    rw [hSij] at hkS
    simp [hki, hkj] at hkS
  have hc2i_eq : c₂ i = c₁ j := by
    have hpre : c₁ (c₁.symm (c₂ i)) = c₂ i := c₁.apply_symm_apply _
    have hloc : c₁.symm (c₂ i) = i ∨ c₁.symm (c₂ i) = j := by
      by_contra hnot
      push Not at hnot
      have heq := houtside (c₁.symm (c₂ i)) hnot.1 hnot.2
      rw [hpre] at heq
      exact hnot.1 (c₂.injective heq).symm
    rcases hloc with h1 | h2
    · exfalso
      have := congrArg c₁ h1
      rw [hpre] at this
      exact hi_ne this.symm
    · rw [← h2, hpre]
  have hc2j_eq : c₂ j = c₁ i := by
    have hpre : c₁ (c₁.symm (c₂ j)) = c₂ j := c₁.apply_symm_apply _
    have hloc : c₁.symm (c₂ j) = i ∨ c₁.symm (c₂ j) = j := by
      by_contra hnot
      push Not at hnot
      have heq := houtside (c₁.symm (c₂ j)) hnot.1 hnot.2
      rw [hpre] at heq
      exact hnot.2 (c₂.injective heq).symm
    rcases hloc with h1 | h2
    · rw [← h1, hpre]
    · exfalso
      have := congrArg c₁ h2
      rw [hpre] at this
      exact hj_ne this.symm
  rw [hSij, Finset.sum_pair hij] at hsumS
  have habs_i : 1 ≤ Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) :=
    hpos i (hSij ▸ Finset.mem_insert_self i {j})
  have habs_j : 1 ≤ Int.natAbs ((c₁ j : ℤ) - (c₂ j : ℤ)) :=
    hpos j (hSij ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  have habs1 : Int.natAbs ((c₁ i : ℤ) - (c₁ j : ℤ)) = 1 := by
    rw [← hc2i_eq]
    omega
  have hc2_swap : c₂ = Equiv.swap (c₁ i) (c₁ j) * c₁ := by
    ext k
    by_cases hki : k = i
    · subst hki
      simp [hc2i_eq]
    · by_cases hkj : k = j
      · subst hkj
        simp [hc2j_eq]
      · have hne_ci : c₁ k ≠ c₁ i := fun h ↦ hki (c₁.injective h)
        have hne_cj : c₁ k ≠ c₁ j := fun h ↦ hkj (c₁.injective h)
        rw [← houtside k hki hkj]
        simp [Equiv.swap_apply_of_ne_of_ne hne_ci hne_cj]
  have hdiff : (c₁ i : ℤ) - (c₁ j : ℤ) = 1 ∨ (c₁ i : ℤ) - (c₁ j : ℤ) = -1 := by
    omega
  rcases hdiff with h1 | h2
  · have ha_lt : (c₁ j : ℕ) + 1 < n := by
      have : (c₁ i : ℕ) = (c₁ j : ℕ) + 1 := by omega
      rw [← this]
      exact (c₁ i).isLt
    have hu : (⟨(c₁ j : ℕ), Nat.lt_of_succ_lt ha_lt⟩ : Fin n) = c₁ j := Fin.ext rfl
    have hv : (⟨(c₁ j : ℕ) + 1, ha_lt⟩ : Fin n) = c₁ i := by
      ext
      dsimp
      omega
    refine ⟨(c₁ j : ℕ), ha_lt, ?_⟩
    rw [valueTransition_def, hu, hv, Equiv.swap_comm, hc2_swap]
  · have ha_lt : (c₁ i : ℕ) + 1 < n := by
      have : (c₁ j : ℕ) = (c₁ i : ℕ) + 1 := by omega
      rw [← this]
      exact (c₁ j).isLt
    have hu : (⟨(c₁ i : ℕ), Nat.lt_of_succ_lt ha_lt⟩ : Fin n) = c₁ i := Fin.ext rfl
    have hv : (⟨(c₁ i : ℕ) + 1, ha_lt⟩ : Fin n) = c₁ j := by
      ext
      dsimp
      omega
    refine ⟨(c₁ i : ℕ), ha_lt, ?_⟩
    rw [valueTransition_def, hu, hv, hc2_swap]

/-- The chromatic adjacency graph `scmGraph n` on cellular permutations `Equiv.Perm (Fin n)`. -/
def scmGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) where
  Adj := scmAdj
  symm := ⟨fun _ _ h ↦ scmAdj_symm h⟩
  loopless := ⟨fun c h ↦ scmAdj_irrefl c h⟩

/-- Evaluation lemma for adjacency in `scmGraph n`. -/
@[simp]
lemma scmGraph_adj {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n)) :
    (scmGraph n).Adj c₁ c₂ ↔ scmAdj c₁ c₂ :=
  Iff.rfl

/-- Adjacent cells in `scmGraph n` have opposite permutation signs. -/
lemma scmGraph_sign_neg {n : ℕ} {c₁ c₂ : Equiv.Perm (Fin n)} (h : (scmGraph n).Adj c₁ c₂) :
    Equiv.Perm.sign c₂ = -Equiv.Perm.sign c₁ := by
  rcases h with ⟨a, ha, rfl⟩
  rw [valueTransition_def, map_mul, Equiv.Perm.sign_swap]
  · simp
  · intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega

/-- `scmGraph n` is triangle-free (no three cells form a 3-cycle, excluding bell-type 4-cc
clusters). -/
theorem scmGraph_no_triangle {n : ℕ} (c₁ c₂ c₃ : Equiv.Perm (Fin n)) :
    ¬ ((scmGraph n).Adj c₁ c₂ ∧ (scmGraph n).Adj c₂ c₃ ∧ (scmGraph n).Adj c₃ c₁) := by
  rintro ⟨h12, h23, h31⟩
  have s12 := scmGraph_sign_neg h12
  have s23 := scmGraph_sign_neg h23
  have s31 := scmGraph_sign_neg h31
  rw [s12, neg_neg] at s23
  rw [s23] at s31
  have hunit := Units.ext_iff.mp s31
  have hne : ((Equiv.Perm.sign c₁ : ℤˣ) : ℤ) ≠ 0 := Units.ne_zero _
  simp only [Units.val_neg] at hunit
  omega

/-- An $m$-cell connected ($m$-cc) cluster: a set `z` of `m` cells whose induced subgraph in
`scmGraph n` is connected. -/
def IsMCCCluster {n : ℕ} (m : ℕ) (z : Finset (Equiv.Perm (Fin n))) : Prop :=
  z.card = m ∧ ((scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))).Connected

/-- Unfolding lemma for `IsMCCCluster`. -/
lemma isMCCCluster_def {n : ℕ} (m : ℕ) (z : Finset (Equiv.Perm (Fin n))) :
    IsMCCCluster m z ↔
      z.card = m ∧ ((scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))).Connected :=
  Iff.rfl

/-- Every $m$-cc cluster is nonempty. -/
lemma isMCCCluster_nonempty {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))} (hz : IsMCCCluster m z) :
    z.Nonempty := by
  rcases hz.2.nonempty with ⟨⟨c, hc⟩⟩
  exact ⟨c, hc⟩

/-- Applying the same location permutation `τ` to all component cells preserves `IsMCCCluster`. -/
lemma isMCCCluster_map_mulRight {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster m z) (τ : Equiv.Perm (Fin n)) :
    IsMCCCluster m (z.map (Equiv.mulRight τ).toEmbedding) := by
  refine ⟨by simpa using hz.1, ?_⟩
  let e : (z : Set (Equiv.Perm (Fin n))) ≃
      ((z.map (Equiv.mulRight τ).toEmbedding : Finset (Equiv.Perm (Fin n))) :
        Set (Equiv.Perm (Fin n))) :=
    { toFun := fun x ↦ ⟨x.1 * τ, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦
        ⟨y.1 * τ⁻¹, by
          rcases Finset.mem_map.mp (Finset.mem_coe.mp y.2) with ⟨c, hc, hceq⟩
          change c * τ = y.1 at hceq
          rw [← hceq, mul_inv_cancel_right]
          exact hc⟩
      left_inv := fun x ↦ Subtype.ext (mul_inv_cancel_right x.1 τ)
      right_inv := fun y ↦ Subtype.ext (inv_mul_cancel_right y.1 τ) }
  let iso : ((scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))) ≃g
      ((scmGraph n).induce
        ((z.map (Equiv.mulRight τ).toEmbedding : Finset (Equiv.Perm (Fin n))) :
          Set (Equiv.Perm (Fin n)))) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        exact scmAdj_mul_right x.1 y.1 τ }
  exact iso.connected_iff.mp hz.2

/-- Applying the same location transition $TL(l_i, l_j)$ to all component cells preserves
`IsMCCCluster`. -/
lemma isMCCCluster_locationTransition {n m : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster m z) (i j : Fin n) :
    IsMCCCluster m (z.map (Equiv.mulRight (Equiv.swap i j)).toEmbedding) :=
  isMCCCluster_map_mulRight hz (Equiv.swap i j)

/-- A 2-element connected cluster has adjacent elements. -/
lemma scmAdj_of_isMCCCluster_pair {n : ℕ} {c₁ c₂ : Equiv.Perm (Fin n)}
    (h : IsMCCCluster 2 ({c₁, c₂} : Finset (Equiv.Perm (Fin n)))) :
    scmAdj c₁ c₂ := by
  have hne : c₁ ≠ c₂ := by
    rintro rfl
    have hc : ({c₁, c₁} : Finset (Equiv.Perm (Fin n))).card = 2 := h.1
    simp at hc
  rcases h.2.preconnected ⟨c₁, by simp⟩ ⟨c₂, by simp⟩ with ⟨p⟩
  cases p with
  | nil => exact absurd rfl hne
  | @cons u v w huv p' =>
    have hv_eq : v = ⟨c₂, by simp⟩ := by
      rcases v with ⟨v₀, hv₀⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv₀
      rcases hv₀ with rfl | rfl
      · exact absurd huv (scmAdj_irrefl _)
      · rfl
    subst hv_eq
    exact huv

/-- A chain of 4 distinct pairwise-adjacent cells forms a 4-cc cluster. -/
lemma isMCCCluster_of_chain4 {n : ℕ} {c₀ c₁ c₂ c₃ : Equiv.Perm (Fin n)}
    (hcard : ({c₀, c₁, c₂, c₃} : Finset (Equiv.Perm (Fin n))).card = 4)
    (h01 : scmAdj c₀ c₁) (h12 : scmAdj c₁ c₂) (h23 : scmAdj c₂ c₃) :
    IsMCCCluster 4 ({c₀, c₁, c₂, c₃} : Finset (Equiv.Perm (Fin n))) := by
  refine ⟨hcard, ?_⟩
  let z : Finset (Equiv.Perm (Fin n)) := {c₀, c₁, c₂, c₃}
  let G := (scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))
  let v₀ : (z : Set (Equiv.Perm (Fin n))) := ⟨c₀, by simp [z]⟩
  let v₁ : (z : Set (Equiv.Perm (Fin n))) := ⟨c₁, by simp [z]⟩
  let v₂ : (z : Set (Equiv.Perm (Fin n))) := ⟨c₂, by simp [z]⟩
  let v₃ : (z : Set (Equiv.Perm (Fin n))) := ⟨c₃, by simp [z]⟩
  have r01 : G.Reachable v₀ v₁ := SimpleGraph.Adj.reachable h01
  have r12 : G.Reachable v₁ v₂ := SimpleGraph.Adj.reachable h12
  have r23 : G.Reachable v₂ v₃ := SimpleGraph.Adj.reachable h23
  have hr0 : ∀ x : (z : Set (Equiv.Perm (Fin n))), G.Reachable v₀ x := by
    rintro ⟨x, hx⟩
    simp only [z, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl v₀
    · exact r01
    · exact r01.trans r12
    · exact (r01.trans r12).trans r23
  exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩

/-- A pair of $m$-cell connected disjoint ($m$-ccd) clusters. -/
def IsMCCDClusters {n : ℕ} (m : ℕ) (z₁ z₂ : Finset (Equiv.Perm (Fin n))) : Prop :=
  IsMCCCluster m z₁ ∧ IsMCCCluster m z₂ ∧ Disjoint z₁ z₂

/-- Unfolding lemma for `IsMCCDClusters`. -/
lemma isMCCDClusters_def {n : ℕ} (m : ℕ) (z₁ z₂ : Finset (Equiv.Perm (Fin n))) :
    IsMCCDClusters m z₁ z₂ ↔ IsMCCCluster m z₁ ∧ IsMCCCluster m z₂ ∧ Disjoint z₁ z₂ :=
  Iff.rfl

/-- Symmetry of `IsMCCDClusters`. -/
lemma isMCCDClusters_symm {n m : ℕ} {z₁ z₂ : Finset (Equiv.Perm (Fin n))}
    (h : IsMCCDClusters m z₁ z₂) : IsMCCDClusters m z₂ z₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

section Properties12

/-- **Property 1** (part 1): the chromatic distance between two connected cells is `2`. -/
theorem property1_adj_dist {n : ℕ} {c₁ c₂ : Equiv.Perm (Fin n)} (h : scmAdj c₁ c₂) :
    chromaticDist c₁ c₂ = 2 :=
  chromaticDist_eq_two_of_scmAdj h

/-- **Property 1** (part 2): the chromatic distance between equal cells or equal clusters is `0`. -/
theorem property1_eq_dist {n : ℕ} {c₁ c₂ : Equiv.Perm (Fin n)}
    {z₁ z₂ : Finset (Equiv.Perm (Fin n))} (hc : c₁ = c₂) (hz : z₁ = z₂) :
    chromaticDist c₁ c₂ = 0 ∧ clusterDist z₁ z₂ = 0 := by
  subst hc
  subst hz
  exact ⟨chromaticDist_self c₁, clusterDist_self z₁⟩

/-- **Property 2**: applying the same location transition $TL(l_i, l_j)$ to two cells preserves
both adjacency and non-adjacency. -/
theorem property2_locationTransition_connectivity {n : ℕ} (c₁ c₂ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    scmAdj (locationTransition c₁ i j) (locationTransition c₂ i j) ↔ scmAdj c₁ c₂ :=
  scmAdj_mul_right c₁ c₂ (Equiv.swap i j)

end Properties12

end CombinatorialSCM

end Papers.arxiv_2610_37395
