module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lenzen, Lena Weis, "Tropical
   $k$-means clustering for phylogenetic trees", arXiv:2602.24095,
   https://arxiv.org/abs/2602.24095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24095.CoarseType
public import Papers.arxiv_2602_24095.TropicalKMeans

/-!
# Coarse-Type Tree Clustering and Partition Loss Upper Bound

Formalizes the coarse-type cluster partition `coarseTypeClusters` on `TropicalTorus (TaxonPair X)`,
its `Finpartition` and fiber characterization, and Claim 1 of `thm:tropicalk-means` bounding the
coarse-type clustering loss from Fabian Lenzen and Lena Weis, "Tropical $k$-means clustering for
phylogenetic trees" (`arXiv:2602.24095`, 2026).

## Main declarations

- `Papers.arxiv_2602_24095.isWellBoundedBinaryTreeSet`,
  `Papers.arxiv_2602_24095.torusCoarseType`,
  `Papers.arxiv_2602_24095.coarseTypeClusters`,
  `Papers.arxiv_2602_24095.coarseTypeClusters_finpartition`,
  `Papers.arxiv_2602_24095.coarseTypeClusters_fiber_spec`,
  `Papers.arxiv_2602_24095.isWellBoundedBinaryTreeSet_image_treeVec`.
- `Papers.arxiv_2602_24095.coarseTypeClusters_tropPartitionLoss_le`.

## Source correspondence

- `notes.tex` (`arXiv:2602.24095`, L1293–1324): setup and Claim 1 of `thm:tropicalk-means`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_24095

open PhylogeneticTree Tropical ProbabilityTheory

/-! ### Coarse-Type Tree Datasets and Ground-Truth Clustering -/

section CoarseTypeClustering

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A finite subset `S` of `TropicalTorus (TaxonPair X)` is a well-bounded binary tree set with
depth bounds `[ω, Ω]` if every point of `S` is `treeVec t` for a binary equidistant tree `t`
satisfying `ω ≤ t.minInnerDepth` and `t.maxInnerDepth ≤ Ω`. -/
def isWellBoundedBinaryTreeSet (ω Ω : ℝ) (S : Finset (TropicalTorus (TaxonPair X))) : Prop :=
  ∀ q ∈ S, ∃ t : CladeEquidistantTree X,
    treeVec t = q ∧ t.IsBinary ∧ ω ≤ t.minInnerDepth ∧ t.maxInnerDepth ≤ Ω

theorem isWellBoundedBinaryTreeSet_def (ω Ω : ℝ) (S : Finset (TropicalTorus (TaxonPair X))) :
    isWellBoundedBinaryTreeSet ω Ω S = (∀ q ∈ S, ∃ t : CladeEquidistantTree X,
      treeVec t = q ∧ t.IsBinary ∧ ω ≤ t.minInnerDepth ∧ t.maxInnerDepth ≤ Ω) := by rfl

@[simp, grind =] theorem isWellBoundedBinaryTreeSet_iff {ω Ω : ℝ}
    {S : Finset (TropicalTorus (TaxonPair X))} :
    isWellBoundedBinaryTreeSet ω Ω S ↔ ∀ q ∈ S, ∃ t : CladeEquidistantTree X,
      treeVec t = q ∧ t.IsBinary ∧ ω ≤ t.minInnerDepth ∧ t.maxInnerDepth ≤ Ω := Iff.rfl

/-- Canonical coarse type of a point `q : TropicalTorus (TaxonPair X)`: when `q ∈ bergmanFanKN X`,
selects the coarse type of the canonical `ofThreePoint` tree representing `q` (which agrees with
`t.coarseType` for every `t` with `treeVec t = q` if `2 ≤ Fintype.card X`); else `∅`. -/
noncomputable def torusCoarseType (q : TropicalTorus (TaxonPair X)) : Finset (Finset X) := by
  classical
  exact if hq : q ∈ bergmanFanKN X then
    (@CladeEquidistantTree.ofThreePoint X _ _ (mem_bergmanFanKN_iff.mp hq).1
      (pairDist (Classical.choose (mem_bergmanFanKN_iff.mp hq).2))
      (Classical.choose_spec (mem_bergmanFanKN_iff.mp hq).2).2).coarseType
  else ∅

theorem torusCoarseType_def (q : TropicalTorus (TaxonPair X)) :
    torusCoarseType q = by
      classical
      exact if hq : q ∈ bergmanFanKN X then
        (@CladeEquidistantTree.ofThreePoint X _ _ (mem_bergmanFanKN_iff.mp hq).1
          (pairDist (Classical.choose (mem_bergmanFanKN_iff.mp hq).2))
          (Classical.choose_spec (mem_bergmanFanKN_iff.mp hq).2).2).coarseType
      else ∅ := by rfl

@[simp] theorem torusCoarseType_treeVec (hcard : 2 ≤ Fintype.card X)
    (t : CladeEquidistantTree X) : torusCoarseType (treeVec t) = t.coarseType := by
  classical
  have hmem : treeVec t ∈ bergmanFanKN X := by rw [bergmanFanKN_def]; exact Set.mem_range_self t
  rw [torusCoarseType_def, dite_eq_left hmem]
  let hne : Nonempty X := (mem_bergmanFanKN_iff.mp hmem).1
  have hx := Classical.choose_spec (mem_bergmanFanKN_iff.mp hmem).2
  let t' := @CladeEquidistantTree.ofThreePoint X _ _ hne
    (pairDist (Classical.choose (mem_bergmanFanKN_iff.mp hmem).2)) hx.2
  have ht' : treeVec t' = treeVec t := by
    rw [treeVec_def, @CladeEquidistantTree.ofThreePoint_treeDist X _ _ hne, treePairDist_pairDist]
    exact hx.1
  obtain ⟨_, hlam⟩ := (treeVec_eq_iff hcard t' t).mp ht'
  change t'.coarseType = t.coarseType; rw [← hlam, t'.shiftHeight_coarseType]

/-- Ground-truth partition of `S : Finset (TropicalTorus (TaxonPair X))` into nonempty fibers
of `torusCoarseType`. -/
noncomputable def coarseTypeClusters (S : Finset (TropicalTorus (TaxonPair X))) :
    Finset (Finset (TropicalTorus (TaxonPair X))) := by
  classical exact (S.image torusCoarseType).image fun P ↦ S.filter fun q ↦ torusCoarseType q = P

theorem coarseTypeClusters_def (S : Finset (TropicalTorus (TaxonPair X))) :
    coarseTypeClusters S = by
      classical
      exact (S.image torusCoarseType).image fun P ↦ S.filter fun q ↦ torusCoarseType q = P := by
  rfl

@[simp] theorem mem_coarseTypeClusters_iff {S : Finset (TropicalTorus (TaxonPair X))}
    {C : Finset (TropicalTorus (TaxonPair X))} :
    C ∈ coarseTypeClusters S ↔
      ∃ q ∈ S, C = S.filter fun s ↦ torusCoarseType s = torusCoarseType q := by
  classical
  rw [coarseTypeClusters_def, Finset.mem_image]
  exact ⟨fun ⟨_, hP, hC⟩ ↦ let ⟨q, hq, e⟩ := Finset.mem_image.mp hP; ⟨q, hq, hC ▸ e ▸ rfl⟩,
    fun ⟨q, hq, hC⟩ ↦ ⟨torusCoarseType q, Finset.mem_image_of_mem _ hq, hC.symm⟩⟩

/-- Every cluster in `coarseTypeClusters S` is nonempty. -/
theorem coarseTypeClusters_nonempty_of_mem {S C : Finset (TropicalTorus (TaxonPair X))}
    (hC : C ∈ coarseTypeClusters S) : C.Nonempty := by
  classical obtain ⟨q, hq, rfl⟩ := mem_coarseTypeClusters_iff.mp hC
  exact ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩

/-- When `S.Nonempty`, `coarseTypeClusters S` is nonempty. -/
theorem coarseTypeClusters_nonempty {S : Finset (TropicalTorus (TaxonPair X))}
    (hS : S.Nonempty) : (coarseTypeClusters S).Nonempty := by
  classical obtain ⟨q, hq⟩ := hS; exact ⟨_, mem_coarseTypeClusters_iff.mpr ⟨q, hq, rfl⟩⟩

/-- Every cluster in `coarseTypeClusters S` is a subset of `S`. -/
theorem subset_of_mem_coarseTypeClusters {S C : Finset (TropicalTorus (TaxonPair X))}
    (hC : C ∈ coarseTypeClusters S) : C ⊆ S := by
  classical obtain ⟨_, _, rfl⟩ := mem_coarseTypeClusters_iff.mp hC; exact Finset.filter_subset _ S

/-- `coarseTypeClusters S` is pairwise disjoint. -/
theorem pairwiseDisjoint_coarseTypeClusters (S : Finset (TropicalTorus (TaxonPair X))) :
    (coarseTypeClusters S : Set (Finset (TropicalTorus (TaxonPair X)))).PairwiseDisjoint id := by
  classical
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨_, _, rfl⟩ := mem_coarseTypeClusters_iff.mp hC₁
  obtain ⟨_, _, rfl⟩ := mem_coarseTypeClusters_iff.mp hC₂
  rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]; intro x hx₁ hx₂
  simp only [Finset.mem_filter] at hx₁ hx₂
  exact hne (Finset.filter_congr fun _ _ ↦ by rw [← hx₁.2, hx₂.2])

/-- The union of `coarseTypeClusters S` equals `S`. -/
theorem biUnion_coarseTypeClusters (S : Finset (TropicalTorus (TaxonPair X))) :
    (by classical exact (coarseTypeClusters S).biUnion id) = S := by
  classical
  ext x; rw [Finset.mem_biUnion]
  exact ⟨fun ⟨_, hC, hxC⟩ ↦ subset_of_mem_coarseTypeClusters hC hxC, fun hxS ↦
    ⟨S.filter fun s ↦ torusCoarseType s = torusCoarseType x,
      mem_coarseTypeClusters_iff.mpr ⟨x, hxS, rfl⟩, Finset.mem_filter.mpr ⟨hxS, rfl⟩⟩⟩

/-- `coarseTypeClusters S` sums in cardinality to `S.card`. -/
theorem sum_card_coarseTypeClusters (S : Finset (TropicalTorus (TaxonPair X))) :
    ∑ C ∈ coarseTypeClusters S, C.card = S.card := by
  classical
  have h := Finset.card_biUnion (s := coarseTypeClusters S) (t := id)
    (pairwiseDisjoint_coarseTypeClusters S)
  rw [biUnion_coarseTypeClusters] at h; simpa only [id_eq] using h.symm

/-- `coarseTypeClusters S` forms a `Finpartition S` (using classical decidable equality). -/
noncomputable def coarseTypeClusters_finpartition (S : Finset (TropicalTorus (TaxonPair X))) :
    @Finpartition (Finset (TropicalTorus (TaxonPair X)))
      (by classical exact inferInstance) (by classical exact inferInstance) S := by
  classical
  exact
    { parts := coarseTypeClusters S
      supIndep := (pairwiseDisjoint_coarseTypeClusters S).supIndep
      sup_parts := by rw [Finset.sup_eq_biUnion]; exact biUnion_coarseTypeClusters S
      bot_notMem := fun hb ↦ Finset.not_nonempty_empty (coarseTypeClusters_nonempty_of_mem hb) }

/-- On `S ⊆ bergmanFanKN X` with `2 ≤ Fintype.card X`, each `C ∈ coarseTypeClusters S` lies in
`coarseTypeCone P` for a single coarse type `P`, and two points `treeVec t₁, treeVec t₂ ∈ S`
lie in the same cluster iff `t₁.coarseType = t₂.coarseType`. -/
theorem coarseTypeClusters_fiber_spec (hcard : 2 ≤ Fintype.card X)
    {S : Finset (TropicalTorus (TaxonPair X))}
    (hSub : (S : Set (TropicalTorus (TaxonPair X))) ⊆ bergmanFanKN X) :
    (∀ C ∈ coarseTypeClusters S, ∃ P : Finset (Finset X),
      (C : Set (TropicalTorus (TaxonPair X))) ⊆ coarseTypeCone P ∧
      ∀ t : CladeEquidistantTree X, treeVec t ∈ C → t.coarseType = P) ∧
    (∀ t₁ t₂ : CladeEquidistantTree X, treeVec t₁ ∈ S → treeVec t₂ ∈ S →
      ((∃ C ∈ coarseTypeClusters S, treeVec t₁ ∈ C ∧ treeVec t₂ ∈ C) ↔
        t₁.coarseType = t₂.coarseType)) := by
  classical
  refine ⟨fun C hC ↦ ?_, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  · obtain ⟨q, _, rfl⟩ := mem_coarseTypeClusters_iff.mp hC
    refine ⟨torusCoarseType q, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hs
      have hbf := hSub hs.1; rw [bergmanFanKN_def] at hbf; obtain ⟨t, rfl⟩ := hbf
      rw [treeVec_mem_coarseTypeCone_iff hcard, ← torusCoarseType_treeVec hcard t, hs.2]
    · rw [Finset.mem_filter] at ht; rw [← torusCoarseType_treeVec hcard t, ht.2]
  · refine ⟨fun ⟨C, hC, h1, h2⟩ ↦ ?_, fun hct ↦ ?_⟩
    · obtain ⟨_, _, rfl⟩ := mem_coarseTypeClusters_iff.mp hC; rw [Finset.mem_filter] at h1 h2
      rw [← torusCoarseType_treeVec hcard t₁, ← torusCoarseType_treeVec hcard t₂, h1.2, h2.2]
    · refine ⟨S.filter fun s ↦ torusCoarseType s = torusCoarseType (treeVec t₁),
        mem_coarseTypeClusters_iff.mpr ⟨treeVec t₁, ht₁, rfl⟩,
        Finset.mem_filter.mpr ⟨ht₁, rfl⟩, Finset.mem_filter.mpr ⟨ht₂, ?_⟩⟩
      rw [torusCoarseType_treeVec hcard t₁, torusCoarseType_treeVec hcard t₂, hct]

/-- A set `S : Finset (TropicalTorus (TaxonPair X))` built as `𝓣.image treeVec` from a finite set
`𝓣 : Finset (CladeEquidistantTree X)` of well-bounded binary trees satisfies
`isWellBoundedBinaryTreeSet`. -/
theorem isWellBoundedBinaryTreeSet_image_treeVec {ω Ω : ℝ}
    {𝓣 : Finset (CladeEquidistantTree X)} (hbin : ∀ t ∈ 𝓣, t.IsBinary)
    (hmin : ∀ t ∈ 𝓣, ω ≤ t.minInnerDepth) (hmax : ∀ t ∈ 𝓣, t.maxInnerDepth ≤ Ω) :
    isWellBoundedBinaryTreeSet ω Ω (@Finset.image _ _ (Classical.decEq _) treeVec 𝓣) := by
  intro q hq
  obtain ⟨t, ht, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) treeVec 𝓣 q).mp hq
  exact ⟨t, rfl, hbin t ht, hmin t ht, hmax t ht⟩

end CoarseTypeClustering

/-! ### Claim 1: Upper Bound on the Coarse-Type Partition Loss -/

section ClaimOne

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Upper bound on coarse-type partition loss** (`thm:tropicalk-means`): for any well-bounded
binary tree set `S` with `2 ≤ Fintype.card X` and `0 < ω`, every cluster `C` in
`coarseTypeClusters S` has its tropical median in the same depth-bounded coarse cone, every
`q ∈ C` is within `2 * (2 * n - N + 1) * (Ω - ω)` of `tropicalMedian C`, and the total loss is
at most `2 * (2 * n - N + 1) * (Ω - ω) * S.card`. -/
theorem coarseTypeClusters_tropPartitionLoss_le (hcard : 2 ≤ Fintype.card X)
    {ω Ω : ℝ} (hω : 0 < ω) {S : Finset (TropicalTorus (TaxonPair X))}
    (hS : isWellBoundedBinaryTreeSet ω Ω S) :
    (∀ C ∈ coarseTypeClusters S, ∃ P : Finset (Finset X),
      (C : Set (TropicalTorus (TaxonPair X))) ⊆ depthBoundedCoarseCone P ω Ω ∧
      tropicalMedian C ∈ depthBoundedCoarseCone P ω Ω ∧
      ∀ q ∈ C, tropicalAsymDist q (tropicalMedian C) ≤
        2 * (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) * (Ω - ω)) ∧
    tropPartitionLoss (coarseTypeClusters S) ≤
      2 * (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) *
        (Ω - ω) * (S.card : ℝ) := by
  classical
  let B : ℝ := 2 * (2 * (Fintype.card (TaxonPair X) : ℝ) - (Fintype.card X : ℝ) + 1) * (Ω - ω)
  have hSub : (S : Set (TropicalTorus (TaxonPair X))) ⊆ bergmanFanKN X := fun q hq ↦ by
    obtain ⟨t, rfl, _⟩ := hS q (Finset.mem_coe.mp hq); rw [bergmanFanKN_def]; exact ⟨t, rfl⟩
  have hcluster : ∀ C ∈ coarseTypeClusters S, ∃ P : Finset (Finset X),
      (C : Set (TropicalTorus (TaxonPair X))) ⊆ depthBoundedCoarseCone P ω Ω ∧
      tropicalMedian C ∈ depthBoundedCoarseCone P ω Ω ∧
      ∀ q ∈ C, tropicalAsymDist q (tropicalMedian C) ≤ B := fun C hC ↦ by
    obtain ⟨P, _, hCt⟩ := (coarseTypeClusters_fiber_spec hcard hSub).1 C hC
    obtain ⟨q₀, hq₀C⟩ := coarseTypeClusters_nonempty_of_mem hC
    obtain ⟨t₀, rfl, ht₀_bin, _, _⟩ := hS q₀ (subset_of_mem_coarseTypeClusters hC hq₀C)
    have hP_card : P.card = 2 := by
      rw [← hCt t₀ hq₀C]; exact t₀.card_coarseType_of_isBinary ht₀_bin hcard
    have hCsub : (C : Set (TropicalTorus (TaxonPair X))) ⊆ depthBoundedCoarseCone P ω Ω :=
      fun q hq ↦ by
        obtain ⟨t, rfl, _, ht_min, ht_max⟩ :=
          hS q (subset_of_mem_coarseTypeClusters hC (Finset.mem_coe.mp hq))
        exact mem_depthBoundedCoarseCone_iff.mpr
          ⟨t, rfl, hCt t (Finset.mem_coe.mp hq), ht_min, ht_max⟩
    have hmed :=
      tropicalMedian_mem_depthBoundedCoarseCone hω (coarseTypeClusters_nonempty_of_mem hC) hCsub
    refine ⟨P, hCsub, hmed, fun q hq ↦ ?_⟩
    have := depthBoundedCoarseCone_tropicalAsymDist_le hP_card hω
      (hCsub (Finset.mem_coe.mpr hq)) hmed
    dsimp only [B]; linarith
  refine ⟨hcluster, ?_⟩
  rw [tropPartitionLoss_def]
  calc ∑ C ∈ coarseTypeClusters S, fermatWeberScore C (tropicalMedian C)
      ≤ ∑ C ∈ coarseTypeClusters S, (C.card : ℝ) * B := Finset.sum_le_sum fun C hC ↦ by
        obtain ⟨_, _, _, hqB⟩ := hcluster C hC; rw [fermatWeberScore_apply]
        exact (Finset.sum_le_sum fun q hq ↦ hqB q hq).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
    _ = B * (S.card : ℝ) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, sum_card_coarseTypeClusters, mul_comm]

end ClaimOne

end Papers.arxiv_2602_24095

end
