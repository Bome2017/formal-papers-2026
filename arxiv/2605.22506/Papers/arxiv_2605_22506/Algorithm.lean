module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyun Zhang, Zhen Yang, Haozhao Wang, Ru
   Zhang, Yongfeng Huang, "EnCAgg: Enhanced Clustering Aggregation for Robust Federated Learning
   against Dynamic Model Poisoning", arXiv:2605.22506, https://arxiv.org/abs/2605.22506.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22506.PCABound
public import Papers.arxiv_2605_22506.SmoothDescent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EnCAgg Algorithm, Clustering Radius, Filtering, Generator MLP, and Losses

This module formalizes the algorithmic components of Section 4 ("Our Method", `main.tex:153-386`)
of Zhang, Yang, Wang, Zhang, and Huang, *EnCAgg: Enhanced Clustering Aggregation for Robust
Federated Learning against Dynamic Model Poisoning* (`arXiv:2605.22506`), and connects them
directly to the convergence and PCA bounds of Section 5 (`SmoothDescent.lean`, `PCABound.lean`).

All definitions and theorems are proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2605_22506.orderedPairs`,
  `Papers.arxiv_2605_22506.sortedPairwiseDistances`,
  `Papers.arxiv_2605_22506.selectClusteringRadius`: pairwise distance sorting among `k` known
  benign clients and quantile radius selection `ε = d_(⌈r * C(k, 2)⌉)` (`main.tex:198-214`).
* `Papers.arxiv_2605_22506.epsNeighbors`, `Papers.arxiv_2605_22506.isCorePoint`:
  DBSCAN `ε`-neighborhood and core-point predicate (`main.tex:216-227`).
* `Papers.arxiv_2605_22506.rootAvgDist`, `Papers.arxiv_2605_22506.selectBenignLabel`,
  `Papers.arxiv_2605_22506.benignCluster`, `Papers.arxiv_2605_22506.refinedBenignSet`,
  `Papers.arxiv_2605_22506.filterGradients`, `Papers.arxiv_2605_22506.secondRoundRetained`:
  Algorithm 1 hierarchical root-guided gradient filtering (`main.tex:237-288`) and second-round
  re-clustering retention with fallback (`main.tex:332`).
* `Papers.arxiv_2605_22506.aggregateGradients`, `Papers.arxiv_2605_22506.globalModelUpdate`:
  unweighted high-dimensional aggregation and parameter update (`main.tex:342, 349`).
* `Papers.arxiv_2605_22506.sigmoid`, `Papers.arxiv_2605_22506.GeneratorWeights`,
  `Papers.arxiv_2605_22506.generatorPseudoGrad`,
  `Papers.arxiv_2605_22506.generatorConfidence`: three-layer `tanh` MLP generator with `tanh`
  pseudo-gradient and sigmoid confidence heads (`main.tex:299-318`).
* `Papers.arxiv_2605_22506.clusteringClassLoss`,
  `Papers.arxiv_2605_22506.directionDiversityLoss`,
  `Papers.arxiv_2605_22506.distanceDiversityLoss`,
  `Papers.arxiv_2605_22506.totalGeneratorLoss`: weighted BCE, direction diversity, distance
  diversity, and total generator loss (`main.tex:356-385`).

## Main results

* `Papers.arxiv_2605_22506.length_sortedPairwiseDistances`,
  `Papers.arxiv_2605_22506.exists_root_pair_dist_eq_radius`,
  `Papers.arxiv_2605_22506.selectClusteringRadius_mono`: exact `C(k, 2)` count, root-pair
  realization, and monotonicity of the selected radius `ε` in `r`.
* `Papers.arxiv_2605_22506.root_pair_mem_epsNeighbors`: mutual `ε`-reachability of the root pair
  (`main.tex:264`).
* `Papers.arxiv_2605_22506.selectBenignLabel_none_gt_one_minimizes`: optimality of the
  fallback cluster selection (`main.tex:271`).
* `Papers.arxiv_2605_22506.mem_refinedBenignSet_exists_known_dist_le`,
  `Papers.arxiv_2605_22506.refinedBenignSet_high_dim_dist_sq_le`: Algorithm 1 density-constraint
  invariant (`main.tex:258, 283`) bridged directly to Section 5.2 Lemma 1 (`PCABound.lean`).
* `Papers.arxiv_2605_22506.aggregateGradients_eq_gradient_globalLoss`: exact bridge from
  unweighted aggregation (`main.tex:342`) to Section 5.2 Case 1 (`SmoothDescent.lean`).
* `Papers.arxiv_2605_22506.abs_generatorPseudoGrad_lt_one`,
  `Papers.arxiv_2605_22506.generatorConfidence_mem_Ioo`: output range bounds `(-1, 1)^2` and
  `(0, 1)` (`main.tex:310-316`).
* `Papers.arxiv_2605_22506.totalGeneratorLoss_nonneg`: verifies Section 5.1 Assumption 2
  (`L_G ≥ 0`) directly for EnCAgg's composite generator objective (`main.tex:383, 399`).
* `Papers.arxiv_2605_22506.algorithm_nonvacuity_witness`: concrete non-degenerate witness for
  radius selection, Algorithm 1 filtering, generator outputs, and strictly positive generator loss.
-/

public section

open Finset Matrix
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2605_22506

section RadiusSelection

/-- Ordered index pairs `(i, j)` with `i < j` among `k` known benign clients (`main.tex:204`). -/
def orderedPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2

/-- The number of ordered pairs `i < j` in `Fin k` equals `Nat.choose k 2` (`main.tex:206`). -/
theorem card_orderedPairs (k : ℕ) : (orderedPairs k).card = Nat.choose k 2 := by
  induction k with
  | zero =>
    simp [orderedPairs]
  | succ k ih =>
    have hpart :
        orderedPairs (k + 1) =
          (orderedPairs k).map
              ⟨fun p ↦ (p.1.castSucc, p.2.castSucc),
                fun _ _ h ↦ Prod.ext (Fin.castSucc_injective k (congrArg Prod.fst h))
                  (Fin.castSucc_injective k (congrArg Prod.snd h))⟩ ∪
            (Finset.univ : Finset (Fin k)).map
              ⟨fun i ↦ (i.castSucc, Fin.last k),
                fun _ _ h ↦ Fin.castSucc_injective k (congrArg Prod.fst h)⟩ := by
      ext ⟨a, b⟩
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Fin.lt_def]
      constructor
      · intro hab
        by_cases hbk : b.1 < k
        · left
          refine ⟨(⟨a.1, by omega⟩, ⟨b.1, hbk⟩), hab, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        · right
          refine ⟨⟨a.1, by omega⟩, Prod.ext (Fin.ext rfl) ?_⟩
          exact Fin.ext (by simp [Fin.last]; omega)
      · rintro (⟨⟨a', b'⟩, hab', hEq⟩ | ⟨a', hEq⟩)
        · rcases Prod.mk.inj hEq with ⟨ha, hb⟩
          rw [← ha, ← hb]
          exact hab'
        · rcases Prod.mk.inj hEq with ⟨ha, hb⟩
          rw [← ha, ← hb]
          exact a'.isLt
    have hdisj : Disjoint
        ((orderedPairs k).map
          ⟨fun p ↦ (p.1.castSucc, p.2.castSucc),
            fun _ _ h ↦ Prod.ext (Fin.castSucc_injective k (congrArg Prod.fst h))
              (Fin.castSucc_injective k (congrArg Prod.snd h))⟩)
        ((Finset.univ : Finset (Fin k)).map
          ⟨fun i ↦ (i.castSucc, Fin.last k),
            fun _ _ h ↦ Fin.castSucc_injective k (congrArg Prod.fst h)⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map] at hx1 hx2
      rcases hx1 with ⟨⟨_, b'⟩, _, rfl⟩
      rcases hx2 with ⟨_, _, h2⟩
      have hlast : b'.castSucc = Fin.last k := (Prod.mk.inj h2).2.symm
      exact Fin.castSucc_ne_last b' hlast
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, ih,
      Finset.card_univ, Fintype.card_fin, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Pairwise Euclidean distances `‖g_i - g_j‖` (`i < j`) among `k` known benign projected
gradients, sorted in ascending order (`main.tex:204-209`). -/
noncomputable def sortedPairwiseDistances {k : ℕ}
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) : List ℝ :=
  ((orderedPairs k).val.map fun p ↦ ‖gKnown p.1 - gKnown p.2‖).sort (· ≤ ·)

/-- `sortedPairwiseDistances gKnown` has length `Nat.choose k 2` (`main.tex:206`). -/
theorem length_sortedPairwiseDistances {k : ℕ}
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) :
    (sortedPairwiseDistances gKnown).length = Nat.choose k 2 := by
  rw [sortedPairwiseDistances, Multiset.length_sort, Multiset.card_map]
  exact card_orderedPairs k

/-- `sortedPairwiseDistances gKnown` is sorted in non-decreasing order (`main.tex:208`). -/
theorem pairwise_sortedPairwiseDistances {k : ℕ}
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) :
    (sortedPairwiseDistances gKnown).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

/-- Membership characterization of `sortedPairwiseDistances gKnown`. -/
theorem mem_sortedPairwiseDistances_iff {k : ℕ}
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    d ∈ sortedPairwiseDistances gKnown ↔
      ∃ i j : Fin k, i < j ∧ ‖gKnown i - gKnown j‖ = d := by
  rw [sortedPairwiseDistances, Multiset.mem_sort, Multiset.mem_map]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    have hij' : (i, j) ∈ orderedPairs k := hij
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij'
    exact ⟨i, j, hij', rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨(i, j), ?_, rfl⟩
    change (i, j) ∈ orderedPairs k
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hij

/-- 0-based index corresponding to the 1-based quantile `⌈r * C(k, 2)⌉` (`main.tex:212`),
clamped to `< C(k, 2)`. -/
noncomputable def radiusIndex (k : ℕ) (r : ℝ) : ℕ :=
  min (Nat.ceil (r * (Nat.choose k 2 : ℝ)) - 1) (Nat.choose k 2 - 1)

/-- Selected clustering radius `ε = d_(⌈r * C(k, 2)⌉)` among `k ≥ 2` known benign gradients
(Section 4.2.2, `main.tex:210-214`). -/
noncomputable def selectClusteringRadius {k : ℕ} (hk : 2 ≤ k)
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  (sortedPairwiseDistances gKnown)[radiusIndex k r]'(by
    rw [length_sortedPairwiseDistances]
    have hpos : 0 < Nat.choose k 2 := Nat.choose_pos hk
    unfold radiusIndex
    omega)

/-- The selected clustering radius `ε` is realized as the exact Euclidean distance between some
pair of root known benign gradients `i < j` (`main.tex:214`). -/
theorem exists_root_pair_dist_eq_radius {k : ℕ} (hk : 2 ≤ k)
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ∃ i j : Fin k, i < j ∧ ‖gKnown i - gKnown j‖ = selectClusteringRadius hk gKnown r := by
  have hmem : selectClusteringRadius hk gKnown r ∈ sortedPairwiseDistances gKnown :=
    List.getElem_mem _
  exact (mem_sortedPairwiseDistances_iff gKnown _).mp hmem

/-- The selected clustering radius is nonnegative. -/
theorem selectClusteringRadius_nonneg {k : ℕ} (hk : 2 ≤ k)
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    0 ≤ selectClusteringRadius hk gKnown r := by
  rcases exists_root_pair_dist_eq_radius hk gKnown r with ⟨i, j, _, h⟩
  rw [← h]
  exact norm_nonneg _

/-- Monotonicity of `selectClusteringRadius` in the radius coefficient `r` (`main.tex:811`):
increasing `r` yields a non-decreasing clustering radius `ε`. -/
theorem selectClusteringRadius_mono {k : ℕ} (hk : 2 ≤ k)
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    selectClusteringRadius hk gKnown r₁ ≤ selectClusteringRadius hk gKnown r₂ := by
  have hidx : radiusIndex k r₁ ≤ radiusIndex k r₂ := by
    unfold radiusIndex
    refine min_le_min_right _ (Nat.sub_le_sub_right ?_ 1)
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  unfold selectClusteringRadius
  rcases eq_or_lt_of_le hidx with heq | hlt
  · simp [heq]
  · exact (List.pairwise_iff_getElem.mp (pairwise_sortedPairwiseDistances gKnown)) _ _ _ _ hlt

end RadiusSelection

section FilteringAlgorithm

/-- DBSCAN `ε`-neighborhood `{j | ‖g j - g i‖ ≤ ε}` (`main.tex:227`). -/
noncomputable def epsNeighbors {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (i : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ ‖g j - g i‖ ≤ ε) (Classical.decPred _) Finset.univ

/-- DBSCAN core-point condition: at least `minSamples` points lie within radius `ε`
(`main.tex:227`). -/
def isCorePoint {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (minSamples : ℕ) (i : Fin n) : Prop :=
  minSamples ≤ (epsNeighbors g ε i).card

/-- Membership in `epsNeighbors g ε i`. -/
theorem mem_epsNeighbors_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (i j : Fin n) :
    j ∈ epsNeighbors g ε i ↔ ‖g j - g i‖ ≤ ε := by
  classical
  simp [epsNeighbors]

/-- **Root-pair mutual `ε`-reachability** (`main.tex:264`):
when `ε = ‖g r₁ - g r₂‖`, the two root benign gradients lie in each other's `ε`-neighborhoods. -/
theorem root_pair_mem_epsNeighbors {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (r₁ r₂ : Fin n) :
    r₂ ∈ epsNeighbors g ‖g r₁ - g r₂‖ r₁ ∧ r₁ ∈ epsNeighbors g ‖g r₁ - g r₂‖ r₂ := by
  rw [mem_epsNeighbors_iff, mem_epsNeighbors_iff, norm_sub_rev]
  exact ⟨le_rfl, le_rfl⟩

/-- Average Euclidean distance from cluster center `center j` to the two root benign gradients
`g₁, g₂` (Algorithm 1 line 6, `main.tex:251, 271`). -/
noncomputable def rootAvgDist {c : ℕ} (g₁ g₂ : EuclideanSpace ℝ (Fin 2))
    (center : Fin c → EuclideanSpace ℝ (Fin 2)) (j : Fin c) : ℝ :=
  (1 / 2 : ℝ) * (‖center j - g₁‖ + ‖center j - g₂‖)

/-- Canonical minimizer of a real-valued score on `Fin c` for `0 < c`. -/
noncomputable def argminFin {c : ℕ} (hc : 0 < c) (score : Fin c → ℝ) : Fin c :=
  (Finset.exists_min_image Finset.univ score
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hc⟩⟩)).choose

/-- Specification of `argminFin`: it attains the global minimum over `Fin c`. -/
theorem argminFin_le {c : ℕ} (hc : 0 < c) (score : Fin c → ℝ) (j : Fin c) :
    score (argminFin hc score) ≤ score j :=
  ((Finset.exists_min_image Finset.univ score
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hc⟩⟩)).choose_spec.2) j (Finset.mem_univ j)

/-- **Algorithm 1 Benign Cluster Label Selection** (`main.tex:246-256, 264-279`):
given root label `lRoot : Option (Fin c)` (`none` represents DBSCAN noise `-1`), if
`lRoot = some l` return `some l`; else if `1 < c`, return the cluster minimizing `rootAvgDist`;
else return `none` (`-1`). -/
noncomputable def selectBenignLabel {c : ℕ} (g₁ g₂ : EuclideanSpace ℝ (Fin 2))
    (lRoot : Option (Fin c)) (center : Fin c → EuclideanSpace ℝ (Fin 2)) : Option (Fin c) :=
  match lRoot with
  | some l => some l
  | none =>
      if hc : 1 < c then some (argminFin (by omega) (rootAvgDist g₁ g₂ center)) else none

/-- Algorithm 1 lines 2–3 (`main.tex:247-248, 266`): when root clients belong to cluster `l`,
`selectBenignLabel` returns `some l`. -/
@[simp]
theorem selectBenignLabel_some {c : ℕ} (g₁ g₂ : EuclideanSpace ℝ (Fin 2))
    (l : Fin c) (center : Fin c → EuclideanSpace ℝ (Fin 2)) :
    selectBenignLabel g₁ g₂ (some l) center = some l := by
  rfl

/-- Algorithm 1 lines 4–8 (`main.tex:249-253, 271`): when root clients are marked as noise and
`1 < c`, `selectBenignLabel` returns a cluster `cStar` minimizing `rootAvgDist`. -/
theorem selectBenignLabel_none_gt_one_minimizes {c : ℕ} (hc : 1 < c)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 2)) (center : Fin c → EuclideanSpace ℝ (Fin 2)) :
    ∃ cStar : Fin c,
      selectBenignLabel g₁ g₂ none center = some cStar ∧
        ∀ j : Fin c, rootAvgDist g₁ g₂ center cStar ≤ rootAvgDist g₁ g₂ center j := by
  refine ⟨argminFin (by omega) (rootAvgDist g₁ g₂ center), ?_, fun j ↦ argminFin_le _ _ j⟩
  simp [selectBenignLabel, hc]

/-- Algorithm 1 lines 9–10 (`main.tex:254-255, 279`): when root clients are noise and `c ≤ 1`,
`selectBenignLabel` returns `none` (`-1`). -/
theorem selectBenignLabel_none_le_one {c : ℕ} (hc : c ≤ 1)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 2)) (center : Fin c → EuclideanSpace ℝ (Fin 2)) :
    selectBenignLabel g₁ g₂ none center = none := by
  have hnot : ¬ 1 < c := by omega
  simp [selectBenignLabel, hnot]

/-- Benign cluster `C_benign = {i | label i = lBenign}` (Algorithm 1 line 12, `main.tex:257`). -/
def benignCluster {n c : ℕ} (label : Fin n → Option (Fin c))
    (lBenign : Option (Fin c)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ label i = lBenign

/-- Noise set `N = {i | label i = none}` (`main.tex:224, 259`). -/
def noiseSet {n c : ℕ} (label : Fin n → Option (Fin c)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ label i = none

/-- Density-constrained refined benign set
`G_b^{(1)} = {i ∈ C_benign | ∃ k ∈ known, ‖g i - g k‖ ≤ γ * ε}`
(Algorithm 1 line 13, `main.tex:258, 283`). -/
noncomputable def refinedBenignSet {n c : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (known : Finset (Fin n)) (label : Fin n → Option (Fin c))
    (lBenign : Option (Fin c)) (ε γ : ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ ∃ k ∈ known, ‖g i - g k‖ ≤ γ * ε) (Classical.decPred _)
    (benignCluster label lBenign)

/-- **Algorithm 1 Gradients Filtering output** `G^{(1)} = G_b^{(1)} ∪ N`
(`main.tex:259-260, 287`). -/
noncomputable def filterGradients {n c : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (known : Finset (Fin n)) (gRoot₁ gRoot₂ : EuclideanSpace ℝ (Fin 2))
    (lRoot : Option (Fin c)) (label : Fin n → Option (Fin c))
    (center : Fin c → EuclideanSpace ℝ (Fin 2)) (ε γ : ℝ) : Finset (Fin n) :=
  let lBenign := selectBenignLabel gRoot₁ gRoot₂ lRoot center
  refinedBenignSet g known label lBenign ε γ ∪ noiseSet label

/-- Second-round re-clustering retention `G_b^{(2)}` (`main.tex:332`): retains `refinedBenignSet`
when a benign cluster is identified, falling back to `known` when `selectBenignLabel = none`. -/
noncomputable def secondRoundRetained {n c : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (known : Finset (Fin n)) (gRoot₁ gRoot₂ : EuclideanSpace ℝ (Fin 2))
    (lRoot : Option (Fin c)) (label : Fin n → Option (Fin c))
    (center : Fin c → EuclideanSpace ℝ (Fin 2)) (ε γ : ℝ) : Finset (Fin n) :=
  match selectBenignLabel gRoot₁ gRoot₂ lRoot center with
  | some l => refinedBenignSet g known label (some l) ε γ
  | none => known

/-- **Algorithm 1 Security Invariant** (`main.tex:258, 283`):
every gradient retained in `refinedBenignSet` lies within 2D distance `γ * ε` of some known benign
gradient. -/
theorem mem_refinedBenignSet_exists_known_dist_le {n c : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin 2)) (known : Finset (Fin n))
    (label : Fin n → Option (Fin c)) (lBenign : Option (Fin c)) (ε γ : ℝ)
    {i : Fin n} (hi : i ∈ refinedBenignSet g known label lBenign ε γ) :
    label i = lBenign ∧ ∃ k ∈ known, ‖g i - g k‖ ≤ γ * ε := by
  classical
  simp only [refinedBenignSet, benignCluster, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi

/-- **End-to-End Bridge from Algorithm 1 to Section 5.2 Lemma 1**:
every high-dimensional gradient `G i` whose canonical 2D PCA projection passes Algorithm 1's
`refinedBenignSet` filter satisfies the high-dimensional distance bound of Lemma 1 against some
known benign gradient `G k` (`k ∈ known`). -/
theorem refinedBenignSet_high_dim_dist_sq_le {n d c : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (G : Fin n → EuclideanSpace ℝ (Fin d)) (known : Finset (Fin n))
    (label : Fin n → Option (Fin c)) (lBenign : Option (Fin c)) (ε γ : ℝ)
    {i : Fin n}
    (hi : i ∈ refinedBenignSet (fun j ↦ canonicalPCAProject2D G hd (G j))
      known label lBenign ε γ) :
    ∃ k ∈ known,
      ‖G i - G k‖ ^ 2 ≤
        γ ^ 2 * ε ^ 2 + 2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * pcaEigenvalues G ⟨1, by omega⟩ := by
  rcases (mem_refinedBenignSet_exists_known_dist_le _ known label lBenign ε γ hi).2 with
    ⟨k, hk, hdist⟩
  exact ⟨k, hk, pca_high_dim_dist_sq_le hn hd G i k hdist⟩

/-- Unweighted global model gradient aggregation `ḡ = (1 / |S|) ∑_{i ∈ S} G_i`
(Section 4.5, `main.tex:342`). -/
noncomputable def aggregateGradients {n d : ℕ} (S : Finset (Fin n))
    (G : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (S.card : ℝ)) • ∑ i ∈ S, G i

/-- Global model parameter update `w ← w - η • ḡ` (Section 4.5, `main.tex:349`). -/
def globalModelUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w gBar : E) (η : ℝ) : E :=
  w - η • gBar

/-- **End-to-End Bridge from Section 4.5 Aggregation to Section 5.2 Case 1**:
when the retained set `B` consists of all benign clients submitting exact local gradients
`∇ (f i) w`, the unweighted aggregate `aggregateGradients B (fun i ↦ ∇ (f i) w)` equals the exact
global gradient `∇ (globalLoss B f) w` (`main.tex:342, 471`). -/
theorem aggregateGradients_eq_gradient_globalLoss {n d : ℕ} (B : Finset (Fin n))
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (hdiff : ∀ i ∈ B, DifferentiableAt ℝ (f i) w) :
    aggregateGradients B (fun i ↦ ∇ (f i) w) = ∇ (globalLoss B f) w := by
  rw [aggregateGradients, gradient_globalLoss B f w hdiff]

end FilteringAlgorithm

section GeneratorAndLosses

/-- Standard logistic sigmoid activation `σ(x) = (1 + exp(-x))⁻¹` (`main.tex:315-318`). -/
noncomputable def sigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- Sigmoid evaluated at `0` equals `1 / 2`. -/
@[simp]
theorem sigmoid_zero : sigmoid 0 = 1 / 2 := by
  unfold sigmoid
  norm_num

/-- Sigmoid outputs are strictly positive (`0 < σ(x)`). -/
theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  unfold sigmoid
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  positivity

/-- Sigmoid outputs are strictly less than `1` (`σ(x) < 1`). -/
theorem sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  unfold sigmoid
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hgt : 1 < 1 + Real.exp (-x) := by linarith
  exact inv_lt_one_of_one_lt₀ hgt

/-- Weight matrices and bias vectors of EnCAgg's three-layer fully connected generator network
with 2D pseudo-gradient head `(W_g, b_g)` and scalar confidence head `(w_y, b_y)`
(Section 4.3, `main.tex:299-318`). -/
@[ext]
structure GeneratorWeights (dg h₁ h₂ h₃ : ℕ) where
  /-- First hidden layer weight matrix `W^(1) ∈ ℝ^{h₁ × d_g}`. -/
  W1 : Matrix (Fin h₁) (Fin dg) ℝ
  /-- First hidden layer bias `b^(1) ∈ ℝ^{h₁}`. -/
  b1 : Fin h₁ → ℝ
  /-- Second hidden layer weight matrix `W^(2) ∈ ℝ^{h₂ × h₁}`. -/
  W2 : Matrix (Fin h₂) (Fin h₁) ℝ
  /-- Second hidden layer bias `b^(2) ∈ ℝ^{h₂}`. -/
  b2 : Fin h₂ → ℝ
  /-- Third hidden layer weight matrix `W^(3) ∈ ℝ^{h₃ × h₂}`. -/
  W3 : Matrix (Fin h₃) (Fin h₂) ℝ
  /-- Third hidden layer bias `b^(3) ∈ ℝ^{h₃}`. -/
  b3 : Fin h₃ → ℝ
  /-- Pseudo-gradient output head weight matrix `W_g ∈ ℝ^{2 × h₃}`. -/
  Wg : Matrix (Fin 2) (Fin h₃) ℝ
  /-- Pseudo-gradient output head bias `b_g ∈ ℝ²`. -/
  bg : Fin 2 → ℝ
  /-- Confidence output head weight vector `W_y ∈ ℝ^{h₃}`. -/
  wy : Fin h₃ → ℝ
  /-- Confidence output head bias `b_y ∈ ℝ`. -/
  by_ : ℝ

/-- Single fully connected `tanh` layer `h ↦ tanh(W h + b)` (`main.tex:302`). -/
noncomputable def tanhLayer {m k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ) (b : Fin m → ℝ)
    (h : Fin k → ℝ) : Fin m → ℝ :=
  fun i ↦ Real.tanh ((W *ᵥ h) i + b i)

/-- Third hidden layer representation `h^(3)` of the generator MLP (`main.tex:302`). -/
noncomputable def generatorHidden3 {dg h₁ h₂ h₃ : ℕ} (W : GeneratorWeights dg h₁ h₂ h₃)
    (z : Fin dg → ℝ) : Fin h₃ → ℝ :=
  tanhLayer W.W3 W.b3 (tanhLayer W.W2 W.b2 (tanhLayer W.W1 W.b1 z))

/-- Generated 2D pseudo-gradient `ĝ = tanh(W_g h^(3) + b_g) ∈ ℝ²` (`main.tex:315`). -/
noncomputable def generatorPseudoGrad {dg h₁ h₂ h₃ : ℕ} (W : GeneratorWeights dg h₁ h₂ h₃)
    (z : Fin dg → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (tanhLayer W.Wg W.bg (generatorHidden3 W z))

/-- Generated benign-cluster confidence score `ŷ = σ(W_y · h^(3) + b_y) ∈ (0, 1)`
(`main.tex:315`). -/
noncomputable def generatorConfidence {dg h₁ h₂ h₃ : ℕ} (W : GeneratorWeights dg h₁ h₂ h₃)
    (z : Fin dg → ℝ) : ℝ :=
  sigmoid (dotProduct W.wy (generatorHidden3 W z) + W.by_)

/-- Every coordinate of `generatorPseudoGrad W z` lies strictly in `(-1, 1)` (`main.tex:315`). -/
theorem abs_generatorPseudoGrad_lt_one {dg h₁ h₂ h₃ : ℕ} (W : GeneratorWeights dg h₁ h₂ h₃)
    (z : Fin dg → ℝ) (i : Fin 2) :
    |generatorPseudoGrad W z i| < 1 := by
  simp only [generatorPseudoGrad, tanhLayer, WithLp.ofLp_toLp]
  exact Real.abs_tanh_lt_one _

/-- The generator confidence score `ŷ` lies strictly in `(0, 1)` (`main.tex:311`), guaranteeing
that `log ŷ` and `log (1 - ŷ)` in `L_clust` are evaluated strictly on `(0, 1)`. -/
theorem generatorConfidence_mem_Ioo {dg h₁ h₂ h₃ : ℕ} (W : GeneratorWeights dg h₁ h₂ h₃)
    (z : Fin dg → ℝ) :
    0 < generatorConfidence W z ∧ generatorConfidence W z < 1 :=
  ⟨sigmoid_pos _, sigmoid_lt_one _⟩

/-- Weighted binary cross-entropy clustering classification loss `L_clust`
(Section 4.6.1, `main.tex:359`). -/
noncomputable def clusteringClassLoss {m : ℕ} (w₀ w₁ : ℝ) (y yHat : Fin m → ℝ) : ℝ :=
  -(1 / (m : ℝ)) *
    ∑ j : Fin m, (w₁ * y j * Real.log (yHat j) + w₀ * (1 - y j) * Real.log (1 - yHat j))

/-- Single-sample evaluation of `clusteringClassLoss` for a positive label (`y = 1`). -/
theorem clusteringClassLoss_singleton_one (w₀ w₁ p : ℝ) :
    clusteringClassLoss w₀ w₁ ![(1 : ℝ)] ![p] = -(w₁ * Real.log p) := by
  unfold clusteringClassLoss
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_one, div_one, sub_self, mul_zero,
    zero_mul, add_zero, mul_one, one_mul, neg_mul]

/-- Direction diversity loss `L_dir = |μ_x| + |μ_y| + max(0, τ - σ_x) + max(0, τ - σ_y)`
(Section 4.6.2, `main.tex:367-369`). -/
def directionDiversityLoss (μx μy σx σy τ : ℝ) : ℝ :=
  |μx| + |μy| + max 0 (τ - σx) + max 0 (τ - σy)

/-- Distance diversity loss `L_dis = (1 / n_gen) ∑_{i < j} max(0, ρ ε - ‖ĝ_i - ĝ_j‖)^2`
(Section 4.6.3, `main.tex:376`). -/
noncomputable def distanceDiversityLoss {m : ℕ} (ρ ε : ℝ)
    (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (m : ℝ)) * ∑ p ∈ orderedPairs m, (max 0 (ρ * ε - ‖gHat p.1 - gHat p.2‖)) ^ 2

/-- Total generator objective `L_G = L_clust + α * L_dir + β * L_dis`
(Section 4.6.4, `main.tex:383`). -/
noncomputable def totalGeneratorLoss {m : ℕ} (w₀ w₁ α β τ ρ ε μx μy σx σy : ℝ)
    (y yHat : Fin m → ℝ) (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  clusteringClassLoss w₀ w₁ y yHat +
    α * directionDiversityLoss μx μy σx σy τ +
    β * distanceDiversityLoss ρ ε gHat

/-- Non-negativity of `clusteringClassLoss` for binary labels `y_j ∈ {0, 1}`, valid probabilities
`ŷ_j ∈ (0, 1)`, and nonnegative weights `w₀, w₁ ≥ 0`. -/
theorem clusteringClassLoss_nonneg {m : ℕ} {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    {y yHat : Fin m → ℝ} (hy : ∀ j : Fin m, y j = 0 ∨ y j = 1)
    (hyHat : ∀ j : Fin m, 0 < yHat j ∧ yHat j < 1) :
    0 ≤ clusteringClassLoss w₀ w₁ y yHat := by
  unfold clusteringClassLoss
  have hsum_nonpos :
      ∑ j : Fin m, (w₁ * y j * Real.log (yHat j) + w₀ * (1 - y j) * Real.log (1 - yHat j)) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have hlog1 : Real.log (yHat j) ≤ 0 :=
      Real.log_nonpos (hyHat j).1.le (hyHat j).2.le
    have hlog0 : Real.log (1 - yHat j) ≤ 0 :=
      Real.log_nonpos (by linarith [(hyHat j).2]) (by linarith [(hyHat j).1])
    rcases hy j with h0 | h1
    · rw [h0]
      nlinarith
    · rw [h1]
      nlinarith
  have hm : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg m)
  nlinarith

/-- Non-negativity of `directionDiversityLoss` (`main.tex:368`). -/
theorem directionDiversityLoss_nonneg (μx μy σx σy τ : ℝ) :
    0 ≤ directionDiversityLoss μx μy σx σy τ := by
  unfold directionDiversityLoss
  have h1 : 0 ≤ |μx| := abs_nonneg _
  have h2 : 0 ≤ |μy| := abs_nonneg _
  have h3 : 0 ≤ max (0 : ℝ) (τ - σx) := le_max_left _ _
  have h4 : 0 ≤ max (0 : ℝ) (τ - σy) := le_max_left _ _
  linarith

/-- Non-negativity of `distanceDiversityLoss` (`main.tex:376`). -/
theorem distanceDiversityLoss_nonneg {m : ℕ} (ρ ε : ℝ)
    (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ distanceDiversityLoss ρ ε gHat := by
  unfold distanceDiversityLoss
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Verification of Section 5.1 Assumption 2 on EnCAgg's Total Generator Loss**
(`main.tex:383, 399`):
for `w₀, w₁, α, β ≥ 0`, binary cluster labels `y_j ∈ {0, 1}`, and generator confidence scores
`ŷ_j ∈ (0, 1)` (as guaranteed by `generatorConfidence_mem_Ioo`), the total generator loss satisfies
`0 ≤ L_G`. -/
theorem totalGeneratorLoss_nonneg {m : ℕ} {w₀ w₁ α β : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (τ ρ ε μx μy σx σy : ℝ)
    {y yHat : Fin m → ℝ} (hy : ∀ j : Fin m, y j = 0 ∨ y j = 1)
    (hyHat : ∀ j : Fin m, 0 < yHat j ∧ yHat j < 1)
    (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ totalGeneratorLoss w₀ w₁ α β τ ρ ε μx μy σx σy y yHat gHat := by
  unfold totalGeneratorLoss
  have h1 := clusteringClassLoss_nonneg hw₀ hw₁ hy hyHat
  have h2 := mul_nonneg hα (directionDiversityLoss_nonneg μx μy σx σy τ)
  have h3 := mul_nonneg hβ (distanceDiversityLoss_nonneg ρ ε gHat)
  linarith

end GeneratorAndLosses

section Witness

/-- Known benign projected gradients for the Section 4 witness. -/
noncomputable def witnessKnownGrads : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(3 : ℝ), 0]]

/-- All projected gradients for the Section 4 witness. -/
noncomputable def witnessAllGrads : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0],
    WithLp.toLp 2 ![(10 : ℝ), 0], WithLp.toLp 2 ![(11 : ℝ), 0]]

/-- Cluster centers for the Section 4 witness. -/
noncomputable def witnessClusterCenters : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(1 / 2 : ℝ), 0], WithLp.toLp 2 ![(21 / 2 : ℝ), 0]]

/-- Cluster labels for the Section 4 witness. -/
def witnessClusterLabels : Fin 4 → Option (Fin 2) :=
  ![some 0, some 0, some 1, some 1]

/-- Concrete non-degenerate witness exercising radius selection (`k = 3`, `r = 1/2`), Algorithm 1
multi-cluster filtering (`n = 4`, `c = 2`, root clients labeled noise, closest cluster selected and
distant malicious point excluded), and generator loss non-negativity with strictly positive BCE
loss. -/
theorem algorithm_nonvacuity_witness :
    0 < selectClusteringRadius (by decide : 2 ≤ 3) witnessKnownGrads (1 / 2) ∧
      selectBenignLabel (witnessAllGrads 0) (witnessAllGrads 1) none witnessClusterCenters =
        some 0 ∧
      (0 : Fin 4) ∈ filterGradients witnessAllGrads ({0, 1} : Finset (Fin 4))
        (witnessAllGrads 0) (witnessAllGrads 1) none witnessClusterLabels witnessClusterCenters
        1 2 ∧
      (2 : Fin 4) ∉ filterGradients witnessAllGrads ({0, 1} : Finset (Fin 4))
        (witnessAllGrads 0) (witnessAllGrads 1) none witnessClusterLabels witnessClusterCenters
        1 2 ∧
      0 < totalGeneratorLoss 1 2 1 1 1 1 1 0 0 1 1
        ![(1 : ℝ), 0] ![sigmoid 0, sigmoid 0]
        ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]] := by
  set gKnown := witnessKnownGrads
  set gAll := witnessAllGrads
  set center := witnessClusterCenters
  set label := witnessClusterLabels
  set known : Finset (Fin 4) := {0, 1}
  have hrad_pos : 0 < selectClusteringRadius (by decide : 2 ≤ 3) gKnown (1 / 2) := by
    rcases exists_root_pair_dist_eq_radius (by decide : 2 ≤ 3) gKnown (1 / 2) with
      ⟨i, j, hij, hdist⟩
    rw [← hdist]
    have hne : gKnown i ≠ gKnown j := by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      fin_cases i <;> fin_cases j <;> simp_all [gKnown, witnessKnownGrads]
    exact norm_sub_pos_iff.mpr hne
  have hsel : selectBenignLabel (gAll 0) (gAll 1) none center = some 0 := by
    rcases selectBenignLabel_none_gt_one_minimizes (by decide : 1 < 2) (gAll 0) (gAll 1) center
      with ⟨cStar, hEq, hmin⟩
    have h0 : rootAvgDist (gAll 0) (gAll 1) center 0 = 1 / 2 := by
      unfold rootAvgDist
      have hd1 : ‖center 0 - gAll 0‖ = 1 / 2 := by
        have hsq : ‖center 0 - gAll 0‖ ^ 2 = (1 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, center,
            witnessClusterCenters, gAll, witnessAllGrads, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          norm_num
        nlinarith [norm_nonneg (center 0 - gAll 0)]
      have hd2 : ‖center 0 - gAll 1‖ = 1 / 2 := by
        have hsq : ‖center 0 - gAll 1‖ ^ 2 = (1 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, center,
            witnessClusterCenters, gAll, witnessAllGrads, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          norm_num
        nlinarith [norm_nonneg (center 0 - gAll 1)]
      rw [hd1, hd2]
      norm_num
    have h1 : rootAvgDist (gAll 0) (gAll 1) center 1 = 10 := by
      unfold rootAvgDist
      have hd1 : ‖center 1 - gAll 0‖ = 21 / 2 := by
        have hsq : ‖center 1 - gAll 0‖ ^ 2 = (21 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, center,
            witnessClusterCenters, gAll, witnessAllGrads, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          norm_num
        nlinarith [norm_nonneg (center 1 - gAll 0)]
      have hd2 : ‖center 1 - gAll 1‖ = 19 / 2 := by
        have hsq : ‖center 1 - gAll 1‖ ^ 2 = (19 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, center,
            witnessClusterCenters, gAll, witnessAllGrads, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          norm_num
        nlinarith [norm_nonneg (center 1 - gAll 1)]
      rw [hd1, hd2]
      norm_num
    have hc0 : cStar = 0 := by
      fin_cases cStar
      · rfl
      · have hle :
            rootAvgDist (gAll 0) (gAll 1) center 1 ≤ rootAvgDist (gAll 0) (gAll 1) center 0 :=
          hmin 0
        rw [h0, h1] at hle
        norm_num at hle
    rw [hEq, hc0]
  have hmem0 :
      (0 : Fin 4) ∈ filterGradients gAll known (gAll 0) (gAll 1) none label center 1 2 := by
    unfold filterGradients
    rw [hsel, Finset.mem_union]
    left
    classical
    simp only [refinedBenignSet, benignCluster, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simp [label, witnessClusterLabels], ⟨0, by simp [known], by norm_num⟩⟩
  have hnotmem2 :
      (2 : Fin 4) ∉ filterGradients gAll known (gAll 0) (gAll 1) none label center 1 2 := by
    unfold filterGradients
    rw [hsel, Finset.mem_union]
    rintro (h | h)
    · have hl := (mem_refinedBenignSet_exists_known_dist_le gAll known label (some 0) 1 2 h).1
      simp [label, witnessClusterLabels] at hl
    · simp only [noiseSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp [label, witnessClusterLabels] at h
  have hloss_pos :
      0 < totalGeneratorLoss 1 2 1 1 1 1 1 0 0 1 1
        ![(1 : ℝ), 0] ![sigmoid 0, sigmoid 0]
        ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]] := by
    unfold totalGeneratorLoss
    have hclust_pos : 0 < clusteringClassLoss 1 2 ![(1 : ℝ), 0] ![sigmoid 0, sigmoid 0] := by
      unfold clusteringClassLoss
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sigmoid_zero]
      have hlog : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have h1m : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h1m]
      nlinarith
    have hdir_nn := directionDiversityLoss_nonneg 0 0 1 1 1
    have hdis_nn := distanceDiversityLoss_nonneg 1 1
      ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0]]
    linarith
  exact ⟨hrad_pos, hsel, hmem0, hnotmem2, hloss_pos⟩

end Witness

end Papers.arxiv_2605_22506
