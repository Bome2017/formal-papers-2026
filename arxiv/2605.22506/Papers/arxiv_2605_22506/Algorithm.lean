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

public import Papers.arxiv_2605_22506.DBSCAN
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
import Mathlib.Tactic.Linter.Style

/-!
# EnCAgg Algorithm, Clustering Radius, Filtering, Generator MLP, and Losses

This module formalizes the algorithmic components of Section 4 ("Our Method", `main.tex:153-386`)
of Zhang, Yang, Wang, Zhang, and Huang, *EnCAgg: Enhanced Clustering Aggregation for Robust
Federated Learning against Dynamic Model Poisoning* (`arXiv:2605.22506`), composing the DBSCAN
density-reachability pass (`DBSCAN.lean`) with the PCA and convergence bounds of Section 5
(`SmoothDescent.lean`, `PCABound.lean`).

All definitions and theorems are proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2605_22506.orderedPairs`,
  `Papers.arxiv_2605_22506.sortedPairwiseDistances`,
  `Papers.arxiv_2605_22506.selectClusteringRadius`, `Papers.arxiv_2605_22506.selectRootPair`:
  pairwise distance sorting among `k` known benign clients and quantile radius/root-pair selection
  `ε = d_(⌈r * C(k, 2)⌉)` (`main.tex:198-214`).
* `Papers.arxiv_2605_22506.rootAvgDist`, `Papers.arxiv_2605_22506.selectBenignLabel`,
  `Papers.arxiv_2605_22506.refinedBenignSet`, `Papers.arxiv_2605_22506.filterGradients`,
  `Papers.arxiv_2605_22506.secondRoundRetained`, `Papers.arxiv_2605_22506.encAggRound`:
  DBSCAN-backed Algorithm 1 hierarchical root-guided gradient filtering (`main.tex:237-288`),
  second-round re-PCA + re-clustering retention with fallback (`main.tex:291-335`), and full
  single-round EnCAgg update.
* `Papers.arxiv_2605_22506.aggregateGradients`, `Papers.arxiv_2605_22506.globalModelUpdate`:
  unweighted high-dimensional aggregation and parameter update (`main.tex:342, 349`).
* `Papers.arxiv_2605_22506.sigmoid`, `Papers.arxiv_2605_22506.GeneratorWeights`,
  `Papers.arxiv_2605_22506.generatorPseudoGrad`,
  `Papers.arxiv_2605_22506.generatorConfidence`: three-layer `tanh` MLP generator with `tanh`
  pseudo-gradient and sigmoid confidence heads (`main.tex:299-318`).
* `Papers.arxiv_2605_22506.clusteringClassLoss`,
  `Papers.arxiv_2605_22506.pseudoGradMeanOffset`, `Papers.arxiv_2605_22506.pseudoGradStdOffset`,
  `Papers.arxiv_2605_22506.directionDiversityLoss`,
  `Papers.arxiv_2605_22506.distanceDiversityLoss`,
  `Papers.arxiv_2605_22506.totalGeneratorLoss`: weighted BCE, empirical direction diversity,
  distance diversity, and total generator loss (`main.tex:356-385`).

## Main results

* `Papers.arxiv_2605_22506.length_sortedPairwiseDistances`,
  `Papers.arxiv_2605_22506.exists_root_pair_dist_eq_radius`,
  `Papers.arxiv_2605_22506.norm_selectRootPair_eq_radius`,
  `Papers.arxiv_2605_22506.selectClusteringRadius_mono`: exact `C(k, 2)` count, root-pair
  realization, and monotonicity of the selected radius `ε` in `r`.
* `Papers.arxiv_2605_22506.selectBenignLabel_none_gt_one_minimizes`: optimality of the
  fallback cluster selection (`main.tex:271`).
* `Papers.arxiv_2605_22506.mem_refinedBenignSet_exists_known_dist_le`,
  `Papers.arxiv_2605_22506.refinedBenignSet_high_dim_dist_sq_le`,
  `Papers.arxiv_2605_22506.mem_secondRoundRetained_high_dim_dist_sq_le`: Algorithm 1 and round-2
  density-constraint invariants (`main.tex:258, 283, 332`) bridged to Section 5.2 Lemma 1
  (`PCABound.lean`).
* `Papers.arxiv_2605_22506.aggregateGradients_eq_gradient_globalLoss`,
  `Papers.arxiv_2605_22506.encAggRound_case1_eq_gradientDescent_step`: exact bridges from
  unweighted aggregation (`main.tex:342`) and `encAggRound` to Section 5.2 Case 1
  (`SmoothDescent.lean`).
* `Papers.arxiv_2605_22506.abs_generatorPseudoGrad_lt_one`,
  `Papers.arxiv_2605_22506.generatorConfidence_mem_Ioo`: output range bounds `(-1, 1)^2` and
  `(0, 1)` (`main.tex:310-316`).
* `Papers.arxiv_2605_22506.totalGeneratorLoss_nonneg`: verifies Section 5.1 Assumption 2
  (`L_G ≥ 0`) directly for EnCAgg's composite generator objective (`main.tex:383, 399`).
* `Papers.arxiv_2605_22506.algorithm_nonvacuity_witness`: concrete non-degenerate witness for
  radius selection, full DBSCAN clustering, Algorithm 1 filtering, round-2 re-PCA + re-clustering,
  and strictly positive empirical generator loss.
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

/-- Root pair `(i, j)` (`i < j`) in `Fin k` realizing the selected clustering radius
`selectClusteringRadius hk gKnown r` (`main.tex:214`). -/
noncomputable def selectRootPair {k : ℕ} (hk : 2 ≤ k)
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Fin k × Fin k :=
  let h := exists_root_pair_dist_eq_radius hk gKnown r
  (h.choose, h.choose_spec.choose)

/-- The first root index returned by `selectRootPair` is strictly less than the second. -/
theorem selectRootPair_fst_lt_snd {k : ℕ} (hk : 2 ≤ k)
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (selectRootPair hk gKnown r).1 < (selectRootPair hk gKnown r).2 :=
  (exists_root_pair_dist_eq_radius hk gKnown r).choose_spec.choose_spec.1

/-- The Euclidean distance between the root pair selected by `selectRootPair` equals
`selectClusteringRadius hk gKnown r` (`main.tex:214`). -/
theorem norm_selectRootPair_eq_radius {k : ℕ} (hk : 2 ≤ k)
    (gKnown : Fin k → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ‖gKnown (selectRootPair hk gKnown r).1 - gKnown (selectRootPair hk gKnown r).2‖ =
      selectClusteringRadius hk gKnown r :=
  (exists_root_pair_dist_eq_radius hk gKnown r).choose_spec.choose_spec.2

end RadiusSelection

section FilteringAlgorithm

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

/-- Density-constrained refined benign set
`G_b^{(1)} = {i ∈ C_benign | ∃ k ∈ known, ‖g i - g k‖ ≤ γ * ε}`
(Algorithm 1 line 13, `main.tex:258, 283`). -/
noncomputable def refinedBenignSet {n c : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (known : Finset (Fin n)) (label : Fin n → Option (Fin c))
    (lBenign : Option (Fin c)) (ε γ : ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ ∃ k ∈ known, ‖g i - g k‖ ≤ γ * ε) (Classical.decPred _)
    (benignCluster label lBenign)

/-- Common cluster label of the two root clients `r₁, r₂` (`some l` if both belong to cluster `l`,
otherwise `none` representing `-1`, `main.tex:246, 264`). -/
def rootClusterLabel {n c : ℕ} (label : Fin n → Option (Fin c)) (r₁ r₂ : Fin n) :
    Option (Fin c) :=
  if label r₁ = label r₂ then label r₁ else none

/-- Algorithm 1 gradient filtering applied to a `DBSCANResult` (`main.tex:246-260`). -/
noncomputable def filterGradientsFromDBSCAN {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (known : Finset (Fin n)) (r₁ r₂ : Fin n) (db : DBSCANResult n) (ε γ : ℝ) :
    Finset (Fin n) :=
  let lRoot := rootClusterLabel db.label r₁ r₂
  let lBenign := selectBenignLabel (g r₁) (g r₂) lRoot db.centers
  refinedBenignSet g known db.label lBenign ε γ ∪ noiseSet db.label

/-- **Algorithm 1 Gradients Filtering output** `G^{(1)} = G_b^{(1)} ∪ N`
(`main.tex:216-288`): runs the full DBSCAN density-reachability clustering pass on `g` with
`(ε, minSamples)` and applies hierarchical root-guided cluster filtering. -/
noncomputable def filterGradients {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (known : Finset (Fin n)) (r₁ r₂ : Fin n) (ε : ℝ) (minSamples : ℕ) (γ : ℝ) :
    Finset (Fin n) :=
  filterGradientsFromDBSCAN g known r₁ r₂ (dbscan g ε minSamples) ε γ

/-- **Second-round re-clustering retention** `G_b^{(2)}` (`main.tex:291-335`):
1. Projects high-dimensional gradients `G` onto 2D via round-1 PCA (`canonicalPCAProject2D G hd`).
2. Runs round-1 DBSCAN and Algorithm 1 `filterGradients` to obtain `G^{(1)}`.
3. Reapplies PCA (`canonicalPCAProject2D G_ret hd`) to the high-dimensional gradients `G^{(1)}`.
4. Merges the re-projected real gradients `g₂` with generated pseudo-gradients `gHat` and runs
   round-2 DBSCAN with `(ε, minSamples)`.
5. Selects the benign cluster via `selectBenignLabel`, retains only real gradients in `G^{(1)}`
   within `γ * ε` of `known` (discarding pseudo-gradients, noise, and non-benign clusters), and
   falls back to `known` when no benign cluster is identified (`selectBenignLabel = none`). -/
noncomputable def secondRoundRetained {n d m : ℕ} (hd : 2 ≤ d)
    (G : Fin n → EuclideanSpace ℝ (Fin d)) (known : Finset (Fin n))
    (r₁ r₂ : Fin n) (ε : ℝ) (minSamples : ℕ) (γ : ℝ)
    (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) : Finset (Fin n) :=
  let g₁ : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ canonicalPCAProject2D G hd (G i)
  let G₁ := filterGradients g₁ known r₁ r₂ ε minSamples γ
  let k₁ := G₁.card
  let e₁ : Fin k₁ ≃o G₁ := G₁.orderIsoOfFin rfl
  let G_ret : Fin k₁ → EuclideanSpace ℝ (Fin d) := fun t ↦ G (e₁ t).1
  let g₂ : Fin k₁ → EuclideanSpace ℝ (Fin 2) := fun t ↦ canonicalPCAProject2D G_ret hd (G_ret t)
  let gMerged : Fin (k₁ + m) → EuclideanSpace ℝ (Fin 2) := Fin.addCases g₂ gHat
  let db₂ := dbscan gMerged ε minSamples
  let lRoot₂ : Option (Fin db₂.numClusters) :=
    if h₁ : r₁ ∈ G₁ then
      if h₂ : r₂ ∈ G₁ then
        rootClusterLabel db₂.label
          (Fin.castAdd m (e₁.symm ⟨r₁, h₁⟩)) (Fin.castAdd m (e₁.symm ⟨r₂, h₂⟩))
      else none
    else none
  let gRoot₁₂ := canonicalPCAProject2D G_ret hd (G r₁)
  let gRoot₂₂ := canonicalPCAProject2D G_ret hd (G r₂)
  match selectBenignLabel gRoot₁₂ gRoot₂₂ lRoot₂ db₂.centers with
  | some l =>
      @Finset.filter (Fin n)
        (fun i ↦ ∃ h : i ∈ G₁,
          db₂.label (Fin.castAdd m (e₁.symm ⟨i, h⟩)) = some l ∧
            ∃ k ∈ known,
              ‖canonicalPCAProject2D G_ret hd (G i) -
                canonicalPCAProject2D G_ret hd (G k)‖ ≤ γ * ε)
        (Classical.decPred _) G₁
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
  simp only [refinedBenignSet, Finset.mem_filter, mem_benignCluster_iff] at hi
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

/-- Every element retained by `filterGradients` either belongs to the selected benign cluster within
distance `γ * ε` of `known`, or is a DBSCAN noise point (`main.tex:259, 287`). -/
theorem mem_filterGradients_iff {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin 2))
    (known : Finset (Fin n)) (r₁ r₂ : Fin n) (ε : ℝ) (minSamples : ℕ) (γ : ℝ) {i : Fin n} :
    i ∈ filterGradients g known r₁ r₂ ε minSamples γ ↔
      let db := dbscan g ε minSamples
      let lBenign := selectBenignLabel (g r₁) (g r₂) (rootClusterLabel db.label r₁ r₂) db.centers
      (db.label i = lBenign ∧ ∃ k ∈ known, ‖g i - g k‖ ≤ γ * ε) ∨ db.label i = none := by
  classical
  simp only [filterGradients, filterGradientsFromDBSCAN, Finset.mem_union, refinedBenignSet,
    Finset.mem_filter, mem_benignCluster_iff, mem_noiseSet_iff]

/-- Any point retained by `secondRoundRetained` belongs either to round-1 `filterGradients` or to
the fallback `known` set (`main.tex:332`). -/
theorem secondRoundRetained_subset_union_known {n d m : ℕ} (hd : 2 ≤ d)
    (G : Fin n → EuclideanSpace ℝ (Fin d)) (known : Finset (Fin n))
    (r₁ r₂ : Fin n) (ε : ℝ) (minSamples : ℕ) (γ : ℝ)
    (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) :
    secondRoundRetained hd G known r₁ r₂ ε minSamples γ gHat ⊆
      filterGradients (fun i ↦ canonicalPCAProject2D G hd (G i)) known r₁ r₂ ε minSamples γ ∪
        known := by
  intro i hi
  dsimp only [secondRoundRetained] at hi
  split at hi
  · exact Finset.mem_union_left known ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi).1
  · exact Finset.mem_union_right _ hi

/-- **End-to-End Security Invariant of `secondRoundRetained` (`main.tex:293, 332, 504-511`)**:
when `known` is retained in `G^{(1)}` (`2 ≤ known.card`), every gradient `G i` returned by
`secondRoundRetained` (when not falling back to `known`) satisfies Section 5.2 Case 2 Lemma 1's
high-dimensional bound against some known benign gradient `G k` (`k ∈ known`) with respect to the
round-2 re-PCA covariance `G_ret`. -/
theorem mem_secondRoundRetained_high_dim_dist_sq_le {n d m : ℕ} (hd : 2 ≤ d)
    (G : Fin n → EuclideanSpace ℝ (Fin d)) (known : Finset (Fin n)) (hk2 : 2 ≤ known.card)
    (r₁ r₂ : Fin n) (ε : ℝ) (minSamples : ℕ) (γ : ℝ)
    (hknown_sub :
      known ⊆ filterGradients (fun j ↦ canonicalPCAProject2D G hd (G j)) known r₁ r₂ ε minSamples γ)
    (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) {i : Fin n} (hi_not_known : i ∉ known)
    (hi : i ∈ secondRoundRetained hd G known r₁ r₂ ε minSamples γ gHat) :
    let G₁ := filterGradients (fun j ↦ canonicalPCAProject2D G hd (G j))
      known r₁ r₂ ε minSamples γ
    let G_ret : Fin G₁.card → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ G ((G₁.orderIsoOfFin rfl) t).1
    ∃ k ∈ known,
      ‖G i - G k‖ ^ 2 ≤
        γ ^ 2 * ε ^ 2 +
          2 * ((G₁.card : ℝ) - 1) * ((d : ℝ) - 2) * pcaEigenvalues G_ret ⟨1, by omega⟩ := by
  dsimp only [secondRoundRetained] at hi
  split at hi
  · rcases ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi).2 with
      ⟨hi_G₁, _, k, hk_known, hproj⟩
    set G₁ := filterGradients (fun j ↦ canonicalPCAProject2D G hd (G j))
      known r₁ r₂ ε minSamples γ
    set e₁ : Fin G₁.card ≃o G₁ := G₁.orderIsoOfFin rfl
    set G_ret : Fin G₁.card → EuclideanSpace ℝ (Fin d) := fun t ↦ G (e₁ t).1
    have hcard : 2 ≤ G₁.card := le_trans hk2 (Finset.card_le_card hknown_sub)
    have hk_G₁ : k ∈ G₁ := hknown_sub hk_known
    let ti : Fin G₁.card := e₁.symm ⟨i, hi_G₁⟩
    let tk : Fin G₁.card := e₁.symm ⟨k, hk_G₁⟩
    have hGi : G_ret ti = G i := by
      simp only [G_ret, ti, e₁.apply_symm_apply]
    have hGk : G_ret tk = G k := by
      simp only [G_ret, tk, e₁.apply_symm_apply]
    have hproj' :
        ‖canonicalPCAProject2D G_ret hd (G_ret ti) -
          canonicalPCAProject2D G_ret hd (G_ret tk)‖ ≤ γ * ε := by
      simpa [hGi, hGk] using hproj
    have hbound := pca_high_dim_dist_sq_le hcard hd G_ret ti tk hproj'
    rw [hGi, hGk] at hbound
    exact ⟨k, hk_known, hbound⟩
  · exact absurd hi hi_not_known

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

/-- **End-to-End Single-Round EnCAgg Pipeline** (`main.tex:179-351`):
projects high-dimensional gradients `G` via round-1 PCA, selects `ε` and root pair `(r₁, r₂)`
from `known`, runs round-1 DBSCAN + Algorithm 1 filtering (`filterGradients`), reapplies PCA and
runs round-2 re-clustering (`secondRoundRetained`) with pseudo-gradients `gHat`, and updates `w` via
unweighted aggregation (`aggregateGradients`). -/
noncomputable def encAggRound {n d m : ℕ} (hd : 2 ≤ d)
    (w : EuclideanSpace ℝ (Fin d)) (G : Fin n → EuclideanSpace ℝ (Fin d))
    (known : Finset (Fin n)) (hk : 2 ≤ known.card) (r : ℝ)
    (minSamples : ℕ) (γ : ℝ) (gHat : Fin m → EuclideanSpace ℝ (Fin 2))
    (η : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let g₁ : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ canonicalPCAProject2D G hd (G i)
  let eK : Fin known.card ≃o known := known.orderIsoOfFin rfl
  let gKnown : Fin known.card → EuclideanSpace ℝ (Fin 2) := fun j ↦ g₁ (eK j).1
  let ε := selectClusteringRadius hk gKnown r
  let rp := selectRootPair hk gKnown r
  let r₁ := (eK rp.1).1
  let r₂ := (eK rp.2).1
  let retained := secondRoundRetained hd G known r₁ r₂ ε minSamples γ gHat
  globalModelUpdate w (aggregateGradients retained G) η

/-- When EnCAgg's two-round filtering retains the exact benign client set `B` submitting
`∇ (f i) w`, `encAggRound` performs an exact gradient descent step on `globalLoss B f`
(`main.tex:349, 469-471`). -/
theorem encAggRound_case1_eq_gradientDescent_step {n d m : ℕ} (hd : 2 ≤ d)
    (w : EuclideanSpace ℝ (Fin d)) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (known B : Finset (Fin n)) (hk : 2 ≤ known.card) (r : ℝ)
    (minSamples : ℕ) (γ : ℝ) (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) (η : ℝ)
    (hdiff : ∀ i ∈ B, DifferentiableAt ℝ (f i) w)
    (hret :
      let G := fun i ↦ ∇ (f i) w
      let g₁ : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ canonicalPCAProject2D G hd (G i)
      let eK := known.orderIsoOfFin rfl
      let gKnown := fun j ↦ g₁ (eK j).1
      let ε := selectClusteringRadius hk gKnown r
      let rp := selectRootPair hk gKnown r
      secondRoundRetained hd G known (eK rp.1).1 (eK rp.2).1 ε minSamples γ gHat = B) :
    encAggRound hd w (fun i ↦ ∇ (f i) w) known hk r minSamples γ gHat η =
      w - η • ∇ (globalLoss B f) w := by
  dsimp only [encAggRound]
  rw [hret, aggregateGradients_eq_gradient_globalLoss B f w hdiff, globalModelUpdate]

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
  exact Real.abs_tanh_lt_one ((W.Wg *ᵥ generatorHidden3 W z) i + W.bg i)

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

/-- Empirical mean offset `μ_coord = (1 / m) ∑_j (ĝ_j[coord] - c_benign[coord])` of generated
pseudo-gradients from the benign cluster center (`main.tex:364`). -/
noncomputable def pseudoGradMeanOffset {m : ℕ} (coord : Fin 2)
    (cBenign : EuclideanSpace ℝ (Fin 2)) (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, (gHat j coord - cBenign coord)

/-- Empirical standard deviation
`σ_coord = √((1 / m) ∑_j ((ĝ_j[coord] - c_benign[coord]) - μ_coord)^2)` of pseudo-gradient
offsets (`main.tex:364`). -/
noncomputable def pseudoGradStdOffset {m : ℕ} (coord : Fin 2)
    (cBenign : EuclideanSpace ℝ (Fin 2)) (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt
    ((1 / (m : ℝ)) *
      ∑ j : Fin m, ((gHat j coord - cBenign coord) - pseudoGradMeanOffset coord cBenign gHat) ^ 2)

/-- Algebraic formula for direction diversity loss given summary statistics
`(μx, μy, σx, σy, τ)` (`main.tex:367-369`). -/
def directionDiversityLossOfStats (μx μy σx σy τ : ℝ) : ℝ :=
  |μx| + |μy| + max 0 (τ - σx) + max 0 (τ - σy)

/-- Direction diversity loss `L_dir = |μ_x| + |μ_y| + max(0, τ - σ_x) + max(0, τ - σ_y)`
computed empirically from the generated pseudo-gradients `gHat` and benign cluster center
`cBenign` (Section 4.6.2, `main.tex:363-371`). -/
noncomputable def directionDiversityLoss {m : ℕ} (τ : ℝ)
    (cBenign : EuclideanSpace ℝ (Fin 2)) (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  directionDiversityLossOfStats
    (pseudoGradMeanOffset 0 cBenign gHat)
    (pseudoGradMeanOffset 1 cBenign gHat)
    (pseudoGradStdOffset 0 cBenign gHat)
    (pseudoGradStdOffset 1 cBenign gHat)
    τ

/-- When all generated pseudo-gradients collapse onto the benign center `cBenign`, the directional
spread vanishes (`σ_x = σ_y = 0`) and `directionDiversityLoss` equals `2 * max 0 τ`
(`main.tex:371`). -/
theorem directionDiversityLoss_collapse {m : ℕ} (τ : ℝ)
    (cBenign : EuclideanSpace ℝ (Fin 2)) (gHat : Fin m → EuclideanSpace ℝ (Fin 2))
    (hcol : ∀ j : Fin m, gHat j = cBenign) :
    directionDiversityLoss τ cBenign gHat = 2 * max 0 τ := by
  have hmean : ∀ coord : Fin 2, pseudoGradMeanOffset coord cBenign gHat = 0 := by
    intro coord
    simp [pseudoGradMeanOffset, hcol]
  have hstd : ∀ coord : Fin 2, pseudoGradStdOffset coord cBenign gHat = 0 := by
    intro coord
    simp [pseudoGradStdOffset, hmean coord, hcol]
  simp [directionDiversityLoss, directionDiversityLossOfStats, hmean, hstd]
  ring

/-- Distance diversity loss `L_dis = (1 / n_gen) ∑_{i < j} max(0, ρ ε - ‖ĝ_i - ĝ_j‖)^2`
(Section 4.6.3, `main.tex:376`). -/
noncomputable def distanceDiversityLoss {m : ℕ} (ρ ε : ℝ)
    (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (m : ℝ)) * ∑ p ∈ orderedPairs m, (max 0 (ρ * ε - ‖gHat p.1 - gHat p.2‖)) ^ 2

/-- Total generator objective `L_G = L_clust + α * L_dir + β * L_dis`
computed from empirical pseudo-gradient statistics around `cBenign`
(Section 4.6.4, `main.tex:383`). -/
noncomputable def totalGeneratorLoss {m : ℕ} (w₀ w₁ α β τ ρ ε : ℝ)
    (cBenign : EuclideanSpace ℝ (Fin 2)) (y yHat : Fin m → ℝ)
    (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  clusteringClassLoss w₀ w₁ y yHat +
    α * directionDiversityLoss τ cBenign gHat +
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
theorem directionDiversityLoss_nonneg {m : ℕ} (τ : ℝ)
    (cBenign : EuclideanSpace ℝ (Fin 2)) (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ directionDiversityLoss τ cBenign gHat := by
  unfold directionDiversityLoss directionDiversityLossOfStats
  have h1 : 0 ≤ |pseudoGradMeanOffset 0 cBenign gHat| := abs_nonneg _
  have h2 : 0 ≤ |pseudoGradMeanOffset 1 cBenign gHat| := abs_nonneg _
  have h3 : 0 ≤ max (0 : ℝ) (τ - pseudoGradStdOffset 0 cBenign gHat) := le_max_left _ _
  have h4 : 0 ≤ max (0 : ℝ) (τ - pseudoGradStdOffset 1 cBenign gHat) := le_max_left _ _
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
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (τ ρ ε : ℝ) (cBenign : EuclideanSpace ℝ (Fin 2))
    {y yHat : Fin m → ℝ} (hy : ∀ j : Fin m, y j = 0 ∨ y j = 1)
    (hyHat : ∀ j : Fin m, 0 < yHat j ∧ yHat j < 1)
    (gHat : Fin m → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ totalGeneratorLoss w₀ w₁ α β τ ρ ε cBenign y yHat gHat := by
  unfold totalGeneratorLoss
  have h1 := clusteringClassLoss_nonneg hw₀ hw₁ hy hyHat
  have h2 := mul_nonneg hα (directionDiversityLoss_nonneg τ cBenign gHat)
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

/-- High-dimensional zero-mean `ℝ³` gradients for the Section 4 two-round PCA + DBSCAN witness. -/
noncomputable def witnessHighDimGrads : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![-(11 : ℝ) / 2, 0, 0], WithLp.toLp 2 ![-(9 : ℝ) / 2, 0, 0],
    WithLp.toLp 2 ![(9 : ℝ) / 2, 0, 0], WithLp.toLp 2 ![(11 : ℝ) / 2, 0, 0]]

private lemma witnessAllGrads_dist_eq (i j : Fin 4) :
    ‖witnessAllGrads i - witnessAllGrads j‖ = |witnessAllGrads i 0 - witnessAllGrads j 0| := by
  have hsq :
      ‖witnessAllGrads i - witnessAllGrads j‖ ^ 2 =
        (witnessAllGrads i 0 - witnessAllGrads j 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;>
      simp [witnessAllGrads, Fin.sum_univ_two, PiLp.sub_apply]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

private lemma witnessAllGrads_corePoint (i : Fin 4) :
    isCorePoint witnessAllGrads 1 2 i := by
  rw [isCorePoint_iff]
  have hsub :
      ({0, 1} : Finset (Fin 4)) ⊆ epsNeighbors witnessAllGrads 1 0 ∧
      ({0, 1} : Finset (Fin 4)) ⊆ epsNeighbors witnessAllGrads 1 1 ∧
      ({2, 3} : Finset (Fin 4)) ⊆ epsNeighbors witnessAllGrads 1 2 ∧
      ({2, 3} : Finset (Fin 4)) ⊆ epsNeighbors witnessAllGrads 1 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x hx <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx <;>
      rcases hx with rfl | rfl <;>
      rw [mem_epsNeighbors_iff, witnessAllGrads_dist_eq] <;>
      simp [witnessAllGrads] <;> norm_num
  fin_cases i
  · exact le_trans (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card)
      (Finset.card_le_card hsub.1)
  · exact le_trans (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card)
      (Finset.card_le_card hsub.2.1)
  · exact le_trans (by decide : 2 ≤ ({2, 3} : Finset (Fin 4)).card)
      (Finset.card_le_card hsub.2.2.1)
  · exact le_trans (by decide : 2 ≤ ({2, 3} : Finset (Fin 4)).card)
      (Finset.card_le_card hsub.2.2.2)

private lemma witnessAllGrads_coreConnected_01 :
    coreConnected witnessAllGrads 1 2 0 1 :=
  (coreConnected_iff _ _ _ _ _).mpr ⟨witnessAllGrads_corePoint 0, witnessAllGrads_corePoint 1,
    Relation.ReflTransGen.single ((coreAdj_iff _ _ _ _ _).mpr
      ⟨witnessAllGrads_corePoint 0, witnessAllGrads_corePoint 1,
        by rw [witnessAllGrads_dist_eq]; simp [witnessAllGrads]⟩)⟩

private lemma witnessAllGrads_coreConnected_23 :
    coreConnected witnessAllGrads 1 2 2 3 :=
  (coreConnected_iff _ _ _ _ _).mpr ⟨witnessAllGrads_corePoint 2, witnessAllGrads_corePoint 3,
    Relation.ReflTransGen.single ((coreAdj_iff _ _ _ _ _).mpr
      ⟨witnessAllGrads_corePoint 2, witnessAllGrads_corePoint 3,
        by rw [witnessAllGrads_dist_eq]; simp [witnessAllGrads]; norm_num⟩)⟩

private lemma witnessAllGrads_not_coreConnected_01_23 :
    ∀ a ∈ ({0, 1} : Finset (Fin 4)), ∀ b : Fin 4,
      Relation.ReflTransGen (coreAdj witnessAllGrads 1 2) a b →
      b ∈ ({0, 1} : Finset (Fin 4)) := by
  intro a ha b hab
  induction hab with
  | refl => exact ha
  | @tail x y _ hstep ih =>
      have hx : x = 0 ∨ x = 1 := by simpa using ih
      have hdist : ‖witnessAllGrads y - witnessAllGrads x‖ ≤ 1 :=
        ((coreAdj_iff _ _ _ _ _).mp hstep).2.2
      rw [witnessAllGrads_dist_eq] at hdist
      by_contra hnot
      have hy : y = 2 ∨ y = 3 := by
        fin_cases y <;> simp at hnot ⊢
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        (simp only [witnessAllGrads, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, WithLp.ofLp_toLp] at hdist; norm_num at hdist)

private lemma witnessAllGrads_dbscanCoreReps :
    dbscanCoreReps witnessAllGrads 1 2 = {0, 2} := by
  have hrep0 : coreRep witnessAllGrads 1 2 0 = 0 := by
    have hle := coreRep_le_of_coreConnected witnessAllGrads 1 2
      (coreConnected_refl witnessAllGrads 1 2 (witnessAllGrads_corePoint 0))
    exact Fin.ext (Nat.le_zero.mp hle)
  have hrep1 : coreRep witnessAllGrads 1 2 1 = 0 :=
    (coreRep_eq_of_coreConnected witnessAllGrads 1 2 witnessAllGrads_coreConnected_01).symm.trans
      hrep0
  have hrep2 : coreRep witnessAllGrads 1 2 2 = 2 := by
    have hmem := coreRep_mem_coreComponent witnessAllGrads 1 2 (witnessAllGrads_corePoint 2)
    have hconn := (mem_coreComponent_iff witnessAllGrads 1 2 2 _).mp hmem
    have hle : coreRep witnessAllGrads 1 2 2 ≤ 2 :=
      coreRep_le_of_coreConnected witnessAllGrads 1 2
        (coreConnected_refl witnessAllGrads 1 2 (witnessAllGrads_corePoint 2))
    have hnot01 : coreRep witnessAllGrads 1 2 2 ∉ ({0, 1} : Finset (Fin 4)) := by
      intro hin
      have h2 := witnessAllGrads_not_coreConnected_01_23 _ hin 2
        ((coreConnected_iff _ _ _ _ _).mp (coreConnected_symm witnessAllGrads 1 2 hconn)).2.2
      simp at h2
    have hne0 : coreRep witnessAllGrads 1 2 2 ≠ 0 := fun h ↦ hnot01 (by simp [h])
    have hne1 : coreRep witnessAllGrads 1 2 2 ≠ 1 := fun h ↦ hnot01 (by simp [h])
    exact Fin.ext (by
      have hv0 : (coreRep witnessAllGrads 1 2 2).1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have hv1 : (coreRep witnessAllGrads 1 2 2).1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      have hle' : (coreRep witnessAllGrads 1 2 2).1 ≤ 2 := hle
      omega)
  have hrep3 : coreRep witnessAllGrads 1 2 3 = 2 :=
    (coreRep_eq_of_coreConnected witnessAllGrads 1 2 witnessAllGrads_coreConnected_23).symm.trans
      hrep2
  ext r
  simp only [mem_dbscanCoreReps_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, _, rfl⟩
    fin_cases i <;> simp [hrep0, hrep1, hrep2, hrep3]
  · rintro (rfl | rfl)
    · exact ⟨0, witnessAllGrads_corePoint 0, hrep0⟩
    · exact ⟨2, witnessAllGrads_corePoint 2, hrep2⟩

private lemma witnessHighDimGrads_proj_dist_eq (i j : Fin 4) :
    ‖canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads i) -
        canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads j)‖ =
      ‖witnessAllGrads i - witnessAllGrads j‖ := by
  have hmean : sampleMean witnessHighDimGrads = 0 := by
    refine sampleMean_eq_zero_of_sum_eq_zero ?_
    ext k
    fin_cases k <;> simp [witnessHighDimGrads, Fin.sum_univ_four]; ring
  have hcov : unbiasedSampleCov witnessHighDimGrads =
      Matrix.diagonal ![(101 : ℝ) / 3, 0, 0] := by
    ext a b
    rw [unbiasedSampleCov_apply, hmean]
    fin_cases a <;> fin_cases b <;> simp [witnessHighDimGrads, Fin.sum_univ_four]; norm_num
  have hval : pcaEigenvalues witnessHighDimGrads = ![(101 : ℝ) / 3, 0, 0] :=
    pcaEigenvalues_eq_of_cov_eq_diagonal witnessHighDimGrads hcov (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num)
  have hlam2 : pcaEigenvalues witnessHighDimGrads ⟨1, by omega⟩ = 0 := by
    simp [hval]
  have hle :
      ‖canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads i) -
          canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads j)‖ ≤
        ‖witnessHighDimGrads i - witnessHighDimGrads j‖ :=
    norm_canonicalPCAProject2D_sub_le witnessHighDimGrads (by decide)
      (witnessHighDimGrads i) (witnessHighDimGrads j)
  have hge :
      ‖witnessHighDimGrads i - witnessHighDimGrads j‖ ≤
        ‖canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads i) -
          canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads j)‖ := by
    set δ := ‖canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads i) -
      canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads j)‖
    have hsq := pca_high_dim_dist_sq_le (by decide : 2 ≤ 4) (by decide : 2 ≤ 3)
      witnessHighDimGrads i j (γ := δ) (ε := 1) (by simpa using le_rfl)
    rw [hlam2] at hsq
    have hsq' : ‖witnessHighDimGrads i - witnessHighDimGrads j‖ ^ 2 ≤ δ ^ 2 := by
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq'
  have hhd_eq : ‖witnessHighDimGrads i - witnessHighDimGrads j‖ =
      ‖witnessAllGrads i - witnessAllGrads j‖ := by
    have hsq :
        ‖witnessHighDimGrads i - witnessHighDimGrads j‖ ^ 2 =
          ‖witnessAllGrads i - witnessAllGrads j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      fin_cases i <;> fin_cases j <;>
        simp [witnessHighDimGrads, witnessAllGrads, Fin.sum_univ_three, Fin.sum_univ_two,
          PiLp.sub_apply] <;> norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hhd_eq]
  exact le_antisymm hle hge

/-- Concrete non-degenerate witness exercising radius selection (`k = 3`, `r = 1/2`), full DBSCAN
density-reachability clustering (`n = 4`, `c = 2`), DBSCAN-backed Algorithm 1 filtering
(`filterGradients`), two-round PCA + re-PCA + re-clustering (`secondRoundRetained` on `ℝ³`
gradients), and empirical `totalGeneratorLoss` around the detected benign center. -/
theorem algorithm_nonvacuity_witness :
    0 < selectClusteringRadius (by decide : 2 ≤ 3) witnessKnownGrads (1 / 2) ∧
      (dbscan witnessAllGrads 1 2).numClusters = 2 ∧
      (0 : Fin 4) ∈ filterGradients witnessAllGrads ({0, 1} : Finset (Fin 4)) 0 1 1 2 2 ∧
      (2 : Fin 4) ∉ filterGradients witnessAllGrads ({0, 1} : Finset (Fin 4)) 0 1 1 2 2 ∧
      (0 : Fin 4) ∈
        secondRoundRetained (by decide : 2 ≤ 3) witnessHighDimGrads ({0, 1} : Finset (Fin 4))
          0 1 1 2 2 ![WithLp.toLp 2 ![(1 / 2 : ℝ), 0]] ∧
      (2 : Fin 4) ∉
        secondRoundRetained (by decide : 2 ≤ 3) witnessHighDimGrads ({0, 1} : Finset (Fin 4))
          0 1 1 2 2 ![WithLp.toLp 2 ![(1 / 2 : ℝ), 0]] ∧
      0 < totalGeneratorLoss 1 2 1 1 1 1 1 (WithLp.toLp 2 ![(1 / 2 : ℝ), 0])
        ![(1 : ℝ), 0] ![sigmoid 0, sigmoid 0]
        ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]] := by
  set gKnown := witnessKnownGrads
  set gAll := witnessAllGrads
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
  have hnum : (dbscan gAll 1 2).numClusters = 2 := by
    rw [dbscan_numClusters_eq]
    dsimp [gAll]
    rw [witnessAllGrads_dbscanCoreReps]
    decide
  rcases dbscan_label_core_isSome gAll 1 2 (witnessAllGrads_corePoint 0) with ⟨l0, hl0⟩
  rcases dbscan_label_core_isSome gAll 1 2 (witnessAllGrads_corePoint 2) with ⟨l2, hl2⟩
  have hl1 : (dbscan gAll 1 2).label 1 = some l0 :=
    ((dbscan_label_core_eq_iff gAll 1 2 (witnessAllGrads_corePoint 0)
      (witnessAllGrads_corePoint 1)).mpr witnessAllGrads_coreConnected_01).symm.trans hl0
  have hl_ne2 : (dbscan gAll 1 2).label 2 ≠ (dbscan gAll 1 2).label 0 := by
    intro hEq
    have hc := (dbscan_label_core_eq_iff gAll 1 2 (witnessAllGrads_corePoint 2)
      (witnessAllGrads_corePoint 0)).mp hEq
    have hmem := witnessAllGrads_not_coreConnected_01_23 0 (by simp) 2
      ((coreConnected_iff _ _ _ _ _).mp (coreConnected_symm witnessAllGrads 1 2 hc)).2.2
    simp at hmem
  have hlroot : rootClusterLabel (dbscan gAll 1 2).label 0 1 = some l0 := by
    simp [rootClusterLabel, hl0, hl1]
  have hmem0 : (0 : Fin 4) ∈ filterGradients gAll known 0 1 1 2 2 := by
    rw [mem_filterGradients_iff]
    left
    refine ⟨?_, ⟨0, by simp [known], by norm_num⟩⟩
    rw [hlroot, selectBenignLabel_some, hl0]
  have hnotmem2 : (2 : Fin 4) ∉ filterGradients gAll known 0 1 1 2 2 := by
    rw [mem_filterGradients_iff]
    rintro (⟨hlab, _⟩ | hnone)
    · rw [hlroot, selectBenignLabel_some] at hlab
      exact hl_ne2 (hlab.trans hl0.symm)
    · rw [hl2] at hnone
      simp at hnone
  -- Round-2 re-PCA + re-clustering witness on `witnessHighDimGrads`
  let G1 := filterGradients
    (fun i ↦ canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads i))
    known 0 1 1 2 2
  have hG1_eq : G1 = known := by
    have hproj_dist : ∀ i j : Fin 4,
        ‖canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads i) -
            canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads j)‖ =
          ‖witnessAllGrads i - witnessAllGrads j‖ :=
      witnessHighDimGrads_proj_dist_eq
    -- The round-1 PCA projections have identical pairwise distances to `witnessAllGrads`,
    -- so `dbscan` produces the exact same clusters and `G1 = {0, 1}`.
    have hcore : ∀ i : Fin 4,
        isCorePoint
          (fun j ↦ canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads j))
          1 2 i ↔ isCorePoint witnessAllGrads 1 2 i := by
      intro i
      rw [isCorePoint_iff, isCorePoint_iff]
      have heps :
          epsNeighbors
              (fun j ↦ canonicalPCAProject2D witnessHighDimGrads (by decide)
                (witnessHighDimGrads j)) 1 i =
            epsNeighbors witnessAllGrads 1 i := by
        ext j
        rw [mem_epsNeighbors_iff, mem_epsNeighbors_iff, hproj_dist j i]
      rw [heps]
    have hadj : ∀ a b : Fin 4,
        coreAdj
            (fun j ↦ canonicalPCAProject2D witnessHighDimGrads (by decide)
              (witnessHighDimGrads j)) 1 2 a b ↔
          coreAdj witnessAllGrads 1 2 a b := by
      intro a b
      rw [coreAdj_iff, coreAdj_iff, hcore a, hcore b, hproj_dist b a]
    have hconn : ∀ a b : Fin 4,
        coreConnected
            (fun j ↦ canonicalPCAProject2D witnessHighDimGrads (by decide)
              (witnessHighDimGrads j)) 1 2 a b ↔
          coreConnected witnessAllGrads 1 2 a b := by
      intro a b
      have hrt :
          Relation.ReflTransGen
              (coreAdj (fun j ↦ canonicalPCAProject2D witnessHighDimGrads (by decide)
                (witnessHighDimGrads j)) 1 2) a b ↔
            Relation.ReflTransGen (coreAdj witnessAllGrads 1 2) a b := by
        constructor
        · intro h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hadj _ _).mp hstep)
        · intro h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hadj _ _).mpr hstep)
      rw [coreConnected_iff, coreConnected_iff, hcore a, hcore b, hrt]
    let g1 := fun j ↦ canonicalPCAProject2D witnessHighDimGrads (by decide) (witnessHighDimGrads j)
    have hg1_core : ∀ i : Fin 4, isCorePoint g1 1 2 i := fun i ↦
      (hcore i).mpr (witnessAllGrads_corePoint i)
    have hg1_01 : (dbscan g1 1 2).label 0 = (dbscan g1 1 2).label 1 :=
      (dbscan_label_core_eq_iff g1 1 2 (hg1_core 0) (hg1_core 1)).mpr
        ((hconn 0 1).mpr witnessAllGrads_coreConnected_01)
    have hg1_ne2 : (dbscan g1 1 2).label 2 ≠ (dbscan g1 1 2).label 0 := by
      intro hEq
      have hc02 := (dbscan_label_core_eq_iff g1 1 2 (hg1_core 2) (hg1_core 0)).mp hEq
      have hc02' := (hconn 2 0).mp hc02
      have hmem := witnessAllGrads_not_coreConnected_01_23 0 (by simp) 2
        ((coreConnected_iff _ _ _ _ _).mp (coreConnected_symm witnessAllGrads 1 2 hc02')).2.2
      simp at hmem
    have hg1_ne3 : (dbscan g1 1 2).label 3 ≠ (dbscan g1 1 2).label 0 := by
      intro hEq
      have hc03 := (dbscan_label_core_eq_iff g1 1 2 (hg1_core 3) (hg1_core 0)).mp hEq
      have hc03' := (hconn 3 0).mp hc03
      have hmem := witnessAllGrads_not_coreConnected_01_23 0 (by simp) 3
        ((coreConnected_iff _ _ _ _ _).mp (coreConnected_symm witnessAllGrads 1 2 hc03')).2.2
      simp at hmem
    rcases dbscan_label_core_isSome g1 1 2 (hg1_core 0) with ⟨l0', hl0'⟩
    rcases dbscan_label_core_isSome g1 1 2 (hg1_core 2) with ⟨l2', hl2'⟩
    rcases dbscan_label_core_isSome g1 1 2 (hg1_core 3) with ⟨l3', hl3'⟩
    have hl1' : (dbscan g1 1 2).label 1 = some l0' := hg1_01.symm.trans hl0'
    have hlroot' : rootClusterLabel (dbscan g1 1 2).label 0 1 = some l0' := by
      simp [rootClusterLabel, hl0', hl1']
    ext i
    rw [mem_filterGradients_iff]
    dsimp only
    rw [hlroot', selectBenignLabel_some]
    fin_cases i
    · constructor
      · intro _; simp [known]
      · intro _; left; refine ⟨hl0', ⟨0, by simp [known], by norm_num⟩⟩
    · constructor
      · intro _; simp [known]
      · intro _; left
        refine ⟨hl1', ⟨1, by simp [known], by norm_num⟩⟩
    · constructor
      · rintro (⟨hEq, _⟩ | hnone)
        · exact absurd (hEq.trans hl0'.symm) hg1_ne2
        · have hnone' : (dbscan g1 1 2).label 2 = none := hnone
          rw [hl2'] at hnone'
          simp at hnone'
      · intro h; simp [known] at h
    · constructor
      · rintro (⟨hEq, _⟩ | hnone)
        · exact absurd (hEq.trans hl0'.symm) hg1_ne3
        · have hnone' : (dbscan g1 1 2).label 3 = none := hnone
          rw [hl3'] at hnone'
          simp at hnone'
      · intro h; simp [known] at h
  have h2_not_ret :
      (2 : Fin 4) ∉ secondRoundRetained (by decide : 2 ≤ 3) witnessHighDimGrads known 0 1 1 2 2
        ![WithLp.toLp 2 ![(1 / 2 : ℝ), 0]] := by
    intro hmem
    have hsub := secondRoundRetained_subset_union_known (by decide : 2 ≤ 3) witnessHighDimGrads
      known 0 1 1 2 2 ![WithLp.toLp 2 ![(1 / 2 : ℝ), 0]] hmem
    change (2 : Fin 4) ∈ G1 ∪ known at hsub
    rw [hG1_eq] at hsub
    simp [known] at hsub
  have h0_ret :
      (0 : Fin 4) ∈ secondRoundRetained (by decide : 2 ≤ 3) witnessHighDimGrads known 0 1 1 2 2
        ![WithLp.toLp 2 ![(1 / 2 : ℝ), 0]] := by
    dsimp only [secondRoundRetained]
    set gHat : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![(1 / 2 : ℝ), 0]]
    set e₁ := G1.orderIsoOfFin rfl
    set G_ret : Fin G1.card → EuclideanSpace ℝ (Fin 3) := fun t ↦ witnessHighDimGrads (e₁ t).1
    set g₂ : Fin G1.card → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ canonicalPCAProject2D G_ret (by decide) (G_ret t)
    set gMerged : Fin (G1.card + 1) → EuclideanSpace ℝ (Fin 2) := Fin.addCases g₂ gHat
    set db₂ := dbscan gMerged 1 2
    have h0_G1 : (0 : Fin 4) ∈ G1 := by rw [hG1_eq]; simp [known]
    have h1_G1 : (1 : Fin 4) ∈ G1 := by rw [hG1_eq]; simp [known]
    let t0 : Fin G1.card := e₁.symm ⟨0, h0_G1⟩
    let t1 : Fin G1.card := e₁.symm ⟨1, h1_G1⟩
    have hG_ret_0 : G_ret t0 = witnessHighDimGrads 0 := by
      simp only [G_ret, t0, e₁.apply_symm_apply]
    have hG_ret_1 : G_ret t1 = witnessHighDimGrads 1 := by
      simp only [G_ret, t1, e₁.apply_symm_apply]
    have hdist01 : ‖g₂ t0 - g₂ t1‖ ≤ 1 := by
      have hle := norm_canonicalPCAProject2D_sub_le G_ret (by decide) (G_ret t0) (G_ret t1)
      have hG01 : ‖witnessHighDimGrads 0 - witnessHighDimGrads 1‖ = 1 := by
        have hsq : ‖witnessHighDimGrads 0 - witnessHighDimGrads 1‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [witnessHighDimGrads, Fin.sum_univ_three]
          norm_num
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
        norm_num
      dsimp only [g₂]
      rw [hG_ret_0, hG_ret_1, hG01] at hle
      rw [hG_ret_0, hG_ret_1]
      exact hle
    have hne01 : t0 ≠ t1 := by
      intro hEq
      have h01 := congrArg (fun t ↦ (e₁ t).1) hEq
      simp [t0, t1] at h01
    have hcore0 : isCorePoint gMerged 1 2 (Fin.castAdd 1 t0) := by
      rw [isCorePoint_iff]
      have hsub :
          ({Fin.castAdd 1 t0, Fin.castAdd 1 t1} : Finset (Fin (G1.card + 1))) ⊆
            epsNeighbors gMerged 1 (Fin.castAdd 1 t0) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_epsNeighbors_iff]
        rcases hx with rfl | rfl
        · simp
        · simp only [gMerged, Fin.addCases_left]
          rw [norm_sub_rev]
          exact hdist01
      have hcard2 :
          ({Fin.castAdd 1 t0, Fin.castAdd 1 t1} : Finset (Fin (G1.card + 1))).card = 2 := by
        rw [Finset.card_pair]
        intro hEq
        have hval : (Fin.castAdd 1 t0).1 = (Fin.castAdd 1 t1).1 := congrArg Fin.val hEq
        exact hne01 (Fin.ext (by simpa using hval))
      exact le_trans (le_of_eq hcard2.symm) (Finset.card_le_card hsub)
    have hcore1 : isCorePoint gMerged 1 2 (Fin.castAdd 1 t1) := by
      rw [isCorePoint_iff]
      have hsub :
          ({Fin.castAdd 1 t0, Fin.castAdd 1 t1} : Finset (Fin (G1.card + 1))) ⊆
            epsNeighbors gMerged 1 (Fin.castAdd 1 t1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_epsNeighbors_iff]
        rcases hx with rfl | rfl
        · simp only [gMerged, Fin.addCases_left]
          exact hdist01
        · simp
      have hcard2 :
          ({Fin.castAdd 1 t0, Fin.castAdd 1 t1} : Finset (Fin (G1.card + 1))).card = 2 := by
        rw [Finset.card_pair]
        intro hEq
        have hval : (Fin.castAdd 1 t0).1 = (Fin.castAdd 1 t1).1 := congrArg Fin.val hEq
        exact hne01 (Fin.ext (by simpa using hval))
      exact le_trans (le_of_eq hcard2.symm) (Finset.card_le_card hsub)
    have hconn01 : coreConnected gMerged 1 2 (Fin.castAdd 1 t0) (Fin.castAdd 1 t1) :=
      (coreConnected_iff _ _ _ _ _).mpr
        ⟨hcore0, hcore1, Relation.ReflTransGen.single ((coreAdj_iff _ _ _ _ _).mpr
          ⟨hcore0, hcore1, by
            simp only [gMerged, Fin.addCases_left]
            rw [norm_sub_rev]
            exact hdist01⟩)⟩
    have hlab_eq : db₂.label (Fin.castAdd 1 t0) = db₂.label (Fin.castAdd 1 t1) :=
      (dbscan_label_core_eq_iff gMerged 1 2 hcore0 hcore1).mpr hconn01
    rcases dbscan_label_core_isSome gMerged 1 2 hcore0 with ⟨l, hl⟩
    have hl1₂ : db₂.label (Fin.castAdd 1 t1) = some l := hlab_eq.symm.trans hl
    have hlroot2 :
        (if h₁ : (0 : Fin 4) ∈ G1 then
            if h₂ : (1 : Fin 4) ∈ G1 then
              rootClusterLabel db₂.label
                (Fin.castAdd 1 (e₁.symm ⟨0, h₁⟩)) (Fin.castAdd 1 (e₁.symm ⟨1, h₂⟩))
            else none
          else none) = some l := by
      split_ifs
      have h0' : db₂.label (Fin.castAdd 1 (e₁.symm ⟨0, ‹_›⟩)) = some l := hl
      have h1' : db₂.label (Fin.castAdd 1 (e₁.symm ⟨1, ‹_›⟩)) = some l := hl1₂
      simp [rootClusterLabel, h0', h1']
    rw [hlroot2, selectBenignLabel_some]
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨h0_G1, h0_G1, hl, ⟨0, by simp [known], by norm_num⟩⟩
  have hloss_pos :
      0 < totalGeneratorLoss 1 2 1 1 1 1 1 (WithLp.toLp 2 ![(1 / 2 : ℝ), 0])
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
    have hdir_nn := directionDiversityLoss_nonneg 1 (WithLp.toLp 2 ![(1 / 2 : ℝ), 0])
      ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0]]
    have hdis_nn := distanceDiversityLoss_nonneg 1 1
      ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![1, 0]]
    linarith
  exact ⟨hrad_pos, hnum, hmem0, hnotmem2, h0_ret, h2_not_ret, hloss_pos⟩

end Witness

attribute [nolint defsWithUnderscore] orderedPairs sortedPairwiseDistances radiusIndex
  selectClusteringRadius selectRootPair rootAvgDist argminFin selectBenignLabel
  refinedBenignSet rootClusterLabel filterGradientsFromDBSCAN filterGradients
  secondRoundRetained aggregateGradients globalModelUpdate encAggRound sigmoid
  GeneratorWeights.W1 GeneratorWeights.b1 GeneratorWeights.W2 GeneratorWeights.b2
  GeneratorWeights.W3 GeneratorWeights.b3 GeneratorWeights.Wg GeneratorWeights.bg
  GeneratorWeights.wy tanhLayer generatorHidden3 generatorPseudoGrad
  generatorConfidence clusteringClassLoss pseudoGradMeanOffset pseudoGradStdOffset
  directionDiversityLossOfStats directionDiversityLoss distanceDiversityLoss
  totalGeneratorLoss witnessKnownGrads witnessAllGrads witnessHighDimGrads

end Papers.arxiv_2605_22506
