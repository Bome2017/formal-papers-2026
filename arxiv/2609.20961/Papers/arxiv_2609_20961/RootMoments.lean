module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Papers.arxiv_2609_20961.GraphSubsets

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Root Conditioning Recursions and Moment-Change Bounds on Trees

Formalization of root occupation odds, logarithmic fugacity-to-odds ratios, and conditional first-
and second-moment differences under single-vertex conditioning in the hard-core model, together
with their exact recursions across child subtrees of a finite rooted tree, the path-product
unrolling formula for the mean difference, the interpolated scalar log-odds inequality, and
sublinear $O(n_v^a)$ and $O(n_v^{2a})$ bounds on root-occupation-weighted squared mean and variance
changes.

## Main declarations

- `Papers.arxiv_2609_20961.rootOdds`, `Papers.arxiv_2609_20961.rootLogRatio`,
  `Papers.arxiv_2609_20961.rootMeanDiff`, `Papers.arxiv_2609_20961.rootVarDiff`: root
  occupation odds $r_v$, log-ratio $y_v = \log(\lambda / r_v)$, conditional mean difference
  $\delta_v$, and conditional variance difference $\gamma_v$.
- `Papers.arxiv_2609_20961.hasDerivAt_log_rootOdds`,
  `Papers.arxiv_2609_20961.hasDerivAt_rootMeanDiff`: log-derivative relations
  $\delta_v = \lambda \frac{d}{d\lambda} \log r_v$ and
  $\gamma_v = \lambda \frac{d}{d\lambda} \delta_v$.
- `Papers.arxiv_2609_20961.childSubtree`, `Papers.arxiv_2609_20961.childRoot`,
  `Papers.arxiv_2609_20961.rootOdds_tree_eq_mul_prod_inv`,
  `Papers.arxiv_2609_20961.rootLogRatio_tree_eq_sum_log`,
  `Papers.arxiv_2609_20961.rootMeanDiff_tree_eq`,
  `Papers.arxiv_2609_20961.rootVarDiff_tree_eq`: child branch subtrees and exact root recursions
  on finite trees.
- `Papers.arxiv_2609_20961.exists_scalar_estimate`: uniform contraction constant $\rho \in (0,1)$
  at an interpolated exponent $p \in (3/2, 2)$ over $\lambda \in [1/4, 12]$ and $y \ge 0$.
- `Papers.arxiv_2609_20961.rootPathOccProd`,
  `Papers.arxiv_2609_20961.rootMeanDiff_tree_eq_sum_alternating`,
  `Papers.arxiv_2609_20961.exists_root_moment_bounds`: path occupation-probability product
  $Q(u)$, alternating-sum formula for $\delta_v$, and uniform exponent $a \in (2/3, 1)$ and
  constant $C > 0$ bounding $q_v (1 - q_v) \delta_v^2 \le C n_v^a$ and
  $q_v (1 - q_v) \gamma_v^2 \le C n_v^{2a}$ across all finite trees and $\lambda \in [1/4, 12]$.

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 4, Equations , ,
  , , Lemma 4.2,
  and Proposition 4.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open SimpleGraph

/-! ### 1. Root Quantities, Isomorphism Invariance, and Log-Derivative Identities -/

section RootQuantities

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Root occupation odds $r_v = \lambda Z_{G - N[v]}(\lambda) / Z_{G - v}(\lambda)$ at vertex `v`
under the hard-core model. -/
noncomputable def rootOdds (G : SimpleGraph V) (v : V) (lam : ℝ) : ℝ :=
  lam * partitionFun (deleteClosedNhbd G v) lam / partitionFun (deleteVertex G v) lam

/-- Definitional unfolding of `rootOdds`. -/
lemma rootOdds_def (G : SimpleGraph V) (v : V) (lam : ℝ) :
    rootOdds G v lam =
      lam * partitionFun (deleteClosedNhbd G v) lam / partitionFun (deleteVertex G v) lam := by
  rfl

/-- Logarithmic fugacity-to-odds ratio $y_v = \log(\lambda / r_v)$ at vertex `v`. -/
noncomputable def rootLogRatio (G : SimpleGraph V) (v : V) (lam : ℝ) : ℝ :=
  Real.log (lam / rootOdds G v lam)

/-- Definitional unfolding of `rootLogRatio`. -/
lemma rootLogRatio_def (G : SimpleGraph V) (v : V) (lam : ℝ) :
    rootLogRatio G v lam = Real.log (lam / rootOdds G v lam) := by rfl

/-- Difference $\delta_v = 1 + \mu_{G - N[v]} - \mu_{G - v}$ between the conditional expected
independent-set size when `v` is occupied and when `v` is absent. -/
noncomputable def rootMeanDiff (G : SimpleGraph V) (v : V) (lam : ℝ) : ℝ :=
  1 + hardCoreMean (deleteClosedNhbd G v) lam - hardCoreMean (deleteVertex G v) lam

/-- Definitional unfolding of `rootMeanDiff`. -/
lemma rootMeanDiff_def (G : SimpleGraph V) (v : V) (lam : ℝ) :
    rootMeanDiff G v lam =
      1 + hardCoreMean (deleteClosedNhbd G v) lam - hardCoreMean (deleteVertex G v) lam := by rfl

/-- Difference $\gamma_v = \sigma^2_{G - N[v]} - \sigma^2_{G - v}$ between the conditional variance
of the independent-set size when `v` is occupied and when `v` is absent. -/
noncomputable def rootVarDiff (G : SimpleGraph V) (v : V) (lam : ℝ) : ℝ :=
  hardCoreVar (deleteClosedNhbd G v) lam - hardCoreVar (deleteVertex G v) lam

/-- Definitional unfolding of `rootVarDiff`. -/
lemma rootVarDiff_def (G : SimpleGraph V) (v : V) (lam : ℝ) :
    rootVarDiff G v lam =
      hardCoreVar (deleteClosedNhbd G v) lam - hardCoreVar (deleteVertex G v) lam := by rfl

/-- For nonnegative fugacity, `rootOdds G v lam` is nonnegative. -/
lemma rootOdds_nonneg (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ rootOdds G v lam := by
  rw [rootOdds_def]
  exact div_nonneg (mul_nonneg hlam (partitionFun_pos (deleteClosedNhbd G v) hlam).le)
    (partitionFun_pos (deleteVertex G v) hlam).le

/-- For positive fugacity, `rootOdds G v lam` is strictly positive. -/
theorem rootOdds_pos (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 < lam) :
    0 < rootOdds G v lam := by
  rw [rootOdds_def]
  exact div_pos (mul_pos hlam (partitionFun_pos (deleteClosedNhbd G v) hlam.le))
    (partitionFun_pos (deleteVertex G v) hlam.le)

/-- Partition function identity $Z_G(\lambda) = (1 + r_v) Z_{G - v}(\lambda)$ for
$\lambda \ge 0$. -/
theorem partitionFun_eq_one_add_rootOdds_mul (G : SimpleGraph V) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    partitionFun G lam = (1 + rootOdds G v lam) * partitionFun (deleteVertex G v) lam := by
  have hZ0 := (partitionFun_pos (deleteVertex G v) hlam).ne'
  rw [partitionFun_eq_deleteVertex_add G v lam, rootOdds_def]; field_simp [hZ0]

/-- Occupation probability $q_v = r_v / (1 + r_v)$ in terms of `rootOdds` for $\lambda \ge 0$. -/
theorem hardCoreOccProb_eq_rootOdds_div (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreOccProb G lam v = rootOdds G v lam / (1 + rootOdds G v lam) := by
  have hZ0 := (partitionFun_pos (deleteVertex G v) hlam).ne'
  have h1r : 1 + rootOdds G v lam ≠ 0 := by linarith [rootOdds_nonneg G v hlam]
  rw [hardCoreOccProb_eq_div, partitionFun_eq_one_add_rootOdds_mul G v hlam, rootOdds_def]
  field_simp [hZ0, h1r]

/-- Complementary absence probability $1 - q_v = (1 + r_v)^{-1}$ for $\lambda \ge 0$. -/
lemma one_sub_hardCoreOccProb_eq_inv_one_add_rootOdds (G : SimpleGraph V) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    1 - hardCoreOccProb G lam v = (1 + rootOdds G v lam)⁻¹ := by
  have h1r : 1 + rootOdds G v lam ≠ 0 := by linarith [rootOdds_nonneg G v hlam]
  rw [hardCoreOccProb_eq_rootOdds_div G v hlam]; field_simp [h1r]; ring

/-- Marginal occupation probability is nonnegative for $\lambda \ge 0$. -/
lemma hardCoreOccProb_nonneg (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ hardCoreOccProb G lam v := by
  have hr := rootOdds_nonneg G v hlam; rw [hardCoreOccProb_eq_rootOdds_div G v hlam]; positivity

/-- Marginal absence probability $1 - q_v$ is nonnegative for $\lambda \ge 0$. -/
lemma one_sub_hardCoreOccProb_nonneg (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ 1 - hardCoreOccProb G lam v := by
  have hr := rootOdds_nonneg G v hlam
  rw [one_sub_hardCoreOccProb_eq_inv_one_add_rootOdds G v hlam]; positivity

/-- Root occupation odds as the ratio $q_v / (1 - q_v)$ for $\lambda \ge 0$. -/
theorem rootOdds_eq_hardCoreOccProb_div (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    rootOdds G v lam = hardCoreOccProb G lam v / (1 - hardCoreOccProb G lam v) := by
  have hZ := (partitionFun_pos G hlam).ne'
  have hZ0 := (partitionFun_pos (deleteVertex G v) hlam).ne'
  rw [one_sub_hardCoreOccProb_eq_div G v hlam, hardCoreOccProb_eq_div, rootOdds_def]
  field_simp [hZ, hZ0]

/-- Indicator variance $q_v (1 - q_v)$ is at most $r_v$ for $\lambda \ge 0$. -/
lemma hardCoreOccProb_mul_one_sub_le_rootOdds (G : SimpleGraph V) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    hardCoreOccProb G lam v * (1 - hardCoreOccProb G lam v) ≤ rootOdds G v lam := by
  have hr := rootOdds_nonneg G v hlam
  rw [one_sub_hardCoreOccProb_eq_inv_one_add_rootOdds G v hlam,
    hardCoreOccProb_eq_rootOdds_div G v hlam, ← div_eq_mul_inv, div_div, ← sq]
  exact div_le_self hr (by nlinarith)

/-- Nonnegativity of the root indicator variance $q_v (1 - q_v)$ for $\lambda \ge 0$. -/
lemma hardCoreOccProb_mul_one_sub_nonneg (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ hardCoreOccProb G lam v * (1 - hardCoreOccProb G lam v) :=
  mul_nonneg (hardCoreOccProb_nonneg G v hlam) (one_sub_hardCoreOccProb_nonneg G v hlam)

/-- Exponential representation $r_v = \lambda e^{-y_v}$ for $\lambda > 0$. -/
lemma mul_exp_neg_rootLogRatio (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 < lam) :
    lam * Real.exp (-rootLogRatio G v lam) = rootOdds G v lam := by
  have hr := rootOdds_pos G v hlam
  rw [rootLogRatio_def, Real.exp_neg, Real.exp_log (div_pos hlam hr), inv_div,
    mul_div_cancel₀ _ hlam.ne']

/-- Conditional mean decomposition $\mu_G = \mu_{G - v} + q_v \delta_v$ for $\lambda \ge 0$. -/
lemma hardCoreMean_eq_deleteVertex_add_rootMeanDiff (G : SimpleGraph V) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    hardCoreMean G lam =
      hardCoreMean (deleteVertex G v) lam + hardCoreOccProb G lam v * rootMeanDiff G v lam := by
  rw [rootMeanDiff_def, hardCoreMean_eq_deleteVertex_add G v hlam]

/-- Conditional variance decomposition
$\sigma^2_G = \sigma^2_{G - v} + q_v \gamma_v + q_v (1 - q_v) \delta_v^2$ for $\lambda \ge 0$. -/
lemma hardCoreVar_eq_deleteVertex_add_rootVarDiff (G : SimpleGraph V) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    hardCoreVar G lam =
      hardCoreVar (deleteVertex G v) lam + hardCoreOccProb G lam v * rootVarDiff G v lam +
        hardCoreOccProb G lam v * (1 - hardCoreOccProb G lam v) * rootMeanDiff G v lam ^ 2 := by
  rw [rootVarDiff_def, rootMeanDiff_def, hardCoreVar_eq_deleteVertex_add G v hlam]

/-- First root log-derivative identity $\lambda \frac{d}{d\lambda} \log r_v = \delta_v$ for
$\lambda > 0$. -/
theorem hasDerivAt_log_rootOdds (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun x ↦ Real.log (rootOdds G v x)) (rootMeanDiff G v lam / lam) lam := by
  have heq : (fun x ↦ Real.log (rootOdds G v x)) =ᶠ[nhds lam]
      fun x ↦ Real.log x + Real.log (partitionFun (deleteClosedNhbd G v) x) -
        Real.log (partitionFun (deleteVertex G v) x) := by
    filter_upwards [Ioi_mem_nhds hlam] with x hx
    have hZ1 := partitionFun_pos (deleteClosedNhbd G v) hx.le
    have hZ0 := partitionFun_pos (deleteVertex G v) hx.le
    rw [rootOdds_def, Real.log_div (mul_pos hx hZ1).ne' hZ0.ne', Real.log_mul hx.ne' hZ1.ne']
  have hd_id : HasDerivAt Real.log (1 / lam) lam := by
    simpa [one_div] using (hasDerivAt_id' lam).log hlam.ne'
  have hd := (hd_id.add (hasDerivAt_log_partitionFun (deleteClosedNhbd G v) hlam)).sub
    (hasDerivAt_log_partitionFun (deleteVertex G v) hlam)
  rw [show 1 / lam + hardCoreMean (deleteClosedNhbd G v) lam / lam -
      hardCoreMean (deleteVertex G v) lam / lam = rootMeanDiff G v lam / lam by
    rw [rootMeanDiff_def]; ring] at hd
  exact hd.congr_of_eventuallyEq heq

/-- Second root log-derivative identity $\lambda \frac{d}{d\lambda} \delta_v = \gamma_v$ for
$\lambda > 0$. -/
theorem hasDerivAt_rootMeanDiff (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (rootMeanDiff G v) (rootVarDiff G v lam / lam) lam := by
  rw [show rootMeanDiff G v = fun x ↦
    1 + hardCoreMean (deleteClosedNhbd G v) x - hardCoreMean (deleteVertex G v) x from
    funext (rootMeanDiff_def G v)]
  have hd := ((hasDerivAt_const lam (1 : ℝ)).add
    (hasDerivAt_hardCoreMean (deleteClosedNhbd G v) hlam)).sub
    (hasDerivAt_hardCoreMean (deleteVertex G v) hlam)
  rwa [show 0 + hardCoreVar (deleteClosedNhbd G v) lam / lam -
      hardCoreVar (deleteVertex G v) lam / lam = rootVarDiff G v lam / lam by
    rw [rootVarDiff_def]; ring] at hd

private noncomputable def deleteVertexIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) : deleteVertex G v ≃g deleteVertex H (e v) where
  toFun x := ⟨e x.1, mem_setToFinset.mpr
    (e.injective.ne (Set.mem_compl_singleton_iff.mp (mem_setToFinset.mp x.2)))⟩
  invFun y := ⟨e.symm y.1, mem_setToFinset.mpr (by
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun h ↦ Set.mem_compl_singleton_iff.mp (mem_setToFinset.mp y.2)
      (by simpa using congrArg e h))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

private noncomputable def deleteClosedNhbdIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) : deleteClosedNhbd G v ≃g deleteClosedNhbd H (e v) where
  toFun x := ⟨e x.1, mem_setToFinset.mpr (by
    have hx : x.1 ∉ G.closedNeighborSet v := mem_setToFinset.mp x.2
    rw [Set.mem_compl_iff, H.mem_closedNeighborSet]; rintro (heq | hadj)
    · exact hx ((G.mem_closedNeighborSet v x.1).mpr (Or.inl (e.injective heq)))
    · exact hx ((G.mem_closedNeighborSet v x.1).mpr (Or.inr (e.map_adj_iff.mp hadj))))⟩
  invFun y := ⟨e.symm y.1, mem_setToFinset.mpr (by
    have hy : y.1 ∉ H.closedNeighborSet (e v) := mem_setToFinset.mp y.2
    rw [Set.mem_compl_iff, G.mem_closedNeighborSet]; rintro (heq | hadj)
    · exact hy ((H.mem_closedNeighborSet (e v) y.1).mpr (Or.inl (by simpa using congrArg e heq)))
    · exact hy ((H.mem_closedNeighborSet (e v) y.1).mpr
        (Or.inr (by simpa using e.map_adj_iff.mpr hadj))))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

/-- Graph isomorphisms preserve marginal vertex occupation probabilities. -/
lemma hardCoreOccProb_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V)
    (lam : ℝ) : hardCoreOccProb G lam v = hardCoreOccProb H lam (e v) := by
  rw [hardCoreOccProb_eq_div, hardCoreOccProb_eq_div,
    partitionFun_iso (deleteClosedNhbdIso e v) lam, partitionFun_iso e lam]

/-- Graph isomorphisms preserve `rootOdds`. -/
lemma rootOdds_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) (lam : ℝ) :
    rootOdds G v lam = rootOdds H (e v) lam := by
  rw [rootOdds_def, rootOdds_def, partitionFun_iso (deleteClosedNhbdIso e v) lam,
    partitionFun_iso (deleteVertexIso e v) lam]

/-- Graph isomorphisms preserve `rootLogRatio`. -/
lemma rootLogRatio_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) (lam : ℝ) :
    rootLogRatio G v lam = rootLogRatio H (e v) lam := by
  rw [rootLogRatio_def, rootLogRatio_def, rootOdds_iso e v lam]

/-- Graph isomorphisms preserve `rootMeanDiff` for $\lambda \ge 0$. -/
lemma rootMeanDiff_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) : rootMeanDiff G v lam = rootMeanDiff H (e v) lam := by
  rw [rootMeanDiff_def, rootMeanDiff_def, hardCoreMean_iso (deleteClosedNhbdIso e v) hlam,
    hardCoreMean_iso (deleteVertexIso e v) hlam]

/-- Graph isomorphisms preserve `rootVarDiff` for $\lambda \ge 0$. -/
lemma rootVarDiff_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) : rootVarDiff G v lam = rootVarDiff H (e v) lam := by
  rw [rootVarDiff_def, rootVarDiff_def, hardCoreVar_iso (deleteClosedNhbdIso e v) hlam,
    hardCoreVar_iso (deleteVertexIso e v) hlam]

end RootQuantities

/-! ### 2. Child Subtrees and Exact Root Recursions on Finite Trees -/

section TreeRecursions

variable {V : Type*} [Fintype V]

/-- Compatibility between `setToFinset (G.neighborSet v)` and `G.neighborFinset v`. -/
lemma setToFinset_neighborSet_eq_neighborFinset (G : SimpleGraph V) (v : V)
    [DecidableRel G.Adj] : setToFinset (G.neighborSet v) = G.neighborFinset v := by
  rw [← Finset.coe_inj, coe_setToFinset, coe_neighborFinset]

/-- Child branch subtree $T_i$ induced on the bridge reachability set `T.bridgeReachSet i v` of
neighbor `i` away from root `v`. -/
noncomputable abbrev childSubtree (T : SimpleGraph V) (v i : V) :
    SimpleGraph ↥(setToFinset (T.bridgeReachSet i v)) :=
  T.induce (setToFinset (T.bridgeReachSet i v) : Set V)

/-- Root vertex `i` inside `childSubtree T v i`. -/
noncomputable def childRoot (T : SimpleGraph V) (v i : V) :
    ↥(setToFinset (T.bridgeReachSet i v)) :=
  ⟨i, mem_setToFinset.mpr (T.self_mem_bridgeReachSet i v)⟩

/-- Definitional unfolding of `childRoot`. -/
lemma childRoot_def (T : SimpleGraph V) (v i : V) :
    childRoot T v i = ⟨i, mem_setToFinset.mpr (T.self_mem_bridgeReachSet i v)⟩ := by rfl

/-- Coercion of `childRoot T v i` to `V` is `i`. -/
@[simp]
lemma coe_childRoot (T : SimpleGraph V) (v i : V) : (childRoot T v i : V) = i := by
  rw [childRoot_def]

/-- Every child branch `childSubtree T v i` of a tree `T` is itself a tree. -/
theorem isTree_childSubtree {T : SimpleGraph V} (hT : T.IsTree) (v i : V) :
    (childSubtree T v i).IsTree := by
  change (T.induce (setToFinset (T.bridgeReachSet i v) : Set V)).IsTree
  rw [coe_setToFinset]; exact hT.isTree_induce_bridgeReachSet i v

/-- Vertex count decomposition $|V(T)| = 1 + \sum_{i \in N_T(v)} |V(T_i)|$ around root `v`. -/
theorem card_tree_eq_one_add_sum_childSubtree {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    Fintype.card V =
      1 + ∑ i ∈ setToFinset (T.neighborSet v),
        Fintype.card ↥(setToFinset (T.bridgeReachSet i v)) := by
  classical
  rw [setToFinset_neighborSet_eq_neighborFinset, ← hT.sum_ncard_bridgeReachSet_neighborFinset v]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fintype.card_coe, card_setToFinset]

/-- Every child subtree $T_i$ for $i \in N_T(v)$ has strictly fewer vertices than $T$. -/
lemma card_childSubtree_lt {T : SimpleGraph V} (hT : T.IsTree) {v i : V}
    (hi : i ∈ setToFinset (T.neighborSet v)) :
    Fintype.card ↥(setToFinset (T.bridgeReachSet i v)) < Fintype.card V := by
  have hsum := card_tree_eq_one_add_sum_childSubtree hT v
  have hle := Finset.single_le_sum
    (f := fun j ↦ Fintype.card ↥(setToFinset (T.bridgeReachSet j v)))
    (fun _ _ ↦ Nat.zero_le _) hi
  omega

private def induceSetEqIso (G : SimpleGraph V) {S₁ S₂ : Set V}
    (h : S₁ = S₂) : G.induce S₁ ≃g G.induce S₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩; invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private noncomputable def deleteVertexChildSubtreeIso (T : SimpleGraph V) (v i : V) :
    deleteVertex (childSubtree T v i) (childRoot T v i) ≃g
      T.induce (setToFinset (T.bridgeReachSet i v \ {i}) : Set V) where
  toFun x := ⟨x.1.1, mem_setToFinset.mpr ⟨mem_setToFinset.mp x.1.2, fun hxi ↦
    Set.mem_compl_singleton_iff.mp (mem_setToFinset.mp x.2)
      (Subtype.ext (by rw [coe_childRoot, hxi]))⟩⟩
  invFun y := ⟨⟨y.1, mem_setToFinset.mpr (mem_setToFinset.mp y.2).1⟩, mem_setToFinset.mpr (by
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]; intro h
    exact (mem_setToFinset.mp y.2).2 (by simpa [coe_childRoot] using congrArg Subtype.val h))⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private lemma pairwiseDisjoint_childBranches {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    ((setToFinset (T.neighborSet v) : Finset V) : Set V).PairwiseDisjoint
      (fun i ↦ setToFinset (T.bridgeReachSet i v)) := by
  intro i hi j hj hij
  rw [Function.onFun, ← Finset.disjoint_coe, coe_setToFinset, coe_setToFinset]
  exact hT.pairwise_disjoint_bridgeReachSet_neighborSet v
    (i := ⟨i, mem_setToFinset.mp hi⟩) (j := ⟨j, mem_setToFinset.mp hj⟩)
    (fun h ↦ hij (congrArg Subtype.val h))

private lemma noAdj_childBranches {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    ∀ i ∈ setToFinset (T.neighborSet v), ∀ j ∈ setToFinset (T.neighborSet v), i ≠ j →
      ∀ u ∈ setToFinset (T.bridgeReachSet i v), ∀ w ∈ setToFinset (T.bridgeReachSet j v),
        ¬ T.Adj u w := by
  intro i hi j hj hij u hu w hw hadj
  have h2 := (hT.dist_eq_two_of_mem_bridgeReachSet_neighbor
    (mem_setToFinset.mp hi) (mem_setToFinset.mp hj) hij).2 u (mem_setToFinset.mp hu) w
    (mem_setToFinset.mp hw)
  have h1 : T.dist u w = 1 := dist_eq_one_iff_adj.mpr hadj; omega

private lemma biUnion_childBranches [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    ((setToFinset ({v}ᶜ : Set V) : Finset V) : Set V) =
      (((setToFinset (T.neighborSet v)).biUnion
        (fun i ↦ setToFinset (T.bridgeReachSet i v)) : Finset V) : Set V) := by
  rw [Finset.coe_inj]; ext x
  simp only [Finset.mem_biUnion, mem_setToFinset]
  rw [← hT.biUnion_bridgeReachSet_neighborSet v]; simp [mem_neighborSet]

private lemma biUnion_erasedChildBranches [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) :
    ((setToFinset ((T.closedNeighborSet v)ᶜ) : Finset V) : Set V) =
      (((setToFinset (T.neighborSet v)).biUnion
        (fun i ↦ setToFinset (T.bridgeReachSet i v \ {i})) : Finset V) : Set V) := by
  rw [Finset.coe_inj]; ext x
  simp only [Finset.mem_biUnion, mem_setToFinset, Set.mem_sdiff, Set.mem_singleton_iff,
    Set.mem_compl_iff, T.closedNeighborSet_def, Set.mem_insert_iff, mem_neighborSet]
  constructor
  · intro hx; push Not at hx
    have hxc : x ∈ ({v}ᶜ : Set V) := hx.1
    rw [← hT.biUnion_bridgeReachSet_neighborSet v] at hxc
    simp only [Set.mem_iUnion, mem_neighborSet] at hxc
    obtain ⟨i, hvi, hxi⟩ := hxc; exact ⟨i, hvi, hxi, fun h ↦ hx.2 (h ▸ hvi)⟩
  · rintro ⟨i, hvi, hxi, hxne⟩ (rfl | hvx)
    · exact (hT.isBridge_of_adj hvi.symm).notMem_bridgeReachSet hxi
    · exact Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet v
        (i := ⟨x, hvx⟩) (j := ⟨i, hvi⟩) fun h ↦ hxne (congrArg Subtype.val h))
        (T.self_mem_bridgeReachSet x v) hxi

private lemma erasedChildBranches_disj_noadj {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    let U : V → Finset V := fun i ↦ setToFinset (T.bridgeReachSet i v \ {i})
    ((setToFinset (T.neighborSet v) : Finset V) : Set V).PairwiseDisjoint U ∧
      (∀ i ∈ setToFinset (T.neighborSet v), ∀ j ∈ setToFinset (T.neighborSet v),
        i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, ¬ T.Adj u w) := by
  intro U
  have hsub : ∀ i, U i ⊆ setToFinset (T.bridgeReachSet i v) := fun i x hx ↦
    mem_setToFinset.mpr (mem_setToFinset.mp hx).1
  refine ⟨fun i hi j hj hij ↦
      (pairwiseDisjoint_childBranches hT v hi hj hij).mono (hsub i) (hsub j),
    fun i hi j hj hij u hu w hw ↦
      noAdj_childBranches hT v i hi j hj hij u (hsub i hu) w (hsub j hw)⟩

private lemma partitionFun_deleteVertex_tree {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    (lam : ℝ) :
    partitionFun (deleteVertex T v) lam =
      ∏ i ∈ setToFinset (T.neighborSet v), partitionFun (childSubtree T v i) lam := by
  classical
  rw [partitionFun_iso (induceSetEqIso T (biUnion_childBranches hT v)) lam]
  exact partitionFun_biUnion_eq_prod T _ _ (pairwiseDisjoint_childBranches hT v)
    (noAdj_childBranches hT v) lam

private lemma partitionFun_deleteClosedNhbd_tree {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    (lam : ℝ) :
    partitionFun (deleteClosedNhbd T v) lam =
      ∏ i ∈ setToFinset (T.neighborSet v),
        partitionFun (deleteVertex (childSubtree T v i) (childRoot T v i)) lam := by
  classical
  obtain ⟨hdisj, hnoadj⟩ := erasedChildBranches_disj_noadj hT v
  rw [partitionFun_iso (induceSetEqIso T (biUnion_erasedChildBranches hT v)) lam,
    partitionFun_biUnion_eq_prod T _ _ hdisj hnoadj lam]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (partitionFun_iso (deleteVertexChildSubtreeIso T v i) lam).symm

private lemma hardCoreMean_deleteVertex_tree {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    hardCoreMean (deleteVertex T v) lam =
      ∑ i ∈ setToFinset (T.neighborSet v), hardCoreMean (childSubtree T v i) lam := by
  classical
  rw [hardCoreMean_iso (induceSetEqIso T (biUnion_childBranches hT v)) hlam]
  exact hardCoreMean_biUnion_eq_sum T _ _ (pairwiseDisjoint_childBranches hT v)
    (noAdj_childBranches hT v) hlam

private lemma hardCoreMean_deleteClosedNhbd_tree {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreMean (deleteClosedNhbd T v) lam =
      ∑ i ∈ setToFinset (T.neighborSet v),
        hardCoreMean (deleteVertex (childSubtree T v i) (childRoot T v i)) lam := by
  classical
  obtain ⟨hdisj, hnoadj⟩ := erasedChildBranches_disj_noadj hT v
  rw [hardCoreMean_iso (induceSetEqIso T (biUnion_erasedChildBranches hT v)) hlam,
    hardCoreMean_biUnion_eq_sum T _ _ hdisj hnoadj hlam]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (hardCoreMean_iso (deleteVertexChildSubtreeIso T v i) hlam).symm

private lemma hardCoreVar_deleteVertex_tree {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    hardCoreVar (deleteVertex T v) lam =
      ∑ i ∈ setToFinset (T.neighborSet v), hardCoreVar (childSubtree T v i) lam := by
  classical
  rw [hardCoreVar_iso (induceSetEqIso T (biUnion_childBranches hT v)) hlam]
  exact hardCoreVar_biUnion_eq_sum T _ _ (pairwiseDisjoint_childBranches hT v)
    (noAdj_childBranches hT v) hlam

private lemma hardCoreVar_deleteClosedNhbd_tree {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreVar (deleteClosedNhbd T v) lam =
      ∑ i ∈ setToFinset (T.neighborSet v),
        hardCoreVar (deleteVertex (childSubtree T v i) (childRoot T v i)) lam := by
  classical
  obtain ⟨hdisj, hnoadj⟩ := erasedChildBranches_disj_noadj hT v
  rw [hardCoreVar_iso (induceSetEqIso T (biUnion_erasedChildBranches hT v)) hlam,
    hardCoreVar_biUnion_eq_sum T _ _ hdisj hnoadj hlam]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (hardCoreVar_iso (deleteVertexChildSubtreeIso T v i) hlam).symm

/-- Tree partition function factorization $Z_T(\lambda) = (1 + r_v) \prod_{i \in N_T(v)} Z_{T_i}$
for $\lambda \ge 0$. -/
theorem partitionFun_tree_eq_one_add_rootOdds_mul_prod {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    partitionFun T lam =
      (1 + rootOdds T v lam) *
        ∏ i ∈ setToFinset (T.neighborSet v), partitionFun (childSubtree T v i) lam := by
  rw [partitionFun_eq_one_add_rootOdds_mul T v hlam, partitionFun_deleteVertex_tree hT v lam]

/-- Tree occupation-odds recursion $r_v = \lambda \prod_{i \in N_T(v)} (1 + r_i)^{-1}$ for
$\lambda \ge 0$. -/
theorem rootOdds_tree_eq_mul_prod_inv {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    rootOdds T v lam =
      lam * ∏ i ∈ setToFinset (T.neighborSet v),
        (1 + rootOdds (childSubtree T v i) (childRoot T v i) lam)⁻¹ := by
  rw [rootOdds_def, partitionFun_deleteClosedNhbd_tree hT v lam,
    partitionFun_deleteVertex_tree hT v lam, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hZ0 := (partitionFun_pos (deleteVertex (childSubtree T v i) (childRoot T v i)) hlam).ne'
  have h1r : 1 + rootOdds (childSubtree T v i) (childRoot T v i) lam ≠ 0 := by
    linarith [rootOdds_nonneg (childSubtree T v i) (childRoot T v i) hlam]
  rw [partitionFun_eq_one_add_rootOdds_mul (childSubtree T v i) (childRoot T v i) hlam]
  field_simp [hZ0, h1r]

/-- On any finite tree, $r_v \le \lambda$ for $\lambda > 0$. -/
theorem rootOdds_tree_le_lam {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : 0 < lam) : rootOdds T v lam ≤ lam := by
  rw [rootOdds_tree_eq_mul_prod_inv hT v hlam.le]
  have hprod : ∏ i ∈ setToFinset (T.neighborSet v),
      (1 + rootOdds (childSubtree T v i) (childRoot T v i) lam)⁻¹ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ inv_nonneg.mpr
        (by linarith [rootOdds_nonneg (childSubtree T v i) (childRoot T v i) hlam.le]))
      (fun i _ ↦ inv_le_one_of_one_le₀
        (by linarith [rootOdds_nonneg (childSubtree T v i) (childRoot T v i) hlam.le]))
  nlinarith

/-- Tree log-ratio recursion $y_v = \sum_{i \in N_T(v)} \log(1 + r_i)$ for $\lambda > 0$. -/
theorem rootLogRatio_tree_eq_sum_log {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : 0 < lam) :
    rootLogRatio T v lam =
      ∑ i ∈ setToFinset (T.neighborSet v),
        Real.log (1 + rootOdds (childSubtree T v i) (childRoot T v i) lam) := by
  have hpos : ∀ i ∈ setToFinset (T.neighborSet v),
      0 < 1 + rootOdds (childSubtree T v i) (childRoot T v i) lam := fun i _ ↦ by
    linarith [rootOdds_nonneg (childSubtree T v i) (childRoot T v i) hlam.le]
  have hprod_ne := (Finset.prod_pos hpos).ne'
  have hdiv : lam / rootOdds T v lam = ∏ i ∈ setToFinset (T.neighborSet v),
      (1 + rootOdds (childSubtree T v i) (childRoot T v i) lam) := by
    rw [rootOdds_tree_eq_mul_prod_inv hT v hlam.le, Finset.prod_inv_distrib]
    field_simp [hlam.ne', hprod_ne]
  rw [rootLogRatio_def, hdiv, Real.log_prod fun i hi ↦ (hpos i hi).ne']

/-- On any finite tree, $y_v \ge 0$ for $\lambda > 0$. -/
theorem rootLogRatio_tree_nonneg {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : 0 < lam) : 0 ≤ rootLogRatio T v lam := by
  rw [rootLogRatio_tree_eq_sum_log hT v hlam]
  exact Finset.sum_nonneg fun i _ ↦ Real.log_nonneg
    (by linarith [rootOdds_nonneg (childSubtree T v i) (childRoot T v i) hlam.le])

/-- Tree mean-difference recursion $\delta_v = 1 - \sum_{i \in N_T(v)} q_i \delta_i$ for
$\lambda \ge 0$. -/
theorem rootMeanDiff_tree_eq {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    rootMeanDiff T v lam =
      1 - ∑ i ∈ setToFinset (T.neighborSet v),
        hardCoreOccProb (childSubtree T v i) lam (childRoot T v i) *
          rootMeanDiff (childSubtree T v i) (childRoot T v i) lam := by
  rw [rootMeanDiff_def, hardCoreMean_deleteClosedNhbd_tree hT v hlam,
    hardCoreMean_deleteVertex_tree hT v hlam, Finset.sum_congr rfl fun i _ ↦
      hardCoreMean_eq_deleteVertex_add_rootMeanDiff (childSubtree T v i) (childRoot T v i) hlam,
    Finset.sum_add_distrib]
  ring

/-- Tree variance-difference recursion
$\gamma_v = -\sum_{i \in N_T(v)} q_i \gamma_i - \sum_{i \in N_T(v)} q_i (1 - q_i) \delta_i^2$ for
$\lambda \ge 0$. -/
theorem rootVarDiff_tree_eq {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    rootVarDiff T v lam =
      -(∑ i ∈ setToFinset (T.neighborSet v),
          hardCoreOccProb (childSubtree T v i) lam (childRoot T v i) *
            rootVarDiff (childSubtree T v i) (childRoot T v i) lam) -
        ∑ i ∈ setToFinset (T.neighborSet v),
          hardCoreOccProb (childSubtree T v i) lam (childRoot T v i) *
            (1 - hardCoreOccProb (childSubtree T v i) lam (childRoot T v i)) *
            rootMeanDiff (childSubtree T v i) (childRoot T v i) lam ^ 2 := by
  rw [rootVarDiff_def, hardCoreVar_deleteClosedNhbd_tree hT v hlam,
    hardCoreVar_deleteVertex_tree hT v hlam, Finset.sum_congr rfl fun i _ ↦
      hardCoreVar_eq_deleteVertex_add_rootVarDiff (childSubtree T v i) (childRoot T v i) hlam,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- At an isolated root (`N_T(v) = ∅`), $\delta_v = 1$. -/
lemma rootMeanDiff_tree_of_neighborSet_empty {T : SimpleGraph V} (hT : T.IsTree) {v : V}
    {lam : ℝ} (hlam : 0 ≤ lam) (hempty : setToFinset (T.neighborSet v) = ∅) :
    rootMeanDiff T v lam = 1 := by
  rw [rootMeanDiff_tree_eq hT v hlam, hempty, Finset.sum_empty, sub_zero]

/-- At an isolated root (`N_T(v) = ∅`), $\gamma_v = 0$. -/
lemma rootVarDiff_tree_of_neighborSet_empty {T : SimpleGraph V} (hT : T.IsTree) {v : V}
    {lam : ℝ} (hlam : 0 ≤ lam) (hempty : setToFinset (T.neighborSet v) = ∅) :
    rootVarDiff T v lam = 0 := by
  rw [rootVarDiff_tree_eq hT v hlam, hempty, Finset.sum_empty, Finset.sum_empty, neg_zero,
    sub_zero]

end TreeRecursions

/-! ### 3. Scalar Contraction Estimate -/

section ScalarEstimate

private lemma twelve_lt_exp_five_halves : (12 : ℝ) < Real.exp (5 / 2) := by
  have hpow5 : (144 : ℝ) < Real.exp 1 ^ 5 :=
    (by norm_num : (144 : ℝ) < (2.7182818283 : ℝ) ^ 5).trans
      (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by positivity) (by omega))
  have hexp5 : Real.exp 1 ^ 5 = Real.exp (5 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (5 / 2),
    (by norm_num : (12 : ℝ) ^ 2 = 144).trans_lt (hpow5.trans_eq hexp5)]

private lemma exists_b_lt_one : ∃ b ∈ Set.Ioo (0 : ℝ) 1, 12 * Real.exp (-1 - 3 * b / 2) < b := by
  have hval : 12 * Real.exp (-1 - 3 * (1 : ℝ) / 2) - 1 < 0 := by
    rw [show Real.exp (-1 - 3 * (1 : ℝ) / 2) = (Real.exp (5 / 2))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring, ← div_eq_mul_inv]
    linarith [(div_lt_one (Real.exp_pos (5 / 2))).mpr twelve_lt_exp_five_halves]
  have hcont : Continuous fun b : ℝ ↦ 12 * Real.exp (-1 - 3 * b / 2) - b := by fun_prop
  rcases Metric.mem_nhds_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hval)) with ⟨ε, hε, hball⟩
  refine ⟨max (1 / 2) (1 - ε / 2),
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩,
    sub_neg.mp (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by have := le_max_right (1 / 2 : ℝ) (1 - ε / 2); linarith,
    by have := max_lt (by norm_num : (1 / 2 : ℝ) < 1) (by linarith : 1 - ε / 2 < 1); linarith⟩

private lemma q_le_log_one_add {r : ℝ} (hr : 0 < r) : r / (1 + r) ≤ Real.log (1 + r) := by
  have h1r : 0 < 1 + r := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1r
  have heq : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp [h1r.ne']; ring
  linarith

private lemma q_add_half_sq_le_log_one_add {r : ℝ} (hr : 0 < r) :
    let q := r / (1 + r); q + q ^ 2 / 2 ≤ Real.log (1 + r) := by
  intro q; have hq0 : 0 ≤ q := div_nonneg hr.le (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let f : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / 2
  have hcont : ContinuousOn f (Set.Icc 0 q) :=
    ((ContinuousOn.neg (ContinuousOn.log (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr fun h ↦ by change (1 : ℝ) = t at h; linarith [ht.2])).sub
      continuousOn_id).sub ((continuousOn_id.pow 2).div_const 2)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) q, HasDerivAt f (t ^ 2 / (1 - t)) t := fun t ht ↦ by
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x ↦ -Real.log (1 - x)) ((1 - t)⁻¹) t := by
      convert (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log ht1.ne').fun_neg
        using 1; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
    convert (hd1.fun_sub (hasDerivAt_id' t)).fun_sub hd2 using 1; field_simp [ht1.ne']; ring
  have hmono : MonotoneOn f (Set.Icc 0 q) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 q) hcont
      (by rw [interior_Icc]; exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro t ht; rw [(hderiv t ht).deriv]
          exact div_nonneg (sq_nonneg t) (by linarith [ht.2]))
  have hf0_le : f 0 ≤ f q := hmono (Set.left_mem_Icc.mpr hq0) (Set.right_mem_Icc.mpr hq0) hq0
  have hf0 : f 0 = 0 := by simp [f]
  have h1q : 1 - q = (1 + r)⁻¹ := by dsimp [q]; field_simp [(by linarith : (1 + r) ≠ 0)]; ring
  have hfq : f q = Real.log (1 + r) - q - q ^ 2 / 2 := by
    dsimp [f]; rw [h1q, Real.log_inv, neg_neg]
  linarith

private lemma scalar_bound_two {b : ℝ} (hb_ineq : 12 * Real.exp (-1 - 3 * b / 2) < b)
    {lam : ℝ} (hlam : lam ∈ fugacityInterval) {y : ℝ} (hy : 0 ≤ y) :
    let r := lam * Real.exp (-y); let q := r / (1 + r); y * q ^ 2 / Real.log (1 + r) ≤ b := by
  intro r q
  have hlam_pos := pos_of_mem_fugacityInterval hlam
  have hlam_le : lam ≤ 12 := (mem_fugacityInterval.mp hlam).2
  have hr_pos : 0 < r := mul_pos hlam_pos (Real.exp_pos (-y))
  have h1r_pos : 0 < 1 + r := by linarith
  have hq_pos : 0 < q := div_pos hr_pos h1r_pos
  have hstep1 : y * q ^ 2 / Real.log (1 + r) ≤ y * r / (1 + 3 * r / 2) := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ y * q ^ 2)
      (by positivity : 0 < q + q ^ 2 / 2) (q_add_half_sq_le_log_one_add hr_pos)
    have hrat : y * q ^ 2 / (q + q ^ 2 / 2) = y * r / (1 + 3 * r / 2) := by
      dsimp [q]; field_simp [h1r_pos.ne', (by linarith : 1 + 3 * r / 2 ≠ 0),
        (by linarith : 2 + 3 * r ≠ 0), hr_pos.ne']; ring
    exact hdiv.trans_eq hrat
  have hstep2 : y * r / (1 + 3 * r / 2) ≤ b := by
    rw [div_le_iff₀ (by linarith)]; suffices h : r * (y - 3 * b / 2) ≤ b by linarith
    calc r * (y - 3 * b / 2) ≤ r * Real.exp (y - 1 - 3 * b / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y - 1 - 3 * b / 2)])
            hr_pos.le
      _ = lam * Real.exp (-1 - 3 * b / 2) := by
          dsimp [r]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 12 * Real.exp (-1 - 3 * b / 2) := mul_le_mul_of_nonneg_right hlam_le (Real.exp_pos _).le
      _ ≤ b := hb_ineq.le
  exact hstep1.trans hstep2

private lemma scalar_bound_three_halves {lam : ℝ} (hlam : lam ∈ fugacityInterval) {y : ℝ}
    (hy : 0 ≤ y) :
    let r := lam * Real.exp (-y); let q := r / (1 + r)
    y * q ^ (3 / 2 : ℝ) / Real.log (1 + r) ≤ 2 * Real.sqrt 12 / Real.exp 1 := by
  intro r q
  have hlam_pos := pos_of_mem_fugacityInterval hlam
  have hlam_le : lam ≤ 12 := (mem_fugacityInterval.mp hlam).2
  have hr_pos : 0 < r := mul_pos hlam_pos (Real.exp_pos (-y))
  have hq_pos : 0 < q := div_pos hr_pos (by linarith)
  have hq_rpow : q ^ (3 / 2 : ℝ) = q * Real.sqrt q := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq_pos,
      Real.rpow_one]
  have hstep1 : y * q ^ (3 / 2 : ℝ) / Real.log (1 + r) ≤ y * Real.sqrt q := by
    calc y * q ^ (3 / 2 : ℝ) / Real.log (1 + r) ≤ y * q ^ (3 / 2 : ℝ) / q :=
          div_le_div_of_nonneg_left (by positivity) hq_pos (q_le_log_one_add hr_pos)
      _ = y * Real.sqrt q := by rw [hq_rpow]; field_simp [hq_pos.ne']
  have hsqrt_r : Real.sqrt r ≤ Real.sqrt 12 * Real.exp (-y / 2) := by
    have hexp_sq : Real.sqrt (Real.exp (-y)) = Real.exp (-y / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos (-y / 2)).le, sq, ← Real.exp_add]; ring_nf
    calc Real.sqrt r ≤ Real.sqrt (12 * Real.exp (-y)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlam_le (Real.exp_pos _).le)
      _ = Real.sqrt 12 * Real.exp (-y / 2) := by rw [Real.sqrt_mul (by positivity), hexp_sq]
  have hy_exp : y * Real.exp (-y / 2) ≤ 2 / Real.exp 1 := by
    calc y * Real.exp (-y / 2) ≤ 2 * Real.exp (y / 2 - 1) * Real.exp (-y / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (y / 2 - 1)])
            (Real.exp_pos _).le
      _ = 2 / Real.exp 1 := by
          rw [mul_assoc, ← Real.exp_add, show y / 2 - 1 + -y / 2 = -1 by ring, Real.exp_neg,
            div_eq_mul_inv]
  calc y * q ^ (3 / 2 : ℝ) / Real.log (1 + r) ≤ y * Real.sqrt q := hstep1
    _ ≤ y * Real.sqrt r :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self hr_pos.le (by linarith))) hy
    _ ≤ y * (Real.sqrt 12 * Real.exp (-y / 2)) := mul_le_mul_of_nonneg_left hsqrt_r hy
    _ = Real.sqrt 12 * (y * Real.exp (-y / 2)) := by ring
    _ ≤ Real.sqrt 12 * (2 / Real.exp 1) := mul_le_mul_of_nonneg_left hy_exp (Real.sqrt_nonneg 12)
    _ = 2 * Real.sqrt 12 / Real.exp 1 := by ring

/-- Uniform contraction constant $\rho \in (0, 1)$ at an exponent $p \in (3/2, 2)$ bounding
$y q^p / \log(1 + r) \le \rho$ for all $\lambda \in [1/4, 12]$ and $y \ge 0$, where
$r = \lambda e^{-y}$ and $q = r / (1 + r)$. -/
theorem exists_scalar_estimate :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ p ∈ Set.Ioo (3 / 2 : ℝ) 2,
      ∀ lam ∈ fugacityInterval, ∀ y : ℝ, 0 ≤ y →
        y * (lam * Real.exp (-y) / (1 + lam * Real.exp (-y))) ^ p /
          Real.log (1 + lam * Real.exp (-y)) ≤ ρ := by
  obtain ⟨b, ⟨hb0, hb1⟩, hb_ineq⟩ := exists_b_lt_one
  let M : ℝ := 2 * Real.sqrt 12 / Real.exp 1; have hM_pos : 0 < M := by dsimp [M]; positivity
  let g : ℝ → ℝ := fun p ↦ M ^ (4 - 2 * p) * b ^ (2 * p - 3)
  have hg_cont : Continuous g := by
    have hg_eq : g = fun p ↦ Real.exp (Real.log M * (4 - 2 * p)) *
        Real.exp (Real.log b * (2 * p - 3)) := by
      ext p; dsimp [g]; rw [Real.rpow_def_of_pos hM_pos, Real.rpow_def_of_pos hb0]
    rw [hg_eq]; fun_prop
  rcases Metric.mem_nhds_iff.mp (hg_cont.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds ((by dsimp [g]; norm_num : g 2 = b).trans_lt hb1))) with ⟨ε, hε, hball⟩
  let p : ℝ := max (7 / 4) (2 - ε / 2)
  have hp_ball : p ∈ Metric.ball (2 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by have := le_max_right (7 / 4 : ℝ) (2 - ε / 2); linarith,
      by have := max_lt (by norm_num : (7 / 4 : ℝ) < 2) (by linarith : 2 - ε / 2 < 2); linarith⟩
  let ρ : ℝ := g p
  have hρ_pos : 0 < ρ := mul_pos (Real.rpow_pos_of_pos hM_pos _) (Real.rpow_pos_of_pos hb0 _)
  refine ⟨ρ, ⟨hρ_pos, hball hp_ball⟩, p,
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩,
    fun lam hlam y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [hρ_pos.le]
  · let r : ℝ := lam * Real.exp (-y); let q : ℝ := r / (1 + r)
    have hr_pos : 0 < r := mul_pos (pos_of_mem_fugacityInterval hlam) (Real.exp_pos (-y))
    have hq_pos : 0 < q := div_pos hr_pos (by linarith)
    have hlog_pos : 0 < Real.log (1 + r) := lt_of_lt_of_le hq_pos (q_le_log_one_add hr_pos)
    let A1 : ℝ := y * q ^ (3 / 2 : ℝ) / Real.log (1 + r)
    let A2 : ℝ := y * q ^ 2 / Real.log (1 + r)
    have hinterp : A1 ^ (4 - 2 * p) * A2 ^ (2 * p - 3) = y * q ^ p / Real.log (1 + r) := by
      have hyl_pos : 0 < y / Real.log (1 + r) := div_pos hy_pos hlog_pos
      have hA1 : A1 = (y / Real.log (1 + r)) * q ^ (3 / 2 : ℝ) := by dsimp [A1]; ring
      have hA2 : A2 = (y / Real.log (1 + r)) * q ^ (2 : ℝ) := by
        dsimp [A2]; rw [Real.rpow_two]; ring
      rw [hA1, hA2, Real.mul_rpow hyl_pos.le (Real.rpow_nonneg hq_pos.le _),
        Real.mul_rpow hyl_pos.le (Real.rpow_nonneg hq_pos.le _),
        ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le, mul_mul_mul_comm,
        ← Real.rpow_add hyl_pos, ← Real.rpow_add hq_pos,
        show (4 - 2 * p) + (2 * p - 3) = (1 : ℝ) by ring,
        show 3 / 2 * (4 - 2 * p) + 2 * (2 * p - 3) = p by ring, Real.rpow_one]; ring
    rw [← hinterp]
    exact mul_le_mul
      (Real.rpow_le_rpow (by dsimp [A1]; positivity) (scalar_bound_three_halves hlam hy_pos.le)
        (by linarith [max_lt (by norm_num : (7 / 4 : ℝ) < 2) (by linarith : 2 - ε / 2 < 2)]))
      (Real.rpow_le_rpow (by dsimp [A2]; positivity) (scalar_bound_two hb_ineq hlam hy_pos.le)
        (by linarith [le_max_left (7 / 4 : ℝ) (2 - ε / 2)]))
      (Real.rpow_nonneg (by dsimp [A2]; positivity) _) (Real.rpow_nonneg hM_pos.le _)

end ScalarEstimate

/-! ### 4. Path Occupation Products and Root Moment-Change Bounds -/

section RootMomentBounds

universe u w

/-- Product $Q(u) = \prod_{j \in [u, v)} q_j$ of descendant-subtree root occupation probabilities
along the unique path from root `v` (excluded) to `u` (included) in a finite tree `T`. -/
noncomputable def rootPathOccProd {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) (lam : ℝ) (u : V) : ℝ :=
  ∏ j ∈ setToFinset {j : V | hT.IsAncestor v j u ∧ j ≠ v},
    hardCoreOccProb (T.induce (setToFinset (hT.sector v j) : Set V)) lam
      ⟨j, mem_setToFinset.mpr (hT.self_mem_sector v j)⟩

/-- Definitional unfolding of `rootPathOccProd`. -/
lemma rootPathOccProd_def {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    (lam : ℝ) (u : V) :
    rootPathOccProd hT v lam u =
      ∏ j ∈ setToFinset {j : V | hT.IsAncestor v j u ∧ j ≠ v},
        hardCoreOccProb (T.induce (setToFinset (hT.sector v j) : Set V)) lam
          ⟨j, mem_setToFinset.mpr (hT.self_mem_sector v j)⟩ := by rfl

/-- At the root itself, $Q(v) = 1$. -/
@[simp]
lemma rootPathOccProd_self {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (v : V)
    (lam : ℝ) : rootPathOccProd hT v lam v = 1 := by
  rw [rootPathOccProd_def]
  have hempty : setToFinset {j : V | hT.IsAncestor v j v ∧ j ≠ v} = ∅ := by
    ext j; simp [hT.isAncestor_root_iff]
  rw [hempty, Finset.prod_empty]

private lemma rootPathOccProd_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) {lam : ℝ} (hlam : 0 ≤ lam) (u : V) : 0 ≤ rootPathOccProd hT v lam u := by
  rw [rootPathOccProd_def]; exact Finset.prod_nonneg fun j _ ↦ hardCoreOccProb_nonneg _ _ hlam

private lemma card_properAncestors_eq_dist {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v u : V) :
    (setToFinset {j : V | hT.IsAncestor v j u ∧ j ≠ v}).card = T.dist v u := by
  classical
  have hset : setToFinset {j : V | hT.IsAncestor v j u ∧ j ≠ v} =
      (hT.ancestorFinset v u).erase v := by ext j; simp [hT.mem_ancestorFinset_iff, and_comm]
  rw [hset, Finset.card_erase_of_mem ((hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root v u)),
    hT.card_ancestorFinset, SimpleGraph.vertexLength_def]; omega

private lemma dist_childSubtree_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v i : V} (hi : i ∈ setToFinset (T.neighborSet v))
    (a b : ↥(setToFinset (T.bridgeReachSet i v))) :
    (childSubtree T v i).dist a b = T.dist a.1 b.1 := by
  have hbr : T.IsBridge s(i, v) := hT.isBridge_of_adj (mem_setToFinset.mp hi).symm
  exact ((induceSetEqIso T (coe_setToFinset (T.bridgeReachSet i v))).dist_eq a b).symm.trans
    (hbr.dist_induce_bridgeReachSet ⟨a.1, mem_setToFinset.mp a.2⟩ ⟨b.1, mem_setToFinset.mp b.2⟩)

private lemma dist_root_eq_one_add_dist_childSubtree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v i : V} (hi : i ∈ setToFinset (T.neighborSet v))
    (x : ↥(setToFinset (T.bridgeReachSet i v))) :
    T.dist v x.1 = 1 + (childSubtree T v i).dist (childRoot T v i) x := by
  have hvi : T.Adj v i := mem_setToFinset.mp hi
  have hx : x.1 ∈ hT.sector v i := (hT.bridgeReachSet_eq_sector hvi).subset (mem_setToFinset.mp x.2)
  have hd := (hT.isAncestor_iff_dist_add_dist_eq).mp ((hT.mem_sector_iff).mp hx)
  rw [dist_eq_one_iff_adj.mpr hvi] at hd
  rw [dist_childSubtree_eq hT hi (childRoot T v i) x, coe_childRoot]; omega

private lemma isAncestor_childSubtree_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v i : V} (hi : i ∈ setToFinset (T.neighborSet v))
    (a b : ↥(setToFinset (T.bridgeReachSet i v))) :
    (isTree_childSubtree hT v i).IsAncestor (childRoot T v i) a b ↔
      hT.IsAncestor v a.1 b.1 := by
  rw [(isTree_childSubtree hT v i).isAncestor_iff_dist_add_dist_eq,
    hT.isAncestor_iff_dist_add_dist_eq, dist_root_eq_one_add_dist_childSubtree hT hi a,
    dist_root_eq_one_add_dist_childSubtree hT hi b, dist_childSubtree_eq hT hi a b]; omega

private noncomputable def sectorChildSubtreeIso {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v i : V} (hi : i ∈ setToFinset (T.neighborSet v))
    (a : ↥(setToFinset (T.bridgeReachSet i v))) :
    (childSubtree T v i).induce
        (setToFinset ((isTree_childSubtree hT v i).sector (childRoot T v i) a) :
          Set ↥(setToFinset (T.bridgeReachSet i v))) ≃g
      T.induce (setToFinset (hT.sector v a.1) : Set V) where
  toFun x := ⟨x.1.1, mem_setToFinset.mpr (by
    rw [hT.mem_sector_iff]
    exact (isAncestor_childSubtree_iff hT hi a x.1).mp
      (((isTree_childSubtree hT v i).mem_sector_iff).mp (mem_setToFinset.mp x.2)))⟩
  invFun y := ⟨⟨y.1, mem_setToFinset.mpr (by
      have hvi : T.Adj v i := mem_setToFinset.mp hi
      have ha_sec : a.1 ∈ hT.sector v i :=
        (hT.bridgeReachSet_eq_sector hvi).subset (mem_setToFinset.mp a.2)
      exact (hT.bridgeReachSet_eq_sector hvi).symm.subset ((hT.mem_sector_iff).mpr
        (hT.isAncestor_trans ((hT.mem_sector_iff).mp ha_sec)
          ((hT.mem_sector_iff).mp (mem_setToFinset.mp y.2)))))⟩,
    mem_setToFinset.mpr (by
      rw [(isTree_childSubtree hT v i).mem_sector_iff, isAncestor_childSubtree_iff hT hi]
      exact (hT.mem_sector_iff).mp (mem_setToFinset.mp y.2))⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private lemma rootPathOccProd_childSubtree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v i : V} (hi : i ∈ setToFinset (T.neighborSet v)) (lam : ℝ)
    (u : ↥(setToFinset (T.bridgeReachSet i v))) :
    rootPathOccProd hT v lam u.1 =
      hardCoreOccProb (childSubtree T v i) lam (childRoot T v i) *
        rootPathOccProd (isTree_childSubtree hT v i) (childRoot T v i) lam u := by
  classical
  let hTi := isTree_childSubtree hT v i; have hvi : T.Adj v i := mem_setToFinset.mp hi
  let S_sub : Finset ↥(setToFinset (T.bridgeReachSet i v)) :=
    setToFinset {j' | hTi.IsAncestor (childRoot T v i) j' u ∧ j' ≠ childRoot T v i}
  have hr_notMem : childRoot T v i ∉ S_sub := by simp [S_sub]
  let emb : ↥(setToFinset (T.bridgeReachSet i v)) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap_eq : (insert (childRoot T v i) S_sub).map emb =
      setToFinset {j : V | hT.IsAncestor v j u.1 ∧ j ≠ v} := by
    ext j; simp only [Finset.mem_map, Finset.mem_insert, S_sub, mem_setToFinset, Set.mem_ofPred_eq,
      emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j', hjj' | ⟨hanc', _⟩, rfl⟩
      · subst hjj'
        exact ⟨(hT.mem_sector_iff).mp
          ((hT.bridgeReachSet_eq_sector hvi).subset (mem_setToFinset.mp u.2)), hvi.ne.symm⟩
      · refine ⟨(isAncestor_childSubtree_iff hT hi j' u).mp hanc', fun hjv ↦ ?_⟩
        have hmem : j'.1 ∈ T.bridgeReachSet i v := mem_setToFinset.mp j'.2
        rw [hjv] at hmem; exact (hT.isBridge_of_adj hvi.symm).notMem_bridgeReachSet hmem
    · rintro ⟨hanc, hjv⟩
      have hjc : j ∈ ({v}ᶜ : Set V) := hjv
      rw [← hT.biUnion_bridgeReachSet_neighborSet v] at hjc
      simp only [Set.mem_iUnion, mem_neighborSet] at hjc; obtain ⟨k, hvk, hjk⟩ := hjc
      have hku : u.1 ∈ T.bridgeReachSet k v := (hT.bridgeReachSet_eq_sector hvk).symm.subset
        ((hT.mem_sector_iff).mpr (hT.isAncestor_trans ((hT.mem_sector_iff).mp
          ((hT.bridgeReachSet_eq_sector hvk).subset hjk)) hanc))
      have hki : k = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet v
          (i := ⟨k, hvk⟩) (j := ⟨i, hvi⟩) (fun h ↦ hne (congrArg Subtype.val h)))
          hku (mem_setToFinset.mp u.2)
      subst hki; refine ⟨⟨j, mem_setToFinset.mpr hjk⟩, ?_, rfl⟩
      by_cases hjk_eq : j = k
      · exact Or.inl (Subtype.ext (by simp [coe_childRoot, hjk_eq]))
      · exact Or.inr ⟨(isAncestor_childSubtree_iff hT hi _ u).mpr hanc,
          fun h ↦ hjk_eq (by simpa [coe_childRoot] using congrArg Subtype.val h)⟩
  rw [rootPathOccProd_def, ← hmap_eq, Finset.prod_map, Finset.prod_insert hr_notMem]
  congr 1
  · have hsec_i : ((setToFinset (hT.sector v i) : Finset V) : Set V) =
        ((setToFinset (T.bridgeReachSet i v) : Finset V) : Set V) := by
      rw [coe_setToFinset, coe_setToFinset, hT.bridgeReachSet_eq_sector hvi]
    exact hardCoreOccProb_iso (induceSetEqIso T hsec_i)
      ⟨i, mem_setToFinset.mpr (hT.self_mem_sector v i)⟩ lam
  · rw [rootPathOccProd_def]; refine Finset.prod_congr rfl fun j' _ ↦ ?_
    exact (hardCoreOccProb_iso (sectorChildSubtreeIso hT hi j')
      ⟨j', mem_setToFinset.mpr (hTi.self_mem_sector (childRoot T v i) j')⟩ lam).symm

private lemma sum_univ_tree_eq_add_sum_childSubtree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) (f : V → ℝ) :
    (∑ u : V, f u) = f v + ∑ i ∈ setToFinset (T.neighborSet v),
      ∑ u : ↥(setToFinset (T.bridgeReachSet i v)), f u.1 := by
  classical
  have huniv : (Finset.univ : Finset V) = insert v (setToFinset ({v}ᶜ : Set V)) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, mem_setToFinset, Set.mem_compl_iff,
      Set.mem_singleton_iff, true_iff]; exact em (x = v)
  have hbi : setToFinset ({v}ᶜ : Set V) = (setToFinset (T.neighborSet v)).biUnion
      fun i ↦ setToFinset (T.bridgeReachSet i v) := Finset.coe_inj.mp (biUnion_childBranches hT v)
  rw [huniv, Finset.sum_insert (by simp), hbi,
    Finset.sum_biUnion (pairwiseDisjoint_childBranches hT v)]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_coe_sort _ f).symm

/-- Unrolling the tree mean-difference recursion expresses $\delta_v$ as the alternating sum
$\sum_{u \in V(T)} (-1)^{|[u, v)|} Q(u)$ for $\lambda \ge 0$. -/
theorem rootMeanDiff_tree_eq_sum_alternating {V : Type u} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    rootMeanDiff T v lam = ∑ u : V,
      (-1 : ℝ) ^ (setToFinset {j : V | hT.IsAncestor v j u ∧ j ≠ v}).card *
        rootPathOccProd hT v lam u := by
  suffices hrec : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] {G : SimpleGraph W} (hG : G.IsTree),
      Fintype.card W = n → ∀ w : W, rootMeanDiff G w lam = ∑ u : W,
        (-1 : ℝ) ^ (setToFinset {j : W | hG.IsAncestor w j u ∧ j ≠ w}).card *
          rootPathOccProd hG w lam u from hrec (Fintype.card V) hT rfl v
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ G hG hcard w
    rw [rootMeanDiff_tree_eq hG w hlam, sum_univ_tree_eq_add_sum_childSubtree hG w]
    have hroot : (-1 : ℝ) ^ (setToFinset {j : W | hG.IsAncestor w j w ∧ j ≠ w}).card *
        rootPathOccProd hG w lam w = 1 := by
      rw [card_properAncestors_eq_dist hG w w, dist_self, pow_zero, rootPathOccProd_self, one_mul]
    rw [hroot, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ih _ (hcard ▸ card_childSubtree_lt hG hi) (isTree_childSubtree hG w i) rfl
      (childRoot G w i), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [card_properAncestors_eq_dist hG w u.1,
      card_properAncestors_eq_dist (isTree_childSubtree hG w i) (childRoot G w i) u,
      dist_root_eq_one_add_dist_childSubtree hG hi u, pow_add, pow_one,
      rootPathOccProd_childSubtree hG hi lam u]; ring

private lemma sum_rpow_rootPathOccProd_le {ρ p : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (3 / 2 : ℝ) 2)
    (hscalar : ∀ lam ∈ fugacityInterval, ∀ y : ℝ, 0 ≤ y →
      y * (lam * Real.exp (-y) / (1 + lam * Real.exp (-y))) ^ p /
        Real.log (1 + lam * Real.exp (-y)) ≤ ρ)
    {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : lam ∈ fugacityInterval) :
    (∑ u : V, rootPathOccProd hT v lam u ^ p) ≤ 1 + (1 - ρ)⁻¹ * rootLogRatio T v lam := by
  have hlam_pos := pos_of_mem_fugacityInterval hlam
  have hC0_nn : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (by linarith [hρ.2])
  suffices hrec : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] {G : SimpleGraph W} (hG : G.IsTree),
      Fintype.card W = n → ∀ w : W,
        (∑ u : W, rootPathOccProd hG w lam u ^ p) ≤ 1 + (1 - ρ)⁻¹ * rootLogRatio G w lam from
    hrec (Fintype.card V) hT rfl v
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ G hG hcard w
    rw [sum_univ_tree_eq_add_sum_childSubtree hG w, rootPathOccProd_self, Real.one_rpow,
      rootLogRatio_tree_eq_sum_log hG w hlam_pos, Finset.mul_sum]
    gcongr with i hi
    let Ti := childSubtree G w i; let ri_v := childRoot G w i
    have hTi := isTree_childSubtree hG w i
    have hfactor : (∑ u : ↥(setToFinset (G.bridgeReachSet i w)),
          rootPathOccProd hG w lam u.1 ^ p) = hardCoreOccProb Ti lam ri_v ^ p *
        ∑ u : ↥(setToFinset (G.bridgeReachSet i w)), rootPathOccProd hTi ri_v lam u ^ p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [rootPathOccProd_childSubtree hG hi lam u, Real.mul_rpow
        (hardCoreOccProb_nonneg Ti ri_v hlam_pos.le)
        (rootPathOccProd_nonneg hTi ri_v hlam_pos.le u)]
    have hih := ih _ (hcard ▸ card_childSubtree_lt hG hi) hTi rfl ri_v
    have hri_pos := rootOdds_pos Ti ri_v hlam_pos
    have hyi_nn := rootLogRatio_tree_nonneg hTi ri_v hlam_pos
    have hqi_eq := hardCoreOccProb_eq_rootOdds_div Ti ri_v hlam_pos.le
    have hqi_pos : 0 < hardCoreOccProb Ti lam ri_v := by rw [hqi_eq]; positivity
    have hlog_ge : hardCoreOccProb Ti lam ri_v ≤ Real.log (1 + rootOdds Ti ri_v lam) := by
      rw [hqi_eq]; exact q_le_log_one_add hri_pos
    have hlog_pos : 0 < Real.log (1 + rootOdds Ti ri_v lam) := lt_of_lt_of_le hqi_pos hlog_ge
    have hqp_le : hardCoreOccProb Ti lam ri_v ^ p ≤ Real.log (1 + rootOdds Ti ri_v lam) :=
      ((Real.rpow_le_rpow_of_exponent_ge hqi_pos
        (by rw [hqi_eq]; exact (div_le_one (by linarith)).mpr (by linarith))
        (by linarith [hp.1])).trans_eq (Real.rpow_one _)).trans hlog_ge
    have hy_qp_le : rootLogRatio Ti ri_v lam * hardCoreOccProb Ti lam ri_v ^ p ≤
        ρ * Real.log (1 + rootOdds Ti ri_v lam) := by
      have hsc := hscalar lam hlam (rootLogRatio Ti ri_v lam) hyi_nn
      rwa [mul_exp_neg_rootLogRatio Ti ri_v hlam_pos, ← hqi_eq, div_le_iff₀ hlog_pos] at hsc
    have hC0_id : 1 + (1 - ρ)⁻¹ * ρ = (1 - ρ)⁻¹ := by
      field_simp [(by linarith [hρ.2] : 1 - ρ ≠ 0)]; ring
    rw [hfactor]
    calc hardCoreOccProb Ti lam ri_v ^ p *
          ∑ u : ↥(setToFinset (G.bridgeReachSet i w)), rootPathOccProd hTi ri_v lam u ^ p
        ≤ hardCoreOccProb Ti lam ri_v ^ p * (1 + (1 - ρ)⁻¹ * rootLogRatio Ti ri_v lam) :=
          mul_le_mul_of_nonneg_left hih (Real.rpow_nonneg hqi_pos.le p)
      _ = hardCoreOccProb Ti lam ri_v ^ p +
            (1 - ρ)⁻¹ * (rootLogRatio Ti ri_v lam * hardCoreOccProb Ti lam ri_v ^ p) := by ring
      _ ≤ Real.log (1 + rootOdds Ti ri_v lam) +
            (1 - ρ)⁻¹ * (ρ * Real.log (1 + rootOdds Ti ri_v lam)) := by gcongr
      _ = (1 - ρ)⁻¹ * Real.log (1 + rootOdds Ti ri_v lam) := by
          rw [show Real.log (1 + rootOdds Ti ri_v lam) +
              (1 - ρ)⁻¹ * (ρ * Real.log (1 + rootOdds Ti ri_v lam)) =
              (1 + (1 - ρ)⁻¹ * ρ) * Real.log (1 + rootOdds Ti ri_v lam) by ring, hC0_id]

private lemma abs_rootMeanDiff_tree_le {ρ p : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (3 / 2 : ℝ) 2)
    (hscalar : ∀ lam ∈ fugacityInterval, ∀ y : ℝ, 0 ≤ y →
      y * (lam * Real.exp (-y) / (1 + lam * Real.exp (-y))) ^ p /
        Real.log (1 + lam * Real.exp (-y)) ≤ ρ)
    {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : lam ∈ fugacityInterval) :
    |rootMeanDiff T v lam| ≤
      (Fintype.card V : ℝ) ^ (1 - 1 / p) * (1 + (1 - ρ)⁻¹ * rootLogRatio T v lam) ^ (1 / p) := by
  have hlam_pos := pos_of_mem_fugacityInterval hlam; have hp_pos : 0 < p := by linarith [hp.1]
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith [hp.1])).mpr rfl
  have hq_inv : 1 / q = 1 - 1 / p := by
    dsimp [q]; field_simp [hp_pos.ne', (by linarith [hp.1] : p - 1 ≠ 0)]
  have habs_le : |rootMeanDiff T v lam| ≤ ∑ u : V, rootPathOccProd hT v lam u * 1 := by
    rw [rootMeanDiff_tree_eq_sum_alternating hT v hlam_pos.le]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ ↦ ?_))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_one,
      abs_of_nonneg (rootPathOccProd_nonneg hT v hlam_pos.le u)]
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun u _ ↦ rootPathOccProd_nonneg hT v hlam_pos.le u) (fun _ _ ↦ zero_le_one)
  have hones : (∑ _u : V, (1 : ℝ) ^ q) ^ (1 / q) = (Fintype.card V : ℝ) ^ (1 - 1 / p) := by
    simp [hq_inv]
  have hS_nn : 0 ≤ ∑ u : V, rootPathOccProd hT v lam u ^ p :=
    Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg (rootPathOccProd_nonneg hT v hlam_pos.le u) p
  have hS_le := sum_rpow_rootPathOccProd_le hρ hp hscalar hT v hlam
  calc |rootMeanDiff T v lam| ≤ ∑ u : V, rootPathOccProd hT v lam u * 1 := habs_le
    _ ≤ (∑ u : V, rootPathOccProd hT v lam u ^ p) ^ (1 / p) * (∑ _u : V, (1 : ℝ) ^ q) ^ (1 / q) :=
        hholder
    _ = (Fintype.card V : ℝ) ^ (1 - 1 / p) *
          (∑ u : V, rootPathOccProd hT v lam u ^ p) ^ (1 / p) := by rw [hones, mul_comm]
    _ ≤ (Fintype.card V : ℝ) ^ (1 - 1 / p) *
          (1 + (1 - ρ)⁻¹ * rootLogRatio T v lam) ^ (1 / p) := by gcongr

private lemma exp_neg_mul_one_add_rpow_le {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 0 ≤ K)
    {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-α * y) * (1 + K * y) ^ β ≤ (max 1 (K * β / α)) ^ β := by
  let c : ℝ := α / β; have hc_pos : 0 < c := div_pos hα hβ
  let M : ℝ := max 1 (K / c); have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_le : K ≤ M * c := (div_le_iff₀ hc_pos).mp (le_max_right _ _)
  have hlin : 1 + K * y ≤ M * Real.exp (c * y) := by
    calc 1 + K * y ≤ M + (M * c) * y := by
          have := mul_le_mul_of_nonneg_right hK_le hy; have := le_max_left (1 : ℝ) (K / c); linarith
      _ = M * (1 + c * y) := by ring
      _ ≤ M * Real.exp (c * y) :=
          mul_le_mul_of_nonneg_left (by have := Real.add_one_le_exp (c * y); linarith) hM_pos.le
  have hrpow : (1 + K * y) ^ β ≤ M ^ β * Real.exp (α * y) := by
    calc (1 + K * y) ^ β ≤ (M * Real.exp (c * y)) ^ β :=
          Real.rpow_le_rpow (by positivity) hlin hβ.le
      _ = M ^ β * Real.exp (α * y) := by
          rw [Real.mul_rpow hM_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2; dsimp [c]; field_simp [hβ.ne']
  calc Real.exp (-α * y) * (1 + K * y) ^ β ≤ Real.exp (-α * y) * (M ^ β * Real.exp (α * y)) :=
        mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
    _ = M ^ β * (Real.exp (-α * y) * Real.exp (α * y)) := by ring
    _ = (max 1 (K * β / α)) ^ β := by
        rw [← Real.exp_add, show -α * y + α * y = 0 by ring, Real.exp_zero, mul_one]
        dsimp [M, c]; rw [div_div_eq_mul_div]

private lemma child_log_bounds {ρ p u G C0 H L : ℝ}
    (hscalar : ∀ lam ∈ fugacityInterval, ∀ y : ℝ, 0 ≤ y →
      y * (lam * Real.exp (-y) / (1 + lam * Real.exp (-y))) ^ p /
        Real.log (1 + lam * Real.exp (-y)) ≤ ρ)
    (hp1 : 1 < p) (hup : p < u) (hG0 : 0 ≤ G) (hC0 : 0 ≤ C0)
    (hL : L = (12 / 13 : ℝ) ^ (u - 1) + G * (12 / 13 : ℝ) ^ (u - p) * ρ)
    (hH : H = (12 : ℝ) ^ (u - 1) * (max 1 (C0 * (2 * u / p) / (u - 1))) ^ (2 * u / p))
    {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (v : V) {lam : ℝ}
    (hlam : lam ∈ fugacityInterval) :
    hardCoreOccProb T lam v ^ u * (1 + G * rootLogRatio T v lam) ≤
        L * Real.log (1 + rootOdds T v lam) ∧
      hardCoreOccProb T lam v ^ u * (1 + C0 * rootLogRatio T v lam) ^ (2 * u / p) ≤
        H * Real.log (1 + rootOdds T v lam) := by
  have hlam_pos := pos_of_mem_fugacityInterval hlam
  have hlam_le : lam ≤ 12 := (mem_fugacityInterval.mp hlam).2
  have hr_pos := rootOdds_pos T v hlam_pos
  have hr_le : rootOdds T v lam ≤ 12 := (rootOdds_tree_le_lam hT v hlam_pos).trans hlam_le
  have hy_nn := rootLogRatio_tree_nonneg hT v hlam_pos
  have hr_exp := mul_exp_neg_rootLogRatio T v hlam_pos
  have hq_eq := hardCoreOccProb_eq_rootOdds_div T v hlam_pos.le
  have hq_pos : 0 < hardCoreOccProb T lam v := by rw [hq_eq]; positivity
  have hq_le_qStar : hardCoreOccProb T lam v ≤ 12 / 13 := by
    rw [hq_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog_ge : hardCoreOccProb T lam v ≤ Real.log (1 + rootOdds T v lam) := by
    rw [hq_eq]; exact q_le_log_one_add hr_pos
  have hlog_pos : 0 < Real.log (1 + rootOdds T v lam) := lt_of_lt_of_le hq_pos hlog_ge
  have hqu_div : hardCoreOccProb T lam v ^ u / Real.log (1 + rootOdds T v lam) ≤
      hardCoreOccProb T lam v ^ (u - 1) := by
    calc hardCoreOccProb T lam v ^ u / Real.log (1 + rootOdds T v lam)
        ≤ hardCoreOccProb T lam v ^ u / hardCoreOccProb T lam v :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hq_pos.le u) hq_pos hlog_ge
      _ = hardCoreOccProb T lam v ^ (u - 1) := by
          conv_lhs => rw [← show (u - 1) + 1 = u by ring, Real.rpow_add hq_pos, Real.rpow_one]
          field_simp [hq_pos.ne']
  constructor
  · have hterm1 : hardCoreOccProb T lam v ^ u / Real.log (1 + rootOdds T v lam) ≤
        (12 / 13 : ℝ) ^ (u - 1) :=
      hqu_div.trans (Real.rpow_le_rpow hq_pos.le hq_le_qStar (by linarith))
    have hterm2 : rootLogRatio T v lam * hardCoreOccProb T lam v ^ u /
        Real.log (1 + rootOdds T v lam) ≤ (12 / 13 : ℝ) ^ (u - p) * ρ := by
      have hsc := hscalar lam hlam (rootLogRatio T v lam) hy_nn; rw [hr_exp, ← hq_eq] at hsc
      have hqu : hardCoreOccProb T lam v ^ u =
          hardCoreOccProb T lam v ^ (u - p) * hardCoreOccProb T lam v ^ p := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      rw [show rootLogRatio T v lam * hardCoreOccProb T lam v ^ u /
            Real.log (1 + rootOdds T v lam) =
          hardCoreOccProb T lam v ^ (u - p) *
            (rootLogRatio T v lam * hardCoreOccProb T lam v ^ p /
              Real.log (1 + rootOdds T v lam)) by rw [hqu]; ring]
      exact mul_le_mul (Real.rpow_le_rpow hq_pos.le hq_le_qStar (by linarith))
        hsc (by positivity) (by positivity)
    rw [← div_le_iff₀ hlog_pos]
    calc hardCoreOccProb T lam v ^ u * (1 + G * rootLogRatio T v lam) /
            Real.log (1 + rootOdds T v lam)
        = hardCoreOccProb T lam v ^ u / Real.log (1 + rootOdds T v lam) +
            G * (rootLogRatio T v lam * hardCoreOccProb T lam v ^ u /
              Real.log (1 + rootOdds T v lam)) := by ring
      _ ≤ (12 / 13 : ℝ) ^ (u - 1) + G * ((12 / 13 : ℝ) ^ (u - p) * ρ) := by gcongr
      _ = L := by rw [hL]; ring
  · rw [← div_le_iff₀ hlog_pos]
    have hq_le_r : hardCoreOccProb T lam v ≤ rootOdds T v lam := by
      rw [hq_eq]; exact div_le_self hr_pos.le (by linarith)
    have hr_rpow : rootOdds T v lam ^ (u - 1) ≤
        (12 : ℝ) ^ (u - 1) * Real.exp (-(u - 1) * rootLogRatio T v lam) := by
      calc rootOdds T v lam ^ (u - 1) ≤ (12 * Real.exp (-rootLogRatio T v lam)) ^ (u - 1) :=
            Real.rpow_le_rpow hr_pos.le
              (by rw [← hr_exp]; exact mul_le_mul_of_nonneg_right hlam_le (Real.exp_pos _).le)
              (by linarith)
        _ = (12 : ℝ) ^ (u - 1) * Real.exp (-(u - 1) * rootLogRatio T v lam) := by
            rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
    have hexp_poly := exp_neg_mul_one_add_rpow_le (α := u - 1) (β := 2 * u / p) (K := C0)
      (by linarith) (div_pos (mul_pos zero_lt_two (lt_trans (by linarith) hup)) (by linarith))
      hC0 hy_nn
    calc hardCoreOccProb T lam v ^ u * (1 + C0 * rootLogRatio T v lam) ^ (2 * u / p) /
            Real.log (1 + rootOdds T v lam)
        = (hardCoreOccProb T lam v ^ u / Real.log (1 + rootOdds T v lam)) *
            (1 + C0 * rootLogRatio T v lam) ^ (2 * u / p) := by ring
      _ ≤ rootOdds T v lam ^ (u - 1) * (1 + C0 * rootLogRatio T v lam) ^ (2 * u / p) :=
          mul_le_mul_of_nonneg_right
            (hqu_div.trans (Real.rpow_le_rpow hq_pos.le hq_le_r (by linarith)))
            (Real.rpow_nonneg (by positivity) _)
      _ ≤ ((12 : ℝ) ^ (u - 1) * Real.exp (-(u - 1) * rootLogRatio T v lam)) *
            (1 + C0 * rootLogRatio T v lam) ^ (2 * u / p) :=
          mul_le_mul_of_nonneg_right hr_rpow (Real.rpow_nonneg (by positivity) _)
      _ = (12 : ℝ) ^ (u - 1) * (Real.exp (-(u - 1) * rootLogRatio T v lam) *
            (1 + C0 * rootLogRatio T v lam) ^ (2 * u / p)) := by ring
      _ ≤ H := by rw [hH]; exact mul_le_mul_of_nonneg_left hexp_poly (by positivity)

private lemma holder_child_sum_le {V : Type*} {S : Finset V} {u a B M : ℝ}
    (hu : 0 < u) (ha : 0 < a) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hconj : u.HolderConjugate (1 / a)) (f ni : V → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hni : ∀ i ∈ S, 0 ≤ ni i)
    (hsum : (∑ i ∈ S, f i ^ u) ≤ B * M) :
    (∑ i ∈ S, f i * ni i ^ a) ≤ B ^ (1 / u) * M ^ (1 / u) * (∑ i ∈ S, ni i) ^ a := by
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg S hconj hf
    (fun i hi ↦ Real.rpow_nonneg (hni i hi) a)
  have hni_factor : (∑ i ∈ S, (ni i ^ a) ^ (1 / a)) ^ (1 / (1 / a)) = (∑ i ∈ S, ni i) ^ a := by
    rw [one_div_one_div]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (hni i hi), mul_one_div_cancel ha.ne', Real.rpow_one]
  have hf_rpow : (∑ i ∈ S, f i ^ u) ^ (1 / u) ≤ B ^ (1 / u) * M ^ (1 / u) :=
    (Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) u)
      hsum (by positivity)).trans_eq (Real.mul_rpow hB hM)
  calc (∑ i ∈ S, f i * ni i ^ a)
      ≤ (∑ i ∈ S, f i ^ u) ^ (1 / u) *
          (∑ i ∈ S, (ni i ^ a) ^ (1 / a)) ^ (1 / (1 / a)) := hholder
    _ = (∑ i ∈ S, f i ^ u) ^ (1 / u) * (∑ i ∈ S, ni i) ^ a := by rw [hni_factor]
    _ ≤ B ^ (1 / u) * M ^ (1 / u) * (∑ i ∈ S, ni i) ^ a :=
        mul_le_mul_of_nonneg_right hf_rpow (Real.rpow_nonneg (Finset.sum_nonneg hni) a)

private lemma sq_le_of_abs_le_rpow {x c A B e₁ e₂ : ℝ} (f₁ f₂ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he₁ : e₁ * ((2 : ℕ) : ℝ) = f₁) (he₂ : e₂ * ((2 : ℕ) : ℝ) = f₂)
    (h : |x| ≤ c * A ^ e₁ * B ^ e₂) : x ^ 2 ≤ c ^ 2 * A ^ f₁ * B ^ f₂ := by
  have hsq := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs, mul_pow, mul_pow, ← Real.rpow_natCast (A ^ e₁) 2,
    ← Real.rpow_natCast (B ^ e₂) 2, ← Real.rpow_mul hA, ← Real.rpow_mul hB, he₁, he₂] at hsq
  exact hsq

private lemma abs_rootVarDiff_tree_le {ρ p : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (3 / 2 : ℝ) 2)
    (hscalar : ∀ lam ∈ fugacityInterval, ∀ y : ℝ, 0 ≤ y →
      y * (lam * Real.exp (-y) / (1 + lam * Real.exp (-y))) ^ p /
        Real.log (1 + lam * Real.exp (-y)) ≤ ρ) :
    let a : ℝ := 2 - 2 / p; let u : ℝ := 1 / (1 - a); let qStar : ℝ := 12 / 13
    let G : ℝ := (qStar ^ (u - 1) + 1) / (1 - qStar ^ (u - p) * ρ); let C0 : ℝ := (1 - ρ)⁻¹
    let H : ℝ := (12 : ℝ) ^ (u - 1) * (max 1 (C0 * (2 * u / p) / (u - 1))) ^ (2 * u / p)
    let L : ℝ := qStar ^ (u - 1) + G * qStar ^ (u - p) * ρ
    let C1 : ℝ := H ^ (1 / u) / (G ^ (1 / u) - L ^ (1 / u))
    0 < G ∧ 0 < C1 ∧
      ∀ {V : Type w} [Fintype V] {T : SimpleGraph V}, T.IsTree → ∀ (v : V) {lam : ℝ},
        lam ∈ fugacityInterval →
          |rootVarDiff T v lam| ≤
            C1 * (Fintype.card V : ℝ) ^ a * (1 + G * rootLogRatio T v lam) ^ (1 / u) := by
  intro a u qStar G C0 H L C1
  have hp_pos : 0 < p := by linarith [hp.1]
  have ha_lo : 2 / 3 < a := by
    dsimp [a]; have : 2 / p < 4 / 3 := by rw [div_lt_div_iff₀ hp_pos (by norm_num)]; linarith [hp.1]
    linarith
  have ha_hi : a < 1 := by dsimp [a]; have : 1 < 2 / p := (one_lt_div hp_pos).mpr hp.2; linarith
  have ha_pos : 0 < a := by linarith
  have h1a_pos : 0 < 1 - a := by linarith
  have hu_eq : u = p / (2 - p) := by
    dsimp [u, a]
    rw [show 1 - (2 - 2 / p) = (2 - p) / p by field_simp [hp_pos.ne']; ring, one_div_div]
  have hu_gt_p : p < u := by rw [hu_eq, lt_div_iff₀ (by linarith [hp.2])]; nlinarith [hp.1, hp.2]
  have hu_pos : 0 < u := by linarith [hp.1]
  have hqStar_pos : 0 < qStar := by dsimp [qStar]; norm_num
  have hqp_lt_one : qStar ^ (u - p) * ρ < 1 := by
    have h1 : qStar ^ (u - p) < 1 :=
      Real.rpow_lt_one hqStar_pos.le (by dsimp [qStar]; norm_num) (by linarith)
    nlinarith [hρ.1, hρ.2, Real.rpow_pos_of_pos hqStar_pos (u - p)]
  have hG_pos : 0 < G := by dsimp [G]; exact div_pos (by positivity) (by linarith)
  have hL_pos : 0 < L := by dsimp [L]; have := hρ.1; positivity
  have hL_lt_G : L < G := by
    have hG_rel : G * (1 - qStar ^ (u - p) * ρ) = qStar ^ (u - 1) + 1 := by
      dsimp [G]; exact div_mul_cancel₀ _ (by linarith : 1 - qStar ^ (u - p) * ρ ≠ 0)
    dsimp [L]; linarith
  have hC0_pos : 0 < C0 := inv_pos.mpr (by linarith [hρ.2])
  have hH_pos : 0 < H := by
    dsimp [H]; exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)
  have hL_rpow_lt_G : L ^ (1 / u) < G ^ (1 / u) :=
    Real.rpow_lt_rpow hL_pos.le hL_lt_G (one_div_pos.mpr hu_pos)
  have hC1_pos : 0 < C1 := div_pos (Real.rpow_pos_of_pos hH_pos _) (sub_pos.mpr hL_rpow_lt_G)
  have hC1_eq : C1 * L ^ (1 / u) + H ^ (1 / u) = C1 * G ^ (1 / u) := by
    have hmul : C1 * (G ^ (1 / u) - L ^ (1 / u)) = H ^ (1 / u) :=
      div_mul_cancel₀ _ (sub_pos.mpr hL_rpow_lt_G).ne'
    linarith
  have hconj : u.HolderConjugate (1 / a) := by
    dsimp [u]; exact Real.holderConjugate_one_div h1a_pos ha_pos (by ring)
  suffices hrec : ∀ n : ℕ, ∀ {W : Type w} [Fintype W] {K : SimpleGraph W} (hK : K.IsTree),
      Fintype.card W = n → ∀ w : W, ∀ {lam : ℝ}, lam ∈ fugacityInterval →
        |rootVarDiff K w lam| ≤
          C1 * (Fintype.card W : ℝ) ^ a * (1 + G * rootLogRatio K w lam) ^ (1 / u) from
    ⟨hG_pos, hC1_pos, fun {V} _ {T} hT v {lam} hlam ↦ hrec (Fintype.card V) hT rfl v hlam⟩
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ K hK hcard w lam hlam
    have hlam_pos : 0 < lam := pos_of_mem_fugacityInterval hlam
    have hyw_nn : 0 ≤ rootLogRatio K w lam := rootLogRatio_tree_nonneg hK w hlam_pos
    rcases (setToFinset (K.neighborSet w)).eq_empty_or_nonempty with hleaf | _
    · rw [rootVarDiff_tree_of_neighborSet_empty hK hlam_pos.le hleaf, abs_zero]; positivity
    · let S := setToFinset (K.neighborSet w)
      have htri : |rootVarDiff K w lam| ≤
          (∑ i ∈ S, hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) *
              |rootVarDiff (childSubtree K w i) (childRoot K w i) lam|) +
            ∑ i ∈ S, hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) *
              (1 - hardCoreOccProb (childSubtree K w i) lam (childRoot K w i)) *
              rootMeanDiff (childSubtree K w i) (childRoot K w i) lam ^ 2 := by
        have h1 : |∑ i ∈ S, hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) *
              rootVarDiff (childSubtree K w i) (childRoot K w i) lam| ≤
            ∑ i ∈ S, hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) *
              |rootVarDiff (childSubtree K w i) (childRoot K w i) lam| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
          rw [abs_mul, abs_of_nonneg (hardCoreOccProb_nonneg _ _ hlam_pos.le)]
        have h2 : |∑ i ∈ S, hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) *
              (1 - hardCoreOccProb (childSubtree K w i) lam (childRoot K w i)) *
              rootMeanDiff (childSubtree K w i) (childRoot K w i) lam ^ 2| =
            ∑ i ∈ S, hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) *
              (1 - hardCoreOccProb (childSubtree K w i) lam (childRoot K w i)) *
              rootMeanDiff (childSubtree K w i) (childRoot K w i) lam ^ 2 :=
          abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (hardCoreOccProb_mul_one_sub_nonneg _ _ hlam_pos.le) (sq_nonneg _))
        rw [rootVarDiff_tree_eq hK w hlam_pos.le, ← neg_add', abs_neg]
        exact (abs_add_le _ _).trans (add_le_add h1 (le_of_eq h2))
      have hcb := fun i (_ : i ∈ S) ↦ child_log_bounds hscalar (by linarith [hp.1]) hu_gt_p
        hG_pos.le hC0_pos.le rfl rfl (isTree_childSubtree hK w i) (childRoot K w i) hlam
      let ni : W → ℝ := fun i ↦ (Fintype.card ↥(setToFinset (K.bridgeReachSet i w)) : ℝ)
      let f1 : W → ℝ := fun i ↦ hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) *
        (1 + G * rootLogRatio (childSubtree K w i) (childRoot K w i) lam) ^ (1 / u)
      have hf1_nn : ∀ i ∈ S, 0 ≤ f1 i := fun i _ ↦ by
        have := rootLogRatio_tree_nonneg (isTree_childSubtree hK w i) (childRoot K w i) hlam_pos
        exact mul_nonneg (hardCoreOccProb_nonneg _ _ hlam_pos.le) (by positivity)
      have hstep_ih : (∑ i ∈ S, hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) *
            |rootVarDiff (childSubtree K w i) (childRoot K w i) lam|) ≤
          C1 * ∑ i ∈ S, f1 i * ni i ^ a := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
        have hih := ih (Fintype.card ↥(setToFinset (K.bridgeReachSet i w)))
          (hcard ▸ card_childSubtree_lt hK hi) (isTree_childSubtree hK w i) rfl
          (childRoot K w i) hlam
        have := mul_le_mul_of_nonneg_left hih
          (hardCoreOccProb_nonneg (childSubtree K w i) (childRoot K w i) hlam_pos.le)
        dsimp [f1, ni]; linarith
      have hf1_sum : (∑ i ∈ S, f1 i ^ u) ≤ L * rootLogRatio K w lam := by
        rw [rootLogRatio_tree_eq_sum_log hK w hlam_pos, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have := rootLogRatio_tree_nonneg (isTree_childSubtree hK w i) (childRoot K w i) hlam_pos
        rw [show f1 i ^ u = hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) ^ u *
            (1 + G * rootLogRatio (childSubtree K w i) (childRoot K w i) lam) by
          dsimp [f1]
          rw [Real.mul_rpow (hardCoreOccProb_nonneg _ _ hlam_pos.le) (by positivity),
            ← Real.rpow_mul (by positivity), one_div_mul_cancel hu_pos.ne', Real.rpow_one]]
        exact (hcb i hi).1
      have hsum1 := hstep_ih.trans (mul_le_mul_of_nonneg_left (holder_child_sum_le hu_pos ha_pos
        hL_pos.le hyw_nn hconj f1 ni hf1_nn (fun i _ ↦ Nat.cast_nonneg _) hf1_sum) hC1_pos.le)
      let f2 : W → ℝ := fun i ↦ hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) *
        (1 + C0 * rootLogRatio (childSubtree K w i) (childRoot K w i) lam) ^ (2 / p)
      have hf2_nn : ∀ i ∈ S, 0 ≤ f2 i := fun i _ ↦ by
        have := rootLogRatio_tree_nonneg (isTree_childSubtree hK w i) (childRoot K w i) hlam_pos
        exact mul_nonneg (hardCoreOccProb_nonneg _ _ hlam_pos.le) (by positivity)
      have hstep_delta : (∑ i ∈ S, hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) *
            (1 - hardCoreOccProb (childSubtree K w i) lam (childRoot K w i)) *
            rootMeanDiff (childSubtree K w i) (childRoot K w i) lam ^ 2) ≤
          ∑ i ∈ S, f2 i * ni i ^ a := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let Ki := childSubtree K w i; let ri_v := childRoot K w i
        have hKi : Ki.IsTree := isTree_childSubtree hK w i
        have hyi := rootLogRatio_tree_nonneg hKi ri_v hlam_pos
        have hdelta_sq : rootMeanDiff Ki ri_v lam ^ 2 ≤
            ni i ^ a * (1 + C0 * rootLogRatio Ki ri_v lam) ^ (2 / p) := by
          have hb := abs_rootMeanDiff_tree_le hρ hp hscalar hKi ri_v hlam
          rw [← one_mul (_ ^ (1 - 1 / p))] at hb
          have hs := sq_le_of_abs_le_rpow a (2 / p) (Nat.cast_nonneg _) (by positivity)
            (by dsimp [a]; norm_num; field_simp [hp_pos.ne'])
            (by norm_num; field_simp [hp_pos.ne']) hb
          rwa [one_pow, one_mul] at hs
        calc hardCoreOccProb Ki lam ri_v * (1 - hardCoreOccProb Ki lam ri_v) *
              rootMeanDiff Ki ri_v lam ^ 2
            ≤ hardCoreOccProb Ki lam ri_v * 1 *
                (ni i ^ a * (1 + C0 * rootLogRatio Ki ri_v lam) ^ (2 / p)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (sub_le_self 1 (hardCoreOccProb_nonneg Ki ri_v hlam_pos.le))
                (hardCoreOccProb_nonneg Ki ri_v hlam_pos.le)) hdelta_sq (sq_nonneg _)
                (mul_nonneg (hardCoreOccProb_nonneg Ki ri_v hlam_pos.le) zero_le_one)
          _ = f2 i * ni i ^ a := by dsimp [f2]; ring
      have hf2_sum : (∑ i ∈ S, f2 i ^ u) ≤ H * rootLogRatio K w lam := by
        rw [rootLogRatio_tree_eq_sum_log hK w hlam_pos, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have := rootLogRatio_tree_nonneg (isTree_childSubtree hK w i) (childRoot K w i) hlam_pos
        rw [show f2 i ^ u = hardCoreOccProb (childSubtree K w i) lam (childRoot K w i) ^ u *
            (1 + C0 * rootLogRatio (childSubtree K w i) (childRoot K w i) lam) ^ (2 * u / p) by
          dsimp [f2]
          rw [Real.mul_rpow (hardCoreOccProb_nonneg _ _ hlam_pos.le) (by positivity),
            ← Real.rpow_mul (by positivity)]; congr 2; ring]
        exact (hcb i hi).2
      have hsum2 := hstep_delta.trans (holder_child_sum_le hu_pos ha_pos hH_pos.le hyw_nn hconj
        f2 ni hf2_nn (fun i _ ↦ Nat.cast_nonneg _) hf2_sum)
      have hsum_ni_le : (∑ i ∈ S, ni i) ≤ (Fintype.card W : ℝ) := by
        have hcast : ((1 + ∑ i ∈ S, Fintype.card ↥(setToFinset (K.bridgeReachSet i w)) : ℕ) : ℝ) =
            (Fintype.card W : ℝ) := by
          exact_mod_cast (card_tree_eq_one_add_sum_childSubtree hK w).symm
        push_cast [ni] at hcast; linarith
      have hni_rpow_le : (∑ i ∈ S, ni i) ^ a ≤ (Fintype.card W : ℝ) ^ a :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hsum_ni_le ha_pos.le
      have hGy_rpow_le : G ^ (1 / u) * rootLogRatio K w lam ^ (1 / u) ≤
          (1 + G * rootLogRatio K w lam) ^ (1 / u) := by
        rw [← Real.mul_rpow hG_pos.le hyw_nn]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      calc |rootVarDiff K w lam|
          ≤ C1 * (L ^ (1 / u) * rootLogRatio K w lam ^ (1 / u) * (∑ i ∈ S, ni i) ^ a) +
              H ^ (1 / u) * rootLogRatio K w lam ^ (1 / u) * (∑ i ∈ S, ni i) ^ a :=
            htri.trans (add_le_add hsum1 hsum2)
        _ = C1 * (∑ i ∈ S, ni i) ^ a * (G ^ (1 / u) * rootLogRatio K w lam ^ (1 / u)) := by
            rw [show C1 * (L ^ (1 / u) * rootLogRatio K w lam ^ (1 / u) * (∑ i ∈ S, ni i) ^ a) +
                H ^ (1 / u) * rootLogRatio K w lam ^ (1 / u) * (∑ i ∈ S, ni i) ^ a =
                (C1 * L ^ (1 / u) + H ^ (1 / u)) *
                  (rootLogRatio K w lam ^ (1 / u) * (∑ i ∈ S, ni i) ^ a) by ring, hC1_eq]; ring
        _ ≤ C1 * (Fintype.card W : ℝ) ^ a * (1 + G * rootLogRatio K w lam) ^ (1 / u) := by gcongr

/-- Uniform sublinear root moment-change bounds: there exist $a \in (2/3, 1)$ and $C > 0$ such
that for every finite tree $T$ on $n$ vertices, every root $v$, and every $\lambda \in [1/4, 12]$,
$q_v (1 - q_v) \delta_v^2 \le C n^a$ and $q_v (1 - q_v) \gamma_v^2 \le C n^{2a}$. -/
theorem exists_root_moment_bounds :
    ∃ a ∈ Set.Ioo (2 / 3 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] (T : SimpleGraph V), T.IsTree →
        ∀ (v : V) (lam : ℝ), lam ∈ fugacityInterval →
          hardCoreOccProb T lam v * (1 - hardCoreOccProb T lam v) *
              rootMeanDiff T v lam ^ 2 ≤ C * (Fintype.card V : ℝ) ^ a ∧
            hardCoreOccProb T lam v * (1 - hardCoreOccProb T lam v) *
              rootVarDiff T v lam ^ 2 ≤ C * (Fintype.card V : ℝ) ^ (2 * a) := by
  obtain ⟨ρ, hρ, p, hp, hscalar⟩ := exists_scalar_estimate
  let a : ℝ := 2 - 2 / p; have hp_pos : 0 < p := by linarith [hp.1]
  have ha_mem : a ∈ Set.Ioo (2 / 3 : ℝ) 1 := ⟨by
      have : 2 / p < 4 / 3 := (div_lt_div_iff₀ hp_pos (by norm_num)).mpr (by linarith [hp.1])
      dsimp [a]; linarith,
    by dsimp [a]; have : 1 < 2 / p := (one_lt_div hp_pos).mpr hp.2; linarith⟩
  let u : ℝ := 1 / (1 - a); let C0 : ℝ := (1 - ρ)⁻¹
  have hu_pos : 0 < u := one_div_pos.mpr (by linarith [ha_mem.2])
  have hC0_pos : 0 < C0 := inv_pos.mpr (by linarith [hρ.2])
  obtain ⟨hG_pos, _, hvar_bound⟩ := abs_rootVarDiff_tree_le hρ hp hscalar
  let qStar : ℝ := 12 / 13; let G : ℝ := (qStar ^ (u - 1) + 1) / (1 - qStar ^ (u - p) * ρ)
  let H : ℝ := (12 : ℝ) ^ (u - 1) * (max 1 (C0 * (2 * u / p) / (u - 1))) ^ (2 * u / p)
  let L : ℝ := qStar ^ (u - 1) + G * qStar ^ (u - p) * ρ
  let C1 : ℝ := H ^ (1 / u) / (G ^ (1 / u) - L ^ (1 / u))
  let K1 : ℝ := 12 * (max 1 (C0 * (2 / p) / 1)) ^ (2 / p)
  let K2 : ℝ := 12 * C1 ^ 2 * (max 1 (G * (2 / u) / 1)) ^ (2 / u)
  let C : ℝ := max K1 K2
  have hK1_pos : 0 < K1 := by
    dsimp [K1]; exact mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)
  refine ⟨a, ha_mem, C, lt_of_lt_of_le hK1_pos (le_max_left _ _), fun {V} _ T hT v lam hlam ↦ ?_⟩
  have hlam_pos := pos_of_mem_fugacityInterval hlam
  have hyv_nn := rootLogRatio_tree_nonneg hT v hlam_pos
  have hqq_le : hardCoreOccProb T lam v * (1 - hardCoreOccProb T lam v) ≤
      12 * Real.exp (-rootLogRatio T v lam) :=
    (hardCoreOccProb_mul_one_sub_le_rootOdds T v hlam_pos.le).trans
      (by rw [← mul_exp_neg_rootLogRatio T v hlam_pos]
          exact mul_le_mul_of_nonneg_right (mem_fugacityInterval.mp hlam).2 (Real.exp_pos _).le)
  constructor
  · have hdelta_sq : rootMeanDiff T v lam ^ 2 ≤
        (Fintype.card V : ℝ) ^ a * (1 + C0 * rootLogRatio T v lam) ^ (2 / p) := by
      have hb := abs_rootMeanDiff_tree_le hρ hp hscalar hT v hlam
      rw [← one_mul (_ ^ (1 - 1 / p))] at hb
      have hs := sq_le_of_abs_le_rpow a (2 / p) (Nat.cast_nonneg _) (by positivity)
        (by dsimp [a]; norm_num; field_simp [hp_pos.ne'])
        (by norm_num; field_simp [hp_pos.ne']) hb
      rwa [one_pow, one_mul] at hs
    have hexp1 := exp_neg_mul_one_add_rpow_le (α := 1) (β := 2 / p) (K := C0)
      zero_lt_one (by positivity) hC0_pos.le hyv_nn
    rw [neg_one_mul] at hexp1
    calc hardCoreOccProb T lam v * (1 - hardCoreOccProb T lam v) * rootMeanDiff T v lam ^ 2
        ≤ (12 * Real.exp (-rootLogRatio T v lam)) *
            ((Fintype.card V : ℝ) ^ a * (1 + C0 * rootLogRatio T v lam) ^ (2 / p)) :=
          mul_le_mul hqq_le hdelta_sq (sq_nonneg _) (by positivity)
      _ = (12 * (Real.exp (-rootLogRatio T v lam) *
            (1 + C0 * rootLogRatio T v lam) ^ (2 / p))) * (Fintype.card V : ℝ) ^ a := by ring
      _ ≤ K1 * (Fintype.card V : ℝ) ^ a := by dsimp [K1]; gcongr
      _ ≤ C * (Fintype.card V : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hgamma_sq : rootVarDiff T v lam ^ 2 ≤
        C1 ^ 2 * (Fintype.card V : ℝ) ^ (2 * a) * (1 + G * rootLogRatio T v lam) ^ (2 / u) :=
      sq_le_of_abs_le_rpow (2 * a) (2 / u) (Nat.cast_nonneg _) (by positivity)
        (by norm_num; ring) (by dsimp [u, a]; norm_num; field_simp [hp_pos.ne'])
        (hvar_bound hT v hlam)
    have hexp2 := exp_neg_mul_one_add_rpow_le (α := 1) (β := 2 / u) (K := G)
      zero_lt_one (by positivity) hG_pos.le hyv_nn
    rw [neg_one_mul] at hexp2
    calc hardCoreOccProb T lam v * (1 - hardCoreOccProb T lam v) * rootVarDiff T v lam ^ 2
        ≤ (12 * Real.exp (-rootLogRatio T v lam)) *
            (C1 ^ 2 * (Fintype.card V : ℝ) ^ (2 * a) *
              (1 + G * rootLogRatio T v lam) ^ (2 / u)) :=
          mul_le_mul hqq_le hgamma_sq (sq_nonneg _) (by positivity)
      _ = (12 * C1 ^ 2 * (Real.exp (-rootLogRatio T v lam) *
            (1 + G * rootLogRatio T v lam) ^ (2 / u))) * (Fintype.card V : ℝ) ^ (2 * a) := by ring
      _ ≤ K2 * (Fintype.card V : ℝ) ^ (2 * a) := by dsimp [K2]; gcongr
      _ ≤ C * (Fintype.card V : ℝ) ^ (2 * a) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end RootMomentBounds

end Papers.arxiv_2609_20961
