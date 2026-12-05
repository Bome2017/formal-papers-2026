module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanyuan Cai, Emre Sahinoglu, Shahin
   Shahrampour, "Curvature-Independent Regret Bounds for Distributed Online Optimization on
   Hadamard Manifolds", arXiv:2609.13646 (v1), https://arxiv.org/abs/2609.13646. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HorosphericalConvexity

/-!
# Problem Formulation, Standing Assumptions, and D-ROGD Algorithm

This module formalizes the problem setup, standing assumptions, nearest-point projection helper,
and Distributed Riemannian Online Gradient Descent (D-ROGD) algorithm on Hadamard manifolds from
`paper.tex` (`arXiv:2609.13646v1`), under standard Lean axioms:

1. **Problem formulation**: collective global loss `globalLoss`, static regret `staticRegret`,
   and optimal fixed hindsight decision predicate `IsBestFixedDecision`.
2. **Standing assumptions**: feasible-set compactness, geodesic convexity, and diameter bound
   (`FeasibleSetAssumptions`); symmetric doubly stochastic network matrix with spectral gap
   (`NetworkAssumptions`); and uniform local Lipschitzness on an $r$-thickening
   (`thickeningSet`, `LocalLossAssumptions`), together with existence of a best fixed decision
   (`exists_isBestFixedDecision`).
3. **Metric projection**: Hadamard $\mathrm{CAT}(0)$ nearest-point projection `metricProj` onto
   the feasible set and its non-expansiveness and fixed-point API.
4. **D-ROGD algorithm and iterate invariants**: `IsDROGDRun` encoding initialization,
   horospherical or strongly horospherical subgradient selection, projected exponential updates, and
   weighted Fréchet-mean consensus, together with equivalence of constrained and unconstrained
   consensus minimization (`isWeightedFrechetMean_consensus_iff_on_feasible`) and iterate bounds
   (`y_mem`, `x_mem`, `subgrad_mem_horospherical`, `norm_subgrad_le`, `dist_step_le`).

## Main declarations

- `Papers.arxiv_2609_13646.globalLoss`, `Papers.arxiv_2609_13646.staticRegret`,
  `Papers.arxiv_2609_13646.IsBestFixedDecision`.
- `Papers.arxiv_2609_13646.FeasibleSetAssumptions`,
  `Papers.arxiv_2609_13646.NetworkAssumptions`,
  `Papers.arxiv_2609_13646.thickeningSet`,
  `Papers.arxiv_2609_13646.LocalLossAssumptions`,
  `Papers.arxiv_2609_13646.exists_isBestFixedDecision`.
- `Papers.arxiv_2609_13646.metricProj`,
  `Papers.arxiv_2609_13646.lipschitzWith_one_metricProj`,
  `Papers.arxiv_2609_13646.dist_metricProj_le_dist`.
- `Papers.arxiv_2609_13646.IsDROGDRun`,
  `Papers.arxiv_2609_13646.isWeightedFrechetMean_consensus_iff_on_feasible`,
  `Papers.arxiv_2609_13646.IsDROGDRun.y_mem`,
  `Papers.arxiv_2609_13646.IsDROGDRun.x_mem`,
  `Papers.arxiv_2609_13646.IsDROGDRun.subgrad_mem_horospherical`,
  `Papers.arxiv_2609_13646.IsDROGDRun.norm_subgrad_le`,
  `Papers.arxiv_2609_13646.IsDROGDRun.dist_step_le`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2609.13646v1`):

- , : `globalLoss`, `staticRegret`,
  `IsBestFixedDecision`.
- : `FeasibleSetAssumptions`, `metricProj`.
- : `NetworkAssumptions`, `NetworkAssumptions.sigmaTwo`.
- : `thickeningSet`, `LocalLossAssumptions`, `exists_isBestFixedDecision`.
- : `IsDROGDRun`, `isWeightedFrechetMean_consensus_iff_on_feasible`,
  `IsDROGDRun.y_mem`, `IsDROGDRun.x_mem`, `IsDROGDRun.subgrad_mem_horospherical`,
  `IsDROGDRun.norm_subgrad_le`, `IsDROGDRun.dist_step_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13646

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

/-! ### 1. Problem Formulation -/

section ProblemFormulation

variable {M : Type*}

/-- The **collective global loss** at round $t$:
$f_t(x) := \frac{1}{n} \sum_{i=1}^n f_{i,t}(x)$. -/
noncomputable def globalLoss {n : ℕ} (f : Fin n → ℕ → M → ℝ) (t : ℕ) (x : M) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i t x

/-- Definitional unfolding identity for `globalLoss`. -/
theorem globalLoss_def {n : ℕ} (f : Fin n → ℕ → M → ℝ) (t : ℕ) (x : M) :
    globalLoss f t x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i t x := by
  rw [globalLoss]

/-- The **collective static regret** over $T$ rounds relative to a comparator $x^\ast \in M$:
$\mathrm{Reg}(T) := \frac{1}{n} \sum_{i=1}^n \sum_{t=1}^T f_t(x_{i,t}) -
\sum_{t=1}^T f_t(x^\ast)$. -/
noncomputable def staticRegret {n : ℕ} (f : Fin n → ℕ → M → ℝ) (x : Fin n → ℕ → M)
    (xStar : M) (T : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, globalLoss f t (x i t) -
    ∑ t ∈ Finset.Icc 1 T, globalLoss f t xStar

/-- Definitional unfolding identity for `staticRegret`. -/
theorem staticRegret_def {n : ℕ} (f : Fin n → ℕ → M → ℝ) (x : Fin n → ℕ → M)
    (xStar : M) (T : ℕ) :
    staticRegret f x xStar T =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, globalLoss f t (x i t) -
        ∑ t ∈ Finset.Icc 1 T, globalLoss f t xStar := by
  rw [staticRegret]

/-- Predicate expressing that $x^\ast \in \mathcal{X}$ is a **best fixed decision** in hindsight
over the horizon $[T]$, i.e., $x^\ast \in \arg\min_{z \in \mathcal{X}} \sum_{t=1}^T f_t(z)$. -/
def IsBestFixedDecision {n : ℕ} (X : Set M) (f : Fin n → ℕ → M → ℝ) (T : ℕ) (xStar : M) :
    Prop :=
  xStar ∈ X ∧
    ∀ z ∈ X, ∑ t ∈ Finset.Icc 1 T, globalLoss f t xStar ≤ ∑ t ∈ Finset.Icc 1 T, globalLoss f t z

/-- Definitional unfolding identity for `IsBestFixedDecision`. -/
theorem isBestFixedDecision_def {n : ℕ} (X : Set M) (f : Fin n → ℕ → M → ℝ) (T : ℕ)
    (xStar : M) :
    IsBestFixedDecision X f T xStar =
      (xStar ∈ X ∧
        ∀ z ∈ X, ∑ t ∈ Finset.Icc 1 T, globalLoss f t xStar ≤
          ∑ t ∈ Finset.Icc 1 T, globalLoss f t z) := by
  rw [IsBestFixedDecision]

/-- Logical characterization of `IsBestFixedDecision`. -/
@[simp]
theorem isBestFixedDecision_iff {n : ℕ} {X : Set M} {f : Fin n → ℕ → M → ℝ} {T : ℕ}
    {xStar : M} :
    IsBestFixedDecision X f T xStar ↔
      xStar ∈ X ∧
        ∀ z ∈ X, ∑ t ∈ Finset.Icc 1 T, globalLoss f t xStar ≤
          ∑ t ∈ Finset.Icc 1 T, globalLoss f t z := by
  rw [isBestFixedDecision_def]

end ProblemFormulation

/-! ### 2. Standing Assumptions -/

section FeasibleSetAssumptions

variable {M : Type*} [PseudoMetricSpace M]

/-- Standing assumptions on the common **feasible set** $\mathcal{X} \subseteq M$ with
diameter bound $D$: nonemptiness, compactness, geodesic convexity, and pairwise distance bound
$d(x, y) \le D$. -/
structure FeasibleSetAssumptions (X : Set M) (D : ℝ) : Prop where
  /-- The feasible set $\mathcal{X}$ is nonempty. -/
  nonempty : X.Nonempty
  /-- The feasible set $\mathcal{X}$ is compact. -/
  compact : IsCompact X
  /-- The feasible set $\mathcal{X}$ is geodesically convex. -/
  geodesicallyConvex : Metric.IsGeodesicallyConvex X
  /-- Every pair of points in $\mathcal{X}$ has distance at most $D$. -/
  diam_le : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D

/-- Any diameter bound $D$ satisfying `FeasibleSetAssumptions X D` is nonnegative. -/
theorem FeasibleSetAssumptions.diam_nonneg {X : Set M} {D : ℝ}
    (hX : FeasibleSetAssumptions X D) : 0 ≤ D := by
  obtain ⟨x, hx⟩ := hX.nonempty
  have h := hX.diam_le x hx x hx
  rwa [dist_self] at h

/-- A compact feasible set in a Hausdorff space is closed. -/
theorem FeasibleSetAssumptions.isClosed [T2Space M] {X : Set M} {D : ℝ}
    (hX : FeasibleSetAssumptions X D) : IsClosed X :=
  hX.compact.isClosed

end FeasibleSetAssumptions

section NetworkAssumptions

/-- Standing **network connectivity assumptions** on the $n \times n$ communication matrix $W$:
symmetry, double stochasticity, and strict spectral gap $\sigma_2(W) < 1$. -/
structure NetworkAssumptions {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- The communication matrix $W$ is symmetric. -/
  symm : W.IsSymm
  /-- The communication matrix $W$ is doubly stochastic. -/
  doublyStochastic : W ∈ doublyStochastic ℝ (Fin n)
  /-- The second-largest singular value $\sigma_2(W)$ is strictly less than $1$. -/
  secondSingularValue_lt_one : (Matrix.toEuclideanLin W).singularValues 1 < 1

/-- The **second-largest singular value** $\sigma_2(W)$ of an $n \times n$ real matrix $W$,
indexed at `1` in $0$-based singular-value indexing. -/
noncomputable def NetworkAssumptions.sigmaTwo {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Matrix.toEuclideanLin W).singularValues 1

/-- Definitional unfolding identity for `NetworkAssumptions.sigmaTwo`. -/
theorem NetworkAssumptions.sigmaTwo_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    NetworkAssumptions.sigmaTwo W = (Matrix.toEuclideanLin W).singularValues 1 := by
  rw [NetworkAssumptions.sigmaTwo]

/-- The second-largest singular value $\sigma_2(W)$ is nonnegative. -/
theorem NetworkAssumptions.sigmaTwo_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ NetworkAssumptions.sigmaTwo W := by
  rw [NetworkAssumptions.sigmaTwo_def]
  exact LinearMap.singularValues_nonneg _ 1

/-- Under `NetworkAssumptions W`, $\sigma_2(W) < 1$. -/
theorem NetworkAssumptions.sigmaTwo_lt_one {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : NetworkAssumptions W) : NetworkAssumptions.sigmaTwo W < 1 := by
  rw [NetworkAssumptions.sigmaTwo_def]
  exact hW.secondSingularValue_lt_one

/-- Every entry of a matrix satisfying `NetworkAssumptions` is nonnegative. -/
theorem NetworkAssumptions.row_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : NetworkAssumptions W) (i j : Fin n) : 0 ≤ W i j :=
  nonneg_of_mem_doublyStochastic hW.doublyStochastic

/-- Every row of a matrix satisfying `NetworkAssumptions` sums to $1$. -/
theorem NetworkAssumptions.row_sum_eq_one {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : NetworkAssumptions W) (i : Fin n) : ∑ j : Fin n, W i j = 1 :=
  sum_row_of_mem_doublyStochastic hW.doublyStochastic i

/-- Every column of a matrix satisfying `NetworkAssumptions` sums to $1$. -/
theorem NetworkAssumptions.col_sum_eq_one {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : NetworkAssumptions W) (j : Fin n) : ∑ i : Fin n, W i j = 1 :=
  sum_col_of_mem_doublyStochastic hW.doublyStochastic j

end NetworkAssumptions

section LocalLossAssumptions

variable {M : Type*} [PseudoMetricSpace M]

/-- The **$r$-thickening** $\mathcal{X}_r := \{x \in M \mid d(x, \mathcal{X}) \le r\}$ of a
set $\mathcal{X} \subseteq M$. -/
noncomputable def thickeningSet (X : Set M) (r : ℝ) : Set M :=
  {x : M | Metric.infDist x X ≤ r}

/-- Definitional unfolding identity for `thickeningSet`. -/
theorem thickeningSet_def (X : Set M) (r : ℝ) :
    thickeningSet X r = {x : M | Metric.infDist x X ≤ r} := by
  rw [thickeningSet]

/-- Membership characterization for `thickeningSet`. -/
@[simp]
theorem mem_thickeningSet_iff {X : Set M} {r : ℝ} {x : M} :
    x ∈ thickeningSet X r ↔ Metric.infDist x X ≤ r := by
  rw [thickeningSet_def]
  rfl

/-- Any set $X$ is contained in its $r$-thickening `thickeningSet X r` whenever $0 \le r$. -/
theorem subset_thickeningSet {X : Set M} {r : ℝ} (hr : 0 ≤ r) : X ⊆ thickeningSet X r := by
  intro x hx
  rw [mem_thickeningSet_iff, Metric.infDist_zero_of_mem hx]
  exact hr

/-- Standing **local loss Lipschitz assumptions**: there exists $r > 0$ such that every local loss
$f_{i,t}$ ($i \in \mathrm{Fin}\, n$, $t \in [T]$) is $L$-Lipschitz on the $r$-thickening
$\mathcal{X}_r$ with $L \ge 0$. -/
structure LocalLossAssumptions {n : ℕ} (X : Set M) (f : Fin n → ℕ → M → ℝ) (T : ℕ)
    (r L : ℝ) : Prop where
  /-- The thickening radius $r$ is strictly positive. -/
  radius_pos : 0 < r
  /-- The Lipschitz constant $L$ is nonnegative. -/
  lipschitz_nonneg : 0 ≤ L
  /-- Each local loss $f_{i,t}$ is $L$-Lipschitz on `thickeningSet X r` for $t \in [T]$. -/
  lipschitzOn : ∀ i : Fin n, ∀ t ∈ Finset.Icc 1 T,
    LipschitzOnWith (Real.toNNReal L) (f i t) (thickeningSet X r)

/-- Pointwise Lipschitz bound $|f_{i,t}(x) - f_{i,t}(y)| \le L\, d(x, y)$ on `thickeningSet X r`
for $t \in [T]$. -/
theorem LocalLossAssumptions.dist_sub_abs_le {n : ℕ} {X : Set M} {f : Fin n → ℕ → M → ℝ}
    {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L) {i : Fin n} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) {x y : M} (hx : x ∈ thickeningSet X r)
    (hy : y ∈ thickeningSet X r) : |f i t x - f i t y| ≤ L * dist x y := by
  have h := (hf.lipschitzOn i t ht).dist_le_mul x hx y hy
  rwa [Real.dist_eq, Real.coe_toNNReal L hf.lipschitz_nonneg] at h

/-- Each collective global loss `globalLoss f t` ($t \in [T]$) is $L$-Lipschitz on
`thickeningSet X r`. -/
theorem LocalLossAssumptions.globalLoss_lipschitzOn {n : ℕ} {X : Set M}
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    LipschitzOnWith (Real.toNNReal L) (globalLoss f t) (thickeningSet X r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal L hf.lipschitz_nonneg, Real.dist_eq, globalLoss_def, globalLoss_def,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mul_nonneg hf.lipschitz_nonneg dist_nonneg]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, (f i t x - f i t y)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |f i t x - f i t y| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (L * dist x y) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ ↦ hf.dist_sub_abs_le ht hx hy)
            (inv_nonneg.mpr hn_pos.le)
      _ = L * dist x y := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Pointwise Lipschitz bound $|f_t(x) - f_t(y)| \le L\, d(x, y)$ on `thickeningSet X r` for
$t \in [T]$. -/
theorem LocalLossAssumptions.globalLoss_sub_abs_le {n : ℕ} {X : Set M}
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ} (hf : LocalLossAssumptions X f T r L)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) {x y : M} (hx : x ∈ thickeningSet X r)
    (hy : y ∈ thickeningSet X r) : |globalLoss f t x - globalLoss f t y| ≤ L * dist x y := by
  have h := (hf.globalLoss_lipschitzOn ht).dist_le_mul x hx y hy
  rwa [Real.dist_eq, Real.coe_toNNReal L hf.lipschitz_nonneg] at h

/-- Under `FeasibleSetAssumptions` and `LocalLossAssumptions`, there exists a best fixed decision
$x^\ast \in \mathcal{X}$ minimizing $\sum_{t=1}^T f_t(x)$ over $\mathcal{X}$. -/
theorem exists_isBestFixedDecision {n : ℕ} {X : Set M} {D : ℝ}
    (hX : FeasibleSetAssumptions X D) {f : Fin n → ℕ → M → ℝ} {T : ℕ} {r L : ℝ}
    (hf : LocalLossAssumptions X f T r L) :
    ∃ xStar : M, IsBestFixedDecision X f T xStar := by
  have hsub : X ⊆ thickeningSet X r := subset_thickeningSet hf.radius_pos.le
  have hcont_t : ∀ t ∈ Finset.Icc 1 T, ContinuousOn (globalLoss f t) X := fun t ht ↦
    (hf.globalLoss_lipschitzOn ht).continuousOn.mono hsub
  have hcont : ContinuousOn (fun x ↦ ∑ t ∈ Finset.Icc 1 T, globalLoss f t x) X :=
    continuousOn_finsetSum _ hcont_t
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := hX.compact.exists_isMinOn hX.nonempty hcont
  exact ⟨xStar, isBestFixedDecision_iff.mpr ⟨hxStar_mem, fun z hz ↦ hxStar_min hz⟩⟩

end LocalLossAssumptions

/-! ### 3. Metric Projection onto the Feasible Set -/

section MetricProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The **metric projection** $P_{\mathcal{X}}(z) := \arg\min_{x \in \mathcal{X}} d(x, z)$ onto
a nonempty compact geodesically convex feasible set $\mathcal{X}$ of a Hadamard manifold. -/
noncomputable def metricProj (hM : RiemannianGeometry.IsHadamardManifold I M) {X : Set M} {D : ℝ}
    (hX : FeasibleSetAssumptions X D) (z : M) : M :=
  @Metric.catZeroProj M _ hM.toIsCATZeroSpace X hX.nonempty hX.compact.isComplete
    hX.geodesicallyConvex z

/-- Definitional unfolding identity for `metricProj`. -/
theorem metricProj_def (hM : RiemannianGeometry.IsHadamardManifold I M) {X : Set M} {D : ℝ}
    (hX : FeasibleSetAssumptions X D) (z : M) :
    metricProj hM hX z =
      @Metric.catZeroProj M _ hM.toIsCATZeroSpace X hX.nonempty hX.compact.isComplete
        hX.geodesicallyConvex z := by
  rw [metricProj]

/-- The metric projection `metricProj hM hX z` belongs to the feasible set $\mathcal{X}$. -/
theorem metricProj_mem (hM : RiemannianGeometry.IsHadamardManifold I M) {X : Set M} {D : ℝ}
    (hX : FeasibleSetAssumptions X D) (z : M) : metricProj hM hX z ∈ X := by
  rw [metricProj_def]
  let _ := hM.toIsCATZeroSpace
  exact Metric.catZeroProj_mem hX.nonempty hX.compact.isComplete hX.geodesicallyConvex z

/-- The metric projection onto $\mathcal{X}$ fixes every point of $\mathcal{X}$. -/
@[simp]
theorem metricProj_eq_self (hM : RiemannianGeometry.IsHadamardManifold I M) {X : Set M} {D : ℝ}
    (hX : FeasibleSetAssumptions X D) {z : M} (hz : z ∈ X) : metricProj hM hX z = z := by
  rw [metricProj_def]
  let _ := hM.toIsCATZeroSpace
  exact Metric.catZeroProj_eq_self hX.nonempty hX.compact.isComplete hX.geodesicallyConvex hz

/-- Nearest-point optimality of `metricProj hM hX z` among all points of $\mathcal{X}$. -/
theorem dist_metricProj_le (hM : RiemannianGeometry.IsHadamardManifold I M) {X : Set M} {D : ℝ}
    (hX : FeasibleSetAssumptions X D) (z : M) {c : M} (hc : c ∈ X) :
    dist z (metricProj hM hX z) ≤ dist z c := by
  rw [metricProj_def]
  let _ := hM.toIsCATZeroSpace
  exact Metric.dist_catZeroProj_le hX.nonempty hX.compact.isComplete hX.geodesicallyConvex z hc

/-- The metric projection onto a feasible set of a Hadamard manifold is $1$-Lipschitz. -/
theorem lipschitzWith_one_metricProj (hM : RiemannianGeometry.IsHadamardManifold I M)
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D) :
    LipschitzWith 1 (metricProj hM hX) := by
  have hfun : metricProj hM hX =
      @Metric.catZeroProj M _ hM.toIsCATZeroSpace X hX.nonempty hX.compact.isComplete
        hX.geodesicallyConvex := funext fun z ↦ metricProj_def hM hX z
  rw [hfun]
  let _ := hM.toIsCATZeroSpace
  exact Metric.lipschitzWith_one_catZeroProj hX.nonempty hX.compact.isComplete
    hX.geodesicallyConvex

/-- Non-expansiveness of `metricProj`: $d(P_{\mathcal{X}}(z), P_{\mathcal{X}}(w)) \le d(z, w)$. -/
theorem dist_metricProj_metricProj_le (hM : RiemannianGeometry.IsHadamardManifold I M)
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D) (z w : M) :
    dist (metricProj hM hX z) (metricProj hM hX w) ≤ dist z w := by
  simpa only [NNReal.coe_one, one_mul] using
    (lipschitzWith_one_metricProj hM hX).dist_le_mul z w

/-- Non-expansiveness of `metricProj` relative to a feasible point $p \in \mathcal{X}$:
$d(P_{\mathcal{X}}(z), p) \le d(z, p)$. -/
theorem dist_metricProj_le_dist (hM : RiemannianGeometry.IsHadamardManifold I M) {X : Set M}
    {D : ℝ} (hX : FeasibleSetAssumptions X D) {p : M} (hp : p ∈ X) (z : M) :
    dist (metricProj hM hX z) p ≤ dist z p := by
  calc dist (metricProj hM hX z) p
      = dist (metricProj hM hX z) (metricProj hM hX p) := by rw [metricProj_eq_self hM hX hp]
    _ ≤ dist z p := dist_metricProj_metricProj_le hM hX z p

end MetricProjection

/-! ### 4. Distributed Riemannian Online Gradient Descent (D-ROGD) and Iterate Invariants -/

section DROGD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Execution predicate for **Distributed Riemannian Online Gradient Descent (D-ROGD)** over
horizon $T$ with step sizes $\eta_t$, initial point $x_1 \in \mathcal{X}$, local primal iterates
$x_{i,t}$, projected local updates $y_{i,t+1}$, and horospherical (when $\mu = 0$) or
$\mu$-strongly horospherical (when $\mu \ne 0$) subgradients $g_{i,t}$. -/
structure IsDROGDRun (hM : RiemannianGeometry.IsHadamardManifold I M) {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} (hX : FeasibleSetAssumptions X D) (W : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℕ → M → ℝ) (T : ℕ) (μ : ℝ) (η : ℕ → ℝ) (x₁ : M)
    (x y : Fin n → ℕ → M) (g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)) : Prop where
  /-- The common initial point belongs to the feasible set $\mathcal{X}$. -/
  init_mem : x₁ ∈ X
  /-- All agents are initialized at $x_{i,1} = x_1$. -/
  init_eq : ∀ i : Fin n, x i 1 = x₁
  /-- Each agent observes an h-subgradient ($\mu = 0$) or $\mu$-strongly h-subgradient
  ($\mu \ne 0$) at $x_{i,t}$ for every round $t \in [T]$. -/
  subgrad_mem : ∀ (i : Fin n), ∀ t ∈ Finset.Icc 1 T,
    g i t ∈ @ite _ (μ = 0) (Classical.propDecidable _)
      (Optimization.horosphericalSubdifferential I (f i t) (x i t))
      (Optimization.strongHorosphericalSubdifferential I μ (f i t) (x i t))
  /-- Projected Riemannian subgradient step
  $y_{i,t+1} = P_{\mathcal{X}}(\mathrm{Exp}_{x_{i,t}}(-\eta_t g_{i,t}))$ for $t \in [T]$. -/
  proj_step : ∀ (i : Fin n), ∀ t ∈ Finset.Icc 1 T,
    y i (t + 1) = metricProj hM hX (TauCeti.Manifold.riemannianExp I M (x i t) (-η t • g i t))
  /-- Implicit weighted Fréchet-mean consensus step
  $x_{i,t+1} = \mathrm{mean}_{W_i}(\{y_{j,t+1}\}_{j})$ for $t \in [T]$. -/
  consensus_step : ∀ (i : Fin n), ∀ t ∈ Finset.Icc 1 T,
    x i (t + 1) = Optimization.weightedFrechetMean (fun j ↦ W i j) (fun j ↦ y j (t + 1))

/-- Every projected iterate $y_{i, t + 1}$ ($t \in [T]$) in a D-ROGD run belongs to
$\mathcal{X}$. -/
theorem IsDROGDRun.y_mem {hM : RiemannianGeometry.IsHadamardManifold I M} {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} {hX : FeasibleSetAssumptions X D} {W : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {μ : ℝ} {η : ℕ → ℝ} {x₁ : M}
    {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) {i : Fin n} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) : y i (t + 1) ∈ X := by
  rw [hrun.proj_step i t ht]
  exact metricProj_mem hM hX _

/-- Minimizing the consensus weighted Fréchet energy over all of $M$ or over the feasible set
$\mathcal{X}$ is equivalent at every D-ROGD consensus step. -/
theorem isWeightedFrechetMean_consensus_iff_on_feasible
    {hM : RiemannianGeometry.IsHadamardManifold I M} {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} {hX : FeasibleSetAssumptions X D} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : NetworkAssumptions W) {f : Fin n → ℕ → M → ℝ} {T : ℕ} {μ : ℝ} {η : ℕ → ℝ}
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) {i : Fin n} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) (p : M) :
    Optimization.IsWeightedFrechetMean (fun j ↦ W i j) (fun j ↦ y j (t + 1)) p ↔
      p ∈ X ∧
        ∀ z ∈ X,
          Optimization.weightedFrechetEnergy (fun j ↦ W i j) (fun j ↦ y j (t + 1)) p ≤
            Optimization.weightedFrechetEnergy (fun j ↦ W i j) (fun j ↦ y j (t + 1)) z := by
  have hw_nonneg : ∀ j, 0 ≤ W i j := hW.row_nonneg i
  have hw_sum : ∑ j, W i j = 1 := hW.row_sum_eq_one i
  have hy_mem : ∀ j, y j (t + 1) ∈ X := fun j ↦ hrun.y_mem ht
  constructor
  · intro hp
    have hp_eq : p = Optimization.weightedFrechetMean (fun j ↦ W i j) (fun j ↦ y j (t + 1)) :=
      Optimization.eq_weightedFrechetMean_of_isWeightedFrechetMean hM hw_nonneg hw_sum hp
    have hp_mem : p ∈ X := by
      rw [hp_eq]
      exact Optimization.weightedFrechetMean_mem_of_isGeodesicallyConvex hM hw_nonneg hw_sum
        hX.isClosed hX.geodesicallyConvex hy_mem
    exact ⟨hp_mem, fun z _ ↦ Optimization.isWeightedFrechetMean_iff.mp hp z⟩
  · rintro ⟨_, hp_min⟩
    set m := Optimization.weightedFrechetMean (fun j ↦ W i j) (fun j ↦ y j (t + 1))
    have hm_mean : Optimization.IsWeightedFrechetMean (fun j ↦ W i j) (fun j ↦ y j (t + 1)) m :=
      Optimization.isWeightedFrechetMean_weightedFrechetMean hM hw_nonneg hw_sum _
    have hm_mem : m ∈ X := Optimization.weightedFrechetMean_mem_of_isGeodesicallyConvex hM
      hw_nonneg hw_sum hX.isClosed hX.geodesicallyConvex hy_mem
    have hle := hp_min m hm_mem
    have hsturm := Optimization.weightedFrechetEnergy_ge_add_dist_sq hM hw_nonneg hw_sum hm_mean p
    have hdist0 : dist m p = 0 := by
      nlinarith [sq_nonneg (dist m p), dist_nonneg (x := m) (y := p)]
    rwa [← dist_eq_zero.mp hdist0]

/-- In a D-ROGD run, $x_{i, t + 1}$ is the unique minimizer of the weighted Fréchet energy over
both $M$ and $\mathcal{X}$. -/
theorem IsDROGDRun.isWeightedFrechetMean_consensus
    {hM : RiemannianGeometry.IsHadamardManifold I M} {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} {hX : FeasibleSetAssumptions X D} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : NetworkAssumptions W) {f : Fin n → ℕ → M → ℝ} {T : ℕ} {μ : ℝ} {η : ℕ → ℝ}
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) {i : Fin n} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) :
    Optimization.IsWeightedFrechetMean (fun j ↦ W i j) (fun j ↦ y j (t + 1)) (x i (t + 1)) := by
  rw [hrun.consensus_step i t ht]
  exact Optimization.isWeightedFrechetMean_weightedFrechetMean hM (hW.row_nonneg i)
    (hW.row_sum_eq_one i) _

/-- A point $p \in M$ minimizes the consensus weighted Fréchet energy over $\mathcal{X}$ if and
only if $p = x_{i, t + 1}$. -/
theorem IsDROGDRun.eq_consensus_iff_isMinOn_feasible
    {hM : RiemannianGeometry.IsHadamardManifold I M} {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} {hX : FeasibleSetAssumptions X D} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : NetworkAssumptions W) {f : Fin n → ℕ → M → ℝ} {T : ℕ} {μ : ℝ} {η : ℕ → ℝ}
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) {i : Fin n} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) (p : M) :
    p = x i (t + 1) ↔
      p ∈ X ∧
        ∀ z ∈ X,
          Optimization.weightedFrechetEnergy (fun j ↦ W i j) (fun j ↦ y j (t + 1)) p ≤
            Optimization.weightedFrechetEnergy (fun j ↦ W i j) (fun j ↦ y j (t + 1)) z := by
  rw [← isWeightedFrechetMean_consensus_iff_on_feasible hW hrun ht p]
  constructor
  · rintro rfl
    exact hrun.isWeightedFrechetMean_consensus hW ht
  · intro hp
    rw [hrun.consensus_step i t ht]
    exact Optimization.eq_weightedFrechetMean_of_isWeightedFrechetMean hM (hW.row_nonneg i)
      (hW.row_sum_eq_one i) hp

/-- In a D-ROGD run, every iterate $x_{i,t}$ for $t \in [T + 1]$ belongs to $\mathcal{X}$. -/
theorem IsDROGDRun.x_mem {hM : RiemannianGeometry.IsHadamardManifold I M} {n : ℕ} [NeZero n]
    {X : Set M} {D : ℝ} {hX : FeasibleSetAssumptions X D} {W : Matrix (Fin n) (Fin n) ℝ}
    {f : Fin n → ℕ → M → ℝ} {T : ℕ} {μ : ℝ} {η : ℕ → ℝ} {x₁ : M}
    {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) (hW : NetworkAssumptions W) {i : Fin n}
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T + 1)) : x i t ∈ X := by
  rw [Finset.mem_Icc] at ht
  rcases eq_or_lt_of_le ht.1 with rfl | h1_lt
  · rw [hrun.init_eq i]
    exact hrun.init_mem
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hk : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hrun.consensus_step i k hk]
    exact Optimization.weightedFrechetMean_mem_of_isGeodesicallyConvex hM (hW.row_nonneg i)
      (hW.row_sum_eq_one i) hX.isClosed hX.geodesicallyConvex (fun j ↦ hrun.y_mem hk)

/-- When $\mu = 0$, every observed vector $g_{i,t}$ ($t \in [T]$) is a horospherical
subgradient of $f_{i,t}$ at $x_{i,t}$. -/
theorem IsDROGDRun.subgrad_mem_of_eq_zero {hM : RiemannianGeometry.IsHadamardManifold I M}
    {n : ℕ} [NeZero n] {X : Set M} {D : ℝ} {hX : FeasibleSetAssumptions X D}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → ℕ → M → ℝ} {T : ℕ} {μ : ℝ} {η : ℕ → ℝ}
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) (hμ : μ = 0) {i : Fin n} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) :
    g i t ∈ Optimization.horosphericalSubdifferential I (f i t) (x i t) := by
  have hg := hrun.subgrad_mem i t ht
  rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hμ h)] at hg

/-- When $\mu > 0$, every observed vector $g_{i,t}$ ($t \in [T]$) is a $\mu$-strongly
horospherical subgradient of $f_{i,t}$ at $x_{i,t}$. -/
theorem IsDROGDRun.subgrad_mem_of_pos {hM : RiemannianGeometry.IsHadamardManifold I M}
    {n : ℕ} [NeZero n] {X : Set M} {D : ℝ} {hX : FeasibleSetAssumptions X D}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → ℕ → M → ℝ} {T : ℕ} {μ : ℝ} {η : ℕ → ℝ}
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) (hμ : 0 < μ) {i : Fin n} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) :
    g i t ∈ Optimization.strongHorosphericalSubdifferential I μ (f i t) (x i t) := by
  have hg := hrun.subgrad_mem i t ht
  rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hμ.ne')] at hg

/-- Whenever $0 \le \mu$, every observed vector $g_{i,t}$ ($t \in [T]$) is a horospherical
subgradient of $f_{i,t}$ at $x_{i,t}$. -/
theorem IsDROGDRun.subgrad_mem_horospherical {hM : RiemannianGeometry.IsHadamardManifold I M}
    {n : ℕ} [NeZero n] {X : Set M} {D : ℝ} {hX : FeasibleSetAssumptions X D}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → ℕ → M → ℝ} {T : ℕ} {μ : ℝ} {η : ℕ → ℝ}
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) (hμ : 0 ≤ μ) {i : Fin n} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) :
    g i t ∈ Optimization.horosphericalSubdifferential I (f i t) (x i t) := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · exact hrun.subgrad_mem_of_eq_zero rfl ht
  · exact Optimization.strongHorosphericalSubdifferential_subset_horosphericalSubdifferential hM
      hμ_pos (f i t) (x i t) (hrun.subgrad_mem_of_pos hμ_pos ht)

/-- Under `NetworkAssumptions` and `LocalLossAssumptions`, every observed subgradient $g_{i,t}$
($t \in [T]$) has norm at most $L$ whenever $0 \le \mu$. -/
theorem IsDROGDRun.norm_subgrad_le {hM : RiemannianGeometry.IsHadamardManifold I M} {n : ℕ}
    [NeZero n] {X : Set M} {D : ℝ} {hX : FeasibleSetAssumptions X D}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → ℕ → M → ℝ} {T : ℕ} {μ : ℝ} {η : ℕ → ℝ}
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) (hW : NetworkAssumptions W) {r L : ℝ}
    (hf : LocalLossAssumptions X f T r L) (hμ : 0 ≤ μ) {i : Fin n} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) : ‖g i t‖ ≤ L := by
  have hx_mem : x i t ∈ X :=
    hrun.x_mem hW (Finset.Icc_subset_Icc_right (Nat.le_succ T) ht)
  exact Optimization.norm_le_of_mem_horosphericalSubdifferential_of_lipschitzOn hM hf.radius_pos
    hf.lipschitz_nonneg (hf.lipschitzOn i t ht) hx_mem (hrun.subgrad_mem_horospherical hμ ht)

/-- For any $t \in [T]$ with $\eta_t \ge 0$ and $\mu \ge 0$, the local projected gradient step
satisfies $d(x_{i,t}, y_{i,t+1}) \le L \eta_t$. -/
theorem IsDROGDRun.dist_step_le {hM : RiemannianGeometry.IsHadamardManifold I M} {n : ℕ}
    [NeZero n] {X : Set M} {D : ℝ} {hX : FeasibleSetAssumptions X D}
    {W : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → ℕ → M → ℝ} {T : ℕ} {μ : ℝ} {η : ℕ → ℝ}
    {x₁ : M} {x y : Fin n → ℕ → M} {g : ∀ (i : Fin n) (t : ℕ), TangentSpace I (x i t)}
    (hrun : IsDROGDRun hM hX W f T μ η x₁ x y g) (hW : NetworkAssumptions W) {r L : ℝ}
    (hf : LocalLossAssumptions X f T r L) (hμ : 0 ≤ μ) {i : Fin n} {t : ℕ}
    (hη : 0 ≤ η t) (ht : t ∈ Finset.Icc 1 T) : dist (x i t) (y i (t + 1)) ≤ L * η t := by
  have hx_mem : x i t ∈ X :=
    hrun.x_mem hW (Finset.Icc_subset_Icc_right (Nat.le_succ T) ht)
  rw [hrun.proj_step i t ht, dist_comm]
  set z := TauCeti.Manifold.riemannianExp I M (x i t) (-η t • g i t)
  calc dist (metricProj hM hX z) (x i t)
      ≤ dist z (x i t) := dist_metricProj_le_dist hM hX hx_mem z
    _ = dist (x i t) z := dist_comm _ _
    _ = ‖PaperLib.Manifold.minGeodesicLog I (x i t) z‖ :=
        (PaperLib.Manifold.norm_minGeodesicLog (hM.hasUniqueMinGeodesic (x i t) z)).symm
    _ = ‖-η t • g i t‖ := by rw [hM.minGeodesicLog_riemannianExp (x i t) (-η t • g i t)]
    _ = η t * ‖g i t‖ := by
        rw [norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr hη), neg_neg]
    _ ≤ η t * L := mul_le_mul_of_nonneg_left (hrun.norm_subgrad_le hW hf hμ ht) hη
    _ = L * η t := mul_comm _ _

end DROGD

end Papers.arxiv_2609_13646

end
