module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Abbas, A. Azzouz, "Rectifiability of the
   straight visible boundary and the limits of segment-based Hardy criteria", arXiv:2609.22407,
   https://arxiv.org/abs/2609.22407. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22407.Basic

/-!
# Straight Visibility and Critical Content on Lipschitz Epigraphs

Under standard Lean axioms, this module formalizes the Lipschitz graph epigraph sharpness result
from Section 4.1 of Abbas and Azzouz (`arXiv:2609.22407`), proving under standard
Lean axioms that every global $L$-Lipschitz epigraph in $\mathbb{R}^{k+1}$ attains the critical
Hausdorff-content exponent $\lambda = k = n - 1$:

1. **Coordinate splitting and Lipschitz epigraphs (`horizProj`, `vertCoord`, `epigraphPoint`,
   `lipschitzEpigraph`, `lipschitzEpigraphCap`)**:
   splitting $\mathbb{R}^{k+1} \simeq \mathbb{R}^k \times \mathbb{R}$, open epigraph
   $\Omega_\varphi := \{y \in \mathbb{R}^{k+1} : \varphi(y') < y_k\}$, openness
   (`isOpen_lipschitzEpigraph`), graph frontier (`frontier_lipschitzEpigraph`), graph-cap
   characterizations (`lipschitzEpigraphCap_eq_image`, `horizProj_image_lipschitzEpigraphCap`), and
   proper domain structure (`isDomain_lipschitzEpigraph`).
2. **Frontier distance comparability (`lipschitzEpigraph_frontierDist_bounds`)**:
   for every $x \in \Omega_\varphi$ with vertical height $r := x_k - \varphi(x') > 0$,
   $\frac{r}{1 + L} \le d_{\Omega_\varphi}(x) \le r$.
3. **Straight visibility and $(n - 1)$-content lower bound
   (`lipschitzEpigraph_straightVisible_and_content`,
   `lipschitzEpigraph_straightVisibilityContentCondition`)**:
   with $\alpha := \frac{1}{4(1 + L)}$, the boundary cap
   $E_x := \{\xi \in \partial\Omega_\varphi : \mathrm{dist}(\xi', x') \le \alpha r\}$ satisfies
   $E_x \subseteq \partial^{\mathrm{str}}_{x, \alpha}\Omega_\varphi \cap
   B(x, 3(1 + L) d_{\Omega_\varphi}(x))$ and
   $\mathcal{H}^k_{\infty,\mathrm{ball}}(E_x) \ge (4(1 + L))^{-k} d_{\Omega_\varphi}(x)^k$, so
   $\Omega_\varphi$ satisfies `StraightVisibilityContentCondition` globally at $\lambda = k$.

## Main declarations

* `Papers.arxiv_2609_22407.horizProj`, `Papers.arxiv_2609_22407.vertCoord`,
  `Papers.arxiv_2609_22407.epigraphPoint`, `Papers.arxiv_2609_22407.lipschitzEpigraph`,
  `Papers.arxiv_2609_22407.lipschitzEpigraphCap`, and their `_def` / `@[simp]` API lemmas.
* `Papers.arxiv_2609_22407.isOpen_lipschitzEpigraph`,
  `Papers.arxiv_2609_22407.frontier_lipschitzEpigraph`,
  `Papers.arxiv_2609_22407.lipschitzEpigraphCap_eq_image`,
  `Papers.arxiv_2609_22407.horizProj_image_lipschitzEpigraphCap`,
  `Papers.arxiv_2609_22407.isDomain_lipschitzEpigraph`.
* `Papers.arxiv_2609_22407.lipschitzEpigraph_frontierDist_bounds`,
  `Papers.arxiv_2609_22407.lipschitzEpigraph_straightVisible_and_content`,
  `Papers.arxiv_2609_22407.lipschitzEpigraph_straightVisibilityContentCondition`.

## Source correspondence

* `Rectifiability_straight_visible_boundary.tex`:
  `\label{sec:sharp}`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_22407

/-! ### 1. Horizontal-Vertical Coordinate Splitting and Epigraphs -/

section CoordinatesAndEpigraph

/-- Horizontal projection $\mathbb{R}^{k+1} \to \mathbb{R}^k$ forgetting the last coordinate. -/
def horizProj {k : ℕ} (y : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ y i.castSucc)

/-- Definitional unfolding of `horizProj`. -/
theorem horizProj_def {k : ℕ} (y : EuclideanSpace ℝ (Fin (k + 1))) :
    horizProj y = WithLp.toLp 2 (fun i : Fin k ↦ y i.castSucc) := by unfold horizProj; rfl

/-- Coordinatewise evaluation of `horizProj`. -/
theorem horizProj_apply {k : ℕ} (y : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin k) :
    horizProj y i = y i.castSucc := by unfold horizProj; rfl

/-- Final vertical coordinate $\mathbb{R}^{k+1} \to \mathbb{R}$. -/
def vertCoord {k : ℕ} (y : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  y (Fin.last k)

/-- Definitional unfolding of `vertCoord`. -/
theorem vertCoord_def {k : ℕ} (y : EuclideanSpace ℝ (Fin (k + 1))) :
    vertCoord y = y (Fin.last k) := by unfold vertCoord; rfl

/-- Embedding $\mathbb{R}^k \times \mathbb{R} \to \mathbb{R}^{k+1}$ appending the vertical
coordinate. -/
def epigraphPoint {k : ℕ} (y' : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc y' t)

/-- Definitional unfolding of `epigraphPoint`. -/
theorem epigraphPoint_def {k : ℕ} (y' : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    epigraphPoint y' t = WithLp.toLp 2 (Fin.snoc y' t) := by unfold epigraphPoint; rfl

/-- The open epigraph $\Omega_\varphi := \{(y', y_k) \in \mathbb{R}^{k+1} : y_k > \varphi(y')\}$ of
a map $\varphi : \mathbb{R}^k \to \mathbb{R}$. -/
def lipschitzEpigraph {k : ℕ} (φ : EuclideanSpace ℝ (Fin k) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {y | φ (horizProj y) < vertCoord y}

/-- Definitional unfolding of `lipschitzEpigraph`. -/
theorem lipschitzEpigraph_def {k : ℕ} (φ : EuclideanSpace ℝ (Fin k) → ℝ) :
    lipschitzEpigraph φ = {y | φ (horizProj y) < vertCoord y} := by unfold lipschitzEpigraph; rfl

/-- Membership characterization for `lipschitzEpigraph`. -/
@[simp]
theorem mem_lipschitzEpigraph_iff {k : ℕ} {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    {y : EuclideanSpace ℝ (Fin (k + 1))} :
    y ∈ lipschitzEpigraph φ ↔ φ (horizProj y) < vertCoord y := by unfold lipschitzEpigraph; rfl

/-- The boundary cap
$E_x := \{\xi \in \partial\Omega_\varphi : \mathrm{dist}(\xi', x') \le \eta r\}$ around
$x \in \Omega_\varphi$. -/
def lipschitzEpigraphCap {k : ℕ} (φ : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) (η r : ℝ) :
    Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {ξ ∈ frontier (lipschitzEpigraph φ) | dist (horizProj ξ) (horizProj x) ≤ η * r}

/-- Definitional unfolding of `lipschitzEpigraphCap`. -/
theorem lipschitzEpigraphCap_def {k : ℕ} (φ : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) (η r : ℝ) :
    lipschitzEpigraphCap φ x η r =
      {ξ ∈ frontier (lipschitzEpigraph φ) | dist (horizProj ξ) (horizProj x) ≤ η * r} := by
  unfold lipschitzEpigraphCap; rfl

/-- Membership characterization for `lipschitzEpigraphCap`. -/
@[simp]
theorem mem_lipschitzEpigraphCap_iff {k : ℕ} {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin (k + 1))} {η r : ℝ} :
    ξ ∈ lipschitzEpigraphCap φ x η r ↔
      ξ ∈ frontier (lipschitzEpigraph φ) ∧ dist (horizProj ξ) (horizProj x) ≤ η * r := by
  unfold lipschitzEpigraphCap; rfl

/-- Horizontal projection of `epigraphPoint y' t` recovers `y'`. -/
@[simp]
theorem horizProj_epigraphPoint {k : ℕ} (y' : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    horizProj (epigraphPoint y' t) = y' := by ext i; simp [horizProj, epigraphPoint]

/-- Vertical coordinate of `epigraphPoint y' t` recovers `t`. -/
@[simp]
theorem vertCoord_epigraphPoint {k : ℕ} (y' : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    vertCoord (epigraphPoint y' t) = t := by simp [vertCoord, epigraphPoint]

/-- Reassembling `(horizProj y, vertCoord y)` via `epigraphPoint` recovers `y`. -/
@[simp]
theorem epigraphPoint_horizProj_vertCoord {k : ℕ} (y : EuclideanSpace ℝ (Fin (k + 1))) :
    epigraphPoint (horizProj y) (vertCoord y) = y := by
  ext i
  exact Fin.lastCases (by simp [epigraphPoint, vertCoord])
    (fun _ ↦ by simp [epigraphPoint, horizProj]) i

private lemma horizProj_add {k : ℕ} (y z : EuclideanSpace ℝ (Fin (k + 1))) :
    horizProj (y + z) = horizProj y + horizProj z := by ext i; simp [horizProj]

private lemma horizProj_sub {k : ℕ} (y z : EuclideanSpace ℝ (Fin (k + 1))) :
    horizProj (y - z) = horizProj y - horizProj z := by ext i; simp [horizProj]

private lemma horizProj_smul {k : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    horizProj (c • y) = c • horizProj y := by ext i; simp [horizProj]

private lemma vertCoord_add {k : ℕ} (y z : EuclideanSpace ℝ (Fin (k + 1))) :
    vertCoord (y + z) = vertCoord y + vertCoord z := by unfold vertCoord; rfl

private lemma vertCoord_sub {k : ℕ} (y z : EuclideanSpace ℝ (Fin (k + 1))) :
    vertCoord (y - z) = vertCoord y - vertCoord z := by unfold vertCoord; rfl

private lemma vertCoord_smul {k : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    vertCoord (c • y) = c * vertCoord y := by unfold vertCoord; rfl

private lemma norm_sq_eq_horizProj_add_vertCoord {k : ℕ}
    (z : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖z‖ ^ 2 = ‖horizProj z‖ ^ 2 + (vertCoord z) ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs, horizProj, vertCoord, PiLp.toLp_apply]

private lemma dist_horizProj_le {k : ℕ} (y z : EuclideanSpace ℝ (Fin (k + 1))) :
    dist (horizProj y) (horizProj z) ≤ dist y z := by
  rw [dist_eq_norm, dist_eq_norm, ← horizProj_sub]
  have hsq : ‖horizProj (y - z)‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
    rw [norm_sq_eq_horizProj_add_vertCoord]; exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg (horizProj (y - z)), norm_nonneg (y - z)]

private lemma abs_vertCoord_sub_le {k : ℕ} (y z : EuclideanSpace ℝ (Fin (k + 1))) :
    |vertCoord y - vertCoord z| ≤ dist y z := by
  rw [dist_eq_norm, ← vertCoord_sub]
  have hsq : |vertCoord (y - z)| ^ 2 ≤ ‖y - z‖ ^ 2 := by
    rw [sq_abs, norm_sq_eq_horizProj_add_vertCoord]; exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [abs_nonneg (vertCoord (y - z)), norm_nonneg (y - z)]

private lemma dist_le_horizProj_add_vertCoord {k : ℕ} (y z : EuclideanSpace ℝ (Fin (k + 1))) :
    dist y z ≤ dist (horizProj y) (horizProj z) + |vertCoord y - vertCoord z| := by
  rw [dist_eq_norm, dist_eq_norm, ← horizProj_sub, ← vertCoord_sub]
  have hsq : ‖y - z‖ ^ 2 ≤ (‖horizProj (y - z)‖ + |vertCoord (y - z)|) ^ 2 := by
    rw [norm_sq_eq_horizProj_add_vertCoord, add_sq, sq_abs]
    have h2 : 0 ≤ 2 * ‖horizProj (y - z)‖ * |vertCoord (y - z)| := by positivity
    linarith
  nlinarith [norm_nonneg (y - z), norm_nonneg (horizProj (y - z)),
    abs_nonneg (vertCoord (y - z))]

private lemma lipschitzWith_horizProj (k : ℕ) : LipschitzWith 1 (horizProj (k := k)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro y z; simpa using dist_horizProj_le y z

private lemma continuous_horizProj (k : ℕ) : Continuous (horizProj (k := k)) :=
  (lipschitzWith_horizProj k).continuous

private lemma continuous_vertCoord (k : ℕ) : Continuous (vertCoord (k := k)) :=
  PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)

/-- For every $L$-Lipschitz map $\varphi : \mathbb{R}^k \to \mathbb{R}$, the epigraph
$\Omega_\varphi$ is open in $\mathbb{R}^{k+1}$. -/
theorem isOpen_lipschitzEpigraph {k : ℕ} {L : ℝ≥0} {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hφ : LipschitzWith L φ) : IsOpen (lipschitzEpigraph φ) :=
  isOpen_lt (hφ.continuous.comp (continuous_horizProj k)) (continuous_vertCoord k)

/-- For every $L$-Lipschitz map $\varphi : \mathbb{R}^k \to \mathbb{R}$, the topological frontier
of $\Omega_\varphi$ is its graph $\{\xi \in \mathbb{R}^{k+1} : \varphi(\xi') = \xi_k\}$. -/
theorem frontier_lipschitzEpigraph {k : ℕ} {L : ℝ≥0} {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hφ : LipschitzWith L φ) :
    frontier (lipschitzEpigraph φ) = {ξ | φ (horizProj ξ) = vertCoord ξ} := by
  rw [(isOpen_lipschitzEpigraph hφ).frontier_eq]
  ext ξ
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_lipschitzEpigraph_iff, not_lt]
  constructor
  · rintro ⟨hclos, hle⟩
    refine le_antisymm ?_ hle
    by_contra! hlt
    let U : Set (EuclideanSpace ℝ (Fin (k + 1))) := {z | vertCoord z < φ (horizProj z)}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_vertCoord k) (hφ.continuous.comp (continuous_horizProj k))
    have hU_disj : Disjoint U (lipschitzEpigraph φ) := Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      change vertCoord z < φ (horizProj z) at hz1
      change φ (horizProj z) < vertCoord z at hz2
      linarith
    obtain ⟨z, hzU, hzΩ⟩ := mem_closure_iff_nhds.mp hclos U (hU_open.mem_nhds hlt)
    exact hU_disj.notMem_of_mem_left hzU hzΩ
  · intro heq
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, heq.symm.le⟩
    let z : EuclideanSpace ℝ (Fin (k + 1)) := epigraphPoint (horizProj ξ) (vertCoord ξ + ε / 2)
    refine ⟨z, ?_, ?_⟩
    · simp only [z, mem_lipschitzEpigraph_iff, horizProj_epigraphPoint, vertCoord_epigraphPoint]
      linarith
    · rw [dist_comm]
      calc dist z ξ
          ≤ dist (horizProj z) (horizProj ξ) + |vertCoord z - vertCoord ξ| :=
              dist_le_horizProj_add_vertCoord z ξ
        _ = 0 + |ε / 2| := by simp [z]
        _ = ε / 2 := by rw [zero_add, abs_of_pos (half_pos hε)]
        _ < ε := half_lt_self hε

/-- For any $L$-Lipschitz map $\varphi : \mathbb{R}^k \to \mathbb{R}$, the boundary cap
`lipschitzEpigraphCap φ x η r` coincides with the graph image
$\{(\xi', \varphi(\xi')) : \xi' \in \overline{B(x', \eta r)}\}$. -/
theorem lipschitzEpigraphCap_eq_image {k : ℕ} {L : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LipschitzWith L φ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) (η r : ℝ) :
    lipschitzEpigraphCap φ x η r =
      (fun ξ' ↦ epigraphPoint ξ' (φ ξ')) '' Metric.closedBall (horizProj x) (η * r) := by
  ext ξ
  rw [mem_lipschitzEpigraphCap_iff, frontier_lipschitzEpigraph hφ]
  refine ⟨fun ⟨hξ_eq, hξ_dist⟩ ↦ ⟨horizProj ξ, Metric.mem_closedBall.mpr hξ_dist, ?_⟩, ?_⟩
  · change epigraphPoint (horizProj ξ) (φ (horizProj ξ)) = ξ
    rw [hξ_eq, epigraphPoint_horizProj_vertCoord]
  · rintro ⟨ξ', hξ'_ball, rfl⟩
    exact ⟨by simp, by simpa using Metric.mem_closedBall.mp hξ'_ball⟩

/-- Horizontal projection maps the boundary cap `lipschitzEpigraphCap φ x η r` onto the closed
ball $\overline{B(x', \eta r)}$. -/
theorem horizProj_image_lipschitzEpigraphCap {k : ℕ} {L : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LipschitzWith L φ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) (η r : ℝ) :
    horizProj '' lipschitzEpigraphCap φ x η r = Metric.closedBall (horizProj x) (η * r) := by
  rw [lipschitzEpigraphCap_eq_image hφ, ← Set.image_comp]
  have hcomp : (horizProj ∘ fun ξ' : EuclideanSpace ℝ (Fin k) ↦ epigraphPoint ξ' (φ ξ')) = id := by
    ext ξ' i; simp
  rw [hcomp, Set.image_id]

private lemma vertical_segment_subset_lipschitzEpigraph {k : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} {p q : EuclideanSpace ℝ (Fin (k + 1))}
    (hhor : horizProj p = horizProj q) (hp : p ∈ lipschitzEpigraph φ)
    (hq : q ∈ lipschitzEpigraph φ) :
    segment ℝ p q ⊆ lipschitzEpigraph φ := by
  rw [segment_subset_iff]
  intro a b ha hb hab
  rw [mem_lipschitzEpigraph_iff, horizProj_add, horizProj_smul, horizProj_smul, hhor,
    ← add_smul, hab, one_smul, vertCoord_add, vertCoord_smul, vertCoord_smul]
  have hp' : φ (horizProj q) < vertCoord p := hhor ▸ mem_lipschitzEpigraph_iff.mp hp
  have hq' : φ (horizProj q) < vertCoord q := mem_lipschitzEpigraph_iff.mp hq
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hq'
  · have h1 : a * φ (horizProj q) < a * vertCoord p := mul_lt_mul_of_pos_left hp' ha_pos
    have h2 : b * φ (horizProj q) ≤ b * vertCoord q := mul_le_mul_of_nonneg_left hq'.le hb
    calc φ (horizProj q) = (a + b) * φ (horizProj q) := by rw [hab, one_mul]
      _ = a * φ (horizProj q) + b * φ (horizProj q) := add_mul a b _
      _ < a * vertCoord p + b * vertCoord q := add_lt_add_of_lt_of_le h1 h2

/-- Every $L$-Lipschitz epigraph $\Omega_\varphi \subsetneq \mathbb{R}^{k+1}$ is a proper domain. -/
theorem isDomain_lipschitzEpigraph {k : ℕ} {L : ℝ≥0} {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hφ : LipschitzWith L φ) : IsDomain (lipschitzEpigraph φ) := by
  rw [isDomain_iff]
  refine ⟨isOpen_lipschitzEpigraph hφ, ?_, ⟨epigraphPoint 0 (φ 0 + 1), by simp⟩, fun huniv ↦ ?_⟩
  · let base : EuclideanSpace ℝ (Fin (k + 1)) := epigraphPoint 0 (φ 0 + 1)
    have hbase : base ∈ lipschitzEpigraph φ := by simp [base]
    refine isPreconnected_of_forall base fun y hy ↦ ?_
    let M : ℝ := max (vertCoord base) (vertCoord y) +
      (L : ℝ) * dist (horizProj base) (horizProj y) + 1
    let p₁ : EuclideanSpace ℝ (Fin (k + 1)) := epigraphPoint (horizProj base) M
    let p₂ : EuclideanSpace ℝ (Fin (k + 1)) := epigraphPoint (horizProj y) M
    have hp₁ : p₁ ∈ lipschitzEpigraph φ := by
      rw [mem_lipschitzEpigraph_iff, horizProj_epigraphPoint, vertCoord_epigraphPoint]
      have h1 : φ (horizProj base) < vertCoord base := mem_lipschitzEpigraph_iff.mp hbase
      have h2 : vertCoord base ≤ max (vertCoord base) (vertCoord y) := le_max_left _ _
      have h3 : 0 ≤ (L : ℝ) * dist (horizProj base) (horizProj y) := by positivity
      linarith
    have hp₂ : p₂ ∈ lipschitzEpigraph φ := by
      rw [mem_lipschitzEpigraph_iff, horizProj_epigraphPoint, vertCoord_epigraphPoint]
      have h1 : φ (horizProj y) < vertCoord y := mem_lipschitzEpigraph_iff.mp hy
      have h2 : vertCoord y ≤ max (vertCoord base) (vertCoord y) := le_max_right _ _
      have h3 : 0 ≤ (L : ℝ) * dist (horizProj base) (horizProj y) := by positivity
      linarith
    have hseg1 : segment ℝ base p₁ ⊆ lipschitzEpigraph φ :=
      vertical_segment_subset_lipschitzEpigraph (by simp [p₁]) hbase hp₁
    have hseg3 : segment ℝ p₂ y ⊆ lipschitzEpigraph φ :=
      vertical_segment_subset_lipschitzEpigraph (by simp [p₂]) hp₂ hy
    have hseg2 : segment ℝ p₁ p₂ ⊆ lipschitzEpigraph φ := by
      rw [segment_subset_iff]
      intro a b ha hb hab
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      simp only [p₁, p₂, mem_lipschitzEpigraph_iff, horizProj_add, horizProj_smul,
        horizProj_epigraphPoint, vertCoord_add, vertCoord_smul, vertCoord_epigraphPoint]
      have hvert : (1 - b) * M + b * M = M := by ring
      rw [hvert]
      have hdist_w : dist ((1 - b) • horizProj base + b • horizProj y) (horizProj base) =
          b * dist (horizProj y) (horizProj base) := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : ((1 - b) • horizProj base + b • horizProj y) - horizProj base =
            b • (horizProj y - horizProj base) := by module
        rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      have hφ_le : φ ((1 - b) • horizProj base + b • horizProj y) ≤
          φ (horizProj base) + (L : ℝ) * dist (horizProj base) (horizProj y) := by
        have hlip := hφ.dist_le_mul ((1 - b) • horizProj base + b • horizProj y) (horizProj base)
        rw [Real.dist_eq, hdist_w, dist_comm (horizProj y)] at hlip
        have hb1 : b ≤ 1 := by linarith
        have hmul : (L : ℝ) * (b * dist (horizProj base) (horizProj y)) ≤
            (L : ℝ) * dist (horizProj base) (horizProj y) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg hb1) L.coe_nonneg
        linarith [le_abs_self (φ ((1 - b) • horizProj base + b • horizProj y) - φ (horizProj base))]
      have h1 : φ (horizProj base) < vertCoord base := mem_lipschitzEpigraph_iff.mp hbase
      have h2 : vertCoord base ≤ max (vertCoord base) (vertCoord y) := le_max_left _ _
      linarith
    let K := (segment ℝ base p₁ ∪ segment ℝ p₁ p₂) ∪ segment ℝ p₂ y
    have hK_sub : K ⊆ lipschitzEpigraph φ :=
      Set.union_subset (Set.union_subset hseg1 hseg2) hseg3
    have h12_pre : IsPreconnected (segment ℝ base p₁ ∪ segment ℝ p₁ p₂) :=
      (convex_segment base p₁).isPreconnected.union p₁
        (right_mem_segment ℝ base p₁) (left_mem_segment ℝ p₁ p₂)
        (convex_segment p₁ p₂).isPreconnected
    have hK_pre : IsPreconnected K :=
      h12_pre.union p₂ (Or.inr (right_mem_segment ℝ p₁ p₂)) (left_mem_segment ℝ p₂ y)
        (convex_segment p₂ y).isPreconnected
    exact ⟨K, hK_sub, Or.inl (Or.inl (left_mem_segment ℝ base p₁)),
      Or.inr (right_mem_segment ℝ p₂ y), hK_pre⟩
  · have hmem : epigraphPoint (0 : EuclideanSpace ℝ (Fin k)) (φ 0) ∈ lipschitzEpigraph φ :=
      huniv ▸ trivial
    simp only [mem_lipschitzEpigraph_iff, horizProj_epigraphPoint, vertCoord_epigraphPoint] at hmem
    exact lt_irrefl (φ 0) hmem

end CoordinatesAndEpigraph

/-! ### 2. Frontier Distance Bounds and Straight Visibility on Lipschitz Epigraphs -/

section StraightVisibility

private lemma ball_subset_lipschitzEpigraph_of_height {k : ℕ} {L : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LipschitzWith L φ)
    {z : EuclideanSpace ℝ (Fin (k + 1))} {h : ℝ}
    (hh : h ≤ (vertCoord z - φ (horizProj z)) / (1 + (L : ℝ))) :
    Metric.ball z h ⊆ lipschitzEpigraph φ := by
  intro w hw
  rw [Metric.mem_ball] at hw
  have h1L_pos : (0 : ℝ) < 1 + (L : ℝ) := by positivity
  have h1 : vertCoord z - vertCoord w ≤ dist w z := by
    rw [← neg_sub (vertCoord w) (vertCoord z)]
    exact (neg_le_abs _).trans (abs_vertCoord_sub_le w z)
  have h2 : φ (horizProj w) - φ (horizProj z) ≤ (L : ℝ) * dist w z := by
    refine (le_abs_self _).trans ?_
    rw [← Real.dist_eq]
    exact (hφ.dist_le_mul (horizProj w) (horizProj z)).trans
      (mul_le_mul_of_nonneg_left (dist_horizProj_le w z) L.coe_nonneg)
  have h3 : (1 + (L : ℝ)) * dist w z < (1 + (L : ℝ)) * h := mul_lt_mul_of_pos_left hw h1L_pos
  have h4 : (1 + (L : ℝ)) * h ≤ vertCoord z - φ (horizProj z) := by
    rw [mul_comm]; exact (le_div_iff₀ h1L_pos).mp hh
  rw [mem_lipschitzEpigraph_iff]
  linarith

/-- Two-sided comparability between vertical height $r := x_k - \varphi(x')$ and frontier distance
$d_{\Omega_\varphi}(x)$ on any $L$-Lipschitz epigraph:
$$\frac{r}{1 + L} \le d_{\Omega_\varphi}(x) \le r.$$ -/
theorem lipschitzEpigraph_frontierDist_bounds {k : ℕ} {L : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LipschitzWith L φ)
    {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ∈ lipschitzEpigraph φ) :
    let r : ℝ := vertCoord x - φ (horizProj x)
    r / (1 + (L : ℝ)) ≤ frontierDist (lipschitzEpigraph φ) x ∧
      frontierDist (lipschitzEpigraph φ) x ≤ r := by
  intro r
  have hΩ : IsDomain (lipschitzEpigraph φ) := isDomain_lipschitzEpigraph hφ
  have hr_pos : 0 < r := sub_pos.mpr (mem_lipschitzEpigraph_iff.mp hx)
  refine ⟨?_, ?_⟩
  · have hball : Metric.ball x (r / (1 + (L : ℝ))) ⊆ lipschitzEpigraph φ :=
      ball_subset_lipschitzEpigraph_of_height hφ le_rfl
    rw [frontierDist_def, Metric.infDist_frontier_eq_infDist_compl hΩ.isOpen hx]
    refine (Metric.le_infDist (nonempty_compl.mpr hΩ.ne_univ)).mpr fun q hq ↦ ?_
    by_contra! hlt
    exact hq (hball (Metric.mem_ball.mpr (dist_comm x q ▸ hlt)))
  · let ξ₀ : EuclideanSpace ℝ (Fin (k + 1)) := epigraphPoint (horizProj x) (φ (horizProj x))
    have hξ₀_fr : ξ₀ ∈ frontier (lipschitzEpigraph φ) := by
      rw [frontier_lipschitzEpigraph hφ]; simp [ξ₀]
    refine (frontierDist_le_dist_of_mem_frontier hξ₀_fr).trans ?_
    calc dist x ξ₀
        ≤ dist (horizProj x) (horizProj ξ₀) + |vertCoord x - vertCoord ξ₀| :=
            dist_le_horizProj_add_vertCoord x ξ₀
      _ = 0 + |r| := by simp [ξ₀, r]
      _ = r := by rw [zero_add, abs_of_pos hr_pos]

private lemma dist_lipschitzEpigraphCap_le {k : ℕ} {L : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LipschitzWith L φ)
    {x ξ : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ∈ lipschitzEpigraph φ)
    (hξ : ξ ∈ lipschitzEpigraphCap φ x (1 / (4 * (1 + (L : ℝ))))
      (vertCoord x - φ (horizProj x))) :
    dist x ξ ≤ 2 * (vertCoord x - φ (horizProj x)) := by
  let r : ℝ := vertCoord x - φ (horizProj x)
  let α : ℝ := 1 / (4 * (1 + (L : ℝ)))
  have hr_pos : 0 < r := sub_pos.mpr (mem_lipschitzEpigraph_iff.mp hx)
  have h1L_pos : (0 : ℝ) < 1 + (L : ℝ) := by positivity
  have h1Lα : (1 + (L : ℝ)) * α = 1 / 4 := by dsimp [α]; field_simp [h1L_pos.ne']
  rcases mem_lipschitzEpigraphCap_iff.mp hξ with ⟨hξ_fr, hξ_dist⟩
  have hξ_eq : φ (horizProj ξ) = vertCoord ξ := by
    simpa [frontier_lipschitzEpigraph hφ] using hξ_fr
  have hξ_hor : dist (horizProj x) (horizProj ξ) ≤ α * r :=
    dist_comm (horizProj ξ) (horizProj x) ▸ hξ_dist
  have hφ_sub : |φ (horizProj x) - φ (horizProj ξ)| ≤ (L : ℝ) * (α * r) := by
    rw [← Real.dist_eq]
    exact (hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hξ_hor L.coe_nonneg)
  have hvert_diff : |vertCoord x - vertCoord ξ| ≤ (1 + (L : ℝ) * α) * r := by
    rw [← hξ_eq, show vertCoord x - φ (horizProj ξ) =
      r + (φ (horizProj x) - φ (horizProj ξ)) by dsimp [r]; ring]
    calc |r + (φ (horizProj x) - φ (horizProj ξ))|
        ≤ |r| + |φ (horizProj x) - φ (horizProj ξ)| := abs_add_le _ _
      _ = r + |φ (horizProj x) - φ (horizProj ξ)| := by rw [abs_of_pos hr_pos]
      _ ≤ r + (L : ℝ) * (α * r) := add_le_add_right hφ_sub r
      _ = (1 + (L : ℝ) * α) * r := by ring
  calc dist x ξ
      ≤ dist (horizProj x) (horizProj ξ) + |vertCoord x - vertCoord ξ| :=
          dist_le_horizProj_add_vertCoord x ξ
    _ ≤ α * r + (1 + (L : ℝ) * α) * r := add_le_add hξ_hor hvert_diff
    _ = (1 + (1 + (L : ℝ)) * α) * r := by ring
    _ = (5 / 4 : ℝ) * r := by rw [h1Lα]; ring
    _ ≤ 2 * r := by linarith

private lemma lipschitzEpigraphCap_subset_straightVisibleBoundary {k : ℕ} {L : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LipschitzWith L φ)
    {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ∈ lipschitzEpigraph φ) :
    lipschitzEpigraphCap φ x (1 / (4 * (1 + (L : ℝ)))) (vertCoord x - φ (horizProj x)) ⊆
      straightVisibleBoundary (lipschitzEpigraph φ) x (1 / (4 * (1 + (L : ℝ)))) := by
  let Ω : Set (EuclideanSpace ℝ (Fin (k + 1))) := lipschitzEpigraph φ
  let α : ℝ := 1 / (4 * (1 + (L : ℝ)))
  let r : ℝ := vertCoord x - φ (horizProj x)
  have hr_pos : 0 < r := sub_pos.mpr (mem_lipschitzEpigraph_iff.mp hx)
  have h1L_pos : (0 : ℝ) < 1 + (L : ℝ) := by positivity
  have hLα : (L : ℝ) * α ≤ 1 / 4 := by
    dsimp [α]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [L.coe_nonneg]
  intro ξ hξ
  rcases mem_lipschitzEpigraphCap_iff.mp hξ with ⟨hξ_fr, hξ_hor⟩
  have hξ_eq : φ (horizProj ξ) = vertCoord ξ := by
    simpa [Ω, frontier_lipschitzEpigraph hφ] using hξ_fr
  have hheight : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (1 / 2 : ℝ) * (1 - t) * r ≤
        vertCoord ((1 - t) • x + t • ξ) - φ (horizProj ((1 - t) • x + t • ξ)) := by
    intro t _ ht1
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    let zt : EuclideanSpace ℝ (Fin (k + 1)) := (1 - t) • x + t • ξ
    have hzt_hor : horizProj zt = (1 - t) • horizProj x + t • horizProj ξ := by
      simp [zt, horizProj_add, horizProj_smul]
    have hzt_vert : vertCoord zt = (1 - t) * vertCoord x + t * φ (horizProj ξ) := by
      simp [zt, vertCoord_add, vertCoord_smul, hξ_eq]
    have hdist_ztξ : dist (horizProj zt) (horizProj ξ) =
        (1 - t) * dist (horizProj x) (horizProj ξ) := by
      rw [hzt_hor, dist_eq_norm, dist_eq_norm]
      have hsub : ((1 - t) • horizProj x + t • horizProj ξ) - horizProj ξ =
          (1 - t) • (horizProj x - horizProj ξ) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg h1t_nonneg]
    have hφ_zt : φ (horizProj zt) ≤
        φ (horizProj ξ) + (L : ℝ) * (1 - t) * dist (horizProj x) (horizProj ξ) := by
      have hlip := hφ.dist_le_mul (horizProj zt) (horizProj ξ)
      rw [Real.dist_eq, hdist_ztξ] at hlip
      nlinarith [le_abs_self (φ (horizProj zt) - φ (horizProj ξ))]
    have hφ_ξ : φ (horizProj ξ) ≤
        φ (horizProj x) + (L : ℝ) * dist (horizProj x) (horizProj ξ) := by
      have hlip := hφ.dist_le_mul (horizProj ξ) (horizProj x)
      rw [Real.dist_eq, dist_comm (horizProj ξ)] at hlip
      linarith [le_abs_self (φ (horizProj ξ) - φ (horizProj x))]
    have hdist_hor_le : dist (horizProj x) (horizProj ξ) ≤ α * r := by rwa [dist_comm]
    have h2L_le : 2 * (L : ℝ) * dist (horizProj x) (horizProj ξ) ≤ (1 / 2 : ℝ) * r := by
      calc 2 * (L : ℝ) * dist (horizProj x) (horizProj ξ)
          ≤ 2 * (L : ℝ) * (α * r) := by gcongr
        _ = 2 * ((L : ℝ) * α) * r := by ring
        _ ≤ 2 * (1 / 4 : ℝ) * r := by gcongr
        _ = (1 / 2 : ℝ) * r := by ring
    calc (1 / 2 : ℝ) * (1 - t) * r
        = (1 - t) * (r - (1 / 2 : ℝ) * r) := by ring
      _ ≤ (1 - t) * (r - 2 * (L : ℝ) * dist (horizProj x) (horizProj ξ)) := by gcongr
      _ = (1 - t) * vertCoord x + t * φ (horizProj ξ) -
            (φ (horizProj ξ) + (L : ℝ) * (1 - t) * dist (horizProj x) (horizProj ξ)) -
            (1 - t) * (φ (horizProj x) + (L : ℝ) * dist (horizProj x) (horizProj ξ) -
              φ (horizProj ξ)) := by dsimp [r]; ring
      _ ≤ vertCoord zt - φ (horizProj zt) := by
          rw [hzt_vert]
          have hB : 0 ≤ (1 - t) * (φ (horizProj x) +
              (L : ℝ) * dist (horizProj x) (horizProj ξ) - φ (horizProj ξ)) :=
            mul_nonneg h1t_nonneg (by linarith)
          linarith
  rw [mem_straightVisibleBoundary_iff, mem_directVisibleBoundary_iff]
  refine ⟨⟨hξ_fr, fun t ht0 ht1 ↦ ?_⟩, fun t ht0 ht1 ↦ ?_⟩
  · rw [mem_lipschitzEpigraph_iff]
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    linarith [hheight t ht0 ht1, show 0 < (1 / 2 : ℝ) * (1 - t) * r by positivity]
  · let zt : EuclideanSpace ℝ (Fin (k + 1)) := (1 - t) • x + t • ξ
    have hzt_mem : zt ∈ Ω := by
      rw [mem_lipschitzEpigraph_iff]
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      linarith [hheight t ht0.le ht1, show 0 < (1 / 2 : ℝ) * (1 - t) * r by positivity]
    have hfd_zt : (1 - t) * r / (2 * (1 + (L : ℝ))) ≤ frontierDist Ω zt := by
      have hdiv : (1 - t) * r / (2 * (1 + (L : ℝ))) ≤
          (vertCoord zt - φ (horizProj zt)) / (1 + (L : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) h1L_pos]
        nlinarith [hheight t ht0.le ht1]
      exact hdiv.trans (lipschitzEpigraph_frontierDist_bounds hφ hzt_mem).1
    have hdist_xξ : dist x ξ ≤ 2 * r := dist_lipschitzEpigraphCap_le hφ hx hξ
    calc α * min t (1 - t) * dist x ξ
        ≤ α * (1 - t) * (2 * r) := by gcongr; exact min_le_right t (1 - t)
      _ = (1 - t) * r / (2 * (1 + (L : ℝ))) := by
          dsimp [α]; field_simp [h1L_pos.ne']; ring
      _ ≤ frontierDist Ω zt := hfd_zt

/-- Let $\varphi : \mathbb{R}^k \to \mathbb{R}$ be $L$-Lipschitz and let $\Omega_\varphi \subsetneq
\mathbb{R}^{k+1}$ be its open epigraph. For $x \in
\Omega_\varphi$ with $r := x_k - \varphi(x') > 0$ and $\alpha := \frac{1}{4(1 + L)}$, the cap
$E_x := \{\xi \in \partial\Omega_\varphi : \mathrm{dist}(\xi', x') \le \alpha r\}$ satisfies:
1. $E_x \subseteq \partial^{\mathrm{str}}_{x, \alpha}\Omega_\varphi$;
2. $E_x \subseteq \partial^{\mathrm{str}}_{x, \alpha}\Omega_\varphi \cap
   B(x, 3(1 + L) d_{\Omega_\varphi}(x))$;
3. $\mathrm{ENNReal.ofReal}\bigl((4(1 + L))^{-k} d_{\Omega_\varphi}(x)^k\bigr) \le
   \mathcal{H}^k_{\infty,\mathrm{ball}}(E_x)$;
4. $\Omega_\varphi$ globally satisfies `StraightVisibilityContentCondition` at $\lambda = k$. -/
theorem lipschitzEpigraph_straightVisible_and_content {k : ℕ} {L : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LipschitzWith L φ) :
    let Ω : Set (EuclideanSpace ℝ (Fin (k + 1))) := lipschitzEpigraph φ
    let α : ℝ := 1 / (4 * (1 + (L : ℝ)))
    (∀ x ∈ Ω,
      let r : ℝ := vertCoord x - φ (horizProj x)
      let Ex : Set (EuclideanSpace ℝ (Fin (k + 1))) := lipschitzEpigraphCap φ x α r
      Ex ⊆ straightVisibleBoundary Ω x α ∧
      Ex ⊆ straightVisibleBoundary Ω x α ∩
        Metric.ball x (3 * (1 + (L : ℝ)) * frontierDist Ω x) ∧
      ENNReal.ofReal ((4 * (1 + (L : ℝ))) ^ (-(k : ℝ)) * frontierDist Ω x ^ (k : ℝ)) ≤
        ballHausdorffContent (k : ℝ) Ex) ∧
    StraightVisibilityContentCondition Ω α (k : ℝ)
      ((4 * (1 + (L : ℝ))) ^ (-(k : ℝ))) (3 * (1 + (L : ℝ))) := by
  intro Ω α
  have h1L_ge : (1 : ℝ) ≤ 1 + (L : ℝ) := by simp [L.coe_nonneg]
  have h1L_pos : (0 : ℝ) < 1 + (L : ℝ) := by positivity
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 := by dsimp [α]; rw [div_le_one (by positivity)]; linarith
  have hC₀_ge : 2 ≤ 3 * (1 + (L : ℝ)) := by linarith
  have hpart : ∀ x ∈ Ω,
      let r : ℝ := vertCoord x - φ (horizProj x)
      let Ex : Set (EuclideanSpace ℝ (Fin (k + 1))) := lipschitzEpigraphCap φ x α r
      Ex ⊆ straightVisibleBoundary Ω x α ∧
      Ex ⊆ straightVisibleBoundary Ω x α ∩
        Metric.ball x (3 * (1 + (L : ℝ)) * frontierDist Ω x) ∧
      ENNReal.ofReal ((4 * (1 + (L : ℝ))) ^ (-(k : ℝ)) * frontierDist Ω x ^ (k : ℝ)) ≤
        ballHausdorffContent (k : ℝ) Ex := by
    intro x hx
    dsimp only
    let r : ℝ := vertCoord x - φ (horizProj x)
    let Ex : Set (EuclideanSpace ℝ (Fin (k + 1))) := lipschitzEpigraphCap φ x α r
    have hr_pos : 0 < r := sub_pos.mpr (mem_lipschitzEpigraph_iff.mp hx)
    obtain ⟨hd_low, hd_high⟩ := lipschitzEpigraph_frontierDist_bounds hφ hx
    have hEx_sub : Ex ⊆ straightVisibleBoundary Ω x α :=
      lipschitzEpigraphCap_subset_straightVisibleBoundary hφ hx
    refine ⟨hEx_sub, fun ξ hξ ↦ ⟨hEx_sub hξ, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_comm]
      have hdist_xξ : dist x ξ ≤ 2 * r := dist_lipschitzEpigraphCap_le hφ hx hξ
      have hr_le : r ≤ (1 + (L : ℝ)) * frontierDist Ω x := by
        linarith [(div_le_iff₀ h1L_pos).mp hd_low]
      have hd_pos : 0 < frontierDist Ω x := (isDomain_lipschitzEpigraph hφ).frontierDist_pos hx
      linarith
    · have hcov : Metric.ball (horizProj x) (α * r) ⊆ horizProj '' Ex := by
        rw [horizProj_image_lipschitzEpigraphCap hφ x α r]
        exact Metric.ball_subset_closedBall
      have hρ_pos : 0 < α * r := mul_pos hα_pos hr_pos
      have hrpow : ENNReal.ofReal ((α * r) ^ k) ≤
          ballHausdorffContent (k : ℝ) (Metric.ball (horizProj x) (α * r)) := by
        simpa using rpow_le_ballHausdorffContent_ball (horizProj x) hρ_pos
      have hmono : ballHausdorffContent (k : ℝ) (Metric.ball (horizProj x) (α * r)) ≤
          ballHausdorffContent (k : ℝ) (horizProj '' Ex) :=
        ballHausdorffContent_mono (k : ℝ) hcov
      have hscale : ballHausdorffContent (k : ℝ) (horizProj '' Ex) ≤
          ((1 : ℝ≥0) : ℝ≥0∞) ^ (k : ℝ) * ballHausdorffContent (k : ℝ) Ex :=
        lipschitzWith_ballHausdorffContent_image_le
          (lipschitzWith_horizProj k) (Nat.cast_nonneg k) Ex
      have hrhs : ((1 : ℝ≥0) : ℝ≥0∞) ^ (k : ℝ) * ballHausdorffContent (k : ℝ) Ex =
          ballHausdorffContent (k : ℝ) Ex := by simp
      have hlow_real :
          (4 * (1 + (L : ℝ))) ^ (-(k : ℝ)) * frontierDist Ω x ^ (k : ℝ) ≤ (α * r) ^ k := by
        have hd_nn : 0 ≤ frontierDist Ω x := frontierDist_nonneg Ω x
        have h4L_pos : (0 : ℝ) < 4 * (1 + (L : ℝ)) := by positivity
        have hα_eq : (4 * (1 + (L : ℝ))) ^ (-(k : ℝ)) = α ^ k := by
          rw [Real.rpow_neg h4L_pos.le, Real.rpow_natCast, ← inv_pow, ← one_div]
        rw [hα_eq, Real.rpow_natCast, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hα_pos.le hd_nn)
          (mul_le_mul_of_nonneg_left hd_high hα_pos.le) k
      exact (ENNReal.ofReal_le_ofReal hlow_real).trans
        (hrpow.trans (hmono.trans (hscale.trans_eq hrhs)))
  refine ⟨hpart, ?_⟩
  rw [straightVisibilityContentCondition_iff]
  refine ⟨hα_pos, hα_le, Real.rpow_pos_of_pos (by positivity) (-(k : ℝ)), hC₀_ge, fun x hx ↦ ?_⟩
  obtain ⟨_, hEx_inter, hEx_content⟩ := hpart x hx
  exact hEx_content.trans (ballHausdorffContent_mono (k : ℝ) hEx_inter)

/-- Every $L$-Lipschitz epigraph $\Omega_\varphi \subsetneq \mathbb{R}^{k+1}$ globally satisfies
`StraightVisibilityContentCondition` at the critical exponent $\lambda = k$ with thickness
$\alpha = \frac{1}{4(1 + L)}$, lower constant $c_0 = (4(1 + L))^{-k}$, and radius factor
$C_0 = 3(1 + L)$. -/
theorem lipschitzEpigraph_straightVisibilityContentCondition {k : ℕ} {L : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LipschitzWith L φ) :
    StraightVisibilityContentCondition (lipschitzEpigraph φ)
      (1 / (4 * (1 + (L : ℝ)))) (k : ℝ)
      ((4 * (1 + (L : ℝ))) ^ (-(k : ℝ))) (3 * (1 + (L : ℝ))) :=
  (lipschitzEpigraph_straightVisible_and_content hφ).2

end StraightVisibility

end Papers.arxiv_2609_22407
