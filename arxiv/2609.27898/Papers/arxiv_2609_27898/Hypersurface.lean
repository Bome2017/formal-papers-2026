module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "A Smooth Nonnegatively Curved
   Sphere Whose Zero-Curvature Point Locus Has Hausdorff Dimension 1/2", arXiv:2609.27898,
   https://arxiv.org/abs/2609.27898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Papers.arxiv_2609_27898.GlobalGraph
public import Papers.arxiv_2609_27898.GraphCurvature
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Connected.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Sphere.Connected

/-!
# Closed Convex Hypersurface, Smooth Sphere Diffeomorphism, and Induced Metric

This module constructs the closed hypersurface $\Sigma \subset \mathbb{R}^{m+1}$ obtained by
gluing the graph of the global convex function $F$ on the open unit ball $B^m$, the upper unit
hemisphere graph $f_+$ on $B^m$, and the unit equator $|x| = 1$ at height $0$:

1. The hypersurface $\Sigma$ (`hypersurface`) and the bounded convex body $\Omega$ (`convexBody`),
   together with convexity, closedness, compactness, interior formula, and boundary identification
   $\partial \Omega = \Sigma$.
2. Smooth embedded hypersurface structure of $\Sigma$ in $\mathbb{R}^{m+1}$ via local submersions
   on the upper height collar $z > -7/25$ and the lower graph region $x \in B^m$, $z < f_+(x)$.
3. Explicit smooth embedding $\mathbb{S}^m \hookrightarrow \mathbb{R}^{m+1}$ onto $\Sigma$
   (`sphereEmbeddingFun`), induced smooth manifold structure and diffeomorphism
   $\Sigma \simeq C^\infty \mathbb{S}^m$, and smooth embedding of $\Sigma \hookrightarrow
   \mathbb{R}^{m+1}$.
4. The Euclidean-induced smooth Riemannian metric $g$ (`hypersurfaceMetric`) on $\Sigma$, isometric
   embedding of $(\Sigma, g)$ into $\mathbb{R}^{m+1}$, topological regularity and connectedness of
   $(\Sigma, g)$, and local Riemannian isometries identifying the lower graph region and upper
   spherical collar with their model spaces.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27898

open Bundle ContinuousLinearMap Filter Function Manifold Metric Set TopologicalSpace Topology
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

/-! ### Coordinate Projection Continuous Linear Maps -/

/-- Continuous linear map projecting `p ∈ ℝ^{m+1}` to `(splitLastEquiv m p).fst`. -/
def splitFstCLM (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).toContinuousLinearMap.comp
      (splitLastEquiv m).toContinuousLinearMap)

/-- Evaluation of `splitFstCLM`. -/
@[simp]
theorem splitFstCLM_apply (m : ℕ) (p : EuclideanSpace ℝ (Fin (m + 1))) :
    splitFstCLM m p = (splitLastEquiv m p).fst := by rfl

/-- Continuous linear map projecting `p ∈ ℝ^{m+1}` to `(splitLastEquiv m p).snd`. -/
def splitSndCLM (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).toContinuousLinearMap.comp
      (splitLastEquiv m).toContinuousLinearMap)

/-- Evaluation of `splitSndCLM`. -/
@[simp]
theorem splitSndCLM_apply (m : ℕ) (p : EuclideanSpace ℝ (Fin (m + 1))) :
    splitSndCLM m p = (splitLastEquiv m p).snd := by rfl

private lemma norm_sq_eq_fst_add_snd {m : ℕ} (p : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖p‖ ^ 2 = ‖(splitLastEquiv m p).fst‖ ^ 2 + (splitLastEquiv m p).snd ^ 2 := by
  conv_lhs => rw [← graphEmbed_splitLastEquiv p]
  exact norm_sq_graphEmbed m _ _

/-! ### Part 1: Hypersurface `Σ` and Convex Body `Ω` -/

/-- Closed hypersurface $\Sigma \subset \mathbb{R}^{m+1}$ formed by the graph of `globalF hm q` on
$B^m$, the upper hemisphere graph `hemisphereUpper m` on $B^m$, and the unit equator in
$\mathbb{R}^m \times \{0\}$. -/
def hypersurface {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  (fun x ↦ graphEmbed m x (globalF hm q x)) '' Metric.ball 0 1 ∪
    (fun x ↦ graphEmbed m x (hemisphereUpper m x)) '' Metric.ball 0 1 ∪
    (fun x ↦ graphEmbed m x 0) '' Metric.sphere 0 1

/-- Definitional unfolding of `hypersurface`. -/
theorem hypersurface_def {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) :
    hypersurface hm q =
      (fun x ↦ graphEmbed m x (globalF hm q x)) '' Metric.ball 0 1 ∪
        (fun x ↦ graphEmbed m x (hemisphereUpper m x)) '' Metric.ball 0 1 ∪
        (fun x ↦ graphEmbed m x 0) '' Metric.sphere 0 1 := by rfl

/-- Coordinate membership characterization for `hypersurface`. -/
@[simp]
theorem mem_hypersurface_iff {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin (m + 1))) :
    p ∈ hypersurface hm q ↔
      ((splitLastEquiv m p).fst ∈ Metric.ball 0 1 ∧
          ((splitLastEquiv m p).snd = globalF hm q (splitLastEquiv m p).fst ∨
            (splitLastEquiv m p).snd = hemisphereUpper m (splitLastEquiv m p).fst)) ∨
        (‖(splitLastEquiv m p).fst‖ = 1 ∧ (splitLastEquiv m p).snd = 0) := by
  rw [hypersurface_def, mem_union, mem_union]
  have himg : ∀ (s : Set (EuclideanSpace ℝ (Fin m))) (G : EuclideanSpace ℝ (Fin m) → ℝ),
      p ∈ (fun x ↦ graphEmbed m x (G x)) '' s ↔
        (splitLastEquiv m p).fst ∈ s ∧ (splitLastEquiv m p).snd = G (splitLastEquiv m p).fst := by
    intro s G
    refine ⟨?_, fun ⟨hx, hz⟩ ↦ ⟨(splitLastEquiv m p).fst, hx, ?_⟩⟩
    · rintro ⟨x, hx, hxp⟩
      rw [← hxp, splitLastEquiv_graphEmbed]
      exact ⟨hx, rfl⟩
    · dsimp only
      rw [← hz, graphEmbed_splitLastEquiv]
  rw [himg, himg, himg]
  simp only [mem_sphere_zero_iff_norm]
  tauto

/-- Every point on the lower graph over $B^m$ belongs to `hypersurface hm q`. -/
theorem graphEmbed_globalF_mem_hypersurface {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball 0 1) :
    graphEmbed m x (globalF hm q x) ∈ hypersurface hm q := by
  rw [mem_hypersurface_iff, splitLastEquiv_graphEmbed]
  exact Or.inl ⟨hx, Or.inl rfl⟩

/-- Every point on the upper hemisphere graph over $B^m$ belongs to `hypersurface hm q`. -/
theorem graphEmbed_hemisphereUpper_mem_hypersurface {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball 0 1) :
    graphEmbed m x (hemisphereUpper m x) ∈ hypersurface hm q := by
  rw [mem_hypersurface_iff, splitLastEquiv_graphEmbed]
  exact Or.inl ⟨hx, Or.inr rfl⟩

/-- Every equatorial point `(x, 0)` with `‖x‖ = 1` belongs to `hypersurface hm q`. -/
theorem graphEmbed_zero_mem_hypersurface {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) :
    graphEmbed m x 0 ∈ hypersurface hm q := by
  rw [mem_hypersurface_iff, splitLastEquiv_graphEmbed]
  exact Or.inr ⟨hx, rfl⟩

/-- Closed-ball characterization of `hypersurface`: on $\overline{B}^m$, $\Sigma$ is the union of
the graphs of `globalF` and `hemisphereUpper`. -/
theorem mem_hypersurface_iff_closedBall {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (p : EuclideanSpace ℝ (Fin (m + 1))) :
    p ∈ hypersurface hm q ↔
      (splitLastEquiv m p).fst ∈ Metric.closedBall 0 1 ∧
        ((splitLastEquiv m p).snd = globalF hm q (splitLastEquiv m p).fst ∨
          (splitLastEquiv m p).snd = hemisphereUpper m (splitLastEquiv m p).fst) := by
  rw [mem_hypersurface_iff]
  constructor
  · rintro (⟨hx, hzf⟩ | ⟨hx1, hz0⟩)
    · exact ⟨Metric.ball_subset_closedBall hx, hzf⟩
    · refine ⟨by simp [Metric.mem_closedBall, dist_zero_right, hx1], Or.inl ?_⟩
      rw [hz0, globalF_eq_zero_of_norm_eq_one hm hq_smooth hq_bounds hx1]
  · rintro ⟨hx, hzf⟩
    have hnorm : ‖(splitLastEquiv m p).fst‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rcases lt_or_eq_of_le hnorm with hlt | heq
    · exact Or.inl ⟨by simpa [Metric.mem_ball, dist_zero_right] using hlt, hzf⟩
    · refine Or.inr ⟨heq, ?_⟩
      rcases hzf with hF | hU
      · rw [hF, globalF_eq_zero_of_norm_eq_one hm hq_smooth hq_bounds heq]
      · rw [hU, hemisphereUpper_eq_zero_of_norm_eq_one heq]

/-- Compact convex body $\Omega = \{(x, z) : x \in \overline{B}^m,\; F(x) \le z \le f_+(x)\}$
bounded between `globalF` and `hemisphereUpper`. -/
def convexBody {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  { p | (splitLastEquiv m p).fst ∈ Metric.closedBall 0 1 ∧
      globalF hm q (splitLastEquiv m p).fst ≤ (splitLastEquiv m p).snd ∧
      (splitLastEquiv m p).snd ≤ hemisphereUpper m (splitLastEquiv m p).fst }

/-- Definitional unfolding of `convexBody`. -/
theorem convexBody_def {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) :
    convexBody hm q =
      { p | (splitLastEquiv m p).fst ∈ Metric.closedBall 0 1 ∧
          globalF hm q (splitLastEquiv m p).fst ≤ (splitLastEquiv m p).snd ∧
          (splitLastEquiv m p).snd ≤ hemisphereUpper m (splitLastEquiv m p).fst } := by rfl

/-- Membership characterization for `convexBody`. -/
@[simp]
theorem mem_convexBody_iff {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin (m + 1))) :
    p ∈ convexBody hm q ↔
      (splitLastEquiv m p).fst ∈ Metric.closedBall 0 1 ∧
        globalF hm q (splitLastEquiv m p).fst ≤ (splitLastEquiv m p).snd ∧
        (splitLastEquiv m p).snd ≤ hemisphereUpper m (splitLastEquiv m p).fst := by rfl

/-- `convexBody hm q` is convex in $\mathbb{R}^{m+1}$. -/
theorem convex_convexBody {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) : Convex ℝ (convexBody hm q) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_convexBody_iff] at hp₁ hp₂ ⊢
  have hfst : (splitLastEquiv m (a • p₁ + b • p₂)).fst =
      a • (splitLastEquiv m p₁).fst + b • (splitLastEquiv m p₂).fst := by
    change splitFstCLM m (a • p₁ + b • p₂) = _
    rw [map_add, map_smul, map_smul]; rfl
  have hsnd : (splitLastEquiv m (a • p₁ + b • p₂)).snd =
      a * (splitLastEquiv m p₁).snd + b * (splitLastEquiv m p₂).snd := by
    change splitSndCLM m (a • p₁ + b • p₂) = _
    rw [map_add, map_smul, map_smul]; rfl
  rw [hfst, hsnd]
  refine ⟨(convex_closedBall 0 1) hp₁.1 hp₂.1 ha hb hab, ?_, ?_⟩
  · have hconv := (convexOn_globalF_closedBall hm hq_smooth hq_bounds).2 hp₁.1 hp₂.1 ha hb hab
    simp only [smul_eq_mul] at hconv
    linarith [mul_le_mul_of_nonneg_left hp₁.2.1 ha, mul_le_mul_of_nonneg_left hp₂.2.1 hb]
  · have hconc := (concaveOn_hemisphereUpper_closedBall m).2 hp₁.1 hp₂.1 ha hb hab
    simp only [smul_eq_mul] at hconc
    linarith [mul_le_mul_of_nonneg_left hp₁.2.2 ha, mul_le_mul_of_nonneg_left hp₂.2.2 hb]

/-- `convexBody hm q` is closed in $\mathbb{R}^{m+1}$. -/
theorem isClosed_convexBody {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) :
    IsClosed (convexBody hm q) :=
  (Metric.isClosed_closedBall.preimage (splitFstCLM m).continuous).inter
    ((isClosed_le ((continuous_globalF hm hq_smooth).comp (splitFstCLM m).continuous)
        (splitSndCLM m).continuous).inter
      (isClosed_le (splitSndCLM m).continuous
        ((continuous_hemisphereUpper m).comp (splitFstCLM m).continuous)))

/-- `convexBody hm q` is compact in $\mathbb{R}^{m+1}$. -/
theorem isCompact_convexBody {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q) :
    IsCompact (convexBody hm q) := by
  obtain ⟨L, hL⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).image
    (continuous_globalF hm hq_smooth)).bddBelow
  let B : ℝ := max 1 |L|
  have hB_pos : 0 ≤ B := le_trans zero_le_one (le_max_left 1 |L|)
  let R : ℝ := B + 2
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R).of_isClosed_subset
    (isClosed_convexBody hm hq_smooth) fun p hp ↦ ?_
  rw [mem_convexBody_iff] at hp
  have hx : ‖(splitLastEquiv m p).fst‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
  have hz_low : L ≤ (splitLastEquiv m p).snd :=
    le_trans (hL ⟨(splitLastEquiv m p).fst, hp.1, rfl⟩) hp.2.1
  have hz_high : (splitLastEquiv m p).snd ≤ 1 := by
    refine hp.2.2.trans ?_
    rw [hemisphereUpper_apply, Real.sqrt_le_one]
    nlinarith [norm_nonneg (splitLastEquiv m p).fst]
  have hz_abs : |(splitLastEquiv m p).snd| ≤ B :=
    abs_le.mpr ⟨by linarith [neg_abs_le L, le_max_right (1 : ℝ) |L|],
      hz_high.trans (le_max_left 1 |L|)⟩
  have hz2 : (splitLastEquiv m p).snd ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (splitLastEquiv m p).snd]
    nlinarith [abs_nonneg (splitLastEquiv m p).snd]
  have hx2 : ‖(splitLastEquiv m p).fst‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (splitLastEquiv m p).fst]
  have hsq : ‖p‖ ^ 2 ≤ R ^ 2 := by
    rw [norm_sq_eq_fst_add_snd]; dsimp [R]; nlinarith
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg p]

/-- `hypersurface hm q` is contained in `convexBody hm q`. -/
theorem hypersurface_subset_convexBody {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    hypersurface hm q ⊆ convexBody hm q := by
  intro p hp
  rw [mem_hypersurface_iff_closedBall hm hq_smooth hq_bounds] at hp
  rw [mem_convexBody_iff]
  have hle := globalF_le_hemisphereUpper hm hq_smooth hq_bounds hp.1
  rcases hp.2 with hF | hU
  · exact ⟨hp.1, hF.ge, hF.le.trans hle⟩
  · exact ⟨hp.1, hle.trans hU.ge, hU.le⟩

/-- Explicit description of the interior of `convexBody hm q`. -/
theorem interior_convexBody_eq {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ} (hq_smooth : ContDiff ℝ ∞ q)
    (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    interior (convexBody hm q) =
      { p | (splitLastEquiv m p).fst ∈ Metric.ball 0 1 ∧
          globalF hm q (splitLastEquiv m p).fst < (splitLastEquiv m p).snd ∧
          (splitLastEquiv m p).snd < hemisphereUpper m (splitLastEquiv m p).fst } := by
  let O : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    { p | (splitLastEquiv m p).fst ∈ Metric.ball 0 1 ∧
        globalF hm q (splitLastEquiv m p).fst < (splitLastEquiv m p).snd ∧
        (splitLastEquiv m p).snd < hemisphereUpper m (splitLastEquiv m p).fst }
  have hO_open : IsOpen O :=
    (Metric.isOpen_ball.preimage (splitFstCLM m).continuous).inter
      ((isOpen_lt ((continuous_globalF hm hq_smooth).comp (splitFstCLM m).continuous)
          (splitSndCLM m).continuous).inter
        (isOpen_lt (splitSndCLM m).continuous
          ((continuous_hemisphereUpper m).comp (splitFstCLM m).continuous)))
  have hO_sub : O ⊆ convexBody hm q := fun p hp ↦
    ⟨Metric.ball_subset_closedBall hp.1, hp.2.1.le, hp.2.2.le⟩
  apply Subset.antisymm
  · intro p hp
    have hp_mem := (mem_convexBody_iff hm q p).mp (interior_subset hp)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hpert : ∀ δ : ℝ, |δ| < ε →
        graphEmbed m (splitLastEquiv m p).fst ((splitLastEquiv m p).snd + δ) ∈
          Metric.ball p ε := by
      intro δ hδ
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : graphEmbed m (splitLastEquiv m p).fst ((splitLastEquiv m p).snd + δ) - p =
          graphEmbed m 0 δ := by
        conv_lhs => rw [← graphEmbed_splitLastEquiv p]
        rw [← graphEmbedCLM_apply m (_, _), ← graphEmbedCLM_apply m (_, _), ← map_sub,
          ← graphEmbedCLM_apply m (0, δ)]
        congr 1; ext <;> simp
      rw [hdiff, ← Real.sqrt_sq (norm_nonneg _), norm_sq_graphEmbed, norm_zero,
        zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
      exact hδ
    have hz_lt : (splitLastEquiv m p).snd < hemisphereUpper m (splitLastEquiv m p).fst := by
      have hmem := (mem_convexBody_iff hm q _).mp
        (hball (hpert (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)))
      rw [splitLastEquiv_graphEmbed] at hmem
      change _ ∧ _ ∧ (splitLastEquiv m p).snd + ε / 2 ≤
        hemisphereUpper m (splitLastEquiv m p).fst at hmem
      linarith [hmem.2.2]
    have hF_lt : globalF hm q (splitLastEquiv m p).fst < (splitLastEquiv m p).snd := by
      have hmem := (mem_convexBody_iff hm q _).mp
        (hball (hpert (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)))
      rw [splitLastEquiv_graphEmbed] at hmem
      change _ ∧ globalF hm q (splitLastEquiv m p).fst ≤
        (splitLastEquiv m p).snd + -(ε / 2) ∧ _ at hmem
      linarith [hmem.2.1]
    have hx_ball : (splitLastEquiv m p).fst ∈ Metric.ball 0 1 := by
      have hnorm : ‖(splitLastEquiv m p).fst‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hp_mem.1
      rcases lt_or_eq_of_le hnorm with hlt | heq
      · simpa [Metric.mem_ball, dist_zero_right] using hlt
      · exfalso
        linarith [globalF_eq_zero_of_norm_eq_one hm hq_smooth hq_bounds heq,
          hemisphereUpper_eq_zero_of_norm_eq_one heq]
    exact ⟨hx_ball, hF_lt, hz_lt⟩
  · exact interior_maximal hO_sub hO_open

/-- The topological boundary (frontier) of `convexBody hm q` equals `hypersurface hm q`. -/
theorem frontier_convexBody_eq_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    frontier (convexBody hm q) = hypersurface hm q := by
  rw [(isClosed_convexBody hm hq_smooth).frontier_eq, interior_convexBody_eq hm hq_smooth hq_bounds]
  ext p
  rw [Set.mem_sdiff, mem_convexBody_iff, mem_hypersurface_iff_closedBall hm hq_smooth hq_bounds]
  constructor
  · rintro ⟨⟨hx, hF_le, hz_le⟩, hnot⟩
    refine ⟨hx, ?_⟩
    have hnorm : ‖(splitLastEquiv m p).fst‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rcases lt_or_eq_of_le hnorm with hlt | heq
    · have hx_ball : (splitLastEquiv m p).fst ∈ Metric.ball 0 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      rcases lt_or_eq_of_le hF_le with hF_lt | hF_eq
      · rcases lt_or_eq_of_le hz_le with hz_lt | hz_eq
        · exact False.elim (hnot ⟨hx_ball, hF_lt, hz_lt⟩)
        · exact Or.inr hz_eq
      · exact Or.inl hF_eq.symm
    · exact Or.inl (by linarith [globalF_eq_zero_of_norm_eq_one hm hq_smooth hq_bounds heq,
        hemisphereUpper_eq_zero_of_norm_eq_one heq])
  · intro hp
    have hmem : p ∈ convexBody hm q :=
      hypersurface_subset_convexBody hm hq_smooth hq_bounds
        ((mem_hypersurface_iff_closedBall hm hq_smooth hq_bounds p).mpr hp)
    rw [mem_convexBody_iff] at hmem
    refine ⟨hmem, fun ⟨_, hF_lt, hz_lt⟩ ↦ ?_⟩
    rcases hp.2 with hF_eq | hz_eq <;> linarith

/-! ### Part 2: Smooth Embedded Submanifold Structure of `Σ` -/

private lemma local_submersion_of_scalar {m : ℕ} {Z U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {y : EuclideanSpace ℝ (Fin (m + 1))} {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ} (hU : IsOpen U) (hyU : y ∈ U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hZU : Z ∩ U = { z ∈ U | φ z = 0 })
    (hfd : HasFDerivAt φ L y) {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : L v ≠ 0) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin (m + 1))))
      (g : EuclideanSpace ℝ (Fin (m + 1)) →
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - m) → ℝ)),
      IsOpen V ∧ y ∈ V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
        𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - m) → ℝ) ∞ g V ∧
      Z ∩ V = { z ∈ V | g z = 0 } ∧
      Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
        𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - m) → ℝ) g y) := by
  let k := Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - m
  have hk : k = 1 := by dsimp [k]; rw [finrank_euclideanSpace_fin]; omega
  let cCLM : ℝ →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  refine ⟨U, cCLM ∘ φ, hU, hyU, (cCLM.contDiff.comp_contDiffOn hφ).contMDiffOn, ?_, ?_⟩
  · rw [hZU]
    ext z
    simp only [mem_sep_iff, Function.comp_apply, and_congr_right_iff]
    exact fun _ ↦ ⟨fun hz ↦ by rw [hz, map_zero],
      fun hgz ↦ by simpa [cCLM] using congrFun hgz ⟨0, by omega⟩⟩
  · rw [(cCLM.hasFDerivAt.comp y hfd).hasMFDerivAt.mfderiv]
    intro w
    let w' : Fin k → ℝ := w
    refine ⟨(w' ⟨0, by omega⟩ / L v) • v, ?_⟩
    change ((cCLM.comp L) ((w' ⟨0, by omega⟩ / L v) • v) : Fin k → ℝ) = w'
    ext i
    have hi : i = ⟨0, by omega⟩ := by ext; omega
    subst hi
    simp only [map_smul, cCLM]
    exact div_mul_cancel₀ _ hv

private lemma norm_gt_collar_of_hemisphereLower_gt {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1) (hgt : -7 / 25 < hemisphereLower m x) : 24 / 25 < ‖x‖ := by
  rw [hemisphereLower_apply] at hgt
  have hlt : Real.sqrt (1 - ‖x‖ ^ 2) < 7 / 25 := by linarith
  have hnonneg : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hsq_lt : 1 - ‖x‖ ^ 2 < (7 / 25 : ℝ) ^ 2 := by
    calc
      1 - ‖x‖ ^ 2 = Real.sqrt (1 - ‖x‖ ^ 2) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ < (7 / 25 : ℝ) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num)]; exact hlt)
  by_contra hle; push Not at hle; nlinarith [norm_nonneg x]

private lemma hypersurface_inter_upperCollar {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    hypersurface hm q ∩ { p | -7 / 25 < (splitLastEquiv m p).snd } =
      { p ∈ { p : EuclideanSpace ℝ (Fin (m + 1)) | -7 / 25 < (splitLastEquiv m p).snd } |
          ‖p‖ ^ 2 - 1 = 0 } := by
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hz_gt⟩
    refine ⟨hz_gt, ?_⟩
    rw [norm_sq_eq_fst_add_snd]
    rcases (mem_hypersurface_iff hm q p).mp hp with ⟨hx, hF | hU⟩ | ⟨hx1, hz0⟩
    · have heq := globalF_eq_hemisphereLower_of_gt_collar hm hq_smooth hq_bounds hx (hF ▸ hz_gt)
      have hnorm : ‖(splitLastEquiv m p).fst‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      have hnonneg : 0 ≤ 1 - ‖(splitLastEquiv m p).fst‖ ^ 2 := by
        nlinarith [norm_nonneg (splitLastEquiv m p).fst]
      rw [hF, heq, hemisphereLower_apply, neg_sq, Real.sq_sqrt hnonneg]; ring
    · have hnorm : ‖(splitLastEquiv m p).fst‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      have hnonneg : 0 ≤ 1 - ‖(splitLastEquiv m p).fst‖ ^ 2 := by
        nlinarith [norm_nonneg (splitLastEquiv m p).fst]
      rw [hU, hemisphereUpper_apply, Real.sq_sqrt hnonneg]; ring
    · rw [hx1, hz0]; norm_num
  · rintro ⟨hz_gt, hnorm_eq⟩
    refine ⟨?_, hz_gt⟩
    have hsum : ‖(splitLastEquiv m p).fst‖ ^ 2 + (splitLastEquiv m p).snd ^ 2 = 1 := by
      linarith [norm_sq_eq_fst_add_snd p]
    have hx_le : ‖(splitLastEquiv m p).fst‖ ≤ 1 := by
      have : ‖(splitLastEquiv m p).fst‖ ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (splitLastEquiv m p).snd]
      nlinarith [norm_nonneg (splitLastEquiv m p).fst]
    have hx_closed : (splitLastEquiv m p).fst ∈ Metric.closedBall 0 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_le
    rw [mem_hypersurface_iff]
    rcases lt_or_eq_of_le hx_le with hx_lt | hx_eq
    · left
      refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using hx_lt, ?_⟩
      have habs : |(splitLastEquiv m p).snd| = Real.sqrt (1 - ‖(splitLastEquiv m p).fst‖ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
      rcases lt_or_ge (splitLastEquiv m p).snd 0 with hz_neg | hz_nonneg
      · left
        have hz_low : (splitLastEquiv m p).snd = hemisphereLower m (splitLastEquiv m p).fst := by
          rw [abs_of_neg hz_neg] at habs; rw [hemisphereLower_apply]; linarith
        have hnorm_gt := norm_gt_collar_of_hemisphereLower_gt hx_le (hz_low ▸ hz_gt)
        rw [hz_low, globalF_eq_hemisphereLower_of_ge hm hq_smooth hq_bounds hx_closed hnorm_gt.le]
      · right
        rw [abs_of_nonneg hz_nonneg] at habs; rw [hemisphereUpper_apply]; exact habs
    · right
      refine ⟨hx_eq, ?_⟩
      rw [hx_eq, one_pow] at hsum; nlinarith

private lemma hasFDerivAt_norm_sq_sub_one {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖p‖ ^ 2 - 1)
      ((2 : ℝ) • innerSL ℝ y) y := by
  have hnorm : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖p‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ y) y := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖p‖ ^ 2) = fun p ↦ inner ℝ p p :=
      funext fun p ↦ (real_inner_self_eq_norm_sq p).symm
    rw [hfun]
    have h := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
    have hlin : fderivInnerCLM ℝ (id y, id y) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))) =
        (2 : ℝ) • innerSL ℝ y := by
      ext v
      change inner ℝ y v + inner ℝ v y = 2 * inner ℝ y v
      rw [real_inner_comm v y]; ring
    rwa [hlin] at h
  exact hnorm.sub_const (1 : ℝ)

/-- `hypersurface hm q` is a smooth $m$-dimensional embedded submanifold of $\mathbb{R}^{m+1}$. -/
theorem isEmbeddedSubmanifold_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ m
      (hypersurface hm q) := by
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion (by simp)
    (by rw [finrank_euclideanSpace_fin]; omega) fun y hy ↦ ?_
  by_cases hgt : -7 / 25 < (splitLastEquiv m y).snd
  · let U_pos : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      { p | -7 / 25 < (splitLastEquiv m p).snd }
    have hU_pos : IsOpen U_pos := isOpen_lt continuous_const (splitSndCLM m).continuous
    have hZU_pos := hypersurface_inter_upperCollar hm hq_smooth hq_bounds
    have hy_norm : ‖y‖ ^ 2 - 1 = 0 := by
      have hmem : y ∈ hypersurface hm q ∩ U_pos := ⟨hy, hgt⟩
      rw [hZU_pos] at hmem; exact hmem.2
    have hnonzero : (((2 : ℝ) • innerSL ℝ y) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) y ≠ 0 := by
      simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
      linarith
    exact local_submersion_of_scalar hU_pos hgt
      ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn hZU_pos
      (hasFDerivAt_norm_sq_sub_one y) hnonzero
  · push Not at hgt
    have hy_ball_and_F : (splitLastEquiv m y).fst ∈ Metric.ball 0 1 ∧
        (splitLastEquiv m y).snd = globalF hm q (splitLastEquiv m y).fst := by
      rcases (mem_hypersurface_iff hm q y).mp hy with ⟨hx, hF | hU⟩ | ⟨_, hz0⟩
      · exact ⟨hx, hF⟩
      · linarith [hemisphereUpper_nonneg (splitLastEquiv m y).fst]
      · linarith
    let U_neg : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      { p | (splitLastEquiv m p).fst ∈ Metric.ball 0 1 ∧
          (splitLastEquiv m p).snd < hemisphereUpper m (splitLastEquiv m p).fst }
    have hU_neg : IsOpen U_neg :=
      (Metric.isOpen_ball.preimage (splitFstCLM m).continuous).inter
        (isOpen_lt (splitSndCLM m).continuous
          ((continuous_hemisphereUpper m).comp (splitFstCLM m).continuous))
    have hyU_neg : y ∈ U_neg := ⟨hy_ball_and_F.1, hy_ball_and_F.2.symm ▸
      globalF_lt_hemisphereUpper hm hq_smooth hq_bounds hy_ball_and_F.1⟩
    let φ_neg : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun p ↦ (splitLastEquiv m p).snd - globalF hm q (splitLastEquiv m p).fst
    have hφ_neg : ContDiffOn ℝ ∞ φ_neg U_neg :=
      (splitSndCLM m).contDiff.contDiffOn.sub
        ((contDiffOn_globalF hm hq_smooth).comp (splitFstCLM m).contDiff.contDiffOn
          fun _ hp ↦ hp.1)
    have hZU_neg : hypersurface hm q ∩ U_neg = { p ∈ U_neg | φ_neg p = 0 } := by
      ext p
      simp only [mem_inter_iff, U_neg, φ_neg, mem_ofPred_eq]
      constructor
      · rintro ⟨hp, hp_ball, hp_lt⟩
        refine ⟨⟨hp_ball, hp_lt⟩, ?_⟩
        rcases (mem_hypersurface_iff hm q p).mp hp with ⟨_, hF | hU⟩ | ⟨hx1, _⟩
        · exact sub_eq_zero.mpr hF
        · linarith
        · have hlt1 : ‖(splitLastEquiv m p).fst‖ < 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using hp_ball
          linarith
      · rintro ⟨⟨hp_ball, hp_lt⟩, hsub0⟩
        exact ⟨(mem_hypersurface_iff hm q p).mpr (Or.inl ⟨hp_ball, Or.inl (sub_eq_zero.mp hsub0)⟩),
          hp_ball, hp_lt⟩
    have hF_diff : DifferentiableAt ℝ (globalF hm q) (splitLastEquiv m y).fst :=
      ((contDiffOn_globalF hm hq_smooth).contDiffAt
        (Metric.isOpen_ball.mem_nhds hy_ball_and_F.1)).differentiableAt (by simp)
    have hfd_neg : HasFDerivAt φ_neg
        (splitSndCLM m - (fderiv ℝ (globalF hm q) (splitLastEquiv m y).fst).comp
          (splitFstCLM m)) y :=
      (splitSndCLM m).hasFDerivAt.sub
        (hF_diff.hasFDerivAt.comp y (splitFstCLM m).hasFDerivAt)
    have hnonzero :
        (splitSndCLM m - (fderiv ℝ (globalF hm q) (splitLastEquiv m y).fst).comp
          (splitFstCLM m)) (graphEmbed m 0 1) ≠ 0 := by
      simp [splitLastEquiv_graphEmbed]
    exact local_submersion_of_scalar hU_neg hyU_neg hφ_neg hZU_neg hfd_neg hnonzero

/-! ### Part 3: Explicit Smooth Embedding `S^m ↪ ℝ^{m+1}` onto `Σ` -/

/-- Explicit map $\mathbb{S}^m \to \mathbb{R}^{m+1}$ sending the open southern hemisphere $z < 0$
to the lower graph $(x, F(x))$ and fixing the closed northern hemisphere $z \ge 0$. -/
def sphereEmbeddingFun {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  if (splitLastEquiv m p.1).snd < 0 then
    graphEmbed m (splitLastEquiv m p.1).fst (globalF hm q (splitLastEquiv m p.1).fst)
  else
    p.1

/-- Definitional unfolding of `sphereEmbeddingFun`. -/
theorem sphereEmbeddingFun_def {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) :
    sphereEmbeddingFun hm q = fun p ↦
      if (splitLastEquiv m p.1).snd < 0 then
        graphEmbed m (splitLastEquiv m p.1).fst (globalF hm q (splitLastEquiv m p.1).fst)
      else p.1 := by rfl

/-- Pointwise evaluation of `sphereEmbeddingFun`. -/
theorem sphereEmbeddingFun_apply {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    sphereEmbeddingFun hm q p =
      if (splitLastEquiv m p.1).snd < 0 then
        graphEmbed m (splitLastEquiv m p.1).fst (globalF hm q (splitLastEquiv m p.1).fst)
      else p.1 := by rfl

/-- `sphereEmbeddingFun` preserves the horizontal projection `(splitLastEquiv m ·).fst`. -/
@[simp]
theorem splitLastEquiv_fst_sphereEmbeddingFun {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (splitLastEquiv m (sphereEmbeddingFun hm q p)).fst = (splitLastEquiv m p.1).fst := by
  rw [sphereEmbeddingFun_apply]; split_ifs <;> simp

private lemma sphere_fst_sq_add_snd_sq {m : ℕ}
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ‖(splitLastEquiv m p.1).fst‖ ^ 2 + (splitLastEquiv m p.1).snd ^ 2 = 1 := by
  have hp : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have h := norm_sq_eq_fst_add_snd p.1
  rw [hp, one_pow] at h; exact h.symm

private lemma sphere_fst_mem_ball_of_snd_ne_zero {m : ℕ}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hz : (splitLastEquiv m p.1).snd ≠ 0) :
    (splitLastEquiv m p.1).fst ∈ Metric.ball 0 1 := by
  have hsum := sphere_fst_sq_add_snd_sq p
  have hz_pos : 0 < (splitLastEquiv m p.1).snd ^ 2 := sq_pos_of_ne_zero hz
  have hx_lt : ‖(splitLastEquiv m p.1).fst‖ < 1 := by
    by_contra hge; push Not at hge; nlinarith [norm_nonneg (splitLastEquiv m p.1).fst]
  simpa [Metric.mem_ball, dist_zero_right] using hx_lt

private lemma sphere_snd_eq_hemisphereUpper_of_pos {m : ℕ}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hz : 0 < (splitLastEquiv m p.1).snd) :
    (splitLastEquiv m p.1).snd = hemisphereUpper m (splitLastEquiv m p.1).fst := by
  have hsum := sphere_fst_sq_add_snd_sq p
  have habs : |(splitLastEquiv m p.1).snd| =
      Real.sqrt (1 - ‖(splitLastEquiv m p.1).fst‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  rw [abs_of_pos hz] at habs; rw [hemisphereUpper_apply]; exact habs

private lemma sphere_snd_eq_hemisphereLower_of_neg {m : ℕ}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hz : (splitLastEquiv m p.1).snd < 0) :
    (splitLastEquiv m p.1).snd = hemisphereLower m (splitLastEquiv m p.1).fst := by
  have hsum := sphere_fst_sq_add_snd_sq p
  have habs : |(splitLastEquiv m p.1).snd| =
      Real.sqrt (1 - ‖(splitLastEquiv m p.1).fst‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  rw [abs_of_neg hz] at habs; rw [hemisphereLower_apply]; linarith

/-- On the open southern hemisphere $z < 0$, `sphereEmbeddingFun` evaluates to the lower graph
$(x, F(x))$. -/
theorem sphereEmbeddingFun_eq_graph_of_neg {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hneg : (splitLastEquiv m p.1).snd < 0) :
    sphereEmbeddingFun hm q p =
      graphEmbed m (splitLastEquiv m p.1).fst (globalF hm q (splitLastEquiv m p.1).fst) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hneg h

/-- On the closed northern hemisphere $z \ge 0$, `sphereEmbeddingFun` fixes `p`. -/
theorem sphereEmbeddingFun_eq_coe_of_nonneg {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hnn : 0 ≤ (splitLastEquiv m p.1).snd) :
    sphereEmbeddingFun hm q p = p.1 :=
  ite_eq_right_iff.mpr fun hneg ↦ absurd hneg (not_lt.mpr hnn)

/-- On the upper height collar $z > -7/25$, `sphereEmbeddingFun` equals `Subtype.val`. -/
theorem sphereEmbeddingFun_eq_coe_of_gt_collar {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hgt : -7 / 25 < (splitLastEquiv m p.1).snd) :
    sphereEmbeddingFun hm q p = p.1 := by
  rw [sphereEmbeddingFun_apply]
  split_ifs with hneg
  · have hx_closed : (splitLastEquiv m p.1).fst ∈ Metric.closedBall 0 1 :=
      Metric.ball_subset_closedBall (sphere_fst_mem_ball_of_snd_ne_zero hneg.ne)
    have hx_le : ‖(splitLastEquiv m p.1).fst‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_closed
    have hz_low := sphere_snd_eq_hemisphereLower_of_neg hneg
    have hnorm_gt := norm_gt_collar_of_hemisphereLower_gt hx_le (hz_low ▸ hgt)
    rw [globalF_eq_hemisphereLower_of_ge hm hq_smooth hq_bounds hx_closed hnorm_gt.le, ← hz_low,
      graphEmbed_splitLastEquiv]
  · rfl

/-- Every point in the image of `sphereEmbeddingFun` lies in `hypersurface hm q`. -/
theorem sphereEmbeddingFun_mem_hypersurface {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    sphereEmbeddingFun hm q p ∈ hypersurface hm q := by
  rw [sphereEmbeddingFun_apply]
  split_ifs with hneg
  · exact graphEmbed_globalF_mem_hypersurface hm q (sphere_fst_mem_ball_of_snd_ne_zero hneg.ne)
  · push Not at hneg
    have hsum := sphere_fst_sq_add_snd_sq p
    rcases eq_or_lt_of_le hneg with hz0 | hz_pos
    · have hx_sq : ‖(splitLastEquiv m p.1).fst‖ ^ 2 = 1 := by rw [← hz0] at hsum; linarith
      have hx1 : ‖(splitLastEquiv m p.1).fst‖ = 1 := by
        nlinarith [norm_nonneg (splitLastEquiv m p.1).fst]
      rw [← graphEmbed_splitLastEquiv p.1, ← hz0]
      exact graphEmbed_zero_mem_hypersurface hm q hx1
    · have hp_eq : p.1 = graphEmbed m (splitLastEquiv m p.1).fst
          (hemisphereUpper m (splitLastEquiv m p.1).fst) := by
        conv_lhs => rw [← graphEmbed_splitLastEquiv p.1]
        rw [sphere_snd_eq_hemisphereUpper_of_pos hz_pos]
      rw [hp_eq]
      exact graphEmbed_hemisphereUpper_mem_hypersurface hm q
        (sphere_fst_mem_ball_of_snd_ne_zero hz_pos.ne')

/-- The range of `sphereEmbeddingFun hm q` is `hypersurface hm q`. -/
theorem range_sphereEmbeddingFun {m : ℕ} (hm : 1 ≤ m) (q : ℝ → ℝ) :
    Set.range (sphereEmbeddingFun hm q) = hypersurface hm q := by
  apply Subset.antisymm
  · rintro _ ⟨p, rfl⟩; exact sphereEmbeddingFun_mem_hypersurface hm q p
  · intro y hy
    rcases (mem_hypersurface_iff hm q y).mp hy with ⟨hx, hF | hU⟩ | ⟨hx1, hz0⟩
    · have hnorm : ‖(splitLastEquiv m y).fst‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      have hnonneg : 0 ≤ 1 - ‖(splitLastEquiv m y).fst‖ ^ 2 := by
        nlinarith [norm_nonneg (splitLastEquiv m y).fst]
      have hp_mem : graphEmbed m (splitLastEquiv m y).fst
          (hemisphereLower m (splitLastEquiv m y).fst) ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖graphEmbed m (splitLastEquiv m y).fst
            (hemisphereLower m (splitLastEquiv m y).fst)‖ ^ 2 = 1 := by
          rw [norm_sq_graphEmbed, hemisphereLower_apply, neg_sq, Real.sq_sqrt hnonneg]; ring
        nlinarith [norm_nonneg (graphEmbed m (splitLastEquiv m y).fst
          (hemisphereLower m (splitLastEquiv m y).fst))]
      refine ⟨⟨_, hp_mem⟩, ?_⟩
      rw [sphereEmbeddingFun_eq_graph_of_neg hm q]
      · rw [splitLastEquiv_graphEmbed]
        change graphEmbed m (splitLastEquiv m y).fst
          (globalF hm q (splitLastEquiv m y).fst) = y
        rw [← hF, graphEmbed_splitLastEquiv]
      · rw [splitLastEquiv_graphEmbed]; exact hemisphereLower_neg_of_mem_ball hx
    · have hnorm : ‖(splitLastEquiv m y).fst‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      have hnonneg : 0 ≤ 1 - ‖(splitLastEquiv m y).fst‖ ^ 2 := by
        nlinarith [norm_nonneg (splitLastEquiv m y).fst]
      have hp_mem : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖y‖ ^ 2 = 1 := by
          rw [norm_sq_eq_fst_add_snd, hU, hemisphereUpper_apply, Real.sq_sqrt hnonneg]; ring
        nlinarith [norm_nonneg y]
      exact ⟨⟨y, hp_mem⟩, sphereEmbeddingFun_eq_coe_of_nonneg hm q
        (hU.symm ▸ hemisphereUpper_nonneg _)⟩
    · have hp_mem : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖y‖ ^ 2 = 1 := by rw [norm_sq_eq_fst_add_snd, hx1, hz0]; norm_num
        nlinarith [norm_nonneg y]
      exact ⟨⟨y, hp_mem⟩, sphereEmbeddingFun_eq_coe_of_nonneg hm q (by linarith)⟩

private lemma sphereEmbeddingFun_ne_of_neg_of_pos {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {p₁ p₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hneg : (splitLastEquiv m p₁.1).snd < 0) (hpos : 0 < (splitLastEquiv m p₂.1).snd) :
    sphereEmbeddingFun hm q p₁ ≠ sphereEmbeddingFun hm q p₂ := by
  intro heq
  have hfst : (splitLastEquiv m p₁.1).fst = (splitLastEquiv m p₂.1).fst := by
    have h1 := splitLastEquiv_fst_sphereEmbeddingFun hm q p₁
    have h2 := splitLastEquiv_fst_sphereEmbeddingFun hm q p₂
    rw [heq] at h1; exact h1.symm.trans h2
  have hx_ball := sphere_fst_mem_ball_of_snd_ne_zero hneg.ne
  have hlt_FU := globalF_lt_hemisphereUpper hm hq_smooth hq_bounds hx_ball
  have hz2_up := sphere_snd_eq_hemisphereUpper_of_pos hpos
  have he1 := sphereEmbeddingFun_eq_graph_of_neg hm q hneg
  have he2 : sphereEmbeddingFun hm q p₂ =
      graphEmbed m (splitLastEquiv m p₁.1).fst
        (hemisphereUpper m (splitLastEquiv m p₁.1).fst) := by
    rw [sphereEmbeddingFun_eq_coe_of_nonneg hm q hpos.le]
    conv_lhs => rw [← graphEmbed_splitLastEquiv p₂.1]
    rw [hz2_up, ← hfst]
  rw [he1, he2, graphEmbed_eq_iff] at heq
  linarith [heq.2]

/-- `sphereEmbeddingFun hm q` is injective. -/
theorem injective_sphereEmbeddingFun {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    Function.Injective (sphereEmbeddingFun hm q) := by
  intro p₁ p₂ heq
  have hfst : (splitLastEquiv m p₁.1).fst = (splitLastEquiv m p₂.1).fst := by
    have h1 := splitLastEquiv_fst_sphereEmbeddingFun hm q p₁
    have h2 := splitLastEquiv_fst_sphereEmbeddingFun hm q p₂
    rw [heq] at h1; exact h1.symm.trans h2
  have hsum₁ := sphere_fst_sq_add_snd_sq p₁
  have hsum₂ := sphere_fst_sq_add_snd_sq p₂
  rw [← hfst] at hsum₂
  have hz_sq : (splitLastEquiv m p₁.1).snd ^ 2 = (splitLastEquiv m p₂.1).snd ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq with hz_eq | hz_neg
  · apply Subtype.ext
    rw [← graphEmbed_splitLastEquiv p₁.1, ← graphEmbed_splitLastEquiv p₂.1, hfst, hz_eq]
  · by_cases hz1_zero : (splitLastEquiv m p₁.1).snd = 0
    · have hz2_zero : (splitLastEquiv m p₂.1).snd = 0 := by linarith
      apply Subtype.ext
      rw [← graphEmbed_splitLastEquiv p₁.1, ← graphEmbed_splitLastEquiv p₂.1, hfst, hz1_zero,
        hz2_zero]
    · rcases lt_or_gt_of_ne hz1_zero with hz1_lt | hz1_gt
      · exact False.elim (sphereEmbeddingFun_ne_of_neg_of_pos hm hq_smooth hq_bounds
          hz1_lt (by linarith) heq)
      · exact False.elim (sphereEmbeddingFun_ne_of_neg_of_pos hm hq_smooth hq_bounds
          (p₁ := p₂) (p₂ := p₁) (by linarith) hz1_gt heq.symm)

/-- `sphereEmbeddingFun hm q` is $C^\infty$ on the unit sphere $\mathbb{S}^m$. -/
theorem contMDiff_sphereEmbeddingFun {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ (sphereEmbeddingFun hm q) := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1))) :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)).of_le le_top
  intro p
  by_cases hgt : -7 / 25 < (splitLastEquiv m p.1).snd
  · have hopen : IsOpen { y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        -7 / 25 < (splitLastEquiv m y.1).snd } :=
      isOpen_lt continuous_const ((splitSndCLM m).continuous.comp continuous_subtype_val)
    have hev : sphereEmbeddingFun hm q =ᶠ[𝓝 p]
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
          EuclideanSpace ℝ (Fin (m + 1))) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact sphereEmbeddingFun_eq_coe_of_gt_collar hm hq_smooth hq_bounds hy
    exact (hcoe p).congr_of_eventuallyEq hev
  · push Not at hgt
    have hneg : (splitLastEquiv m p.1).snd < 0 := by linarith
    have hopen : IsOpen { y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        (splitLastEquiv m y.1).snd < 0 } :=
      isOpen_lt ((splitSndCLM m).continuous.comp continuous_subtype_val) continuous_const
    let proj : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin m) := fun y ↦ splitFstCLM m y.1
    let g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun x ↦ graphEmbedCLM m (x, globalF hm q x)
    have hev : sphereEmbeddingFun hm q =ᶠ[𝓝 p] g ∘ proj := by
      filter_upwards [hopen.mem_nhds hneg] with y hy
      simp only [Function.comp_apply, g, proj, graphEmbedCLM_apply, splitFstCLM_apply]
      exact sphereEmbeddingFun_eq_graph_of_neg hm q hy
    have hx_ball : proj p ∈ Metric.ball 0 1 := sphere_fst_mem_ball_of_snd_ne_zero hneg.ne
    have hg : ContDiffAt ℝ ∞ g (proj p) :=
      (graphEmbedCLM m).contDiff.contDiffAt.comp (proj p)
        (contDiffAt_id.prodMk
          ((contDiffOn_globalF hm hq_smooth).contDiffAt (Metric.isOpen_ball.mem_nhds hx_ball)))
    have hproj : ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ proj :=
      (splitFstCLM m).contDiff.contMDiff.comp hcoe
    exact (hg.contMDiffAt.comp p (hproj p)).congr_of_eventuallyEq hev

/-- The differential of `sphereEmbeddingFun hm q` is injective at every point of $\mathbb{S}^m$. -/
theorem injective_mvfderiv_sphereEmbeddingFun {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Function.Injective (mvfderiv (𝓡 m) (sphereEmbeddingFun hm q) p) := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_cases hgt : -7 / 25 < (splitLastEquiv m p.1).snd
  · have hopen : IsOpen { y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        -7 / 25 < (splitLastEquiv m y.1).snd } :=
      isOpen_lt continuous_const ((splitSndCLM m).continuous.comp continuous_subtype_val)
    have hev : sphereEmbeddingFun hm q =ᶠ[𝓝 p]
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
          EuclideanSpace ℝ (Fin (m + 1))) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact sphereEmbeddingFun_eq_coe_of_gt_collar hm hq_smooth hq_bounds hy
    rw [Filter.EventuallyEq.mvfderiv_eq hev] at hv
    exact (map_eq_zero_iff _ (injective_mvfderiv_subtypeVal_sphere p)).mp hv
  · push Not at hgt
    have hneg : (splitLastEquiv m p.1).snd < 0 := by linarith
    have hcomp_eq : splitFstCLM m ∘ sphereEmbeddingFun hm q =
        splitFstCLM m ∘ (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
          EuclideanSpace ℝ (Fin (m + 1))) :=
      funext (splitLastEquiv_fst_sphereEmbeddingFun hm q)
    have hmd_emb : MDifferentiableAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
        (sphereEmbeddingFun hm q) p :=
      ((contMDiff_sphereEmbeddingFun hm hq_smooth hq_bounds p).of_le (by simp)).mdifferentiableAt
        one_ne_zero
    have hmd_coe : MDifferentiableAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
          EuclideanSpace ℝ (Fin (m + 1))) p :=
      (((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)).of_le
        (le_top : (1 : ℕ∞ω) ≤ ω)) p).mdifferentiableAt one_ne_zero
    have hlhs := TauCeti.mvfderiv_comp_hasFDerivAt (splitFstCLM m).hasFDerivAt hmd_emb v
    have hrhs := TauCeti.mvfderiv_comp_hasFDerivAt (splitFstCLM m).hasFDerivAt hmd_coe v
    let w := mvfderiv (𝓡 m)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1))) p v
    have hw_fst : (splitLastEquiv m w).fst = 0 := by
      change splitFstCLM m w = 0
      rw [← hrhs, ← hcomp_eq, hlhs, hv, map_zero]
    have hw_eq : w = graphEmbed m 0 (splitLastEquiv m w).snd := by
      conv_lhs => rw [← graphEmbed_splitLastEquiv w, hw_fst]
    have horth := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p v
    change inner ℝ p.1 w = 0 at horth
    rw [← graphEmbed_splitLastEquiv p.1, hw_eq, inner_graphEmbed, inner_zero_right, zero_add]
      at horth
    have hw_snd : (splitLastEquiv m w).snd = 0 :=
      (mul_eq_zero.mp horth).resolve_left hneg.ne
    have hw_zero : w = 0 := by
      rw [hw_eq, hw_snd, ← graphEmbedCLM_apply m (0, 0)]; exact map_zero _
    exact (map_eq_zero_iff _ (injective_mvfderiv_subtypeVal_sphere p)).mp hw_zero

/-- `sphereEmbeddingFun hm q` is a $C^\infty$ smooth embedding of $\mathbb{S}^m$ into
$\mathbb{R}^{m+1}$. -/
theorem isSmoothEmbedding_sphereEmbeddingFun {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    Manifold.IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (sphereEmbeddingFun hm q) := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcont := contMDiff_sphereEmbeddingFun hm hq_smooth hq_bounds
  have himm := hcont.isImmersion_of_injective_mfderiv (by simp)
    (injective_mvfderiv_sphereEmbeddingFun hm hq_smooth hq_bounds)
  exact ⟨himm, (hcont.continuous.isClosedEmbedding
    (injective_sphereEmbeddingFun hm hq_smooth hq_bounds)).isEmbedding⟩

/-- `hypersurface hm q` is compact in $\mathbb{R}^{m+1}$. -/
theorem isCompact_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    IsCompact (hypersurface hm q) := by
  rw [← range_sphereEmbeddingFun hm q]
  exact isCompact_range (contMDiff_sphereEmbeddingFun hm hq_smooth hq_bounds).continuous

/-- `hypersurface hm q` is closed in $\mathbb{R}^{m+1}$. -/
theorem isClosed_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    IsClosed (hypersurface hm q) :=
  (isCompact_hypersurface hm hq_smooth hq_bounds).isClosed

/-! ### Part 4: Manifold Structure on `Σ`, Diffeomorphism to `S^m`, and Induced Metric -/

/-- Homeomorphism from the unit sphere $\mathbb{S}^m$ onto `hypersurface hm q` induced by
`sphereEmbeddingFun hm q`. -/
def sphereToHypersurfaceHomeo {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₜ hypersurface hm q :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun p ↦ ⟨sphereEmbeddingFun hm q p, sphereEmbeddingFun_mem_hypersurface hm q p⟩)
      ⟨fun _ _ h ↦ injective_sphereEmbeddingFun hm hq_smooth hq_bounds (congrArg Subtype.val h),
        fun y ↦ by
          have hy : y.1 ∈ Set.range (sphereEmbeddingFun hm q) := by
            rw [range_sphereEmbeddingFun]; exact y.2
          obtain ⟨p, hp⟩ := hy
          exact ⟨p, Subtype.ext hp⟩⟩)
    ((contMDiff_sphereEmbeddingFun hm hq_smooth hq_bounds).continuous.subtype_mk _)

/-- Underlying ambient point of `sphereToHypersurfaceHomeo`. -/
@[simp]
theorem coe_sphereToHypersurfaceHomeo_apply {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (sphereToHypersurfaceHomeo hm hq_smooth hq_bounds p : EuclideanSpace ℝ (Fin (m + 1))) =
      sphereEmbeddingFun hm q p := by rfl

/-- Charted space structure on `hypersurface hm q` pulled back from $\mathbb{S}^m$ along
`(sphereToHypersurfaceHomeo hm hq_smooth hq_bounds).symm`. -/
@[instance_reducible]
def hypersurfaceChartedSpace {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    ChartedSpace (EuclideanSpace ℝ (Fin m)) (hypersurface hm q) :=
  (sphereToHypersurfaceHomeo hm hq_smooth hq_bounds).symm.pullbackChartedSpace

/-- `hypersurface hm q` equipped with `hypersurfaceChartedSpace` is a $C^\infty$ smooth manifold
modeled on `𝓡 m`. -/
theorem hypersurfaceIsManifold {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    IsManifold (𝓡 m) ∞ (hypersurface hm q) :=
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (sphereToHypersurfaceHomeo hm hq_smooth hq_bounds).symm.pullback_isManifold (𝓡 m) ∞

/-- Smooth $C^\infty$ diffeomorphism from `hypersurface hm q` onto the round unit sphere
$\mathbb{S}^m$. -/
def hypersurfaceDiffeomorphSphere {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    hypersurface hm q ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  (sphereToHypersurfaceHomeo hm hq_smooth hq_bounds).symm.pullbackDiffeomorph (𝓡 m) ∞

/-- Underlying map of `hypersurfaceDiffeomorphSphere`. -/
@[simp]
theorem coe_hypersurfaceDiffeomorphSphere {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    ⇑(hypersurfaceDiffeomorphSphere hm hq_smooth hq_bounds) =
      ⇑(sphereToHypersurfaceHomeo hm hq_smooth hq_bounds).symm := by
  intro _
  rw [hypersurfaceDiffeomorphSphere, Homeomorph.coe_pullbackDiffeomorph]

/-- Underlying map of `(hypersurfaceDiffeomorphSphere hm hq_smooth hq_bounds).symm`. -/
@[simp]
theorem coe_hypersurfaceDiffeomorphSphere_symm {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    ⇑(hypersurfaceDiffeomorphSphere hm hq_smooth hq_bounds).symm =
      ⇑(sphereToHypersurfaceHomeo hm hq_smooth hq_bounds) := by
  intro _
  rw [hypersurfaceDiffeomorphSphere, Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.symm_symm]

/-- Ambient evaluation of `(hypersurfaceDiffeomorphSphere hm hq_smooth hq_bounds).symm`. -/
theorem coe_hypersurfaceDiffeomorphSphere_symm_apply {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    ((hypersurfaceDiffeomorphSphere hm hq_smooth hq_bounds).symm p :
      EuclideanSpace ℝ (Fin (m + 1))) = sphereEmbeddingFun hm q p := by
  intro _
  rw [coe_hypersurfaceDiffeomorphSphere_symm, coe_sphereToHypersurfaceHomeo_apply]

/-- The ambient inclusion `Subtype.val : hypersurface hm q → ℝ^{m+1}` is a $C^\infty$ smooth
embedding. -/
theorem isSmoothEmbedding_subtypeVal_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    Manifold.IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (Subtype.val : hypersurface hm q → EuclideanSpace ℝ (Fin (m + 1))) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  by
    rw [← TauCeti.isSmoothEmbedding_comp_diffeomorph_iff
      (hypersurfaceDiffeomorphSphere hm hq_smooth hq_bounds).symm]
    have hfun : (Subtype.val : hypersurface hm q → EuclideanSpace ℝ (Fin (m + 1))) ∘
        ⇑(hypersurfaceDiffeomorphSphere hm hq_smooth hq_bounds).symm = sphereEmbeddingFun hm q :=
      funext (coe_hypersurfaceDiffeomorphSphere_symm_apply hm hq_smooth hq_bounds)
    rw [hfun]
    exact isSmoothEmbedding_sphereEmbeddingFun hm hq_smooth hq_bounds

/-- The ambient inclusion `Subtype.val : hypersurface hm q → ℝ^{m+1}` is $C^\infty$. -/
theorem contMDiff_subtypeVal_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (Subtype.val : hypersurface hm q → EuclideanSpace ℝ (Fin (m + 1))) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  (isSmoothEmbedding_subtypeVal_hypersurface hm hq_smooth hq_bounds).contMDiff

/-- The differential of `Subtype.val : hypersurface hm q → ℝ^{m+1}` is injective at every point. -/
theorem injective_mvfderiv_subtypeVal_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    ∀ x : hypersurface hm q,
      Function.Injective
        (mvfderiv (𝓡 m) (Subtype.val : hypersurface hm q → EuclideanSpace ℝ (Fin (m + 1))) x) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  fun x ↦ ((contMDiff_subtypeVal_hypersurface hm hq_smooth hq_bounds).contMDiffOn
    (s := Set.univ).isImmersionAt_iff_injective_mfderiv isOpen_univ (mem_univ x) (by simp)).mp
    (TauCeti.isImmersion_iff_forall_isImmersionAt.mp
      (isSmoothEmbedding_subtypeVal_hypersurface hm hq_smooth hq_bounds).isImmersion x)

/-- Smooth Riemannian metric $g$ on `hypersurface hm q` induced from the ambient Euclidean metric
on $\mathbb{R}^{m+1}$. -/
def hypersurfaceMetric {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun x : hypersurface hm q ↦ TangentSpace (𝓡 m) x) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  TauCeti.inducedRiemannianMetric (n := ∞)
    (Subtype.val : hypersurface hm q → EuclideanSpace ℝ (Fin (m + 1)))
    (by simpa using contMDiff_subtypeVal_hypersurface hm hq_smooth hq_bounds)
    (injective_mvfderiv_subtypeVal_hypersurface hm hq_smooth hq_bounds)

/-- Inner product formula for `hypersurfaceMetric`. -/
theorem hypersurfaceMetric_inner {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (x : hypersurface hm q) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ∀ v w : TangentSpace (𝓡 m) x,
      (hypersurfaceMetric hm hq_smooth hq_bounds).inner x v w =
        inner ℝ
          (mvfderiv (𝓡 m) (Subtype.val : hypersurface hm q → EuclideanSpace ℝ (Fin (m + 1))) x v)
          (mvfderiv (𝓡 m) (Subtype.val : hypersurface hm q → EuclideanSpace ℝ (Fin (m + 1))) x w) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  fun v w ↦ TauCeti.inducedRiemannianMetric_inner _ _ _ x v w

/-- Inner product formula on `TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)`. -/
theorem inner_withMetric_hypersurfaceMetric {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ∀ (z : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds))
      (v w : TangentSpace (𝓡 m) z),
      inner ℝ v w =
        inner ℝ
          (mvfderiv (𝓡 m)
            (fun y : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) ↦
              (y.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) z v)
          (mvfderiv (𝓡 m)
            (fun y : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) ↦
              (y.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) z w) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  fun z v w ↦ by
    rw [TauCeti.WithMetric.inner_def, hypersurfaceMetric_inner hm hq_smooth hq_bounds]
    have hcomp :
        (fun y : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) ↦
          (y.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) =
        (Subtype.val : hypersurface hm q → EuclideanSpace ℝ (Fin (m + 1))) ∘
          TauCeti.WithMetric.ofWithMetric := rfl
    rw [hcomp, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]

/-- The ambient inclusion of `WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)` into
$\mathbb{R}^{m+1}$ is a $C^\infty$ isometric embedding. -/
theorem isIsometricEmbedding_withMetric_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    TauCeti.IsIsometricEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (fun z : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) ↦
        (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  by
    rw [TauCeti.isIsometricEmbedding_iff]
    refine ⟨?_, fun z v w ↦ ?_⟩
    · have h := TauCeti.isSmoothEmbedding_comp_diffeomorph
        (TauCeti.WithMetric.diffeomorph (hypersurfaceMetric hm hq_smooth hq_bounds) ∞)
        (isSmoothEmbedding_subtypeVal_hypersurface hm hq_smooth hq_bounds)
      rwa [TauCeti.WithMetric.coe_diffeomorph] at h
    · rw [TauCeti.inner_mfderiv_eq_inner_mvfderiv,
        inner_withMetric_hypersurfaceMetric hm hq_smooth hq_bounds]

/-- `WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)` is compact. -/
theorem compactSpace_withMetric_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    CompactSpace (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  have _ : CompactSpace (hypersurface hm q) :=
    isCompact_iff_compactSpace.mp (isCompact_hypersurface hm hq_smooth hq_bounds)
  inferInstance

/-- `WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)` is a Hausdorff ($T_2$) space. -/
theorem t2Space_withMetric_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    T2Space (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  (TauCeti.WithMetric.homeomorph (hypersurfaceMetric hm hq_smooth hq_bounds)).symm.t2Space

/-- `WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)` is a regular Hausdorff ($T_3$) space.
-/
theorem t3Space_withMetric_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    T3Space (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  (TauCeti.WithMetric.homeomorph (hypersurfaceMetric hm hq_smooth hq_bounds)).symm.t3Space

/-- `WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)` is connected for $m \ge 1$. -/
theorem connectedSpace_withMetric_hypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ConnectedSpace (TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  by
    have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have _ : NeZero m := ⟨by omega⟩
    have _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      TauCeti.connectedSpace_sphere m
    let e := (sphereToHypersurfaceHomeo hm hq_smooth hq_bounds).trans
      (TauCeti.WithMetric.homeomorph (hypersurfaceMetric hm hq_smooth hq_bounds)).symm
    exact e.surjective.connectedSpace e.continuous

/-! ### Part 5: Local Riemannian Isometries onto the Lower Graph and Upper Sphere Collar -/

private lemma isLocalRiemannianIsometry_of_comp_isIsometricEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {n : ℕ} {f : M → EuclideanSpace ℝ (Fin n)} {g : N → EuclideanSpace ℝ (Fin n)} {φ : M → N}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hf : TauCeti.IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f)
    (hg : TauCeti.IsIsometricEmbedding J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
    (hcomp : g ∘ φ = f) :
    TauCeti.IsLocalRiemannianIsometry I J φ := by
  have hφ_smooth : ContMDiff I J ∞ φ := by
    rw [hg.isSmoothEmbedding.contMDiff_iff_comp, hcomp]; exact hf.contMDiff
  have hinner : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J φ x v) (mfderiv I J φ x w) = inner ℝ v w := by
    intro x v w
    have hφ_md : MDifferentiableAt I J φ x :=
      ((hφ_smooth x).of_le (by simp)).mdifferentiableAt one_ne_zero
    have hg_md : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g (φ x) :=
      hg.isIsometricImmersion.mdifferentiableAt (by simp) (φ x)
    rw [← hg.inner_mfderiv (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w)]
    have hchain : (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g (φ x)).comp (mfderiv I J φ x) =
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x := by
      rw [← mfderiv_comp x hg_md hφ_md, hcomp]
    change inner ℝ (((mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g (φ x)).comp (mfderiv I J φ x)) v)
      (((mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g (φ x)).comp (mfderiv I J φ x)) w) = _
    rw [hchain]; exact hf.inner_mfderiv x v w
  refine { contMDiff := hφ_smooth, isInvertible_mfderiv := fun x ↦ ?_, inner_mfderiv := hinner }
  let L := mfderiv I J φ x
  have hinj : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv0 : inner ℝ v v = 0 := by
      rw [← hinner x v v]
      change inner ℝ (L.toLinearMap v) (L.toLinearMap v) = 0
      rw [hv, inner_zero_left]
    exact inner_self_eq_zero.mp hv0
  have hfinrank : Module.finrank ℝ (TangentSpace I x) =
      Module.finrank ℝ (TangentSpace J (φ x)) := hdim
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
  let e : TangentSpace I x ≃L[ℝ] TangentSpace J (φ x) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have heL : (e : TangentSpace I x →L[ℝ] TangentSpace J (φ x)) = mfderiv I J φ x := by ext v; rfl
  rw [← heL]; exact ContinuousLinearMap.isInvertible_equiv

/-- Open unit ball $B^m \subset \mathbb{R}^m$ packaged as `TopologicalSpace.Opens`. -/
abbrev unitBallOpens (m : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Parameterization of the lower graph region of $(\Sigma, g)$ by the open unit ball equipped
with `graphMetric (unitBallOpens m) (globalF hm q) (contDiffOn_globalF hm hq_smooth)`. -/
def lowerGraphToHypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    TauCeti.WithMetric (graphMetric (unitBallOpens m) (globalF hm q)
        (contDiffOn_globalF hm hq_smooth)) →
      TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  fun x ↦ TauCeti.WithMetric.toWithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)
    ⟨graphEmbed m x.ofWithMetric.1 (globalF hm q x.ofWithMetric.1),
      graphEmbed_globalF_mem_hypersurface hm q x.ofWithMetric.2⟩

/-- Definitional unfolding of `lowerGraphToHypersurface`. -/
theorem lowerGraphToHypersurface_def {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    lowerGraphToHypersurface hm hq_smooth hq_bounds = fun x ↦
      TauCeti.WithMetric.toWithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)
        ⟨graphEmbed m x.ofWithMetric.1 (globalF hm q x.ofWithMetric.1),
          graphEmbed_globalF_mem_hypersurface hm q x.ofWithMetric.2⟩ := by
  intros; rfl

/-- Ambient coordinates of `lowerGraphToHypersurface`. -/
@[simp]
theorem coe_ofWithMetric_lowerGraphToHypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (x : TauCeti.WithMetric (graphMetric (unitBallOpens m) (globalF hm q)
      (contDiffOn_globalF hm hq_smooth))) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ((lowerGraphToHypersurface hm hq_smooth hq_bounds x).ofWithMetric :
      EuclideanSpace ℝ (Fin (m + 1))) =
      graphEmbed m x.ofWithMetric.1 (globalF hm q x.ofWithMetric.1) := by
  intros; rfl

/-- `lowerGraphToHypersurface` is injective. -/
theorem injective_lowerGraphToHypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    Function.Injective (lowerGraphToHypersurface hm hq_smooth hq_bounds) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  fun _ _ hxy ↦ by
    have hamb := congrArg (fun z ↦ (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) hxy
    rw [coe_ofWithMetric_lowerGraphToHypersurface, coe_ofWithMetric_lowerGraphToHypersurface,
      graphEmbed_eq_iff] at hamb
    exact TauCeti.WithMetric.ofWithMetric_injective (Subtype.ext hamb.1)

/-- `lowerGraphToHypersurface` is a smooth local Riemannian isometry from the graph metric on
$B^m$ into $(\Sigma, g)$. -/
theorem isLocalRiemannianIsometry_lowerGraphToHypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 m)
      (lowerGraphToHypersurface hm hq_smooth hq_bounds) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  by
    have hcomp :
        (fun z : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) ↦
          (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) ∘
          lowerGraphToHypersurface hm hq_smooth hq_bounds =
        graphMapWithMetric (U := unitBallOpens m) (contDiffOn_globalF hm hq_smooth) := by
      funext x
      rw [Function.comp_apply, coe_ofWithMetric_lowerGraphToHypersurface, graphMapWithMetric_apply]
    exact isLocalRiemannianIsometry_of_comp_isIsometricEmbedding rfl
      (isIsometricImmersion_graphMapWithMetric (contDiffOn_globalF hm hq_smooth))
      (isIsometricEmbedding_withMetric_hypersurface hm hq_smooth hq_bounds) hcomp

/-- Open upper height collar $\{p \in \mathbb{S}^m : z > -7/25\}$ of the unit sphere packaged as
`TopologicalSpace.Opens`. -/
def upperCollarSphereOpens (m : ℕ) :
    TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  ⟨{ p | -7 / 25 < (splitLastEquiv m p.1).snd },
    isOpen_lt continuous_const ((splitSndCLM m).continuous.comp continuous_subtype_val)⟩

/-- Membership in `upperCollarSphereOpens m`. -/
@[simp]
theorem mem_upperCollarSphereOpens_iff {m : ℕ}
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    p ∈ upperCollarSphereOpens m ↔ -7 / 25 < (splitLastEquiv m p.1).snd := by rfl

/-- The open-submanifold inclusion of `upperCollarSphereOpens m` into the round unit sphere
$\mathbb{S}^m$ is a smooth local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_upperCollarVal (m : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    TauCeti.IsLocalRiemannianIsometry (𝓡 m) (𝓡 m)
      (Subtype.val : upperCollarSphereOpens m →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  { contMDiff := contMDiff_subtype_val
    isInvertible_mfderiv := fun x ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val]
      exact ContinuousLinearMap.isInvertible_equiv
    inner_mfderiv := fun x v w ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.inner_tangentSpace_open]
      rfl }

/-- Inclusion of the upper spherical collar `upperCollarSphereOpens m` into $(\Sigma, g)$. -/
def upperCollarToHypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    upperCollarSphereOpens m →
      TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  fun p ↦ TauCeti.WithMetric.toWithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)
    (sphereToHypersurfaceHomeo hm hq_smooth hq_bounds p.1)

/-- Definitional unfolding of `upperCollarToHypersurface`. -/
theorem upperCollarToHypersurface_def {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    upperCollarToHypersurface hm hq_smooth hq_bounds = fun p ↦
      TauCeti.WithMetric.toWithMetric (hypersurfaceMetric hm hq_smooth hq_bounds)
        (sphereToHypersurfaceHomeo hm hq_smooth hq_bounds p.1) := by
  intros; rfl

/-- Ambient coordinates of `upperCollarToHypersurface`: on the upper collar $z > -7/25$, the map
into $\Sigma$ preserves ambient coordinates in $\mathbb{R}^{m+1}$. -/
@[simp]
theorem coe_ofWithMetric_upperCollarToHypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (p : upperCollarSphereOpens m) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ((upperCollarToHypersurface hm hq_smooth hq_bounds p).ofWithMetric :
      EuclideanSpace ℝ (Fin (m + 1))) = (p.1 : EuclideanSpace ℝ (Fin (m + 1))) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  sphereEmbeddingFun_eq_coe_of_gt_collar hm hq_smooth hq_bounds p.2

/-- `upperCollarToHypersurface` is injective. -/
theorem injective_upperCollarToHypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    Function.Injective (upperCollarToHypersurface hm hq_smooth hq_bounds) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  fun _ _ hp ↦ by
    have hamb := congrArg (fun z ↦ (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) hp
    rw [coe_ofWithMetric_upperCollarToHypersurface, coe_ofWithMetric_upperCollarToHypersurface]
      at hamb
    exact Subtype.ext (Subtype.ext hamb)

/-- `upperCollarToHypersurface` is a smooth local Riemannian isometry from the round upper collar
on $\mathbb{S}^m$ into $(\Sigma, g)$. -/
theorem isLocalRiemannianIsometry_upperCollarToHypersurface {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    TauCeti.IsLocalRiemannianIsometry (𝓡 m) (𝓡 m)
      (upperCollarToHypersurface hm hq_smooth hq_bounds) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  by
    have himm_val : TauCeti.IsIsometricImmersion (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        (fun p : upperCollarSphereOpens m ↦ (p.1 : EuclideanSpace ℝ (Fin (m + 1)))) :=
      ((TauCeti.isIsometricEmbedding_coe_sphere_euclideanSpace m).of_le
        le_top).isIsometricImmersion.comp
        (isLocalRiemannianIsometry_upperCollarVal m).isIsometricImmersion (by simp)
    have hcomp :
        (fun z : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds) ↦
          (z.ofWithMetric : EuclideanSpace ℝ (Fin (m + 1)))) ∘
          upperCollarToHypersurface hm hq_smooth hq_bounds =
        fun p : upperCollarSphereOpens m ↦ (p.1 : EuclideanSpace ℝ (Fin (m + 1))) :=
      funext (coe_ofWithMetric_upperCollarToHypersurface hm hq_smooth hq_bounds)
    exact isLocalRiemannianIsometry_of_comp_isIsometricEmbedding rfl himm_val
      (isIsometricEmbedding_withMetric_hypersurface hm hq_smooth hq_bounds) hcomp

/-- Every point of $(\Sigma, g)$ outside the range of `lowerGraphToHypersurface` lies in the range
of `upperCollarToHypersurface`. -/
theorem notMem_range_lowerGraph_imp_mem_range_upperCollar {m : ℕ} (hm : 1 ≤ m) {q : ℝ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q) (hq_bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1) :
    let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
    let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
    ∀ z : TauCeti.WithMetric (hypersurfaceMetric hm hq_smooth hq_bounds),
      z ∉ Set.range (lowerGraphToHypersurface hm hq_smooth hq_bounds) →
        z ∈ Set.range (upperCollarToHypersurface hm hq_smooth hq_bounds) :=
  let _ := hypersurfaceChartedSpace hm hq_smooth hq_bounds
  let _ := hypersurfaceIsManifold hm hq_smooth hq_bounds
  fun z hz_not ↦ by
    have hupper : ‖z.ofWithMetric.1‖ = 1 ∧ 0 ≤ (splitLastEquiv m z.ofWithMetric.1).snd := by
      rcases (mem_hypersurface_iff hm q z.ofWithMetric.1).mp z.ofWithMetric.2 with
        ⟨hx_ball, hF | hU⟩ | ⟨hx1, hz0⟩
      · exfalso; apply hz_not
        let x₀ : TauCeti.WithMetric (graphMetric (unitBallOpens m) (globalF hm q)
            (contDiffOn_globalF hm hq_smooth)) :=
          TauCeti.WithMetric.toWithMetric _ ⟨(splitLastEquiv m z.ofWithMetric.1).fst, hx_ball⟩
        refine ⟨x₀, TauCeti.WithMetric.ofWithMetric_injective (Subtype.ext ?_)⟩
        change graphEmbed m (splitLastEquiv m z.ofWithMetric.1).fst
          (globalF hm q (splitLastEquiv m z.ofWithMetric.1).fst) = z.ofWithMetric.1
        rw [← hF, graphEmbed_splitLastEquiv]
      · have hnorm : ‖(splitLastEquiv m z.ofWithMetric.1).fst‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hx_ball
        have hnonneg : 0 ≤ 1 - ‖(splitLastEquiv m z.ofWithMetric.1).fst‖ ^ 2 := by
          nlinarith [norm_nonneg (splitLastEquiv m z.ofWithMetric.1).fst]
        have hsq : ‖z.ofWithMetric.1‖ ^ 2 = 1 := by
          rw [norm_sq_eq_fst_add_snd, hU, hemisphereUpper_apply, Real.sq_sqrt hnonneg]; ring
        exact ⟨by nlinarith [norm_nonneg z.ofWithMetric.1],
          hU.symm ▸ hemisphereUpper_nonneg _⟩
      · have hsq : ‖z.ofWithMetric.1‖ ^ 2 = 1 := by
          rw [norm_sq_eq_fst_add_snd, hx1, hz0]; norm_num
        exact ⟨by nlinarith [norm_nonneg z.ofWithMetric.1], hz0.ge⟩
    let p : upperCollarSphereOpens m :=
      ⟨⟨z.ofWithMetric.1, mem_sphere_zero_iff_norm.mpr hupper.1⟩,
        (mem_upperCollarSphereOpens_iff _).mpr (by linarith [hupper.2])⟩
    exact ⟨p, TauCeti.WithMetric.ofWithMetric_injective
      (Subtype.ext (coe_ofWithMetric_upperCollarToHypersurface hm hq_smooth hq_bounds p))⟩

end Papers.arxiv_2609_27898

end
