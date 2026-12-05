module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Santilli,
"When all parallel sets of a C^1-hypersurface are nowhere C^1-regular",
arXiv:2604.26764 (v1), https://arxiv.org/abs/2604.26764.
Original paper copyright (c) 2026 Mario Santilli, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2604.26764/README.md.
-/

public import Papers.arxiv_2604_26764.ConvexGenericity
public import Papers.arxiv_2604_26764.GraphicalExample

import Papers.arxiv_2604_26764.Hypersurface
import Papers.arxiv_2604_26764.MainTheorem

/-!
# Nowhere $C^1$-Regular Parallel Sets of $C^1$-Graphs and Generic $C^1$-Regular Convex Bodies

This module proves in Lean with standard axioms the main corollaries and introductory theorems of
Mario Santilli, *When all parallel sets of a $C^1$-hypersurface are nowhere $C^1$-regular*
(`arXiv:2604.26764v1`), together with explicit non-vacuity witnesses:

- **Nowhere $C^1$-regular parallel sets of $C^1$-graphs ($2 \le n$)**:
  `exists_hasInnerUniformBallCondition_of_isC1Hypersurface_inter_parallelSet_graph`
  reduces any $C^1$-regular open slice $U \cap \delta_\Sigma^{-1}(r)$ ($r > 0$) of a $C^1$ graph
  $\Sigma = \mathrm{hypersurfaceGraph}(f)$ to the inner uniform ball condition on a nonempty open
  subset of $\Sigma$ for either `strictEpigraph` or `strictHypograph`. Combining this reduction with
  `nowhereRegularGraphFun` yields
  `not_isC1Hypersurface_inter_parallelSet_nowhereRegularGraphFun`,
  `isNowhereC1Regular_parallelSet_nowhereRegularGraphFun`,
  `exists_c1Hypersurface_graph_not_isC1Hypersurface_inter_parallelSet`, and
  `exists_c1Hypersurface_graph_forall_pos_isNowhereC1Regular_parallelSet`, along
  with nonemptiness of every positive parallel level set
  (`nonempty_parallelSet_nowhereRegularGraphFun`).
- **Interior parallel bodies and generic $C^1$-regular convex bodies ($2 \le n$)**:
  `interiorParallelBodySet` defines the interior parallel body
  $K \sim r B = \{x \in \mathbb{R}^n \mid \overline{B}(x, r) \subseteq K\}$ and identifies its
  interior with $\{x \mid r < d(x, \mathbb{R}^n \setminus K)\}$ and its boundary with the parallel
  level set $\delta_{\mathbb{R}^n \setminus K}^{-1}(r)$ for $1 \le n$ and $0 < r$
  (`frontier_interiorParallelBodySet_eq_parallelSet_compl`). Combining Theorem 2.6 with
  Schneider's Baire category theorem yields
  `eventually_residual_c1Regular_not_isC1Hypersurface_inter_parallelSet_compl`,
  `eventually_residual_convexBody_isC1Regular_not_isC1Hypersurface_parallelSet_compl`,
  `eventually_residual_c1Regular_isNowhereC1Regular_frontier_interiorParallelBodySet`,
  and the explicit existential non-vacuity witness
  `exists_isC1Regular_nowhereC1Regular_nonempty_interiorParallelBodySet`.

## Main declarations

- `exists_hasInnerUniformBallCondition_of_isC1Hypersurface_inter_parallelSet_graph`:
  for $1 \le n$ and $f \in C^1(\mathbb{R}^{n-1})$, if $U \cap \delta_{\Sigma_f}^{-1}(r)$ is a
  $C^1$-hypersurface for open $U$ and $r > 0$, then `strictEpigraph` or `strictHypograph` satisfies
  `HasInnerUniformBallCondition` on a nonempty open subset of $\Sigma_f$.
- `not_isC1Hypersurface_inter_parallelSet_nowhereRegularGraphFun`,
  `isNowhereC1Regular_parallelSet_nowhereRegularGraphFun`,
  `nonempty_parallelSet_nowhereRegularGraphFun`: every positive parallel set of
  `hypersurfaceGraph (nowhereRegularGraphFun n)` ($2 \le n$) is nonempty and nowhere $C^1$-regular.
- `exists_c1Hypersurface_graph_not_isC1Hypersurface_inter_parallelSet`,
  `exists_c1Hypersurface_graph_forall_pos_isNowhereC1Regular_parallelSet`:
  existence of $C^1$-hypersurface graphs in $\mathbb{R}^n$ ($2 \le n$) whose positive parallel sets
  are all nowhere $C^1$-regular.
- `interiorParallelBodySet`, `convex_interiorParallelBodySet`,
  `isClosed_interiorParallelBodySet`, `isCompact_interiorParallelBodySet`,
  `mem_interiorParallelBodySet_iff_le_infDist_compl`,
  `interior_interiorParallelBodySet_eq`,
  `frontier_interiorParallelBodySet_eq_parallelSet_compl`: geometry and distance
  characterizations of interior parallel bodies.
- `not_isC1Hypersurface_parallelSet_compl_of_not_hasInnerUniformBallCondition`:
  pointwise passage from failure of `HasInnerUniformBallCondition` on $\partial K$ to failure of
  $C^1$-hypersurface regularity for all open slices of $\delta_{\mathbb{R}^n \setminus K}^{-1}(r)$.
- `eventually_residual_c1Regular_not_isC1Hypersurface_inter_parallelSet_compl`,
  `eventually_residual_convexBody_isC1Regular_not_isC1Hypersurface_parallelSet_compl`,
  `eventually_residual_c1Regular_isNowhereC1Regular_frontier_interiorParallelBodySet`:
  Baire-generic nowhere $C^1$-regularity of complement parallel level sets and interior parallel
  body boundaries in dimensions $2 \le n$.
- `exists_isC1Regular_nowhereC1Regular_nonempty_interiorParallelBodySet`:
  existence of a $C^1$-regular convex body $K \subseteq \mathbb{R}^n$ ($2 \le n$) whose interior
  parallel bodies have nowhere $C^1$-regular boundaries for all $r > 0$ and nonempty interior and
  boundary at positive radius.

## Source correspondence

- `Level_sets_that_are_nowhere_regular.tex` (`arXiv:2604.26764v1`):
  - Section 1, first unnumbered theorem (lines 79–81):
    `exists_c1Hypersurface_graph_forall_pos_isNowhereC1Regular_parallelSet`,
    `isNowhereC1Regular_parallelSet_nowhereRegularGraphFun`,
    `nonempty_parallelSet_nowhereRegularGraphFun`.
  - Section 1, second unnumbered theorem (lines 85–87):
    `interiorParallelBodySet`,
    `frontier_interiorParallelBodySet_eq_parallelSet_compl`,
    `eventually_residual_c1Regular_isNowhereC1Regular_frontier_interiorParallelBodySet`,
    `exists_isC1Regular_nowhereC1Regular_nonempty_interiorParallelBodySet`.
  - Section 2, Corollary 2.7 (`\label{cor 1}`, lines 207–213):
    `exists_hasInnerUniformBallCondition_of_isC1Hypersurface_inter_parallelSet_graph`,
    `not_isC1Hypersurface_inter_parallelSet_nowhereRegularGraphFun`,
    `exists_c1Hypersurface_graph_not_isC1Hypersurface_inter_parallelSet`.
  - Section 2, Corollary 2.8 (`\label{cor 2}`, lines 216–221):
    `not_isC1Hypersurface_parallelSet_compl_of_not_hasInnerUniformBallCondition`,
    `eventually_residual_c1Regular_not_isC1Hypersurface_inter_parallelSet_compl`,
    `eventually_residual_convexBody_isC1Regular_not_isC1Hypersurface_parallelSet_compl`.

## Formalization notes

- Section 1 (both unnumbered theorems, lines 79–87) and Section 2, Corollaries 2.7–2.8
  (`\label{cor 1}`, `\label{cor 2}`, lines 207–221) of `arXiv:2604.26764v1` leave the ambient
  dimension bound $2 \le n$ implicit: for $n = 1$, every positive parallel set of a graph in
  $\mathbb{R}^1$ and every small positive interior parallel set of a $C^1$-regular convex body in
  $\mathbb{R}^1$ is a two-point $0$-dimensional $C^1$-hypersurface
  (`not_exists_graph_parallelSet_isNowhereC1Regular_fin_one`,
  `not_eventually_residual_c1Regular_parallelSet_isNowhereC1Regular_fin_one`). All four
  statements hold unconditionally for $2 \le n$.
-/

public section

namespace Papers.arxiv_2604_26764

open ConvexBody Filter Set
open scoped ContDiff Topology

/-! ### Parallel sets of $C^1$-hypersurface graphs -/

section GraphParallelSets

/-- Helper passing from a $C^1$-hypersurface slice $U \cap \delta_\Sigma^{-1}(r)$ meeting an open
domain $\Omega$ with $C^1$-boundary $\partial \Omega = \Sigma$ to the inner uniform ball condition
on a nonempty relatively open subset of $\Sigma$. -/
private lemma exists_open_hasInnerUniformBallCondition_of_inter_component {n : ℕ}
    {Ω S U : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdry : HasC1Boundary Ω)
    (hfr : frontier Ω = S) (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hC1 : IsC1Hypersurface (U ∩ {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x S = r}))
    (hne : (Ω ∩ (U ∩ {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x S = r})).Nonempty) :
    ∃ W : Set ↥S, IsOpen W ∧ W.Nonempty ∧
      HasInnerUniformBallCondition Ω (Subtype.val '' W) := by
  have hslice_eq :
      interiorParallelSet Ω r ∩ (U ∩ Ω) =
        Ω ∩ (U ∩ {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x S = r}) := by
    ext x
    simp only [mem_inter_iff, mem_interiorParallelSet_iff, hfr, mem_ofPred_eq]
    exact ⟨fun ⟨⟨hxΩ, hxr⟩, hxU, _⟩ ↦ ⟨hxΩ, hxU, hxr⟩,
      fun ⟨hxΩ, hxU, hxr⟩ ↦ ⟨⟨hxΩ, hxr⟩, hxU, hxΩ⟩⟩
  have hSr : IsC1Hypersurface (interiorParallelSet Ω r ∩ (U ∩ Ω)) := by
    rw [hslice_eq]
    exact hC1.inter_isOpen hΩ_open hne
  obtain ⟨V, hV_open, hV_ne, hV_ball⟩ :=
    (exists_ambient_isOpen_hasInnerUniformBallCondition_iff_of_hasC1Boundary
      hΩ_open hΩ_bdry).mpr ⟨r, hr, U ∩ Ω, inter_subset_right, hU.inter hΩ_open, hSr⟩
  rw [hfr] at hV_ne hV_ball
  obtain ⟨a, haV, haS⟩ := hV_ne
  let W : Set ↥S := Subtype.val ⁻¹' V
  have himg : Subtype.val '' W = V ∩ S := by
    ext x
    exact ⟨fun ⟨y, hyV, hyx⟩ ↦ hyx ▸ ⟨hyV, y.2⟩, fun ⟨hxV, hxS⟩ ↦ ⟨⟨x, hxS⟩, hxV, rfl⟩⟩
  exact ⟨W, hV_open.preimage continuous_subtype_val, ⟨⟨a, haS⟩, haV⟩, himg ▸ hV_ball⟩

/-- For $1 \le n$ and any $C^1$ function $f \colon \mathbb{R}^{n-1} \to \mathbb{R}$, if an open
slice $U \cap \{x \in \mathbb{R}^n \mid d(x, \Sigma_f) = r\}$ ($r > 0$) of the parallel set of
$\Sigma_f = \mathrm{hypersurfaceGraph}(f)$ is a $C^1$-hypersurface, then either
`strictEpigraph hn f` or `strictHypograph hn f` satisfies `HasInnerUniformBallCondition` on a
nonempty relatively open subset of $\Sigma_f$. -/
theorem exists_hasInnerUniformBallCondition_of_isC1Hypersurface_inter_parallelSet_graph
    {n : ℕ} (hn : 1 ≤ n) {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf : ContDiff ℝ 1 f)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hC1 : IsC1Hypersurface
      (U ∩ {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x (hypersurfaceGraph f) = r})) :
    ∃ W : Set ↥(hypersurfaceGraph f), IsOpen W ∧ W.Nonempty ∧
      (HasInnerUniformBallCondition (strictEpigraph hn f) (Subtype.val '' W) ∨
        HasInnerUniformBallCondition (strictHypograph hn f) (Subtype.val '' W)) := by
  obtain ⟨p₀, hp₀U, hp₀r⟩ := hC1.nonempty
  have hp₀_notMem : p₀ ∉ hypersurfaceGraph f := by
    intro hp₀S
    have hzero : Metric.infDist p₀ (hypersurfaceGraph f) = 0 := Metric.infDist_zero_of_mem hp₀S
    exact hr.ne (hzero.symm.trans hp₀r)
  have hp₀_compl : p₀ ∈ (hypersurfaceGraph f)ᶜ := hp₀_notMem
  rw [compl_hypersurfaceGraph_eq_union hn f] at hp₀_compl
  rcases hp₀_compl with hp₀_epi | hp₀_hypo
  · obtain ⟨W, hW_open, hW_ne, hW_ball⟩ :=
      exists_open_hasInnerUniformBallCondition_of_inter_component
        (isOpen_strictEpigraph hn hf.continuous) (hasC1Boundary_strictEpigraph hn hf)
        (frontier_strictEpigraph_eq_hypersurfaceGraph hn hf.continuous) hU hr hC1
        ⟨p₀, hp₀_epi, hp₀U, hp₀r⟩
    exact ⟨W, hW_open, hW_ne, Or.inl hW_ball⟩
  · obtain ⟨W, hW_open, hW_ne, hW_ball⟩ :=
      exists_open_hasInnerUniformBallCondition_of_inter_component
        (isOpen_strictHypograph hn hf.continuous) (hasC1Boundary_strictHypograph hn hf)
        (frontier_strictHypograph_eq_hypersurfaceGraph hn hf.continuous) hU hr hC1
        ⟨p₀, hp₀_hypo, hp₀U, hp₀r⟩
    exact ⟨W, hW_open, hW_ne, Or.inr hW_ball⟩

/-- For $2 \le n$, every open slice $U \cap \{x \in \mathbb{R}^n \mid d(x, \Sigma) = r\}$ ($r > 0$)
of any positive parallel level set of the graph $\Sigma$ of `nowhereRegularGraphFun n` fails to be
a $C^1$-hypersurface. -/
theorem not_isC1Hypersurface_inter_parallelSet_nowhereRegularGraphFun {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    ¬ IsC1Hypersurface
      (U ∩ {x : EuclideanSpace ℝ (Fin n) |
        Metric.infDist x (hypersurfaceGraph (nowhereRegularGraphFun n)) = r}) := by
  intro hC1
  obtain ⟨W, hW_open, hW_ne, hball⟩ :=
    exists_hasInnerUniformBallCondition_of_isC1Hypersurface_inter_parallelSet_graph
      (by omega) (contDiff_nowhereRegularGraphFun n) hU hr hC1
  rcases hball with hepi | hhypo
  · exact not_hasInnerUniformBallCondition_strictEpigraph_nowhereRegularGraphFun
      hn hW_open hW_ne hepi
  · exact not_hasInnerUniformBallCondition_strictHypograph_nowhereRegularGraphFun
      hn hW_open hW_ne hhypo

/-- For $2 \le n$ and every $r > 0$, the parallel level set $\{x \in \mathbb{R}^n \mid d(x, \Sigma)
= r\}$ of $\Sigma = \mathrm{hypersurfaceGraph}(\mathrm{nowhereRegularGraphFun}\ n)$ is nowhere
$C^1$-regular. -/
theorem isNowhereC1Regular_parallelSet_nowhereRegularGraphFun {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    IsNowhereC1Regular
      {x : EuclideanSpace ℝ (Fin n) |
        Metric.infDist x (hypersurfaceGraph (nowhereRegularGraphFun n)) = r} :=
  isNowhereC1Regular_iff.mpr fun _ hU ↦
    not_isC1Hypersurface_inter_parallelSet_nowhereRegularGraphFun hn hU hr

/-- Uniform bound $0 \le \mathrm{oscillatingDerivReal}(u) \le 2$ on $\mathbb{R}$. -/
private lemma oscillatingDerivReal_bounds (u : ℝ) :
    0 ≤ oscillatingDerivReal u ∧ oscillatingDerivReal u ≤ 2 := by
  rw [oscillatingDerivReal_def]
  set term : ℕ → ℝ := fun k ↦
    (2 : ℝ)⁻¹ ^ k * Metric.infDist ((8 : ℝ) ^ k * u) (Set.range Int.cast)
  have hterm_nonneg : ∀ k, 0 ≤ term k := fun k ↦
    mul_nonneg (pow_nonneg (by positivity) k) Metric.infDist_nonneg
  have hterm_le : ∀ k, term k ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    let v : ℝ := (8 : ℝ) ^ k * u
    have hmem : ((⌊v⌋ : ℤ) : ℝ) ∈ Set.range Int.cast := ⟨⌊v⌋, rfl⟩
    have hdist : dist v (⌊v⌋ : ℝ) ≤ 1 := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le v))]
      linarith [Int.lt_floor_add_one v]
    have hinf : Metric.infDist v (Set.range Int.cast) ≤ 1 :=
      (Metric.infDist_le_dist_of_mem hmem).trans hdist
    calc
      term k ≤ (2 : ℝ)⁻¹ ^ k * 1 :=
        mul_le_mul_of_nonneg_left hinf (pow_nonneg (by positivity) k)
      _ = (1 / 2 : ℝ) ^ k := by norm_num
  have hsum : Summable term :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le summable_geometric_two
  exact ⟨tsum_nonneg hterm_nonneg,
    (hsum.tsum_le_tsum hterm_le summable_geometric_two).trans_eq tsum_geometric_two⟩

/-- Global $2$-Lipschitz growth bound $|\mathrm{oscillatingC1Real}(u)| \le 2 |u|$. -/
private lemma abs_oscillatingC1Real_le (u : ℝ) :
    |oscillatingC1Real u| ≤ 2 * |u| := by
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (s := Set.univ) (f := oscillatingC1Real) (C := 2)
    (fun t _ ↦ (hasDerivAt_oscillatingC1Real t).differentiableAt)
    (fun t _ ↦ by
      rw [(hasDerivAt_oscillatingC1Real t).deriv, Real.norm_eq_abs]
      have hb := oscillatingDerivReal_bounds t
      rw [abs_of_nonneg hb.1]
      exact hb.2)
    (mem_univ 0) (mem_univ u)
  simpa [Real.norm_eq_abs] using hmv

/-- For $2 \le n$ and every $r > 0$, the parallel level set $\{x \in \mathbb{R}^n \mid d(x, \Sigma)
= r\}$ of $\Sigma = \mathrm{hypersurfaceGraph}(\mathrm{nowhereRegularGraphFun}\ n)$ is nonempty. -/
theorem nonempty_parallelSet_nowhereRegularGraphFun {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    {x : EuclideanSpace ℝ (Fin n) |
      Metric.infDist x (hypersurfaceGraph (nowhereRegularGraphFun n)) = r}.Nonempty := by
  have hn1 : 1 ≤ n := by omega
  let f := nowhereRegularGraphFun n
  let S : Set (EuclideanSpace ℝ (Fin n)) := hypersurfaceGraph f
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ hypersurfaceGraphPoint 0 (3 * t)
  let φ : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) S
  have hγ_cont : Continuous γ :=
    continuous_hypersurfaceGraphPoint.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hφ_cont : Continuous φ := (Metric.continuous_infDist_pt S).comp hγ_cont
  have hf0 : f 0 = 0 := by simp [f, nowhereRegularGraphFun_of_two_le hn]
  have hγ0 : γ 0 = hypersurfaceGraphPoint 0 (f 0) := by
    dsimp [γ]
    rw [mul_zero, hf0]
  have hφ0 : φ 0 = 0 := by
    dsimp [φ, S]
    rw [hγ0]
    exact Metric.infDist_zero_of_mem (hypersurfaceGraphPoint_mem_hypersurfaceGraph f 0)
  have hφ_ge : ∀ t : ℝ, 0 ≤ t → t ≤ φ t := by
    intro t ht
    refine (Metric.le_infDist (hypersurfaceGraph_nonempty f)).mpr ?_
    intro q hq
    obtain ⟨y, rfl⟩ := mem_hypersurfaceGraph_iff.mp hq
    set d : ℝ := dist (γ t) (hypersurfaceGraphPoint y (f y))
    have hd_nonneg : 0 ≤ d := dist_nonneg
    have hd_sq : d ^ 2 = ‖y‖ ^ 2 + (3 * t - f y) ^ 2 := by
      have heq : d = ‖WithLp.toLp 2 (0, 3 * t) - WithLp.toLp 2 (y, f y)‖ := by
        have h1 : γ t = euclideanSplitEquiv hn1 (WithLp.toLp 2 (0, 3 * t)) :=
          (euclideanSplitEquiv_apply hn1 (WithLp.toLp 2 (0, 3 * t))).symm
        have h2 : hypersurfaceGraphPoint y (f y) =
            euclideanSplitEquiv hn1 (WithLp.toLp 2 (y, f y)) :=
          (euclideanSplitEquiv_apply hn1 (WithLp.toLp 2 (y, f y))).symm
        dsimp [d]
        rw [h1, h2, (euclideanSplitEquiv hn1).dist_map, dist_eq_norm]
      rw [heq, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have hy_le : ‖y‖ ≤ d := by
      have hsq : ‖y‖ ^ 2 ≤ d ^ 2 := by nlinarith [sq_nonneg (3 * t - f y), hd_sq]
      nlinarith [norm_nonneg y, hd_nonneg]
    have hdiff_le : |3 * t - f y| ≤ d := by
      have hsq : |3 * t - f y| ^ 2 ≤ d ^ 2 := by
        rw [sq_abs]
        nlinarith [sq_nonneg ‖y‖, hd_sq]
      nlinarith [abs_nonneg (3 * t - f y), hd_nonneg]
    have hfy_le : |f y| ≤ 2 * ‖y‖ := by
      dsimp [f]
      rw [nowhereRegularGraphFun_of_two_le hn]
      refine (abs_oscillatingC1Real_le (y ⟨0, by omega⟩)).trans ?_
      gcongr
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y ⟨0, by omega⟩
    have h3t : 3 * t ≤ 3 * d := by
      calc
        3 * t = (3 * t - f y) + f y := by ring
        _ ≤ |3 * t - f y| + |f y| := add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ d + 2 * ‖y‖ := add_le_add hdiff_le hfy_le
        _ ≤ d + 2 * d := by linarith
        _ = 3 * d := by ring
    linarith
  have hr_mem : r ∈ Set.Icc (φ 0) (φ r) := ⟨by rw [hφ0]; exact hr.le, hφ_ge r hr.le⟩
  obtain ⟨t, -, hφt⟩ := intermediate_value_Icc hr.le hφ_cont.continuousOn hr_mem
  exact ⟨γ t, hφt⟩

/-- For $2 \le n$, there exist a $C^1$-hypersurface $\Sigma \subseteq \mathbb{R}^n$ and a $C^1$
function $f \colon \mathbb{R}^{n-1} \to \mathbb{R}$ with $\Sigma = \mathrm{hypersurfaceGraph}(f)$
such that for every open set $U \subseteq \mathbb{R}^n$ and every $r > 0$, the intersection
$U \cap \{x \in \mathbb{R}^n \mid d(x, \Sigma) = r\}$ fails to be a $C^1$-hypersurface. -/
theorem exists_c1Hypersurface_graph_not_isC1Hypersurface_inter_parallelSet {n : ℕ} (hn : 2 ≤ n) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      ContDiff ℝ 1 f ∧ S = hypersurfaceGraph f ∧ IsC1Hypersurface S ∧
        ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → ∀ r > 0,
          ¬ IsC1Hypersurface (U ∩ {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x S = r}) :=
  ⟨hypersurfaceGraph (nowhereRegularGraphFun n), nowhereRegularGraphFun n,
    contDiff_nowhereRegularGraphFun n, rfl,
    isC1Hypersurface_hypersurfaceGraph (by omega) (contDiff_nowhereRegularGraphFun n),
    fun _ hU _ hr ↦ not_isC1Hypersurface_inter_parallelSet_nowhereRegularGraphFun hn hU hr⟩

/-- For $2 \le n$, there exist a $C^1$-hypersurface $\Sigma \subseteq \mathbb{R}^n$ and a $C^1$
function $f \colon \mathbb{R}^{n-1} \to \mathbb{R}$ with $\Sigma = \mathrm{hypersurfaceGraph}(f)$
such that for every $r > 0$ the parallel set $\{x \in \mathbb{R}^n \mid d(x, \Sigma) = r\}$ is
nowhere $C^1$-regular. -/
theorem exists_c1Hypersurface_graph_forall_pos_isNowhereC1Regular_parallelSet {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      ContDiff ℝ 1 f ∧ S = hypersurfaceGraph f ∧ IsC1Hypersurface S ∧
        ∀ r > 0, IsNowhereC1Regular {x : EuclideanSpace ℝ (Fin n) | Metric.infDist x S = r} :=
  ⟨hypersurfaceGraph (nowhereRegularGraphFun n), nowhereRegularGraphFun n,
    contDiff_nowhereRegularGraphFun n, rfl,
    isC1Hypersurface_hypersurfaceGraph (by omega) (contDiff_nowhereRegularGraphFun n),
    fun _ hr ↦ isNowhereC1Regular_parallelSet_nowhereRegularGraphFun hn hr⟩

end GraphParallelSets


/-! ### Interior parallel bodies and generic $C^1$-regular convex bodies -/

section InteriorParallelBody

/-- The interior parallel body (inner parallel set)
$K \sim r B = \{x \in \mathbb{R}^n \mid \overline{B}(x, r) \subseteq K\}$
of a convex body $K \subseteq \mathbb{R}^n$ at radius $r \in \mathbb{R}$. -/
def interiorParallelBodySet {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Metric.closedBall x r ⊆ (K : Set (EuclideanSpace ℝ (Fin n)))}

/-- Explicit set-builder formula for `interiorParallelBodySet`. -/
lemma interiorParallelBodySet_def {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    interiorParallelBodySet K r =
      {x | Metric.closedBall x r ⊆ (K : Set (EuclideanSpace ℝ (Fin n)))} := by
  rfl

/-- Membership characterization of `interiorParallelBodySet`. -/
@[simp, grind =]
lemma mem_interiorParallelBodySet_iff {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interiorParallelBodySet K r ↔
      Metric.closedBall x r ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- At radius $r = 0$, the interior parallel body of $K$ equals $K$. -/
@[simp]
lemma interiorParallelBodySet_zero {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    interiorParallelBodySet K 0 = (K : Set (EuclideanSpace ℝ (Fin n))) := by
  ext x
  simp [Metric.closedBall_zero]

/-- `interiorParallelBodySet K` is antitone in the radius $r$. -/
lemma antitone_interiorParallelBodySet {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Antitone (interiorParallelBodySet K) :=
  fun _ _ hr _ hx ↦
    mem_interiorParallelBodySet_iff.mpr
      ((Metric.closedBall_subset_closedBall hr).trans (mem_interiorParallelBodySet_iff.mp hx))

/-- For $0 \le r$, `interiorParallelBodySet K r` is contained in $K$. -/
lemma interiorParallelBodySet_subset {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 ≤ r) :
    interiorParallelBodySet K r ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) :=
  interiorParallelBodySet_zero K ▸ antitone_interiorParallelBodySet K hr

/-- Every interior parallel body `interiorParallelBodySet K r` is convex. -/
theorem convex_interiorParallelBodySet {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) : Convex ℝ (interiorParallelBodySet K r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_interiorParallelBodySet_iff] at hx hy ⊢
  intro z hz
  let v : EuclideanSpace ℝ (Fin n) := z - (a • x + b • y)
  have hv : ‖v‖ ≤ r := by simpa [v, Metric.mem_closedBall, dist_eq_norm] using hz
  have hxv : x + v ∈ (K : Set (EuclideanSpace ℝ (Fin n))) :=
    hx (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
  have hyv : y + v ∈ (K : Set (EuclideanSpace ℝ (Fin n))) :=
    hy (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
  have hcomb : a • (x + v) + b • (y + v) = z := by
    dsimp [v]
    rw [smul_add, smul_add, show a • x + a • (z - (a • x + b • y)) +
      (b • y + b • (z - (a • x + b • y))) = (a • x + b • y) + (a + b) • (z - (a • x + b • y))
      by rw [add_smul]; abel, hab, one_smul, add_sub_cancel]
  exact hcomb ▸ K.convex hxv hyv ha hb hab

/-- Every interior parallel body `interiorParallelBodySet K r` is closed in $\mathbb{R}^n$. -/
theorem isClosed_interiorParallelBodySet {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) : IsClosed (interiorParallelBodySet K r) := by
  have heq : interiorParallelBodySet K r =
      ⋂ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        (fun x ↦ x + v) ⁻¹' (K : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp only [mem_interiorParallelBodySet_iff, mem_iInter, mem_preimage]
    constructor
    · intro hx v hv
      refine hx ?_
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    · intro hall z hz
      have hzx : z - x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      simpa [add_sub_cancel] using hall (z - x) hzx
  rw [heq]
  exact isClosed_biInter fun v _ ↦ K.isClosed.preimage (continuous_id.add continuous_const)

/-- For $0 \le r$, the interior parallel body `interiorParallelBodySet K r` is compact. -/
theorem isCompact_interiorParallelBodySet {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 ≤ r) : IsCompact (interiorParallelBodySet K r) :=
  K.isCompact.of_isClosed_subset (isClosed_interiorParallelBodySet K r)
    (interiorParallelBodySet_subset K hr)

/-- For $1 \le n$, the complement $\mathbb{R}^n \setminus K$ of any convex body $K$ is nonempty. -/
private lemma compl_coe_nonempty {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ((K : Set (EuclideanSpace ℝ (Fin n)))ᶜ).Nonempty := by
  obtain ⟨R, hR_pos, hR_bdd⟩ := K.isBounded.exists_pos_norm_le
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  refine ⟨(R + 1) • e₀, fun hmem ↦ ?_⟩
  have hle := hR_bdd _ hmem
  rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one] at hle
  linarith

/-- For $1 \le n$ and $0 < r$, a point $x \in \mathbb{R}^n$ belongs to
`interiorParallelBodySet K r` if and only if $r \le d(x, \mathbb{R}^n \setminus K)$. -/
theorem mem_interiorParallelBodySet_iff_le_infDist_compl {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interiorParallelBodySet K r ↔
      r ≤ Metric.infDist x ((K : Set (EuclideanSpace ℝ (Fin n)))ᶜ) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  rw [mem_interiorParallelBodySet_iff]
  constructor
  · intro hsub
    refine (Metric.le_infDist (compl_coe_nonempty hn K)).mpr fun y hy ↦ ?_
    by_contra! hlt
    have hy_ball : y ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_comm]
      exact hlt.le
    exact hy (hsub hy_ball)
  · intro hr_le
    have hball_sub : Metric.ball x r ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) := by
      intro z hz
      by_contra hz_notMem
      have hinf_le : Metric.infDist x ((K : Set (EuclideanSpace ℝ (Fin n)))ᶜ) ≤ dist x z :=
        Metric.infDist_le_dist_of_mem hz_notMem
      have hdist_lt : dist x z < r := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hz
      linarith
    rw [← closure_ball x hr.ne']
    exact K.isClosed.closure_subset_iff.mpr hball_sub

/-- For $1 \le n$ and $0 < r$, the topological interior of `interiorParallelBodySet K r` equals the
strict superlevel set $\{x \in \mathbb{R}^n \mid r < d(x, \mathbb{R}^n \setminus K)\}$. -/
theorem interior_interiorParallelBodySet_eq {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {r : ℝ} (hr : 0 < r) :
    interior (interiorParallelBodySet K r) =
      {x : EuclideanSpace ℝ (Fin n) |
        r < Metric.infDist x ((K : Set (EuclideanSpace ℝ (Fin n)))ᶜ)} := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let ε : ℝ := δ / 2
    have hε : 0 < ε := half_pos hδ
    have hε_lt : ε < δ := half_lt_self hδ
    have hx_plus : x ∈ interiorParallelBodySet K (r + ε) := by
      rw [mem_interiorParallelBodySet_iff]
      intro z hz
      have hzx : ‖z - x‖ ≤ r + ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rcases le_or_gt ‖z - x‖ r with hle_r | hgt_r
      · exact mem_interiorParallelBodySet_iff.mp (interior_subset hx)
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle_r)
      · set d : ℝ := ‖z - x‖
        have hd_pos : 0 < d := hr.trans hgt_r
        let y : EuclideanSpace ℝ (Fin n) := x + ((d - r) / d) • (z - x)
        have hy_ball : y ∈ Metric.ball x δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hyx : y - x = ((d - r) / d) • (z - x) := add_sub_cancel_left _ _
          have hcoeff : 0 ≤ (d - r) / d := div_nonneg (sub_nonneg.mpr hgt_r.le) hd_pos.le
          rw [hyx, norm_smul, Real.norm_of_nonneg hcoeff, div_mul_cancel₀ _ hd_pos.ne']
          linarith
        have hz_y : z ∈ Metric.closedBall y r := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hzy : z - y = (r / d) • (z - x) := by
            dsimp [y]
            rw [show z - (x + ((d - r) / d) • (z - x)) =
              (1 - (d - r) / d) • (z - x) by rw [sub_smul, one_smul]; abel]
            congr 1
            field_simp [hd_pos.ne']
            ring
          rw [hzy, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hd_pos.le),
            div_mul_cancel₀ _ hd_pos.ne']
        exact mem_interiorParallelBodySet_iff.mp (interior_subset (hball hy_ball)) hz_y
    have hle :=
      (mem_interiorParallelBodySet_iff_le_infDist_compl hn K (add_pos hr hε)).mp hx_plus
    change r < Metric.infDist x ((K : Set (EuclideanSpace ℝ (Fin n)))ᶜ)
    linarith
  · refine interior_maximal (fun x hx ↦ ?_)
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))
    exact (mem_interiorParallelBodySet_iff_le_infDist_compl hn K hr).mpr (le_of_lt hx)

/-- For $1 \le n$ and $0 < r$, the boundary $\partial(K \sim r B)$ of the interior parallel body
equals the parallel level set $\{x \in \mathbb{R}^n \mid d(x, \mathbb{R}^n \setminus K) = r\}$. -/
theorem frontier_interiorParallelBodySet_eq_parallelSet_compl {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {r : ℝ} (hr : 0 < r) :
    frontier (interiorParallelBodySet K r) =
      {x : EuclideanSpace ℝ (Fin n) |
        Metric.infDist x ((K : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = r} := by
  rw [(isClosed_interiorParallelBodySet K r).frontier_eq,
    interior_interiorParallelBodySet_eq hn K hr]
  ext x
  simp only [Set.mem_sdiff, mem_interiorParallelBodySet_iff_le_infDist_compl hn K hr,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨hle, hnlt⟩ ↦ le_antisymm (not_lt.mp hnlt) hle, fun heq ↦ ⟨heq.ge, heq.not_gt⟩⟩

end InteriorParallelBody

/-! ### Generic nowhere $C^1$-regularity for $C^1$-regular convex bodies -/

section GenericCorollaries

/-- If $K \subseteq \mathbb{R}^n$ is a $C^1$-regular convex body whose interior fails
`HasInnerUniformBallCondition` on every nonempty relatively open subset of $\partial K$, then for
every open set $U \subseteq \mathbb{R}^n$ and every $r > 0$, the slice
$U \cap \{x \in \mathbb{R}^n \mid d(x, \mathbb{R}^n \setminus K) = r\}$ fails to be a
$C^1$-hypersurface. -/
theorem not_isC1Hypersurface_parallelSet_compl_of_not_hasInnerUniformBallCondition {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : IsC1Regular K)
    (hno_ball : ∀ W : Set ↥(frontier (K : Set (EuclideanSpace ℝ (Fin n)))),
      IsOpen W → W.Nonempty →
        ¬ HasInnerUniformBallCondition
          (interior (K : Set (EuclideanSpace ℝ (Fin n)))) (Subtype.val '' W))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    ¬ IsC1Hypersurface
      (U ∩ {x : EuclideanSpace ℝ (Fin n) |
        Metric.infDist x ((K : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = r}) := by
  intro hC1
  have hn1 : 1 ≤ n := hK.one_le
  have hInt : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := hK.nonempty_interior
  have hbdry : HasC1Boundary
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))) :=
    hasC1Boundary_interior_of_isC1Regular hK
  rw [parallelSet_compl_eq_interiorParallelSet_interior hn1 hInt hr] at hC1
  have hslice_eq :
      U ∩ interiorParallelSet
          (interior (K : Set (EuclideanSpace ℝ (Fin n)))) r =
        interiorParallelSet
          (interior (K : Set (EuclideanSpace ℝ (Fin n)))) r ∩
          (U ∩ interior (K : Set (EuclideanSpace ℝ (Fin n)))) := by
    ext x
    simp only [mem_inter_iff, mem_interiorParallelSet_iff]
    exact ⟨fun ⟨hxU, hxInt, hxr⟩ ↦ ⟨⟨hxInt, hxr⟩, hxU, hxInt⟩,
      fun ⟨⟨hxInt, hxr⟩, hxU, _⟩ ↦ ⟨hxU, hxInt, hxr⟩⟩
  rw [hslice_eq] at hC1
  obtain ⟨V, hV_open, hV_ne, hV_ball⟩ :=
    (exists_ambient_isOpen_hasInnerUniformBallCondition_iff_of_hasC1Boundary
      isOpen_interior hbdry).mpr ⟨r, hr, U ∩ interior (K : Set _), inter_subset_right,
        hU.inter isOpen_interior, hC1⟩
  have hcl : closure (interior (K : Set (EuclideanSpace ℝ (Fin n)))) =
      (K : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hInt, K.isClosed.closure_eq]
  have hfr : frontier (interior (K : Set (EuclideanSpace ℝ (Fin n)))) =
      frontier (K : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [isOpen_interior.frontier_eq, hcl, ← K.isClosed.frontier_eq]
  rw [hfr] at hV_ne hV_ball
  obtain ⟨a, haV, ha_fr⟩ := hV_ne
  let W : Set ↥(frontier (K : Set (EuclideanSpace ℝ (Fin n)))) := Subtype.val ⁻¹' V
  have himg : Subtype.val '' W = V ∩ frontier (K : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    exact ⟨fun ⟨y, hyV, hyx⟩ ↦ hyx ▸ ⟨hyV, y.2⟩, fun ⟨hxV, hx_fr⟩ ↦ ⟨⟨x, hx_fr⟩, hxV, rfl⟩⟩
  exact hno_ball W (hV_open.preimage continuous_subtype_val) ⟨⟨a, ha_fr⟩, haV⟩ (himg ▸ hV_ball)

/-- For $2 \le n$ and a residual set of $C^1$-regular convex bodies $K \subseteq \mathbb{R}^n$,
every open slice $U \cap \{x \in \mathbb{R}^n \mid d(x, \mathbb{R}^n \setminus K) = r\}$ ($U$ open,
$r > 0$) fails to be a $C^1$-hypersurface. -/
theorem eventually_residual_c1Regular_not_isC1Hypersurface_inter_parallelSet_compl
    {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ K : {K : ConvexBody (EuclideanSpace ℝ (Fin n)) // IsC1Regular K} in residual _,
      ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → ∀ r > 0,
        ¬ IsC1Hypersurface
          (U ∩ {x : EuclideanSpace ℝ (Fin n) |
            Metric.infDist x ((K.1 : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = r}) :=
  (eventually_residual_c1Regular_not_hasInnerUniformBallCondition hn).mono fun K hno _ hU _ hr ↦
    not_isC1Hypersurface_parallelSet_compl_of_not_hasInnerUniformBallCondition K.2 hno hU hr

/-- Ambient Hausdorff-space form for $2 \le n$: for a residual set of convex bodies
$K \subseteq \mathbb{R}^n$, $K$ is $C^1$-regular and every open slice
$U \cap \{x \in \mathbb{R}^n \mid d(x, \mathbb{R}^n \setminus K) = r\}$ ($U$ open, $r > 0$) fails
to be a $C^1$-hypersurface. -/
theorem eventually_residual_convexBody_isC1Regular_not_isC1Hypersurface_parallelSet_compl
    {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ K : ConvexBody (EuclideanSpace ℝ (Fin n)) in residual _,
      IsC1Regular K ∧
        ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → ∀ r > 0,
          ¬ IsC1Hypersurface
            (U ∩ {x : EuclideanSpace ℝ (Fin n) |
              Metric.infDist x ((K : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = r}) :=
  (eventually_residual_convexBody_isC1Regular_and_not_hasInnerUniformBallCondition hn).mono
    fun _ ⟨hK, hno⟩ ↦ ⟨hK, fun _ hU _ hr ↦
      not_isC1Hypersurface_parallelSet_compl_of_not_hasInnerUniformBallCondition hK hno hU hr⟩

/-- For $2 \le n$ and a residual set of $C^1$-regular convex bodies $K \subseteq \mathbb{R}^n$,
every interior parallel body `interiorParallelBodySet K.1 r` ($r > 0$) has nowhere $C^1$-regular
boundary. -/
theorem eventually_residual_c1Regular_isNowhereC1Regular_frontier_interiorParallelBodySet
    {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ K : {K : ConvexBody (EuclideanSpace ℝ (Fin n)) // IsC1Regular K} in residual _,
      ∀ r > 0, IsNowhereC1Regular (frontier (interiorParallelBodySet K.1 r)) := by
  have hn1 : 1 ≤ n := by omega
  refine (eventually_residual_c1Regular_not_isC1Hypersurface_inter_parallelSet_compl hn).mono
    fun K hK r hr ↦ ?_
  rw [frontier_interiorParallelBodySet_eq_parallelSet_compl hn1 K.1 hr,
    isNowhereC1Regular_iff]
  exact fun U hU ↦ hK U hU r hr

/-- Explicit non-vacuity witness ($2 \le n$): there exists a $C^1$-regular convex body
$K \subseteq \mathbb{R}^n$ such that `frontier (interiorParallelBodySet K r)` is nowhere
$C^1$-regular for every $r > 0$, while for some $r > 0$ both the interior and the boundary of
`interiorParallelBodySet K r` are nonempty. -/
theorem exists_isC1Regular_nowhereC1Regular_nonempty_interiorParallelBodySet
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      IsC1Regular K ∧
        (∀ r > 0, IsNowhereC1Regular (frontier (interiorParallelBodySet K r))) ∧
        ∃ r > 0, (interior (interiorParallelBodySet K r)).Nonempty ∧
          (frontier (interiorParallelBodySet K r)).Nonempty := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hev :=
    eventually_residual_c1Regular_isNowhereC1Regular_frontier_interiorParallelBodySet hn
  obtain ⟨K, hK_nowhere⟩ := (dense_of_mem_residual hev).nonempty
  obtain ⟨c₀, hc₀⟩ := K.2.nonempty_interior
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior c₀ hc₀
  let r : ℝ := δ / 3
  have hr_pos : 0 < r := by positivity
  have hc₀_int : c₀ ∈ interior (interiorParallelBodySet K.1 r) := by
    refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
    intro y hy
    rw [mem_interiorParallelBodySet_iff]
    intro z hz
    refine interior_subset (hδ_ball ?_)
    have hzy : dist z y ≤ r := Metric.mem_closedBall.mp hz
    have hyc : dist y c₀ < r := Metric.mem_ball.mp hy
    rw [Metric.mem_ball]
    calc
      dist z c₀ ≤ dist z y + dist y c₀ := dist_triangle z y c₀
      _ < r + r := add_lt_add_of_le_of_lt hzy hyc
      _ < δ := by dsimp [r]; linarith
  have hfr_ne : (frontier (interiorParallelBodySet K.1 r)).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨⟨c₀, interior_subset hc₀_int⟩, fun huniv ↦ ?_⟩
    obtain ⟨w, hw_compl⟩ := compl_coe_nonempty hn1 K.1
    exact hw_compl (interiorParallelBodySet_subset K.1 hr_pos.le (huniv ▸ mem_univ w))
  exact ⟨K.1, K.2, hK_nowhere, r, hr_pos, ⟨c₀, hc₀_int⟩, hfr_ne⟩

end GenericCorollaries

end Papers.arxiv_2604_26764

end
