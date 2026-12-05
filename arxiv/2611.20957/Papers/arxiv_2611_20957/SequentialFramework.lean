module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Julian Golak, Arne Schulz,
   "Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds", arXiv:2611.20957,
   https://arxiv.org/abs/2611.20957. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_20957.CombinatorialCuts
public import Papers.arxiv_2611_20957.Reduction
public import Papers.arxiv_2611_20957.SpectralBounds
public import Papers.arxiv_2611_20957.SpectralCuts

import Mathlib.Tactic

/-!
# Solution Procedure and Sequential Framework Correctness

This module formalizes Section 5 (`\label{sec:solutionProceedure}`, `main.tex:655–682`) of
Aida Abiad, Julian Golak, and Arne Schulz, "Branch-and-Cut for Maximum $k$-Independent Sets with
Spectral Bounds" (`arXiv:2611.20957v1`).

Specifically, it provides:
1. **Zero-extension and cut reuse across increasing targets (`main.tex:662–664`)**:
   - `Arxiv261120957.zeroExtendSubgraph`: zero-extension of vertex variables from a smaller
     subgraph $J' \le J$ to $J$, preserving mixed-binary feasibility of the fixed-size model.
   - `ValidForAllCliques`, `ValidScaledCut`, and `ValidUnscaledCut` transfer under subgraph
     inclusion $J' \le J$ on both `Subgraph.coe` and `Subgraph.spanningCoe`, specialized to
     $q$-truss monotonicity (`qTruss_anti`), together with automatic vanishing $y_i = 0$ on deleted
     vertices for $q' \ge 2$.
   - Shortest-path preprocessing cut transfer from `auxGraph G k` to any reduced subgraph
     `J : (auxGraph G k).Subgraph` on both `J.coe` and `J.spanningCoe` (and via
     `spCut_validScaledCut_of_embedding` when `J.IsInduced`).
   - Target-dependence analysis for the non-selected-vertex cut
     (`SpectralCuts.nonselected_validity`, `\label{prop:nonselected-validity}`,
     `\eqref{nsv-scaled}`): strict monotonicity of the LHS factor in $q$ and a concrete witness
     on $K_4$ showing why it cannot be reused across targets or with mismatched $P$.
2. **Sequential framework correctness (`\label{thm:framework-correctness}`, `main.tex:666–674`)**:
   - `Arxiv261120957.SubproblemIntFeasible`: fixed-size integer feasibility together with an
     arbitrary (possibly incomplete) per-target cut predicate `validCut`.
   - Subproblem optimality (`main.tex:671`): $(0, 0)$ is feasible, every feasible $(y, z)$ has
     objective at most $q$, optimum $q$ is attained iff `auxGraph G k` has a $q$-clique, and
     otherwise every feasible solution has objective $0$.
   - `Arxiv261120957.seqLoop` and `Arxiv261120957.sequentialScan`: sequential target scan from
     $q = 1$ up to $q_{\max}$.
   - `Arxiv261120957.framework_correctness`: exact return value $\alpha_k(G)$ and interrupted
     lower-bound soundness.
   - Canonical instantiation with `spectralQMax` and `qTruss`, plus an end-to-end witness on
     `SimpleGraph.pathGraph 4` at $k = 2$.

## Main declarations

* **Zero-extension & cut reuse**: `Arxiv261120957.zeroExtendSubgraph`,
  `Arxiv261120957.zeroExtendSubgraph_def`, `Arxiv261120957.fixedSizeIntFeasible_zeroExtendSubgraph`,
  `Arxiv261120957.validForAllCliques_coe_of_le`, `Arxiv261120957.validScaledCut_coe_of_le`,
  `Arxiv261120957.validUnscaledCut_coe_of_le`,
  `Arxiv261120957.validForAllCliques_spanningCoe_of_le`,
  `Arxiv261120957.validScaledCut_qTruss_spanningCoe_of_le`,
  `Arxiv261120957.validUnscaledCut_qTruss_spanningCoe_of_le`,
  `Arxiv261120957.eq_zero_of_fixedSizeIntFeasible_qTruss_notMem`,
  `Arxiv261120957.spCut_validScaledCut_subgraph_coe`,
  `Arxiv261120957.spCut_validScaledCut_subgraph_spanningCoe`,
  `Arxiv261120957.spCut_validScaledCut_subgraph_coe_of_isInduced`,
  `Arxiv261120957.nsvScaledCut_lhs_strictMono`,
  `Arxiv261120957.nsvScaledCut_target_dependence_witness`.
* **Sequential framework**: `Arxiv261120957.SubproblemIntFeasible`,
  `Arxiv261120957.subproblemIntFeasible_def`, `Arxiv261120957.subproblem_optimality`,
  `Arxiv261120957.seqLoop`, `Arxiv261120957.seqLoop_def`,
  `Arxiv261120957.sequentialScan`, `Arxiv261120957.sequentialScan_def`,
  `Arxiv261120957.framework_correctness`, `Arxiv261120957.framework_interrupted_lower_bound`,
  `Arxiv261120957.one_le_spectralQMax`, `Arxiv261120957.canonicalSubgraph`,
  `Arxiv261120957.framework_correctness_canonical`,
  `Arxiv261120957.framework_correctness_canonical_cuts`,
  `Arxiv261120957.pathGraph_four_two_sequentialScan`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2611.20957v1`), Section 5
(`lines 655–682`):

* Separation and cut reuse (`main.tex:662–664`): `Arxiv261120957.zeroExtendSubgraph`,
  `Arxiv261120957.fixedSizeIntFeasible_zeroExtendSubgraph`,
  `Arxiv261120957.validScaledCut_coe_of_le`,
  `Arxiv261120957.validScaledCut_qTruss_spanningCoe_of_le`,
  `Arxiv261120957.spCut_validScaledCut_subgraph_coe`,
  `Arxiv261120957.spCut_validScaledCut_subgraph_spanningCoe`,
  `Arxiv261120957.nsvScaledCut_lhs_strictMono`,
  `Arxiv261120957.nsvScaledCut_target_dependence_witness` (using `nonselected_validity`).
* `\label{thm:framework-correctness}` (`main.tex:666–674`):
  `Arxiv261120957.subproblem_optimality`, `Arxiv261120957.sequentialScan`,
  `Arxiv261120957.framework_correctness`, `Arxiv261120957.framework_interrupted_lower_bound`,
  `Arxiv261120957.framework_correctness_canonical`,
  `Arxiv261120957.pathGraph_four_two_sequentialScan`.

## Formalization notes

None.
-/

@[expose] public section

namespace Arxiv261120957

/-! ### 1. Zero-Extension and Cut Reuse across Increasing Targets -/

section ZeroExtensionAndCutReuse

/-- Zero-extension of a vertex vector `y' : J'.verts → ℝ` from a subgraph `J' ≤ J` to `J.verts`,
assigning `0` to every vertex in `J.verts \ J'.verts`. -/
noncomputable def zeroExtendSubgraph {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    (_hle : J' ≤ J) (y' : J'.verts → ℝ) : J.verts → ℝ := by
  classical
  exact fun v ↦ if hv : v.1 ∈ J'.verts then y' ⟨v.1, hv⟩ else 0

/-- Definitional unfolding of `Arxiv261120957.zeroExtendSubgraph`. -/
theorem zeroExtendSubgraph_def {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    (hle : J' ≤ J) (y' : J'.verts → ℝ) :
    zeroExtendSubgraph hle y' =
      (by
        classical
        exact fun v ↦ if hv : v.1 ∈ J'.verts then y' ⟨v.1, hv⟩ else 0) :=
  rfl

/-- Evaluation of `zeroExtendSubgraph` on a vertex belonging to `J'.verts`. -/
@[simp, grind =]
theorem zeroExtendSubgraph_apply_mem {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    (hle : J' ≤ J) (y' : J'.verts → ℝ) (v : J'.verts) :
    zeroExtendSubgraph hle y' ⟨v.1, hle.1 v.2⟩ = y' v := by
  classical
  rw [zeroExtendSubgraph_def]
  simp [v.2]

/-- Evaluation of `zeroExtendSubgraph` at `v : J.verts` when `v.1 ∈ J'.verts`. -/
theorem zeroExtendSubgraph_apply_of_mem {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    (hle : J' ≤ J) (y' : J'.verts → ℝ) {v : J.verts} (hv : v.1 ∈ J'.verts) :
    zeroExtendSubgraph hle y' v = y' ⟨v.1, hv⟩ := by
  classical
  rw [zeroExtendSubgraph_def]
  simp [hv]

/-- Evaluation of `zeroExtendSubgraph` at `v : J.verts` when `v.1 ∉ J'.verts`. -/
@[simp, grind =]
theorem zeroExtendSubgraph_apply_notMem {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    (hle : J' ≤ J) (y' : J'.verts → ℝ) {v : J.verts} (hv : v.1 ∉ J'.verts) :
    zeroExtendSubgraph hle y' v = 0 := by
  classical
  rw [zeroExtendSubgraph_def]
  simp [hv]

/-- Zero-extension of the zero vector is the zero vector. -/
@[simp]
theorem zeroExtendSubgraph_zero {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    (hle : J' ≤ J) : zeroExtendSubgraph hle (0 : J'.verts → ℝ) = 0 := by
  classical
  ext v
  simp [zeroExtendSubgraph_def]

/-- Support inclusion for `zeroExtendSubgraph`: every nonzero coordinate lies in `J'.verts`. -/
theorem zeroExtendSubgraph_support {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    (hle : J' ≤ J) (y' : J'.verts → ℝ) {v : J.verts}
    (hv : v ∈ Function.support (zeroExtendSubgraph hle y')) : v.1 ∈ J'.verts := by
  by_contra hnot
  rw [Function.mem_support, zeroExtendSubgraph_apply_notMem hle y' hnot] at hv
  exact hv rfl

/-- Weighted sum over `J.verts` against `zeroExtendSubgraph` equals the corresponding sum over
`J'.verts`. -/
theorem zeroExtendSubgraph_sum_mul {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    [Fintype J'.verts] [Fintype J.verts] (hle : J' ≤ J) (c : J.verts → ℝ) (y' : J'.verts → ℝ) :
    ∑ v : J.verts, c v * zeroExtendSubgraph hle y' v =
      ∑ v : J'.verts, c ⟨v.1, hle.1 v.2⟩ * y' v := by
  classical
  let f : J'.verts ↪ J.verts :=
    ⟨fun v ↦ ⟨v.1, hle.1 v.2⟩, fun a b h ↦ by cases a; cases b; simpa using h⟩
  have hzero : ∀ v : J.verts, v ∉ Finset.univ.map f →
      c v * zeroExtendSubgraph hle y' v = 0 := fun v hv ↦ by
    have hnot : v.1 ∉ J'.verts := fun hmem ↦ by
      apply hv
      refine Finset.mem_map.mpr ⟨⟨v.1, hmem⟩, Finset.mem_univ _, ?_⟩
      ext; rfl
    rw [zeroExtendSubgraph_apply_notMem hle y' hnot, mul_zero]
  calc
    ∑ v : J.verts, c v * zeroExtendSubgraph hle y' v
        = ∑ v ∈ Finset.univ.map f, c v * zeroExtendSubgraph hle y' v :=
      (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ hzero v hv).symm
    _ = ∑ v : J'.verts, c (f v) * zeroExtendSubgraph hle y' (f v) :=
      Finset.sum_map Finset.univ f _
    _ = ∑ v : J'.verts, c ⟨v.1, hle.1 v.2⟩ * y' v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change c ⟨v.1, hle.1 v.2⟩ * zeroExtendSubgraph hle y' ⟨v.1, hle.1 v.2⟩ = _
      rw [zeroExtendSubgraph_apply_mem]

/-- Total mass (objective value) is preserved by `zeroExtendSubgraph`. -/
theorem zeroExtendSubgraph_sum {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    [Fintype J'.verts] [Fintype J.verts] (hle : J' ≤ J) (y' : J'.verts → ℝ) :
    fixedSizeObj (zeroExtendSubgraph hle y') = fixedSizeObj y' := by
  simpa [fixedSizeObj_def] using zeroExtendSubgraph_sum_mul hle (fun _ ↦ 1) y'

/-- Zero-extension preserves mixed-binary feasibility of the fixed-size formulation (`1 ≤ q`) from
a subgraph `J' ≤ J` to `J`. -/
theorem fixedSizeIntFeasible_zeroExtendSubgraph {V : Type*} {G₀ : SimpleGraph V}
    {J' J : G₀.Subgraph} [Fintype J'.verts] [Fintype J.verts]
    [DecidableRel J'.coe.Adj] [DecidableRel J.coe.Adj]
    (hle : J' ≤ J) {q : ℕ} (hq : 1 ≤ q) {y' : J'.verts → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible J'.coe q y' z) :
    FixedSizeIntFeasible J.coe q (zeroExtendSubgraph hle y') z := by
  classical
  rw [fixedSizeIntFeasible_iff hq] at hfeas ⊢
  rcases hfeas with ⟨rfl, rfl⟩ | ⟨C', hC', rfl, rfl⟩
  · exact Or.inl ⟨zeroExtendSubgraph_zero hle, rfl⟩
  · let f : J'.verts ↪ J.verts :=
      ⟨fun v ↦ ⟨v.1, hle.1 v.2⟩, fun a b h ↦ by cases a; cases b; simpa using h⟩
    let C : Finset J.verts := C'.map f
    have hC_clique : J.coe.IsNClique q C := by
      refine ⟨fun u hu v hv huv ↦ ?_, by simpa [C] using hC'.card_eq⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h ↦ huv (congrArg f h)
      exact hle.2 (hC'.isClique (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)
    refine Or.inr ⟨C, hC_clique, ?_, rfl⟩
    ext v
    by_cases hv : v.1 ∈ J'.verts
    · rw [zeroExtendSubgraph_apply_of_mem hle _ hv]
      have hmem : v ∈ C ↔ (⟨v.1, hv⟩ : J'.verts) ∈ C' := by
        simp only [C, Finset.mem_map, f]
        constructor
        · rintro ⟨a, ha, haeq⟩
          have hval : a.1 = v.1 := congrArg Subtype.val haeq
          have : a = ⟨v.1, hv⟩ := Subtype.ext hval
          rwa [← this]
        · intro h
          exact ⟨⟨v.1, hv⟩, h, Subtype.ext rfl⟩
      by_cases h' : (⟨v.1, hv⟩ : J'.verts) ∈ C' <;> simp [hmem, h']
    · rw [zeroExtendSubgraph_apply_notMem hle _ hv]
      have hnot : v ∉ C := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨a, _, haeq⟩
        have : v.1 = a.1 := (congrArg Subtype.val haeq).symm
        exact hv (this ▸ a.2)
      simp [hnot]

/-- An inequality valid for all cliques of `J.coe` restricts to one valid for all cliques of
`J'.coe` whenever `J' ≤ J`. -/
theorem validForAllCliques_coe_of_le {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    (hle : J' ≤ J) {c : J.verts → ℝ} {r : ℝ} (hc : ValidForAllCliques J.coe c r) :
    ValidForAllCliques J'.coe (fun v ↦ c ⟨v.1, hle.1 v.2⟩) r := by
  classical
  intro C' hC'
  let f : J'.verts ↪ J.verts :=
    ⟨fun v ↦ ⟨v.1, hle.1 v.2⟩, fun a b h ↦ by cases a; cases b; simpa using h⟩
  have hC_clique : J.coe.IsClique ((C'.map f : Finset J.verts) : Set J.verts) := by
    intro u hu v hv huv
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ huv (congrArg f h)
    exact hle.2 (hC' (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)
  have hsum : ∑ v ∈ C', c ⟨v.1, hle.1 v.2⟩ = ∑ u ∈ C'.map f, c u := by
    rw [Finset.sum_map]
    rfl
  rw [hsum]
  exact hc (C'.map f) hC_clique

/-- Scaled cut transfer across `J' ≤ J` on `Subgraph.coe` for any target `q' ≥ 1`. -/
theorem validScaledCut_coe_of_le {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    [Fintype J'.verts] [DecidableRel J'.coe.Adj] (hle : J' ≤ J) {q' : ℕ} (hq' : 1 ≤ q')
    {c : J.verts → ℝ} {r : ℝ} (hc : ValidForAllCliques J.coe c r) :
    ValidScaledCut J'.coe q' (fun v ↦ c ⟨v.1, hle.1 v.2⟩) r :=
  validScaledCut_of_validForCliques hq'
    ((validForAllCliques_coe_of_le hle hc).validForCliques q')

/-- Unscaled cut transfer across `J' ≤ J` on `Subgraph.coe` for any target `q' ≥ 1` and `r ≥ 0`. -/
theorem validUnscaledCut_coe_of_le {V : Type*} {G₀ : SimpleGraph V} {J' J : G₀.Subgraph}
    [Fintype J'.verts] [DecidableRel J'.coe.Adj] (hle : J' ≤ J) {q' : ℕ} (hq' : 1 ≤ q')
    {c : J.verts → ℝ} {r : ℝ} (hr : 0 ≤ r) (hc : ValidForAllCliques J.coe c r) :
    ValidUnscaledCut J'.coe q' (fun v ↦ c ⟨v.1, hle.1 v.2⟩) r :=
  validUnscaledCut_of_validScaledCut hr (validScaledCut_coe_of_le hle hq' hc)

/-- Scaled cut reuse across increasing $q$-truss targets (`main.tex:664`): for `q ≤ q'` and
`1 ≤ q'`, a cut valid for all cliques of `(qTruss H₀ q).coe` yields a valid $z$-scaled cut on
`(qTruss H₀ q').coe` at target `q'`. -/
theorem validScaledCut_qTruss_coe_of_le {V : Type*} [Fintype V] {H₀ : SimpleGraph V}
    {q q' : ℕ} (hqq : q ≤ q') (hq' : 1 ≤ q')
    [Fintype (qTruss H₀ q').verts] [DecidableRel (qTruss H₀ q').coe.Adj]
    {c : (qTruss H₀ q).verts → ℝ} {r : ℝ}
    (hc : ValidForAllCliques (qTruss H₀ q).coe c r) :
    ValidScaledCut (qTruss H₀ q').coe q'
      (fun v ↦ c ⟨v.1, (qTruss_anti hqq).1 v.2⟩) r :=
  validScaledCut_coe_of_le (qTruss_anti hqq) hq' hc

/-- Unscaled cut reuse across increasing $q$-truss targets on `Subgraph.coe` (`r ≥ 0`). -/
theorem validUnscaledCut_qTruss_coe_of_le {V : Type*} [Fintype V] {H₀ : SimpleGraph V}
    {q q' : ℕ} (hqq : q ≤ q') (hq' : 1 ≤ q')
    [Fintype (qTruss H₀ q').verts] [DecidableRel (qTruss H₀ q').coe.Adj]
    {c : (qTruss H₀ q).verts → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hc : ValidForAllCliques (qTruss H₀ q).coe c r) :
    ValidUnscaledCut (qTruss H₀ q').coe q'
      (fun v ↦ c ⟨v.1, (qTruss_anti hqq).1 v.2⟩) r :=
  validUnscaledCut_coe_of_le (qTruss_anti hqq) hq' hr hc

/-- Monotonicity of `ValidForAllCliques` under `SimpleGraph` inclusion `H' ≤ H`. -/
theorem validForAllCliques_mono {U : Type*} {H' H : SimpleGraph U} (h : H' ≤ H)
    {c : U → ℝ} {r : ℝ} (hc : ValidForAllCliques H c r) :
    ValidForAllCliques H' c r :=
  fun C hC ↦ hc C (hC.mono h)

/-- An inequality valid for all cliques of `J.spanningCoe` remains valid for all cliques of
`J'.spanningCoe` whenever `J' ≤ J`. -/
theorem validForAllCliques_spanningCoe_of_le {V : Type*} {G₀ : SimpleGraph V}
    {J' J : G₀.Subgraph} (hle : J' ≤ J) {c : V → ℝ} {r : ℝ}
    (hc : ValidForAllCliques J.spanningCoe c r) :
    ValidForAllCliques J'.spanningCoe c r :=
  validForAllCliques_mono (fun _ _ hadj ↦ hle.2 hadj) hc

/-- Scaled cut reuse across increasing $q$-truss targets on `Subgraph.spanningCoe` (`main.tex:664`):
for `q ≤ q'` and `1 ≤ q'`, cuts valid for all cliques of `(qTruss H₀ q).spanningCoe` remain valid
$z$-scaled cuts on `(qTruss H₀ q').spanningCoe` at target `q'`. -/
theorem validScaledCut_qTruss_spanningCoe_of_le {V : Type*} [Fintype V] {H₀ : SimpleGraph V}
    {q q' : ℕ} (hqq : q ≤ q') (hq' : 1 ≤ q')
    [DecidableRel (qTruss H₀ q').spanningCoe.Adj] {c : V → ℝ} {r : ℝ}
    (hc : ValidForAllCliques (qTruss H₀ q).spanningCoe c r) :
    ValidScaledCut (qTruss H₀ q').spanningCoe q' c r :=
  validScaledCut_of_validForCliques hq'
    ((validForAllCliques_spanningCoe_of_le (qTruss_anti hqq) hc).validForCliques q')

/-- Unscaled cut reuse across increasing $q$-truss targets on `Subgraph.spanningCoe` (`r ≥ 0`). -/
theorem validUnscaledCut_qTruss_spanningCoe_of_le {V : Type*} [Fintype V] {H₀ : SimpleGraph V}
    {q q' : ℕ} (hqq : q ≤ q') (hq' : 1 ≤ q')
    [DecidableRel (qTruss H₀ q').spanningCoe.Adj] {c : V → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hc : ValidForAllCliques (qTruss H₀ q).spanningCoe c r) :
    ValidUnscaledCut (qTruss H₀ q').spanningCoe q' c r :=
  validUnscaledCut_of_validScaledCut hr
    (validScaledCut_qTruss_spanningCoe_of_le hqq hq' hc)

/-- Any vertex deleted from a subgraph `J'` (`i ∉ J'.verts`) has `y i = 0` in every mixed-binary
feasible solution of the fixed-size model on `J'.spanningCoe` for `q' ≥ 2`. -/
theorem eq_zero_of_fixedSizeIntFeasible_spanningCoe_notMem {V : Type*} [Fintype V]
    {G₀ : SimpleGraph V} {J' : G₀.Subgraph} [DecidableRel J'.spanningCoe.Adj]
    {q' : ℕ} (hq' : 2 ≤ q') {y : V → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible J'.spanningCoe q' y z) {i : V} (hi : i ∉ J'.verts) :
    y i = 0 := by
  classical
  have h1 : 1 ≤ q' := by omega
  rw [fixedSizeIntFeasible_iff h1] at hfeas
  rcases hfeas with ⟨rfl, _⟩ | ⟨C, hC, rfl, _⟩
  · rfl
  · have hiC : i ∉ C := fun himem ↦ by
      have hcard : 2 ≤ C.card := hC.card_eq.symm ▸ hq'
      have hex : ∃ j ∈ C, j ≠ i :=
        Finset.exists_mem_ne (Nat.lt_of_lt_of_le one_lt_two hcard) i
      rcases hex with ⟨j, hjC, hji⟩
      have hadj : J'.Adj i j :=
        hC.isClique (Finset.mem_coe.mpr himem) (Finset.mem_coe.mpr hjC) hji.symm
      exact hi (J'.edge_vert hadj)
    simp [hiC]

/-- Specialization to `qTruss H₀ q'` (`q' ≥ 2`): variables of deleted vertices
`i ∉ (qTruss H₀ q').verts` vanish automatically (`main.tex:664`). -/
theorem eq_zero_of_fixedSizeIntFeasible_qTruss_notMem {V : Type*} [Fintype V]
    {H₀ : SimpleGraph V} {q' : ℕ} (hq' : 2 ≤ q')
    [DecidableRel (qTruss H₀ q').spanningCoe.Adj] {y : V → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible (qTruss H₀ q').spanningCoe q' y z)
    {i : V} (hi : i ∉ (qTruss H₀ q').verts) : y i = 0 :=
  eq_zero_of_fixedSizeIntFeasible_spanningCoe_notMem hq' hfeas hi

/-- Shortest-path inequality on all cliques of `G₀`: for any shortest walk `p` in `G₀`,
its support indicator satisfies `ValidForAllCliques G₀ _ 2`. -/
theorem spCut_validForAllCliques {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}
    {u v : V} {p : G₀.Walk u v} (hp : (p.length : ℕ∞) = G₀.edist u v) :
    ValidForAllCliques G₀ (fun i ↦ if i ∈ p.support.toFinset then 1 else 0) 2 := by
  intro C hC
  have hsum : ∑ i ∈ C, (if i ∈ p.support.toFinset then (1 : ℝ) else 0) =
      ((C ∩ p.support.toFinset).card : ℝ) := by
    simp only [Finset.sum_boole]
    rw [Finset.filter_mem_eq_inter]
  rw [hsum]
  exact_mod_cast card_inter_support_le_two_of_isChordless
    (isPath_of_length_eq_edist p hp) (isChordless_of_length_eq_edist p hp) hC

/-- Shortest-path preprocessing cut transfer (`main.tex:662`) onto `J.coe` for any subgraph
`J : (auxGraph G k).Subgraph` (valid even when `J` is not induced):
`∑ j : J.verts with j.1 ∈ p.support.toFinset, y j ≤ 2 * z`. -/
theorem spCut_validScaledCut_subgraph_coe {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (J : (auxGraph G k).Subgraph)
    [Fintype J.verts] [DecidableRel J.coe.Adj]
    {u v : V} {p : (auxGraph G k).Walk u v}
    (hp : (p.length : ℕ∞) = (auxGraph G k).edist u v)
    {q : ℕ} (hq : 1 ≤ q) {y : J.verts → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible J.coe q y z) :
    ∑ j ∈ Finset.univ.filter (fun j : J.verts ↦ j.1 ∈ p.support.toFinset), y j ≤ 2 * z := by
  classical
  have hvalid_top : ValidForAllCliques (⊤ : (auxGraph G k).Subgraph).coe
      (fun j ↦ if j.1 ∈ p.support.toFinset then (1 : ℝ) else 0) 2 := by
    intro C hC
    let f : (⊤ : (auxGraph G k).Subgraph).verts ↪ V :=
      ⟨Subtype.val, Subtype.val_injective⟩
    have hC_map : (auxGraph G k).IsClique ((C.map f : Finset V) : Set V) := by
      intro x hx y hy hxy
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      exact hC (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (fun h ↦ hxy (congrArg f h))
    have hsumC : ∑ j ∈ C, (if j.1 ∈ p.support.toFinset then (1 : ℝ) else 0) =
        ∑ i ∈ C.map f, (if i ∈ p.support.toFinset then (1 : ℝ) else 0) := by
      rw [Finset.sum_map]
      rfl
    rw [hsumC]
    exact spCut_validForAllCliques hp (C.map f) hC_map
  have hscaled := validScaledCut_coe_of_le (le_top : J ≤ ⊤) hq hvalid_top y z hfeas
  have hsum :
      ∑ j : J.verts, (if j.1 ∈ p.support.toFinset then (1 : ℝ) else 0) * y j =
        ∑ j ∈ Finset.univ.filter (fun j : J.verts ↦ j.1 ∈ p.support.toFinset), y j := by
    have hite : ∀ j : J.verts,
        (if j.1 ∈ p.support.toFinset then (1 : ℝ) else 0) * y j =
          if j.1 ∈ p.support.toFinset then y j else 0 := fun j ↦ by split_ifs <;> ring
    simp only [hite, Finset.sum_filter]
  rwa [← hsum]

/-- Unscaled shortest-path preprocessing cut transfer onto `J.coe` for any subgraph `J`. -/
theorem spCut_validUnscaledCut_subgraph_coe {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (J : (auxGraph G k).Subgraph)
    [Fintype J.verts] [DecidableRel J.coe.Adj]
    {u v : V} {p : (auxGraph G k).Walk u v}
    (hp : (p.length : ℕ∞) = (auxGraph G k).edist u v)
    {q : ℕ} (hq : 1 ≤ q) {y : J.verts → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible J.coe q y z) :
    ∑ j ∈ Finset.univ.filter (fun j : J.verts ↦ j.1 ∈ p.support.toFinset), y j ≤ 2 := by
  have hz1 : z ≤ 1 := (fixedSizeIntFeasible_def J.coe q y z ▸ hfeas).2.2.2.2
  exact (spCut_validScaledCut_subgraph_coe J hp hq hfeas).trans (by nlinarith)

/-- Shortest-path preprocessing cut transfer (`main.tex:662`) onto `J.spanningCoe` for any
subgraph `J : (auxGraph G k).Subgraph`. -/
theorem spCut_validScaledCut_subgraph_spanningCoe {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (J : (auxGraph G k).Subgraph)
    [DecidableRel J.spanningCoe.Adj]
    {u v : V} {p : (auxGraph G k).Walk u v}
    (hp : (p.length : ℕ∞) = (auxGraph G k).edist u v)
    {q : ℕ} (hq : 1 ≤ q) {y : V → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible J.spanningCoe q y z) :
    ∑ i ∈ p.support.toFinset, y i ≤ 2 * z :=
  spCut_validScaledCut (fun _ _ h ↦ J.adj_sub h) hp hq hfeas

/-- Shortest-path cut transfer via `spCut_validScaledCut_of_embedding` when `J` is an induced
subgraph of `auxGraph G k`. -/
theorem spCut_validScaledCut_subgraph_coe_of_isInduced {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {J : (auxGraph G k).Subgraph} (hJ : J.IsInduced)
    [Fintype J.verts] [DecidableRel J.coe.Adj]
    {u v : V} {p : (auxGraph G k).Walk u v}
    (hp : (p.length : ℕ∞) = (auxGraph G k).edist u v)
    {q : ℕ} (hq : 1 ≤ q) {y : J.verts → ℝ} {z : ℝ}
    (hfeas : FixedSizeIntFeasible J.coe q y z) :
    ∑ j ∈ Finset.univ.filter (fun j : J.verts ↦ j.1 ∈ p.support.toFinset), y j ≤ 2 * z :=
  let f : J.coe ↪g auxGraph G k :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := by
        intro a b
        exact ⟨fun hadj ↦ hJ a.2 b.2 hadj, fun hadj ↦ J.adj_sub hadj⟩ }
  spCut_validScaledCut_of_embedding f hp hq hfeas

/-! #### Target-Dependence of Non-Selected-Vertex Cuts (`main.tex:664`) -/

/-- Monotonicity of the `\eqref{nsv-scaled}` LHS factor `(q - b - c)` in `q`: when `q < q'` and
`y(S) > (b - 1) * z`, keeping `q` fixed yields a strictly smaller LHS than `q'`. -/
theorem nsvScaledCut_lhs_strictMono {U : Type*} {S : Finset U} {q q' b c : ℕ}
    (hqq : q < q') {y : U → ℝ} {z : ℝ} (hy : ((b : ℝ) - 1) * z < ∑ i ∈ S, y i) :
    ((∑ i ∈ S, y i) - ((b : ℝ) - 1) * z) * ((q : ℝ) - b - c) <
      ((∑ i ∈ S, y i) - ((b : ℝ) - 1) * z) * ((q' : ℝ) - b - c) := by
  have hpos : 0 < (∑ i ∈ S, y i) - ((b : ℝ) - 1) * z := sub_pos.mpr hy
  have hlt : ((q : ℝ) - b - c) < ((q' : ℝ) - b - c) := by
    have hcast : (q : ℝ) < (q' : ℝ) := Nat.cast_lt.mpr hqq
    linarith
  exact mul_lt_mul_of_pos_left hlt hpos

/-- Explicit witness on `K₄ = (⊤ : SimpleGraph (Fin 4))` explaining why `\eqref{nsv-scaled}`
cannot be blindly reused across targets or with mismatched `P`:
1. At `q = 4`, with `S = {0}`, `b = 1`, `P = {1}`, `c = 1`, `R = {2, 3}`, `\eqref{nsv-scaled}`
   (`2 * y 0 ≤ y 2 + y 3`) is valid on all `FixedSizeIntFeasible ⊤ 4 y z`.
2. For `q = 3 < q' = 4` and `(y, z) = (1, 1)` (satisfying `y(S) > (b - 1) * z`), keeping `q = 3`
   gives a strictly smaller LHS (`1 < 2`).
3. Naively substituting the smaller target `q' = 3 < 4` into the `q = 4` cut fails on the `3`-clique
   `{0, 1, 2}` (`FixedSizeIntFeasible ⊤ 3 y 1` holds, while `2 * y 0 = 2 > 1 = y 2 + y 3`).
4. Using a mismatched restricted `P₀ = {1}` (`c = 1`, omitting `3` from `P` when `R = {2}`) at
   `q = 3` fails on the `3`-clique `{0, 1, 3}` (`1 * y 0 = 1 > 0 = y 2`). -/
theorem nsvScaledCut_target_dependence_witness :
    let K4 : SimpleGraph (Fin 4) := ⊤
    let S : Finset (Fin 4) := {0}
    let P : Finset (Fin 4) := {1}
    let R : Finset (Fin 4) := {2, 3}
    (∀ (y : Fin 4 → ℝ) (z : ℝ), FixedSizeIntFeasible K4 4 y z →
      ((∑ i ∈ S, y i) - ((1 : ℝ) - 1) * z) * ((4 : ℝ) - 1 - 1) ≤ ∑ i ∈ R, y i) ∧
    (let y₁ : Fin 4 → ℝ := fun _ ↦ 1
     ((1 : ℝ) - 1) * 1 < ∑ i ∈ S, y₁ i ∧
     ((∑ i ∈ S, y₁ i) - ((1 : ℝ) - 1) * 1) * ((3 : ℝ) - 1 - 1) <
       ((∑ i ∈ S, y₁ i) - ((1 : ℝ) - 1) * 1) * ((4 : ℝ) - 1 - 1)) ∧
    (∃ (y : Fin 4 → ℝ) (z : ℝ), FixedSizeIntFeasible K4 3 y z ∧
      ∑ i ∈ R, y i < ((∑ i ∈ S, y i) - ((1 : ℝ) - 1) * z) * ((4 : ℝ) - 1 - 1)) ∧
    ((K4.induce (P : Set (Fin 4))).cliqueNum = 1 ∧
      (K4.induce (({1, 3} : Finset (Fin 4)) : Set (Fin 4))).cliqueNum = 2 ∧
      ∃ (y : Fin 4 → ℝ) (z : ℝ), FixedSizeIntFeasible K4 3 y z ∧
        ∑ i ∈ ({2} : Finset (Fin 4)), y i <
          ((∑ i ∈ S, y i) - ((1 : ℝ) - 1) * z) * ((3 : ℝ) - 1 - 1)) := by
  intro K4 S P R
  have hb : (K4.induce (S : Set (Fin 4))).cliqueNum ≤ 1 := by
    simpa [S] using cliqueNum_induce_le_card K4 ({0} : Finset (Fin 4))
  have hc : (K4.induce (P : Set (Fin 4))).cliqueNum ≤ 1 := by
    simpa [P] using cliqueNum_induce_le_card K4 ({1} : Finset (Fin 4))
  have hc_eq : (K4.induce (P : Set (Fin 4))).cliqueNum = 1 := by
    apply le_antisymm hc
    let c1 : Finset (P : Set (Fin 4)) := {⟨1, by simp [P]⟩}
    have hc1 : (K4.induce (P : Set (Fin 4))).IsClique (c1 : Set (P : Set (Fin 4))) := by
      simp [c1]
    simpa [c1] using hc1.card_le_cliqueNum
  have hc_full : (K4.induce (({1, 3} : Finset (Fin 4)) : Set (Fin 4))).cliqueNum = 2 := by
    apply le_antisymm
    · simpa using cliqueNum_induce_le_card K4 ({1, 3} : Finset (Fin 4))
    · let p1 : (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := ⟨1, by simp⟩
      let p3 : (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := ⟨3, by simp⟩
      have hne : p1 ≠ p3 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
      let c2 : Finset (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := {p1, p3}
      have hc2 : (K4.induce (({1, 3} : Finset (Fin 4)) : Set (Fin 4))).IsClique (c2 : Set _) := by
        intro u hu v hv huv
        simp only [c2, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact show (1 : Fin 4) ≠ 3 by decide
        · exact show (3 : Fin 4) ≠ 1 by decide
        · exact absurd rfl huv
      have hcard2 : c2.card = 2 := Finset.card_pair hne
      exact hcard2 ▸ hc2.card_le_cliqueNum
  let yBar : Fin 4 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hyBar : ∀ i : Fin 4, 0 ≤ yBar i := fun i ↦ by dsimp [yBar]; split_ifs <;> norm_num
  have hP_eq : nsvSetP K4 S 1 yBar = P := by
    ext i
    rw [mem_nsvSetP_iff]
    fin_cases i
    · simp [S, P]
    · refine ⟨fun _ ↦ by simp [P], fun _ ↦ ⟨by simp [S], by norm_num [yBar], ?_⟩⟩
      exact Finset.one_le_card.mpr ⟨0, by simp [K4, S]⟩
    · simp [yBar, P]
    · simp [yBar, P]
  have hR_eq : nsvSetR K4 S 1 yBar = R := by
    ext i
    rw [mem_nsvSetR_iff]
    fin_cases i
    · simp [S, R]
    · simp [yBar, R]
    · refine ⟨fun _ ↦ by simp [R], fun _ ↦ ⟨by simp [S], by norm_num [yBar], ?_⟩⟩
      exact Finset.one_le_card.mpr ⟨0, by simp [K4, S]⟩
    · refine ⟨fun _ ↦ by simp [R], fun _ ↦ ⟨by simp [S], by norm_num [yBar], ?_⟩⟩
      exact Finset.one_le_card.mpr ⟨0, by simp [K4, S]⟩
  have hcP : (K4.induce (nsvSetP K4 S 1 yBar : Set (Fin 4))).cliqueNum ≤ 1 := by
    rw [hP_eq]; exact hc
  refine ⟨fun y z hfeas ↦ ?_, ?_, ?_, hc_eq, hc_full, ?_⟩
  · have hnsv := nonselected_validity hyBar hb hcP (by decide : 1 + 1 < 4) hfeas
    rw [hR_eq] at hnsv
    simpa using hnsv
  · intro y₁
    have hy : (((1 : ℕ) : ℝ) - 1) * 1 < ∑ i ∈ S, y₁ i := by simp [S, y₁]
    exact ⟨by simpa using hy,
      by simpa using nsvScaledCut_lhs_strictMono (b := 1) (c := 1) (by decide : 3 < 4) hy⟩
  · let C : Finset (Fin 4) := {0, 1, 2}
    have hC : K4.IsNClique 3 C := ⟨by simp [K4], by decide⟩
    refine ⟨fun i ↦ if i ∈ C then 1 else 0, 1,
      (fixedSizeIntFeasible_iff (by decide : 1 ≤ 3)).mpr (Or.inr ⟨C, hC, rfl, rfl⟩), ?_⟩
    have hR : (R ∩ C).card = 1 := by decide
    have hS : (S ∩ C).card = 1 := by decide
    have hsR : ∑ i ∈ R, (if i ∈ C then (1 : ℝ) else 0) = 1 := by
      simp [hR]
    have hsS : ∑ i ∈ S, (if i ∈ C then (1 : ℝ) else 0) = 1 := by
      simp [hS]
    rw [hsR, hsS]
    norm_num
  · let C : Finset (Fin 4) := {0, 1, 3}
    have hC : K4.IsNClique 3 C := ⟨by simp [K4], by decide⟩
    refine ⟨fun i ↦ if i ∈ C then 1 else 0, 1,
      (fixedSizeIntFeasible_iff (by decide : 1 ≤ 3)).mpr (Or.inr ⟨C, hC, rfl, rfl⟩), ?_⟩
    have hR0 : ({2} ∩ C : Finset (Fin 4)) = ∅ := by decide
    have hS : (S ∩ C).card = 1 := by decide
    have hsR0 : ∑ i ∈ ({2} : Finset (Fin 4)), (if i ∈ C then (1 : ℝ) else 0) = 0 := by
      simp [hR0]
    have hsS : ∑ i ∈ S, (if i ∈ C then (1 : ℝ) else 0) = 1 := by
      simp [hS]
    rw [hsR0, hsS]
    norm_num

end ZeroExtensionAndCutReuse

/-! ### 2. Fixed-Size Subproblem Optimality and Theorem `thm:framework-correctness` -/

section SequentialFramework

/-- Mixed-binary feasibility of the target-$q$ fixed-size subproblem on the reduced subgraph
`(H q).coe` augmented by an arbitrary cut predicate `validCut q`. -/
def SubproblemIntFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (H : ℕ → (auxGraph G k).Subgraph)
    (validCut : ∀ q, ((H q).verts → ℝ) → ℝ → Prop)
    (q : ℕ) (y : (H q).verts → ℝ) (z : ℝ) : Prop := by
  classical
  exact FixedSizeIntFeasible (H q).coe q y z ∧ validCut q y z

/-- Definitional unfolding of `Arxiv261120957.SubproblemIntFeasible`. -/
theorem subproblemIntFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (H : ℕ → (auxGraph G k).Subgraph)
    (validCut : ∀ q, ((H q).verts → ℝ) → ℝ → Prop)
    (q : ℕ) (y : (H q).verts → ℝ) (z : ℝ) :
    SubproblemIntFeasible G k H validCut q y z =
      (by
        classical
        exact FixedSizeIntFeasible (H q).coe q y z ∧ validCut q y z) :=
  rfl

/-- Characterization of `Arxiv261120957.SubproblemIntFeasible` with explicit `Fintype` and
`DecidableRel` instances. -/
theorem subproblemIntFeasible_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {H : ℕ → (auxGraph G k).Subgraph}
    {validCut : ∀ q, ((H q).verts → ℝ) → ℝ → Prop}
    {q : ℕ} [Fintype (H q).verts] [DecidableRel (H q).coe.Adj]
    {y : (H q).verts → ℝ} {z : ℝ} :
    SubproblemIntFeasible G k H validCut q y z ↔
      FixedSizeIntFeasible (H q).coe q y z ∧ validCut q y z := by
  rw [subproblemIntFeasible_def]
  convert Iff.rfl

/-- Lift a `q`-clique preserved in `J.spanningCoe` with `(C : Set V) ⊆ J.verts` to a `q`-clique in
`J.coe`. -/
theorem exists_isNClique_coe_of_spanningCoe {V : Type*} {G₀ : SimpleGraph V}
    {J : G₀.Subgraph} {q : ℕ} {C : Finset V}
    (hsub : (C : Set V) ⊆ J.verts) (hC : J.spanningCoe.IsNClique q C) :
    ∃ C' : Finset J.verts, J.coe.IsNClique q C' := by
  let f : C → J.verts := fun x ↦ ⟨x.1, hsub x.2⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by cases a; cases b; simpa [f] using h
  let C' : Finset J.verts := C.attach.map ⟨f, hf_inj⟩
  refine ⟨C', fun u hu v hv huv ↦ ?_, by simpa [C'] using hC.card_eq⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨b, _, rfl⟩
  have hab : a.1 ≠ b.1 := fun h ↦ huv (Subtype.ext h)
  exact hC.isClique (Finset.mem_coe.mpr a.2) (Finset.mem_coe.mpr b.2) hab

/-- Project a `q`-clique in `J.coe` back to a `q`-clique in `G₀`. -/
theorem isNClique_of_subgraph_coe {V : Type*} {G₀ : SimpleGraph V} {J : G₀.Subgraph}
    {q : ℕ} {C' : Finset J.verts} (hC' : J.coe.IsNClique q C') :
    G₀.IsNClique q (C'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  refine ⟨fun u hu v hv huv ↦ ?_, by simpa using hC'.card_eq⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h ↦ huv (congrArg Subtype.val h)
  exact J.adj_sub (hC'.isClique (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)

/-- Fixed-size subproblem optimality (`main.tex:671`): for any `1 ≤ q ≤ qMax`, under clique
preservation of `H q` and validity of `validCut q` on `0` and `q`-clique indicators (with no
completeness assumption):
1. `(0, 0)` is subproblem feasible.
2. Every subproblem feasible `(y, z)` has `fixedSizeObj y ≤ q`.
3. Optimum `q` is attained iff `auxGraph G k` contains a `q`-clique.
4. Otherwise every subproblem feasible `(y, z)` has `fixedSizeObj y = 0`. -/
theorem subproblem_optimality {V : Type*} [Fintype V] {G : SimpleGraph V} {k qMax : ℕ}
    {H : ℕ → (auxGraph G k).Subgraph}
    (hH : ∀ q, 1 ≤ q → q ≤ qMax → ∀ C : Finset V, (auxGraph G k).IsNClique q C →
      (C : Set V) ⊆ (H q).verts ∧ (H q).spanningCoe.IsNClique q C)
    {validCut : ∀ q, ((H q).verts → ℝ) → ℝ → Prop}
    (hCut0 : ∀ q, 1 ≤ q → q ≤ qMax → validCut q 0 0)
    (hCutC : ∀ q, 1 ≤ q → q ≤ qMax →
      ∀ C : Finset (H q).verts, (H q).coe.IsNClique q C →
        validCut q (fun v ↦ by classical exact if v ∈ C then 1 else 0) 1)
    {q : ℕ} (hq1 : 1 ≤ q) (hqMax : q ≤ qMax) [Fintype (H q).verts] :
    SubproblemIntFeasible G k H validCut q 0 0 ∧
      (∀ y z, SubproblemIntFeasible G k H validCut q y z → fixedSizeObj y ≤ (q : ℝ)) ∧
      ((∃ y z, SubproblemIntFeasible G k H validCut q y z ∧ fixedSizeObj y = (q : ℝ)) ↔
        ∃ C : Finset V, (auxGraph G k).IsNClique q C) ∧
      ((¬ ∃ C : Finset V, (auxGraph G k).IsNClique q C) →
        ∀ y z, SubproblemIntFeasible G k H validCut q y z → fixedSizeObj y = 0) := by
  classical
  have hzero : SubproblemIntFeasible G k H validCut q 0 0 := by
    rw [subproblemIntFeasible_iff]
    refine ⟨(fixedSizeIntFeasible_iff hq1).mpr (Or.inl ⟨rfl, rfl⟩), hCut0 q hq1 hqMax⟩
  have hle : ∀ y z, SubproblemIntFeasible G k H validCut q y z → fixedSizeObj y ≤ (q : ℝ) := by
    intro y z hyz
    rw [subproblemIntFeasible_iff] at hyz
    have hobj := fixedSizeIntFeasible_obj_le hq1 hyz.1
    split_ifs at hobj
    · exact hobj
    · exact hobj.trans (Nat.cast_nonneg q)
  have heq_iff :
      (∃ y z, SubproblemIntFeasible G k H validCut q y z ∧ fixedSizeObj y = (q : ℝ)) ↔
        ∃ C : Finset V, (auxGraph G k).IsNClique q C := by
    constructor
    · rintro ⟨y, z, hyz, hobj⟩
      rw [subproblemIntFeasible_iff, fixedSizeIntFeasible_iff hq1] at hyz
      rcases hyz.1 with ⟨rfl, rfl⟩ | ⟨C', hC', _, _⟩
      · simp only [fixedSizeObj_def, Pi.zero_apply, Finset.sum_const_zero] at hobj
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
        linarith
      · exact ⟨_, isNClique_of_subgraph_coe hC'⟩
    · rintro ⟨C, hC⟩
      obtain ⟨hsub, hsp⟩ := hH q hq1 hqMax C hC
      obtain ⟨C', hC'⟩ := exists_isNClique_coe_of_spanningCoe hsub hsp
      let y : (H q).verts → ℝ := fun v ↦ by classical exact if v ∈ C' then 1 else 0
      have hcut_y : validCut q y 1 := hCutC q hq1 hqMax C' hC'
      have hy_eq : y = fun v ↦ if v ∈ C' then 1 else 0 := by
        ext v; simp [y]
      refine ⟨y, 1, subproblemIntFeasible_iff.mpr ⟨?_, hcut_y⟩, ?_⟩
      · rw [hy_eq]
        exact (fixedSizeIntFeasible_iff hq1).mpr (Or.inr ⟨C', hC', rfl, rfl⟩)
      · rw [hy_eq]
        simp [fixedSizeObj_def, hC'.card_eq]
  have hnone :
      (¬ ∃ C : Finset V, (auxGraph G k).IsNClique q C) →
        ∀ y z, SubproblemIntFeasible G k H validCut q y z → fixedSizeObj y = 0 := by
    intro hno y z hyz
    rw [subproblemIntFeasible_iff, fixedSizeIntFeasible_iff hq1] at hyz
    rcases hyz.1 with ⟨rfl, rfl⟩ | ⟨C', hC', _, _⟩
    · simp [fixedSizeObj_def]
    · exact False.elim (hno ⟨_, isNClique_of_subgraph_coe hC'⟩)
  exact ⟨hzero, hle, heq_iff, hnone⟩

/-- Recursive scan loop for the sequential procedure: starting at target `q` with incumbent
`best`, advances to `q + 1` with incumbent `q` while `q ≤ qMax` and `succeeds q`, and stops
with `best` otherwise. -/
noncomputable def seqLoop (succeeds : ℕ → Prop) (qMax q best : ℕ) : ℕ := by
  classical
  exact if q ≤ qMax then
    if succeeds q then seqLoop succeeds qMax (q + 1) q else best
  else best
termination_by qMax + 1 - q

/-- Definitional equation for `Arxiv261120957.seqLoop`. -/
theorem seqLoop_def (succeeds : ℕ → Prop) (qMax q best : ℕ) :
    seqLoop succeeds qMax q best =
      (by
        classical
        exact if q ≤ qMax then
          if succeeds q then seqLoop succeeds qMax (q + 1) q else best
        else best) := by
  rw [seqLoop]

/-- `seqLoop` returns `best` when `qMax < q`. -/
theorem seqLoop_eq_best_of_gt {succeeds : ℕ → Prop} {qMax q best : ℕ} (hq : qMax < q) :
    seqLoop succeeds qMax q best = best := by
  rw [seqLoop]
  split_ifs <;> first | rfl | omega

/-- `seqLoop` stops and returns `best` when `q ≤ qMax` and `¬ succeeds q`. -/
theorem seqLoop_eq_best_of_not {succeeds : ℕ → Prop} {qMax q best : ℕ}
    (hq : q ≤ qMax) (hnot : ¬ succeeds q) :
    seqLoop succeeds qMax q best = best := by
  rw [seqLoop]
  split_ifs
  rfl

/-- `seqLoop` advances to `q + 1` with incumbent `q` when `q ≤ qMax` and `succeeds q`. -/
theorem seqLoop_succ_of_succeeds {succeeds : ℕ → Prop} {qMax q best : ℕ}
    (hq : q ≤ qMax) (hs : succeeds q) :
    seqLoop succeeds qMax q best = seqLoop succeeds qMax (q + 1) q := by
  rw [seqLoop]
  split_ifs
  rfl

/-- When every target `r` in `[q, qMax]` succeeds, `seqLoop` returns `qMax` (if `q ≤ qMax`). -/
theorem seqLoop_eq_of_forall {succeeds : ℕ → Prop} {qMax q best : ℕ}
    (hall : ∀ r, q ≤ r → r ≤ qMax → succeeds r) :
    seqLoop succeeds qMax q best = if q ≤ qMax then qMax else best := by
  suffices h : ∀ d q best, qMax + 1 - q = d →
      (∀ r, q ≤ r → r ≤ qMax → succeeds r) →
      seqLoop succeeds qMax q best = if q ≤ qMax then qMax else best from
    h (qMax + 1 - q) q best rfl hall
  intro d
  induction d with
  | zero =>
    intro q best hd _
    have hgt : qMax < q := by omega
    rw [seqLoop_eq_best_of_gt hgt, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_le_of_lt hgt))]
  | succ d ih =>
    intro q best hd hall'
    by_cases hq : q ≤ qMax
    · rw [seqLoop_succ_of_succeeds hq (hall' q le_rfl hq),
        ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
      rw [ih (q + 1) q (by omega) (fun r hr1 hr2 ↦ hall' r (by omega) hr2)]
      split_ifs with hq1
      · rfl
      · omega
    · rw [seqLoop_eq_best_of_gt (Nat.lt_of_not_le hq), ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]

/-- When `r₀` is the least failing target in `[q, qMax]`, `seqLoop` returns `best` if `r₀ = q`,
and `r₀ - 1` otherwise. -/
theorem seqLoop_eq_pred_of_least_not {succeeds : ℕ → Prop} {qMax q best r₀ : ℕ}
    (hqr : q ≤ r₀) (hrMax : r₀ ≤ qMax) (hnot : ¬ succeeds r₀)
    (hprev : ∀ r, q ≤ r → r < r₀ → succeeds r) :
    seqLoop succeeds qMax q best = if r₀ = q then best else r₀ - 1 := by
  suffices h : ∀ d q best, r₀ - q = d → q ≤ r₀ → (∀ r, q ≤ r → r < r₀ → succeeds r) →
      seqLoop succeeds qMax q best = if r₀ = q then best else r₀ - 1 from
    h (r₀ - q) q best rfl hqr hprev
  intro d
  induction d with
  | zero =>
    intro q best hd hqr' _
    have heq : r₀ = q := by omega
    subst heq
    rw [seqLoop_eq_best_of_not hrMax hnot, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  | succ d ih =>
    intro q best hd hqr' hprev'
    have hlt : q < r₀ := by omega
    have hqMax : q ≤ qMax := le_trans hlt.le hrMax
    rw [seqLoop_succ_of_succeeds hqMax (hprev' q le_rfl hlt),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne')]
    rw [ih (q + 1) q (by omega) hlt (fun r hr1 hr2 ↦ hprev' r (by omega) hr2)]
    split_ifs <;> omega

/-- Exact behavioral characterization of `seqLoop succeeds qMax 1 0` for `1 ≤ qMax`. -/
theorem seqLoop_one_spec {succeeds : ℕ → Prop} {qMax : ℕ} (hqMax : 1 ≤ qMax) :
    ((∀ r, 1 ≤ r → r ≤ qMax → succeeds r) → seqLoop succeeds qMax 1 0 = qMax) ∧
      (∀ r₀, 1 ≤ r₀ → r₀ ≤ qMax → ¬ succeeds r₀ → (∀ r, 1 ≤ r → r < r₀ → succeeds r) →
        seqLoop succeeds qMax 1 0 = r₀ - 1) := by
  refine ⟨fun hall ↦ ?_, fun r₀ hr1 hrMax hnot hprev ↦ ?_⟩
  · simpa [hqMax] using seqLoop_eq_of_forall (best := 0) hall
  · rw [seqLoop_eq_pred_of_least_not hr1 hrMax hnot hprev]
    split_ifs with heq
    · subst heq; rfl
    · rfl

/-- Sequential scan of the branch-and-cut framework (`sec:solutionProceedure`): scans targets
`q = 1, 2, ..., qMax` in order, returning the largest achieved target before the first zero-optimum
subproblem (or `qMax` if every target up to `qMax` succeeds). -/
noncomputable def sequentialScan {V : Type*} [Fintype V] (G : SimpleGraph V) (k qMax : ℕ)
    (H : ℕ → (auxGraph G k).Subgraph) (validCut : ∀ q, ((H q).verts → ℝ) → ℝ → Prop) : ℕ :=
  seqLoop
    (fun q ↦ by
      classical
      exact ∃ y z, SubproblemIntFeasible G k H validCut q y z ∧ fixedSizeObj y = (q : ℝ))
    qMax 1 0

/-- Definitional unfolding of `Arxiv261120957.sequentialScan`. -/
theorem sequentialScan_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k qMax : ℕ)
    (H : ℕ → (auxGraph G k).Subgraph) (validCut : ∀ q, ((H q).verts → ℝ) → ℝ → Prop) :
    sequentialScan G k qMax H validCut =
      seqLoop
        (fun q ↦ by
          classical
          exact ∃ y z, SubproblemIntFeasible G k H validCut q y z ∧ fixedSizeObj y = (q : ℝ))
        qMax 1 0 :=
  rfl

private lemma exists_isNClique_of_le_cliqueNum {V : Type*} {G₀ : SimpleGraph V} {q : ℕ}
    (hq : q ≤ G₀.cliqueNum) : ∃ C : Finset V, G₀.IsNClique q C := by
  obtain ⟨M, hM⟩ := G₀.exists_isNClique_cliqueNum
  have hle : q ≤ M.card := hM.card_eq.symm ▸ hq
  obtain ⟨C, hCM, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨C, hM.isClique.subset (Finset.coe_subset.mpr hCM), hcard⟩

/-- **Theorem (`thm:framework-correctness`, `main.tex:666–674`)**: if `1 ≤ qMax` and
`α_k(G) ≤ qMax` (generalizing the paper's `Nonempty V` and `qMax ≤ |V|` assumptions), each
reduced subgraph `H q` preserves every `q`-clique of `auxGraph G k`, and every added cut at
target `q` is valid for `0` and for every surviving `q`-clique indicator (with no completeness
requirement), then `sequentialScan` returns `α_k(G)`. -/
theorem framework_correctness {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k qMax : ℕ}
    (hq1 : 1 ≤ qMax) (hqbound : G.distIndepNum k ≤ qMax)
    {H : ℕ → (auxGraph G k).Subgraph}
    (hH : ∀ q, 1 ≤ q → q ≤ qMax → ∀ C : Finset V, (auxGraph G k).IsNClique q C →
      (C : Set V) ⊆ (H q).verts ∧ (H q).spanningCoe.IsNClique q C)
    {validCut : ∀ q, ((H q).verts → ℝ) → ℝ → Prop}
    (hCut0 : ∀ q, 1 ≤ q → q ≤ qMax → validCut q 0 0)
    (hCutC : ∀ q, 1 ≤ q → q ≤ qMax →
      ∀ C : Finset (H q).verts, (H q).coe.IsNClique q C →
        validCut q (fun v ↦ by classical exact if v ∈ C then 1 else 0) 1) :
    sequentialScan G k qMax H validCut = G.distIndepNum k := by
  classical
  have hω_eq : (auxGraph G k).cliqueNum = G.distIndepNum k :=
    (distIndepNum_eq_cliqueNum_auxGraph G k).symm
  have hsuc_iff : ∀ q, 1 ≤ q → q ≤ qMax →
      ((∃ y z, SubproblemIntFeasible G k H validCut q y z ∧ fixedSizeObj y = (q : ℝ)) ↔
        ∃ C : Finset V, (auxGraph G k).IsNClique q C) := fun q hq_lo hq_hi ↦
    (subproblem_optimality hH hCut0 hCutC hq_lo hq_hi).2.2.1
  rw [sequentialScan_def]
  rcases Nat.lt_or_eq_of_le hqbound with hlt | heq
  · have hr_lt : G.distIndepNum k + 1 ≤ qMax := hlt
    have hr_ge : 1 ≤ G.distIndepNum k + 1 := Nat.le_add_left 1 _
    have hnot : ¬ (∃ y z,
        SubproblemIntFeasible G k H validCut (G.distIndepNum k + 1) y z ∧
          fixedSizeObj y = ((G.distIndepNum k + 1 : ℕ) : ℝ)) := by
      rw [hsuc_iff (G.distIndepNum k + 1) hr_ge hr_lt]
      rintro ⟨C, hC⟩
      have hle := hC.card_eq ▸ hC.isClique.card_le_cliqueNum
      omega
    have hprev : ∀ r, 1 ≤ r → r < G.distIndepNum k + 1 →
        ∃ y z, SubproblemIntFeasible G k H validCut r y z ∧ fixedSizeObj y = (r : ℝ) := by
      intro r hr1 hrlt
      have hrMax : r ≤ qMax := le_trans (Nat.le_of_lt_succ hrlt) hqbound
      rw [hsuc_iff r hr1 hrMax]
      exact exists_isNClique_of_le_cliqueNum (by omega)
    simpa using (seqLoop_one_spec hq1).2 (G.distIndepNum k + 1) hr_ge hr_lt hnot hprev
  · have hall : ∀ r, 1 ≤ r → r ≤ qMax →
        ∃ y z, SubproblemIntFeasible G k H validCut r y z ∧ fixedSizeObj y = (r : ℝ) := by
      intro r hr1 hrMax
      rw [hsuc_iff r hr1 hrMax]
      exact exists_isNClique_of_le_cliqueNum (by omega)
    rw [(seqLoop_one_spec hq1).1 hall, heq]

/-- Interrupted lower-bound property (`thm:framework-correctness`, `main.tex:667, 673, 681`):
if any target `b` (`1 ≤ b ≤ qMax`) succeeds in the subproblem (in particular, if the sequential
framework is interrupted at any stopping bound `qStop ≤ qMax`), the found `b`-clique witnesses
`b ≤ G.distIndepNum k`. -/
theorem framework_interrupted_lower_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k qMax b : ℕ} (hb1 : 1 ≤ b) (hbMax : b ≤ qMax)
    {H : ℕ → (auxGraph G k).Subgraph}
    (hH : ∀ q, 1 ≤ q → q ≤ qMax → ∀ C : Finset V, (auxGraph G k).IsNClique q C →
      (C : Set V) ⊆ (H q).verts ∧ (H q).spanningCoe.IsNClique q C)
    {validCut : ∀ q, ((H q).verts → ℝ) → ℝ → Prop}
    (hCut0 : ∀ q, 1 ≤ q → q ≤ qMax → validCut q 0 0)
    (hCutC : ∀ q, 1 ≤ q → q ≤ qMax →
      ∀ C : Finset (H q).verts, (H q).coe.IsNClique q C →
        validCut q (fun v ↦ by classical exact if v ∈ C then 1 else 0) 1)
    [Fintype (H b).verts]
    (hsuc : ∃ y z, SubproblemIntFeasible G k H validCut b y z ∧ fixedSizeObj y = (b : ℝ)) :
    b ≤ G.distIndepNum k ∧ ∃ C : Finset V, (auxGraph G k).IsNClique b C := by
  obtain ⟨C, hC⟩ := (subproblem_optimality hH hCut0 hCutC hb1 hbMax).2.2.1.mp hsuc
  have hle : b ≤ G.distIndepNum k := by
    rw [distIndepNum_eq_cliqueNum_auxGraph]
    exact hC.card_eq ▸ hC.isClique.card_le_cliqueNum
  exact ⟨hle, C, hC⟩

/-- Interrupted scan bound: if the sequential scan is stopped after target `qStop ≤ qMax`, the
incumbent `seqLoop ... qStop 1 0` is at most `G.distIndepNum k`. -/
theorem sequentialScan_interrupted_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k qMax qStop : ℕ} (hqStop : qStop ≤ qMax)
    {H : ℕ → (auxGraph G k).Subgraph}
    (hH : ∀ q, 1 ≤ q → q ≤ qMax → ∀ C : Finset V, (auxGraph G k).IsNClique q C →
      (C : Set V) ⊆ (H q).verts ∧ (H q).spanningCoe.IsNClique q C)
    {validCut : ∀ q, ((H q).verts → ℝ) → ℝ → Prop}
    (hCut0 : ∀ q, 1 ≤ q → q ≤ qMax → validCut q 0 0)
    (hCutC : ∀ q, 1 ≤ q → q ≤ qMax →
      ∀ C : Finset (H q).verts, (H q).coe.IsNClique q C →
        validCut q (fun v ↦ by classical exact if v ∈ C then 1 else 0) 1) :
    sequentialScan G k qStop H validCut ≤ G.distIndepNum k := by
  classical
  by_cases h1 : 1 ≤ qStop
  · by_cases hall : ∀ r, 1 ≤ r → r ≤ qStop →
        ∃ y z, SubproblemIntFeasible G k H validCut r y z ∧ fixedSizeObj y = (r : ℝ)
    · rw [sequentialScan_def, (seqLoop_one_spec h1).1 hall]
      exact (framework_interrupted_lower_bound h1 hqStop hH hCut0 hCutC
        (hall qStop h1 le_rfl)).1
    · push Not at hall
      let P : ℕ → Prop := fun r ↦
        1 ≤ r ∧ r ≤ qStop ∧
          ¬ ∃ y z, SubproblemIntFeasible G k H validCut r y z ∧ fixedSizeObj y = (r : ℝ)
      let r₀ := Nat.find (show ∃ r, P r from by
        rcases hall with ⟨r, hr1, hr2, hr3⟩
        exact ⟨r, hr1, hr2, fun ⟨y, z, hyz, hobj⟩ ↦ hr3 y z hyz hobj⟩)
      have hr₀ : P r₀ := Nat.find_spec _
      have hprev : ∀ r, 1 ≤ r → r < r₀ →
          ∃ y z, SubproblemIntFeasible G k H validCut r y z ∧ fixedSizeObj y = (r : ℝ) := by
        intro r hr1 hrlt
        by_contra hnot
        have hlt_find : r < r₀ := hrlt
        have hP : P r := ⟨hr1, le_trans hlt_find.le hr₀.2.1, hnot⟩
        exact Nat.find_min _ hlt_find hP
      rw [sequentialScan_def, (seqLoop_one_spec h1).2 r₀ hr₀.1 hr₀.2.1 hr₀.2.2 hprev]
      rcases Nat.eq_or_lt_of_le hr₀.1 with hreq | hrgt
      · rw [← hreq]
        exact Nat.zero_le _
      · have hm1_ge : 1 ≤ r₀ - 1 := by omega
        have hm1_le : r₀ - 1 ≤ qMax := by omega
        exact (framework_interrupted_lower_bound hm1_ge hm1_le hH hCut0 hCutC
          (hprev (r₀ - 1) hm1_ge (by omega))).1
  · have hq0 : qStop = 0 := by omega
    subst hq0
    rw [sequentialScan_def, seqLoop_eq_best_of_gt (by decide : 0 < 1)]
    exact Nat.zero_le _

/-! #### Canonical Instantiation (`spectralQMax` and `qTruss`) and `P_4` Witness -/

/-- For any nonempty finite graph `G`, `1 ≤ G.distIndepNum k`. -/
theorem one_le_distIndepNum {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    1 ≤ G.distIndepNum k := by
  obtain ⟨C, hC⟩ := exists_isNClique_one_of_nonempty (auxGraph G k)
  rw [distIndepNum_eq_cliqueNum_auxGraph]
  exact hC.card_eq ▸ hC.isClique.card_le_cliqueNum

/-- For any nonempty finite graph `G`, `1 ≤ spectralQMax G k`. -/
theorem one_le_spectralQMax {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    1 ≤ spectralQMax G k :=
  (one_le_distIndepNum G k).trans (distIndepNum_le_spectralQMax G k)

/-- Canonical reduced subgraph family for Section 5: unreduced `⊤` at `q = 1`, and `qTruss` of
`auxGraph G k` at `q ≥ 2`. -/
noncomputable def canonicalSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V) (k q : ℕ) :
    (auxGraph G k).Subgraph :=
  if q = 1 then ⊤ else qTruss (auxGraph G k) q

/-- Definitional unfolding of `Arxiv261120957.canonicalSubgraph`. -/
theorem canonicalSubgraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k q : ℕ) :
    canonicalSubgraph G k q = if q = 1 then ⊤ else qTruss (auxGraph G k) q :=
  rfl

/-- `canonicalSubgraph G k` preserves every `q`-clique of `auxGraph G k` for `1 ≤ q`. -/
theorem canonicalSubgraph_preserves_isNClique {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    ∀ q, 1 ≤ q → ∀ C : Finset V, (auxGraph G k).IsNClique q C →
      (C : Set V) ⊆ (canonicalSubgraph G k q).verts ∧
        (canonicalSubgraph G k q).spanningCoe.IsNClique q C := by
  intro q hq C hC
  rw [canonicalSubgraph_def]
  split_ifs with h1
  · refine ⟨Set.subset_univ _, fun u hu v hv huv ↦ ?_, hC.card_eq⟩
    exact hC.isClique hu hv huv
  · have hq2 : 2 ≤ q := by omega
    exact isNClique_qTruss_spanningCoe hq2 hC

/-- Canonical instantiation of Theorem `thm:framework-correctness` with
`qMax := spectralQMax G k` and `H := canonicalSubgraph G k`. -/
theorem framework_correctness_canonical {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ)
    {validCut : ∀ q, ((canonicalSubgraph G k q).verts → ℝ) → ℝ → Prop}
    (hCut0 : ∀ q, 1 ≤ q → q ≤ spectralQMax G k → validCut q 0 0)
    (hCutC : ∀ q, 1 ≤ q → q ≤ spectralQMax G k →
      ∀ C : Finset (canonicalSubgraph G k q).verts,
        (canonicalSubgraph G k q).coe.IsNClique q C →
          validCut q (fun v ↦ by classical exact if v ∈ C then 1 else 0) 1) :
    sequentialScan G k (spectralQMax G k) (canonicalSubgraph G k) validCut =
      G.distIndepNum k :=
  framework_correctness (one_le_spectralQMax G k) (distIndepNum_le_spectralQMax G k)
    (fun q hq _ C hC ↦ canonicalSubgraph_preserves_isNClique G k q hq C hC)
    hCut0 hCutC

/-- Canonical instantiation with explicit families of `ValidScaledCut` and `ValidUnscaledCut`
inequalities (covering cuts transferred from earlier targets `q₀ ≤ q` via `qTruss_anti` and
shortest-path preprocessing cuts). -/
theorem framework_correctness_canonical_cuts {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ)
    {ιS ιU : ℕ → Type*}
    (cS : ∀ q, ιS q → (canonicalSubgraph G k q).verts → ℝ) (rS : ∀ q, ιS q → ℝ)
    (cU : ∀ q, ιU q → (canonicalSubgraph G k q).verts → ℝ) (rU : ∀ q, ιU q → ℝ)
    (hS : ∀ q, 1 ≤ q → q ≤ spectralQMax G k → ∀ i : ιS q,
      by
        classical
        exact ValidScaledCut (canonicalSubgraph G k q).coe q (cS q i) (rS q i))
    (hU : ∀ q, 1 ≤ q → q ≤ spectralQMax G k → ∀ j : ιU q,
      by
        classical
        exact ValidUnscaledCut (canonicalSubgraph G k q).coe q (cU q j) (rU q j)) :
    let validCut : ∀ q, ((canonicalSubgraph G k q).verts → ℝ) → ℝ → Prop := fun q y z ↦
      (by
        classical
        exact (∀ i : ιS q, ∑ v : (canonicalSubgraph G k q).verts, cS q i v * y v ≤ rS q i * z) ∧
          (∀ j : ιU q, ∑ v : (canonicalSubgraph G k q).verts, cU q j v * y v ≤ rU q j))
    sequentialScan G k (spectralQMax G k) (canonicalSubgraph G k) validCut =
      G.distIndepNum k := by
  classical
  dsimp only
  refine framework_correctness_canonical G k (fun q hq1 hqMax ↦ ?_) (fun q hq1 hqMax C hC ↦ ?_)
  · refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · exact hS q hq1 hqMax i 0 0 ((fixedSizeIntFeasible_iff hq1).mpr (Or.inl ⟨rfl, rfl⟩))
    · exact hU q hq1 hqMax j 0 0 ((fixedSizeIntFeasible_iff hq1).mpr (Or.inl ⟨rfl, rfl⟩))
  · refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have h1 := hS q hq1 hqMax i (fun v ↦ if v ∈ C then 1 else 0) 1
        ((fixedSizeIntFeasible_iff hq1).mpr (Or.inr ⟨C, hC, rfl, rfl⟩))
      convert h1
    · have h1 := hU q hq1 hqMax j (fun v ↦ if v ∈ C then 1 else 0) 1
        ((fixedSizeIntFeasible_iff hq1).mpr (Or.inr ⟨C, hC, rfl, rfl⟩))
      convert h1

/-- End-to-end concrete witness on `SimpleGraph.pathGraph 4` at `k = 2`: the sequential
framework instantiated with `spectralQMax` and `canonicalSubgraph` (`qTruss`) returns
`2 = (SimpleGraph.pathGraph 4).distIndepNum 2`. -/
theorem pathGraph_four_two_sequentialScan :
    sequentialScan (SimpleGraph.pathGraph 4) 2
      (spectralQMax (SimpleGraph.pathGraph 4) 2)
      (canonicalSubgraph (SimpleGraph.pathGraph 4) 2)
      (fun _ _ _ ↦ True) = 2 ∧
      (2 : ℕ) = (SimpleGraph.pathGraph 4).distIndepNum 2 := by
  have h1 :
      sequentialScan (SimpleGraph.pathGraph 4) 2
        (spectralQMax (SimpleGraph.pathGraph 4) 2)
        (canonicalSubgraph (SimpleGraph.pathGraph 4) 2)
        (fun _ _ _ ↦ True) =
      (SimpleGraph.pathGraph 4).distIndepNum 2 :=
    framework_correctness_canonical (SimpleGraph.pathGraph 4) 2
      (fun _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial)
  have h2 : (SimpleGraph.pathGraph 4).distIndepNum 2 = 2 :=
    SimpleGraph.distIndepNum_pathGraph_four_two
  exact ⟨h1.trans h2, h2.symm⟩

end SequentialFramework

end Arxiv261120957
