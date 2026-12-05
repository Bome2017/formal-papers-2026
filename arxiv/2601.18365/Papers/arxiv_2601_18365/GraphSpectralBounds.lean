module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Barbarino, "A short note on
   $A_\alpha$-eigenvalues for simple graphs", arXiv:2601.18365 (v1),
   https://arxiv.org/abs/2601.18365. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjRadius
public import Papers.arxiv_2601_18365.BoundComparison

import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic

/-!
# Graph-Theoretic $A_\alpha$-Spectral Radius Bounds and Conjecture Resolution

This module connects the algebraic bound comparison in `Papers.arxiv_2601_18365.BoundComparison`
to Nikiforov's convex adjacency matrix $A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$ and
its spectral radius $\lambda_1(A_\alpha(G))$ via
`PaperLib.Combinatorics.SpectralGraph.ConvexAdjRadius`.

## Main declarations

- **Algebraic-to-spectral bridges and matrix properties**:
  `nikiforovBound_eq_nikiforovAlphaBound`, `silvaBound_eq_silvaAlphaBound`,
  `nikiforovBound_nat_eq_nikiforovAlphaBound`, `silvaBound_nat_eq_silvaAlphaBound`,
  `convexAdjMatrix_properties`.
- **Nikiforov's maximum-degree spectral radius bound**:
  `proposition_bound1_ineq`, `proposition_bound1_eigenvalue_ineq`, `proposition_bound1_eq_iff`,
  `proposition_bound1_eq_iff_of_two_le_card`, `proposition_bound1_eigenvalue_eq_iff`,
  `proposition_bound1_ineq_at_zero`, `proposition_bound1_eq_iff_at_zero`,
  `proposition_bound1_eq_at_one`.
- **Silva Jr.–Oliveira–Costa's minimum/maximum-degree spectral radius bound**:
  `theorem_bound2_ineq`, `theorem_bound2_eigenvalue_ineq`, `theorem_bound2_eq_iff`,
  `theorem_bound2_eigenvalue_eq_iff`, `theorem_bound2_eq_at_one`.
- **Conjecture formulation and graph-theoretic resolution**:
  `SilvaConjectureAt`, `silvaConjectureAt_def`, `silvaConjectureAt_iff_expanded`,
  `silvaConjectureAt_iff_halved`, `SilvaConjecture`, `silvaConjecture_def`,
  `silvaConjectureAt_of_one_le_minDegree`, `silvaConjectureAt_of_isRegularOfDegree`,
  `silvaConjectureAt_strict_of_isRegularOfDegree`,
  `silvaBound_dominates_and_le_convexAdjSpectralRadius`,
  `silvaConjectureAt_strict_of_two_le_minDegree`,
  `disconnected_of_minDegree_eq_zero_of_two_le_card`, `silvaConjectureAt_of_connected`,
  `silvaConjectureAt_reversed_of_minDegree_eq_zero`,
  `silvaConjectureAt_strict_reversed_of_minDegree_eq_zero`,
  `silvaConjectureAt_forall_alpha_iff`, `graph_boundComparison_trichotomy`,
  `not_silvaConjecture`, `not_silvaConjecture_of_two_le_card_of_maxDegree_pos`.
- **Intended-domain witnesses and Section 1 boundary counterexamples**:
  `diamondGraph`, `diamondGraph_adj`, `diamondGraph_connected`, `diamondGraph_minDegree`,
  `diamondGraph_maxDegree`, `diamondGraph_strict_improvement_and_spectral_radius`,
  `starGraph_three_equality_witness`, `bound1_edgeless_counterexample`,
  `bound1_bound2_alpha_one_star_counterexample`.

## Source correspondence

Formalizes Section 1 (`Introduction`) and the graph-theoretic resolution of Conjecture 1
(`\ref{conj}`) in `main.tex` (`arXiv:2601.18365v1`).

## Formalization notes

See `Papers/arxiv_2601_18365/README.md` (`## Formalization Notes`):
1. In Section 1, Proposition 1 (`\ref{bound1}`), the inequality requires $\Delta > 0$ when
   $\alpha \in (0, 1]$ (witnessed by `bound1_edgeless_counterexample` on $K_1 \cong K_{1, 0}$ for
   $0 < \alpha \le 1$, which also refutes the converse star characterization for $0 < \alpha \le 1$,
   whereas at $\alpha = 0$ both `proposition_bound1_ineq_at_zero` and
   `proposition_bound1_eq_iff_at_zero` hold without $\Delta > 0$).
2. In Section 1, Proposition 1 (`\ref{bound1}`) and Theorem 1 (`\ref{bound2}`), the connected
   star equality characterizations require $\alpha < 1$ (witnessed by
   `bound1_bound2_alpha_one_star_counterexample` on $K_3$ at $\alpha = 1$).
-/

public section

namespace Papers.arxiv_2601_18365

open scoped Matrix Matrix.Norms.L2Operator Papers.arxiv_2601_18365

/-! ### 1. Bridges and Convex Adjacency Matrix Properties -/

/-- Bridge identifying `nikiforovBound` with `SimpleGraph.nikiforovAlphaBound`. -/
theorem nikiforovBound_eq_nikiforovAlphaBound (Δ α : ℝ) :
    nikiforovBound Δ α = SimpleGraph.nikiforovAlphaBound Δ α :=
  rfl

/-- Bridge identifying `silvaBound` with `SimpleGraph.silvaAlphaBound`. -/
theorem silvaBound_eq_silvaAlphaBound (δ Δ α : ℝ) :
    silvaBound δ Δ α = SimpleGraph.silvaAlphaBound δ Δ α :=
  rfl

/-- Bridge identifying `nikiforovBound` on natural-number degrees with
`SimpleGraph.nikiforovAlphaBound`. -/
theorem nikiforovBound_nat_eq_nikiforovAlphaBound (Δ : ℕ) (α : ℝ) :
    nikiforovBound Δ α = SimpleGraph.nikiforovAlphaBound Δ α :=
  rfl

/-- Bridge identifying `silvaBound` on natural-number degrees with
`SimpleGraph.silvaAlphaBound`. -/
theorem silvaBound_nat_eq_silvaAlphaBound (δ Δ : ℕ) (α : ℝ) :
    silvaBound δ Δ α = SimpleGraph.silvaAlphaBound δ Δ α :=
  rfl

/-- Fundamental properties of the convex adjacency matrix
$A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$ on a nonempty finite simple graph for
$\alpha \in [0, 1]$: defining linear combination, specializations at $0$, $1$, and $1 / 2$,
symmetry, entrywise nonnegativity, nonnegativity of the spectral radius, coincidence with the
largest eigenvalue $\lambda_1(A_\alpha)$, and coincidence with the Euclidean operator norm. -/
theorem convexAdjMatrix_properties {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.convexAdjMatrix α = α • G.degMatrix ℝ + (1 - α) • G.adjMatrix ℝ ∧
      G.convexAdjMatrix (0 : ℝ) = G.adjMatrix ℝ ∧
      G.convexAdjMatrix (1 : ℝ) = G.degMatrix ℝ ∧
      G.convexAdjMatrix (1 / 2 : ℝ) = (1 / 2 : ℝ) • G.signlessLapMatrix ℝ ∧
      (G.convexAdjMatrix α).IsSymm ∧
      (∀ u v : V, 0 ≤ G.convexAdjMatrix α u v) ∧
      0 ≤ G.convexAdjSpectralRadius α ∧
      G.convexAdjSpectralRadius α = G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ ∧
      G.convexAdjSpectralRadius α = ‖G.convexAdjMatrix α‖ :=
  ⟨G.convexAdjMatrix_def α,
   G.convexAdjMatrix_zero,
   G.convexAdjMatrix_one,
   G.convexAdjMatrix_half,
   G.isSymm_convexAdjMatrix α,
   G.convexAdjMatrix_nonneg hα0 hα1,
   G.convexAdjSpectralRadius_nonneg α,
   G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1,
   G.convexAdjSpectralRadius_eq_l2OpNorm hα0 hα1⟩

/-! ### 2. Nikiforov's Maximum-Degree Spectral Radius Bound -/

/-- Nikiforov's $A_\alpha$-spectral radius lower bound for finite simple graphs with positive
maximum degree $\Delta > 0$ and $\alpha \in [0, 1]$. -/
theorem proposition_bound1_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 0 < G.maxDegree)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    nikiforovBound G.maxDegree α ≤ G.convexAdjSpectralRadius α :=
  G.convexAdjSpectralRadius_ge_nikiforovAlphaBound hΔ hα0 hα1

/-- Largest-eigenvalue form of Nikiforov's $A_\alpha$-spectral radius lower bound for nonempty
finite simple graphs with $\Delta > 0$ and $\alpha \in [0, 1]$. -/
theorem proposition_bound1_eigenvalue_ineq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 0 < G.maxDegree)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    nikiforovBound G.maxDegree α ≤ G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ := by
  rw [← G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1]
  exact proposition_bound1_ineq G hΔ hα0 hα1

/-- Star equality characterization for Nikiforov's $A_\alpha$-spectral radius lower bound:
for a connected finite simple graph $G$ with $\Delta > 0$ and $\alpha \in [0, 1)$, equality
holds if and only if $G \cong K_{1, \Delta}$. -/
theorem proposition_bound1_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hΔ : 0 < G.maxDegree)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    G.convexAdjSpectralRadius α = nikiforovBound G.maxDegree α ↔
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin G.maxDegree)) :=
  G.convexAdjSpectralRadius_eq_nikiforovAlphaBound_iff hG hΔ hα0 hα1

/-- Star equality characterization for Nikiforov's $A_\alpha$-spectral radius lower bound on
connected finite simple graphs of order $n \ge 2$ and $\alpha \in [0, 1)$. -/
theorem proposition_bound1_eq_iff_of_two_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    G.convexAdjSpectralRadius α = nikiforovBound G.maxDegree α ↔
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin G.maxDegree)) :=
  G.convexAdjSpectralRadius_eq_nikiforovAlphaBound_iff_of_two_le_card hG hcard hα0 hα1

/-- Largest-eigenvalue star equality characterization for Nikiforov's $A_\alpha$-spectral radius
lower bound: for a connected finite simple graph $G$ with $\Delta > 0$ and $\alpha \in [0, 1)$,
$\lambda_1(A_\alpha(G)) = g(\Delta, \alpha)$ if and only if $G \cong K_{1, \Delta}$. -/
theorem proposition_bound1_eigenvalue_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hΔ : 0 < G.maxDegree)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    G.sortedConvexAdjEigenvalue α ⟨0, @Fintype.card_pos V _ hG.nonempty⟩ =
        nikiforovBound G.maxDegree α ↔
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin G.maxDegree)) := by
  have : Nonempty V := hG.nonempty
  rw [← G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le]
  exact proposition_bound1_eq_iff hG hΔ hα0 hα1

/-- At $\alpha = 0$, Nikiforov's lower bound holds for every finite simple graph `G` without
requiring $\Delta > 0$. -/
theorem proposition_bound1_ineq_at_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    nikiforovBound G.maxDegree 0 ≤ G.convexAdjSpectralRadius 0 := by
  rcases Nat.eq_zero_or_pos G.maxDegree with hΔ | hΔ
  · rw [hΔ, Nat.cast_zero, nikiforovBound_zero_left, max_self]
    exact G.convexAdjSpectralRadius_nonneg 0
  · exact proposition_bound1_ineq G hΔ le_rfl zero_le_one

private lemma eq_bot_of_maxDegree_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree = 0) :
    G = ⊥ := by
  ext a b
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hab
  have hmem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
  have hdeg : 0 < G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, hmem⟩
  have hle := G.degree_le_maxDegree a
  omega

private lemma nonempty_iso_star_zero_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree = 0) :
    Nonempty (G ≃g completeBipartiteGraph Unit (Fin G.maxDegree)) := by
  obtain ⟨u⟩ := hG.nonempty
  have hbot : G = ⊥ := eq_bot_of_maxDegree_eq_zero G hΔ
  have huniq : ∀ v : V, v = u := fun v ↦ by
    obtain ⟨p⟩ := hG u v
    cases p with
    | nil => rfl
    | cons hadj _ =>
      rw [hbot] at hadj
      exact absurd hadj (by simp)
  rw [hΔ]
  let eV : V ≃ Unit ⊕ Fin 0 :=
    { toFun := fun _ ↦ Sum.inl ()
      invFun := Sum.elim (fun _ ↦ u) Fin.elim0
      left_inv := fun v ↦ (huniq v).symm
      right_inv := by
        rintro (⟨⟩ | j)
        · rfl
        · exact Fin.elim0 j }
  refine ⟨{
    toEquiv := eV
    map_rel_iff' := by
      intro a b
      rw [hbot]
      change (completeBipartiteGraph Unit (Fin 0)).Adj (Sum.inl ()) (Sum.inl ()) ↔
        (⊥ : SimpleGraph V).Adj a b
      rw [completeBipartiteGraph_adj]
      simp }⟩

/-- At $\alpha = 0$, the connected star equality characterization for Nikiforov's lower bound
holds without requiring $\Delta > 0$ (including $K_1 \cong K_{1, 0}$). -/
theorem proposition_bound1_eq_iff_at_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.convexAdjSpectralRadius 0 = nikiforovBound G.maxDegree 0 ↔
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin G.maxDegree)) := by
  rcases Nat.eq_zero_or_pos G.maxDegree with hΔ | hΔ
  · have hbot : G = ⊥ := eq_bot_of_maxDegree_eq_zero G hΔ
    have he : G ≃g (⊥ : SimpleGraph V) :=
      { toEquiv := Equiv.refl V
        map_rel_iff' := by
          intro a b
          rw [hbot]
          rfl }
    have hrad : G.convexAdjSpectralRadius 0 = 0 := by
      rw [he.convexAdjSpectralRadius_eq 0, SimpleGraph.convexAdjSpectralRadius_bot]
    have hbnd : nikiforovBound G.maxDegree 0 = 0 := by
      simp [hΔ]
    exact iff_of_true (hrad.trans hbnd.symm) (nonempty_iso_star_zero_of_connected hG hΔ)
  · exact proposition_bound1_eq_iff hG hΔ le_rfl zero_lt_one

/-- At $\alpha = 1$, every connected finite simple graph `G` with positive maximum degree
attains Nikiforov's lower bound $\lambda_1(A_1(G)) = \Delta = g(\Delta, 1)$, showing why the
connected star characterization requires $\alpha < 1$. -/
theorem proposition_bound1_eq_at_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hΔ : 0 < G.maxDegree) :
    G.convexAdjSpectralRadius 1 = nikiforovBound G.maxDegree 1 := by
  have : Nonempty V := hG.nonempty
  rw [G.convexAdjSpectralRadius_one, nikiforovBound_one_right, max_eq_left]
  exact_mod_cast (by omega : 1 ≤ G.maxDegree)

/-! ### 3. Silva Jr.–Oliveira–Costa's Minimum- and Maximum-Degree Spectral Radius Bound -/

/-- Silva Jr.–Oliveira–Costa's $A_\alpha$-spectral radius lower bound for finite simple graphs
of order $n \ge 2$ and $\alpha \in [0, 1]$. -/
theorem theorem_bound2_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    silvaBound G.minDegree G.maxDegree α ≤ G.convexAdjSpectralRadius α :=
  G.convexAdjSpectralRadius_ge_silvaAlphaBound hcard hα0 hα1

/-- Largest-eigenvalue form of Silva Jr.–Oliveira–Costa's $A_\alpha$-spectral radius lower
bound for finite simple graphs of order $n \ge 2$ and $\alpha \in [0, 1]$. -/
theorem theorem_bound2_eigenvalue_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    silvaBound G.minDegree G.maxDegree α ≤ G.sortedConvexAdjEigenvalue α ⟨0, by omega⟩ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [← G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1]
  exact theorem_bound2_ineq G hcard hα0 hα1

/-- Star equality characterization for Silva Jr.–Oliveira–Costa's $A_\alpha$-spectral radius
lower bound: for a connected finite simple graph $G$ of order $n \ge 2$ and $\alpha \in [0, 1)$,
equality holds if and only if $G \cong K_{1, n - 1}$. -/
theorem theorem_bound2_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    G.convexAdjSpectralRadius α = silvaBound G.minDegree G.maxDegree α ↔
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1))) :=
  G.convexAdjSpectralRadius_eq_silvaAlphaBound_iff hG hcard hα0 hα1

/-- Largest-eigenvalue star equality characterization for Silva Jr.–Oliveira–Costa's
$A_\alpha$-spectral radius lower bound: for a connected finite simple graph $G$ of order
$n \ge 2$ and $\alpha \in [0, 1)$, $\lambda_1(A_\alpha(G)) = f(\delta, \Delta, \alpha)$ if
and only if $G \cong K_{1, n - 1}$. -/
theorem theorem_bound2_eigenvalue_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    G.sortedConvexAdjEigenvalue α ⟨0, by omega⟩ = silvaBound G.minDegree G.maxDegree α ↔
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1))) := by
  have : Nonempty V := hG.nonempty
  rw [← G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le]
  exact theorem_bound2_eq_iff hG hcard hα0 hα1

/-- At $\alpha = 1$, every connected finite simple graph `G` attains Silva Jr.–Oliveira–Costa's
lower bound $\lambda_1(A_1(G)) = \Delta = f(\delta, \Delta, 1)$, showing why the connected star
characterization requires $\alpha < 1$. -/
theorem theorem_bound2_eq_at_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.convexAdjSpectralRadius 1 = silvaBound G.minDegree G.maxDegree 1 := by
  have : Nonempty V := hG.nonempty
  rw [G.convexAdjSpectralRadius_one, silvaBound_one_right, max_eq_left]
  exact_mod_cast G.minDegree_le_maxDegree

/-! ### 4. Conjecture Formulation and Graph-Theoretic Resolution -/

/-- Pointwise inequality comparing the unhalved $A_\alpha$-spectral radius lower bounds on a
finite simple graph `G` at parameter `α`:
$$\alpha(\Delta + 1) + \sqrt{\alpha^2(\Delta + 1)^2 + 4\Delta(1 - 2\alpha)} \le
  \alpha(\Delta + \delta) + \sqrt{\alpha^2(\Delta - \delta)^2 + 4\Delta(1 - \alpha)^2}.$$ -/
@[expose] noncomputable def SilvaConjectureAt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) : Prop :=
  nikiforovBoundUnhalved G.maxDegree α ≤ silvaBoundUnhalved G.minDegree G.maxDegree α

/-- Definitional unfolding lemma for `SilvaConjectureAt`. -/
theorem silvaConjectureAt_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    SilvaConjectureAt G α =
      (nikiforovBoundUnhalved G.maxDegree α ≤ silvaBoundUnhalved G.minDegree G.maxDegree α) :=
  rfl

/-- Expanded square-root form of `SilvaConjectureAt`. -/
theorem silvaConjectureAt_iff_expanded {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    SilvaConjectureAt G α ↔
      α * ((G.maxDegree : ℝ) + 1) +
          Real.sqrt (α ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 + 4 * (G.maxDegree : ℝ) * (1 - 2 * α)) ≤
        α * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) +
          Real.sqrt (α ^ 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 +
            4 * (G.maxDegree : ℝ) * (1 - α) ^ 2) := by
  rw [silvaConjectureAt_def, nikiforovBoundUnhalved_def, silvaBoundUnhalved_def]

/-- Halved-bound equivalence for `SilvaConjectureAt`. -/
theorem silvaConjectureAt_iff_halved {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    SilvaConjectureAt G α ↔
      nikiforovBound G.maxDegree α ≤ silvaBound G.minDegree G.maxDegree α := by
  rw [silvaConjectureAt_def, nikiforovBound_def, silvaBound_def]
  exact (div_le_div_iff_of_pos_right (by norm_num)).symm

section Conjecture

universe u

/-- Universal conjecture asserting `SilvaConjectureAt G α` for every finite simple graph `G`
and every $\alpha \in [0, 1]$. -/
@[expose] def SilvaConjecture : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ},
    0 ≤ α → α ≤ 1 → SilvaConjectureAt G α

/-- Definitional unfolding lemma for `SilvaConjecture`. -/
theorem silvaConjecture_def :
    SilvaConjecture.{u} =
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ},
        0 ≤ α → α ≤ 1 → SilvaConjectureAt G α) :=
  rfl

private lemma two_le_card_of_one_le_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    2 ≤ Fintype.card V := by
  have hne : Nonempty V := by
    by_contra! hV
    have h0 : G.minDegree = 0 := G.minDegree_of_subsingleton
    omega
  obtain ⟨v⟩ := hne
  have h1 : 1 ≤ G.degree v := hδ.trans (G.minDegree_le_degree v)
  have h2 : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

/-- Resolution of the conjecture for graphs without isolated vertices ($\delta \ge 1$):
for every finite simple graph `G` with `1 ≤ G.minDegree` and every `α ≥ 0`,
`SilvaConjectureAt G α` holds. -/
theorem silvaConjectureAt_of_one_le_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    {α : ℝ} (hα : 0 ≤ α) :
    SilvaConjectureAt G α := by
  rw [silvaConjectureAt_def]
  exact nikiforovBoundUnhalved_le_silvaBoundUnhalved G.maxDegree G.minDegree α
    (Nat.one_le_cast.mpr hδ) (Nat.cast_le.mpr G.minDegree_le_maxDegree) hα

/-- For a nonempty $r$-regular finite simple graph `G` with $r \ge 1$ and $\alpha \ge 0$,
`SilvaConjectureAt G α` holds (`G.minDegree = r` and `G.maxDegree = r`). -/
theorem silvaConjectureAt_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 1 ≤ r) {α : ℝ} (hα : 0 ≤ α) :
    SilvaConjectureAt G α :=
  silvaConjectureAt_of_one_le_minDegree G (hreg.minDegree_eq.symm ▸ hr) hα

/-- For every finite simple graph `G` with `1 ≤ G.minDegree` and every `α ∈ [0, 1]`,
`silvaBound G.minDegree G.maxDegree α` dominates `nikiforovBound G.maxDegree α` and bounds
`G.convexAdjSpectralRadius α` from below. -/
theorem silvaBound_dominates_and_le_convexAdjSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    nikiforovBound G.maxDegree α ≤ silvaBound G.minDegree G.maxDegree α ∧
      silvaBound G.minDegree G.maxDegree α ≤ G.convexAdjSpectralRadius α :=
  ⟨nikiforovBound_le_silvaBound_nat G.minDegree G.maxDegree hδ G.minDegree_le_maxDegree hα0,
   theorem_bound2_ineq G (two_le_card_of_one_le_minDegree G hδ) hα0 hα1⟩

/-- Strict improvement when $\delta \ge 2$ and $\alpha \in (0, 1)$:
`nikiforovBound G.maxDegree α < silvaBound G.minDegree G.maxDegree α`. -/
theorem silvaConjectureAt_strict_of_two_le_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    nikiforovBound G.maxDegree α < silvaBound G.minDegree G.maxDegree α :=
  (silvaBound_gt_nikiforovBound_iff G.minDegree G.maxDegree G.minDegree_le_maxDegree
    hα0.le).mpr ⟨hδ, hα0.ne', hα1.ne⟩

/-- For a nonempty $r$-regular finite simple graph `G` with $r \ge 2$ and $\alpha \in (0, 1)$,
Silva Jr.–Oliveira–Costa's bound strictly improves on Nikiforov's bound. -/
theorem silvaConjectureAt_strict_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    nikiforovBound G.maxDegree α < silvaBound G.minDegree G.maxDegree α :=
  silvaConjectureAt_strict_of_two_le_minDegree G (hreg.minDegree_eq.symm ▸ hr) hα0 hα1

/-- Any finite simple graph of order $n \ge 2$ with an isolated vertex ($\delta = 0$) is
disconnected. -/
theorem disconnected_of_minDegree_eq_zero_of_two_le_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : G.minDegree = 0)
    (hcard : 2 ≤ Fintype.card V) :
    ¬ G.Connected := by
  intro hG
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hdeg0 : G.degree v = 0 := hv.symm.trans hδ
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ u _ hadj _ =>
    have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
    have hpos : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, hmem⟩
    omega

/-- Resolution of the conjecture for connected graphs of order $n \ge 2$: for every connected
finite simple graph `G` with `2 ≤ Fintype.card V` and every `α ≥ 0`, `SilvaConjectureAt G α`
holds. -/
theorem silvaConjectureAt_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα : 0 ≤ α) :
    SilvaConjectureAt G α := by
  have hne0 : G.minDegree ≠ 0 := fun hδ ↦
    disconnected_of_minDegree_eq_zero_of_two_le_card G hδ hcard hG
  exact silvaConjectureAt_of_one_le_minDegree G (by omega) hα

/-- Reversal of the conjecture inequality when `G` has an isolated vertex ($\delta = 0$) and
$\alpha \ge 0$:
`silvaBoundUnhalved G.minDegree G.maxDegree α ≤ nikiforovBoundUnhalved G.maxDegree α`. -/
theorem silvaConjectureAt_reversed_of_minDegree_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : G.minDegree = 0)
    {α : ℝ} (hα : 0 ≤ α) :
    silvaBoundUnhalved G.minDegree G.maxDegree α ≤ nikiforovBoundUnhalved G.maxDegree α := by
  rw [hδ, Nat.cast_zero]
  exact silvaBoundUnhalved_zero_le_nikiforovBoundUnhalved G.maxDegree α
    (Nat.cast_nonneg G.maxDegree) hα

/-- Strict reversal of the conjecture inequality when `G` has an isolated vertex ($\delta = 0$)
and $\alpha \in (0, 1)$:
`silvaBoundUnhalved G.minDegree G.maxDegree α < nikiforovBoundUnhalved G.maxDegree α`. -/
theorem silvaConjectureAt_strict_reversed_of_minDegree_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : G.minDegree = 0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    silvaBoundUnhalved G.minDegree G.maxDegree α < nikiforovBoundUnhalved G.maxDegree α := by
  have hlt : silvaBound G.minDegree G.maxDegree α < nikiforovBound G.maxDegree α :=
    (silvaBound_lt_nikiforovBound_iff G.minDegree G.maxDegree G.minDegree_le_maxDegree
      hα0.le).mpr (Or.inl ⟨hδ, hα0.ne', hα1.ne⟩)
  rw [silvaBound_def, nikiforovBound_def] at hlt
  linarith

/-- Exact graph-theoretic characterization of Conjecture 1 across $\alpha \in [0, 1]$:
a finite simple graph `G` satisfies `SilvaConjectureAt G α` for all $\alpha \in [0, 1]$ if and
only if `G` has no isolated vertices (`1 ≤ G.minDegree`). -/
theorem silvaConjectureAt_forall_alpha_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ {α : ℝ}, 0 ≤ α → α ≤ 1 → SilvaConjectureAt G α) ↔ 1 ≤ G.minDegree := by
  refine ⟨fun h ↦ ?_, fun hδ α hα0 _ ↦ silvaConjectureAt_of_one_le_minDegree G hδ hα0⟩
  by_contra! hlt
  have hδ0 : G.minDegree = 0 := by omega
  have hstrict := silvaConjectureAt_strict_reversed_of_minDegree_eq_zero
    G hδ0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hle := h (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [silvaConjectureAt_def] at hle
  linarith

/-- Complete graph-theoretic trichotomy comparing `silvaBound G.minDegree G.maxDegree α` and
`nikiforovBound G.maxDegree α` for any finite simple graph `G` and `α ≥ 0`. -/
theorem graph_boundComparison_trichotomy {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 ≤ α) :
    (nikiforovBound G.maxDegree α < silvaBound G.minDegree G.maxDegree α ↔
      2 ≤ G.minDegree ∧ α ≠ 0 ∧ α ≠ 1) ∧
    (silvaBound G.minDegree G.maxDegree α = nikiforovBound G.maxDegree α ↔
      α = 0 ∨ (α = 1 ∧ G.maxDegree ≠ 0) ∨ G.minDegree = 1) ∧
    (silvaBound G.minDegree G.maxDegree α < nikiforovBound G.maxDegree α ↔
      (G.minDegree = 0 ∧ α ≠ 0 ∧ α ≠ 1) ∨ (G.maxDegree = 0 ∧ α ≠ 0)) :=
  boundComparison_trichotomy G.minDegree G.maxDegree G.minDegree_le_maxDegree hα

/-- Disproof of the universal conjecture `SilvaConjecture` via the $3$-vertex disjoint union
$K_2 \sqcup K_1$ with an isolated vertex at $\alpha = 1 / 2$. -/
theorem not_silvaConjecture : ¬ SilvaConjecture.{u} := by
  intro hconj
  let G₀ : SimpleGraph (Fin 2 ⊕ Fin 1) :=
    (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))
  let _ : DecidableRel G₀.Adj := fun x y ↦ match x, y with
    | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (u ≠ v))
    | Sum.inr u, Sum.inr v => inferInstanceAs (Decidable (u ≠ v))
    | Sum.inl _, Sum.inr _ => isFalse (by rw [SimpleGraph.sum_adj]; exact False.elim)
    | Sum.inr _, Sum.inl _ => isFalse (by rw [SimpleGraph.sum_adj]; exact False.elim)
  let G : SimpleGraph (ULift.{u} (Fin 2 ⊕ Fin 1)) := G₀.comap ULift.down
  let _ : DecidableRel G.Adj := fun x y ↦ decidable_of_iff _ SimpleGraph.comap_adj.symm
  let e : G ≃g G₀ := SimpleGraph.Iso.comap Equiv.ulift G₀
  have hmin0 : G₀.minDegree = 0 := by decide
  have hmax0 : G₀.maxDegree = 1 := by decide
  have hmin : G.minDegree = 0 := e.minDegree_eq.trans hmin0
  have hmax : G.maxDegree = 1 := e.maxDegree_eq.trans hmax0
  have hstrict := silvaConjectureAt_strict_reversed_of_minDegree_eq_zero
    G hmin (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hle := hconj G (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [hmin, hmax] at hstrict
  rw [silvaConjectureAt_def, hmin, hmax] at hle
  linarith

/-- Even when restricted to finite simple graphs of order $n \ge 2$ with positive maximum degree
$\Delta > 0$, Conjecture 1 fails (witnessed by $K_2 \sqcup K_1$ at $\alpha = 1 / 2$). -/
theorem not_silvaConjecture_of_two_le_card_of_maxDegree_pos :
    ¬ (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ Fintype.card V → 0 < G.maxDegree →
          ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 → SilvaConjectureAt G α) := by
  intro hconj
  let G₀ : SimpleGraph (Fin 2 ⊕ Fin 1) :=
    (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))
  let _ : DecidableRel G₀.Adj := fun x y ↦ match x, y with
    | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (u ≠ v))
    | Sum.inr u, Sum.inr v => inferInstanceAs (Decidable (u ≠ v))
    | Sum.inl _, Sum.inr _ => isFalse (by rw [SimpleGraph.sum_adj]; exact False.elim)
    | Sum.inr _, Sum.inl _ => isFalse (by rw [SimpleGraph.sum_adj]; exact False.elim)
  let G : SimpleGraph (ULift.{u} (Fin 2 ⊕ Fin 1)) := G₀.comap ULift.down
  let _ : DecidableRel G.Adj := fun x y ↦ decidable_of_iff _ SimpleGraph.comap_adj.symm
  let e : G ≃g G₀ := SimpleGraph.Iso.comap Equiv.ulift G₀
  have hcard : 2 ≤ Fintype.card (ULift.{u} (Fin 2 ⊕ Fin 1)) := by
    rw [Fintype.card_ulift, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hmin0 : G₀.minDegree = 0 := by decide
  have hmax0 : G₀.maxDegree = 1 := by decide
  have hmin : G.minDegree = 0 := e.minDegree_eq.trans hmin0
  have hmax : G.maxDegree = 1 := e.maxDegree_eq.trans hmax0
  have hstrict := silvaConjectureAt_strict_reversed_of_minDegree_eq_zero
    G hmin (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hle := hconj G hcard (by omega)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [silvaConjectureAt_def] at hle
  linarith

end Conjecture

/-! ### 5. Intended-Domain Witnesses and Section 1 Boundary Counterexamples -/

/-- The $4$-vertex diamond graph $K_4 - e$, obtained from `completeGraph (Fin 4)` by removing
the edge between vertices `0` and `3`. It is connected and non-regular with $\delta = 2$ and
$\Delta = 3$. -/
abbrev diamondGraph : SimpleGraph (Fin 4) := SimpleGraph.diamondGraph

/-- Definitional adjacency characterization for `diamondGraph`. -/
theorem diamondGraph_adj (u v : Fin 4) :
    diamondGraph.Adj u v ↔ u ≠ v ∧ ¬ (u = 0 ∧ v = 3 ∨ u = 3 ∧ v = 0) :=
  SimpleGraph.diamondGraph_adj

/-- Connectivity of `diamondGraph`. -/
theorem diamondGraph_connected : diamondGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h10 : diamondGraph.Adj 1 0 := by decide
  have h12 : diamondGraph.Adj 1 2 := by decide
  have h13 : diamondGraph.Adj 1 3 := by decide
  have h1 : ∀ x : Fin 4, diamondGraph.Reachable 1 x := by
    intro x
    fin_cases x
    · exact h10.reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact h12.reachable
    · exact h13.reachable
  exact (h1 u).symm.trans (h1 v)

/-- The minimum degree of `diamondGraph` is `2`. -/
theorem diamondGraph_minDegree : diamondGraph.minDegree = 2 := by
  have hdeg0 : diamondGraph.degree 0 = 2 := by decide
  refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree _ 2 (by decide))
  exact hdeg0 ▸ diamondGraph.minDegree_le_degree 0

/-- The maximum degree of `diamondGraph` is `3`. -/
theorem diamondGraph_maxDegree : diamondGraph.maxDegree = 3 := by
  have hdeg1 : diamondGraph.degree 1 = 3 := by decide
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ 3 (by decide)) ?_
  exact hdeg1 ▸ diamondGraph.degree_le_maxDegree 1

/-- On `diamondGraph` at $\alpha = 1 / 2$, `silvaBound` strictly improves on `nikiforovBound`
while bounding `diamondGraph.convexAdjSpectralRadius (1 / 2)` from below. -/
theorem diamondGraph_strict_improvement_and_spectral_radius :
    nikiforovBound diamondGraph.maxDegree (1 / 2) <
        silvaBound diamondGraph.minDegree diamondGraph.maxDegree (1 / 2) ∧
      silvaBound diamondGraph.minDegree diamondGraph.maxDegree (1 / 2) ≤
        diamondGraph.convexAdjSpectralRadius (1 / 2) := by
  refine ⟨?_, ?_⟩
  · have hmin : 2 ≤ diamondGraph.minDegree := by rw [diamondGraph_minDegree]
    exact silvaConjectureAt_strict_of_two_le_minDegree diamondGraph hmin
      (by norm_num) (by norm_num)
  · exact theorem_bound2_ineq diamondGraph (by decide : 2 ≤ Fintype.card (Fin 4))
      (by norm_num) (by norm_num)

/-- Non-degenerate star equality witness on $K_{1, 3}$ (`completeBipartiteGraph Unit (Fin 3)`),
which is connected of order $4 \ge 2$ with $\delta = 1$ and $\Delta = 3 > 0$, attaining both
Nikiforov's and Silva Jr.–Oliveira–Costa's lower bounds for every $\alpha \in [0, 1)$. -/
theorem starGraph_three_equality_witness
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ [DecidableRel (completeBipartiteGraph Unit (Fin 3)).Adj],
      (completeBipartiteGraph Unit (Fin 3)).Connected ∧
        2 ≤ Fintype.card (Unit ⊕ Fin 3) ∧
        (completeBipartiteGraph Unit (Fin 3)).minDegree = 1 ∧
        (completeBipartiteGraph Unit (Fin 3)).maxDegree = 3 ∧
        (completeBipartiteGraph Unit (Fin 3)).convexAdjSpectralRadius α =
          nikiforovBound (completeBipartiteGraph Unit (Fin 3)).maxDegree α ∧
        (completeBipartiteGraph Unit (Fin 3)).convexAdjSpectralRadius α =
          silvaBound (completeBipartiteGraph Unit (Fin 3)).minDegree
            (completeBipartiteGraph Unit (Fin 3)).maxDegree α := by
  intro inst
  let d : DecidableRel (completeBipartiteGraph Unit (Fin 3)).Adj := fun u v ↦
    inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))
  obtain rfl : inst = d := Subsingleton.elim _ _
  have hconn : (completeBipartiteGraph Unit (Fin 3)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h1 : ∀ x : Unit ⊕ Fin 3,
        (completeBipartiteGraph Unit (Fin 3)).Reachable (Sum.inl ()) x := by
      rintro (⟨⟩ | j)
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp)
    exact (h1 u).symm.trans (h1 v)
  have hcard : 2 ≤ Fintype.card (Unit ⊕ Fin 3) := by decide
  have hmin : (completeBipartiteGraph Unit (Fin 3)).minDegree = 1 := by decide
  have hmax : (completeBipartiteGraph Unit (Fin 3)).maxDegree = 3 := by decide
  have hrad : (completeBipartiteGraph Unit (Fin 3)).convexAdjSpectralRadius α =
      nikiforovBound 3 α :=
    SimpleGraph.convexAdjSpectralRadius_star_fin_three_eq hα0 hα1.le
  refine ⟨hconn, hcard, hmin, hmax, ?_, ?_⟩
  · rw [hmax]
    exact hrad
  · rw [hmin, hmax, Nat.cast_one, silvaBound_one_left]
    exact hrad

/-- Counterexample showing that Nikiforov's lower bound requires positive maximum degree
$\Delta > 0$ when $\alpha \in (0, 1]$, and that the converse star equality characterization fails
when $\Delta = 0$ and $\alpha \in (0, 1]$: on
$K_1 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 1))$, which is connected with $\Delta = 0$ and
$K_1 \cong K_{1, 0}$, for every $\alpha \in (0, 1]$ we have
`K₁.convexAdjSpectralRadius α = 0 < nikiforovBound K₁.maxDegree α`. -/
theorem bound1_edgeless_counterexample {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      (⊤ : SimpleGraph (Fin 1)).maxDegree = 0 ∧
      Nonempty ((⊤ : SimpleGraph (Fin 1)) ≃g
        completeBipartiteGraph Unit (Fin (⊤ : SimpleGraph (Fin 1)).maxDegree)) ∧
      (⊤ : SimpleGraph (Fin 1)).convexAdjSpectralRadius α = 0 ∧
      (⊤ : SimpleGraph (Fin 1)).convexAdjSpectralRadius α <
        nikiforovBound (⊤ : SimpleGraph (Fin 1)).maxDegree α := by
  have hconn : (⊤ : SimpleGraph (Fin 1)).Connected := SimpleGraph.connected_top
  have hmax : (⊤ : SimpleGraph (Fin 1)).maxDegree = 0 :=
    SimpleGraph.maxDegree_of_subsingleton (⊤ : SimpleGraph (Fin 1))
  have hiso : Nonempty ((⊤ : SimpleGraph (Fin 1)) ≃g
      completeBipartiteGraph Unit (Fin (⊤ : SimpleGraph (Fin 1)).maxDegree)) :=
    nonempty_iso_star_zero_of_connected hconn hmax
  have hrad : (⊤ : SimpleGraph (Fin 1)).convexAdjSpectralRadius α = 0 := by
    rw [(⊤ : SimpleGraph (Fin 1)).convexAdjSpectralRadius_eq_maxEigenvalue hα0.le hα1]
    let hS := (⊤ : SimpleGraph (Fin 1)).isSymm_convexAdjMatrix α
    obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_maxEigenvalue
    have hmat : (⊤ : SimpleGraph (Fin 1)).convexAdjMatrix α = 0 := by
      ext u v
      fin_cases u
      fin_cases v
      simp
    have heig' : (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = hS.maxEigenvalue • v := by
      rw [← hmat, heig]
    rw [Matrix.zero_mulVec] at heig'
    have hnorm := congrArg (fun w : Fin 1 → ℝ ↦ w ⬝ᵥ w) heig'
    simp only [dotProduct_zero, dotProduct_smul, smul_dotProduct, smul_eq_mul, hv1,
      mul_one] at hnorm
    exact mul_self_eq_zero.mp hnorm.symm
  refine ⟨hconn, hmax, hiso, hrad, ?_⟩
  rw [hrad, hmax, Nat.cast_zero, nikiforovBound_zero_left, max_eq_left hα0.le]
  exact hα0

/-- Counterexample showing that the connected star equality characterizations for both lower
bounds require $\alpha < 1$: on $K_3 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 3))$, which
is connected of order `3 ≥ 2` with positive maximum degree `2`, at $\alpha = 1 \in [0, 1]$ the
spectral radius attains both lower bounds while $K_3$ is not isomorphic to $K_{1, 2}$. -/
theorem bound1_bound2_alpha_one_star_counterexample :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      2 ≤ Fintype.card (Fin 3) ∧
      0 < (⊤ : SimpleGraph (Fin 3)).maxDegree ∧
      (⊤ : SimpleGraph (Fin 3)).convexAdjSpectralRadius 1 =
        nikiforovBound (⊤ : SimpleGraph (Fin 3)).maxDegree 1 ∧
      (⊤ : SimpleGraph (Fin 3)).convexAdjSpectralRadius 1 =
        silvaBound (⊤ : SimpleGraph (Fin 3)).minDegree (⊤ : SimpleGraph (Fin 3)).maxDegree 1 ∧
      ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g
        completeBipartiteGraph Unit (Fin (⊤ : SimpleGraph (Fin 3)).maxDegree)) ∧
      ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g
        completeBipartiteGraph Unit (Fin (Fintype.card (Fin 3) - 1))) := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hmax : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by
    rw [SimpleGraph.maxDegree_top, Fintype.card_fin]
  have hmax_pos : 0 < (⊤ : SimpleGraph (Fin 3)).maxDegree := by omega
  obtain ⟨h1, h2, hnot⟩ := SimpleGraph.completeGraph_fin_three_eq_bounds_at_one_and_not_star
  refine ⟨hconn, hcard, hmax_pos, h1, h2, ?_, hnot⟩
  rw [hmax]
  exact hnot

end Papers.arxiv_2601_18365
