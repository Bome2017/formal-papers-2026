module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather, "Spectral Properties of
   Zero-Divisor Graphs of Truncated Polynomial Rings", arXiv:2604.03101,
   https://arxiv.org/abs/2604.03101v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather,
"Spectral Properties of Zero-Divisor Graphs of Truncated Polynomial Rings",
arXiv:2604.03101 (v1), https://arxiv.org/abs/2604.03101v1.
Original paper copyright (c) 2026 Bilal Ahmad Rather, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2604_03101/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2604_03101.TruncatedPolyRing

/-!
# Combinatorial Structure of Zero-Divisor Graphs for Odd Exponents

This module establishes the combinatorial and metric structure of the zero-divisor graph
$\Gamma(R)$ (`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))`) of the truncated
polynomial ring $R = \mathbb{Z}_p[X] / \langle X^{2b + 1} \rangle$ over a prime field $\mathbb{Z}_p$
for $b \ge 1$.

Specifically, we formalize:
* **Vertex count and minimal-degree stratification**: $|V(\Gamma(R))| = p^{2b} - 1$, partitioned
  into minimal-degree strata $V_1, \dots, V_{2b}$ (`TruncatedPoly.minDegStratum`) of
  cardinalities $|V_i| = (p - 1) p^{2b - i}$, with cross-stratum adjacency $u \sim v \iff
  i + j \ge 2b + 1$ for distinct $u \in V_i$ and $v \in V_j$.
* **Induced subgraphs, vertex degrees, and split partition**: each lower stratum $V_i$
  ($1 \le i \le b$) is an independent set inducing $\overline{K}_{|V_i|}$ with vertex degree
  $p^i - 1$, while each upper stratum $V_i$ ($b + 1 \le i \le 2b$) is a clique inducing
  $K_{|V_i|}$ with vertex degree $p^i - 2$. Their unions define the independent lower set
  $S_0 = \bigcup_{i = 1}^b V_i$ (`TruncatedPoly.oddLowerSet`, size $p^{2b} - p^b$) and the
  clique upper set $C = \bigcup_{i = b + 1}^{2b} V_i$ (`TruncatedPoly.oddUpperSet`, size
  $p^b - 1$).
* **Clique, independence, and domination numbers**: $\omega(\Gamma(R)) = p^b$,
  $\alpha(\Gamma(R)) = p^{2b} - p^b$, and $\gamma(\Gamma(R)) = 1$.
* **Connectedness, diameter, and sharp girth**: $\Gamma(R)$ is connected of diameter $2$ for all
  primes $p$ and all $b \ge 1$. Its girth equals $3$ if and only if $\neg (b = 1 \wedge p = 2)$,
  while at $(b, p) = (1, 2)$ ($R = \mathbb{Z}_2[X] / \langle X^3 \rangle$) we construct an explicit
  graph isomorphism $\Gamma(\mathbb{Z}_2[X] / \langle X^3 \rangle) \cong P_3$
  (`zeroDivisorGraphTwoThreeIsoPathGraphThree`), proving acyclicity (`egirth = ⊤`,
  `girth = 0`).
* **Quintic benchmark ($b = 2$, $c = 5$) and binary specialization ($p = 2, b = 2$)**: explicit
  strata sizes, vertex degrees, clique number, independence number, domination number, diameter,
  and girth for $\mathbb{Z}_p[X] / \langle X^5 \rangle$ and $\mathbb{Z}_2[X] / \langle X^5 \rangle$.

## Main declarations

* **Strata, degrees, and split partition** (`namespace Papers.arxiv_2604_03101.TruncatedPoly`):
  `TruncatedPoly.biUnion_minDegStratum_odd`, `TruncatedPoly.card_minDegStratum_odd`,
  `TruncatedPoly.adj_iff_of_mem_minDegStratum_odd`,
  `TruncatedPoly.adj_iff_of_mem_minDegStratum_odd_of_ne`,
  `TruncatedPoly.isIndepSet_minDegStratum_odd`,
  `TruncatedPoly.isNIndepSet_minDegStratum_odd`,
  `TruncatedPoly.induce_minDegStratum_odd_eq_bot`,
  `TruncatedPoly.isClique_minDegStratum_odd`,
  `TruncatedPoly.isNClique_minDegStratum_odd`,
  `TruncatedPoly.induce_minDegStratum_odd_eq_top`,
  `TruncatedPoly.degree_of_mem_minDegStratum_odd`,
  `TruncatedPoly.degree_of_mem_minDegStratum_odd_of_le`,
  `TruncatedPoly.degree_of_mem_minDegStratum_odd_of_add_one_le`,
  `TruncatedPoly.oddLowerSet`, `TruncatedPoly.oddLowerSet_def`,
  `TruncatedPoly.mem_oddLowerSet_iff`, `TruncatedPoly.oddUpperSet`,
  `TruncatedPoly.oddUpperSet_def`, `TruncatedPoly.mem_oddUpperSet_iff`,
  `TruncatedPoly.disjoint_oddLowerSet_oddUpperSet`,
  `TruncatedPoly.oddLowerSet_union_oddUpperSet`,
  `TruncatedPoly.isIndepSet_oddLowerSet`, `TruncatedPoly.isClique_oddUpperSet`,
  `TruncatedPoly.card_oddUpperSet`, `TruncatedPoly.card_oddLowerSet`,
  `TruncatedPoly.isNClique_insert_oddUpperSet`.
* **Global invariants and sharp girth** (`namespace Papers.arxiv_2604_03101`):
  `card_zeroDivisorGraph_odd`, `cliqueNum_zeroDivisorGraph_odd`,
  `indepNum_zeroDivisorGraph_odd`, `dominationNumber_zeroDivisorGraph_odd`,
  `connected_zeroDivisorGraph_odd`, `diam_zeroDivisorGraph_odd`,
  `egirth_zeroDivisorGraph_odd_eq_three`, `girth_zeroDivisorGraph_odd_eq_three`,
  `zeroDivisorGraphTwoThreeIsoPathGraphThree`,
  `zeroDivisorGraphTwoThreeIsoPathGraphThree_apply`,
  `truncatedPolyEquivPi_zeroDivisorGraphTwoThreeIsoPathGraphThree_symm`,
  `isAcyclic_zeroDivisorGraph_two_three`, `isTree_zeroDivisorGraph_two_three`,
  `egirth_zeroDivisorGraph_two_three`, `girth_zeroDivisorGraph_two_three`,
  `isAcyclic_zeroDivisorGraph_odd_iff`,
  `egirth_zeroDivisorGraph_odd_eq_three_iff`,
  `girth_zeroDivisorGraph_odd_eq_three_iff`.
* **Quintic and binary benchmarks** (`namespace Papers.arxiv_2604_03101.TruncatedPoly` and
  `namespace Papers.arxiv_2604_03101`):
  `card_zeroDivisorGraph_five`, `TruncatedPoly.card_minDegStratum_five_one`,
  `TruncatedPoly.card_minDegStratum_five_two`,
  `TruncatedPoly.card_minDegStratum_five_three`,
  `TruncatedPoly.card_minDegStratum_five_four`,
  `TruncatedPoly.degree_of_mem_minDegStratum_five_one`,
  `TruncatedPoly.degree_of_mem_minDegStratum_five_two`,
  `TruncatedPoly.degree_of_mem_minDegStratum_five_three`,
  `TruncatedPoly.degree_of_mem_minDegStratum_five_four`,
  `cliqueNum_zeroDivisorGraph_five`, `indepNum_zeroDivisorGraph_five`,
  `dominationNumber_zeroDivisorGraph_five`, `diam_zeroDivisorGraph_five`,
  `girth_zeroDivisorGraph_five`, `card_zeroDivisorGraph_two_five`,
  `TruncatedPoly.card_minDegStratum_two_five_one`,
  `TruncatedPoly.card_minDegStratum_two_five_two`,
  `TruncatedPoly.card_minDegStratum_two_five_three`,
  `TruncatedPoly.card_minDegStratum_two_five_four`,
  `TruncatedPoly.degree_of_mem_minDegStratum_two_five_one`,
  `TruncatedPoly.degree_of_mem_minDegStratum_two_five_two`,
  `TruncatedPoly.degree_of_mem_minDegStratum_two_five_three`,
  `TruncatedPoly.degree_of_mem_minDegStratum_two_five_four`,
  `cliqueNum_zeroDivisorGraph_two_five`, `indepNum_zeroDivisorGraph_two_five`,
  `dominationNumber_zeroDivisorGraph_two_five`, `connected_zeroDivisorGraph_two_five`,
  `diam_zeroDivisorGraph_two_five`, `egirth_zeroDivisorGraph_two_five`,
  `girth_zeroDivisorGraph_two_five`.

## Source correspondence

`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`):
* `\label{section 3}` and `\label{odd case}`: combinatorial decomposition, induced subgraphs,
  vertex degrees, clique number, independence number, domination number, connectedness, diameter,
  and girth of $\Gamma(\mathbb{Z}_p[x] / \langle x^{2b + 1} \rangle)$ for $p$ prime and $b \ge 1$.
* Illustrative family $b = 2$ ($R = \mathbb{Z}_p[x] / \langle x^5 \rangle$) and concrete worked
  example $p = 2, b = 2$ ($R = \mathbb{Z}_2[x] / \langle x^5 \rangle$).

## Formalization Notes

* In `\label{odd case}` (item 4, `arXiv:2604.03101v1`), the theorem statement asserts that the
  girth of $\Gamma(\mathbb{Z}_p[x] / \langle x^{2b + 1} \rangle)$ is $3$ for all primes $p$ and all
  $b \ge 1$, whereas the closing sentence of the proof notes that when $2b + 1 = 3$ and $p = 2$
  ($b = 1, p = 2$), $\Gamma(R)$ has no cycles; in addition, the triangle construction in the proof
  uses $V_{2b - 1}$ and $V_{2b}$ for $b \ge 2$ without separately treating $b = 1, p \ge 3$ (where
  two vertices of $V_2$ and one vertex of $V_1$ form a triangle). We formalize the explicit
  isomorphism $\Gamma(\mathbb{Z}_2[X] / \langle X^3 \rangle) \cong P_3$
  (`zeroDivisorGraphTwoThreeIsoPathGraphThree`), acyclicity (`egirth = ⊤`, `girth = 0`), and the
  sharp equivalence `girth = 3 ↔ ¬ (b = 1 ∧ p = 2)` across all primes $p$ and all $b \ge 1$.
* In the $b = 2$ illustration immediately following `\label{odd case}` (`arXiv:2604.03101v1`), the
  displayed sum $|V_1| + |V_2| = (p^4 - p^3) + (p^3 - p^2)$ is written as $p^4 - p$ instead of
  $p^4 - p^2$ (matching the general formula $p^{2b} - p^b$ at $b = 2$). We formalize the exact
  value `indepNum = p ^ 4 - p ^ 2` (`indepNum_zeroDivisorGraph_five`).
-/

public section

namespace Papers.arxiv_2604_03101

/-! ### 1. Vertex Count, Minimal-Degree Strata, Induced Subgraphs, and Split Partition -/

/-- For a prime `p` and `1 ≤ b`, the zero-divisor graph of `TruncatedPoly p (2 * b + 1)` has
$p^{2b} - 1$ vertices. -/
theorem card_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))) =
      p ^ (2 * b) - 1 := by
  rw [← Finset.card_univ,
    ← TruncatedPoly.biUnion_minDegStratum_eq_univ (Nat.le_add_left 1 (2 * b)),
    Finset.card_biUnion (fun _ _ _ _ hab ↦ TruncatedPoly.disjoint_minDegStratum_of_ne hab),
    TruncatedPoly.sum_card_minDegStratum_Icc (by omega) (le_refl 1) (by omega),
    Nat.add_sub_cancel]

namespace TruncatedPoly

/-- The minimal-degree strata $V_1, \dots, V_{2b}$ partition the vertex set of the zero-divisor
graph of `TruncatedPoly p (2 * b + 1)`. -/
theorem biUnion_minDegStratum_odd (p b : ℕ) [Fact p.Prime] :
    (Finset.Icc 1 (2 * b)).biUnion (minDegStratum p (2 * b + 1)) = Finset.univ := by
  simpa using biUnion_minDegStratum_eq_univ (p := p) (Nat.le_add_left 1 (2 * b))

/-- For `1 ≤ i ≤ 2 * b`, the `i`-th minimal-degree stratum in `TruncatedPoly p (2 * b + 1)`
has cardinality $(p - 1) p^{2b - i}$. -/
theorem card_minDegStratum_odd {p b i : ℕ} [Fact p.Prime] (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * b) :
    (minDegStratum p (2 * b + 1) i).card = (p - 1) * p ^ (2 * b - i) := by
  rw [card_minDegStratum hi1 (by omega : i < 2 * b + 1), Nat.add_sub_cancel]

/-- Distinct vertices `u ∈ V_i` and `v ∈ V_j` in `TruncatedPoly p (2 * b + 1)` are adjacent in
the zero-divisor graph if and only if `2 * b + 1 ≤ i + j`. -/
theorem adj_iff_of_mem_minDegStratum_odd {p b i j : ℕ} [Fact p.Prime]
    {u v : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))}
    (hu : u ∈ minDegStratum p (2 * b + 1) i) (hv : v ∈ minDegStratum p (2 * b + 1) j)
    (huv : u ≠ v) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).Adj u v ↔
      2 * b + 1 ≤ i + j := by
  rw [zeroDivisorGraph_adj_iff_minDeg, mem_minDegStratum_iff.mp hu, mem_minDegStratum_iff.mp hv,
    and_iff_right huv]

/-- For distinct stratum indices `i ≠ j`, a vertex `u ∈ V_i` and a vertex `v ∈ V_j` in
`TruncatedPoly p (2 * b + 1)` are adjacent if and only if `2 * b + 1 ≤ i + j`. -/
theorem adj_iff_of_mem_minDegStratum_odd_of_ne {p b i j : ℕ} [Fact p.Prime] (hij : i ≠ j)
    {u v : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))}
    (hu : u ∈ minDegStratum p (2 * b + 1) i) (hv : v ∈ minDegStratum p (2 * b + 1) j) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).Adj u v ↔
      2 * b + 1 ≤ i + j :=
  adj_iff_of_mem_minDegStratum_odd hu hv
    (Finset.disjoint_left.mp (disjoint_minDegStratum_of_ne hij) hu <| · ▸ hv)

/-- For `i ≤ b`, the minimal-degree stratum `V_i` in `TruncatedPoly p (2 * b + 1)` is an
independent set in the zero-divisor graph. -/
theorem isIndepSet_minDegStratum_odd {p b i : ℕ} [Fact p.Prime] (hib : i ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsIndepSet
      (minDegStratum p (2 * b + 1) i :
        Set (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1)))) :=
  isIndepSet_minDegStratum_of_two_mul_lt (by omega)

/-- For `1 ≤ i ≤ b`, the minimal-degree stratum `V_i` in `TruncatedPoly p (2 * b + 1)` is an
independent set of cardinality $(p - 1) p^{2b - i}$. -/
theorem isNIndepSet_minDegStratum_odd {p b i : ℕ} [Fact p.Prime] (hi1 : 1 ≤ i) (hib : i ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsNIndepSet
      ((p - 1) * p ^ (2 * b - i)) (minDegStratum p (2 * b + 1) i) :=
  ⟨isIndepSet_minDegStratum_odd hib, card_minDegStratum_odd hi1 (by omega)⟩

/-- For `i ≤ b`, the subgraph induced on the minimal-degree stratum `V_i` in
`TruncatedPoly p (2 * b + 1)` is the empty graph $\overline{K}_{|V_i|}$ (`⊥`). -/
theorem induce_minDegStratum_odd_eq_bot {p b i : ℕ} [Fact p.Prime] (hib : i ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).induce
      (minDegStratum p (2 * b + 1) i :
        Set (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1)))) = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
  exact fun hadj ↦ isIndepSet_minDegStratum_odd hib hu hv hadj.ne hadj

/-- For `b + 1 ≤ i`, the minimal-degree stratum `V_i` in `TruncatedPoly p (2 * b + 1)` is a
clique in the zero-divisor graph. -/
theorem isClique_minDegStratum_odd {p b i : ℕ} [Fact p.Prime] (hib : b + 1 ≤ i) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsClique
      (minDegStratum p (2 * b + 1) i :
        Set (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1)))) :=
  isClique_minDegStratum_of_le_two_mul (by omega)

/-- For `b + 1 ≤ i ≤ 2 * b`, the minimal-degree stratum `V_i` in
`TruncatedPoly p (2 * b + 1)` is a clique of cardinality $(p - 1) p^{2b - i}$. -/
theorem isNClique_minDegStratum_odd {p b i : ℕ} [Fact p.Prime] (hib : b + 1 ≤ i)
    (hi2 : i ≤ 2 * b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsNClique
      ((p - 1) * p ^ (2 * b - i)) (minDegStratum p (2 * b + 1) i) :=
  ⟨isClique_minDegStratum_odd hib, card_minDegStratum_odd (by omega) hi2⟩

/-- For `b + 1 ≤ i`, the subgraph induced on the minimal-degree stratum `V_i` in
`TruncatedPoly p (2 * b + 1)` is the complete graph $K_{|V_i|}$ (`⊤`). -/
theorem induce_minDegStratum_odd_eq_top {p b i : ℕ} [Fact p.Prime] (hib : b + 1 ≤ i) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).induce
      (minDegStratum p (2 * b + 1) i :
        Set (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1)))) = ⊤ :=
  SimpleGraph.induce_eq_top.mpr (isClique_minDegStratum_odd hib)

/-- Exact vertex degree of `v ∈ V_i` in the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)`: $p^i - 1$ when $i \le b$, and $p^i - 2$ when $b + 1 \le i$. -/
theorem degree_of_mem_minDegStratum_odd {p b i : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))}
    (hv : v ∈ minDegStratum p (2 * b + 1) i) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).degree v =
      if i ≤ b then p ^ i - 1 else p ^ i - 2 := by
  rw [degree_of_mem_minDegStratum hv]
  have hiff : (2 * i < 2 * b + 1) ↔ i ≤ b := by omega
  simp [hiff]

/-- For `i ≤ b`, every vertex `v ∈ V_i` in `TruncatedPoly p (2 * b + 1)` has degree
$p^i - 1$. -/
theorem degree_of_mem_minDegStratum_odd_of_le {p b i : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))}
    (hv : v ∈ minDegStratum p (2 * b + 1) i) (hib : i ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).degree v = p ^ i - 1 := by
  simp [degree_of_mem_minDegStratum_odd hv, hib]

/-- For `b + 1 ≤ i`, every vertex `v ∈ V_i` in `TruncatedPoly p (2 * b + 1)` has degree
$p^i - 2$. -/
theorem degree_of_mem_minDegStratum_odd_of_add_one_le {p b i : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))}
    (hv : v ∈ minDegStratum p (2 * b + 1) i) (hib : b + 1 ≤ i) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).degree v = p ^ i - 2 := by
  have hnot : ¬ i ≤ b := by omega
  simp [degree_of_mem_minDegStratum_odd hv, hnot]

/-- The lower union of strata $S_0 = \bigcup_{i = 1}^b V_i$ in `TruncatedPoly p (2 * b + 1)`,
forming a maximum independent set in the zero-divisor graph. -/
noncomputable def oddLowerSet (p b : ℕ) [Fact p.Prime] :
    Finset (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))) :=
  (Finset.Icc 1 b).biUnion (minDegStratum p (2 * b + 1))

/-- Definitional unfolding of `TruncatedPoly.oddLowerSet`. -/
theorem oddLowerSet_def (p b : ℕ) [Fact p.Prime] :
    oddLowerSet p b = (Finset.Icc 1 b).biUnion (minDegStratum p (2 * b + 1)) := by rfl

/-- Membership characterization for `TruncatedPoly.oddLowerSet`. -/
@[simp, grind =]
theorem mem_oddLowerSet_iff {p b : ℕ} [Fact p.Prime]
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))} :
    x ∈ oddLowerSet p b ↔ minDeg x ≤ b := by
  simp only [oddLowerSet, Finset.mem_biUnion, Finset.mem_Icc, mem_minDegStratum_iff]
  exact ⟨fun ⟨_, ⟨_, hib⟩, hxi⟩ ↦ hxi ▸ hib, fun hxb ↦ ⟨minDeg x, ⟨one_le_minDeg x, hxb⟩, rfl⟩⟩

/-- The upper union of strata $C = \bigcup_{i = b + 1}^{2b} V_i$ in
`TruncatedPoly p (2 * b + 1)`, forming a clique of cardinality $p^b - 1$. -/
noncomputable def oddUpperSet (p b : ℕ) [Fact p.Prime] :
    Finset (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))) :=
  (Finset.Icc (b + 1) (2 * b)).biUnion (minDegStratum p (2 * b + 1))

/-- Definitional unfolding of `TruncatedPoly.oddUpperSet`. -/
theorem oddUpperSet_def (p b : ℕ) [Fact p.Prime] :
    oddUpperSet p b = (Finset.Icc (b + 1) (2 * b)).biUnion (minDegStratum p (2 * b + 1)) := by rfl

/-- Membership characterization for `TruncatedPoly.oddUpperSet`. -/
@[simp, grind =]
theorem mem_oddUpperSet_iff {p b : ℕ} [Fact p.Prime]
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))} :
    x ∈ oddUpperSet p b ↔ b + 1 ≤ minDeg x := by
  simp only [oddUpperSet, Finset.mem_biUnion, Finset.mem_Icc, mem_minDegStratum_iff]
  have hlt : minDeg x < 2 * b + 1 := minDeg_lt x
  exact ⟨fun ⟨_, ⟨hib, _⟩, hxi⟩ ↦ hxi ▸ hib, fun hbx ↦ ⟨minDeg x, ⟨hbx, by omega⟩, rfl⟩⟩

/-- `oddLowerSet p b` and `oddUpperSet p b` are disjoint. -/
theorem disjoint_oddLowerSet_oddUpperSet (p b : ℕ) [Fact p.Prime] :
    Disjoint (oddLowerSet p b) (oddUpperSet p b) := by
  rw [Finset.disjoint_left]
  intro x hxl hxu
  rw [mem_oddLowerSet_iff] at hxl
  rw [mem_oddUpperSet_iff] at hxu
  omega

/-- `oddLowerSet p b` and `oddUpperSet p b` cover the entire vertex set of the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)`. -/
theorem oddLowerSet_union_oddUpperSet (p b : ℕ) [Fact p.Prime] :
    oddLowerSet p b ∪ oddUpperSet p b = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_oddLowerSet_iff, mem_oddUpperSet_iff, Finset.mem_univ, iff_true]
  omega

/-- `oddLowerSet p b` is an independent set in the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)`. -/
theorem isIndepSet_oddLowerSet (p b : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsIndepSet
      (oddLowerSet p b :
        Set (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1)))) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_oddLowerSet_iff] at hu hv
  rw [zeroDivisorGraph_adj_iff_minDeg] at hadj
  omega

/-- `oddUpperSet p b` is a clique in the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)`. -/
theorem isClique_oddUpperSet (p b : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsClique
      (oddUpperSet p b :
        Set (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1)))) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, mem_oddUpperSet_iff] at hu hv
  rw [zeroDivisorGraph_adj_iff_minDeg]
  exact ⟨huv, by omega⟩

/-- For `1 ≤ b`, `oddUpperSet p b` has cardinality $p^b - 1$. -/
theorem card_oddUpperSet {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (oddUpperSet p b).card = p ^ b - 1 := by
  have hsum := sum_card_minDegStratum_Icc (p := p) (c := 2 * b + 1) (m := b + 1)
    (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel, show 2 * b + 1 - (b + 1) = b by omega] at hsum
  rw [oddUpperSet_def,
    Finset.card_biUnion (fun _ _ _ _ hab ↦ disjoint_minDegStratum_of_ne hab), hsum]

/-- For `1 ≤ b`, `oddLowerSet p b` has cardinality $p^{2b} - p^b$. -/
theorem card_oddLowerSet {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (oddLowerSet p b).card = p ^ (2 * b) - p ^ b := by
  have hunion : (oddLowerSet p b ∪ oddUpperSet p b).card =
      Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))) := by
    rw [oddLowerSet_union_oddUpperSet, Finset.card_univ]
  rw [Finset.card_union_of_disjoint (disjoint_oddLowerSet_oddUpperSet p b),
    card_oddUpperSet hb, card_zeroDivisorGraph_odd hb] at hunion
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hpb : 1 ≤ p ^ b := Nat.one_le_pow b p hp1
  have hp2b : p ^ b ≤ p ^ (2 * b) := Nat.pow_le_pow_right hp1 (by omega)
  omega

/-- Adjoining any vertex `v ∈ V_b` to `oddUpperSet p b` yields a clique of cardinality $p^b$ in the
zero-divisor graph of `TruncatedPoly p (2 * b + 1)`. -/
theorem isNClique_insert_oddUpperSet {p b : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))}
    (hv : v ∈ minDegStratum p (2 * b + 1) b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsNClique
      (p ^ b) (insert v (oddUpperSet p b)) := by
  have hvb : minDeg v = b := mem_minDegStratum_iff.mp hv
  have hb : 1 ≤ b := hvb ▸ one_le_minDeg v
  have hv_notMem : v ∉ oddUpperSet p b := by simp [hvb]
  have hp1 : 1 ≤ p ^ b := Nat.one_le_pow b p (Fact.out : p.Prime).one_lt.le
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_insert]
    refine (isClique_oddUpperSet p b).insert fun u hu huv ↦ ?_
    rw [Finset.mem_coe, mem_oddUpperSet_iff] at hu
    rw [zeroDivisorGraph_adj_iff_minDeg, hvb]
    exact ⟨huv, by omega⟩
  · rw [Finset.card_insert_of_notMem hv_notMem, card_oddUpperSet hb]
    omega

end TruncatedPoly

/-! ### 2. Exact Clique, Independence, and Domination Numbers -/

private lemma card_le_pow_of_isClique_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    {S : Finset (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1)))}
    (hS : (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsClique
      (S : Set (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))))) :
    S.card ≤ p ^ b := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · obtain ⟨f, hfS, hfm⟩ := Finset.mem_image.mp
      (Finset.min'_mem (S.image TruncatedPoly.minDeg) (hSne.image TruncatedPoly.minDeg))
    have hmin : ∀ g ∈ S, TruncatedPoly.minDeg f ≤ TruncatedPoly.minDeg g := fun g hg ↦ by
      rw [hfm]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hg)
    by_cases hfb : b + 1 ≤ TruncatedPoly.minDeg f
    · have hsub : S ⊆ TruncatedPoly.oddUpperSet p b := fun g hg ↦
        TruncatedPoly.mem_oddUpperSet_iff.mpr (hfb.trans (hmin g hg))
      exact (Finset.card_le_card hsub).trans
        ((TruncatedPoly.card_oddUpperSet hb).trans_le (Nat.sub_le _ _))
    · have hsub : S ⊆ insert f (TruncatedPoly.oddUpperSet p b) := fun g hg ↦ by
        by_cases hgf : g = f
        · simp [hgf]
        · refine Finset.mem_insert_of_mem (TruncatedPoly.mem_oddUpperSet_iff.mpr ?_)
          have hadj := hS hfS hg (Ne.symm hgf)
          rw [TruncatedPoly.zeroDivisorGraph_adj_iff_minDeg] at hadj
          omega
      have hf_notMem : f ∉ TruncatedPoly.oddUpperSet p b := by
        rw [TruncatedPoly.mem_oddUpperSet_iff]
        omega
      have hp1 : 1 ≤ p ^ b := Nat.one_le_pow b p (Fact.out : p.Prime).one_lt.le
      calc S.card ≤ (insert f (TruncatedPoly.oddUpperSet p b)).card := Finset.card_le_card hsub
        _ = (TruncatedPoly.oddUpperSet p b).card + 1 := Finset.card_insert_of_notMem hf_notMem
        _ = p ^ b := by rw [TruncatedPoly.card_oddUpperSet hb]; omega

/-- For a prime `p` and `1 ≤ b`, the clique number of the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)` equals $p^b$. -/
theorem cliqueNum_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).cliqueNum = p ^ b := by
  set G := SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))
  apply le_antisymm
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    exact hS.card_eq ▸ card_le_pow_of_isClique_odd hb hS.isClique
  · have hpos : 0 < (TruncatedPoly.minDegStratum p (2 * b + 1) b).card := by
      rw [TruncatedPoly.card_minDegStratum_odd hb (by omega)]
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hK := TruncatedPoly.isNClique_insert_oddUpperSet hv
    exact hK.card_eq ▸ hK.isClique.card_le_cliqueNum

private lemma card_le_oddLowerSet_of_isIndepSet {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    {S : Finset (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1)))}
    (hS : (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsIndepSet
      (S : Set (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))))) :
    S.card ≤ (TruncatedPoly.oddLowerSet p b).card := by
  by_cases hInt : (S ∩ TruncatedPoly.oddUpperSet p b).Nonempty
  · obtain ⟨v, hv⟩ := hInt
    obtain ⟨hvS, hvU⟩ := Finset.mem_inter.mp hv
    have hv_deg : b + 1 ≤ TruncatedPoly.minDeg v := TruncatedPoly.mem_oddUpperSet_iff.mp hvU
    set j₀ := TruncatedPoly.minDeg v
    set A := (Finset.Icc 1 (2 * b - j₀)).biUnion (TruncatedPoly.minDegStratum p (2 * b + 1))
    have hS_sub : S ⊆ insert v A := fun u huS ↦ by
      by_cases huU : u ∈ TruncatedPoly.oddUpperSet p b
      · have huv : u = v := by
          by_contra hne
          exact hS huS hvS hne (TruncatedPoly.isClique_oddUpperSet p b huU hvU hne)
        simp [huv]
      · refine Finset.mem_insert_of_mem ?_
        have huv : u ≠ v := fun heq ↦ huU (heq ▸ hvU)
        have hnadj :
            ¬ (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).Adj u v :=
          hS huS hvS huv
        rw [TruncatedPoly.zeroDivisorGraph_adj_iff_minDeg, not_and_or, not_not] at hnadj
        have hsum : ¬ (2 * b + 1 ≤ TruncatedPoly.minDeg u + j₀) :=
          hnadj.resolve_left huv
        simp only [A, Finset.mem_biUnion, Finset.mem_Icc, TruncatedPoly.mem_minDegStratum_iff]
        exact ⟨TruncatedPoly.minDeg u, ⟨TruncatedPoly.one_le_minDeg u, by omega⟩, rfl⟩
    have hVb_pos : 0 < (TruncatedPoly.minDegStratum p (2 * b + 1) b).card := by
      rw [TruncatedPoly.card_minDegStratum_odd hb (by omega)]
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hVb_pos
    have hwb : TruncatedPoly.minDeg w = b := TruncatedPoly.mem_minDegStratum_iff.mp hw
    have hw_notMem_A : w ∉ A := by
      simp only [A, Finset.mem_biUnion, Finset.mem_Icc, TruncatedPoly.mem_minDegStratum_iff, hwb]
      rintro ⟨i, ⟨_, hi2⟩, rfl⟩
      omega
    have hins_sub : insert w A ⊆ TruncatedPoly.oddLowerSet p b := by
      intro x hx
      rw [TruncatedPoly.mem_oddLowerSet_iff]
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · omega
      · simp only [A, Finset.mem_biUnion, Finset.mem_Icc,
          TruncatedPoly.mem_minDegStratum_iff] at hxA
        obtain ⟨i, ⟨_, hi2⟩, hxi⟩ := hxA
        omega
    calc S.card ≤ (insert v A).card := Finset.card_le_card hS_sub
      _ ≤ A.card + 1 := Finset.card_insert_le v A
      _ = (insert w A).card := (Finset.card_insert_of_notMem hw_notMem_A).symm
      _ ≤ (TruncatedPoly.oddLowerSet p b).card := Finset.card_le_card hins_sub
  · rw [Finset.not_nonempty_iff_eq_empty] at hInt
    have hsub : S ⊆ TruncatedPoly.oddLowerSet p b := fun u huS ↦ by
      have huU : u ∉ TruncatedPoly.oddUpperSet p b := fun h ↦ by
        have hmem : u ∈ S ∩ TruncatedPoly.oddUpperSet p b := Finset.mem_inter.mpr ⟨huS, h⟩
        rw [hInt] at hmem
        exact Finset.notMem_empty u hmem
      rw [TruncatedPoly.mem_oddUpperSet_iff] at huU
      rw [TruncatedPoly.mem_oddLowerSet_iff]
      omega
    exact Finset.card_le_card hsub

/-- For a prime `p` and `1 ≤ b`, the independence number of the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)` equals $p^{2b} - p^b$. -/
theorem indepNum_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).indepNum =
      p ^ (2 * b) - p ^ b := by
  set G := SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))
  rw [← TruncatedPoly.card_oddLowerSet hb]
  apply le_antisymm
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    exact hS.card_eq ▸ card_le_oddLowerSet_of_isIndepSet hb hS.isIndepSet
  · exact (TruncatedPoly.isIndepSet_oddLowerSet p b).card_le_indepNum

/-- For a prime `p` and `1 ≤ b`, the domination number of the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)` equals `1`. -/
theorem dominationNumber_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).dominationNumber = 1 :=
  zeroDivisorGraph_truncatedPoly_dominationNumber (by omega)

/-! ### 3. Connectedness, Diameter, and Sharp Girth Dichotomy -/

/-- For a prime `p` and `1 ≤ b`, the zero-divisor graph of `TruncatedPoly p (2 * b + 1)` is
connected. -/
theorem connected_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).Connected :=
  zeroDivisorGraph_truncatedPoly_connected (by omega)

/-- For a prime `p` and `1 ≤ b`, the diameter of the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)` equals `2`. -/
theorem diam_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).diam = 2 :=
  zeroDivisorGraph_truncatedPoly_diam_eq_two (by omega)

private lemma exists_three_clique_zeroDivisorGraph_odd {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    (h : ¬ (b = 1 ∧ p = 2)) :
    ∃ s : Finset (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b + 1))),
      (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsNClique 3 s := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases eq_or_lt_of_le hb with rfl | hb2
  · have hp3 : 3 ≤ p := by omega
    have hV2_card : 1 < (TruncatedPoly.minDegStratum p (2 * 1 + 1) 2).card := by
      rw [TruncatedPoly.card_minDegStratum_odd (by decide) (by decide)]
      simp only [Nat.sub_self, pow_zero, mul_one]
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hV2_card
    have hV1_pos : 0 < (TruncatedPoly.minDegStratum p (2 * 1 + 1) 1).card := by
      rw [TruncatedPoly.card_minDegStratum_odd (le_refl 1) (by decide)]
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hV1_pos
    refine ⟨{x, y, z}, SimpleGraph.is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · exact (TruncatedPoly.adj_iff_of_mem_minDegStratum_odd hx hy hxy).mpr (by decide)
    · exact (TruncatedPoly.adj_iff_of_mem_minDegStratum_odd_of_ne (by decide) hx hz).mpr (by decide)
    · exact (TruncatedPoly.adj_iff_of_mem_minDegStratum_odd_of_ne (by decide) hy hz).mpr (by decide)
  · have hV_card : 1 < (TruncatedPoly.minDegStratum p (2 * b + 1) (2 * b - 1)).card := by
      rw [TruncatedPoly.card_minDegStratum_odd (by omega) (by omega),
        show 2 * b - (2 * b - 1) = 1 by omega, pow_one]
      calc 1 < 1 * 2 := by decide
        _ ≤ (p - 1) * p := Nat.mul_le_mul (by omega) hp2
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hV_card
    obtain ⟨z, hz⟩ :=
      TruncatedPoly.minDegStratum_sub_one_nonempty (p := p) (by omega : 2 ≤ 2 * b + 1)
    rw [Nat.add_sub_cancel] at hz
    refine ⟨{x, y, z}, SimpleGraph.is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · exact (TruncatedPoly.adj_iff_of_mem_minDegStratum_odd hx hy hxy).mpr (by omega)
    · exact (TruncatedPoly.adj_iff_of_mem_minDegStratum_odd_of_ne (by omega) hx hz).mpr (by omega)
    · exact (TruncatedPoly.adj_iff_of_mem_minDegStratum_odd_of_ne (by omega) hy hz).mpr (by omega)

/-- For a prime `p` and `1 ≤ b` with `¬ (b = 1 ∧ p = 2)`, the extended girth of the zero-divisor
graph of `TruncatedPoly p (2 * b + 1)` equals `3`. -/
theorem egirth_zeroDivisorGraph_odd_eq_three {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    (h : ¬ (b = 1 ∧ p = 2)) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).egirth = 3 := by
  obtain ⟨_, w, hw, hlen⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp
    (exists_three_clique_zeroDivisorGraph_odd hb h)
  refine le_antisymm ?_ SimpleGraph.three_le_egirth
  simpa [hlen] using hw.egirth_le_length

/-- For a prime `p` and `1 ≤ b` with `¬ (b = 1 ∧ p = 2)`, the girth of the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)` equals `3`. -/
theorem girth_zeroDivisorGraph_odd_eq_three {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    (h : ¬ (b = 1 ∧ p = 2)) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).girth = 3 := by
  obtain ⟨_, w, hw, hlen⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp
    (exists_three_clique_zeroDivisorGraph_odd hb h)
  have hnot_acyc : ¬ (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsAcyclic :=
    fun hA ↦ hA w hw
  exact le_antisymm (hlen ▸ hw.girth_le_length) (SimpleGraph.three_le_girth hnot_acyc)

private def twoThreeCoord (j : Fin 3) (k : Fin 3) : ZMod 2 :=
  match j.1, k.1 with
  | 0, 1 => 1
  | 1, 2 => 1
  | 2, 1 => 1
  | 2, 2 => 1
  | _, _ => 0

private lemma zmod_two_eq_zero_or_one : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide

private lemma twoThreeCoord_mem_nonZeroZeroDivisors (j : Fin 3) :
    (truncatedPolyEquivPi 2 3).symm (twoThreeCoord j) ∈
      Ring.nonZeroZeroDivisors (TruncatedPoly 2 3) := by
  rw [mem_nonZeroZeroDivisors_truncatedPoly_iff (by decide : 1 ≤ 3),
    LinearEquiv.apply_symm_apply]
  refine ⟨fun h0 ↦ ?_, by fin_cases j <;> rfl⟩
  have hzero : twoThreeCoord j = 0 :=
    (LinearEquiv.map_eq_zero_iff (truncatedPolyEquivPi 2 3).symm).mp h0
  fin_cases j <;> first
    | exact one_ne_zero (congrFun hzero 1)
    | exact one_ne_zero (congrFun hzero 2)

private noncomputable def twoThreeEquiv :
    Ring.nonZeroZeroDivisors (TruncatedPoly 2 3) ≃ Fin 3 where
  toFun x :=
    if truncatedPolyEquivPi 2 3 x.1 1 = 0 then 1
    else if truncatedPolyEquivPi 2 3 x.1 2 = 0 then 0
    else 2
  invFun j := ⟨(truncatedPolyEquivPi 2 3).symm (twoThreeCoord j),
    twoThreeCoord_mem_nonZeroZeroDivisors j⟩
  left_inv x := by
    obtain ⟨hx_ne, hx0⟩ :=
      (mem_nonZeroZeroDivisors_truncatedPoly_iff (by decide : 1 ≤ 3) x.1).mp x.2
    have ha0 : truncatedPolyEquivPi 2 3 x.1 0 = 0 := hx0
    ext1; apply (truncatedPolyEquivPi 2 3).injective; ext k
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases zmod_two_eq_zero_or_one (truncatedPolyEquivPi 2 3 x.1 1) with ha1 | ha1 <;>
      rcases zmod_two_eq_zero_or_one (truncatedPolyEquivPi 2 3 x.1 2) with ha2 | ha2
    · exfalso
      refine hx_ne ((truncatedPolyEquivPi 2 3).injective <| funext fun m ↦ ?_)
      rw [map_zero, Pi.zero_apply]
      have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
      rcases hm_cases with rfl | rfl | rfl <;> assumption
    · simp only [ha1, ↓reduceIte, LinearEquiv.apply_symm_apply]
      rcases hk_cases with rfl | rfl | rfl <;> [exact ha0.symm; exact ha1.symm; exact ha2.symm]
    · simp only [ha1, one_ne_zero, ↓reduceIte, ha2, LinearEquiv.apply_symm_apply]
      rcases hk_cases with rfl | rfl | rfl <;> [exact ha0.symm; exact ha1.symm; exact ha2.symm]
    · simp only [ha1, ha2, one_ne_zero, ↓reduceIte, LinearEquiv.apply_symm_apply]
      rcases hk_cases with rfl | rfl | rfl <;> [exact ha0.symm; exact ha1.symm; exact ha2.symm]
  right_inv j := by
    dsimp only; rw [LinearEquiv.apply_symm_apply]; fin_cases j <;> decide

private lemma minDeg_twoThreeEquiv_symm (j : Fin 3) :
    TruncatedPoly.minDeg (twoThreeEquiv.symm j) = if j = 1 then 2 else 1 := by
  rw [TruncatedPoly.minDeg_eq_iff]
  change ∃ hi : (if j = 1 then 2 else 1) < 3,
    truncatedPolyEquivPi 2 3 ((truncatedPolyEquivPi 2 3).symm (twoThreeCoord j)) ⟨_, hi⟩ ≠ 0 ∧
    ∀ k : Fin 3, (k : ℕ) < (if j = 1 then 2 else 1) →
      truncatedPolyEquivPi 2 3 ((truncatedPolyEquivPi 2 3).symm (twoThreeCoord j)) k = 0
  rw [LinearEquiv.apply_symm_apply]
  fin_cases j <;> refine ⟨by decide, by decide, fun k hk ↦ ?_⟩ <;>
    fin_cases k <;> simp_all [twoThreeCoord]

/-- Explicit graph isomorphism between the zero-divisor graph of
$\mathbb{Z}_2[X] / \langle X^3 \rangle$ (`TruncatedPoly 2 3`) and the 3-vertex path graph
`SimpleGraph.pathGraph 3`, sending $\overline{X} \mapsto 0$, $\overline{X}^2 \mapsto 1$, and
$\overline{X} + \overline{X}^2 \mapsto 2$. -/
noncomputable def zeroDivisorGraphTwoThreeIsoPathGraphThree :
    SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3) ≃g SimpleGraph.pathGraph 3 where
  toEquiv := twoThreeEquiv
  map_rel_iff' {x y} := by
    obtain ⟨i, rfl⟩ := twoThreeEquiv.symm.surjective x
    obtain ⟨j, rfl⟩ := twoThreeEquiv.symm.surjective y
    simp only [Equiv.apply_symm_apply, SimpleGraph.pathGraph_adj,
      TruncatedPoly.zeroDivisorGraph_adj_iff_minDeg, twoThreeEquiv.symm.injective.ne_iff,
      minDeg_twoThreeEquiv_symm]
    fin_cases i <;> fin_cases j <;> decide

@[simp, grind =]
theorem zeroDivisorGraphTwoThreeIsoPathGraphThree_apply
    (x : Ring.nonZeroZeroDivisors (TruncatedPoly 2 3)) :
    zeroDivisorGraphTwoThreeIsoPathGraphThree x =
      if truncatedPolyEquivPi 2 3 x.1 1 = 0 then 1
      else if truncatedPolyEquivPi 2 3 x.1 2 = 0 then 0
      else 2 := by rfl

@[simp, grind =]
theorem truncatedPolyEquivPi_zeroDivisorGraphTwoThreeIsoPathGraphThree_symm (j k : Fin 3) :
    truncatedPolyEquivPi 2 3 (zeroDivisorGraphTwoThreeIsoPathGraphThree.symm j).1 k =
      if j = 0 then (if k = 1 then 1 else 0)
      else if j = 1 then (if k = 2 then 1 else 0)
      else (if k = 0 then 0 else 1) := by
  change truncatedPolyEquivPi 2 3 ((truncatedPolyEquivPi 2 3).symm (twoThreeCoord j)) k = _
  rw [LinearEquiv.apply_symm_apply]; fin_cases j <;> fin_cases k <;> decide

/-- The zero-divisor graph of $\mathbb{Z}_2[X] / \langle X^3 \rangle$ is acyclic. -/
theorem isAcyclic_zeroDivisorGraph_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).IsAcyclic :=
  zeroDivisorGraphTwoThreeIsoPathGraphThree.isAcyclic_iff.mpr (SimpleGraph.isAcyclic_pathGraph 3)

/-- The zero-divisor graph of $\mathbb{Z}_2[X] / \langle X^3 \rangle$ is a tree. -/
theorem isTree_zeroDivisorGraph_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).IsTree :=
  zeroDivisorGraphTwoThreeIsoPathGraphThree.isTree_iff.mpr (SimpleGraph.isTree_pathGraph_add_one 2)

/-- The extended girth of `zeroDivisorGraph (TruncatedPoly 2 3)` is `⊤` (`∞`). -/
theorem egirth_zeroDivisorGraph_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).egirth = ⊤ :=
  isAcyclic_zeroDivisorGraph_two_three.egirth_eq_top

/-- The girth of `zeroDivisorGraph (TruncatedPoly 2 3)` equals `0` (acyclic value). -/
theorem girth_zeroDivisorGraph_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 3)).girth = 0 :=
  isAcyclic_zeroDivisorGraph_two_three.girth_eq_zero

/-- For a prime `p` and `1 ≤ b`, the zero-divisor graph of `TruncatedPoly p (2 * b + 1)` is
acyclic if and only if `b = 1` and `p = 2`. -/
theorem isAcyclic_zeroDivisorGraph_odd_iff {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).IsAcyclic ↔
      b = 1 ∧ p = 2 := by
  refine ⟨fun hA ↦ ?_, by rintro ⟨rfl, rfl⟩; exact isAcyclic_zeroDivisorGraph_two_three⟩
  by_contra hne
  have hg3 := girth_zeroDivisorGraph_odd_eq_three (p := p) hb hne
  rw [hA.girth_eq_zero] at hg3; exact absurd hg3 (by decide)

/-- Sharp characterization: for a prime `p` and `1 ≤ b`, the extended girth of the zero-divisor
graph of `TruncatedPoly p (2 * b + 1)` equals `3` if and only if `¬ (b = 1 ∧ p = 2)`. -/
theorem egirth_zeroDivisorGraph_odd_eq_three_iff {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).egirth = 3 ↔
      ¬ (b = 1 ∧ p = 2) := by
  refine ⟨fun heg ⟨hb1, hp2⟩ ↦ ?_, egirth_zeroDivisorGraph_odd_eq_three hb⟩
  subst hb1 hp2; rw [egirth_zeroDivisorGraph_two_three] at heg; exact absurd heg (by decide)

/-- Sharp characterization: for a prime `p` and `1 ≤ b`, the girth of the zero-divisor graph of
`TruncatedPoly p (2 * b + 1)` equals `3` if and only if `¬ (b = 1 ∧ p = 2)`. -/
theorem girth_zeroDivisorGraph_odd_eq_three_iff {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b + 1))).girth = 3 ↔
      ¬ (b = 1 ∧ p = 2) := by
  refine ⟨fun hg ⟨hb1, hp2⟩ ↦ ?_, girth_zeroDivisorGraph_odd_eq_three hb⟩
  subst hb1 hp2; rw [girth_zeroDivisorGraph_two_three] at hg; exact absurd hg (by decide)

/-! ### 4. Quintic Family ($b = 2$, $c = 5$) and Binary Benchmark ($p = 2, b = 2$) -/

/-- For any prime `p`, the zero-divisor graph of `TruncatedPoly p 5` has $p^4 - 1$ vertices. -/
theorem card_zeroDivisorGraph_five {p : ℕ} [Fact p.Prime] :
    Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly p 5)) = p ^ 4 - 1 :=
  card_zeroDivisorGraph_odd (b := 2) (by decide)

namespace TruncatedPoly

/-- In `TruncatedPoly p 5`, $|V_1| = p^4 - p^3$. -/
theorem card_minDegStratum_five_one {p : ℕ} [Fact p.Prime] :
    (minDegStratum p 5 1).card = p ^ 4 - p ^ 3 := by
  rw [card_minDegStratum_odd (b := 2) (by decide) (by decide)]
  calc (p - 1) * p ^ 3 = p * p ^ 3 - 1 * p ^ 3 := Nat.sub_mul p 1 (p ^ 3)
    _ = p ^ 4 - p ^ 3 := by ring_nf

/-- In `TruncatedPoly p 5`, $|V_2| = p^3 - p^2$. -/
theorem card_minDegStratum_five_two {p : ℕ} [Fact p.Prime] :
    (minDegStratum p 5 2).card = p ^ 3 - p ^ 2 := by
  rw [card_minDegStratum_odd (b := 2) (by decide) (by decide)]
  calc (p - 1) * p ^ 2 = p * p ^ 2 - 1 * p ^ 2 := Nat.sub_mul p 1 (p ^ 2)
    _ = p ^ 3 - p ^ 2 := by ring_nf

/-- In `TruncatedPoly p 5`, $|V_3| = p^2 - p$. -/
theorem card_minDegStratum_five_three {p : ℕ} [Fact p.Prime] :
    (minDegStratum p 5 3).card = p ^ 2 - p := by
  rw [card_minDegStratum_odd (b := 2) (by decide) (by decide)]
  calc (p - 1) * p ^ 1 = p * p - 1 * p := by rw [pow_one, Nat.sub_mul]
    _ = p ^ 2 - p := by ring_nf

/-- In `TruncatedPoly p 5`, $|V_4| = p - 1$. -/
theorem card_minDegStratum_five_four {p : ℕ} [Fact p.Prime] :
    (minDegStratum p 5 4).card = p - 1 := by
  simpa using card_minDegStratum_odd (p := p) (b := 2) (i := 4) (by decide) (by decide)

/-- Every vertex `v ∈ V_1` in `TruncatedPoly p 5` has degree $p - 1$. -/
theorem degree_of_mem_minDegStratum_five_one {p : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p 5)} (hv : v ∈ minDegStratum p 5 1) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)).degree v = p - 1 := by
  simpa using degree_of_mem_minDegStratum_odd_of_le (b := 2) hv (by decide)

/-- Every vertex `v ∈ V_2` in `TruncatedPoly p 5` has degree $p^2 - 1$. -/
theorem degree_of_mem_minDegStratum_five_two {p : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p 5)} (hv : v ∈ minDegStratum p 5 2) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)).degree v = p ^ 2 - 1 :=
  degree_of_mem_minDegStratum_odd_of_le (b := 2) hv (by decide)

/-- Every vertex `v ∈ V_3` in `TruncatedPoly p 5` has degree $p^3 - 2$. -/
theorem degree_of_mem_minDegStratum_five_three {p : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p 5)} (hv : v ∈ minDegStratum p 5 3) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)).degree v = p ^ 3 - 2 :=
  degree_of_mem_minDegStratum_odd_of_add_one_le (b := 2) hv (by decide)

/-- Every vertex `v ∈ V_4` in `TruncatedPoly p 5` has degree $p^4 - 2$. -/
theorem degree_of_mem_minDegStratum_five_four {p : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p 5)} (hv : v ∈ minDegStratum p 5 4) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)).degree v = p ^ 4 - 2 :=
  degree_of_mem_minDegStratum_odd_of_add_one_le (b := 2) hv (by decide)

end TruncatedPoly

/-- For any prime `p`, the clique number of `zeroDivisorGraph (TruncatedPoly p 5)` is $p^2$. -/
theorem cliqueNum_zeroDivisorGraph_five {p : ℕ} [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)).cliqueNum = p ^ 2 :=
  cliqueNum_zeroDivisorGraph_odd (b := 2) (by decide)

/-- For any prime `p`, the independence number of `zeroDivisorGraph (TruncatedPoly p 5)` is
$p^4 - p^2$. -/
theorem indepNum_zeroDivisorGraph_five {p : ℕ} [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)).indepNum = p ^ 4 - p ^ 2 :=
  indepNum_zeroDivisorGraph_odd (b := 2) (by decide)

/-- For any prime `p`, the domination number of `zeroDivisorGraph (TruncatedPoly p 5)` is `1`. -/
theorem dominationNumber_zeroDivisorGraph_five {p : ℕ} [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)).dominationNumber = 1 :=
  dominationNumber_zeroDivisorGraph_odd (b := 2) (by decide)

/-- For any prime `p`, the diameter of `zeroDivisorGraph (TruncatedPoly p 5)` is `2`. -/
theorem diam_zeroDivisorGraph_five {p : ℕ} [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)).diam = 2 :=
  diam_zeroDivisorGraph_odd (b := 2) (by decide)

/-- For any prime `p`, the girth of `zeroDivisorGraph (TruncatedPoly p 5)` is `3`. -/
theorem girth_zeroDivisorGraph_five {p : ℕ} [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 5)).girth = 3 :=
  girth_zeroDivisorGraph_odd_eq_three (b := 2) (by decide) (by simp)

/-- The zero-divisor graph of $\mathbb{Z}_2[X] / \langle X^5 \rangle$ has `15` vertices. -/
theorem card_zeroDivisorGraph_two_five :
    Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly 2 5)) = 15 := by
  simpa using card_zeroDivisorGraph_five (p := 2)

namespace TruncatedPoly

/-- In $\mathbb{Z}_2[X] / \langle X^5 \rangle$, stratum `V_1` has `8` vertices. -/
theorem card_minDegStratum_two_five_one : (minDegStratum 2 5 1).card = 8 := by
  simpa using card_minDegStratum_five_one (p := 2)

/-- In $\mathbb{Z}_2[X] / \langle X^5 \rangle$, stratum `V_2` has `4` vertices. -/
theorem card_minDegStratum_two_five_two : (minDegStratum 2 5 2).card = 4 := by
  simpa using card_minDegStratum_five_two (p := 2)

/-- In $\mathbb{Z}_2[X] / \langle X^5 \rangle$, stratum `V_3` has `2` vertices. -/
theorem card_minDegStratum_two_five_three : (minDegStratum 2 5 3).card = 2 := by
  simpa using card_minDegStratum_five_three (p := 2)

/-- In $\mathbb{Z}_2[X] / \langle X^5 \rangle$, stratum `V_4` has `1` vertex. -/
theorem card_minDegStratum_two_five_four : (minDegStratum 2 5 4).card = 1 := by
  simpa using card_minDegStratum_five_four (p := 2)

/-- Every vertex `v ∈ V_1` in $\mathbb{Z}_2[X] / \langle X^5 \rangle$ has degree `1`. -/
theorem degree_of_mem_minDegStratum_two_five_one
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly 2 5)} (hv : v ∈ minDegStratum 2 5 1) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).degree v = 1 := by
  simpa using degree_of_mem_minDegStratum_five_one hv

/-- Every vertex `v ∈ V_2` in $\mathbb{Z}_2[X] / \langle X^5 \rangle$ has degree `3`. -/
theorem degree_of_mem_minDegStratum_two_five_two
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly 2 5)} (hv : v ∈ minDegStratum 2 5 2) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).degree v = 3 := by
  simpa using degree_of_mem_minDegStratum_five_two hv

/-- Every vertex `v ∈ V_3` in $\mathbb{Z}_2[X] / \langle X^5 \rangle$ has degree `6`. -/
theorem degree_of_mem_minDegStratum_two_five_three
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly 2 5)} (hv : v ∈ minDegStratum 2 5 3) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).degree v = 6 := by
  simpa using degree_of_mem_minDegStratum_five_three hv

/-- The universal vertex `v ∈ V_4` in $\mathbb{Z}_2[X] / \langle X^5 \rangle$ has degree `14`. -/
theorem degree_of_mem_minDegStratum_two_five_four
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly 2 5)} (hv : v ∈ minDegStratum 2 5 4) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).degree v = 14 := by
  simpa using degree_of_mem_minDegStratum_five_four hv

end TruncatedPoly

/-- The clique number of `zeroDivisorGraph (TruncatedPoly 2 5)` equals `4`. -/
theorem cliqueNum_zeroDivisorGraph_two_five :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).cliqueNum = 4 := by
  simpa using cliqueNum_zeroDivisorGraph_five (p := 2)

/-- The independence number of `zeroDivisorGraph (TruncatedPoly 2 5)` equals `12`. -/
theorem indepNum_zeroDivisorGraph_two_five :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).indepNum = 12 := by
  simpa using indepNum_zeroDivisorGraph_five (p := 2)

/-- The domination number of `zeroDivisorGraph (TruncatedPoly 2 5)` equals `1`. -/
theorem dominationNumber_zeroDivisorGraph_two_five :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).dominationNumber = 1 :=
  dominationNumber_zeroDivisorGraph_five (p := 2)

/-- The zero-divisor graph of $\mathbb{Z}_2[X] / \langle X^5 \rangle$ is connected. -/
theorem connected_zeroDivisorGraph_two_five :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).Connected :=
  connected_zeroDivisorGraph_odd (p := 2) (b := 2) (by decide)

/-- The diameter of `zeroDivisorGraph (TruncatedPoly 2 5)` equals `2`. -/
theorem diam_zeroDivisorGraph_two_five :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).diam = 2 :=
  diam_zeroDivisorGraph_five (p := 2)

/-- The extended girth of `zeroDivisorGraph (TruncatedPoly 2 5)` equals `3`. -/
theorem egirth_zeroDivisorGraph_two_five :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).egirth = 3 :=
  egirth_zeroDivisorGraph_odd_eq_three (p := 2) (b := 2) (by decide) (by simp)

/-- The girth of `zeroDivisorGraph (TruncatedPoly 2 5)` equals `3`. -/
theorem girth_zeroDivisorGraph_two_five :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 5)).girth = 3 :=
  girth_zeroDivisorGraph_five (p := 2)

end Papers.arxiv_2604_03101
