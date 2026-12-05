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
# Combinatorial Structure of Zero-Divisor Graphs of Even-Exponent Truncated Polynomial Rings

This module formalizes the structural theory of the zero-divisor graph $\Gamma(R)$ of the
even-exponent truncated polynomial ring $R = \mathbb{Z}_p[X] / \langle X^{2b} \rangle$
(`TruncatedPoly p (2 * b)`) for a prime $p$ and $b \ge 1$:

1. **Lower/upper partition, cliques, independent sets, neighborhoods, and degrees**:
   decomposition $V(\Gamma(R)) = L \cup U$ into the lower independent set
   $L = \bigcup_{k = 1}^{b - 1} V_k$ (`TruncatedPoly.evenLowerSet`) of size
   $p^{2b - 1} - p^b$ and the upper clique $U = \bigcup_{k = b}^{2b - 1} V_k$
   (`TruncatedPoly.evenUpperSet`) of maximum clique size $\omega(\Gamma(R)) = p^b - 1$,
   stratum neighborhood and degree formulas ($p^i - 1$ for $i < b$ and $p^i - 2$ for $i \ge b$),
   and the base-case complete-graph isomorphism $\Gamma(\mathbb{Z}_p[X]/\langle X^2 \rangle) \cong
   K_{p - 1}$.
2. **Sharp diameter and girth characterizations**: connectedness and diameter bound $\le 2$ for all
   $b \ge 1$, exact diameter $2$ if and only if $b \ge 2$ (with boundary values $0$ at
   $(p, b) = (2, 1)$ and $1$ at $b = 1, p \ge 3$), and exact girth and extended girth $3$ if and
   only if $b \ge 2$ or $p \ge 5$ (with acyclicity witnesses at $(p, b) = (2, 1)$ and $(3, 1)$).
3. **Worked $b = 3$ and $(p, b) = (2, 3)$ benchmarks**: explicit vertex count, stratum sizes
   $(16, 8, 4, 2, 1)$, vertex degrees $(1, 3, 6, 14, 30)$, upper $K_7$ clique, lower $24$-vertex
   independent set, clique number $7$, diameter $2$, and girth $3$ for
   $\mathbb{Z}_2[X] / \langle X^6 \rangle$.

## Main declarations

* **Lower/upper partition, neighborhoods, degrees, and clique number**:
  `TruncatedPoly.evenLowerSet`, `TruncatedPoly.evenLowerSet_def`,
  `TruncatedPoly.mem_evenLowerSet_iff`, `TruncatedPoly.evenUpperSet`,
  `TruncatedPoly.evenUpperSet_def`, `TruncatedPoly.mem_evenUpperSet_iff`,
  `card_zeroDivisorGraph_even`, `TruncatedPoly.disjoint_evenLowerSet_evenUpperSet`,
  `TruncatedPoly.evenLowerSet_union_evenUpperSet`,
  `TruncatedPoly.card_minDegStratum_even`, `TruncatedPoly.isClique_evenUpperSet`,
  `TruncatedPoly.card_evenUpperSet`, `cliqueNum_zeroDivisorGraph_even`,
  `TruncatedPoly.isIndepSet_evenLowerSet`, `TruncatedPoly.card_evenLowerSet`,
  `TruncatedPoly.neighborFinset_even_of_lt`, `TruncatedPoly.neighborFinset_even_of_le`,
  `TruncatedPoly.adj_other_mem_minDegStratum_even_of_le`,
  `TruncatedPoly.degree_even_of_lt`, `TruncatedPoly.degree_even_of_le`,
  `zeroDivisorGraphEvenOneIsoTop`.
* **Connectedness, sharp diameter dichotomy, and sharp girth dichotomy**:
  `connected_zeroDivisorGraph_even`, `diam_zeroDivisorGraph_even_le_two`,
  `diam_zeroDivisorGraph_even_of_two_le`, `diam_zeroDivisorGraph_two_two`,
  `diam_zeroDivisorGraph_even_one_of_three_le`,
  `diam_zeroDivisorGraph_even_eq_two_iff`, `egirth_zeroDivisorGraph_even_eq_three`,
  `girth_zeroDivisorGraph_even_eq_three`, `isAcyclic_zeroDivisorGraph_two_two`,
  `isAcyclic_zeroDivisorGraph_three_two`, `egirth_zeroDivisorGraph_even_eq_three_iff`,
  `girth_zeroDivisorGraph_even_eq_three_iff`.
* **Worked benchmarks ($b = 3$ and $p = 2, b = 3$)**:
  `card_zeroDivisorGraph_even_three`, `card_zeroDivisorGraph_two_six`,
  `card_minDegStratum_two_six`, `degree_mem_minDegStratum_two_six_one`,
  `degree_mem_minDegStratum_two_six_two`, `degree_mem_minDegStratum_two_six_three`,
  `degree_mem_minDegStratum_two_six_four`, `degree_mem_minDegStratum_two_six_five`,
  `card_evenUpperSet_two_three`, `isNClique_evenUpperSet_two_three`,
  `card_evenLowerSet_two_three`, `isNIndepSet_evenLowerSet_two_three`,
  `cliqueNum_zeroDivisorGraph_two_six`, `diam_zeroDivisorGraph_two_six`,
  `girth_zeroDivisorGraph_two_six`.

## Source correspondence

`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`):
* `\label{even case}` (items 1--4 and proof, including $\omega(\Gamma(R)) = p^b - 1$ and
  $\Gamma(\mathbb{Z}_p[x]/\langle x^2 \rangle) \cong K_{p - 1}$): Sections 1 and 2 below.
* Worked $b = 3$ family and $p = 2, b = 3$ example: Section 3 below.

## Formalization Notes

* In `\label{even case}` (item 4), the theorem statement asserts diameter $2$ and girth $3$ for all
  $b \in \mathbb{N}$ ($b \ge 1$) and all primes $p$, whereas the proof in the paper explicitly notes
  that when $b = 1$ ($R = \mathbb{Z}_p[x]/\langle x^2 \rangle$, $\Gamma(R) \cong K_{p - 1}$), the
  diameter is $0$ for $p = 2$ and $1$ for $p \ge 3$ (so diameter $2$ holds if and only if
  $b \ge 2$), and $\Gamma(R)$ is acyclic for $p \in \{2, 3\}$ (so girth $3$ holds if and only if
  $b \ge 2$ or $p \ge 5$). Both sharp `↔` characterizations and the boundary counterexamples at
  $(p, b) = (2, 1)$ and $(3, 1)$ are formalized in Section 2.
-/

public section

namespace Papers.arxiv_2604_03101

namespace TruncatedPoly

/-! ### 1. Lower/Upper Strata Partition, Cliques, Independent Sets, and Degrees -/

/-- The lower vertex subset $L = \bigcup_{k = 1}^{b - 1} V_k$ of nonzero zero divisors of minimal
degree strictly less than $b$ in `TruncatedPoly p (2 * b)`. -/
noncomputable def evenLowerSet (p b : ℕ) [Fact p.Prime] :
    Finset (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))) :=
  (Finset.Icc 1 (b - 1)).biUnion (minDegStratum p (2 * b))

/-- Definitional unfolding of `TruncatedPoly.evenLowerSet`. -/
theorem evenLowerSet_def (p b : ℕ) [Fact p.Prime] :
    evenLowerSet p b = (Finset.Icc 1 (b - 1)).biUnion (minDegStratum p (2 * b)) := by rfl

/-- Membership characterization for `TruncatedPoly.evenLowerSet`: `x ∈ evenLowerSet p b` if
and only if `minDeg x < b`. -/
@[simp, grind =]
theorem mem_evenLowerSet_iff {p b : ℕ} [Fact p.Prime]
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))} :
    x ∈ evenLowerSet p b ↔ minDeg x < b := by
  rw [evenLowerSet_def, Finset.mem_biUnion]
  have hx1 : 1 ≤ minDeg x := one_le_minDeg x
  refine ⟨fun ⟨k, hk, hxk⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [Finset.mem_Icc] at hk
    have hkeq : minDeg x = k := mem_minDegStratum_iff.mp hxk
    omega
  · exact ⟨minDeg x, Finset.mem_Icc.mpr ⟨hx1, by omega⟩, mem_minDegStratum_iff.mpr rfl⟩

/-- The upper vertex subset $U = C = \bigcup_{k = b}^{2b - 1} V_k$ of nonzero zero divisors of
minimal degree at least $b$ in `TruncatedPoly p (2 * b)`. -/
noncomputable def evenUpperSet (p b : ℕ) [Fact p.Prime] :
    Finset (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))) :=
  (Finset.Icc b (2 * b - 1)).biUnion (minDegStratum p (2 * b))

/-- Definitional unfolding of `TruncatedPoly.evenUpperSet`. -/
theorem evenUpperSet_def (p b : ℕ) [Fact p.Prime] :
    evenUpperSet p b = (Finset.Icc b (2 * b - 1)).biUnion (minDegStratum p (2 * b)) := by rfl

/-- Membership characterization for `TruncatedPoly.evenUpperSet`: `x ∈ evenUpperSet p b` if
and only if `b ≤ minDeg x`. -/
@[simp, grind =]
theorem mem_evenUpperSet_iff {p b : ℕ} [Fact p.Prime]
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))} :
    x ∈ evenUpperSet p b ↔ b ≤ minDeg x := by
  rw [evenUpperSet_def, Finset.mem_biUnion]
  have hxlt : minDeg x < 2 * b := minDeg_lt x
  refine ⟨fun ⟨k, hk, hxk⟩ ↦ ?_, fun hle ↦ ?_⟩
  · rw [Finset.mem_Icc] at hk
    have hkeq : minDeg x = k := mem_minDegStratum_iff.mp hxk
    omega
  · exact ⟨minDeg x, Finset.mem_Icc.mpr ⟨hle, by omega⟩, mem_minDegStratum_iff.mpr rfl⟩

/-- The subsets `evenLowerSet p b` and `evenUpperSet p b` are disjoint. -/
theorem disjoint_evenLowerSet_evenUpperSet (p b : ℕ) [Fact p.Prime] :
    Disjoint (evenLowerSet p b) (evenUpperSet p b) :=
  Finset.disjoint_left.mpr fun _ hxL hxU ↦
    not_lt_of_ge (mem_evenUpperSet_iff.mp hxU) (mem_evenLowerSet_iff.mp hxL)

/-- For `1 ≤ b`, `evenLowerSet p b` and `evenUpperSet p b` cover the entire vertex set of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))`. -/
theorem evenLowerSet_union_evenUpperSet {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    evenLowerSet p b ∪ evenUpperSet p b = Finset.univ := by
  rw [← biUnion_minDegStratum_eq_univ (p := p) (hb.trans (Nat.le_mul_of_pos_left b zero_lt_two))]
  ext x
  simp only [Finset.mem_union, mem_evenLowerSet_iff, mem_evenUpperSet_iff, Finset.mem_biUnion,
    Finset.mem_Icc, mem_minDegStratum_iff]
  have hx1 : 1 ≤ minDeg x := one_le_minDeg x
  have hxlt : minDeg x < 2 * b := minDeg_lt x
  exact ⟨fun _ ↦ ⟨minDeg x, ⟨hx1, by omega⟩, rfl⟩, fun _ ↦ lt_or_ge (minDeg x) b⟩

/-- Stratum cardinality formula for `TruncatedPoly p (2 * b)` (`1 ≤ b`, `1 ≤ i ≤ 2 * b - 1`):
$|V_i| = (p - 1) p^{2b - 1 - i}$. -/
theorem card_minDegStratum_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * b - 1) :
    (minDegStratum p (2 * b) i).card = (p - 1) * p ^ (2 * b - 1 - i) := by
  have hc1 : 1 ≤ 2 * b := hb.trans (Nat.le_mul_of_pos_left b zero_lt_two)
  exact card_minDegStratum hi1 ((Nat.lt_add_one_iff.mpr hi2).trans_eq (Nat.sub_add_cancel hc1))

/-- In `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))`, `evenUpperSet p b` induces a
clique. -/
theorem isClique_evenUpperSet (p b : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).IsClique
      (evenUpperSet p b : Set (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b)))) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_evenUpperSet_iff] at hx hy
  rw [zeroDivisorGraph_adj_iff_minDeg]
  exact ⟨hxy, by omega⟩

/-- For `1 ≤ b`, the upper clique `evenUpperSet p b` has cardinality $p^b - 1$. -/
theorem card_evenUpperSet {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (evenUpperSet p b).card = p ^ b - 1 := by
  rw [evenUpperSet_def, Finset.card_biUnion (fun _ _ _ _ hij ↦ disjoint_minDegStratum_of_ne hij),
    sum_card_minDegStratum_Icc (Nat.mul_le_mul_left 2 hb) hb (by omega),
    show 2 * b - b = b by omega]

/-- In `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))`, `evenLowerSet p b` is an
independent set. -/
theorem isIndepSet_evenLowerSet (p b : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).IsIndepSet
      (evenLowerSet p b : Set (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b)))) := by
  intro x hx y hy _ hadj
  rw [Finset.mem_coe, mem_evenLowerSet_iff] at hx hy
  rw [zeroDivisorGraph_adj_iff_minDeg] at hadj
  omega

/-- For `1 ≤ b`, the lower independent set `evenLowerSet p b` has cardinality
$p^{2b - 1} - p^b$. -/
theorem card_evenLowerSet {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (evenLowerSet p b).card = p ^ (2 * b - 1) - p ^ b := by
  have htot : (evenLowerSet p b ∪ evenUpperSet p b).card = p ^ (2 * b - 1) - 1 := by
    rw [evenLowerSet_union_evenUpperSet hb, Finset.card_univ,
      card_nonZeroZeroDivisors_truncatedPoly (hb.trans (Nat.le_mul_of_pos_left b zero_lt_two))]
  rw [Finset.card_union_of_disjoint (disjoint_evenLowerSet_evenUpperSet p b),
    card_evenUpperSet hb] at htot
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h1_pb : 1 ≤ p ^ b := Nat.one_le_pow b p hp_pos
  have hpb_le : p ^ b ≤ p ^ (2 * b - 1) := Nat.pow_le_pow_right hp_pos (by omega)
  omega

/-- For `v ∈ minDegStratum p (2 * b) i` with `i < b`, the open neighborhood of `v` is the union of
strata `minDegStratum p (2 * b) j` for `2 * b - i ≤ j ≤ 2 * b - 1` (not containing `v`). -/
theorem neighborFinset_even_of_lt {p b i : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))}
    (hv : v ∈ minDegStratum p (2 * b) i) (hib : i < b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).neighborFinset v =
      (Finset.Icc (2 * b - i) (2 * b - 1)).biUnion (minDegStratum p (2 * b)) := by
  rw [neighborFinset_eq_of_mem_minDegStratum hv]
  refine Finset.erase_eq_of_notMem fun hmem ↦ ?_
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨j, hj, hvj⟩ := hmem
  rw [Finset.mem_Icc] at hj
  have hvi : minDeg v = i := mem_minDegStratum_iff.mp hv
  have hvj' : minDeg v = j := mem_minDegStratum_iff.mp hvj
  omega

/-- For `v ∈ minDegStratum p (2 * b) i` with `b ≤ i`, the open neighborhood of `v` consists of all
other vertices `(minDegStratum p (2 * b) i).erase v` in $V_i$ together with all strata $V_j$ for
$2b - i \le j \le 2b - 1$ with $j \neq i$. -/
theorem neighborFinset_even_of_le {p b i : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))}
    (hv : v ∈ minDegStratum p (2 * b) i) (hbi : b ≤ i) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).neighborFinset v =
      (minDegStratum p (2 * b) i).erase v ∪
        ((Finset.Icc (2 * b - i) (2 * b - 1)).erase i).biUnion (minDegStratum p (2 * b)) := by
  have hvi : minDeg v = i := mem_minDegStratum_iff.mp hv
  have hilt : i < 2 * b := hvi ▸ minDeg_lt v
  rw [neighborFinset_eq_of_mem_minDegStratum hv]
  ext w
  simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_union,
    mem_minDegStratum_iff]
  have hwlt : minDeg w < 2 * b := minDeg_lt w
  refine ⟨fun ⟨hwv, j, ⟨hjl, hjr⟩, hwj⟩ ↦ ?_, ?_⟩
  · by_cases hji : j = i
    · exact Or.inl ⟨hwv, hwj.trans hji⟩
    · exact Or.inr ⟨j, ⟨hji, hjl, hjr⟩, hwj⟩
  · rintro (⟨hwv, hwi⟩ | ⟨j, ⟨_, hjl, hjr⟩, hwj⟩)
    · exact ⟨hwv, i, ⟨by omega, by omega⟩, hwi⟩
    · exact ⟨fun hweq ↦ by subst hweq; omega, j, ⟨hjl, hjr⟩, hwj⟩

/-- For `b ≤ i`, every vertex `v ∈ minDegStratum p (2 * b) i` is adjacent to every other vertex `w`
in the same stratum `minDegStratum p (2 * b) i`. -/
theorem adj_other_mem_minDegStratum_even_of_le {p b i : ℕ} [Fact p.Prime]
    {v w : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))}
    (hv : v ∈ minDegStratum p (2 * b) i) (hw : w ∈ minDegStratum p (2 * b) i)
    (hbi : b ≤ i) (hvw : v ≠ w) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).Adj v w :=
  isClique_minDegStratum_of_le_two_mul (Nat.mul_le_mul_left 2 hbi) hv hw hvw

/-- For `v ∈ minDegStratum p (2 * b) i` with `i < b`, the degree of `v` is $p^i - 1$. -/
theorem degree_even_of_lt {p b i : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))}
    (hv : v ∈ minDegStratum p (2 * b) i) (hib : i < b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).degree v = p ^ i - 1 := by
  rw [degree_of_mem_minDegStratum hv, ite_eq_left_iff]
  exact fun h ↦ absurd (Nat.mul_lt_mul_of_pos_left hib zero_lt_two) h

/-- For `v ∈ minDegStratum p (2 * b) i` with `b ≤ i`, the degree of `v` is $p^i - 2$. -/
theorem degree_even_of_le {p b i : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))}
    (hv : v ∈ minDegStratum p (2 * b) i) (hbi : b ≤ i) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).degree v = p ^ i - 2 := by
  rw [degree_of_mem_minDegStratum hv, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_lt_of_ge (Nat.mul_le_mul_left 2 hbi))

end TruncatedPoly

/-- Order of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` (`1 ≤ b`, `p` prime):
$|V(\Gamma(R))| = p^{2b - 1} - 1$. -/
theorem card_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly p (2 * b))) =
      p ^ (2 * b - 1) - 1 :=
  card_nonZeroZeroDivisors_truncatedPoly (hb.trans (Nat.le_mul_of_pos_left b zero_lt_two))

/-- For `1 ≤ b` and `p` prime, the clique number of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` equals $p^b - 1$. -/
theorem cliqueNum_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).cliqueNum = p ^ b - 1 := by
  set G := SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))
  have hC_card := TruncatedPoly.card_evenUpperSet (p := p) hb
  have hC_le : (TruncatedPoly.evenUpperSet p b).card ≤ G.cliqueNum :=
    (TruncatedPoly.isClique_evenUpperSet p b).card_le_cliqueNum
  refine le_antisymm ?_ (hC_card ▸ hC_le)
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  rw [← hK.card_eq]
  by_cases hKne : K.Nonempty
  · let imgs := K.image TruncatedPoly.minDeg
    let i₀ := imgs.min' (hKne.image _)
    obtain ⟨u, huK, hui₀⟩ := Finset.mem_image.mp (Finset.min'_mem imgs (hKne.image _))
    have hi₀1 : 1 ≤ i₀ := (TruncatedPoly.one_le_minDeg u).trans_eq hui₀
    by_cases hi₀b : b ≤ i₀
    · have hK_sub : K ⊆ TruncatedPoly.evenUpperSet p b := fun w hwK ↦ by
        rw [TruncatedPoly.mem_evenUpperSet_iff]
        exact hi₀b.trans (Finset.min'_le imgs _ (Finset.mem_image_of_mem _ hwK))
      exact (Finset.card_le_card hK_sub).trans_eq hC_card
    · let U := (Finset.Icc (2 * b - i₀) (2 * b - 1)).biUnion
        (TruncatedPoly.minDegStratum p (2 * b))
      have hU_card : U.card = p ^ i₀ - 1 := by
        rw [Finset.card_biUnion (fun _ _ _ _ hij ↦
            TruncatedPoly.disjoint_minDegStratum_of_ne hij),
          TruncatedPoly.sum_card_minDegStratum_Icc (Nat.mul_le_mul_left 2 hb) (by omega) (by omega),
          show 2 * b - (2 * b - i₀) = i₀ by omega]
      have hK_sub : K ⊆ insert u U := fun w hwK ↦ by
        by_cases hwu : w = u
        · simp [hwu]
        · have hadj := hK.isClique huK hwK (Ne.symm hwu)
          rw [TruncatedPoly.zeroDivisorGraph_adj_iff_minDeg, hui₀] at hadj
          have hw_lt := TruncatedPoly.minDeg_lt w
          simp only [Finset.mem_insert, U, Finset.mem_biUnion, Finset.mem_Icc,
            TruncatedPoly.mem_minDegStratum_iff]
          exact Or.inr ⟨TruncatedPoly.minDeg w, ⟨by omega, by omega⟩, rfl⟩
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have h1_i₀ : 1 ≤ p ^ i₀ := Nat.one_le_pow i₀ p (by omega)
      have hpow_le : p ^ i₀ ≤ p ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h1_b1 : 1 ≤ p ^ (b - 1) := Nat.one_le_pow (b - 1) p (by omega)
      have hmul_b : 2 * p ^ (b - 1) ≤ p ^ b := by
        calc 2 * p ^ (b - 1) ≤ p * p ^ (b - 1) := Nat.mul_le_mul_right _ hp2
          _ = p ^ b := by rw [← pow_succ', show b - 1 + 1 = b by omega]
      calc K.card ≤ (insert u U).card := Finset.card_le_card hK_sub
        _ ≤ U.card + 1 := Finset.card_insert_le u U
        _ = p ^ i₀ := by rw [hU_card]; omega
        _ ≤ p ^ b - 1 := by omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hKne]

/-- Base-case graph isomorphism $\Gamma(\mathbb{Z}_p[X]/\langle X^2 \rangle) \simeq_g K_{p - 1}$
for a prime `p` (`b = 1`). -/
noncomputable def zeroDivisorGraphEvenOneIsoTop (p : ℕ) [Fact p.Prime] :
    SimpleGraph.zeroDivisorGraph (TruncatedPoly p 2) ≃g (⊤ : SimpleGraph (Fin (p - 1))) :=
  let e : Ring.nonZeroZeroDivisors (TruncatedPoly p 2) ≃ Fin (p - 1) :=
    (TruncatedPoly.stratumSigmaEquiv p 2 (le_refl 2)).trans
      { toFun := fun u ↦ Fin.cast (by simp) u.2
        invFun := fun j ↦ ⟨0, Fin.cast (by simp) j⟩
        left_inv := fun ⟨i, k⟩ ↦ by fin_cases i; ext <;> rfl
        right_inv := fun j ↦ by ext; rfl }
  { e with
    map_rel_iff' := fun {x y} ↦ by
      rw [SimpleGraph.top_adj, e.injective.ne_iff, TruncatedPoly.zeroDivisorGraph_adj_iff_minDeg]
      have hx := TruncatedPoly.one_le_minDeg x
      have hy := TruncatedPoly.one_le_minDeg y
      exact ⟨fun hne ↦ ⟨hne, by omega⟩, fun h ↦ h.1⟩ }

/-! ### 2. Connectedness and Sharp Repaired Diameter and Girth Dichotomies -/

/-- For `1 ≤ b` and `p` prime, `SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` is
connected. -/
theorem connected_zeroDivisorGraph_even {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).Connected :=
  zeroDivisorGraph_truncatedPoly_connected (Nat.mul_le_mul_left 2 hb)

/-- For `1 ≤ b` and `p` prime, the diameter of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` is at most `2`. -/
theorem diam_zeroDivisorGraph_even_le_two {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).diam ≤ 2 :=
  zeroDivisorGraph_truncatedPoly_diam_le_two (Nat.mul_le_mul_left 2 hb)

/-- For `2 ≤ b` and `p` prime, the diameter of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` equals `2`. -/
theorem diam_zeroDivisorGraph_even_of_two_le {p b : ℕ} [Fact p.Prime] (hb : 2 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).diam = 2 :=
  zeroDivisorGraph_truncatedPoly_diam_eq_two
    (le_trans (by decide : 3 ≤ 2 * 2) (Nat.mul_le_mul_left 2 hb))

/-- Boundary witness (`p = 2, b = 1`): `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)` is
the single-vertex graph $K_1$ and has diameter `0`. -/
theorem diam_zeroDivisorGraph_two_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)).diam = 0 := by
  have hsub : Subsingleton (Ring.nonZeroZeroDivisors (TruncatedPoly 2 2)) := by
    rw [← Fintype.card_le_one_iff_subsingleton,
      card_zeroDivisorGraph_even (p := 2) (b := 1) (le_refl 1)]
    decide
  exact SimpleGraph.diam_eq_zero.mpr (Or.inr hsub)

/-- Boundary witness (`b = 1, 3 ≤ p`): `SimpleGraph.zeroDivisorGraph (TruncatedPoly p 2)` is
isomorphic to $K_{p - 1}$ on $p - 1 \ge 2$ vertices and has diameter `1`. -/
theorem diam_zeroDivisorGraph_even_one_of_three_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p 2)).diam = 1 := by
  have hnt : Nontrivial (Ring.nonZeroZeroDivisors (TruncatedPoly p 2)) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, card_zeroDivisorGraph_even (b := 1) (le_refl 1)]
    simp only [Nat.reduceMul, Nat.reduceSub, pow_one]
    omega
  have htop : SimpleGraph.zeroDivisorGraph (TruncatedPoly p 2) = ⊤ := by
    ext x y
    rw [TruncatedPoly.zeroDivisorGraph_adj_iff_minDeg, SimpleGraph.top_adj]
    have hx := TruncatedPoly.one_le_minDeg x
    have hy := TruncatedPoly.one_le_minDeg y
    exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, by omega⟩⟩
  exact SimpleGraph.diam_eq_one.mpr htop

/-- Sharp diameter dichotomy (`1 ≤ b`, `p` prime): the diameter of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` equals `2` if and only if `2 ≤ b`. -/
theorem diam_zeroDivisorGraph_even_eq_two_iff {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).diam = 2 ↔ 2 ≤ b := by
  refine ⟨fun hdiam ↦ ?_, diam_zeroDivisorGraph_even_of_two_le⟩
  rcases eq_or_lt_of_le hb with rfl | hb2
  · exfalso
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rcases eq_or_lt_of_le hp2 with rfl | hp3
    · rw [show 2 * 1 = 2 from rfl, diam_zeroDivisorGraph_two_two] at hdiam
      exact absurd hdiam (by decide)
    · rw [show 2 * 1 = 2 from rfl, diam_zeroDivisorGraph_even_one_of_three_le hp3] at hdiam
      exact absurd hdiam (by decide)
  · exact hb2

private lemma egirth_eq_three_of_three_le_cliqueNum {V : Type*} {G : SimpleGraph V}
    (h3 : 3 ≤ G.cliqueNum) : G.egirth = 3 := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨t, hts, ht_card⟩ := Finset.exists_subset_card_eq (hs.card_eq.symm ▸ h3)
  have ht3 : G.IsNClique 3 t := ⟨hs.isClique.subset hts, ht_card⟩
  obtain ⟨_, w, hcyc, hlen⟩ := G.is3Clique_iff_exists_cycle_length_three.mp ⟨t, ht3⟩
  refine le_antisymm ?_ SimpleGraph.three_le_egirth
  calc G.egirth ≤ w.length := hcyc.egirth_le_length
    _ = 3 := by rw [hlen]; rfl

private lemma isAcyclic_of_card_lt_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V < 3) : G.IsAcyclic := by
  intro _ w hw
  have h1 := hw.support_nodup.length_le_card
  rw [List.length_tail, w.length_support, Nat.add_sub_cancel] at h1
  have h3 := hw.three_le_length
  omega

/-- For `1 ≤ b` and `p` prime, if `2 ≤ b` or `5 ≤ p`, the extended girth of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` equals `3`. -/
theorem egirth_zeroDivisorGraph_even_eq_three {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    (h : 2 ≤ b ∨ 5 ≤ p) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).egirth = 3 := by
  refine egirth_eq_three_of_three_le_cliqueNum ?_
  rw [cliqueNum_zeroDivisorGraph_even hb]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases h with hb2 | hp5
  · have hpow : 4 ≤ p ^ b :=
      (by norm_num : 4 ≤ 2 ^ 2).trans
        ((Nat.pow_le_pow_left hp2 2).trans (Nat.pow_le_pow_right (by omega) hb2))
    omega
  · have hpow : 5 ≤ p ^ b :=
      (pow_one 5).symm.le.trans
        ((Nat.pow_le_pow_left hp5 1).trans (Nat.pow_le_pow_right (by omega) hb))
    omega

/-- For `1 ≤ b` and `p` prime, if `2 ≤ b` or `5 ≤ p`, the girth of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))` equals `3`. -/
theorem girth_zeroDivisorGraph_even_eq_three {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    (h : 2 ≤ b ∨ 5 ≤ p) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).girth = 3 := by
  rw [SimpleGraph.girth, egirth_zeroDivisorGraph_even_eq_three hb h]
  rfl

/-- Boundary witness (`p = 2, b = 1`): `SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)` is
acyclic ($K_1$). -/
theorem isAcyclic_zeroDivisorGraph_two_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 2)).IsAcyclic := by
  refine isAcyclic_of_card_lt_three ?_
  rw [card_zeroDivisorGraph_even (p := 2) (b := 1) (le_refl 1)]
  decide

/-- Boundary witness (`p = 3, b = 1`): `SimpleGraph.zeroDivisorGraph (TruncatedPoly 3 2)` is
acyclic ($K_2$). -/
theorem isAcyclic_zeroDivisorGraph_three_two :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 3 2)).IsAcyclic := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine isAcyclic_of_card_lt_three ?_
  rw [card_zeroDivisorGraph_even (p := 3) (b := 1) (le_refl 1)]
  decide

private lemma isAcyclic_even_of_not_two_le_or_five_le {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    (hnot : ¬ (2 ≤ b ∨ 5 ≤ p)) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).IsAcyclic := by
  have hb1 : b = 1 := by omega
  subst hb1
  have hp_ne_four : p ≠ 4 := fun hp4 ↦ absurd (hp4 ▸ (Fact.out : p.Prime)) (by decide)
  refine isAcyclic_of_card_lt_three ?_
  rw [card_zeroDivisorGraph_even (le_refl 1)]
  simp only [Nat.reduceMul, Nat.reduceSub, pow_one]
  omega

/-- Sharp extended-girth dichotomy (`1 ≤ b`, `p` prime): `egirth` equals `3` if and only if
`2 ≤ b ∨ 5 ≤ p`. -/
theorem egirth_zeroDivisorGraph_even_eq_three_iff {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).egirth = 3 ↔
      2 ≤ b ∨ 5 ≤ p := by
  refine ⟨fun heg ↦ ?_, egirth_zeroDivisorGraph_even_eq_three hb⟩
  by_contra hnot
  have htop := (isAcyclic_even_of_not_two_le_or_five_le hb hnot).egirth_eq_top
  rw [heg] at htop
  exact absurd htop (by decide)

/-- Sharp girth dichotomy (`1 ≤ b`, `p` prime): `girth` equals `3` if and only if
`2 ≤ b ∨ 5 ≤ p`. -/
theorem girth_zeroDivisorGraph_even_eq_three_iff {p b : ℕ} [Fact p.Prime] (hb : 1 ≤ b) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p (2 * b))).girth = 3 ↔
      2 ≤ b ∨ 5 ≤ p := by
  refine ⟨fun hg ↦ ?_, girth_zeroDivisorGraph_even_eq_three hb⟩
  by_contra hnot
  have h0 := (isAcyclic_even_of_not_two_le_or_five_le hb hnot).girth_eq_zero
  omega

/-! ### 3. Worked Benchmarks ($b = 3$ and $p = 2, b = 3$) -/

/-- For any prime `p` and `b = 3`, `SimpleGraph.zeroDivisorGraph (TruncatedPoly p 6)` has
$p^5 - 1$ vertices. -/
theorem card_zeroDivisorGraph_even_three (p : ℕ) [Fact p.Prime] :
    Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly p 6)) = p ^ 5 - 1 :=
  card_zeroDivisorGraph_even (p := p) (b := 3) (by decide)

/-- Concrete benchmark (`p = 2, b = 3`): the zero-divisor graph of
$\mathbb{Z}_2[X] / \langle X^6 \rangle$ has `31` vertices. -/
theorem card_zeroDivisorGraph_two_six :
    Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly 2 6)) = 31 := by
  rw [card_zeroDivisorGraph_even_three 2]; rfl

/-- Concrete benchmark (`p = 2, b = 3`): minimal-degree strata cardinalities `(16, 8, 4, 2, 1)` for
`i = 1, 2, 3, 4, 5` in `TruncatedPoly 2 6`. -/
theorem card_minDegStratum_two_six :
    ((TruncatedPoly.minDegStratum 2 6 1).card,
     (TruncatedPoly.minDegStratum 2 6 2).card,
     (TruncatedPoly.minDegStratum 2 6 3).card,
     (TruncatedPoly.minDegStratum 2 6 4).card,
     (TruncatedPoly.minDegStratum 2 6 5).card) = (16, 8, 4, 2, 1) := by
  rw [TruncatedPoly.card_minDegStratum (by decide) (by decide),
    TruncatedPoly.card_minDegStratum (by decide) (by decide),
    TruncatedPoly.card_minDegStratum (by decide) (by decide),
    TruncatedPoly.card_minDegStratum (by decide) (by decide),
    TruncatedPoly.card_minDegStratum (by decide) (by decide)]
  rfl

/-- Every vertex in $V_1$ of `TruncatedPoly 2 6` is a pendant vertex of degree `1`. -/
theorem degree_mem_minDegStratum_two_six_one
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly 2 6)}
    (hv : v ∈ TruncatedPoly.minDegStratum 2 6 1) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).degree v = 1 := by
  rw [TruncatedPoly.degree_even_of_lt (b := 3) hv (by decide)]; rfl

/-- Every vertex in $V_2$ of `TruncatedPoly 2 6` has degree `3`. -/
theorem degree_mem_minDegStratum_two_six_two
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly 2 6)}
    (hv : v ∈ TruncatedPoly.minDegStratum 2 6 2) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).degree v = 3 := by
  rw [TruncatedPoly.degree_even_of_lt (b := 3) hv (by decide)]; rfl

/-- Every vertex in $V_3$ of `TruncatedPoly 2 6` has degree `6`. -/
theorem degree_mem_minDegStratum_two_six_three
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly 2 6)}
    (hv : v ∈ TruncatedPoly.minDegStratum 2 6 3) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).degree v = 6 := by
  rw [TruncatedPoly.degree_even_of_le (b := 3) hv (by decide)]; rfl

/-- Every vertex in $V_4$ of `TruncatedPoly 2 6` has degree `14`. -/
theorem degree_mem_minDegStratum_two_six_four
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly 2 6)}
    (hv : v ∈ TruncatedPoly.minDegStratum 2 6 4) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).degree v = 14 := by
  rw [TruncatedPoly.degree_even_of_le (b := 3) hv (by decide)]; rfl

/-- The unique universal vertex in $V_5$ of `TruncatedPoly 2 6` has degree `30`. -/
theorem degree_mem_minDegStratum_two_six_five
    {v : Ring.nonZeroZeroDivisors (TruncatedPoly 2 6)}
    (hv : v ∈ TruncatedPoly.minDegStratum 2 6 5) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).degree v = 30 := by
  rw [TruncatedPoly.degree_even_of_le (b := 3) hv (by decide)]; rfl

/-- In `TruncatedPoly 2 6`, the upper vertex set $V_3 \cup V_4 \cup V_5$ has cardinality `7`.
-/
theorem card_evenUpperSet_two_three : (TruncatedPoly.evenUpperSet 2 3).card = 7 := by
  rw [TruncatedPoly.card_evenUpperSet (by decide)]; rfl

/-- In `TruncatedPoly 2 6`, `evenUpperSet 2 3` forms a `7`-clique ($K_7$). -/
theorem isNClique_evenUpperSet_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).IsNClique 7
      (TruncatedPoly.evenUpperSet 2 3) :=
  ⟨TruncatedPoly.isClique_evenUpperSet 2 3, card_evenUpperSet_two_three⟩

/-- In `TruncatedPoly 2 6`, the lower vertex set $V_1 \cup V_2$ has cardinality `24`. -/
theorem card_evenLowerSet_two_three : (TruncatedPoly.evenLowerSet 2 3).card = 24 := by
  rw [TruncatedPoly.card_evenLowerSet (by decide)]; rfl

/-- In `TruncatedPoly 2 6`, `evenLowerSet 2 3` forms a `24`-vertex independent set. -/
theorem isNIndepSet_evenLowerSet_two_three :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).IsNIndepSet 24
      (TruncatedPoly.evenLowerSet 2 3) :=
  ⟨TruncatedPoly.isIndepSet_evenLowerSet 2 3, card_evenLowerSet_two_three⟩

/-- Concrete benchmark (`p = 2, b = 3`): `cliqueNum` of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)` equals `7`. -/
theorem cliqueNum_zeroDivisorGraph_two_six :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).cliqueNum = 7 := by
  rw [cliqueNum_zeroDivisorGraph_even (p := 2) (b := 3) (by decide)]; rfl

/-- Concrete benchmark (`p = 2, b = 3`): diameter of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)` equals `2`. -/
theorem diam_zeroDivisorGraph_two_six :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).diam = 2 :=
  diam_zeroDivisorGraph_even_of_two_le (p := 2) (b := 3) (by decide)

/-- Concrete benchmark (`p = 2, b = 3`): girth of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)` equals `3`. -/
theorem girth_zeroDivisorGraph_two_six :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly 2 6)).girth = 3 :=
  girth_zeroDivisorGraph_even_eq_three (p := 2) (b := 3) (by decide) (Or.inl (by decide))

end Papers.arxiv_2604_03101
