module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Daniel Tamayo-Castro, Aldo
   Ramirez-Arellano, Juan Bory-Reyes, "Exploring topological features of a complex network of
   prime factors and composite numbers", arXiv:2610.33873 (v1),
   https://arxiv.org/abs/2610.33873v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2610_33873.Network

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Linarith

/-!
# Complex Network of Prime Factors and Composite Numbers: Boundary Nodes and Reduced Sub-Network

This module establishes exact vertex degree formulas for $R(N)$, characterizes and counts its
degree-one boundary nodes, and constructs the reduced sub-network $R'(N)$ consisting of all
composite integers up to $N$ together with primes at most $\sqrt{N}$.

## Main declarations

- **Exact degrees and boundary nodes**:
  - `Papers.arxiv_2610_33873.two_le_div_of_prime_node`,
    `Papers.arxiv_2610_33873.degree_primeFactorGraph_of_prime`,
    `Papers.arxiv_2610_33873.degree_primeFactorGraph_of_not_prime`,
    `Papers.arxiv_2610_33873.one_le_degree_primeFactorGraph`: exact degrees $\lfloor N / p
    \rfloor - 1$ for primes and $\omega(m)$ for composites, with minimum degree at least $1$.
  - `Papers.arxiv_2610_33873.IsBoundaryNode`,
    `Papers.arxiv_2610_33873.isBoundaryNode_primeFactorGraph_iff_isPrimePow`,
    `Papers.arxiv_2610_33873.isBoundaryNode_primeFactorGraph_iff`,
    `Papers.arxiv_2610_33873.card_boundaryNodes_primeFactorGraph`: degree-one boundary nodes of
    $R(N)$ consist of composite prime powers $p^\alpha$ ($\alpha \ge 2$) and primes in
    $(N/3, N/2]$, with exact count $\#\{2 \le n \le N : n = p^\alpha,\, \alpha \ge 2\} +
    (\pi(\lfloor N/2 \rfloor) - \pi(\lfloor N/3 \rfloor))$.
- **Reduced sub-network $R'(N)$**:
  - `Papers.arxiv_2610_33873.reducedNodes`, `Papers.arxiv_2610_33873.ReducedNode`,
    `Papers.arxiv_2610_33873.reducedGraph`: sub-network of primes $p \le \sqrt{N}$ and
    composites $m \le N$.
  - `Papers.arxiv_2610_33873.two_le_val_reducedNode`,
    `Papers.arxiv_2610_33873.val_reducedNode_le`,
    `Papers.arxiv_2610_33873.minFac_mem_reducedNodes_of_not_prime`,
    `Papers.arxiv_2610_33873.reducedNodes_subset_primeFactorNodes`,
    `Papers.arxiv_2610_33873.reducedToNode`, `Papers.arxiv_2610_33873.reducedGraphEmbedding`,
    `Papers.arxiv_2610_33873.reducedGraphIsoInduce`,
    `Papers.arxiv_2610_33873.isBipartiteWith_reducedGraph`,
    `Papers.arxiv_2610_33873.isBipartite_reducedGraph`: inclusion into `primeFactorNodes N`,
    canonical isomorphism onto the induced subgraph of `primeFactorGraph N`, and bipartiteness.

## Source correspondence

Corresponds to Carlos Daniel Tamayo-Castro, Aldo Ramirez-Arellano, and Juan Bory-Reyes,
*Exploring topological features of a complex network of prime factors and composite numbers*,
`arXiv:2610.33873v1` (`apssamp.tex`):

- **Section II.A ("Complex Networks", lines 166–187)**: vertex degree (`G.degree`) and boundary
  nodes of degree one (`IsBoundaryNode`).
- **Section III.A ("Network Topological Structure", lines 255, 307–313, 338–345)**: the "Network
  Boundary Nodes" theorem characterizing degree-one vertices of $R(N)$ (and its exact cardinality
  formula) and the reduced sub-network $R'(N)$ of primes $p \le \sqrt{N}$ and composites
  $m \le N$.

## Formalization Notes

None for the results in this module. (The theorem statement "Network Boundary Nodes" in Section
III.A writes $p_i^{\alpha_i}$ for composite prime powers; the accompanying proof clarifies
$\alpha_i > 1$, matching `isBoundaryNode_primeFactorGraph_iff`.)
-/

@[expose] public section

namespace Papers.arxiv_2610_33873

/-! ### 1. Exact Vertex Degrees and Boundary Nodes -/

/-- For every prime node `p : Node N`, the quotient `N / p.1` is at least `2`. -/
lemma two_le_div_of_prime_node {N : ℕ} {p : Node N} (hp : p.1.Prime) :
    2 ≤ N / p.1 := by
  have h2p : 2 * p.1 ≤ N := (prime_mem_primeFactorNodes_iff hp).mp p.2
  exact (Nat.le_div_iff_mul_le hp.pos).mpr h2p

/-- Exact degree of a prime vertex `p : Node N` in `primeFactorGraph N`: `p` is adjacent to the
composite multiples `2 * p.1, 3 * p.1, ..., (N / p.1) * p.1`, giving degree `N / p.1 - 1`. -/
theorem degree_primeFactorGraph_of_prime {N : ℕ} {p : Node N} (hp : p.1.Prime) :
    (primeFactorGraph N).degree p = N / p.1 - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij :
      ((primeFactorGraph N).neighborFinset p).card = (Finset.Icc 2 (N / p.1)).card := by
    refine Finset.card_bij (fun (u : Node N) _ ↦ u.1 / p.1) ?_ ?_ ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset, primeFactorGraph_adj_iff, primeFactorAdj_iff] at hu
      have huv : ¬ u.1.Prime ∧ p.1 ∣ u.1 := by
        rcases hu with ⟨_, _, hnu, hdvd⟩ | ⟨_, _, hnp, _⟩
        · exact ⟨hnu, hdvd⟩
        · exact absurd hp hnp
      rcases huv.2 with ⟨k, hk⟩
      have hk_eq : (p.1 * k) / p.1 = k := Nat.mul_div_right k hp.pos
      rw [Finset.mem_Icc, hk, hk_eq]
      have hk0 : k ≠ 0 := by
        rintro rfl
        have := val_node_ne_zero u
        omega
      have hk1 : k ≠ 1 := by
        rintro rfl
        rw [mul_one] at hk
        exact huv.1 (hk ▸ hp)
      have huN : k * p.1 ≤ N := mul_comm p.1 k ▸ hk ▸ val_node_le u
      exact ⟨by omega, (Nat.le_div_iff_mul_le hp.pos).mpr huN⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [SimpleGraph.mem_neighborFinset, primeFactorGraph_adj_iff, primeFactorAdj_iff] at hu₁ hu₂
      have hdvd₁ : p.1 ∣ u₁.1 :=
        hu₁.elim (fun h ↦ h.2.2.2) (fun h ↦ absurd hp h.2.2.1)
      have hdvd₂ : p.1 ∣ u₂.1 :=
        hu₂.elim (fun h ↦ h.2.2.2) (fun h ↦ absurd hp h.2.2.1)
      ext
      rw [← Nat.mul_div_cancel' hdvd₁, heq, Nat.mul_div_cancel' hdvd₂]
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hnp_mul : ¬ (p.1 * k).Prime := by
        intro hpm
        rcases (Nat.prime_mul_iff.mp hpm) with ⟨_, rfl⟩ | ⟨_, hp1⟩
        · omega
        · exact hp.ne_one hp1
      have h2_mul : 2 ≤ p.1 * k := by
        have := hp.two_le
        nlinarith
      have hle_N : p.1 * k ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hp.pos).mp hk.2
      have hmem : p.1 * k ∈ primeFactorNodes N :=
        (composite_mem_primeFactorNodes_iff h2_mul hnp_mul).mpr hle_N
      refine ⟨⟨p.1 * k, hmem⟩, ?_, Nat.mul_div_right k hp.pos⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact primeFactorGraph_adj_of_prime_composite hp hnp_mul (dvd_mul_right p.1 k)
  rw [hbij, Nat.card_Icc]
  have h2 : 2 ≤ N / p.1 := two_le_div_of_prime_node hp
  omega

/-- Exact degree of a composite vertex `m : Node N` in `primeFactorGraph N`: `m` is adjacent to
precisely its distinct prime divisors, giving degree `m.1.primeFactors.card`. -/
theorem degree_primeFactorGraph_of_not_prime {N : ℕ} {m : Node N} (hm : ¬ m.1.Prime) :
    (primeFactorGraph N).degree m = m.1.primeFactors.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← map_val_neighborFinset_of_not_prime hm,
    Finset.card_map]

/-- Every vertex in `primeFactorGraph N` has degree at least `1` (no isolated vertices exist for
any `N : ℕ`). -/
theorem one_le_degree_primeFactorGraph {N : ℕ} (u : Node N) :
    1 ≤ (primeFactorGraph N).degree u := by
  by_cases hu : u.1.Prime
  · rw [degree_primeFactorGraph_of_prime hu]
    have h2 := two_le_div_of_prime_node hu
    omega
  · rw [degree_primeFactorGraph_of_not_prime hu]
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (val_node_ne_one u)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, val_node_ne_zero u⟩⟩

/-- A boundary node of a finite simple graph `G` is a vertex of degree `1`. -/
def IsBoundaryNode {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    Prop :=
  G.degree v = 1

/-- Unfolding lemma for `IsBoundaryNode`. -/
lemma isBoundaryNode_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : IsBoundaryNode G v = (G.degree v = 1) :=
  rfl

/-- A vertex `v` is a boundary node of `G` if and only if `G.degree v = 1`. -/
@[simp, grind =]
lemma isBoundaryNode_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v : V} : IsBoundaryNode G v ↔ G.degree v = 1 :=
  Iff.rfl

/-- Decidability of `IsBoundaryNode G`. -/
instance instDecidablePredIsBoundaryNode {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : DecidablePred (IsBoundaryNode G) :=
  fun v ↦ inferInstanceAs (Decidable (G.degree v = 1))

private lemma composite_primePow_iff_exists_pow {n : ℕ} :
    (IsPrimePow n ∧ ¬ n.Prime) ↔ ∃ p α : ℕ, p.Prime ∧ 2 ≤ α ∧ n = p ^ α := by
  rw [isPrimePow_nat_iff]
  constructor
  · rintro ⟨⟨p, α, hp, hα0, rfl⟩, hnp⟩
    have hα1 : α ≠ 1 := by
      rintro rfl
      rw [pow_one] at hnp
      exact hnp hp
    exact ⟨p, α, hp, by omega, rfl⟩
  · rintro ⟨p, α, hp, hα2, rfl⟩
    refine ⟨⟨p, α, hp, by omega, rfl⟩, ?_⟩
    obtain ⟨β, rfl⟩ : ∃ β, α = β + 2 := ⟨α - 2, by omega⟩
    rw [pow_succ, Nat.prime_mul_iff]
    rintro (⟨hp_pow, hp1⟩ | ⟨_, hp1⟩)
    · exact hp.ne_one hp1
    · have : 2 ≤ p ^ (β + 1) := Nat.le_self_pow (by omega) p |>.trans' hp.two_le
      omega

/-- Characterization of boundary nodes of $R(N)$ in terms of `IsPrimePow` and integer inequalities:
a vertex `u : Node N` has degree `1` if and only if either `u.1` is a composite prime power or
`u.1` is a prime satisfying `N < 3 * u.1` and `2 * u.1 ≤ N`. -/
theorem isBoundaryNode_primeFactorGraph_iff_isPrimePow {N : ℕ} (u : Node N) :
    IsBoundaryNode (primeFactorGraph N) u ↔
      (IsPrimePow u.1 ∧ ¬ u.1.Prime) ∨ (u.1.Prime ∧ N < 3 * u.1 ∧ 2 * u.1 ≤ N) := by
  rw [isBoundaryNode_iff]
  by_cases hu : u.1.Prime
  · rw [degree_primeFactorGraph_of_prime hu]
    have h2 : 2 ≤ N / u.1 := two_le_div_of_prime_node hu
    have h2u : 2 * u.1 ≤ N := (prime_mem_primeFactorNodes_iff hu).mp u.2
    have hdiv_eq : N / u.1 - 1 = 1 ↔ N / u.1 = 2 := by omega
    rw [hdiv_eq]
    have hdiv2 : N / u.1 = 2 ↔ N < 3 * u.1 := by
      constructor
      · intro h
        by_contra hle
        have h3 : 3 ≤ N / u.1 := (Nat.le_div_iff_mul_le hu.pos).mpr (not_lt.mp hle)
        omega
      · intro hlt
        have hlt3 : N / u.1 < 3 := (Nat.div_lt_iff_lt_mul hu.pos).mpr hlt
        omega
    simp only [hu, not_true_eq_false, and_false, false_or, true_and, h2u, and_true, hdiv2]
  · rw [degree_primeFactorGraph_of_not_prime hu, ← isPrimePow_iff_card_primeFactors_eq_one]
    exact ⟨fun h ↦ Or.inl ⟨h, hu⟩, fun h ↦ h.elim And.left fun h2 ↦ absurd h2.1 hu⟩

/-- Network Boundary Nodes characterization: a vertex `u : Node N` of $R(N)$ has degree `1` if and
only if either `u.1 = p ^ α` for some prime `p` and exponent `α ≥ 2`, or `u.1` is a prime in the
half-open interval `(N / 3, N / 2]`. -/
theorem isBoundaryNode_primeFactorGraph_iff {N : ℕ} (u : Node N) :
    IsBoundaryNode (primeFactorGraph N) u ↔
      (∃ p α : ℕ, p.Prime ∧ 2 ≤ α ∧ u.1 = p ^ α) ∨
        (u.1.Prime ∧ (N : ℝ) / 3 < (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ (N : ℝ) / 2) := by
  rw [isBoundaryNode_primeFactorGraph_iff_isPrimePow, composite_primePow_iff_exists_pow]
  refine or_congr_right (and_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨h3, h2⟩
    have h3' : (N : ℝ) < 3 * (u.1 : ℝ) := by exact_mod_cast h3
    have h2' : 2 * (u.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h3, h2⟩
    have h3' : (N : ℝ) < 3 * (u.1 : ℝ) := by linarith
    have h2' : 2 * (u.1 : ℝ) ≤ (N : ℝ) := by linarith
    exact ⟨by exact_mod_cast h3', by exact_mod_cast h2'⟩

/-- Exact cardinality of the set of boundary nodes in $R(N)$: the number of composite prime powers
in `{2, ..., N}` plus `π(⌊N / 2⌋) - π(⌊N / 3⌋)`. -/
theorem card_boundaryNodes_primeFactorGraph (N : ℕ) :
    ((Finset.univ : Finset (Node N)).filter (IsBoundaryNode (primeFactorGraph N))).card =
      ((Finset.Icc 2 N).filter fun n ↦ IsPrimePow n ∧ ¬ n.Prime).card +
        ((N / 2).primeCounting - (N / 3).primeCounting) := by
  let S := (Finset.univ : Finset (Node N)).filter (IsBoundaryNode (primeFactorGraph N))
  let C := (Finset.Icc 2 N).filter fun n ↦ IsPrimePow n ∧ ¬ n.Prime
  let P := Nat.primesLE (N / 2) \ Nat.primesLE (N / 3)
  have hdisj : Disjoint C P := by
    rw [Finset.disjoint_left]
    intro n hnC hnP
    rw [Finset.mem_filter] at hnC
    rw [Finset.mem_sdiff, Nat.mem_primesLE] at hnP
    exact hnC.2.2 hnP.1.2
  have hmap : S.map (Function.Embedding.subtype _) = C ∪ P := by
    ext n
    simp only [S, C, P, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_sdiff, Nat.mem_primesLE, not_and]
    constructor
    · rintro ⟨a, ha_mem, hb, rfl⟩
      rw [isBoundaryNode_primeFactorGraph_iff_isPrimePow] at hb
      dsimp only at hb
      have hn_bounds := mem_primeFactorNodes_iff.mp ha_mem
      rcases hb with ⟨hpp, hnp⟩ | ⟨hp, h3, h2⟩
      · exact Or.inl ⟨⟨hn_bounds.1, hn_bounds.2.1⟩, hpp, hnp⟩
      · refine Or.inr ⟨⟨?_, hp⟩, fun hle3 _ ↦ ?_⟩
        · omega
        · omega
    · rintro (⟨⟨hn2, hnN⟩, hpp, hnp⟩ | ⟨⟨hle2, hp⟩, hgt3⟩)
      · have hn_mem : n ∈ primeFactorNodes N :=
          (composite_mem_primeFactorNodes_iff hn2 hnp).mpr hnN
        refine ⟨n, hn_mem, ?_, rfl⟩
        rw [isBoundaryNode_primeFactorGraph_iff_isPrimePow]
        exact Or.inl ⟨hpp, hnp⟩
      · have h2n : 2 * n ≤ N := by omega
        have hn_mem : n ∈ primeFactorNodes N :=
          (prime_mem_primeFactorNodes_iff hp).mpr h2n
        refine ⟨n, hn_mem, ?_, rfl⟩
        rw [isBoundaryNode_primeFactorGraph_iff_isPrimePow]
        dsimp only
        have hnot3 : ¬ n ≤ N / 3 := fun hle ↦ hgt3 hle hp
        exact Or.inr ⟨hp, by omega, h2n⟩
  have hcardS : S.card = (C ∪ P).card := by
    rw [← hmap, Finset.card_map]
  rw [hcardS, Finset.card_union_of_disjoint hdisj]
  have hsub : Nat.primesLE (N / 3) ⊆ Nat.primesLE (N / 2) :=
    Nat.primesLE_mono (by omega)
  have hcardP : P.card = (N / 2).primeCounting - (N / 3).primeCounting := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  rw [hcardP]

/-! ### 2. Reduced Sub-Network $R'(N)$ -/

/-- The finite set of integer labels of vertices in the reduced sub-network $R'(N)$: all composite
numbers in $\{2, \dots, N\}$ together with all prime numbers satisfying $p^2 \le N$. -/
def reducedNodes (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun n ↦ ¬ n.Prime ∨ n ^ 2 ≤ N

/-- Unfolding lemma for `reducedNodes`. -/
lemma reducedNodes_def (N : ℕ) :
    reducedNodes N = (Finset.Icc 2 N).filter fun n ↦ ¬ n.Prime ∨ n ^ 2 ≤ N :=
  rfl

/-- Membership characterization for `reducedNodes N`. -/
@[simp, grind =]
lemma mem_reducedNodes_iff {N n : ℕ} :
    n ∈ reducedNodes N ↔ 2 ≤ n ∧ n ≤ N ∧ (n.Prime → n ^ 2 ≤ N) := by
  rw [reducedNodes_def, Finset.mem_filter, Finset.mem_Icc, imp_iff_not_or]
  exact and_assoc

/-- Real square-root characterization of `reducedNodes N`: integers in $\{2, \dots, N\}$ that are
either composite or primes at most $\sqrt{N}$. -/
lemma mem_reducedNodes_iff_sqrt {N n : ℕ} :
    n ∈ reducedNodes N ↔ 2 ≤ n ∧ n ≤ N ∧ (¬ n.Prime ∨ (n : ℝ) ≤ Real.sqrt (N : ℝ)) := by
  rw [mem_reducedNodes_iff, imp_iff_not_or]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr_right ?_
  rw [Real.le_sqrt (Nat.cast_nonneg n) (Nat.cast_nonneg N)]
  exact_mod_cast Iff.rfl

/-- Every vertex label of the reduced sub-network $R'(N)$ belongs to `primeFactorNodes N` for any
$N \in \mathbb{N}$ (since $2 p \le p^2$ for every prime $p \ge 2$). -/
theorem reducedNodes_subset_primeFactorNodes (N : ℕ) :
    reducedNodes N ⊆ primeFactorNodes N := by
  intro n hn
  rw [mem_reducedNodes_iff] at hn
  rw [mem_primeFactorNodes_iff]
  refine ⟨hn.1, hn.2.1, fun hp ↦ ?_⟩
  have h2 : 2 * n ≤ n ^ 2 := by
    have := hp.two_le
    nlinarith
  exact h2.trans (hn.2.2 hp)

/-- A prime $p$ belongs to `reducedNodes N` if and only if $p^2 \le N$. -/
lemma prime_mem_reducedNodes_iff {N p : ℕ} (hp : p.Prime) :
    p ∈ reducedNodes N ↔ p ^ 2 ≤ N := by
  rw [mem_reducedNodes_iff]
  refine ⟨fun h ↦ h.2.2 hp, fun h ↦ ⟨hp.two_le, ?_, fun _ ↦ h⟩⟩
  have : p ≤ p ^ 2 := by
    have := hp.two_le
    nlinarith
  exact this.trans h

/-- A composite number $m \ge 2$ belongs to `reducedNodes N` if and only if $m \le N$. -/
lemma composite_mem_reducedNodes_iff {N m : ℕ} (hm2 : 2 ≤ m) (hnp : ¬ m.Prime) :
    m ∈ reducedNodes N ↔ m ≤ N := by
  rw [mem_reducedNodes_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hm2, h, fun hp ↦ absurd hp hnp⟩⟩

/-- The vertex type of the reduced sub-network $R'(N)$. -/
abbrev ReducedNode (N : ℕ) : Type := {n : ℕ // n ∈ reducedNodes N}

/-- Every vertex in `ReducedNode N` has integer value at least `2`. -/
lemma two_le_val_reducedNode {N : ℕ} (u : ReducedNode N) : 2 ≤ u.1 :=
  (mem_reducedNodes_iff.mp u.2).1

/-- Every vertex in `ReducedNode N` has integer value at most `N`. -/
lemma val_reducedNode_le {N : ℕ} (u : ReducedNode N) : u.1 ≤ N :=
  (mem_reducedNodes_iff.mp u.2).2.1

/-- Every vertex in `ReducedNode N` is distinct from `1`. -/
lemma val_reducedNode_ne_one {N : ℕ} (u : ReducedNode N) : u.1 ≠ 1 := by
  have h := two_le_val_reducedNode u
  omega

/-- The least prime factor `m.1.minFac` of any composite vertex `m : ReducedNode N` belongs to
`reducedNodes N`. -/
lemma minFac_mem_reducedNodes_of_not_prime {N : ℕ} {m : ReducedNode N} (hm : ¬ m.1.Prime) :
    m.1.minFac ∈ reducedNodes N := by
  have hp : m.1.minFac.Prime := Nat.minFac_prime (val_reducedNode_ne_one m)
  rw [prime_mem_reducedNodes_iff hp]
  exact (Nat.minFac_sq_le_self (by have := two_le_val_reducedNode m; omega) hm).trans
    (val_reducedNode_le m)

/-- `reducedNodes N` is empty if and only if $N \le 3$. -/
lemma reducedNodes_eq_empty_iff {N : ℕ} :
    reducedNodes N = ∅ ↔ N ≤ 3 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra hlt
    have h4 : 4 ∈ reducedNodes N := by
      rw [mem_reducedNodes_iff]
      refine ⟨by omega, by omega, fun hp ↦ absurd hp (by decide)⟩
    exact h 4 h4
  · intro hN n hn
    exact (primeFactorNodes_eq_empty_iff.mpr hN |> Finset.eq_empty_iff_forall_notMem.mp)
      n (reducedNodes_subset_primeFactorNodes N hn)

/-- `ReducedNode N` is empty if and only if $N \le 3$. -/
lemma isEmpty_reducedNode_iff {N : ℕ} : IsEmpty (ReducedNode N) ↔ N ≤ 3 := by
  rw [← reducedNodes_eq_empty_iff, Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h n hn ↦ h.false ⟨n, hn⟩, fun h ↦ ⟨fun u ↦ h u.1 u.2⟩⟩

/-- `ReducedNode N` is nonempty if and only if $4 \le N$. -/
lemma nonempty_reducedNode_iff {N : ℕ} : Nonempty (ReducedNode N) ↔ 4 ≤ N := by
  rw [← not_isEmpty_iff, isEmpty_reducedNode_iff]
  omega

/-- The reduced prime-factor network $R'(N)$ on `ReducedNode N`. -/
def reducedGraph (N : ℕ) : SimpleGraph (ReducedNode N) where
  Adj u v := primeFactorAdj u.1 v.1
  symm := ⟨fun _ _ h ↦ primeFactorAdj_symm h⟩
  loopless := ⟨fun u h ↦ primeFactorAdj_irrefl u.1 h⟩

/-- Decidability of adjacency in `reducedGraph N`. -/
instance instDecidableRelReducedGraphAdj (N : ℕ) : DecidableRel (reducedGraph N).Adj :=
  fun u v ↦ instDecidableRelPrimeFactorAdj u.1 v.1

/-- Adjacency in `reducedGraph N` reduces to `primeFactorAdj` on underlying natural numbers. -/
@[simp, grind =]
lemma reducedGraph_adj_iff {N : ℕ} {u v : ReducedNode N} :
    (reducedGraph N).Adj u v ↔ primeFactorAdj u.1 v.1 :=
  Iff.rfl

/-- Constructor for adjacency between a prime node and a composite node in `reducedGraph N`. -/
lemma reducedGraph_adj_of_prime_composite {N : ℕ} {p m : ReducedNode N}
    (hp : p.1.Prime) (hm : ¬ m.1.Prime) (hdvd : p.1 ∣ m.1) :
    (reducedGraph N).Adj p m := by
  rw [reducedGraph_adj_iff, primeFactorAdj_iff]
  exact Or.inl ⟨hp, two_le_val_reducedNode m, hm, hdvd⟩

/-- Canonical vertex inclusion embedding from `ReducedNode N` into `Node N`. -/
def reducedToNode (N : ℕ) : ReducedNode N ↪ Node N where
  toFun u := ⟨u.1, reducedNodes_subset_primeFactorNodes N u.2⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)

/-- Underlying integer value of `reducedToNode N u`. -/
@[simp, grind =]
lemma coe_reducedToNode_apply {N : ℕ} (u : ReducedNode N) :
    (reducedToNode N u).1 = u.1 :=
  rfl

/-- Canonical graph embedding of `reducedGraph N` into `primeFactorGraph N` as an induced
subgraph. -/
def reducedGraphEmbedding (N : ℕ) : reducedGraph N ↪g primeFactorGraph N where
  toEmbedding := reducedToNode N
  map_rel_iff' := by
    intro u v
    rw [primeFactorGraph_adj_iff, reducedGraph_adj_iff, coe_reducedToNode_apply,
      coe_reducedToNode_apply]

/-- Evaluation of `reducedGraphEmbedding N` on a vertex `u`. -/
@[simp]
lemma reducedGraphEmbedding_apply {N : ℕ} (u : ReducedNode N) :
    reducedGraphEmbedding N u = reducedToNode N u :=
  rfl

/-- Canonical graph isomorphism between `reducedGraph N` and the subgraph of `primeFactorGraph N`
induced on `{u : Node N | u.1 ∈ reducedNodes N}`. -/
def reducedGraphIsoInduce (N : ℕ) :
    reducedGraph N ≃g (primeFactorGraph N).induce {u : Node N | u.1 ∈ reducedNodes N} where
  toFun u := ⟨reducedToNode N u, u.2⟩
  invFun v := ⟨v.1.1, v.2⟩
  left_inv u := by ext; rfl
  right_inv v := by ext; rfl
  map_rel_iff' := by
    intro u v
    change (primeFactorGraph N).Adj (reducedToNode N u) (reducedToNode N v) ↔
      (reducedGraph N).Adj u v
    rw [primeFactorGraph_adj_iff, reducedGraph_adj_iff, coe_reducedToNode_apply,
      coe_reducedToNode_apply]

/-- Coercion to `Node N` of `reducedGraphIsoInduce N u`. -/
@[simp]
lemma coe_reducedGraphIsoInduce_apply {N : ℕ} (u : ReducedNode N) :
    ((reducedGraphIsoInduce N u) : Node N) = reducedToNode N u :=
  rfl

/-- Underlying integer value of `(reducedGraphIsoInduce N).symm v`. -/
@[simp]
lemma val_reducedGraphIsoInduce_symm_apply {N : ℕ}
    (v : {u : Node N | u.1 ∈ reducedNodes N}) :
    ((reducedGraphIsoInduce N).symm v).1 = v.1.1 :=
  rfl

/-- Bipartition of `reducedGraph N` into primes and composites. -/
theorem isBipartiteWith_reducedGraph (N : ℕ) :
    (reducedGraph N).IsBipartiteWith {u | u.1.Prime} {u | ¬ u.1.Prime} where
  disjoint := Set.disjoint_left.mpr fun _ hu hnu ↦ hnu hu
  mem_of_adj _ _ hadj := by
    rcases hadj with ⟨hu, _, hv, _⟩ | ⟨hv, _, hu, _⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩

/-- `reducedGraph N` is a bipartite simple graph (`2`-colorable). -/
theorem isBipartite_reducedGraph (N : ℕ) :
    (reducedGraph N).IsBipartite :=
  (isBipartiteWith_reducedGraph N).isBipartite

end Papers.arxiv_2610_33873
