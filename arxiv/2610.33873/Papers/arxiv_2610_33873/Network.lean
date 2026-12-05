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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Complex Network of Prime Factors and Composite Numbers: Graph Structure and Edge Weights

This module defines the vertex carrier, bipartite adjacency relation, and normalized
prime-multiplicity edge weights of the prime-factor network $R(N)$ on integers $\{2, \dots, N\}$
excluding primes strictly greater than $N / 2$.

## Main declarations

- **Vertex carrier of $R(N)$**:
  - `Papers.arxiv_2610_33873.primeFactorNodes`, `Papers.arxiv_2610_33873.Node`: finite set and
    subtype of integers in $\{2, \dots, N\}$ excluding primes in $(N/2, N]$.
  - `Papers.arxiv_2610_33873.mem_primeFactorNodes_iff`,
    `Papers.arxiv_2610_33873.mem_primeFactorNodes_iff_real`,
    `Papers.arxiv_2610_33873.prime_mem_primeFactorNodes_iff`,
    `Papers.arxiv_2610_33873.composite_mem_primeFactorNodes_iff`: membership characterizations.
  - `Papers.arxiv_2610_33873.two_le_val_node`, `Papers.arxiv_2610_33873.val_node_le`,
    `Papers.arxiv_2610_33873.val_node_pos`, `Papers.arxiv_2610_33873.val_node_ne_zero`,
    `Papers.arxiv_2610_33873.val_node_ne_one`,
    `Papers.arxiv_2610_33873.primeFactor_mem_primeFactorNodes_of_not_prime`: vertex value bounds
    and closure under prime factors of composite nodes.
  - `Papers.arxiv_2610_33873.primeFactorNodes_eq_empty_iff`,
    `Papers.arxiv_2610_33873.isEmpty_node_iff`, `Papers.arxiv_2610_33873.nonempty_node_iff`:
    emptiness for $N \le 3$ and nonemptiness for $N \ge 4$.
- **Graph structure, bipartition, and edge weights of $R(N)$**:
  - `Papers.arxiv_2610_33873.primeFactorAdj`, `Papers.arxiv_2610_33873.primeFactorGraph`:
    undirected prime-factor adjacency relation and `SimpleGraph (Node N)`.
  - `Papers.arxiv_2610_33873.primePart`, `Papers.arxiv_2610_33873.compositePart`,
    `Papers.arxiv_2610_33873.disjoint_primePart_compositePart`,
    `Papers.arxiv_2610_33873.primePart_union_compositePart_eq_univ`,
    `Papers.arxiv_2610_33873.isBipartiteWith_primeFactorGraph`,
    `Papers.arxiv_2610_33873.isBipartite_primeFactorGraph`: canonical bipartition into primes and
    composites.
  - `Papers.arxiv_2610_33873.not_exists_nonempty_disjoint_cover_no_cross_edges`,
    `Papers.arxiv_2610_33873.not_exists_nonempty_cover_no_cross_edges`,
    `Papers.arxiv_2610_33873.not_exists_nonempty_cover_no_cross_edges_primeFactorGraph`:
    counterexamples to the literal cross-edge exclusion wording in Section II.A.
  - `Papers.arxiv_2610_33873.edgeWeight`, `Papers.arxiv_2610_33873.edgeWeight_nonneg`,
    `Papers.arxiv_2610_33873.edgeWeight_pos_iff`, `Papers.arxiv_2610_33873.edgeWeight_le_one`,
    `Papers.arxiv_2610_33873.map_val_neighborFinset_of_not_prime`,
    `Papers.arxiv_2610_33873.sum_neighborFinset_edgeWeight_eq_one`: normalized multiplicity edge
    weights summing to $1$ around every composite vertex.

## Source correspondence

Corresponds to Carlos Daniel Tamayo-Castro, Aldo Ramirez-Arellano, and Juan Bory-Reyes,
*Exploring topological features of a complex network of prime factors and composite numbers*,
`arXiv:2610.33873v1` (`apssamp.tex`):

- **Section II.A ("Complex Networks", lines 153–156)**: bipartite network definition and
  bipartition properties.
- **Section III opening (line 230)**: definition of the bipartite network $R(N)$ on integers in
  $\{2, \dots, N\}$ excluding primes in $(N/2, N]$, its prime-to-composite adjacency, and its
  normalized multiplicity edge weights.

## Formalization Notes

- **Section II.A, Bipartite Network definition (line 155 of `apssamp.tex`, `arXiv:2610.33873v1`)**:
  The prose writes that a bipartite network has node set $\mathcal{N} = \mathcal{N}_1 \sqcup
  \mathcal{N}_2$ with no edges $\{i, j\} \in \mathcal{E}$ where $i \in \mathcal{N}_1$ and
  $j \in \mathcal{N}_2$. Taken literally, forbidding cross-part edges rather than within-part
  edges disconnects any two nonempty parts covering a connected graph
  (`not_exists_nonempty_cover_no_cross_edges`,
  `not_exists_nonempty_cover_no_cross_edges_primeFactorGraph`). The standard bipartite
  condition intended throughout the paper—forbidding edges with both endpoints in $\mathcal{N}_1$
  or both endpoints in $\mathcal{N}_2$—is formalized via Mathlib's `SimpleGraph.IsBipartiteWith`
  and `SimpleGraph.IsBipartite` (`isBipartiteWith_primeFactorGraph`,
  `isBipartite_primeFactorGraph`).
-/

@[expose] public section

namespace Papers.arxiv_2610_33873

/-! ### 1. Vertex Set and Carrier of $R(N)$ -/

/-- The finite set of integer labels of vertices in the prime-factor network $R(N)$: integers in
$\{2, \dots, N\}$ that are either composite or primes satisfying $2 n \le N$ (i.e. excluding prime
numbers strictly between $N/2$ and $N$). -/
def primeFactorNodes (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun n ↦ ¬ n.Prime ∨ 2 * n ≤ N

/-- Unfolding lemma for `primeFactorNodes`. -/
lemma primeFactorNodes_def (N : ℕ) :
    primeFactorNodes N = (Finset.Icc 2 N).filter fun n ↦ ¬ n.Prime ∨ 2 * n ≤ N :=
  rfl

/-- Membership characterization for `primeFactorNodes N`. -/
@[simp, grind =]
lemma mem_primeFactorNodes_iff {N n : ℕ} :
    n ∈ primeFactorNodes N ↔ 2 ≤ n ∧ n ≤ N ∧ (n.Prime → 2 * n ≤ N) := by
  rw [primeFactorNodes_def, Finset.mem_filter, Finset.mem_Icc, imp_iff_not_or]
  exact and_assoc

/-- Real-interval characterization of `primeFactorNodes N`: integers from $2$ to $N$, excluding
prime numbers strictly between $N/2$ and $N$. -/
lemma mem_primeFactorNodes_iff_real {N n : ℕ} :
    n ∈ primeFactorNodes N ↔ 2 ≤ n ∧ n ≤ N ∧ ¬ (n.Prime ∧ (N : ℝ) / 2 < (n : ℝ)) := by
  rw [mem_primeFactorNodes_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro h ⟨hp, hlt⟩
    have h2n : (2 * (n : ℝ)) ≤ (N : ℝ) := by exact_mod_cast h hp
    linarith
  · intro h hp
    by_contra hgt
    apply h
    refine ⟨hp, ?_⟩
    have hlt : (N : ℝ) < 2 * (n : ℝ) := by exact_mod_cast not_le.mp hgt
    linarith

/-- A prime number $p$ belongs to `primeFactorNodes N` if and only if $2 p \le N$. -/
lemma prime_mem_primeFactorNodes_iff {N p : ℕ} (hp : p.Prime) :
    p ∈ primeFactorNodes N ↔ 2 * p ≤ N := by
  rw [mem_primeFactorNodes_iff]
  refine ⟨fun h ↦ h.2.2 hp, fun h ↦ ⟨hp.two_le, by omega, fun _ ↦ h⟩⟩

/-- A composite number $m \ge 2$ belongs to `primeFactorNodes N` if and only if $m \le N$. -/
lemma composite_mem_primeFactorNodes_iff {N m : ℕ} (hm2 : 2 ≤ m) (hnp : ¬ m.Prime) :
    m ∈ primeFactorNodes N ↔ m ≤ N := by
  rw [mem_primeFactorNodes_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hm2, h, fun hp ↦ absurd hp hnp⟩⟩

/-- The vertex type of the prime-factor network $R(N)$, defined as the subtype of `primeFactorNodes`
so that finite, decidable-equality, and linear-order instances are inherited automatically. -/
abbrev Node (N : ℕ) : Type := {n : ℕ // n ∈ primeFactorNodes N}

/-- Every vertex in `Node N` has integer value at least `2`. -/
lemma two_le_val_node {N : ℕ} (u : Node N) : 2 ≤ u.1 :=
  (mem_primeFactorNodes_iff.mp u.2).1

/-- Every vertex in `Node N` has integer value at most `N`. -/
lemma val_node_le {N : ℕ} (u : Node N) : u.1 ≤ N :=
  (mem_primeFactorNodes_iff.mp u.2).2.1

/-- Every vertex in `Node N` has positive integer value. -/
lemma val_node_pos {N : ℕ} (u : Node N) : 0 < u.1 :=
  Nat.zero_lt_of_lt (two_le_val_node u)

/-- Every vertex in `Node N` is nonzero. -/
lemma val_node_ne_zero {N : ℕ} (u : Node N) : u.1 ≠ 0 :=
  (val_node_pos u).ne'

/-- Every vertex in `Node N` is distinct from `1`. -/
lemma val_node_ne_one {N : ℕ} (u : Node N) : u.1 ≠ 1 := by
  have h := two_le_val_node u
  omega

/-- The vertex set `primeFactorNodes N` is empty if and only if $N \le 3$. -/
lemma primeFactorNodes_eq_empty_iff {N : ℕ} :
    primeFactorNodes N = ∅ ↔ N ≤ 3 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra hlt
    have h4 : 4 ∈ primeFactorNodes N := by
      rw [mem_primeFactorNodes_iff]
      refine ⟨by omega, by omega, fun hp ↦ absurd hp (by decide)⟩
    exact h 4 h4
  · intro hN n hn
    rw [mem_primeFactorNodes_iff] at hn
    rcases hn with ⟨hn2, hnN, hprime⟩
    have hn_cases : n = 2 ∨ n = 3 := by omega
    rcases hn_cases with rfl | rfl
    · have := hprime Nat.prime_two; omega
    · have := hprime Nat.prime_three; omega

/-- The vertex type `Node N` is empty if and only if $N \le 3$. -/
lemma isEmpty_node_iff {N : ℕ} : IsEmpty (Node N) ↔ N ≤ 3 := by
  rw [← primeFactorNodes_eq_empty_iff, Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h n hn ↦ h.false ⟨n, hn⟩, fun h ↦ ⟨fun u ↦ h u.1 u.2⟩⟩

/-- The vertex type `Node N` is nonempty if and only if $4 \le N$. -/
lemma nonempty_node_iff {N : ℕ} : Nonempty (Node N) ↔ 4 ≤ N := by
  rw [← not_isEmpty_iff, isEmpty_node_iff]
  omega

/-! ### 2. The Bipartite Network $R(N)$, Bipartition, and Edge Weights -/

/-- Undirected prime-factor adjacency on natural numbers: one endpoint is prime, the other is a
composite integer at least $2$, and the prime divides the composite. -/
def primeFactorAdj (u v : ℕ) : Prop :=
  (u.Prime ∧ 2 ≤ v ∧ ¬ v.Prime ∧ u ∣ v) ∨ (v.Prime ∧ 2 ≤ u ∧ ¬ u.Prime ∧ v ∣ u)

/-- Unfolding lemma for `primeFactorAdj`. -/
lemma primeFactorAdj_def (u v : ℕ) :
    primeFactorAdj u v =
      ((u.Prime ∧ 2 ≤ v ∧ ¬ v.Prime ∧ u ∣ v) ∨ (v.Prime ∧ 2 ≤ u ∧ ¬ u.Prime ∧ v ∣ u)) :=
  rfl

/-- Equivalence characterization of `primeFactorAdj u v`. -/
@[simp, grind =]
lemma primeFactorAdj_iff {u v : ℕ} :
    primeFactorAdj u v ↔
      (u.Prime ∧ 2 ≤ v ∧ ¬ v.Prime ∧ u ∣ v) ∨ (v.Prime ∧ 2 ≤ u ∧ ¬ u.Prime ∧ v ∣ u) :=
  Iff.rfl

/-- Decidability of `primeFactorAdj`. -/
instance instDecidableRelPrimeFactorAdj : DecidableRel primeFactorAdj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.Prime ∧ _) ∨ (v.Prime ∧ _)))

/-- Symmetry of `primeFactorAdj`. -/
lemma primeFactorAdj_symm {u v : ℕ} (h : primeFactorAdj u v) : primeFactorAdj v u :=
  h.symm

/-- Commutativity of `primeFactorAdj`. -/
lemma primeFactorAdj_comm {u v : ℕ} : primeFactorAdj u v ↔ primeFactorAdj v u :=
  ⟨primeFactorAdj_symm, primeFactorAdj_symm⟩

/-- Looplessness of `primeFactorAdj`. -/
lemma primeFactorAdj_irrefl (u : ℕ) : ¬ primeFactorAdj u u := by
  rintro (⟨hu, _, hnu, _⟩ | ⟨hu, _, hnu, _⟩) <;> exact hnu hu

/-- The bipartite prime-factor network $R(N)$ on `Node N`, where each prime node is adjacent to
every composite node that it divides. -/
def primeFactorGraph (N : ℕ) : SimpleGraph (Node N) where
  Adj u v := primeFactorAdj u.1 v.1
  symm := ⟨fun _ _ h ↦ primeFactorAdj_symm h⟩
  loopless := ⟨fun u h ↦ primeFactorAdj_irrefl u.1 h⟩

/-- Decidability of adjacency in `primeFactorGraph N`. -/
instance instDecidableRelPrimeFactorGraphAdj (N : ℕ) : DecidableRel (primeFactorGraph N).Adj :=
  fun u v ↦ instDecidableRelPrimeFactorAdj u.1 v.1

/-- Adjacency in `primeFactorGraph N` reduces to `primeFactorAdj` on underlying natural numbers. -/
@[simp, grind =]
lemma primeFactorGraph_adj_iff {N : ℕ} {u v : Node N} :
    (primeFactorGraph N).Adj u v ↔ primeFactorAdj u.1 v.1 :=
  Iff.rfl

/-- If `u` is prime and `v` is composite in `Node N`, they are adjacent in `primeFactorGraph N`
if and only if `u.1 ∣ v.1`. -/
lemma primeFactorGraph_adj_of_prime_not_prime {N : ℕ} {u v : Node N}
    (hu : u.1.Prime) (hv : ¬ v.1.Prime) :
    (primeFactorGraph N).Adj u v ↔ u.1 ∣ v.1 := by
  rw [primeFactorGraph_adj_iff, primeFactorAdj_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2.2.2) (fun h2 ↦ absurd h2.1 hv),
    fun hdvd ↦ Or.inl ⟨hu, two_le_val_node v, hv, hdvd⟩⟩

/-- Constructor for adjacency between a prime node and a composite node in `primeFactorGraph N`. -/
lemma primeFactorGraph_adj_of_prime_composite {N : ℕ} {p m : Node N}
    (hp : p.1.Prime) (hm : ¬ m.1.Prime) (hdvd : p.1 ∣ m.1) :
    (primeFactorGraph N).Adj p m :=
  (primeFactorGraph_adj_of_prime_not_prime hp hm).mpr hdvd

/-- The set of prime vertices in `Node N`. -/
def primePart (N : ℕ) : Set (Node N) := {u | u.1.Prime}

/-- The set of composite vertices in `Node N`. -/
def compositePart (N : ℕ) : Set (Node N) := {u | ¬ u.1.Prime}

/-- Unfolding lemma for `primePart`. -/
lemma primePart_def (N : ℕ) : primePart N = {u | u.1.Prime} := rfl

/-- Unfolding lemma for `compositePart`. -/
lemma compositePart_def (N : ℕ) : compositePart N = {u | ¬ u.1.Prime} := rfl

/-- Membership in `primePart N` holds if and only if the underlying integer is prime. -/
@[simp, grind =]
lemma mem_primePart_iff {N : ℕ} {u : Node N} : u ∈ primePart N ↔ u.1.Prime := Iff.rfl

/-- Membership in `compositePart N` holds if and only if the underlying integer is not prime. -/
@[simp, grind =]
lemma mem_compositePart_iff {N : ℕ} {u : Node N} : u ∈ compositePart N ↔ ¬ u.1.Prime := Iff.rfl

/-- The prime and composite vertex parts of `Node N` are disjoint. -/
theorem disjoint_primePart_compositePart (N : ℕ) :
    Disjoint (primePart N) (compositePart N) :=
  Set.disjoint_left.mpr fun _ hu hnu ↦ hnu hu

/-- The prime and composite vertex parts cover `Node N`. -/
theorem primePart_union_compositePart_eq_univ (N : ℕ) :
    primePart N ∪ compositePart N = Set.univ := by
  ext u
  simp only [Set.mem_union, mem_primePart_iff, mem_compositePart_iff, Set.mem_univ, iff_true]
  exact em u.1.Prime

/-- The network $R(N)$ is bipartite with respect to `primePart N` and `compositePart N`. -/
theorem isBipartiteWith_primeFactorGraph (N : ℕ) :
    (primeFactorGraph N).IsBipartiteWith (primePart N) (compositePart N) where
  disjoint := disjoint_primePart_compositePart N
  mem_of_adj _ _ hadj := by
    rcases hadj with ⟨hu, _, hv, _⟩ | ⟨hv, _, hu, _⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩

/-- The network $R(N)$ is a bipartite simple graph (`2`-colorable). -/
theorem isBipartite_primeFactorGraph (N : ℕ) :
    (primeFactorGraph N).IsBipartite :=
  (isBipartiteWith_primeFactorGraph N).isBipartite

private lemma reachable_mem_of_cover_no_cross_edges {V : Type*} {G : SimpleGraph V}
    {s t : Set V} (hcov : s ∪ t = Set.univ) (hno : ∀ u ∈ s, ∀ v ∈ t, ¬ G.Adj u v)
    {x y : V} (hxy : G.Reachable x y) (hx : x ∈ s) : y ∈ s := by
  obtain ⟨w⟩ := hxy
  induction w with
  | nil => exact hx
  | @cons a b _ hab _ ih =>
    apply ih
    rcases (hcov.symm ▸ Set.mem_univ b : b ∈ s ∪ t) with hbs | hbt
    · exact hbs
    · exact False.elim (hno a hx b hbt hab)

/-- On any connected simple graph `G`, there do not exist two nonempty disjoint vertex subsets `s`
and `t` covering `Set.univ` with zero edges having one endpoint in `s` and the other in `t`. -/
theorem not_exists_nonempty_disjoint_cover_no_cross_edges {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) :
    ¬ ∃ s t : Set V, Disjoint s t ∧ s.Nonempty ∧ t.Nonempty ∧ s ∪ t = Set.univ ∧
      ∀ u ∈ s, ∀ v ∈ t, ¬ G.Adj u v := by
  rintro ⟨s, t, hdisj, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hcov, hno⟩
  exact Set.disjoint_left.mp hdisj
    (reachable_mem_of_cover_no_cross_edges hcov hno (hconn.preconnected u₀ v₀) hu₀) hv₀

/-- On any connected simple graph `G` with at least two vertices, there do not exist two nonempty
vertex subsets `s` and `t` (even non-disjoint) covering `Set.univ` with zero edges having one
endpoint in `s` and the other in `t`. -/
theorem not_exists_nonempty_cover_no_cross_edges {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ¬ ∃ s t : Set V, s.Nonempty ∧ t.Nonempty ∧ s ∪ t = Set.univ ∧
      ∀ u ∈ s, ∀ v ∈ t, ¬ G.Adj u v := by
  rintro ⟨s, t, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hcov, hno⟩
  obtain ⟨w, hw_ne⟩ := exists_ne v₀
  obtain ⟨p⟩ := hconn.preconnected v₀ w
  cases p with
  | nil => exact hw_ne rfl
  | @cons _ b _ hab _ =>
    exact hno b (reachable_mem_of_cover_no_cross_edges hcov hno (hconn.preconnected u₀ b) hu₀)
      v₀ hv₀ hab.symm

private lemma primeFactor_le_div_two_of_not_prime {m p : ℕ}
    (hm2 : 2 ≤ m) (hnp : ¬ m.Prime) (hp : p.Prime) (hdvd : p ∣ m) :
    2 * p ≤ m := by
  rcases hdvd with ⟨k, rfl⟩
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hk1 : k ≠ 1 := by rintro rfl; simp only [mul_one] at hnp; exact hnp hp
  have hk2 : 2 ≤ k := by omega
  calc 2 * p = p * 2 := mul_comm 2 p
    _ ≤ p * k := Nat.mul_le_mul_left p hk2

/-- Every prime factor of a composite vertex `m : Node N` belongs to `primeFactorNodes N`. -/
lemma primeFactor_mem_primeFactorNodes_of_not_prime {N : ℕ} {m : Node N}
    (hm : ¬ m.1.Prime) {p : ℕ} (hp : p ∈ m.1.primeFactors) :
    p ∈ primeFactorNodes N := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ m.1 := Nat.dvd_of_mem_primeFactors hp
  rw [prime_mem_primeFactorNodes_iff hp_prime]
  exact (primeFactor_le_div_two_of_not_prime (two_le_val_node m) hm hp_prime hdvd).trans
    (val_node_le m)

private lemma mul_two_not_prime_of_two_le {n : ℕ} (hn2 : 2 ≤ n) : ¬ (2 * n).Prime := by
  intro hpm
  rcases Nat.prime_mul_iff.mp hpm with ⟨_, hn1⟩ | ⟨h21, _⟩ <;> omega

/-- On `primeFactorGraph N` for any `4 ≤ N`, there do not exist two nonempty vertex subsets `s` and
`t` covering `Set.univ` with zero edges having one endpoint in `s` and the other in `t`. -/
theorem not_exists_nonempty_cover_no_cross_edges_primeFactorGraph {N : ℕ} (hN : 4 ≤ N) :
    ¬ ∃ s t : Set (Node N), s.Nonempty ∧ t.Nonempty ∧ s ∪ t = Set.univ ∧
      ∀ u ∈ s, ∀ v ∈ t, ¬ (primeFactorGraph N).Adj u v := by
  rintro ⟨s, t, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hcov, hno⟩
  have hmem_p : ∀ {m : Node N}, ¬ m.1.Prime → m ∈ s →
      ∀ {p : Node N}, p.1.Prime → p.1 ∣ m.1 → p ∈ s := by
    intro m hm hms p hp hdvd
    have hadj := (primeFactorGraph_adj_of_prime_composite hp hm hdvd).symm
    exact (hcov.symm ▸ Set.mem_univ p : p ∈ s ∪ t).elim id fun hpt ↦ (hno m hms p hpt hadj).elim
  have hmem_m : ∀ {p : Node N}, p.1.Prime → p ∈ s →
      ∀ {m : Node N}, ¬ m.1.Prime → p.1 ∣ m.1 → m ∈ s := by
    intro p hp hps m hm hdvd
    have hadj := primeFactorGraph_adj_of_prime_composite hp hm hdvd
    exact (hcov.symm ▸ Set.mem_univ m : m ∈ s ∪ t).elim id fun hmt ↦ (hno p hps m hmt hadj).elim
  let n2 : Node N := ⟨2, (prime_mem_primeFactorNodes_iff Nat.prime_two).mpr (by omega)⟩
  have hn2_in_s : n2 ∈ s := by
    by_cases hu : u₀.1.Prime
    · have h2u : 2 * u₀.1 ≤ N := (prime_mem_primeFactorNodes_iff hu).mp u₀.2
      have hnp := mul_two_not_prime_of_two_le hu.two_le
      let m : Node N := ⟨2 * u₀.1,
        (composite_mem_primeFactorNodes_iff (by have := hu.two_le; omega) hnp).mpr h2u⟩
      have hms : m ∈ s := hmem_m hu hu₀ hnp (dvd_mul_left u₀.1 2)
      exact hmem_p hnp hms Nat.prime_two (dvd_mul_right 2 u₀.1)
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (val_node_ne_one u₀)
      have hp_mem := primeFactor_mem_primeFactorNodes_of_not_prime hu
        (Nat.mem_primeFactors.mpr ⟨hp, hdvd, val_node_ne_zero u₀⟩)
      have h2p : 2 * p ≤ N := (prime_mem_primeFactorNodes_iff hp).mp hp_mem
      have hnp := mul_two_not_prime_of_two_le hp.two_le
      let m : Node N := ⟨2 * p,
        (composite_mem_primeFactorNodes_iff (by have := hp.two_le; omega) hnp).mpr h2p⟩
      have hps : (⟨p, hp_mem⟩ : Node N) ∈ s := hmem_p hu hu₀ hp hdvd
      have hms : m ∈ s := hmem_m hp hps hnp (dvd_mul_left p 2)
      exact hmem_p hnp hms Nat.prime_two (dvd_mul_right 2 p)
  by_cases hv : v₀.1.Prime
  · have h2v : 2 * v₀.1 ≤ N := (prime_mem_primeFactorNodes_iff hv).mp v₀.2
    have hnp := mul_two_not_prime_of_two_le hv.two_le
    let m : Node N := ⟨2 * v₀.1,
      (composite_mem_primeFactorNodes_iff (by have := hv.two_le; omega) hnp).mpr h2v⟩
    have hms : m ∈ s := hmem_m Nat.prime_two hn2_in_s hnp (dvd_mul_right 2 v₀.1)
    exact hno m hms v₀ hv₀
      (primeFactorGraph_adj_of_prime_composite hv hnp (dvd_mul_left v₀.1 2)).symm
  · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (val_node_ne_one v₀)
    have hp_mem := primeFactor_mem_primeFactorNodes_of_not_prime hv
      (Nat.mem_primeFactors.mpr ⟨hp, hdvd, val_node_ne_zero v₀⟩)
    have h2p : 2 * p ≤ N := (prime_mem_primeFactorNodes_iff hp).mp hp_mem
    have hnp := mul_two_not_prime_of_two_le hp.two_le
    let m : Node N := ⟨2 * p,
      (composite_mem_primeFactorNodes_iff (by have := hp.two_le; omega) hnp).mpr h2p⟩
    have hms : m ∈ s := hmem_m Nat.prime_two hn2_in_s hnp (dvd_mul_right 2 p)
    have hps : (⟨p, hp_mem⟩ : Node N) ∈ s := hmem_p hnp hms hp (dvd_mul_left p 2)
    exact hno ⟨p, hp_mem⟩ hps v₀ hv₀ (primeFactorGraph_adj_of_prime_composite hp hv hdvd)

/-! ### 3. Edge Weights -/

/-- Normalized prime-multiplicity weight on unordered pairs of natural numbers: for a prime $p$
dividing a composite integer $m \ge 2$, the weight of $\{p, m\}$ is the $p$-adic valuation
`m.factorization p` divided by the total prime-factor multiplicity
`∑ q ∈ m.primeFactors, m.factorization q`, and `0` otherwise. -/
noncomputable def edgeWeight (u v : ℕ) : ℝ :=
  if u.Prime ∧ 2 ≤ v ∧ ¬ v.Prime ∧ u ∣ v then
    (v.factorization u : ℝ) / (∑ q ∈ v.primeFactors, (v.factorization q : ℝ))
  else if v.Prime ∧ 2 ≤ u ∧ ¬ u.Prime ∧ v ∣ u then
    (u.factorization v : ℝ) / (∑ q ∈ u.primeFactors, (u.factorization q : ℝ))
  else
    0

/-- Unfolding lemma for `edgeWeight`. -/
lemma edgeWeight_def (u v : ℕ) :
    edgeWeight u v =
      if u.Prime ∧ 2 ≤ v ∧ ¬ v.Prime ∧ u ∣ v then
        (v.factorization u : ℝ) / (∑ q ∈ v.primeFactors, (v.factorization q : ℝ))
      else if v.Prime ∧ 2 ≤ u ∧ ¬ u.Prime ∧ v ∣ u then
        (u.factorization v : ℝ) / (∑ q ∈ u.primeFactors, (u.factorization q : ℝ))
      else
        0 :=
  rfl

/-- Symmetry of `edgeWeight`. -/
lemma edgeWeight_comm (u v : ℕ) : edgeWeight u v = edgeWeight v u := by
  rw [edgeWeight_def, edgeWeight_def]
  split_ifs with h1 h2
  · exact absurd h2.1 h1.2.2.1
  · rfl
  · rfl
  · rfl

/-- Evaluation of `edgeWeight p m` when `p` is a prime dividing a composite `m ≥ 2`. -/
lemma edgeWeight_of_prime_dvd_composite {p m : ℕ}
    (hp : p.Prime) (hm2 : 2 ≤ m) (hnp : ¬ m.Prime) (hdvd : p ∣ m) :
    edgeWeight p m =
      (m.factorization p : ℝ) / (∑ q ∈ m.primeFactors, (m.factorization q : ℝ)) := by
  rw [edgeWeight_def]
  split_ifs with h1
  · rfl
  · exact absurd ⟨hp, hm2, hnp, hdvd⟩ h1
  · exact absurd ⟨hp, hm2, hnp, hdvd⟩ h1

private lemma sum_factorization_pos_of_two_le {m : ℕ} (hm2 : 2 ≤ m) :
    0 < ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) := by
  have hm1 : m ≠ 1 := by omega
  have hm0 : m ≠ 0 := by omega
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hm1
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩
  have hpos_p : (0 : ℝ) < (m.factorization p : ℝ) := by
    exact_mod_cast hp.factorization_pos_of_dvd hm0 hdvd
  exact lt_of_lt_of_le hpos_p
    (Finset.single_le_sum (fun q _ ↦ Nat.cast_nonneg (m.factorization q)) hmem)

/-- Nonnegativity of `edgeWeight`. -/
lemma edgeWeight_nonneg (u v : ℕ) : 0 ≤ edgeWeight u v := by
  rw [edgeWeight_def]
  split_ifs with h1 h2
  · exact div_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · exact div_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · exact le_rfl

/-- `edgeWeight u v` is zero whenever `¬ primeFactorAdj u v`. -/
lemma edgeWeight_eq_zero_of_not_adj {u v : ℕ} (h : ¬ primeFactorAdj u v) :
    edgeWeight u v = 0 := by
  rw [primeFactorAdj_iff, not_or] at h
  rw [edgeWeight_def]
  split_ifs with h1 h2
  · exact absurd h1 h.1
  · exact absurd h2 h.2
  · rfl

/-- `edgeWeight u v` is strictly positive if and only if `primeFactorAdj u v`. -/
lemma edgeWeight_pos_iff {u v : ℕ} : 0 < edgeWeight u v ↔ primeFactorAdj u v := by
  constructor
  · intro hpos
    by_contra hna
    rw [edgeWeight_eq_zero_of_not_adj hna] at hpos
    exact lt_irrefl 0 hpos
  · rintro (⟨hu, hv2, hnv, hdvd⟩ | ⟨hv, hu2, hnu, hdvd⟩)
    · rw [edgeWeight_of_prime_dvd_composite hu hv2 hnv hdvd]
      have hv0 : v ≠ 0 := by omega
      have hnum : (0 : ℝ) < (v.factorization u : ℝ) := by
        exact_mod_cast hu.factorization_pos_of_dvd hv0 hdvd
      exact div_pos hnum (sum_factorization_pos_of_two_le hv2)
    · rw [edgeWeight_comm, edgeWeight_of_prime_dvd_composite hv hu2 hnu hdvd]
      have hu0 : u ≠ 0 := by omega
      have hnum : (0 : ℝ) < (u.factorization v : ℝ) := by
        exact_mod_cast hv.factorization_pos_of_dvd hu0 hdvd
      exact div_pos hnum (sum_factorization_pos_of_two_le hu2)

/-- Every edge weight is bounded above by `1`. -/
lemma edgeWeight_le_one (u v : ℕ) : edgeWeight u v ≤ 1 := by
  by_cases hadj : primeFactorAdj u v
  · rcases hadj with ⟨hu, hv2, hnv, hdvd⟩ | ⟨hv, hu2, hnu, hdvd⟩
    · rw [edgeWeight_of_prime_dvd_composite hu hv2 hnv hdvd]
      have hden := sum_factorization_pos_of_two_le hv2
      rw [div_le_one hden]
      have hmem : u ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hu, hdvd, by omega⟩
      exact Finset.single_le_sum (fun q _ ↦ Nat.cast_nonneg (v.factorization q)) hmem
    · rw [edgeWeight_comm, edgeWeight_of_prime_dvd_composite hv hu2 hnu hdvd]
      have hden := sum_factorization_pos_of_two_le hu2
      rw [div_le_one hden]
      have hmem : v ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hv, hdvd, by omega⟩
      exact Finset.single_le_sum (fun q _ ↦ Nat.cast_nonneg (u.factorization q)) hmem
  · rw [edgeWeight_eq_zero_of_not_adj hadj]
    exact zero_le_one

/-- Mapping `(primeFactorGraph N).neighborFinset m` by `Subtype.val` for a composite vertex `m`
yields `m.1.primeFactors`. -/
lemma map_val_neighborFinset_of_not_prime {N : ℕ} {m : Node N} (hm : ¬ m.1.Prime) :
    ((primeFactorGraph N).neighborFinset m).map (Function.Embedding.subtype _) =
      m.1.primeFactors := by
  ext p
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
    Subtype.exists, Nat.mem_primeFactors, ne_eq]
  constructor
  · rintro ⟨a, ha, hadj, rfl⟩
    rw [primeFactorGraph_adj_iff, primeFactorAdj_iff] at hadj
    rcases hadj with ⟨h1, _⟩ | ⟨h2, _, h3, h4⟩
    · exact absurd h1 hm
    · exact ⟨h2, h4, val_node_ne_zero m⟩
  · rintro ⟨hp, hdvd, _⟩
    have hp_mem : p ∈ primeFactorNodes N :=
      primeFactor_mem_primeFactorNodes_of_not_prime hm
        (Nat.mem_primeFactors.mpr ⟨hp, hdvd, val_node_ne_zero m⟩)
    refine ⟨p, hp_mem, ?_, rfl⟩
    exact (primeFactorGraph_adj_of_prime_composite (p := ⟨p, hp_mem⟩) (m := m) hp hm hdvd).symm

/-- For every composite vertex `m : Node N`, the sum of incident edge weights over its neighbors in
`primeFactorGraph N` equals `1`. -/
theorem sum_neighborFinset_edgeWeight_eq_one {N : ℕ} {m : Node N} (hm : ¬ m.1.Prime) :
    ∑ u ∈ (primeFactorGraph N).neighborFinset m, edgeWeight u.1 m.1 = 1 := by
  have hmap := map_val_neighborFinset_of_not_prime hm
  have hsum :
      ∑ u ∈ (primeFactorGraph N).neighborFinset m, edgeWeight u.1 m.1 =
        ∑ p ∈ m.1.primeFactors, edgeWeight p m.1 := by
    rw [← hmap, Finset.sum_map]
    rfl
  rw [hsum]
  have hm2 : 2 ≤ m.1 := two_le_val_node m
  have hcongr :
      ∑ p ∈ m.1.primeFactors, edgeWeight p m.1 =
        ∑ p ∈ m.1.primeFactors,
          (m.1.factorization p : ℝ) / (∑ q ∈ m.1.primeFactors, (m.1.factorization q : ℝ)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact edgeWeight_of_prime_dvd_composite
      (Nat.prime_of_mem_primeFactors hp) hm2 hm (Nat.dvd_of_mem_primeFactors hp)
  rw [hcongr, ← Finset.sum_div]
  exact div_self (sum_factorization_pos_of_two_le hm2).ne'

end Papers.arxiv_2610_33873
