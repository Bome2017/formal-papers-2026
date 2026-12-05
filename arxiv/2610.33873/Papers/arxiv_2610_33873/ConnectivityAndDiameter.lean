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

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2610_33873.BoundaryAndReduced
public import Papers.arxiv_2610_33873.PrimePrelims

import Mathlib.Tactic.Linarith

/-!
# Connectivity and Exact Diameters of $R'(N)$ and $R(N)$

This module establishes the connectivity of both the prime-factor network $R(N)$ and its reduced
sub-network $R'(N)$ for all $N \ge 4$, determines the sharp universal diameter bounds
$\mathrm{diam}(R'(N)) = 4 \iff N \ge 9$ and $\mathrm{diam}(R(N)) = 5 \iff N \ge 10 \land N \neq 21$,
and proves exact counterexamples in all excluded cases ($N \le 9$ and $N = 21$).

## Main declarations

- **Connectivity of $R'(N)$ and $R(N)$**:
  - `Papers.arxiv_2610_33873.edist_reducedGraph_le_four`,
    `Papers.arxiv_2610_33873.preconnected_reducedGraph`,
    `Papers.arxiv_2610_33873.connected_reducedGraph`,
    `Papers.arxiv_2610_33873.connected_reducedGraph_iff`: every pair of vertices in $R'(N)$ has
    distance at most $4$, so $R'(N)$ is connected if and only if $N \ge 4$.
  - `Papers.arxiv_2610_33873.edist_primeFactorGraph_le_five`,
    `Papers.arxiv_2610_33873.preconnected_primeFactorGraph`,
    `Papers.arxiv_2610_33873.connected_primeFactorGraph`,
    `Papers.arxiv_2610_33873.connected_primeFactorGraph_iff`: every pair of vertices in $R(N)$
    has distance at most $5$, so $R(N)$ is connected if and only if $N \ge 4$.
- **Exact diameter of $R'(N)$ and small-$N$ threshold**:
  - `Papers.arxiv_2610_33873.ediam_reducedGraph_le_four`,
    `Papers.arxiv_2610_33873.diam_reducedGraph_le_four`,
    `Papers.arxiv_2610_33873.diam_reducedGraph_eq_four`,
    `Papers.arxiv_2610_33873.diam_reducedGraph_eq_four_iff`,
    `Papers.arxiv_2610_33873.diam_reducedGraph_lt_four_of_le_eight`,
    `Papers.arxiv_2610_33873.diam_reducedGraph_eight`: exact diameter $4$ for $N \ge 9$ and
    sharpness counterexamples $\mathrm{diam}(R'(N)) \le 2$ for $N \le 8$.
- **Exact diameter of $R(N)$ and `N ≤ 9`, `N = 21` exceptions**:
  - `Papers.arxiv_2610_33873.ediam_primeFactorGraph_le_five`,
    `Papers.arxiv_2610_33873.diam_primeFactorGraph_le_five`,
    `Papers.arxiv_2610_33873.diam_primeFactorGraph_eq_five`,
    `Papers.arxiv_2610_33873.diam_primeFactorGraph_eq_five_iff`,
    `Papers.arxiv_2610_33873.diam_primeFactorGraph_lt_five_of_le_nine`,
    `Papers.arxiv_2610_33873.diam_primeFactorGraph_nine`,
    `Papers.arxiv_2610_33873.diam_primeFactorGraph_twenty_one`: exact diameter $5$ for
    $N \ge 10$ with $N \neq 21$, and exact diameter $< 5$ counterexamples for $N \le 9$ and
    $N = 21$ (specifically $\mathrm{diam}(R(9)) = \mathrm{diam}(R(21)) = 4$).

## Source correspondence

Corresponds to Carlos Daniel Tamayo-Castro, Aldo Ramirez-Arellano, and Juan Bory-Reyes,
*Exploring topological features of a complex network of prime factors and composite numbers*,
`arXiv:2610.33873v1` (`apssamp.tex`):

- **Section III.A, Theorem 4 (`\label{TheoConectNet}`, lines 234–260)**:
  `connected_reducedGraph`, `connected_primeFactorGraph`.
- **Section III.A, Theorem 5 (`\label{TheoDiam5}`, lines 282–302)**:
  `diam_primeFactorGraph_le_five`, `diam_primeFactorGraph_eq_five`,
  `diam_primeFactorGraph_eq_five_iff`.
- **Section III.A, Theorem 8 (lines 342–344)**:
  `diam_reducedGraph_le_four`, `diam_reducedGraph_eq_four`, `diam_reducedGraph_eq_four_iff`.

## Formalization Notes

- **Section III.A, Theorem 5 (`\label{TheoDiam5}`, lines 282–284 of `apssamp.tex`,
  `arXiv:2610.33873v1`)**: The statement claims $\mathrm{diam}(R(N)) = 5$ for every
  $N \in \mathbb{N}$. For $N \le 9$, the graph is either empty ($N \le 3$) or has diameter
  $\le 4$ (`diam_primeFactorGraph_lt_five_of_le_nine`, `diam_primeFactorGraph_nine`). Crucially,
  even for $N = 21 \ge 10$ (matching the missing prime exception in Lemma 1), every composite
  $m \le 21$ has least prime factor $2$ or $3$ and $3 \cdot 7 = 21$, giving
  $\mathrm{diam}(R(21)) = 4 < 5$ (`diam_primeFactorGraph_twenty_one`). The sharp equivalence
  is $\mathrm{diam}(R(N)) = 5 \iff N \ge 10 \land N \neq 21$ (`diam_primeFactorGraph_eq_five_iff`).
- **Section III.A, Theorem 8 (lines 342–344 of `apssamp.tex`, `arXiv:2610.33873v1`)**:
  The statement claims $\mathrm{diam}(R'(N)) = 4$ unconditionally in $N$ (as noted informally in
  the abstract for "large enough" $N$). For $N \le 8$, $9 \notin V(R'(N))$ and every composite
  $m \le 8$ is divisible by $2$, yielding $\mathrm{diam}(R'(N)) \le 2 < 4$
  (`diam_reducedGraph_lt_four_of_le_eight`, `diam_reducedGraph_eight`). The sharp equivalence is
  $\mathrm{diam}(R'(N)) = 4 \iff N \ge 9$ (`diam_reducedGraph_eq_four_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2610_33873

/-! ### 1. Connectivity and Diameter Upper Bounds for $R'(N)$ and $R(N)$ -/

private lemma exists_walk_to_reduced_prime {N : ℕ} (u : ReducedNode N) :
    ∃ p : ReducedNode N, p.1.Prime ∧ (reducedGraph N).edist u p ≤ 1 := by
  by_cases hu : u.1.Prime
  · exact ⟨u, hu, by simp⟩
  · let p : ReducedNode N := ⟨u.1.minFac, minFac_mem_reducedNodes_of_not_prime hu⟩
    have hp : p.1.Prime := Nat.minFac_prime (val_reducedNode_ne_one u)
    have hdvd : p.1 ∣ u.1 := Nat.minFac_dvd u.1
    have hadj : (reducedGraph N).Adj u p :=
      (reducedGraph_adj_of_prime_composite hp hu hdvd).symm
    exact ⟨p, hp, (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le⟩

private lemma edist_reducedGraph_primes_le_two {N : ℕ} {p q : ReducedNode N}
    (hp : p.1.Prime) (hq : q.1.Prime) : (reducedGraph N).edist p q ≤ 2 := by
  by_cases hpq : p = q
  · subst hpq
    simp
  · have hp_sq : p.1 ^ 2 ≤ N := (prime_mem_reducedNodes_iff hp).mp p.2
    have hq_sq : q.1 ^ 2 ≤ N := (prime_mem_reducedNodes_iff hq).mp q.2
    have hm_le : p.1 * q.1 ≤ N := by
      rcases le_total p.1 q.1 with hle | hle
      · have : p.1 * q.1 ≤ q.1 ^ 2 := by nlinarith
        exact this.trans hq_sq
      · have : p.1 * q.1 ≤ p.1 ^ 2 := by nlinarith
        exact this.trans hp_sq
    have hm2 : 2 ≤ p.1 * q.1 := by
      have := hp.two_le
      have := hq.two_le
      nlinarith
    have hm_np : ¬ (p.1 * q.1).Prime := by
      intro hpm
      rcases Nat.prime_mul_iff.mp hpm with ⟨_, hq1⟩ | ⟨_, hp1⟩
      · exact hq.ne_one hq1
      · exact hp.ne_one hp1
    let m : ReducedNode N := ⟨p.1 * q.1, (composite_mem_reducedNodes_iff hm2 hm_np).mpr hm_le⟩
    have hpm : (reducedGraph N).Adj p m := reducedGraph_adj_of_prime_composite hp hm_np
      (dvd_mul_right p.1 q.1)
    have hmq : (reducedGraph N).Adj m q := (reducedGraph_adj_of_prime_composite hq hm_np
      (dvd_mul_left q.1 p.1)).symm
    calc (reducedGraph N).edist p q
        ≤ (reducedGraph N).edist p m + (reducedGraph N).edist m q := SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hpm, SimpleGraph.edist_eq_one_iff_adj.mpr hmq]
      _ = 2 := rfl

/-- Every pair of vertices in the reduced sub-network $R'(N)$ has extended distance at most `4`. -/
theorem edist_reducedGraph_le_four {N : ℕ} (u v : ReducedNode N) :
    (reducedGraph N).edist u v ≤ 4 := by
  obtain ⟨p, hp, hup⟩ := exists_walk_to_reduced_prime u
  obtain ⟨q, hq, hvq⟩ := exists_walk_to_reduced_prime v
  have hpq : (reducedGraph N).edist p q ≤ 2 := edist_reducedGraph_primes_le_two hp hq
  have hqv : (reducedGraph N).edist q v ≤ 1 := by rwa [SimpleGraph.edist_comm]
  calc (reducedGraph N).edist u v
      ≤ (reducedGraph N).edist u p + (reducedGraph N).edist p v := SimpleGraph.edist_triangle
    _ ≤ (reducedGraph N).edist u p +
          ((reducedGraph N).edist p q + (reducedGraph N).edist q v) :=
        add_le_add le_rfl SimpleGraph.edist_triangle
    _ ≤ 1 + (2 + 1) := add_le_add hup (add_le_add hpq hqv)
    _ = 4 := rfl

/-- The reduced sub-network $R'(N)$ is preconnected for every $N \in \mathbb{N}$. -/
theorem preconnected_reducedGraph (N : ℕ) : (reducedGraph N).Preconnected := by
  intro u v
  exact SimpleGraph.reachable_of_edist_ne_top
    ((edist_reducedGraph_le_four u v).trans_lt (by decide : (4 : ℕ∞) < ⊤)).ne

/-- The reduced sub-network $R'(N)$ is connected for every $N \ge 4$. -/
theorem connected_reducedGraph {N : ℕ} (hN : 4 ≤ N) : (reducedGraph N).Connected := by
  have : Nonempty (ReducedNode N) := nonempty_reducedNode_iff.mpr hN
  exact ⟨preconnected_reducedGraph N⟩

/-- The reduced sub-network $R'(N)$ is connected if and only if $N \ge 4$. -/
theorem connected_reducedGraph_iff {N : ℕ} : (reducedGraph N).Connected ↔ 4 ≤ N :=
  ⟨fun h ↦ nonempty_reducedNode_iff.mp h.nonempty, connected_reducedGraph⟩

private lemma two_mem_primeFactorNodes_of_nonempty {N : ℕ} (u : Node N) :
    2 ∈ primeFactorNodes N := by
  have h4 : 4 ≤ N := nonempty_node_iff.mp ⟨u⟩
  exact (prime_mem_primeFactorNodes_iff Nat.prime_two).mpr (by omega)

private lemma edist_primeFactorGraph_node_to_two_le_three {N : ℕ} (u : Node N) :
    (primeFactorGraph N).edist u ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩ ≤ 3 := by
  let n2R : ReducedNode N := ⟨2, (prime_mem_reducedNodes_iff Nat.prime_two).mpr (by
    have h4 : 4 ≤ N := nonempty_node_iff.mp ⟨u⟩; omega)⟩
  have hn2_eq : reducedGraphEmbedding N n2R = ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩ := rfl
  by_cases hu : u.1 ∈ reducedNodes N
  · let uR : ReducedNode N := ⟨u.1, hu⟩
    obtain ⟨p, hp, hup⟩ := exists_walk_to_reduced_prime uR
    have hp2 : (reducedGraph N).edist p n2R ≤ 2 :=
      edist_reducedGraph_primes_le_two hp Nat.prime_two
    have huR_le : (reducedGraph N).edist uR n2R ≤ 3 :=
      calc (reducedGraph N).edist uR n2R
          ≤ (reducedGraph N).edist uR p + (reducedGraph N).edist p n2R :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + 2 := add_le_add hup hp2
        _ = 3 := rfl
    have hemb : (primeFactorGraph N).edist (reducedGraphEmbedding N uR)
        (reducedGraphEmbedding N n2R) ≤ (reducedGraph N).edist uR n2R :=
      (reducedGraphEmbedding N).toHom.edist_le uR n2R
    rw [hn2_eq] at hemb
    exact hemb.trans huR_le
  · have hmem := mem_primeFactorNodes_iff.mp u.2
    have hup : u.1.Prime := by
      by_contra hnp
      exact hu ((composite_mem_reducedNodes_iff hmem.1 hnp).mpr hmem.2.1)
    have h2u : 2 * u.1 ≤ N := hmem.2.2 hup
    have hnp_mul : ¬ (2 * u.1).Prime := by
      intro hpm
      rcases Nat.prime_mul_iff.mp hpm with ⟨_, hu1⟩ | ⟨h21, _⟩
      · exact hup.ne_one hu1
      · omega
    let m : Node N := ⟨2 * u.1, (composite_mem_primeFactorNodes_iff
      (by have := hup.two_le; omega) hnp_mul).mpr h2u⟩
    have hum : (primeFactorGraph N).Adj u m :=
      primeFactorGraph_adj_of_prime_composite hup hnp_mul (dvd_mul_left u.1 2)
    have hm2 : (primeFactorGraph N).Adj m ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩ :=
      (primeFactorGraph_adj_of_prime_composite Nat.prime_two hnp_mul (dvd_mul_right 2 u.1)).symm
    calc (primeFactorGraph N).edist u ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩
        ≤ (primeFactorGraph N).edist u m +
            (primeFactorGraph N).edist m ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩ :=
          SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hum, SimpleGraph.edist_eq_one_iff_adj.mpr hm2]
      _ ≤ 3 := by decide

private lemma edist_primeFactorGraph_node_to_two_le_two_of_not_reduced {N : ℕ} {u : Node N}
    (hu : u.1 ∉ reducedNodes N) :
    (primeFactorGraph N).edist u ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩ ≤ 2 := by
  have hmem := mem_primeFactorNodes_iff.mp u.2
  have hup : u.1.Prime := by
    by_contra hnp
    exact hu ((composite_mem_reducedNodes_iff hmem.1 hnp).mpr hmem.2.1)
  have h2u : 2 * u.1 ≤ N := hmem.2.2 hup
  have hnp_mul : ¬ (2 * u.1).Prime := by
    intro hpm
    rcases Nat.prime_mul_iff.mp hpm with ⟨_, hu1⟩ | ⟨h21, _⟩
    · exact hup.ne_one hu1
    · omega
  let m : Node N := ⟨2 * u.1, (composite_mem_primeFactorNodes_iff
    (by have := hup.two_le; omega) hnp_mul).mpr h2u⟩
  have hum : (primeFactorGraph N).Adj u m :=
    primeFactorGraph_adj_of_prime_composite hup hnp_mul (dvd_mul_left u.1 2)
  have hm2 : (primeFactorGraph N).Adj m ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩ :=
    (primeFactorGraph_adj_of_prime_composite Nat.prime_two hnp_mul (dvd_mul_right 2 u.1)).symm
  calc (primeFactorGraph N).edist u ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩
      ≤ (primeFactorGraph N).edist u m +
          (primeFactorGraph N).edist m ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩ :=
        SimpleGraph.edist_triangle
    _ = 1 + 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hum, SimpleGraph.edist_eq_one_iff_adj.mpr hm2]
    _ = 2 := rfl

/-- Every pair of vertices in the prime-factor network $R(N)$ has extended distance at most `5`. -/
theorem edist_primeFactorGraph_le_five {N : ℕ} (u v : Node N) :
    (primeFactorGraph N).edist u v ≤ 5 := by
  let n2 : Node N := ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩
  by_cases hu : u.1 ∈ reducedNodes N <;> by_cases hv : v.1 ∈ reducedNodes N
  · have hemb := (reducedGraphEmbedding N).toHom.edist_le ⟨u.1, hu⟩ ⟨v.1, hv⟩
    exact (hemb.trans (edist_reducedGraph_le_four ⟨u.1, hu⟩ ⟨v.1, hv⟩)).trans (by decide)
  · have hu2 : (primeFactorGraph N).edist u n2 ≤ 3 :=
      edist_primeFactorGraph_node_to_two_le_three u
    have h2v : (primeFactorGraph N).edist n2 v ≤ 2 := by
      rw [SimpleGraph.edist_comm]
      exact edist_primeFactorGraph_node_to_two_le_two_of_not_reduced hv
    calc (primeFactorGraph N).edist u v
        ≤ (primeFactorGraph N).edist u n2 + (primeFactorGraph N).edist n2 v :=
          SimpleGraph.edist_triangle
      _ ≤ 3 + 2 := add_le_add hu2 h2v
      _ = 5 := rfl
  · have hu2 : (primeFactorGraph N).edist u n2 ≤ 2 :=
      edist_primeFactorGraph_node_to_two_le_two_of_not_reduced hu
    have h2v : (primeFactorGraph N).edist n2 v ≤ 3 := by
      rw [SimpleGraph.edist_comm]
      exact edist_primeFactorGraph_node_to_two_le_three v
    calc (primeFactorGraph N).edist u v
        ≤ (primeFactorGraph N).edist u n2 + (primeFactorGraph N).edist n2 v :=
          SimpleGraph.edist_triangle
      _ ≤ 2 + 3 := add_le_add hu2 h2v
      _ = 5 := rfl
  · have hu2 : (primeFactorGraph N).edist u n2 ≤ 2 :=
      edist_primeFactorGraph_node_to_two_le_two_of_not_reduced hu
    have h2v : (primeFactorGraph N).edist n2 v ≤ 2 := by
      rw [SimpleGraph.edist_comm]
      exact edist_primeFactorGraph_node_to_two_le_two_of_not_reduced hv
    calc (primeFactorGraph N).edist u v
        ≤ (primeFactorGraph N).edist u n2 + (primeFactorGraph N).edist n2 v :=
          SimpleGraph.edist_triangle
      _ ≤ 2 + 2 := add_le_add hu2 h2v
      _ ≤ 5 := by decide

/-- The prime-factor network $R(N)$ is preconnected for every $N \in \mathbb{N}$. -/
theorem preconnected_primeFactorGraph (N : ℕ) : (primeFactorGraph N).Preconnected := by
  intro u v
  exact SimpleGraph.reachable_of_edist_ne_top
    ((edist_primeFactorGraph_le_five u v).trans_lt (by decide : (5 : ℕ∞) < ⊤)).ne

/-- The prime-factor network $R(N)$ is connected for every $N \ge 4$. -/
theorem connected_primeFactorGraph {N : ℕ} (hN : 4 ≤ N) : (primeFactorGraph N).Connected := by
  have : Nonempty (Node N) := nonempty_node_iff.mpr hN
  exact ⟨preconnected_primeFactorGraph N⟩

/-- The prime-factor network $R(N)$ is connected if and only if $N \ge 4$. -/
theorem connected_primeFactorGraph_iff {N : ℕ} : (primeFactorGraph N).Connected ↔ 4 ≤ N :=
  ⟨fun h ↦ nonempty_node_iff.mp h.nonempty, connected_primeFactorGraph⟩

/-- Extended diameter upper bound $\mathrm{ediam}(R'(N)) \le 4$ for every $N \in \mathbb{N}$. -/
theorem ediam_reducedGraph_le_four (N : ℕ) : (reducedGraph N).ediam ≤ 4 :=
  SimpleGraph.ediam_le_of_edist_le edist_reducedGraph_le_four

/-- Diameter upper bound $\mathrm{diam}(R'(N)) \le 4$ for every $N \in \mathbb{N}$. -/
theorem diam_reducedGraph_le_four (N : ℕ) : (reducedGraph N).diam ≤ 4 := by
  rw [SimpleGraph.diam]
  exact (ENat.toNat_le_toNat (ediam_reducedGraph_le_four N) (ENat.natCast_ne_top 4)).trans_eq
    (ENat.toNat_natCast 4)

/-- Extended diameter upper bound $\mathrm{ediam}(R(N)) \le 5$ for every $N \in \mathbb{N}$. -/
theorem ediam_primeFactorGraph_le_five (N : ℕ) : (primeFactorGraph N).ediam ≤ 5 :=
  SimpleGraph.ediam_le_of_edist_le edist_primeFactorGraph_le_five

/-- Diameter upper bound $\mathrm{diam}(R(N)) \le 5$ for every $N \in \mathbb{N}$. -/
theorem diam_primeFactorGraph_le_five (N : ℕ) : (primeFactorGraph N).diam ≤ 5 := by
  rw [SimpleGraph.diam]
  exact (ENat.toNat_le_toNat (ediam_primeFactorGraph_le_five N) (ENat.natCast_ne_top 5)).trans_eq
    (ENat.toNat_natCast 5)

/-! ### 2. Exact Diameter of $R'(N)$ and Small-$N$ Counterexamples -/

private lemma four_le_length_walk_four_nine {V : Type*} {val : V → ℕ} {G : SimpleGraph V}
    (hadj : ∀ u v, G.Adj u v ↔ primeFactorAdj (val u) (val v))
    {u v : V} (hu : val u = 4) (hv : val v = 9) (w : G.Walk u v) :
    4 ≤ w.length := by
  cases w with
  | nil => omega
  | @cons _ x _ hux w1 =>
    have hux' := (hadj u x).mp hux
    rw [primeFactorAdj_iff, hu] at hux'
    have hxp : (val x).Prime ∧ val x ∣ 4 := by
      rcases hux' with ⟨h4p, _⟩ | ⟨hx_p, _, _, hxdvd⟩
      · exact absurd h4p (by decide)
      · exact ⟨hx_p, hxdvd⟩
    cases w1 with
    | nil =>
      rw [hv] at hxp
      exact absurd hxp.1 (by decide)
    | @cons _ y _ hxy w2 =>
      have hxy' := (hadj x y).mp hxy
      rw [primeFactorAdj_iff] at hxy'
      have hy_np : ¬ (val y).Prime ∧ val x ∣ val y := by
        rcases hxy' with ⟨_, _, hynp, hdvd⟩ | ⟨_, _, hxnp, _⟩
        · exact ⟨hynp, hdvd⟩
        · exact absurd hxp.1 hxnp
      cases w2 with
      | nil =>
        rw [hv] at hy_np
        have hgcd : val x ∣ Nat.gcd 4 9 := Nat.dvd_gcd hxp.2 hy_np.2
        have hgcd1 : Nat.gcd 4 9 = 1 := by decide
        rw [hgcd1, Nat.dvd_one] at hgcd
        exact absurd hgcd hxp.1.ne_one
      | @cons _ z _ hyz w3 =>
        have hyz' := (hadj y z).mp hyz
        rw [primeFactorAdj_iff] at hyz'
        have hz_p : (val z).Prime := by
          rcases hyz' with ⟨hyp, _⟩ | ⟨hzp, _⟩
          · exact absurd hyp hy_np.1
          · exact hzp
        cases w3 with
        | nil =>
          rw [hv] at hz_p
          exact absurd hz_p (by decide)
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons]
          omega

private lemma diam_eq_of_edist_eq {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (hk : G.ediam ≤ k) {u v : V} (hlb : (k : ℕ∞) ≤ G.edist u v) : G.diam = k := by
  have heq : G.ediam = k := le_antisymm hk (hlb.trans SimpleGraph.edist_le_ediam)
  rw [SimpleGraph.diam, heq, ENat.toNat_natCast]

private lemma coe_le_edist_of_forall_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) (k : ℕ) (hk : ∀ w : G.Walk u v, k ≤ w.length) :
    (k : ℕ∞) ≤ G.edist u v := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
  rw [← hw]
  exact_mod_cast hk w

/-- Exact minimal diameter theorem for $R'(N)$: $\mathrm{diam}(R'(N)) = 4$ for every $N \ge 9$. -/
theorem diam_reducedGraph_eq_four {N : ℕ} (hN : 9 ≤ N) : (reducedGraph N).diam = 4 := by
  have h4 : 4 ∈ reducedNodes N :=
    (composite_mem_reducedNodes_iff (by decide) (by decide)).mpr (by omega)
  have h9 : 9 ∈ reducedNodes N :=
    (composite_mem_reducedNodes_iff (by decide) (by decide)).mpr hN
  refine diam_eq_of_edist_eq (reducedGraph N) 4 (ediam_reducedGraph_le_four N)
    (u := ⟨4, h4⟩) (v := ⟨9, h9⟩) ?_
  refine coe_le_edist_of_forall_walk (preconnected_reducedGraph N ⟨4, h4⟩ ⟨9, h9⟩) 4 fun w ↦ ?_
  exact four_le_length_walk_four_nine (fun _ _ ↦ reducedGraph_adj_iff) rfl rfl w

private lemma edist_reducedGraph_le_two_of_le_eight {N : ℕ} (hN : N ≤ 8)
    (u v : ReducedNode N) : (reducedGraph N).edist u v ≤ 2 := by
  have h4 : 4 ≤ N := nonempty_reducedNode_iff.mp ⟨u⟩
  let n2 : ReducedNode N := ⟨2, (prime_mem_reducedNodes_iff Nat.prime_two).mpr (by omega)⟩
  have hto2 : ∀ x : ReducedNode N, (reducedGraph N).edist x n2 ≤ 1 := by
    intro x
    by_cases hx : x.1.Prime
    · have hxsq : x.1 ^ 2 ≤ N := (prime_mem_reducedNodes_iff hx).mp x.2
      have hx2 : x.1 = 2 := by
        have := hx.two_le
        nlinarith
      have hxeq : x = n2 := Subtype.ext hx2
      subst hxeq
      simp
    · have hle := val_reducedNode_le x
      have hmin_p : x.1.minFac.Prime := Nat.minFac_prime (val_reducedNode_ne_one x)
      have hmin_sq : x.1.minFac ^ 2 ≤ x.1 :=
        Nat.minFac_sq_le_self (by have := two_le_val_reducedNode x; omega) hx
      have hmin2 : x.1.minFac = 2 := by
        have := hmin_p.two_le
        nlinarith
      have h2dvd : 2 ∣ x.1 := hmin2 ▸ Nat.minFac_dvd x.1
      have hadj : (reducedGraph N).Adj x n2 :=
        (reducedGraph_adj_of_prime_composite Nat.prime_two hx h2dvd).symm
      exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
  calc (reducedGraph N).edist u v
      ≤ (reducedGraph N).edist u n2 + (reducedGraph N).edist n2 v := SimpleGraph.edist_triangle
    _ ≤ 1 + 1 := add_le_add (hto2 u) (by rw [SimpleGraph.edist_comm]; exact hto2 v)
    _ = 2 := rfl

/-- Counterexample bound for $R'(N)$ when $N \le 8$: $\mathrm{diam}(R'(N)) \le 2 < 4$. -/
theorem diam_reducedGraph_lt_four_of_le_eight {N : ℕ} (hN : N ≤ 8) :
    (reducedGraph N).diam < 4 := by
  have hed : (reducedGraph N).ediam ≤ 2 :=
    SimpleGraph.ediam_le_of_edist_le (edist_reducedGraph_le_two_of_le_eight hN)
  have hd : (reducedGraph N).diam ≤ 2 := by
    rw [SimpleGraph.diam]
    exact (ENat.toNat_le_toNat hed (ENat.natCast_ne_top 2)).trans_eq (ENat.toNat_natCast 2)
  omega

/-- Concrete counterexample for $R'(8)$: $\mathrm{diam}(R'(8)) = 2 \neq 4$. -/
theorem diam_reducedGraph_eight : (reducedGraph 8).diam = 2 := by
  have h4 : 4 ∈ reducedNodes 8 :=
    (composite_mem_reducedNodes_iff (by decide) (by decide)).mpr (by decide)
  have h8 : 8 ∈ reducedNodes 8 :=
    (composite_mem_reducedNodes_iff (by decide) (by decide)).mpr (by decide)
  have hed : (reducedGraph 8).ediam ≤ 2 :=
    SimpleGraph.ediam_le_of_edist_le (edist_reducedGraph_le_two_of_le_eight (by decide))
  refine diam_eq_of_edist_eq (reducedGraph 8) 2 hed (u := ⟨4, h4⟩) (v := ⟨8, h8⟩) ?_
  refine coe_le_edist_of_forall_walk (preconnected_reducedGraph 8 ⟨4, h4⟩ ⟨8, h8⟩) 2 fun w ↦ ?_
  cases w with
  | @cons _ x _ hux w1 =>
    cases w1 with
    | nil =>
      rw [reducedGraph_adj_iff, primeFactorAdj_iff] at hux
      rcases hux with ⟨h4p, _⟩ | ⟨h8p, _⟩
      · exact absurd h4p (by decide : ¬ (4 : ℕ).Prime)
      · exact absurd h8p (by decide : ¬ (8 : ℕ).Prime)
    | cons _ _ =>
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Exact threshold characterization for Theorem 8: $\mathrm{diam}(R'(N)) = 4 \iff 9 \le N$. -/
theorem diam_reducedGraph_eq_four_iff {N : ℕ} : (reducedGraph N).diam = 4 ↔ 9 ≤ N := by
  refine ⟨fun h ↦ ?_, diam_reducedGraph_eq_four⟩
  by_contra hlt
  exact absurd h (diam_reducedGraph_lt_four_of_le_eight (by omega)).ne

/-! ### 3. Exact Diameter of $R(N)$ and Exceptions at `N ≤ 9` and `N = 21` -/

private lemma unique_composite_neighbor_of_prime_in_interval {N p : ℕ} (hp : p.Prime)
    (h3p : N < 3 * p) (h2p : 2 * p ≤ N) {x : Node N}
    (hadj : (primeFactorGraph N).Adj ⟨p, (prime_mem_primeFactorNodes_iff hp).mpr h2p⟩ x) :
    x.1 = 2 * p := by
  rw [primeFactorGraph_adj_iff, primeFactorAdj_iff] at hadj
  rcases hadj with ⟨_, hx2, hxnp, hdvd⟩ | ⟨_, _, hpnp, _⟩
  · rcases hdvd with ⟨k, hk⟩
    dsimp only at hk
    have hxN : x.1 ≤ N := val_node_le x
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have hk1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; exact hxnp (hk ▸ hp)
    have hkp : k * p < 3 * p := by rw [mul_comm] at hk; omega
    have hk3 : k < 3 := (Nat.mul_lt_mul_right hp.pos).mp hkp
    have hk2 : k = 2 := by omega
    rw [hk, hk2, mul_comm]
  · exact absurd hp hpnp

private lemma five_le_length_walk_prime_to_nine {N p : ℕ} (hp : p.Prime)
    (h3p : N < 3 * p) (h2p : 2 * p ≤ N) {u v : Node N} (hu : u.1 = p) (hv : v.1 = 9)
    (w : (primeFactorGraph N).Walk u v) :
    5 ≤ w.length := by
  have hu_eq : u = ⟨p, (prime_mem_primeFactorNodes_iff hp).mpr h2p⟩ := Subtype.ext hu
  cases w with
  | nil =>
    rw [hu] at hv
    subst hv
    exact absurd hp (by decide : ¬ (9 : ℕ).Prime)
  | @cons _ x _ hux w1 =>
    have hux' : (primeFactorGraph N).Adj ⟨p, (prime_mem_primeFactorNodes_iff hp).mpr h2p⟩ x :=
      hu_eq ▸ hux
    have hx_eq : x.1 = 2 * p :=
      unique_composite_neighbor_of_prime_in_interval hp h3p h2p hux'
    cases w1 with
    | nil => omega
    | @cons _ y _ hxy w2 =>
      have hxy' := primeFactorGraph_adj_iff.mp hxy
      rw [primeFactorAdj_iff, hx_eq] at hxy'
      have hy_spec : y.1.Prime ∧ y.1 ∣ 2 * p := by
        rcases hxy' with ⟨h2pp, _⟩ | ⟨hyp, _, _, hdvd⟩
        · have : (2 * p).Prime := h2pp
          rcases Nat.prime_mul_iff.mp this with ⟨_, hp1⟩ | ⟨_, h21⟩
          · exact absurd hp1 hp.ne_one
          · omega
        · exact ⟨hyp, hdvd⟩
      have hy_cases : y.1 = 2 ∨ y.1 = p := by
        rcases hy_spec.1.dvd_mul.mp hy_spec.2 with h2 | hp'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hy_spec.1 Nat.prime_two).mp h2)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hy_spec.1 hp).mp hp')
      rcases hy_cases with hy2 | hyp
      · cases w2 with
        | nil => omega
        | @cons _ z _ hyz w3 =>
          have hyz' := primeFactorGraph_adj_iff.mp hyz
          rw [primeFactorAdj_iff, hy2] at hyz'
          have hz_spec : ¬ z.1.Prime ∧ 2 ∣ z.1 := by
            rcases hyz' with ⟨_, _, hznp, hdvd⟩ | ⟨_, _, h2np, _⟩
            · exact ⟨hznp, hdvd⟩
            · exact absurd Nat.prime_two h2np
          cases w3 with
          | nil =>
            rw [hv] at hz_spec
            omega
          | @cons _ t _ hzt w4 =>
            have hzt' := primeFactorGraph_adj_iff.mp hzt
            rw [primeFactorAdj_iff] at hzt'
            have htp : t.1.Prime := by
              rcases hzt' with ⟨hzp, _⟩ | ⟨htp, _⟩
              · exact absurd hzp hz_spec.1
              · exact htp
            cases w4 with
            | nil =>
              rw [hv] at htp
              exact absurd htp (by decide : ¬ (9 : ℕ).Prime)
            | cons _ _ =>
              simp only [SimpleGraph.Walk.length_cons]
              omega
      · have hy_eq : y = ⟨p, (prime_mem_primeFactorNodes_iff hp).mpr h2p⟩ := Subtype.ext hyp
        cases w2 with
        | nil =>
          rw [hv] at hyp
          subst hyp
          exact absurd hp (by decide : ¬ (9 : ℕ).Prime)
        | @cons _ z _ hyz w3 =>
          have hyz' : (primeFactorGraph N).Adj
              ⟨p, (prime_mem_primeFactorNodes_iff hp).mpr h2p⟩ z := hy_eq ▸ hyz
          have hz_eq : z.1 = 2 * p :=
            unique_composite_neighbor_of_prime_in_interval hp h3p h2p hyz'
          cases w3 with
          | nil => omega
          | @cons _ t _ hzt w4 =>
            have hzt' := primeFactorGraph_adj_iff.mp hzt
            rw [primeFactorAdj_iff, hz_eq] at hzt'
            have htp : t.1.Prime := by
              rcases hzt' with ⟨h2pp, _⟩ | ⟨htp, _⟩
              · rcases Nat.prime_mul_iff.mp h2pp with ⟨_, hp1⟩ | ⟨_, h21⟩
                · exact absurd hp1 hp.ne_one
                · omega
              · exact htp
            cases w4 with
            | nil =>
              rw [hv] at htp
              exact absurd htp (by decide : ¬ (9 : ℕ).Prime)
            | cons _ _ =>
              simp only [SimpleGraph.Walk.length_cons]
              omega

/-- Exact diameter theorem for $R(N)$: $\mathrm{diam}(R(N)) = 5$ for every $N \ge 10$ with
$N \neq 21$. -/
theorem diam_primeFactorGraph_eq_five {N : ℕ} (hN10 : 10 ≤ N) (hN21 : N ≠ 21) :
    (primeFactorGraph N).diam = 5 := by
  obtain ⟨p, hp, h3p, h2p⟩ := exists_prime_in_interval (by omega) (by omega) hN21
  have h3N : N < 3 * p := by
    have : (N : ℝ) < 3 * (p : ℝ) := by linarith
    exact_mod_cast this
  have h2N : 2 * p ≤ N := by
    have : 2 * (p : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hp_mem : p ∈ primeFactorNodes N := (prime_mem_primeFactorNodes_iff hp).mpr h2N
  have h9_mem : 9 ∈ primeFactorNodes N :=
    (composite_mem_reducedNodes_iff (by decide) (by decide) |> fun h ↦
      reducedNodes_subset_primeFactorNodes N (h.mpr (by omega)))
  refine diam_eq_of_edist_eq (primeFactorGraph N) 5 (ediam_primeFactorGraph_le_five N)
    (u := ⟨p, hp_mem⟩) (v := ⟨9, h9_mem⟩) ?_
  refine coe_le_edist_of_forall_walk
    (preconnected_primeFactorGraph N ⟨p, hp_mem⟩ ⟨9, h9_mem⟩) 5 fun w ↦ ?_
  exact five_le_length_walk_prime_to_nine hp h3N h2N rfl rfl w

private lemma edist_primeFactorGraph_le_three_of_le_eight {N : ℕ} (hN : N ≤ 8)
    (u v : Node N) : (primeFactorGraph N).edist u v ≤ 3 := by
  let n2 : Node N := ⟨2, two_mem_primeFactorNodes_of_nonempty u⟩
  have hcomp_to_two : ∀ x : Node N, ¬ x.1.Prime → (primeFactorGraph N).edist x n2 ≤ 1 := by
    intro x hnp
    have hle := val_node_le x
    have h2x := two_le_val_node x
    have h2dvd : 2 ∣ x.1 := by
      have : x.1 = 4 ∨ x.1 = 6 ∨ x.1 = 8 := by
        rcases eq_or_lt_of_le h2x with h2eq | h3
        · exact absurd (h2eq ▸ Nat.prime_two) hnp
        have h3n : x.1 ≠ 3 := fun heq ↦ hnp (heq ▸ Nat.prime_three)
        have h5n : x.1 ≠ 5 := fun heq ↦ hnp (heq ▸ by decide)
        have h7n : x.1 ≠ 7 := fun heq ↦ hnp (heq ▸ by decide)
        omega
      omega
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr
      (primeFactorGraph_adj_of_prime_composite Nat.prime_two hnp h2dvd).symm).le
  have hprime_to_two : ∀ x : Node N, x.1.Prime →
      x = n2 ∨ (primeFactorGraph N).edist x n2 ≤ 2 := by
    intro x hx
    by_cases hx2 : x.1 = 2
    · exact Or.inl (Subtype.ext hx2)
    · exact Or.inr (by
        have h2x := hx.two_le
        have h2mul := (prime_mem_primeFactorNodes_iff hx).mp x.2
        have hx4 : x.1 ≠ 4 := fun h ↦ absurd (h ▸ hx) (by decide)
        have hx3 : x.1 = 3 := by omega
        have h6_np : ¬ (6 : ℕ).Prime := by decide
        have h6_mem : 6 ∈ primeFactorNodes N :=
          (composite_mem_reducedNodes_iff (by decide) h6_np |> fun hh ↦
            reducedNodes_subset_primeFactorNodes N (hh.mpr (by omega)))
        let n6 : Node N := ⟨6, h6_mem⟩
        have h3dvd6 : x.1 ∣ n6.1 := by
          change x.1 ∣ 6
          rw [hx3]
          decide
        have hx6 : (primeFactorGraph N).Adj x n6 :=
          primeFactorGraph_adj_of_prime_composite hx h6_np h3dvd6
        have h62 : (primeFactorGraph N).Adj n6 n2 :=
          (primeFactorGraph_adj_of_prime_composite Nat.prime_two h6_np
            (by decide : 2 ∣ 6)).symm
        calc (primeFactorGraph N).edist x n2
            ≤ (primeFactorGraph N).edist x n6 + (primeFactorGraph N).edist n6 n2 :=
              SimpleGraph.edist_triangle
          _ = 1 + 1 := by
              rw [SimpleGraph.edist_eq_one_iff_adj.mpr hx6,
                SimpleGraph.edist_eq_one_iff_adj.mpr h62]
          _ = 2 := rfl)
  by_cases hu : u.1.Prime <;> by_cases hv : v.1.Prime
  · rcases hprime_to_two u hu with hu_eq | hu2 <;> rcases hprime_to_two v hv with hv_eq | hv2
    · rw [hu_eq, hv_eq]; simp
    · rw [hu_eq, SimpleGraph.edist_comm]; exact hv2.trans (by decide)
    · rw [hv_eq]; exact hu2.trans (by decide)
    · by_cases h2u : u.1 = 2
      · have hu_eq : u = n2 := Subtype.ext h2u
        rw [hu_eq, SimpleGraph.edist_comm]; exact hv2.trans (by decide)
      · by_cases h2v : v.1 = 2
        · have hv_eq : v = n2 := Subtype.ext h2v
          rw [hv_eq]; exact hu2.trans (by decide)
        · have hu_le := two_le_val_node u
          have hv_le := two_le_val_node v
          have hu2m := (prime_mem_primeFactorNodes_iff hu).mp u.2
          have hv2m := (prime_mem_primeFactorNodes_iff hv).mp v.2
          have hu4 : u.1 ≠ 4 := fun h ↦ absurd (h ▸ hu) (by decide)
          have hv4 : v.1 ≠ 4 := fun h ↦ absurd (h ▸ hv) (by decide)
          have huv : u = v := Subtype.ext (by omega)
          subst huv
          simp
  · have hv1 : (primeFactorGraph N).edist n2 v ≤ 1 := by
      rw [SimpleGraph.edist_comm]; exact hcomp_to_two v hv
    have hu2 : (primeFactorGraph N).edist u n2 ≤ 2 := by
      rcases hprime_to_two u hu with hu_eq | hle
      · rw [hu_eq]; simp
      · exact hle
    exact (SimpleGraph.edist_triangle).trans (add_le_add hu2 hv1)
  · have hu1 : (primeFactorGraph N).edist u n2 ≤ 1 := hcomp_to_two u hu
    have hv2 : (primeFactorGraph N).edist n2 v ≤ 2 := by
      rw [SimpleGraph.edist_comm]
      rcases hprime_to_two v hv with hv_eq | hle
      · rw [hv_eq]; simp
      · exact hle
    exact (SimpleGraph.edist_triangle).trans (add_le_add hu1 hv2)
  · have hu1 := hcomp_to_two u hu
    have hv1 : (primeFactorGraph N).edist n2 v ≤ 1 := by
      rw [SimpleGraph.edist_comm]; exact hcomp_to_two v hv
    exact (SimpleGraph.edist_triangle).trans ((add_le_add hu1 hv1).trans (by decide))

private lemma edist_primeFactorGraph_nine_le_four (u v : Node 9) :
    (primeFactorGraph 9).edist u v ≤ 4 := by
  have h2_mem : 2 ∈ primeFactorNodes 9 := by decide
  have h3_mem : 3 ∈ primeFactorNodes 9 := by decide
  have h6_mem : 6 ∈ primeFactorNodes 9 := by decide
  let n2 : Node 9 := ⟨2, h2_mem⟩
  let n3 : Node 9 := ⟨3, h3_mem⟩
  let n6 : Node 9 := ⟨6, h6_mem⟩
  have hn23 : (primeFactorGraph 9).edist n2 n3 ≤ 2 := by
    have h26 : (primeFactorGraph 9).Adj n2 n6 :=
      primeFactorGraph_adj_of_prime_composite Nat.prime_two
        (by decide : ¬ (6 : ℕ).Prime) (by decide : 2 ∣ 6)
    have h63 : (primeFactorGraph 9).Adj n6 n3 :=
      (primeFactorGraph_adj_of_prime_composite Nat.prime_three
        (by decide : ¬ (6 : ℕ).Prime) (by decide : 3 ∣ 6)).symm
    calc (primeFactorGraph 9).edist n2 n3
        ≤ (primeFactorGraph 9).edist n2 n6 + (primeFactorGraph 9).edist n6 n3 :=
          SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr h26,
            SimpleGraph.edist_eq_one_iff_adj.mpr h63]
      _ = 2 := rfl
  have hsplit : ∀ x : Node 9,
      (primeFactorGraph 9).edist x n2 ≤ 3 ∧
        (x.1 = 9 → (primeFactorGraph 9).edist x n3 ≤ 1) ∧
        (x.1 ≠ 9 → (primeFactorGraph 9).edist x n2 ≤ 1 ∨ (primeFactorGraph 9).edist x n3 = 0) := by
    intro x
    have hx_bounds := mem_primeFactorNodes_iff.mp x.2
    have hx_cases : x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 6 ∨ x.1 = 8 ∨ x.1 = 9 := by
      have h5 : x.1 ≠ 5 := fun h ↦ by have := hx_bounds.2.2 (h ▸ by decide); omega
      have h7 : x.1 ≠ 7 := fun h ↦ by have := hx_bounds.2.2 (h ▸ by decide); omega
      omega
    rcases hx_cases with hx | hx | hx | hx | hx | hx
    · have : x = n2 := Subtype.ext hx
      subst this
      exact ⟨by simp, fun h ↦ by omega, fun _ ↦ Or.inl (by simp)⟩
    · have : x = n3 := Subtype.ext hx
      subst this
      refine ⟨?_, fun h ↦ by omega, fun _ ↦ Or.inr (by simp)⟩
      rw [SimpleGraph.edist_comm]
      exact hn23.trans (by decide)
    · have hadj : (primeFactorGraph 9).Adj x n2 :=
        (primeFactorGraph_adj_of_prime_composite Nat.prime_two
          (by rw [hx]; decide) (by rw [hx]; decide : 2 ∣ x.1)).symm
      have h1 := (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      exact ⟨h1.trans (by decide), fun h ↦ by omega, fun _ ↦ Or.inl h1⟩
    · have hadj : (primeFactorGraph 9).Adj x n2 :=
        (primeFactorGraph_adj_of_prime_composite Nat.prime_two
          (by rw [hx]; decide) (by rw [hx]; decide : 2 ∣ x.1)).symm
      have h1 := (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      exact ⟨h1.trans (by decide), fun h ↦ by omega, fun _ ↦ Or.inl h1⟩
    · have hadj : (primeFactorGraph 9).Adj x n2 :=
        (primeFactorGraph_adj_of_prime_composite Nat.prime_two
          (by rw [hx]; decide) (by rw [hx]; decide : 2 ∣ x.1)).symm
      have h1 := (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      exact ⟨h1.trans (by decide), fun h ↦ by omega, fun _ ↦ Or.inl h1⟩
    · have hadj : (primeFactorGraph 9).Adj x n3 :=
        (primeFactorGraph_adj_of_prime_composite Nat.prime_three
          (by rw [hx]; decide) (by rw [hx]; decide : 3 ∣ x.1)).symm
      have h1 := (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      refine ⟨?_, fun _ ↦ h1, fun hne ↦ absurd hx hne⟩
      calc (primeFactorGraph 9).edist x n2
          ≤ (primeFactorGraph 9).edist x n3 + (primeFactorGraph 9).edist n3 n2 :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + 2 := add_le_add h1 (by rw [SimpleGraph.edist_comm]; exact hn23)
        _ = 3 := rfl
  rcases eq_or_ne u.1 9 with hu9 | hu9 <;> rcases eq_or_ne v.1 9 with hv9 | hv9
  · have : u = v := Subtype.ext (by omega)
    subst this
    simp
  · have hu3 : (primeFactorGraph 9).edist u n3 ≤ 1 := (hsplit u).2.1 hu9
    rcases (hsplit v).2.2 hv9 with hv2 | hv3
    · have hv2' : (primeFactorGraph 9).edist n2 v ≤ 1 := by rwa [SimpleGraph.edist_comm]
      have hn32 : (primeFactorGraph 9).edist n3 n2 ≤ 2 := by
        rw [SimpleGraph.edist_comm]; exact hn23
      calc (primeFactorGraph 9).edist u v
          ≤ (primeFactorGraph 9).edist u n3 + (primeFactorGraph 9).edist n3 v :=
            SimpleGraph.edist_triangle
        _ ≤ (primeFactorGraph 9).edist u n3 +
              ((primeFactorGraph 9).edist n3 n2 + (primeFactorGraph 9).edist n2 v) :=
            add_le_add le_rfl SimpleGraph.edist_triangle
        _ ≤ 1 + (2 + 1) := add_le_add hu3 (add_le_add hn32 hv2')
        _ = 4 := rfl
    · have hv3' : (primeFactorGraph 9).edist n3 v = 0 := by rwa [SimpleGraph.edist_comm]
      calc (primeFactorGraph 9).edist u v
          ≤ (primeFactorGraph 9).edist u n3 + (primeFactorGraph 9).edist n3 v :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + 0 := add_le_add hu3 hv3'.le
        _ ≤ 4 := by decide
  · have hv3 : (primeFactorGraph 9).edist n3 v ≤ 1 := by
      rw [SimpleGraph.edist_comm]; exact (hsplit v).2.1 hv9
    rcases (hsplit u).2.2 hu9 with hu2 | hu3
    · calc (primeFactorGraph 9).edist u v
          ≤ (primeFactorGraph 9).edist u n2 + (primeFactorGraph 9).edist n2 v :=
            SimpleGraph.edist_triangle
        _ ≤ (primeFactorGraph 9).edist u n2 +
              ((primeFactorGraph 9).edist n2 n3 + (primeFactorGraph 9).edist n3 v) :=
            add_le_add le_rfl SimpleGraph.edist_triangle
        _ ≤ 1 + (2 + 1) := add_le_add hu2 (add_le_add hn23 hv3)
        _ = 4 := rfl
    · calc (primeFactorGraph 9).edist u v
          ≤ (primeFactorGraph 9).edist u n3 + (primeFactorGraph 9).edist n3 v :=
            SimpleGraph.edist_triangle
        _ ≤ 0 + 1 := add_le_add hu3.le hv3
        _ ≤ 4 := by decide
  · have hn32 : (primeFactorGraph 9).edist n3 n2 ≤ 2 := by
      rw [SimpleGraph.edist_comm]; exact hn23
    have hu2 : (primeFactorGraph 9).edist u n2 ≤ 2 := by
      rcases (hsplit u).2.2 hu9 with h | h
      · exact h.trans (by decide)
      · exact (SimpleGraph.edist_triangle).trans (add_le_add h.le hn32)
    have hv2 : (primeFactorGraph 9).edist n2 v ≤ 2 := by
      rw [SimpleGraph.edist_comm]
      rcases (hsplit v).2.2 hv9 with h | h
      · exact h.trans (by decide)
      · exact (SimpleGraph.edist_triangle).trans (add_le_add h.le hn32)
    calc (primeFactorGraph 9).edist u v
        ≤ (primeFactorGraph 9).edist u n2 + (primeFactorGraph 9).edist n2 v :=
          SimpleGraph.edist_triangle
      _ ≤ 2 + 2 := add_le_add hu2 hv2
      _ = 4 := rfl

private lemma edist_primeFactorGraph_twenty_one_le_four (u v : Node 21) :
    (primeFactorGraph 21).edist u v ≤ 4 := by
  have h2_mem : 2 ∈ primeFactorNodes 21 := by decide
  have h3_mem : 3 ∈ primeFactorNodes 21 := by decide
  have h6_mem : 6 ∈ primeFactorNodes 21 := by decide
  let n2 : Node 21 := ⟨2, h2_mem⟩
  let n3 : Node 21 := ⟨3, h3_mem⟩
  let n6 : Node 21 := ⟨6, h6_mem⟩
  have hn23 : (primeFactorGraph 21).edist n2 n3 ≤ 2 := by
    have h26 : (primeFactorGraph 21).Adj n2 n6 :=
      primeFactorGraph_adj_of_prime_composite Nat.prime_two
        (by decide : ¬ (6 : ℕ).Prime) (by decide : 2 ∣ 6)
    have h63 : (primeFactorGraph 21).Adj n6 n3 :=
      (primeFactorGraph_adj_of_prime_composite Nat.prime_three
        (by decide : ¬ (6 : ℕ).Prime) (by decide : 3 ∣ 6)).symm
    calc (primeFactorGraph 21).edist n2 n3
        ≤ (primeFactorGraph 21).edist n2 n6 + (primeFactorGraph 21).edist n6 n3 :=
          SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr h26,
            SimpleGraph.edist_eq_one_iff_adj.mpr h63]
      _ = 2 := rfl
  have hclassify : ∀ x : Node 21,
      ((primeFactorGraph 21).edist x n2 ≤ 1) ∨
        ((primeFactorGraph 21).edist x n3 ≤ 1) ∨
        ((primeFactorGraph 21).edist x n2 ≤ 2 ∧ (primeFactorGraph 21).edist x n3 ≤ 2) := by
    intro x
    by_cases hx : x.1.Prime
    · have h2x : 2 * x.1 ≤ 21 := (prime_mem_primeFactorNodes_iff hx).mp x.2
      have h3x : 3 * x.1 ≤ 21 := by
        have hx8 : x.1 ≠ 8 := fun h ↦ absurd (h ▸ hx) (by decide)
        have hx9 : x.1 ≠ 9 := fun h ↦ absurd (h ▸ hx) (by decide)
        have hx10 : x.1 ≠ 10 := fun h ↦ absurd (h ▸ hx) (by decide)
        omega
      have hnp2 : ¬ (2 * x.1).Prime := by
        intro hpm
        rcases Nat.prime_mul_iff.mp hpm with ⟨_, hx1⟩ | ⟨h21, _⟩
        · exact hx.ne_one hx1
        · omega
      have hnp3 : ¬ (3 * x.1).Prime := by
        intro hpm
        rcases Nat.prime_mul_iff.mp hpm with ⟨_, hx1⟩ | ⟨h31, _⟩
        · exact hx.ne_one hx1
        · omega
      let m2 : Node 21 := ⟨2 * x.1, (composite_mem_primeFactorNodes_iff
        (by have := hx.two_le; omega) hnp2).mpr h2x⟩
      let m3 : Node 21 := ⟨3 * x.1, (composite_mem_primeFactorNodes_iff
        (by have := hx.two_le; omega) hnp3).mpr h3x⟩
      have hx2 : (primeFactorGraph 21).edist x n2 ≤ 2 := by
        have ha : (primeFactorGraph 21).Adj x m2 :=
          primeFactorGraph_adj_of_prime_composite hx hnp2 (dvd_mul_left x.1 2)
        have hb : (primeFactorGraph 21).Adj m2 n2 :=
          (primeFactorGraph_adj_of_prime_composite Nat.prime_two hnp2 (dvd_mul_right 2 x.1)).symm
        calc (primeFactorGraph 21).edist x n2
            ≤ (primeFactorGraph 21).edist x m2 + (primeFactorGraph 21).edist m2 n2 :=
              SimpleGraph.edist_triangle
          _ = 1 + 1 := by
              rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha,
                SimpleGraph.edist_eq_one_iff_adj.mpr hb]
          _ = 2 := rfl
      have hx3 : (primeFactorGraph 21).edist x n3 ≤ 2 := by
        have ha : (primeFactorGraph 21).Adj x m3 :=
          primeFactorGraph_adj_of_prime_composite hx hnp3 (dvd_mul_left x.1 3)
        have hb : (primeFactorGraph 21).Adj m3 n3 :=
          (primeFactorGraph_adj_of_prime_composite Nat.prime_three hnp3 (dvd_mul_right 3 x.1)).symm
        calc (primeFactorGraph 21).edist x n3
            ≤ (primeFactorGraph 21).edist x m3 + (primeFactorGraph 21).edist m3 n3 :=
              SimpleGraph.edist_triangle
          _ = 1 + 1 := by
              rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha,
                SimpleGraph.edist_eq_one_iff_adj.mpr hb]
          _ = 2 := rfl
      exact Or.inr (Or.inr ⟨hx2, hx3⟩)
    · have hx21 := val_node_le x
      have hx2 := two_le_val_node x
      have hmin_p : x.1.minFac.Prime := Nat.minFac_prime (val_node_ne_one x)
      have hmin_sq : x.1.minFac ^ 2 ≤ x.1 := Nat.minFac_sq_le_self (by omega) hx
      have hmin_cases : x.1.minFac = 2 ∨ x.1.minFac = 3 := by
        have hlt5 : x.1.minFac < 5 := by
          by_contra hge
          have : 5 ≤ x.1.minFac := not_lt.mp hge
          nlinarith
        have := hmin_p.two_le
        have h4 : x.1.minFac ≠ 4 := fun h ↦ absurd (h ▸ hmin_p) (by decide)
        omega
      rcases hmin_cases with h2 | h3
      · have hdvd : 2 ∣ x.1 := h2 ▸ Nat.minFac_dvd x.1
        have hadj : (primeFactorGraph 21).Adj x n2 :=
          (primeFactorGraph_adj_of_prime_composite Nat.prime_two hx hdvd).symm
        exact Or.inl (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      · have hdvd : 3 ∣ x.1 := h3 ▸ Nat.minFac_dvd x.1
        have hadj : (primeFactorGraph 21).Adj x n3 :=
          (primeFactorGraph_adj_of_prime_composite Nat.prime_three hx hdvd).symm
        exact Or.inr (Or.inl (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le)
  rcases hclassify u with hu2 | hu3 | ⟨hu2, hu3⟩ <;> rcases hclassify v with hv2 | hv3 | ⟨hv2, hv3⟩
  · calc (primeFactorGraph 21).edist u v
        ≤ (primeFactorGraph 21).edist u n2 + (primeFactorGraph 21).edist n2 v :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add hu2 (by rwa [SimpleGraph.edist_comm])
      _ ≤ 4 := by decide
  · calc (primeFactorGraph 21).edist u v
        ≤ (primeFactorGraph 21).edist u n2 + (primeFactorGraph 21).edist n2 v :=
          SimpleGraph.edist_triangle
      _ ≤ (primeFactorGraph 21).edist u n2 +
            ((primeFactorGraph 21).edist n2 n3 + (primeFactorGraph 21).edist n3 v) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ 1 + (2 + 1) := add_le_add hu2 (add_le_add hn23 (by rwa [SimpleGraph.edist_comm]))
      _ = 4 := rfl
  · calc (primeFactorGraph 21).edist u v
        ≤ (primeFactorGraph 21).edist u n2 + (primeFactorGraph 21).edist n2 v :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + 2 := add_le_add hu2 (by rwa [SimpleGraph.edist_comm])
      _ ≤ 4 := by decide
  · calc (primeFactorGraph 21).edist u v
        ≤ (primeFactorGraph 21).edist u n3 + (primeFactorGraph 21).edist n3 v :=
          SimpleGraph.edist_triangle
      _ ≤ (primeFactorGraph 21).edist u n3 +
            ((primeFactorGraph 21).edist n3 n2 + (primeFactorGraph 21).edist n2 v) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ 1 + (2 + 1) := add_le_add hu3 (add_le_add (by rw [SimpleGraph.edist_comm]; exact hn23)
            (by rwa [SimpleGraph.edist_comm]))
      _ = 4 := rfl
  · calc (primeFactorGraph 21).edist u v
        ≤ (primeFactorGraph 21).edist u n3 + (primeFactorGraph 21).edist n3 v :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add hu3 (by rwa [SimpleGraph.edist_comm])
      _ ≤ 4 := by decide
  · calc (primeFactorGraph 21).edist u v
        ≤ (primeFactorGraph 21).edist u n3 + (primeFactorGraph 21).edist n3 v :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + 2 := add_le_add hu3 (by rwa [SimpleGraph.edist_comm])
      _ ≤ 4 := by decide
  · calc (primeFactorGraph 21).edist u v
        ≤ (primeFactorGraph 21).edist u n2 + (primeFactorGraph 21).edist n2 v :=
          SimpleGraph.edist_triangle
      _ ≤ 2 + 1 := add_le_add hu2 (by rwa [SimpleGraph.edist_comm])
      _ ≤ 4 := by decide
  · calc (primeFactorGraph 21).edist u v
        ≤ (primeFactorGraph 21).edist u n3 + (primeFactorGraph 21).edist n3 v :=
          SimpleGraph.edist_triangle
      _ ≤ 2 + 1 := add_le_add hu3 (by rwa [SimpleGraph.edist_comm])
      _ ≤ 4 := by decide
  · calc (primeFactorGraph 21).edist u v
        ≤ (primeFactorGraph 21).edist u n2 + (primeFactorGraph 21).edist n2 v :=
          SimpleGraph.edist_triangle
      _ ≤ 2 + 2 := add_le_add hu2 (by rwa [SimpleGraph.edist_comm])
      _ = 4 := rfl

/-- Counterexample bound for $R(N)$ when $N \le 9$: $\mathrm{diam}(R(N)) < 5$. -/
theorem diam_primeFactorGraph_lt_five_of_le_nine {N : ℕ} (hN : N ≤ 9) :
    (primeFactorGraph N).diam < 5 := by
  by_cases hN9 : N = 9
  · subst hN9
    have hed : (primeFactorGraph 9).ediam ≤ 4 :=
      SimpleGraph.ediam_le_of_edist_le edist_primeFactorGraph_nine_le_four
    have hd : (primeFactorGraph 9).diam ≤ 4 := by
      rw [SimpleGraph.diam]
      exact (ENat.toNat_le_toNat hed (ENat.natCast_ne_top 4)).trans_eq (ENat.toNat_natCast 4)
    omega
  · by_cases hN3 : N ≤ 3
    · have : IsEmpty (Node N) := isEmpty_node_iff.mpr hN3
      have hd0 : (primeFactorGraph N).diam = 0 := by
        rw [SimpleGraph.diam_eq_zero]
        exact Or.inr inferInstance
      omega
    · have hed : (primeFactorGraph N).ediam ≤ 3 :=
        SimpleGraph.ediam_le_of_edist_le (edist_primeFactorGraph_le_three_of_le_eight (by omega))
      have hd : (primeFactorGraph N).diam ≤ 3 := by
        rw [SimpleGraph.diam]
        exact (ENat.toNat_le_toNat hed (ENat.natCast_ne_top 3)).trans_eq (ENat.toNat_natCast 3)
      omega

/-- Exact diameter counterexample at $N = 9$: $\mathrm{diam}(R(9)) = 4 < 5$. -/
theorem diam_primeFactorGraph_nine : (primeFactorGraph 9).diam = 4 := by
  have h4 : 4 ∈ primeFactorNodes 9 := by decide
  have h9 : 9 ∈ primeFactorNodes 9 := by decide
  have hed : (primeFactorGraph 9).ediam ≤ 4 :=
    SimpleGraph.ediam_le_of_edist_le edist_primeFactorGraph_nine_le_four
  refine diam_eq_of_edist_eq (primeFactorGraph 9) 4 hed (u := ⟨4, h4⟩) (v := ⟨9, h9⟩) ?_
  refine coe_le_edist_of_forall_walk (preconnected_primeFactorGraph 9 ⟨4, h4⟩ ⟨9, h9⟩) 4 fun w ↦ ?_
  exact four_le_length_walk_four_nine (fun _ _ ↦ primeFactorGraph_adj_iff) rfl rfl w

/-- Exact diameter counterexample at $N = 21$: $\mathrm{diam}(R(21)) = 4 < 5$. -/
theorem diam_primeFactorGraph_twenty_one : (primeFactorGraph 21).diam = 4 := by
  have h4 : 4 ∈ primeFactorNodes 21 := by decide
  have h9 : 9 ∈ primeFactorNodes 21 := by decide
  have hed : (primeFactorGraph 21).ediam ≤ 4 :=
    SimpleGraph.ediam_le_of_edist_le edist_primeFactorGraph_twenty_one_le_four
  refine diam_eq_of_edist_eq (primeFactorGraph 21) 4 hed (u := ⟨4, h4⟩) (v := ⟨9, h9⟩) ?_
  refine coe_le_edist_of_forall_walk
    (preconnected_primeFactorGraph 21 ⟨4, h4⟩ ⟨9, h9⟩) 4 fun w ↦ ?_
  exact four_le_length_walk_four_nine (fun _ _ ↦ primeFactorGraph_adj_iff) rfl rfl w

/-- Sharp characterization for Theorem 5: $\mathrm{diam}(R(N)) = 5 \iff 10 \le N \land N \neq 21$.
-/
theorem diam_primeFactorGraph_eq_five_iff {N : ℕ} :
    (primeFactorGraph N).diam = 5 ↔ 10 ≤ N ∧ N ≠ 21 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h10, h21⟩ ↦ diam_primeFactorGraph_eq_five h10 h21⟩
  · by_contra hlt
    exact absurd h (diam_primeFactorGraph_lt_five_of_le_nine (by omega)).ne
  · rintro rfl
    have := diam_primeFactorGraph_twenty_one
    omega

end Papers.arxiv_2610_33873
