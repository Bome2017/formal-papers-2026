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

public import PaperLib.Combinatorics.SimpleGraph.DistancePower

import Mathlib.Tactic

/-!
# Auxiliary Graph Equivalence and Fixed-Size Clique Formulations

This module formalizes Section 2 and Section 2.1 of Aida Abiad, Julian Golak, and Arne Schulz,
"Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds" (`arXiv:2611.20957v1`).

Specifically, it provides:
1. **Auxiliary graph and power-clique equivalence** (`\eqref{eq:power-clique-equivalence}`):
   the auxiliary graph `auxGraph G k := (G.graphPower k)ᶜ` joining distinct vertices at
   distance strictly greater than $k$ in $G$, together with the equivalence between $k$-independent
   sets in $G$ and cliques in `auxGraph G k`, and the identity
   $\alpha_k(G) = \alpha_1(G^k) = \omega(\bar G)$.
2. **Martins' discretized formulation** (`\eqref{obj}`--`\eqref{Con5}`): size-indexed binary
   variables $(w_q, x_{iq})$ over a candidate size set $Q \subseteq \{1, \ldots, |V|\}$, with
   upper-bound soundness and exact attainment of $\omega(\bar G)$ when $\omega(\bar G) \in Q$.
3. **Compact fixed-size formulation** (`\eqref{objN}`--`\eqref{ConN5}`): LP relaxation and
   mixed-binary feasibility for a fixed target clique size $q \ge 1$ with continuous indicator
   variable $z \in [0, 1]$, exactness (`prop:fixed-size-exactness`), the LP implication
   $0 \le y_i \le z$ (`\eqref{eq:y-bounded-by-z}`), equivalence with the $z$-eliminated
   formulation, and equivalence with the experimental implementation retaining `\eqref{ConN3}`
   and binary $z$.
4. **Concrete witnesses**: non-degenerate checks at $q = 1$ on `Fin 2`, on `Empty` at $q = 2$,
   and on `SimpleGraph.pathGraph 4` at $k = 2$.

## Main declarations

* **Auxiliary graph**: `Arxiv261120957.auxGraph`, `Arxiv261120957.auxGraph_def`,
  `Arxiv261120957.auxGraph_adj`, `Arxiv261120957.isDistIndepSet_iff_isClique_auxGraph`,
  `Arxiv261120957.distIndepNum_eq_indepNum_graphPower`,
  `Arxiv261120957.distIndepNum_eq_cliqueNum_auxGraph`.
* **Martins' formulation**: `Arxiv261120957.martinsDFObj`,
  `Arxiv261120957.MartinsDFFeasible`, `Arxiv261120957.martinsDF_le_cliqueNum`,
  `Arxiv261120957.exists_martinsDF_eq_cliqueNum`.
* **Compact fixed-size formulation**: `Arxiv261120957.fixedSizeObj`,
  `Arxiv261120957.FixedSizeLPFeasible`, `Arxiv261120957.FixedSizeIntFeasible`,
  `Arxiv261120957.fixedSizeIntFeasible_iff`, `Arxiv261120957.fixedSizeIntFeasible_obj_le`,
  `Arxiv261120957.exists_fixedSizeIntFeasible_opt`,
  `Arxiv261120957.fixedSizeLPFeasible_zero_le_and_le_z`,
  `Arxiv261120957.FixedSizeNoZLPFeasible`, `Arxiv261120957.FixedSizeNoZIntFeasible`,
  `Arxiv261120957.fixedSizeNoZLPFeasible_iff_exists`,
  `Arxiv261120957.fixedSizeNoZIntFeasible_iff_exists`,
  `Arxiv261120957.FixedSizeImplLPFeasible`, `Arxiv261120957.FixedSizeImplIntFeasible`,
  `Arxiv261120957.fixedSizeImplIntFeasible_iff`,
  `Arxiv261120957.fixedSizeImplLPFeasible_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2611.20957v1`), Section 2 and
Section 2.1:

* `\label{eq:power-clique-equivalence}`: `Arxiv261120957.auxGraph`,
  `Arxiv261120957.isDistIndepSet_iff_isClique_auxGraph`,
  `Arxiv261120957.distIndepNum_eq_indepNum_graphPower`,
  `Arxiv261120957.distIndepNum_eq_cliqueNum_auxGraph`.
* `\label{obj}`--`\label{Con5}`: `Arxiv261120957.martinsDFObj`,
  `Arxiv261120957.MartinsDFFeasible`, `Arxiv261120957.martinsDF_le_cliqueNum`,
  `Arxiv261120957.exists_martinsDF_eq_cliqueNum`.
* `\label{objN}`--`\label{ConN5}` and `\label{prop:fixed-size-exactness}`:
  `Arxiv261120957.fixedSizeObj`, `Arxiv261120957.FixedSizeLPFeasible`,
  `Arxiv261120957.FixedSizeIntFeasible`, `Arxiv261120957.fixedSizeIntFeasible_iff`,
  `Arxiv261120957.fixedSizeIntFeasible_obj_le`,
  `Arxiv261120957.exists_fixedSizeIntFeasible_opt`.
* `\label{eq:y-bounded-by-z}`: `Arxiv261120957.fixedSizeLPFeasible_zero_le_and_le_z`.
* Eliminating $z$ (Section 2.1) and `\label{ConN3}` / experimental implementation:
  `Arxiv261120957.FixedSizeNoZLPFeasible`, `Arxiv261120957.FixedSizeNoZIntFeasible`,
  `Arxiv261120957.fixedSizeNoZLPFeasible_iff_exists`,
  `Arxiv261120957.fixedSizeNoZIntFeasible_iff_exists`,
  `Arxiv261120957.FixedSizeImplLPFeasible`, `Arxiv261120957.FixedSizeImplIntFeasible`,
  `Arxiv261120957.fixedSizeImplIntFeasible_iff`,
  `Arxiv261120957.fixedSizeImplLPFeasible_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Arxiv261120957

/-! ### 1. Auxiliary Graph and Power-Clique Equivalence -/

section AuxGraph

variable {V : Type*}

/-- The auxiliary graph $\bar G = \overline{G^k}$ associated with a simple graph $G$ and distance
threshold $k \in \mathbb{N}$, in which two distinct vertices are adjacent if and only if their
extended graph distance in $G$ exceeds $k$. -/
def auxGraph (G : SimpleGraph V) (k : ℕ) : SimpleGraph V :=
  (G.graphPower k)ᶜ

/-- Definitional unfolding of `Arxiv261120957.auxGraph`. -/
theorem auxGraph_def (G : SimpleGraph V) (k : ℕ) : auxGraph G k = (G.graphPower k)ᶜ := rfl

/-- Adjacency characterization in the auxiliary graph `auxGraph G k`: distinct vertices $u \ne v$
are adjacent if and only if $\mathrm{edist}_G(u, v) > k$. -/
@[simp, grind =]
theorem auxGraph_adj {G : SimpleGraph V} {k : ℕ} {u v : V} :
    (auxGraph G k).Adj u v ↔ u ≠ v ∧ (k : ℕ∞) < G.edist u v := by
  rw [auxGraph_def, SimpleGraph.compl_adj, SimpleGraph.graphPower_adj]
  refine ⟨fun ⟨hne, hnot⟩ ↦ ⟨hne, ?_⟩,
    fun ⟨hne, hlt⟩ ↦ ⟨hne, fun ⟨_, hle⟩ ↦ hlt.not_ge hle⟩⟩
  by_contra! hle
  exact hnot ⟨hne, hle⟩

/-- At distance threshold $k = 0$, the auxiliary graph `auxGraph G 0` is the complete graph
$\top$. -/
@[simp]
theorem auxGraph_zero (G : SimpleGraph V) : auxGraph G 0 = ⊤ := by
  rw [auxGraph_def, SimpleGraph.graphPower_zero]
  simp

/-- A vertex subset $s \subseteq V$ is $k$-independent in $G$ if and only if it is a clique in
`auxGraph G k`. -/
theorem isDistIndepSet_iff_isClique_auxGraph {G : SimpleGraph V} {k : ℕ} {s : Set V} :
    G.IsDistIndepSet k s ↔ (auxGraph G k).IsClique s := by
  rw [SimpleGraph.isDistIndepSet_def, auxGraph_def, SimpleGraph.isClique_compl]

/-- A finite vertex subset $s \subseteq V$ is an $n$-element $k$-independent set in $G$ if and
only if it is an $n$-clique in `auxGraph G k`. -/
theorem isNDistIndepSet_iff_isNClique_auxGraph {G : SimpleGraph V} {k n : ℕ} {s : Finset V} :
    G.IsNDistIndepSet k n s ↔ (auxGraph G k).IsNClique n s := by
  rw [SimpleGraph.isNDistIndepSet_def, auxGraph_def, SimpleGraph.isNClique_compl]

/-- The $k$-independence number of $G$ equals the independence number of its $k$-th distance
power $G^{(k)}$. -/
theorem distIndepNum_eq_indepNum_graphPower (G : SimpleGraph V) (k : ℕ) :
    G.distIndepNum k = (G.graphPower k).indepNum :=
  G.distIndepNum_def k

/-- Power-clique equivalence: the $k$-independence number of $G$ equals the clique number of
the auxiliary graph `auxGraph G k` (including empty vertex types and $k = 0$). -/
theorem distIndepNum_eq_cliqueNum_auxGraph (G : SimpleGraph V) (k : ℕ) :
    G.distIndepNum k = (auxGraph G k).cliqueNum := by
  rw [distIndepNum_eq_indepNum_graphPower, auxGraph_def, SimpleGraph.cliqueNum_compl]

end AuxGraph

/-! ### 2. Martins' Discretized Formulation -/

section MartinsFormulation

/-- Objective value $\sum_{i \in V} \sum_{q \in Q} x_{iq}$ of Martins' discretized formulation
over candidate clique sizes $Q$. -/
def martinsDFObj {V : Type*} [Fintype V] (Q : Finset ℕ) (x : V → ℕ → ℝ) : ℝ :=
  ∑ i : V, ∑ q ∈ Q, x i q

/-- Definitional unfolding of `Arxiv261120957.martinsDFObj`. -/
theorem martinsDFObj_def {V : Type*} [Fintype V] (Q : Finset ℕ) (x : V → ℕ → ℝ) :
    martinsDFObj Q x = ∑ i : V, ∑ q ∈ Q, x i q := rfl

/-- Feasibility predicate for Martins' discretized size-indexed integer program on the auxiliary
graph `auxGraph G k` over candidate clique sizes $Q$. -/
def MartinsDFFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (Q : Finset ℕ)
    (w : ℕ → ℝ) (x : V → ℕ → ℝ) : Prop := by
  classical
  exact (∑ q ∈ Q, w q = 1) ∧
    (∀ i : V, ∀ q ∈ Q, ((q : ℝ) - 1) * x i q ≤
      ∑ j ∈ (auxGraph G k).neighborFinset i, x j q) ∧
    (∀ q ∈ Q, ∑ i : V, x i q = (q : ℝ) * w q) ∧
    (∀ q ∈ Q, w q = 0 ∨ w q = 1) ∧
    (∀ i : V, ∀ q ∈ Q, x i q = 0 ∨ x i q = 1)

/-- Characterization of `Arxiv261120957.MartinsDFFeasible` with explicit adjacency
decidability. -/
theorem martinsDFFeasible_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    [DecidableRel (auxGraph G k).Adj] {Q : Finset ℕ} {w : ℕ → ℝ} {x : V → ℕ → ℝ} :
    MartinsDFFeasible G k Q w x ↔
      (∑ q ∈ Q, w q = 1) ∧
        (∀ i : V, ∀ q ∈ Q, ((q : ℝ) - 1) * x i q ≤
          ∑ j ∈ (auxGraph G k).neighborFinset i, x j q) ∧
        (∀ q ∈ Q, ∑ i : V, x i q = (q : ℝ) * w q) ∧
        (∀ q ∈ Q, w q = 0 ∨ w q = 1) ∧
        (∀ i : V, ∀ q ∈ Q, x i q = 0 ∨ x i q = 1) := by
  unfold MartinsDFFeasible
  convert Iff.rfl

/-- Every feasible solution of Martins' discretized formulation over
$Q \subseteq \{1, \ldots, |V|\}$ has objective value at most $\omega(\overline{G^k})$. -/
theorem martinsDF_le_cliqueNum {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {Q : Finset ℕ} {w : ℕ → ℝ} {x : V → ℕ → ℝ}
    (hQ : Q ⊆ Finset.Icc 1 (Fintype.card V)) (hfeas : MartinsDFFeasible G k Q w x) :
    martinsDFObj Q x ≤ ((auxGraph G k).cliqueNum : ℝ) := by
  classical
  rcases martinsDFFeasible_iff.mp hfeas with ⟨hwsum, hdeg, hxsum, hwbin, hxbin⟩
  have hw_nonneg : ∀ q ∈ Q, 0 ≤ w q := fun q hq ↦ by
    rcases hwbin q hq with h0 | h1 <;> linarith
  obtain ⟨q₀, hq₀Q, hq₀ne⟩ : ∃ q₀ ∈ Q, w q₀ ≠ 0 := by
    by_contra! hall
    have hzero : ∑ q ∈ Q, w q = 0 := Finset.sum_eq_zero hall
    linarith
  have hq₀1 : w q₀ = 1 := (hwbin q₀ hq₀Q).resolve_left hq₀ne
  have hq₀ge : 1 ≤ q₀ := (Finset.mem_Icc.mp (hQ hq₀Q)).1
  have hw_other : ∀ q ∈ Q, q ≠ q₀ → w q = 0 := fun q hq hne ↦ by
    have hle : w q₀ + w q ≤ ∑ r ∈ Q, w r := by
      have hsub : ({q₀, q} : Finset ℕ) ⊆ Q := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      calc
        w q₀ + w q = ∑ r ∈ ({q₀, q} : Finset ℕ), w r := by
          rw [Finset.sum_pair hne.symm]
        _ ≤ ∑ r ∈ Q, w r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ ↦ hw_nonneg r hr
    rcases hwbin q hq with h0 | h1
    · exact h0
    · linarith
  let C : Finset V := Finset.univ.filter fun i ↦ x i q₀ = 1
  have hx_ind : ∀ i : V, x i q₀ = if i ∈ C then 1 else 0 := fun i ↦ by
    rcases hxbin i q₀ hq₀Q with h0 | h1
    · have hnot : i ∉ C := by simp [C, h0]
      simp [h0, hnot]
    · have hmem : i ∈ C := by simp [C, h1]
      simp [h1, hmem]
  have hCcard : C.card = q₀ := by
    have hsum : ∑ i : V, x i q₀ = (C.card : ℝ) := by
      calc
        ∑ i : V, x i q₀ = ∑ i : V, (if i ∈ C then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hx_ind i
        _ = (C.card : ℝ) := by simp
    have hmul : (C.card : ℝ) = (q₀ : ℝ) := by
      rw [← hsum, hxsum q₀ hq₀Q, hq₀1, mul_one]
    exact Nat.cast_injective hmul
  have hCclique : (auxGraph G k).IsClique (C : Set V) := by
    intro u hu v hv huv
    have huC : u ∈ C := Finset.mem_coe.mp hu
    have hvC : v ∈ C := Finset.mem_coe.mp hv
    have hxu : x u q₀ = 1 := (Finset.mem_filter.mp huC).2
    have hdeg_u := hdeg u q₀ hq₀Q
    rw [hxu, mul_one] at hdeg_u
    have hsum_nb : ∑ j ∈ (auxGraph G k).neighborFinset u, x j q₀ =
        (((auxGraph G k).neighborFinset u ∩ C).card : ℝ) := by
      calc
        ∑ j ∈ (auxGraph G k).neighborFinset u, x j q₀
            = ∑ j ∈ (auxGraph G k).neighborFinset u, (if j ∈ C then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ hx_ind j
        _ = (((auxGraph G k).neighborFinset u ∩ C).card : ℝ) := by simp
    have hsub : (auxGraph G k).neighborFinset u ∩ C ⊆ C.erase u := by
      intro j hj
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hj
      exact Finset.mem_erase.mpr ⟨fun hju ↦ (hj.1.ne (hju.symm)), hj.2⟩
    have hcard_le : q₀ - 1 ≤ ((auxGraph G k).neighborFinset u ∩ C).card := by
      have hcast :
          ((q₀ - 1 : ℕ) : ℝ) ≤ (((auxGraph G k).neighborFinset u ∩ C).card : ℝ) := by
        rw [Nat.cast_sub hq₀ge, Nat.cast_one]
        linarith
      exact Nat.cast_le.mp hcast
    have hcard_erase : (C.erase u).card = q₀ - 1 := by
      rw [Finset.card_erase_of_mem huC, hCcard]
    have heq_set : (auxGraph G k).neighborFinset u ∩ C = C.erase u :=
      Finset.eq_of_subset_of_card_le hsub (hcard_erase ▸ hcard_le)
    have hv_erase : v ∈ C.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvC⟩
    rw [← heq_set, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv_erase
    exact hv_erase.1
  have hle_cliqueNum : q₀ ≤ (auxGraph G k).cliqueNum :=
    hCcard ▸ hCclique.card_le_cliqueNum
  have hobj : martinsDFObj Q x = (q₀ : ℝ) := by
    rw [martinsDFObj_def, Finset.sum_comm]
    calc
      ∑ q ∈ Q, ∑ i : V, x i q = ∑ q ∈ Q, (q : ℝ) * w q :=
        Finset.sum_congr rfl fun q hq ↦ hxsum q hq
      _ = (q₀ : ℝ) * w q₀ :=
        Finset.sum_eq_single_of_mem q₀ hq₀Q fun q hq hne ↦ by rw [hw_other q hq hne, mul_zero]
      _ = (q₀ : ℝ) := by rw [hq₀1, mul_one]
  rw [hobj]
  exact Nat.cast_le.mpr hle_cliqueNum

/-- When $Q \subseteq \{1, \ldots, |V|\}$ contains $\omega(\overline{G^k})$, Martins'
discretized formulation attains objective value $\omega(\overline{G^k})$. -/
theorem exists_martinsDF_eq_cliqueNum {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    {Q : Finset ℕ} (hω : (auxGraph G k).cliqueNum ∈ Q) :
    ∃ w x,
      MartinsDFFeasible G k Q w x ∧ martinsDFObj Q x = ((auxGraph G k).cliqueNum : ℝ) := by
  classical
  let q₀ := (auxGraph G k).cliqueNum
  obtain ⟨C, hC⟩ := (auxGraph G k).exists_isNClique_cliqueNum
  have hCcard : C.card = q₀ := hC.card_eq
  let w : ℕ → ℝ := fun q ↦ if q = q₀ then 1 else 0
  let x : V → ℕ → ℝ := fun i q ↦ if q = q₀ ∧ i ∈ C then 1 else 0
  refine ⟨w, x, martinsDFFeasible_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [w] using hω
  · intro i q _
    by_cases hcond : q = q₀ ∧ i ∈ C
    · rcases hcond with ⟨rfl, hiC⟩
      have hsub : C.erase i ⊆ (auxGraph G k).neighborFinset i ∩ C := by
        intro j hj
        rw [Finset.mem_erase] at hj
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨hC.isClique (Finset.mem_coe.mpr hiC) (Finset.mem_coe.mpr hj.2) hj.1.symm, hj.2⟩
      have hcard : (q₀ : ℝ) - 1 ≤ (((auxGraph G k).neighborFinset i ∩ C).card : ℝ) := by
        have h1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨i, hiC⟩
        have h2 : ((C.card - 1 : ℕ) : ℝ) ≤
            (((auxGraph G k).neighborFinset i ∩ C).card : ℝ) := by
          exact_mod_cast (Finset.card_erase_of_mem hiC ▸ Finset.card_le_card hsub)
        rw [Nat.cast_sub h1, Nat.cast_one, hCcard] at h2
        exact h2
      have hsum : ∑ j ∈ (auxGraph G k).neighborFinset i, x j q₀ =
          (((auxGraph G k).neighborFinset i ∩ C).card : ℝ) := by
        calc
          ∑ j ∈ (auxGraph G k).neighborFinset i, x j q₀
              = ∑ j ∈ (auxGraph G k).neighborFinset i, (if j ∈ C then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by simp [x]
          _ = (((auxGraph G k).neighborFinset i ∩ C).card : ℝ) := by simp
      have hx1 : x i q₀ = 1 := by simp [x, hiC]
      rw [hx1, mul_one, hsum]
      exact hcard
    · have hx0 : x i q = 0 := by simp [x, hcond]
      rw [hx0, mul_zero]
      exact Finset.sum_nonneg fun j _ ↦ by
        dsimp [x]
        split_ifs <;> norm_num
  · intro q _
    by_cases hq : q = q₀
    · subst hq
      have hsum : ∑ i : V, x i q₀ = (C.card : ℝ) := by
        calc
          ∑ i : V, x i q₀ = ∑ i : V, (if i ∈ C then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [x]
          _ = (C.card : ℝ) := by simp
      simp [w, hsum, hCcard]
    · have hsum : ∑ i : V, x i q = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [x, hq]
      simp [w, hq, hsum]
  · intro q _
    dsimp [w]
    split_ifs <;> simp
  · intro i q _
    dsimp [x]
    split_ifs <;> simp
  · rw [martinsDFObj_def, Finset.sum_comm]
    have hsum : ∀ q ∈ Q, ∑ i : V, x i q = if q = q₀ then (q₀ : ℝ) else 0 :=
      fun q _ ↦ by
      by_cases hq : q = q₀
      · subst hq
        simp only [↓reduceIte]
        calc
          ∑ i : V, x i q₀ = ∑ i : V, (if i ∈ C then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [x]
          _ = (C.card : ℝ) := by simp
          _ = (q₀ : ℝ) := by rw [hCcard]
      · simp [x, hq]
    calc
      ∑ q ∈ Q, ∑ i : V, x i q = ∑ q ∈ Q, (if q = q₀ then (q₀ : ℝ) else 0) :=
        Finset.sum_congr rfl hsum
      _ = (q₀ : ℝ) := by simp [show q₀ ∈ Q from hω]

end MartinsFormulation

/-! ### 3. Compact Fixed-Size Formulation -/

section FixedSizeFormulation

variable {U : Type*} [Fintype U]

/-- Objective value $\sum_{i \in U} y_i$ of the compact fixed-size clique formulation. -/
def fixedSizeObj (y : U → ℝ) : ℝ :=
  ∑ i : U, y i

/-- Definitional unfolding of `Arxiv261120957.fixedSizeObj`. -/
theorem fixedSizeObj_def (y : U → ℝ) : fixedSizeObj y = ∑ i : U, y i := rfl

/-- LP relaxation feasibility predicate for the compact fixed-size clique formulation
(`\eqref{ConN1}`, `\eqref{ConN2}`, continuous bounds $y_i \in [0, 1]$, and $z \in [0, 1]$). -/
def FixedSizeLPFeasible (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ)
    (y : U → ℝ) (z : ℝ) : Prop :=
  (∀ i : U, ((q : ℝ) - 1) * y i ≤ ∑ j ∈ H.neighborFinset i, y j) ∧
    (∑ i : U, y i = (q : ℝ) * z) ∧
    (∀ i : U, 0 ≤ y i ∧ y i ≤ 1) ∧
    (0 ≤ z ∧ z ≤ 1)

/-- Definitional unfolding of `Arxiv261120957.FixedSizeLPFeasible`. -/
theorem fixedSizeLPFeasible_def (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ)
    (y : U → ℝ) (z : ℝ) :
    FixedSizeLPFeasible H q y z =
      ((∀ i : U, ((q : ℝ) - 1) * y i ≤ ∑ j ∈ H.neighborFinset i, y j) ∧
        (∑ i : U, y i = (q : ℝ) * z) ∧
        (∀ i : U, 0 ≤ y i ∧ y i ≤ 1) ∧
        (0 ≤ z ∧ z ≤ 1)) := rfl

/-- Mixed-binary feasibility predicate for the compact fixed-size clique formulation
(`\eqref{ConN1}`, `\eqref{ConN2}`, binary $y_i \in \{0, 1\}$, and continuous $z \in [0, 1]$). -/
def FixedSizeIntFeasible (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ)
    (y : U → ℝ) (z : ℝ) : Prop :=
  (∀ i : U, ((q : ℝ) - 1) * y i ≤ ∑ j ∈ H.neighborFinset i, y j) ∧
    (∑ i : U, y i = (q : ℝ) * z) ∧
    (∀ i : U, y i = 0 ∨ y i = 1) ∧
    (0 ≤ z ∧ z ≤ 1)

/-- Definitional unfolding of `Arxiv261120957.FixedSizeIntFeasible`. -/
theorem fixedSizeIntFeasible_def (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ)
    (y : U → ℝ) (z : ℝ) :
    FixedSizeIntFeasible H q y z =
      ((∀ i : U, ((q : ℝ) - 1) * y i ≤ ∑ j ∈ H.neighborFinset i, y j) ∧
        (∑ i : U, y i = (q : ℝ) * z) ∧
        (∀ i : U, y i = 0 ∨ y i = 1) ∧
        (0 ≤ z ∧ z ≤ 1)) := rfl

/-- Every mixed-binary feasible solution is LP feasible. -/
theorem FixedSizeIntFeasible.lpFeasible {H : SimpleGraph U} [DecidableRel H.Adj]
    {q : ℕ} {y : U → ℝ} {z : ℝ} (h : FixedSizeIntFeasible H q y z) :
    FixedSizeLPFeasible H q y z :=
  ⟨h.1, h.2.1, fun i ↦ by rcases h.2.2.1 i with h0 | h1 <;> constructor <;> linarith, h.2.2.2⟩

/-- Exactness of the compact fixed-size formulation (`\label{prop:fixed-size-exactness}`): for
every finite simple graph $H$ and $q \ge 1$, the mixed-binary feasible solutions are precisely
$(0, 0)$ and $(\mathbf{1}_C, 1)$ for $q$-cliques $C$ in $H$ (covering $q = 1$ and empty $U$). -/
theorem fixedSizeIntFeasible_iff [DecidableEq U] {H : SimpleGraph U} [DecidableRel H.Adj]
    {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} {z : ℝ} :
    FixedSizeIntFeasible H q y z ↔
      (y = 0 ∧ z = 0) ∨
        (∃ C : Finset U,
          H.IsNClique q C ∧ y = (fun i ↦ if i ∈ C then 1 else 0) ∧ z = 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  constructor
  · rintro ⟨hdeg, hsum, hybin, hz0, hz1⟩
    let C : Finset U := Finset.univ.filter fun i ↦ y i = 1
    have hy_ind : ∀ i : U, y i = if i ∈ C then 1 else 0 := fun i ↦ by
      rcases hybin i with h0 | h1
      · have hnot : i ∉ C := by simp [C, h0]
        simp [h0, hnot]
      · have hmem : i ∈ C := by simp [C, h1]
        simp [h1, hmem]
    have hsumC : ∑ i : U, y i = (C.card : ℝ) := by
      calc
        ∑ i : U, y i = ∑ i : U, (if i ∈ C then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hy_ind i
        _ = (C.card : ℝ) := by simp
    by_cases hCempty : C = ∅
    · left
      have hy0 : y = 0 := funext fun i ↦ by simp [hy_ind i, hCempty]
      have hz0' : z = 0 := by
        have hmul : (0 : ℝ) = (q : ℝ) * z := by simpa [hCempty] using hsumC.symm.trans hsum
        exact (mul_eq_zero.mp hmul.symm).resolve_left hq_ne
      exact ⟨hy0, hz0'⟩
    · right
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hCempty
      have hC_ge : q ≤ C.card := by
        have hdeg0 := hdeg i₀
        have hy0 : y i₀ = 1 := (Finset.mem_filter.mp hi₀).2
        rw [hy0, mul_one] at hdeg0
        have hsum_nb : ∑ j ∈ H.neighborFinset i₀, y j =
            ((H.neighborFinset i₀ ∩ C).card : ℝ) := by
          calc
            ∑ j ∈ H.neighborFinset i₀, y j
                = ∑ j ∈ H.neighborFinset i₀, (if j ∈ C then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun j _ ↦ hy_ind j
            _ = ((H.neighborFinset i₀ ∩ C).card : ℝ) := by simp
        have hsub : H.neighborFinset i₀ ∩ C ⊆ C.erase i₀ := fun j hj ↦ by
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hj
          exact Finset.mem_erase.mpr ⟨fun hji ↦ hj.1.ne hji.symm, hj.2⟩
        have hcard_le : (q - 1 : ℕ) ≤ (H.neighborFinset i₀ ∩ C).card := by
          have hcast : ((q - 1 : ℕ) : ℝ) ≤ ((H.neighborFinset i₀ ∩ C).card : ℝ) := by
            rw [Nat.cast_sub hq, Nat.cast_one]
            linarith
          exact Nat.cast_le.mp hcast
        have h1 : q - 1 ≤ C.card - 1 := by
          calc
            q - 1 ≤ (H.neighborFinset i₀ ∩ C).card := hcard_le
            _ ≤ (C.erase i₀).card := Finset.card_le_card hsub
            _ = C.card - 1 := Finset.card_erase_of_mem hi₀
        have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        omega
      have hC_le : C.card ≤ q := by
        have hcast : (C.card : ℝ) ≤ (q : ℝ) := by
          calc
            (C.card : ℝ) = ∑ i : U, y i := hsumC.symm
            _ = (q : ℝ) * z := hsum
            _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left hz1 hq_pos.le
            _ = (q : ℝ) := mul_one _
        exact Nat.cast_le.mp hcast
      have hcard : C.card = q := le_antisymm hC_le hC_ge
      have hz_eq : z = 1 := by
        have hmul : (q : ℝ) * z = (q : ℝ) * 1 := by
          rw [← hsum, hsumC, hcard, mul_one]
        exact mul_left_cancel₀ hq_ne hmul
      have hclique : H.IsClique (C : Set U) := by
        intro u hu v hv huv
        have huC : u ∈ C := Finset.mem_coe.mp hu
        have hvC : v ∈ C := Finset.mem_coe.mp hv
        have hyu : y u = 1 := (Finset.mem_filter.mp huC).2
        have hdegu := hdeg u
        rw [hyu, mul_one] at hdegu
        have hsum_nb : ∑ j ∈ H.neighborFinset u, y j =
            ((H.neighborFinset u ∩ C).card : ℝ) := by
          calc
            ∑ j ∈ H.neighborFinset u, y j
                = ∑ j ∈ H.neighborFinset u, (if j ∈ C then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun j _ ↦ hy_ind j
            _ = ((H.neighborFinset u ∩ C).card : ℝ) := by simp
        have hsub : H.neighborFinset u ∩ C ⊆ C.erase u := fun j hj ↦ by
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hj
          exact Finset.mem_erase.mpr ⟨fun hju ↦ hj.1.ne hju.symm, hj.2⟩
        have hcard_le : q - 1 ≤ (H.neighborFinset u ∩ C).card := by
          have hcast : ((q - 1 : ℕ) : ℝ) ≤ ((H.neighborFinset u ∩ C).card : ℝ) := by
            rw [Nat.cast_sub hq, Nat.cast_one]
            linarith
          exact Nat.cast_le.mp hcast
        have heq_set : H.neighborFinset u ∩ C = C.erase u :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_erase_of_mem huC, hcard]; exact hcard_le)
        have hv_erase : v ∈ C.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvC⟩
        rw [← heq_set, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv_erase
        exact hv_erase.1
      exact ⟨C, ⟨hclique, hcard⟩, funext hy_ind, hz_eq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨C, hC, rfl, rfl⟩)
    · refine ⟨fun i ↦ by simp, by simp, fun i ↦ Or.inl rfl, ⟨le_rfl, zero_le_one⟩⟩
    · refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_, ⟨zero_le_one, le_rfl⟩⟩
      · by_cases hiC : i ∈ C
        · have hsub : C.erase i ⊆ H.neighborFinset i ∩ C := fun j hj ↦ by
            rw [Finset.mem_erase] at hj
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            exact ⟨hC.isClique (Finset.mem_coe.mpr hiC) (Finset.mem_coe.mpr hj.2) hj.1.symm,
              hj.2⟩
          have hsum_nb : ∑ j ∈ H.neighborFinset i, (if j ∈ C then (1 : ℝ) else 0) =
              ((H.neighborFinset i ∩ C).card : ℝ) := by
            simp
          have hcard : ((q - 1 : ℕ) : ℝ) ≤ ((H.neighborFinset i ∩ C).card : ℝ) := by
            exact_mod_cast (by
              rw [← hC.card_eq, ← Finset.card_erase_of_mem hiC]
              exact Finset.card_le_card hsub)
          rw [Nat.cast_sub hq, Nat.cast_one] at hcard
          simpa [hiC, hsum_nb] using hcard
        · simp only [hiC, ↓reduceIte, mul_zero]
          exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
      · simp [hC.card_eq]
      · by_cases hi : i ∈ C <;> simp [hi]

/-- Upper bound on the objective value of any mixed-binary feasible solution for $q \ge 1$:
at most $q$ if $H$ has a $q$-clique, and $0$ otherwise. -/
theorem fixedSizeIntFeasible_obj_le {H : SimpleGraph U} [DecidableRel H.Adj]
    {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} {z : ℝ} (h : FixedSizeIntFeasible H q y z) :
    fixedSizeObj y ≤
      (by classical exact if ∃ C : Finset U, H.IsNClique q C then (q : ℝ) else 0) := by
  classical
  rcases fixedSizeIntFeasible_iff hq |>.mp h with ⟨rfl, rfl⟩ | ⟨C, hC, rfl, rfl⟩
  · simp only [fixedSizeObj_def, Pi.zero_apply, Finset.sum_const_zero]
    split_ifs <;> positivity
  · have hex : ∃ C : Finset U, H.IsNClique q C := ⟨C, hC⟩
    simp [fixedSizeObj_def, hC.card_eq, hex]

/-- Attainment of the optimal mixed-binary objective value of the compact fixed-size formulation
for every $q \ge 1$: $q$ if $H$ contains a $q$-clique, and $0$ otherwise. -/
theorem exists_fixedSizeIntFeasible_opt (H : SimpleGraph U) [DecidableRel H.Adj]
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ y z, FixedSizeIntFeasible H q y z ∧
      fixedSizeObj y =
        (by classical exact if ∃ C : Finset U, H.IsNClique q C then (q : ℝ) else 0) ∧
      ∀ y' z', FixedSizeIntFeasible H q y' z' → fixedSizeObj y' ≤ fixedSizeObj y := by
  classical
  by_cases hex : ∃ C : Finset U, H.IsNClique q C
  · obtain ⟨C, hC⟩ := hex
    let y : U → ℝ := fun i ↦ if i ∈ C then 1 else 0
    refine ⟨y, 1, (fixedSizeIntFeasible_iff hq).mpr (Or.inr ⟨C, hC, rfl, rfl⟩), ?_, ?_⟩
    · simp [y, fixedSizeObj_def, hC.card_eq,
        show ∃ C : Finset U, H.IsNClique q C from ⟨C, hC⟩]
    · intro y' z' hy'
      have hle := fixedSizeIntFeasible_obj_le hq hy'
      simpa [y, fixedSizeObj_def, hC.card_eq,
        show ∃ C : Finset U, H.IsNClique q C from ⟨C, hC⟩] using hle
  · refine ⟨0, 0, (fixedSizeIntFeasible_iff hq).mpr (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩
    · simp [fixedSizeObj_def, hex]
    · intro y' z' hy'
      have hle := fixedSizeIntFeasible_obj_le hq hy'
      simpa [fixedSizeObj_def, hex] using hle

/-- In the LP relaxation of the compact fixed-size formulation for $q \ge 1$, every vertex
variable satisfies $0 \le y_i \le z$ (`\eqref{eq:y-bounded-by-z}`). -/
theorem fixedSizeLPFeasible_zero_le_and_le_z {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} {y : U → ℝ} {z : ℝ} (h : FixedSizeLPFeasible H q y z)
    (hq : 1 ≤ q) :
    ∀ i : U, 0 ≤ y i ∧ y i ≤ z := by
  classical
  rcases h with ⟨hdeg, hsum, hybounds, _⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  intro i
  refine ⟨(hybounds i).1, ?_⟩
  have hsub : H.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr
      ⟨(SimpleGraph.mem_neighborFinset H i j |>.mp hj).ne.symm, Finset.mem_univ j⟩
  have hnb_le : ∑ j ∈ H.neighborFinset i, y j ≤ (q : ℝ) * z - y i := by
    calc
      ∑ j ∈ H.neighborFinset i, y j
          ≤ ∑ j ∈ Finset.univ.erase i, y j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hybounds j).1
      _ = (∑ j : U, y j) - y i := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      _ = (q : ℝ) * z - y i := by rw [hsum]
  have hmul : (q : ℝ) * y i ≤ (q : ℝ) * z := by
    have hdegi := hdeg i
    linarith
  exact (mul_le_mul_iff_right₀ hq_pos).mp hmul

/-- LP relaxation feasibility of the $z$-eliminated compact formulation obtained by replacing
`\eqref{ConN2}` and `\eqref{ConN5}` with $\sum_{i \in U} y_i \le q$. -/
def FixedSizeNoZLPFeasible (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ)
    (y : U → ℝ) : Prop :=
  (∀ i : U, ((q : ℝ) - 1) * y i ≤ ∑ j ∈ H.neighborFinset i, y j) ∧
    (∑ i : U, y i ≤ (q : ℝ)) ∧
    (∀ i : U, 0 ≤ y i ∧ y i ≤ 1)

/-- Definitional unfolding of `Arxiv261120957.FixedSizeNoZLPFeasible`. -/
theorem fixedSizeNoZLPFeasible_def (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ)
    (y : U → ℝ) :
    FixedSizeNoZLPFeasible H q y =
      ((∀ i : U, ((q : ℝ) - 1) * y i ≤ ∑ j ∈ H.neighborFinset i, y j) ∧
        (∑ i : U, y i ≤ (q : ℝ)) ∧
        (∀ i : U, 0 ≤ y i ∧ y i ≤ 1)) := rfl

/-- Integer feasibility of the $z$-eliminated compact formulation obtained by replacing
`\eqref{ConN2}` and `\eqref{ConN5}` with $\sum_{i \in U} y_i \le q$. -/
def FixedSizeNoZIntFeasible (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ)
    (y : U → ℝ) : Prop :=
  (∀ i : U, ((q : ℝ) - 1) * y i ≤ ∑ j ∈ H.neighborFinset i, y j) ∧
    (∑ i : U, y i ≤ (q : ℝ)) ∧
    (∀ i : U, y i = 0 ∨ y i = 1)

/-- Definitional unfolding of `Arxiv261120957.FixedSizeNoZIntFeasible`. -/
theorem fixedSizeNoZIntFeasible_def (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ)
    (y : U → ℝ) :
    FixedSizeNoZIntFeasible H q y =
      ((∀ i : U, ((q : ℝ) - 1) * y i ≤ ∑ j ∈ H.neighborFinset i, y j) ∧
        (∑ i : U, y i ≤ (q : ℝ)) ∧
        (∀ i : U, y i = 0 ∨ y i = 1)) := rfl

/-- Equivalence between the $z$-eliminated LP formulation and projection of the compact LP
formulation for $q \ge 1$. -/
theorem fixedSizeNoZLPFeasible_iff_exists {H : SimpleGraph U} [DecidableRel H.Adj]
    {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} :
    FixedSizeNoZLPFeasible H q y ↔ ∃ z, FixedSizeLPFeasible H q y z := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  constructor
  · rintro ⟨hdeg, hsum, hy⟩
    refine ⟨(∑ i : U, y i) / (q : ℝ), hdeg, ?_, hy, ?_⟩
    · exact (mul_div_cancel₀ _ hq_pos.ne').symm
    · exact ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hy i).1) hq_pos.le,
        (div_le_one hq_pos).mpr hsum⟩
  · rintro ⟨z, hdeg, hsum, hy, _, hz1⟩
    refine ⟨hdeg, ?_, hy⟩
    calc
      ∑ i : U, y i = (q : ℝ) * z := hsum
      _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left hz1 hq_pos.le
      _ = (q : ℝ) := mul_one _

/-- Equivalence between the $z$-eliminated integer formulation and projection of the compact
mixed-binary formulation for $q \ge 1$. -/
theorem fixedSizeNoZIntFeasible_iff_exists {H : SimpleGraph U}
    [DecidableRel H.Adj] {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} :
    FixedSizeNoZIntFeasible H q y ↔ ∃ z, FixedSizeIntFeasible H q y z := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  constructor
  · rintro ⟨hdeg, hsum, hy⟩
    have hy_nonneg : ∀ i : U, 0 ≤ y i := fun i ↦ by
      rcases hy i with h0 | h1 <;> linarith
    refine ⟨(∑ i : U, y i) / (q : ℝ), hdeg, ?_, hy, ?_⟩
    · exact (mul_div_cancel₀ _ hq_pos.ne').symm
    · exact ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ hy_nonneg i) hq_pos.le,
        (div_le_one hq_pos).mpr hsum⟩
  · rintro ⟨z, hdeg, hsum, hy, _, hz1⟩
    refine ⟨hdeg, ?_, hy⟩
    calc
      ∑ i : U, y i = (q : ℝ) * z := hsum
      _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left hz1 hq_pos.le
      _ = (q : ℝ) := mul_one _

/-- LP relaxation feasibility of the experimental implementation adding the neighborhood upper
bound `\eqref{ConN3}` ($\sum_{j \in N_H(i)} y_j \le q - y_i$). -/
def FixedSizeImplLPFeasible (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ)
    (y : U → ℝ) (z : ℝ) : Prop :=
  FixedSizeLPFeasible H q y z ∧
    ∀ i : U, ∑ j ∈ H.neighborFinset i, y j ≤ (q : ℝ) - y i

/-- Definitional unfolding of `Arxiv261120957.FixedSizeImplLPFeasible`. -/
theorem fixedSizeImplLPFeasible_def (H : SimpleGraph U) [DecidableRel H.Adj]
    (q : ℕ) (y : U → ℝ) (z : ℝ) :
    FixedSizeImplLPFeasible H q y z =
      (FixedSizeLPFeasible H q y z ∧
        ∀ i : U, ∑ j ∈ H.neighborFinset i, y j ≤ (q : ℝ) - y i) := rfl

/-- Integer feasibility of the experimental implementation requiring $z \in \{0, 1\}$ and
retaining `\eqref{ConN3}` ($\sum_{j \in N_H(i)} y_j \le q - y_i$). -/
def FixedSizeImplIntFeasible (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ)
    (y : U → ℝ) (z : ℝ) : Prop :=
  (∀ i : U, ((q : ℝ) - 1) * y i ≤ ∑ j ∈ H.neighborFinset i, y j) ∧
    (∑ i : U, y i = (q : ℝ) * z) ∧
    (∀ i : U, y i = 0 ∨ y i = 1) ∧
    (z = 0 ∨ z = 1) ∧
    (∀ i : U, ∑ j ∈ H.neighborFinset i, y j ≤ (q : ℝ) - y i)

/-- Definitional unfolding of `Arxiv261120957.FixedSizeImplIntFeasible`. -/
theorem fixedSizeImplIntFeasible_def (H : SimpleGraph U) [DecidableRel H.Adj]
    (q : ℕ) (y : U → ℝ) (z : ℝ) :
    FixedSizeImplIntFeasible H q y z =
      ((∀ i : U, ((q : ℝ) - 1) * y i ≤ ∑ j ∈ H.neighborFinset i, y j) ∧
        (∑ i : U, y i = (q : ℝ) * z) ∧
        (∀ i : U, y i = 0 ∨ y i = 1) ∧
        (z = 0 ∨ z = 1) ∧
        (∀ i : U, ∑ j ∈ H.neighborFinset i, y j ≤ (q : ℝ) - y i)) := rfl

/-- Redundancy of `\eqref{ConN3}` in the LP relaxation: `FixedSizeImplLPFeasible` and
`FixedSizeLPFeasible` have the exact same LP feasible set. -/
theorem fixedSizeImplLPFeasible_iff {H : SimpleGraph U} [DecidableRel H.Adj]
    {q : ℕ} {y : U → ℝ} {z : ℝ} :
    FixedSizeImplLPFeasible H q y z ↔ FixedSizeLPFeasible H q y z := by
  classical
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ ?_⟩⟩
  rcases h with ⟨_, hsum, hy, _, hz1⟩
  have hsub : H.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr
      ⟨(SimpleGraph.mem_neighborFinset H i j |>.mp hj).ne.symm, Finset.mem_univ j⟩
  calc
    ∑ j ∈ H.neighborFinset i, y j
        ≤ ∑ j ∈ Finset.univ.erase i, y j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hy j).1
    _ = (∑ j : U, y j) - y i := Finset.sum_erase_eq_sub (Finset.mem_univ i)
    _ = (q : ℝ) * z - y i := by rw [hsum]
    _ ≤ (q : ℝ) * 1 - y i :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hz1 (Nat.cast_nonneg q)) _
    _ = (q : ℝ) - y i := by rw [mul_one]

/-- Equivalence of integer feasible solutions between the experimental implementation (with binary
$z$ and `\eqref{ConN3}`) and the compact formulation (with continuous $z \in [0, 1]$) for
$q \ge 1$. -/
theorem fixedSizeImplIntFeasible_iff {H : SimpleGraph U} [DecidableRel H.Adj]
    {q : ℕ} (hq : 1 ≤ q) {y : U → ℝ} {z : ℝ} :
    FixedSizeImplIntFeasible H q y z ↔ FixedSizeIntFeasible H q y z := by
  classical
  constructor
  · rintro ⟨hdeg, hsum, hy, hzbin, _⟩
    exact ⟨hdeg, hsum, hy, by rcases hzbin with rfl | rfl <;> constructor <;> norm_num⟩
  · intro h
    have hcon3 := (fixedSizeImplLPFeasible_iff.mpr h.lpFeasible).2
    have hzbin : z = 0 ∨ z = 1 := by
      rcases (fixedSizeIntFeasible_iff hq).mp h with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact ⟨h.1, h.2.1, h.2.2.1, hzbin, hcon3⟩

end FixedSizeFormulation

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- At $q = 1$ on the edgeless graph on `Fin 2`, $\{0\}$ gives a mixed-binary feasible solution
with objective value $1$. -/
theorem fixedSizeIntFeasible_bot_fin_two_one :
    FixedSizeIntFeasible (⊥ : SimpleGraph (Fin 2)) 1 (fun i ↦ if i = 0 then 1 else 0) 1 := by
  refine (fixedSizeIntFeasible_iff le_rfl).mpr (Or.inr ⟨{0}, ?_, ?_, rfl⟩)
  · exact ⟨by simp, Finset.card_singleton 0⟩
  · ext i; simp

/-- At $q = 1$ on the edgeless graph on `Fin 2`, $(y, z) = (\frac{1}{2}\mathbf{1}, 1)$ is a
fractional LP feasible solution satisfying $0 \le y_i \le z$. -/
theorem fixedSizeLPFeasible_bot_fin_two_one_half :
    FixedSizeLPFeasible (⊥ : SimpleGraph (Fin 2)) 1 (fun _ ↦ (1 : ℝ) / 2) 1 := by
  refine ⟨fun i ↦ ?_, ?_, fun _ ↦ by norm_num, by norm_num⟩
  · simp
  · norm_num

/-- On the empty vertex type `Empty` at $q = 2$, the only mixed-binary feasible solution is
$(0, 0)$. -/
theorem fixedSizeIntFeasible_empty_two_iff (y : Empty → ℝ) (z : ℝ) :
    FixedSizeIntFeasible (⊥ : SimpleGraph Empty) 2 y z ↔ y = 0 ∧ z = 0 := by
  rw [fixedSizeIntFeasible_iff (by decide : 1 ≤ 2)]
  refine ⟨fun h ↦ h.elim id fun ⟨C, hC, _⟩ ↦ ?_, Or.inl⟩
  have h0 : C.card = 0 := by simp [C.eq_empty_of_isEmpty]
  exact absurd (hC.card_eq.symm.trans h0) (by decide)

/-- On `Empty` at $q = 2$, every mixed-binary feasible solution has objective value $0$. -/
theorem fixedSizeIntFeasible_empty_two_obj (y : Empty → ℝ) (z : ℝ)
    (h : FixedSizeIntFeasible (⊥ : SimpleGraph Empty) 2 y z) : fixedSizeObj y = 0 := by
  rw [((fixedSizeIntFeasible_empty_two_iff y z).mp h).1, fixedSizeObj_def]
  simp

/-- Power-clique equivalence on $P_4$ at $k = 2$: $\omega(\overline{P_4^2}) = \alpha_2(P_4) = 2$. -/
theorem auxGraph_pathGraph_four_two_cliqueNum :
    (auxGraph (SimpleGraph.pathGraph 4) 2).cliqueNum = 2 := by
  rw [← distIndepNum_eq_cliqueNum_auxGraph, SimpleGraph.distIndepNum_pathGraph_four_two]

/-- In the auxiliary graph $\overline{P_4^2}$, the endpoint pair $\{0, 3\}$ forms a $2$-clique. -/
theorem auxGraph_pathGraph_four_two_isNClique :
    (auxGraph (SimpleGraph.pathGraph 4) 2).IsNClique 2 {(0 : Fin 4), 3} := by
  refine ⟨?_, by decide⟩
  rw [← isDistIndepSet_iff_isClique_auxGraph]
  simpa using SimpleGraph.isDistIndepSet_two_pathGraph_four_endpoints

/-- Martins' discretized formulation on $P_4$ at $k = 2$ over $Q = \{1, 2, 3, 4\}$ admits a
feasible solution attaining the optimal value $\omega(\overline{P_4^2}) = 2$. -/
theorem exists_martinsDF_pathGraph_four_two :
    ∃ w x, MartinsDFFeasible (SimpleGraph.pathGraph 4) 2 {1, 2, 3, 4} w x ∧
      martinsDFObj {1, 2, 3, 4} x = 2 := by
  have hω : (auxGraph (SimpleGraph.pathGraph 4) 2).cliqueNum ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    rw [auxGraph_pathGraph_four_two_cliqueNum]
    decide
  simpa [auxGraph_pathGraph_four_two_cliqueNum] using
    exists_martinsDF_eq_cliqueNum (SimpleGraph.pathGraph 4) 2 hω

/-- In the compact fixed-size formulation on $\overline{P_4^2}$ at $q = 2$, the endpoint pair
$\{0, 3\}$ yields a mixed-binary feasible solution with objective value $2$. -/
theorem fixedSizeIntFeasible_auxGraph_pathGraph_four_two
    [DecidableRel (auxGraph (SimpleGraph.pathGraph 4) 2).Adj] :
    FixedSizeIntFeasible (auxGraph (SimpleGraph.pathGraph 4) 2) 2
      (fun i ↦ if i ∈ ({(0 : Fin 4), 3} : Finset (Fin 4)) then 1 else 0) 1 :=
  (fixedSizeIntFeasible_iff (by decide : 1 ≤ 2)).mpr
    (Or.inr ⟨{(0 : Fin 4), 3}, auxGraph_pathGraph_four_two_isNClique, rfl, rfl⟩)

end Witnesses

end Arxiv261120957
