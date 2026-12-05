module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunal Garg and Xi Yu, "Hybrid topology control: a dynamic leader-based distributed edge-addition
and deletion mechanism", arXiv:2603.13529v1 (submitted 2026-03-13, updated 2026-03-17),
https://arxiv.org/abs/2603.13529. Original paper copyright (c) 2026 Kunal Garg and Xi Yu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Preliminaries on Graph Laplacians, Spectral Connectivity, Diameter, Radius, and Center

This module formalizes Section 2 ("Preliminaries") of Kunal Garg and Xi Yu, *"Hybrid topology
control: a dynamic leader-based distributed edge-addition and deletion mechanism"*
(`IROS_main.tex`, lines 265–290, `\label{sec: Preliminaries}`),
directly on `Mathlib` and `PaperLib` `SimpleGraph` carriers without redefining the graph
Laplacian, eccentricity, diameter, radius, or center:

1. **Laplacian matrix and spectral connectivity**:
   - Connects the paper's combinatorial Laplacian definition $L = \mathcal{D} - \mathcal{A}$,
     degree matrix $\mathcal{D}_{ij} = \delta_{ij} \sum_k \mathcal{A}_{ik}$, and $\{0, 1\}$
     adjacency matrix $\mathcal{A}$ directly to `SimpleGraph.lapMatrix ℝ`,
     `SimpleGraph.degMatrix ℝ`, and `SimpleGraph.adjMatrix ℝ`.
   - Proves the bidirectional spectral connectivity characterization (`Mesbahi–Egerstedt`,
     Theorem 2.8) $0 < \lambda_2(L(G)) \iff G\text{ is connected}$ via
     `SimpleGraph.ascLapEigenvalue` on arbitrary nontrivial finite vertex types and on `Fin N`
     ($2 \le N$).
2. **Eccentricity, diameter, radius, and central nodes**:
   - Connects the paper's shortest-path eccentricity $e_G(v) = \max_{j \in \mathcal{V}} d_G(v, j)$
     and diameter $D(G) = \max_{i, j \in \mathcal{V}} d_G(i, j) = \max_{v \in \mathcal{V}} e_G(v)$
     to `SimpleGraph.eccent`, `SimpleGraph.ediam`, and `SimpleGraph.diam`.
   - Proves the Diestel sandwich $\mathrm{rad}(G) \le D(G) \le 2\,\mathrm{rad}(G)$ in both `ℕ∞`
     (`radius_le_ediam_and_ediam_le_two_mul_radius`) and `ℕ` on finite connected graphs
     (`radius_toNat_le_diam_and_diam_le_two_mul_radius_toNat`), deducing
     $\mathrm{rad}(G) \in [\lceil D(G)/2 \rceil, D(G)]$ in both integer arithmetic
     (`(G.diam + 1) / 2`) and real ceiling form (`Nat.ceil ((G.diam : ℝ) / 2)`).
   - Proves existence of a central node $v_c \in \arg\min_{v \in \mathcal{V}} e_G(v)$ in `G.center`
     minimizing eccentricity in both `ℕ∞` and `ℕ`.
3. **Concrete non-degenerate witness on `pathGraph 4` (`Fin 4`)**:
   - Certifies $0 < \lambda_2(L(P_4))$, $D(P_4) = 3$, $\mathrm{rad}(P_4) = 2$,
     $\lceil 3/2 \rceil = 2 \le \mathrm{rad}(P_4) \le 3$, and $1 \in \mathrm{center}(P_4)$.

## Main declarations

- **Laplacian matrix & spectral connectivity**:
  - `Papers.arxiv_2603_13529.lapMatrix_eq_degMatrix_sub_adjMatrix`
  - `Papers.arxiv_2603_13529.degMatrix_apply_eq_ite_sum_adjMatrix`
  - `Papers.arxiv_2603_13529.ascLapEigenvalue_one_pos_iff_connected`
  - `Papers.arxiv_2603_13529.ascLapEigenvalue_one_pos_iff_connected_fin`
  - `Papers.arxiv_2603_13529.ascLapEigenvalue_one_pos_iff_connected_of_two_le`
- **Eccentricity, diameter, radius & central nodes**:
  - `Papers.arxiv_2603_13529.ediam_eq_iSup_eccent_of_connected`
  - `Papers.arxiv_2603_13529.diam_eq_sSup_range_toNat_eccent_of_connected`
  - `Papers.arxiv_2603_13529.diam_eq_sSup_image_univ_dist_of_connected`
  - `Papers.arxiv_2603_13529.radius_le_ediam_and_ediam_le_two_mul_radius`
  - `Papers.arxiv_2603_13529.radius_toNat_le_diam_and_diam_le_two_mul_radius_toNat`
  - `Papers.arxiv_2603_13529.ceil_half_diam_le_radius_toNat`
  - `Papers.arxiv_2603_13529.radius_toNat_mem_ceil_half_diam_Icc`
  - `Papers.arxiv_2603_13529.exists_centralNode`
  - `Papers.arxiv_2603_13529.exists_centralNode_toNat`
- **Concrete witness on `pathGraph 4`**:
  - `Papers.arxiv_2603_13529.pathGraph_four_preliminaries_witness`

## Source correspondence

Corresponds to `IROS_main.tex`, Section 2
(`\label{sec: Preliminaries}`, lines 265–290):
- Lines 269–282 ($L = \mathcal{D} - \mathcal{A}$, adjacency and degree matrix entries):
  `lapMatrix_eq_degMatrix_sub_adjMatrix`, `degMatrix_apply_eq_ite_sum_adjMatrix`.
- Lines 283–284 (Mesbahi–Egerstedt, Theorem 2.8: $G$ is connected iff $\lambda_2(L(G)) > 0$):
  `ascLapEigenvalue_one_pos_iff_connected`, `ascLapEigenvalue_one_pos_iff_connected_fin`,
  `ascLapEigenvalue_one_pos_iff_connected_of_two_le`.
- Lines 285–286 (eccentricity $e_G(v) = \max_j d_G(v, j)$ and diameter
  $D(G) = \max_{i, j} d_G(i, j) = \max_v e_G(v)$):
  `ediam_eq_iSup_eccent_of_connected`, `diam_eq_sSup_range_toNat_eccent_of_connected`,
  `diam_eq_sSup_image_univ_dist_of_connected`.
- Lines 286–289 ($\mathrm{rad}(G) \le D(G) \le 2\,\mathrm{rad}(G)$ and
  $\mathrm{rad}(G) \in [\lceil D(G)/2 \rceil, D(G)]$):
  `radius_le_ediam_and_ediam_le_two_mul_radius`,
  `radius_toNat_le_diam_and_diam_le_two_mul_radius_toNat`,
  `ceil_half_diam_le_radius_toNat`, `radius_toNat_mem_ceil_half_diam_Icc`.
- Line 289 (central node $v_c \in \arg\min_{v \in \mathcal{V}} e_G(v)$):
  `exists_centralNode`, `exists_centralNode_toNat`.

## Formalization notes

Two routine formalization conventions are made explicit in signatures (see also
`Papers/arxiv_2603_13529/README.md`):
1. Line 266 includes a typographical swap in the notation sentence ("floor and ceiling functions
   are denoted as $\lceil \cdot \rceil$ and $\lfloor \cdot \rfloor$, respectively"), whereas line
   289 uses $\lceil D(\mathcal{G})/2 \rceil$ with its standard mathematical ceiling meaning; we use
   the standard ceiling `Nat.ceil` and `(G.diam + 1) / 2`.
2. Line 283 states connectivity iff $\lambda_2(L(\mathcal{G}(t))) > 0$; indexing a second
   eigenvalue $\lambda_2$ requires at least two vertices (`[Nontrivial V]` / `2 ≤ N`).
-/

public section

namespace Papers.arxiv_2603_13529

open SimpleGraph

/-! ### 1. Combinatorial Laplacian Matrix and Spectral Connectivity -/

section LaplacianAndConnectivity

/-- The real combinatorial Laplacian matrix of a finite simple graph equals the difference between
its degree matrix and its adjacency matrix: $L(G) = \mathcal{D}(G) - \mathcal{A}(G)$. -/
theorem lapMatrix_eq_degMatrix_sub_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ :=
  rfl

/-- Entrywise row-sum characterization of the degree matrix $\mathcal{D}(G)$ matching the paper's
definition $\mathcal{D}_{ij} = \sum_k \mathcal{A}_{ik}$ on the diagonal and $0$ off the diagonal. -/
theorem degMatrix_apply_eq_ite_sum_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    G.degMatrix ℝ i j = if i = j then ∑ k : V, G.adjMatrix ℝ i k else 0 := by
  rw [degMatrix, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    simpa only [adjMatrix_apply] using G.degree_eq_sum_if_adj (R := ℝ) i
  · rfl

/-- Spectral characterization of connectivity on any nontrivial finite vertex type
(Mesbahi–Egerstedt, Theorem 2.8): the second smallest Laplacian eigenvalue
$\lambda_2(L(G))$ is strictly positive if and only if $G$ is connected. -/
theorem ascLapEigenvalue_one_pos_iff_connected {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    0 < G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ↔ G.Connected := by
  rw [ascLapEigenvalue_one_eq_algebraicConnectivity, algebraicConnectivity_pos_iff_connected]

/-- Spectral characterization of connectivity for an $N$-agent network on `Fin N` with
`[Nontrivial (Fin N)]`: $\lambda_2(L(G)) > 0$ if and only if $G$ is connected. -/
theorem ascLapEigenvalue_one_pos_iff_connected_fin {N : ℕ} [Nontrivial (Fin N)]
    (G : SimpleGraph (Fin N)) :
    0 < G.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ↔ G.Connected :=
  ascLapEigenvalue_one_pos_iff_connected G

/-- Spectral characterization of connectivity for an $N$-agent network on `Fin N` with $2 \le N$:
$\lambda_2(L(G)) > 0$ if and only if $G$ is connected. -/
theorem ascLapEigenvalue_one_pos_iff_connected_of_two_le {N : ℕ} (hN : 2 ≤ N)
    (G : SimpleGraph (Fin N)) :
    0 < G.ascLapEigenvalue ⟨1, by rw [Fintype.card_fin]; omega⟩ ↔ G.Connected := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  exact ascLapEigenvalue_one_pos_iff_connected G

end LaplacianAndConnectivity

/-! ### 2. Eccentricity, Diameter, Radius, and Central Nodes -/

section MetricAndCenter

private lemma eccent_ne_top_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) : G.eccent u ≠ ⊤ := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  exact hv ▸ edist_ne_top_iff_reachable.mpr (hG u v)

private lemma ediam_ne_top_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.ediam ≠ ⊤ := by
  have : Nonempty V := hG.nonempty
  exact G.connected_iff_ediam_ne_top.mp hG

private lemma radius_ne_top_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.radius ≠ ⊤ := by
  have : Nonempty V := hG.nonempty
  exact G.radius_ne_top_iff.mpr hG

/-- On any connected graph, the extended diameter equals the supremum of vertex eccentricities:
`G.ediam = ⨆ v, G.eccent v` with `G.ediam ≠ ⊤` on finite graphs. -/
theorem ediam_eq_iSup_eccent_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    G.ediam = ⨆ v : V, G.eccent v := by
  have : Nonempty V := hG.nonempty
  rfl

/-- On any finite connected graph, the `ℕ`-valued diameter `G.diam` equals the supremum of the
`ℕ`-valued vertex eccentricities `(G.eccent v).toNat`. -/
theorem diam_eq_sSup_range_toNat_eccent_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.diam = sSup (Set.range fun v : V ↦ (G.eccent v).toNat) := by
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := ediam_ne_top_of_connected hG
  have hle : ∀ v : V, (G.eccent v).toNat ≤ G.diam := fun v ↦
    ENat.toNat_le_toNat G.eccent_le_ediam hed
  have hbdd : BddAbove (Set.range fun v : V ↦ (G.eccent v).toNat) :=
    ⟨G.diam, by rintro _ ⟨v, rfl⟩; exact hle v⟩
  obtain ⟨u₀, hu₀⟩ := G.exists_eccent_eq_ediam_of_finite
  have hu₀' : (G.eccent u₀).toNat = G.diam := congrArg ENat.toNat hu₀
  exact le_antisymm (hu₀' ▸ le_csSup hbdd ⟨u₀, rfl⟩)
    (csSup_le ⟨(G.eccent u₀).toNat, u₀, rfl⟩ (by rintro _ ⟨v, rfl⟩; exact hle v))

/-- On any finite connected graph, the `ℕ`-valued diameter `G.diam` equals the maximum inter-node
shortest-path distance $\max_{i, j \in V} d_G(i, j)$. -/
theorem diam_eq_sSup_image_univ_dist_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.diam = sSup ((fun p : V × V ↦ G.dist p.1 p.2) '' Set.univ) := by
  have : Nonempty V := hG.nonempty
  have hle : ∀ p : V × V, G.dist p.1 p.2 ≤ G.diam := fun _ ↦
    G.dist_le_diam (ediam_ne_top_of_connected hG)
  have hbdd : BddAbove ((fun p : V × V ↦ G.dist p.1 p.2) '' Set.univ) :=
    ⟨G.diam, by rintro _ ⟨p, -, rfl⟩; exact hle p⟩
  obtain ⟨u₀, v₀, huv₀⟩ := G.exists_dist_eq_diam
  refine le_antisymm ?_ ?_
  · exact huv₀ ▸ le_csSup hbdd ⟨(u₀, v₀), Set.mem_univ _, rfl⟩
  · exact csSup_le ⟨G.dist u₀ v₀, ⟨(u₀, v₀), Set.mem_univ _, rfl⟩⟩
      (by rintro _ ⟨p, -, rfl⟩; exact hle p)

/-- Extended radius-diameter sandwich on any nonempty vertex type (Diestel, Ch. 1):
$\mathrm{rad}(G) \le \mathrm{ediam}(G) \le 2\,\mathrm{rad}(G)$. -/
theorem radius_le_ediam_and_ediam_le_two_mul_radius {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    G.radius ≤ G.ediam ∧ G.ediam ≤ 2 * G.radius :=
  ⟨G.radius_le_ediam, G.ediam_le_two_mul_radius⟩

/-- Natural-number radius-diameter sandwich on any finite connected graph:
$\mathrm{rad}(G) \le D(G) \le 2\,\mathrm{rad}(G)$. -/
theorem radius_toNat_le_diam_and_diam_le_two_mul_radius_toNat {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.radius.toNat ≤ G.diam ∧ G.diam ≤ 2 * G.radius.toNat := by
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := ediam_ne_top_of_connected hG
  have hrad : G.radius ≠ ⊤ := radius_ne_top_of_connected hG
  have hrad_le : G.radius.toNat ≤ G.diam := ENat.toNat_le_toNat G.radius_le_ediam hed
  have hdiam_le : G.diam ≤ 2 * G.radius.toNat := by
    have h2 : (G.diam : ℕ∞) ≤ ((2 * G.radius.toNat : ℕ) : ℕ∞) := by
      rw [G.natCast_diam_eq_ediam_iff.mpr hed, Nat.cast_mul, Nat.cast_ofNat,
        ENat.natCast_toNat hrad]
      exact G.ediam_le_two_mul_radius
    exact Nat.cast_le.mp h2
  exact ⟨hrad_le, hdiam_le⟩

private lemma nat_ceil_half_eq_add_one_div_two (d : ℕ) :
    Nat.ceil ((d : ℝ) / 2) = (d + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le]
    have hle : d ≤ 2 * ((d + 1) / 2) := by omega
    have hleR : (d : ℝ) ≤ 2 * (((d + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  · have hceil : (d : ℝ) / 2 ≤ (Nat.ceil ((d : ℝ) / 2) : ℝ) := Nat.le_ceil _
    have hleR : (d : ℝ) ≤ (2 * Nat.ceil ((d : ℝ) / 2) : ℕ) := by
      push_cast
      linarith
    have hle : d ≤ 2 * Nat.ceil ((d : ℝ) / 2) := Nat.cast_le.mp hleR
    omega

/-- Integer-arithmetic ceiling-half lower bound and diameter upper bound for the radius of a finite
connected graph: $\lfloor (D(G) + 1) / 2 \rfloor \le \mathrm{rad}(G) \le D(G)$. -/
theorem ceil_half_diam_le_radius_toNat {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) :
    (G.diam + 1) / 2 ≤ G.radius.toNat ∧ G.radius.toNat ≤ G.diam := by
  obtain ⟨h1, h2⟩ := radius_toNat_le_diam_and_diam_le_two_mul_radius_toNat hG
  exact ⟨by omega, h1⟩

/-- Real-ceiling interval bound for the radius of a finite connected graph:
$\lceil D(G) / 2 \rceil \le \mathrm{rad}(G) \le D(G)$, equivalently
`G.radius.toNat ∈ Set.Icc (Nat.ceil ((G.diam : ℝ) / 2)) G.diam`. -/
theorem radius_toNat_mem_ceil_half_diam_Icc {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) :
    Nat.ceil ((G.diam : ℝ) / 2) ≤ G.radius.toNat ∧ G.radius.toNat ≤ G.diam := by
  rw [nat_ceil_half_eq_add_one_div_two]
  exact ceil_half_diam_le_radius_toNat G hG

/-- Every graph on a nonempty vertex type admits a central vertex $v_c \in \mathrm{center}(G)$
attaining the minimum eccentricity $e_G(v_c) = \min_{w \in V} e_G(w)$. -/
theorem exists_centralNode {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, v ∈ G.center ∧ ∀ w : V, G.eccent v ≤ G.eccent w := by
  obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
  exact ⟨v, hv, fun w ↦ hv.le.trans G.radius_le_eccent⟩

/-- Every finite connected graph admits a central vertex $v_c \in \mathrm{center}(G)$ whose
`ℕ`-valued eccentricity equals `G.radius.toNat` and minimizes `(G.eccent w).toNat` over all
vertices `w : V`. -/
theorem exists_centralNode_toNat {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ v : V, v ∈ G.center ∧ (G.eccent v).toNat = G.radius.toNat ∧
      ∀ w : V, (G.eccent v).toNat ≤ (G.eccent w).toNat := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
  have hv_nat : (G.eccent v).toNat = G.radius.toNat := congrArg ENat.toNat hv
  exact ⟨v, hv, hv_nat, fun w ↦
    hv_nat.le.trans (ENat.toNat_le_toNat G.radius_le_eccent (eccent_ne_top_of_connected hG w))⟩

end MetricAndCenter

/-! ### 3. Concrete Non-Degenerate Witness on `pathGraph 4` -/

section Witness

private lemma eccent_pathGraph_eq {n : ℕ} (i : Fin n) :
    (pathGraph n).eccent i = ↑(max i.val (n - 1 - i.val)) := by
  refine le_antisymm
    (eccent_le_iff _ _ |>.mpr fun j ↦ by rw [edist_pathGraph, Nat.cast_le]; omega) ?_
  rcases le_total i.val (n - 1 - i.val) with h | h
  · rw [max_eq_right h]
    calc (↑(n - 1 - i.val) : ℕ∞) = (pathGraph n).edist i ⟨n - 1, by omega⟩ := by
          rw [edist_pathGraph]; congr 1; dsimp only; omega
      _ ≤ (pathGraph n).eccent i := (pathGraph n).edist_le_eccent
  · rw [max_eq_left h]
    calc (↑i.val : ℕ∞) = (pathGraph n).edist i ⟨0, by omega⟩ := by simp [edist_pathGraph]
      _ ≤ (pathGraph n).eccent i := (pathGraph n).edist_le_eccent

private lemma radius_pathGraph_four : (pathGraph 4).radius = 2 := by
  refine le_antisymm ?_ ?_
  · calc (pathGraph 4).radius
        ≤ (pathGraph 4).eccent (1 : Fin 4) := (pathGraph 4).radius_le_eccent
      _ = 2 := by rw [eccent_pathGraph_eq]; decide
  · refine le_iInf fun i ↦ ?_
    rw [eccent_pathGraph_eq]
    have hi : 2 ≤ max i.val (4 - 1 - i.val) := by omega
    exact le_trans (by decide : (2 : ℕ∞) ≤ ((2 : ℕ) : ℕ∞)) (Nat.cast_le.mpr hi)

/-- Concrete non-degenerate witness on the $4$-vertex path graph `pathGraph 4` (`Fin 4`)
simultaneously instantiating all spectral and metric preliminaries:
- strictly positive second Laplacian eigenvalue $0 < \lambda_2(L(P_4))$,
- diameter $D(P_4) = 3$ and radius $\mathrm{rad}(P_4) = 2$ (with $\mathrm{rad}(P_4) < D(P_4)$),
- tight ceiling-half sandwich $(3 + 1) / 2 \le 2 \le 3$ and $\lceil 3 / 2 \rceil \le 2 \le 3$, and
- central vertex $(1 : \mathrm{Fin}\,4) \in \mathrm{center}(P_4)$. -/
theorem pathGraph_four_preliminaries_witness :
    0 < (pathGraph 4).ascLapEigenvalue ⟨1, by decide⟩ ∧
      (pathGraph 4).diam = 3 ∧
      (pathGraph 4).radius.toNat = 2 ∧
      ((pathGraph 4).diam + 1) / 2 ≤ (pathGraph 4).radius.toNat ∧
      (pathGraph 4).radius.toNat ≤ (pathGraph 4).diam ∧
      (1 : Fin 4) ∈ (pathGraph 4).center := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hpos : 0 < (pathGraph 4).ascLapEigenvalue ⟨1, by decide⟩ :=
    (ascLapEigenvalue_one_pos_iff_connected_of_two_le (by decide) (pathGraph 4)).mpr hconn
  have hdiam : (pathGraph 4).diam = 3 := diam_pathGraph 4
  have hrad : (pathGraph 4).radius.toNat = 2 := by
    rw [radius_pathGraph_four]; rfl
  obtain ⟨hceil, hle⟩ := ceil_half_diam_le_radius_toNat (pathGraph 4) hconn
  have hcenter : (1 : Fin 4) ∈ (pathGraph 4).center := by
    rw [mem_center_iff, eccent_pathGraph_eq, radius_pathGraph_four]
    decide
  exact ⟨hpos, hdiam, hrad, hceil, hle, hcenter⟩

end Witness

end Papers.arxiv_2603_13529
