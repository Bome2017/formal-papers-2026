module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Core Definitions for Hitting Time of Hamiltonicity in Bipartite Dirac Graphs

This module defines the graph-theoretic and probabilistic notions for the formalization of
arXiv:2606.11992v1 (*On the hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):

1. **Balanced bipartite Dirac graphs and expansion**: `IsBalancedBipartite`,
   `HasBipartiteDiracMargin`, `edgeFin`, `edgeCount`, `edgeBetween`, `extNeighbors`,
   `extBallNeighbors`, `IsBipartiteExpander`, `singleNeighborsTo`, and `multiNeighborsTo`.
2. **Two-factors, almost two-factors, Pósa rotations, and booster pairs**: `IsTwoFactor`,
   `IsAlmostTwoFactor`, `almostTwoFactorPotential`, `maxAlmostTwoFactorPotential`,
   `IsStronglyMaximalPath`, `IsPosaRotation`, `ReachableByPosaRotations`, `IsBoosterPair`,
   `IsGoodExpander`, and `smallVertices`.
3. **Random subgraph models and edge-ordering hitting times**: `subgraphBinomial`,
   `subgraphUniform`, `edgeOrderMeasure`, `processGraph`, `hittingTime`, `tauTwo`, `tauHam`,
   `Whp`, and `StochDom`, together with the deterministic bound `tauTwo_le_tauHam`.

## Main declarations

* `Papers.«arxiv-2606.11992».IsBalancedBipartite`,
  `Papers.«arxiv-2606.11992».HasBipartiteDiracMargin`: balanced bipartite graphs on `2n` vertices
  and the `(1/2 + ε)n` minimum-degree condition.
* `Papers.«arxiv-2606.11992».IsBipartiteExpander`, `Papers.«arxiv-2606.11992».singleNeighborsTo`,
  `Papers.«arxiv-2606.11992».multiNeighborsTo`: `(α n, 2)`-expansion and `Γ^{=1}`, `Γ^{≥ 2}`
  neighborhoods.
* `Papers.«arxiv-2606.11992».IsTwoFactor`, `Papers.«arxiv-2606.11992».IsAlmostTwoFactor`,
  `Papers.«arxiv-2606.11992».almostTwoFactorPotential`,
  `Papers.«arxiv-2606.11992».maxAlmostTwoFactorPotential`: spanning 2-regular subgraphs, almost
  2-factors, and the potential functions `ℓ(H)` and `L(G)`.
* `Papers.«arxiv-2606.11992».IsStronglyMaximalPath`, `Papers.«arxiv-2606.11992».IsPosaRotation`,
  `Papers.«arxiv-2606.11992».ReachableByPosaRotations`, `Papers.«arxiv-2606.11992».IsBoosterPair`,
  `Papers.«arxiv-2606.11992».IsGoodExpander`, `Papers.«arxiv-2606.11992».smallVertices`: Pósa
  rotations, strongly maximal paths, booster pairs, and low-degree vertices.
* `Papers.«arxiv-2606.11992».subgraphBinomial`, `Papers.«arxiv-2606.11992».subgraphUniform`,
  `Papers.«arxiv-2606.11992».edgeOrderMeasure`, `Papers.«arxiv-2606.11992».processGraph`,
  `Papers.«arxiv-2606.11992».hittingTime`, `Papers.«arxiv-2606.11992».tauTwo`,
  `Papers.«arxiv-2606.11992».tauHam`, `Papers.«arxiv-2606.11992».tauTwo_le_tauHam`: random
  subgraph models `G_p` and `G_m`, the uniform random edge-ordering process, hitting times `τ_2`
  and `τ_ℋ`, and the deterministic inequality `τ_2(G) ≤ τ_ℋ(G)`.

## Source correspondence

* `arxiv__1_.tex` (Section 1, lines 211–215; Section 2.1,
  lines 266–276; Section 2.2, lines 282–286; Section 2.5, lines 350–360; Section 3.2,
  line 413; Section 3.4, lines 626–632, 678–686, 710–715).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal Topology

/-! ### 1. Balanced Bipartite Graphs, Neighborhoods, and Expansion -/

section EdgeAndDegDefs

variable {V : Type*} [Fintype V]

/-- The classical edge finset `E(G)` of a simple graph `G` on a finite vertex type. -/
noncomputable def edgeFin (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical exact G.edgeFinset

/-- The edge count `e(G) = |E(G)|` of `G`. -/
noncomputable def edgeCount (G : SimpleGraph V) : ℕ := #(edgeFin G)

/-- Definitional expansion of `edgeCount`. -/
theorem edgeCount_def (G : SimpleGraph V) : edgeCount G = #(edgeFin G) := rfl

/-- Membership in `edgeFin G` is equivalent to membership in `G.edgeSet`. -/
@[simp]
theorem mem_edgeFin_iff {G : SimpleGraph V} {e : Sym2 V} : e ∈ edgeFin G ↔ e ∈ G.edgeSet := by
  classical
  simp [edgeFin]

/-- Agreement of `edgeFin G` with `G.edgeFinset` for any `[DecidableRel G.Adj]`. -/
theorem edgeFin_eq_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeFin G = G.edgeFinset := by
  ext e
  simp

/-- `edgeCount G` equals `G.edgeSet.ncard`. -/
theorem edgeCount_eq_ncard (G : SimpleGraph V) : edgeCount G = G.edgeSet.ncard := by
  classical
  rw [edgeCount, edgeFin, ← Set.ncard_coe_finset, coe_edgeFinset]

/-- Monotonicity of `edgeFin` under spanning subgraphs. -/
theorem edgeFin_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : edgeFin G₁ ⊆ edgeFin G₂ := fun _ he ↦
  mem_edgeFin_iff.mpr (edgeSet_mono h (mem_edgeFin_iff.mp he))

/-- Monotonicity of `edgeCount` under spanning subgraphs. -/
theorem edgeCount_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : edgeCount G₁ ≤ edgeCount G₂ :=
  Finset.card_le_card (edgeFin_mono h)

/-- Classical degree of a vertex `v` in `G`. -/
noncomputable def deg (G : SimpleGraph V) (v : V) : ℕ := by
  classical exact G.degree v

/-- Definitional expansion of `deg`. -/
theorem deg_def (G : SimpleGraph V) (v : V) :
    deg G v = (by classical exact G.degree v) := rfl

/-- Agreement of `deg G v` with `G.degree v` for any `[DecidableRel G.Adj]`. -/
theorem deg_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    deg G v = G.degree v := by
  classical
  rw [deg_def]
  congr!

/-- Classical maximum degree `Δ(G)` of `G`. -/
noncomputable def maxDeg (G : SimpleGraph V) : ℕ := by
  classical exact G.maxDegree

/-- Definitional expansion of `maxDeg`. -/
theorem maxDeg_def (G : SimpleGraph V) :
    maxDeg G = (by classical exact G.maxDegree) := rfl

/-- Agreement of `maxDeg G` with `G.maxDegree` for any `[DecidableRel G.Adj]`. -/
theorem maxDeg_eq_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDeg G = G.maxDegree := by
  classical
  rw [maxDeg_def]
  congr!

/-- Classical minimum degree `δ(G)` of `G`. -/
noncomputable def minDeg (G : SimpleGraph V) : ℕ := by
  classical exact G.minDegree

/-- Definitional expansion of `minDeg`. -/
theorem minDeg_def (G : SimpleGraph V) :
    minDeg G = (by classical exact G.minDegree) := rfl

/-- Agreement of `minDeg G` with `G.minDegree` for any `[DecidableRel G.Adj]`. -/
theorem minDeg_eq_minDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    minDeg G = G.minDegree := by
  classical
  rw [minDeg_def]
  congr!

/-- `G` satisfies the bipartite `ε`-super-Dirac minimum degree condition `δ(G) ≥ (1/2 + ε)n`. -/
def HasBipartiteDiracMargin (G : SimpleGraph V) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ v : V, ((1 / 2 + ε) * (n : ℝ)) ≤ (deg G v : ℝ)

/-- Definitional expansion of `HasBipartiteDiracMargin`. -/
theorem hasBipartiteDiracMargin_def (G : SimpleGraph V) (n : ℕ) (ε : ℝ) :
    HasBipartiteDiracMargin G n ε = ∀ v : V, ((1 / 2 + ε) * (n : ℝ)) ≤ (deg G v : ℝ) := rfl

end EdgeAndDegDefs

section GraphDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple graph `G` on `V` is a *balanced bipartite graph* with bipartition `(A, B)` and part
size `n` if `G` is bipartite with parts `A, B` covering `V` and `#A = #B = n`. -/
def IsBalancedBipartite (G : SimpleGraph V) (A B : Finset V) (n : ℕ) : Prop :=
  G.IsBipartiteWith (A : Set V) (B : Set V) ∧ A ∪ B = Finset.univ ∧ #A = n ∧ #B = n

/-- Definitional expansion of `IsBalancedBipartite`. -/
theorem isBalancedBipartite_def (G : SimpleGraph V) (A B : Finset V) (n : ℕ) :
    IsBalancedBipartite G A B n =
      (G.IsBipartiteWith (A : Set V) (B : Set V) ∧ A ∪ B = Finset.univ ∧ #A = n ∧ #B = n) := rfl

/-- Total vertex count of a balanced bipartite graph with part size `n` is `2 * n`. -/
theorem IsBalancedBipartite.card_eq {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (h : IsBalancedBipartite G A B n) : Fintype.card V = 2 * n := by
  have hdisj : Disjoint A B := Finset.disjoint_coe.mp h.1.disjoint
  have hA : #A = n := h.2.2.1
  have hB : #B = n := h.2.2.2
  calc
    Fintype.card V = #(Finset.univ : Finset V) := (Finset.card_univ).symm
    _ = #(A ∪ B) := by rw [h.2.1]
    _ = #A + #B := Finset.card_union_of_disjoint hdisj
    _ = 2 * n := by omega

/-- The finset `E_G(S, T)` of edges of `G` with one endpoint in `S` and one endpoint in `T`. -/
noncomputable def edgeBetween (G : SimpleGraph V) (S T : Finset V) : Finset (Sym2 V) :=
  (edgeFin G).filter fun e ↦ ∃ u ∈ S, ∃ v ∈ T, e = s(u, v)

/-- Definitional expansion of `edgeBetween`. -/
theorem edgeBetween_def (G : SimpleGraph V) (S T : Finset V) :
    edgeBetween G S T = (edgeFin G).filter fun e ↦ ∃ u ∈ S, ∃ v ∈ T, e = s(u, v) := rfl

@[simp]
theorem mem_edgeBetween_iff {G : SimpleGraph V} {S T : Finset V} {e : Sym2 V} :
    e ∈ edgeBetween G S T ↔ e ∈ G.edgeSet ∧ ∃ u ∈ S, ∃ v ∈ T, e = s(u, v) := by
  simp [edgeBetween]

/-- The exterior neighborhood `N_G(X) = Γ_G(X) \ X` of a vertex subset `X`. -/
noncomputable def extNeighbors (G : SimpleGraph V) (X : Finset V) : Finset V := by
  classical
  exact (Finset.univ \ X).filter fun v ↦ ∃ u ∈ X, G.Adj u v

/-- Definitional expansion of `extNeighbors`. -/
theorem extNeighbors_def (G : SimpleGraph V) (X : Finset V) :
    extNeighbors G X =
      (by classical exact (Finset.univ \ X).filter fun v ↦ ∃ u ∈ X, G.Adj u v) := rfl

@[simp]
theorem mem_extNeighbors_iff {G : SimpleGraph V} {X : Finset V} {v : V} :
    v ∈ extNeighbors G X ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v := by
  classical
  simp [extNeighbors]

/-- The exterior `t`-ball `N_G^t(X)` of vertices outside `X` at graph distance at most `t` from
`X`. -/
noncomputable def extBallNeighbors (G : SimpleGraph V) (t : ℕ) (X : Finset V) : Finset V := by
  classical
  exact (Finset.univ \ X).filter fun v ↦ ∃ u ∈ X, G.Reachable u v ∧ G.dist u v ≤ t

@[simp]
theorem mem_extBallNeighbors_iff {G : SimpleGraph V} {t : ℕ} {X : Finset V} {v : V} :
    v ∈ extBallNeighbors G t X ↔ v ∉ X ∧ ∃ u ∈ X, G.Reachable u v ∧ G.dist u v ≤ t := by
  classical
  simp [extBallNeighbors]

/-- `H` is an `(α n, 2)`-expander with respect to bipartition `(A, B)` if every `X ⊆ A` with
`|X| ≤ α n` satisfies `|N_H(X)| ≥ 2|X|` and every `Y ⊆ B` with `|Y| ≤ α n` satisfies
`|N_H(Y)| ≥ 2|Y|`. -/
def IsBipartiteExpander (H : SimpleGraph V) (A B : Finset V) (α : ℝ) (n : ℕ) : Prop :=
  (∀ X ⊆ A, (#X : ℝ) ≤ α * (n : ℝ) → 2 * #X ≤ #(extNeighbors H X)) ∧
    (∀ Y ⊆ B, (#Y : ℝ) ≤ α * (n : ℝ) → 2 * #Y ≤ #(extNeighbors H Y))

/-- Definitional expansion of `IsBipartiteExpander`. -/
theorem isBipartiteExpander_def (H : SimpleGraph V) (A B : Finset V) (α : ℝ) (n : ℕ) :
    IsBipartiteExpander H A B α n =
      ((∀ X ⊆ A, (#X : ℝ) ≤ α * (n : ℝ) → 2 * #X ≤ #(extNeighbors H X)) ∧
        (∀ Y ⊆ B, (#Y : ℝ) ≤ α * (n : ℝ) → 2 * #Y ≤ #(extNeighbors H Y))) := rfl

/-- Vertices in `Y` having exactly one neighbor in `S` (`Γ^{=1}(S)`). -/
noncomputable def singleNeighborsTo (G : SimpleGraph V) (Y S : Finset V) : Finset V := by
  classical
  exact Y.filter fun v ↦ #(S.filter fun u ↦ G.Adj u v) = 1

omit [Fintype V] [DecidableEq V] in
/-- Definitional expansion of `singleNeighborsTo`. -/
theorem singleNeighborsTo_def (G : SimpleGraph V) (Y S : Finset V) :
    singleNeighborsTo G Y S =
      (by classical exact Y.filter fun v ↦ #(S.filter fun u ↦ G.Adj u v) = 1) := rfl

omit [Fintype V] [DecidableEq V] in
theorem mem_singleNeighborsTo_iff {G : SimpleGraph V} {Y S : Finset V} {v : V}
    [DecidablePred (G.Adj · v)] :
    v ∈ singleNeighborsTo G Y S ↔ v ∈ Y ∧ #(S.filter fun u ↦ G.Adj u v) = 1 := by
  classical
  simp only [singleNeighborsTo, Finset.mem_filter]
  congr!

/-- Vertices in `Y` having at least two neighbors in `S` (`Γ^{≥ 2}(S)`). -/
noncomputable def multiNeighborsTo (G : SimpleGraph V) (Y S : Finset V) : Finset V := by
  classical
  exact Y.filter fun v ↦ 2 ≤ #(S.filter fun u ↦ G.Adj u v)

omit [Fintype V] [DecidableEq V] in
/-- Definitional expansion of `multiNeighborsTo`. -/
theorem multiNeighborsTo_def (G : SimpleGraph V) (Y S : Finset V) :
    multiNeighborsTo G Y S =
      (by classical exact Y.filter fun v ↦ 2 ≤ #(S.filter fun u ↦ G.Adj u v)) := rfl

omit [Fintype V] [DecidableEq V] in
theorem mem_multiNeighborsTo_iff {G : SimpleGraph V} {Y S : Finset V} {v : V}
    [DecidablePred (G.Adj · v)] :
    v ∈ multiNeighborsTo G Y S ↔ v ∈ Y ∧ 2 ≤ #(S.filter fun u ↦ G.Adj u v) := by
  classical
  simp only [multiNeighborsTo, Finset.mem_filter]
  congr!

/-- Low-degree vertices `SMALL(H) = {v ∈ V : deg_H(v) ≤ ξ log n}`. -/
noncomputable def smallVertices (H : SimpleGraph V) (ξ : ℝ) (n : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ (deg H v : ℝ) ≤ ξ * Real.log (n : ℝ)

omit [DecidableEq V] in
/-- Definitional expansion of `smallVertices`. -/
theorem smallVertices_def (H : SimpleGraph V) (ξ : ℝ) (n : ℕ) :
    smallVertices H ξ n =
      (by classical exact Finset.univ.filter fun v ↦ (deg H v : ℝ) ≤ ξ * Real.log (n : ℝ)) := rfl

omit [DecidableEq V] in
@[simp]
theorem mem_smallVertices_iff {H : SimpleGraph V} {ξ : ℝ} {n : ℕ} {v : V} :
    v ∈ smallVertices H ξ n ↔ (deg H v : ℝ) ≤ ξ * Real.log (n : ℝ) := by
  classical
  simp [smallVertices]

end GraphDefs

/-! ### 2. Two-Factors, Almost Two-Factors, Pósa Rotations, and Boosters -/

section FactorsBasic

variable {V : Type*} [Fintype V]

/-- A simple graph `H` on `V` is a spanning *2-factor* if every vertex has degree `2` in `H`. -/
def IsTwoFactor (H : SimpleGraph V) : Prop :=
  ∀ v : V, deg H v = 2

/-- Definitional expansion of `IsTwoFactor`. -/
theorem isTwoFactor_def (H : SimpleGraph V) : IsTwoFactor H = ∀ v : V, deg H v = 2 := rfl

/-- A simple graph `H` on `V` is an *almost 2-factor* if every vertex has degree at most `2` and
all vertices of degree strictly less than `2` lie in a single connected component of `H`
(equivalently, every connected component of `H` is a cycle, except possibly one path component). -/
def IsAlmostTwoFactor (H : SimpleGraph V) : Prop :=
  (∀ v : V, deg H v ≤ 2) ∧
    ∀ u v : V, deg H u < 2 → deg H v < 2 → H.Reachable u v

/-- Definitional expansion of `IsAlmostTwoFactor`. -/
theorem isAlmostTwoFactor_def (H : SimpleGraph V) :
    IsAlmostTwoFactor H =
      ((∀ v : V, deg H v ≤ 2) ∧ ∀ u v : V, deg H u < 2 → deg H v < 2 → H.Reachable u v) := rfl

/-- Every 2-factor is an almost 2-factor. -/
theorem IsTwoFactor.isAlmostTwoFactor {H : SimpleGraph V} (h : IsTwoFactor H) :
    IsAlmostTwoFactor H :=
  ⟨fun v ↦ (h v).le, fun u _ hu ↦ by have := h u; omega⟩

/-- The edge count of a connected component `C` of `H`. -/
noncomputable def componentEdgeCount (H : SimpleGraph V) (C : H.ConnectedComponent) : ℕ := by
  classical
  exact #((edgeFin H).filter fun e ↦ ∀ v ∈ e, H.connectedComponentMk v = C)

/-- Definitional expansion of `componentEdgeCount`. -/
theorem componentEdgeCount_def (H : SimpleGraph V) (C : H.ConnectedComponent) :
    componentEdgeCount H C =
      (by classical exact #((edgeFin H).filter fun e ↦ ∀ v ∈ e, H.connectedComponentMk v = C)) :=
  rfl

/-- The potential `ℓ(H)` of an almost 2-factor `H`: the edge count of the unique path component if
`H` is not a 2-factor, and the maximum edge count over cycle components if `H` is a 2-factor. -/
noncomputable def almostTwoFactorPotential (H : SimpleGraph V) : ℕ := by
  classical
  exact if h : IsTwoFactor H then
    Finset.univ.sup fun C : H.ConnectedComponent ↦ componentEdgeCount H C
  else
    let S := Finset.univ.filter fun v : V ↦ deg H v < 2
    if hv : S.Nonempty then
      componentEdgeCount H (H.connectedComponentMk (hv.choose))
    else 0

/-- Definitional expansion of `almostTwoFactorPotential`. -/
theorem almostTwoFactorPotential_def (H : SimpleGraph V) :
    almostTwoFactorPotential H =
      by
        classical
        exact if h : IsTwoFactor H then
          Finset.univ.sup fun C : H.ConnectedComponent ↦ componentEdgeCount H C
        else
          let S := Finset.univ.filter fun v : V ↦ deg H v < 2
          if hv : S.Nonempty then
            componentEdgeCount H (H.connectedComponentMk (hv.choose))
          else 0 := rfl

/-- The maximum potential `L(G) = max {ℓ(H) : H ≤ G is an almost 2-factor}` (with `L(G) = 0` when
`G` has no almost 2-factor). -/
noncomputable def maxAlmostTwoFactorPotential (G : SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (SimpleGraph V)).filter fun H ↦ H ≤ G ∧ IsAlmostTwoFactor H).sup
    almostTwoFactorPotential

/-- Definitional expansion of `maxAlmostTwoFactorPotential`. -/
theorem maxAlmostTwoFactorPotential_def (G : SimpleGraph V) :
    maxAlmostTwoFactorPotential G =
      by
        classical
        exact
          ((Finset.univ : Finset (SimpleGraph V)).filter fun H ↦ H ≤ G ∧ IsAlmostTwoFactor H).sup
            almostTwoFactorPotential := rfl

end FactorsBasic

section FactorsAndRotations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A single Pósa rotation obtaining path `Q` from path `P` with fixed initial endpoint `u`. -/
def IsPosaRotation (G : SimpleGraph V) {u v w : V}
    (P : G.Walk u v) (Q : G.Walk u w) : Prop :=
  P.IsPath ∧ Q.IsPath ∧ Q.support.toFinset = P.support.toFinset ∧
    ∃ (i : ℕ), i + 1 < P.length ∧
      G.Adj v (P.getVert i) ∧ w = P.getVert (i + 1) ∧
      ∀ e ∈ Q.edges, e ∈ P.edges ∨ e = s(v, P.getVert i)

/-- Reachability from `P` via a finite sequence of two-sided Pósa rotations (allowing rotations
at either endpoint via path reversal). -/
inductive ReachableByPosaRotations (G : SimpleGraph V) :
    ∀ {u₁ v₁ u₂ v₂ : V}, G.Walk u₁ v₁ → G.Walk u₂ v₂ → Prop
  | refl {u v : V} (P : G.Walk u v) (hP : P.IsPath) : ReachableByPosaRotations G P P
  | rev {u₁ v₁ u₂ v₂ : V} {P : G.Walk u₁ v₁} {Q : G.Walk u₂ v₂} :
      ReachableByPosaRotations G P Q → ReachableByPosaRotations G P Q.reverse
  | step {u₁ v₁ u₂ v₂ v₃ : V} {P : G.Walk u₁ v₁} {Q : G.Walk u₂ v₂} {R : G.Walk u₂ v₃} :
      ReachableByPosaRotations G P Q → IsPosaRotation G Q R → ReachableByPosaRotations G P R

/-- A path `P : G.Walk u v` is *strongly maximal* in `G` if `P.IsPath`, no cycle in `G` has the
same vertex support as `P`, and no path reachable from `P` by two-sided Pósa rotations can be
extended to a vertex outside `P.support.toFinset`. -/
def IsStronglyMaximalPath (G : SimpleGraph V) {u v : V} (P : G.Walk u v) : Prop :=
  P.IsPath ∧
    (∀ (x : V) (C : G.Walk x x), C.IsCycle → C.support.toFinset ≠ P.support.toFinset) ∧
    (∀ (a b : V) (Q : G.Walk a b), ReachableByPosaRotations G P Q →
      ∀ z ∉ P.support.toFinset, ¬ G.Adj b z)

/-- Adjoining a set of edges `E` to a simple graph `R`. -/
def addEdges (R : SimpleGraph V) (E : Set (Sym2 V)) : SimpleGraph V :=
  R ⊔ SimpleGraph.fromEdgeSet E

omit [Fintype V] [DecidableEq V] in
/-- Definitional expansion of `addEdges`. -/
theorem addEdges_def (R : SimpleGraph V) (E : Set (Sym2 V)) :
    addEdges R E = R ⊔ SimpleGraph.fromEdgeSet E := rfl

/-- A pair `{e₁, e₂} ⊆ E(G) \ E(R)` is a *booster pair* for `R` in `G` if `R' = R ∪ {e₁, e₂}` is
either Hamiltonian or satisfies `L(R') > L(R)`. -/
def IsBoosterPair (G R : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ∈ edgeFin G ∧ e₂ ∈ edgeFin G ∧ e₁ ∉ edgeFin R ∧ e₂ ∉ edgeFin R ∧ e₁ ≠ e₂ ∧
    let R' := addEdges R {e₁, e₂}
    R'.IsHamiltonian ∨ maxAlmostTwoFactorPotential R < maxAlmostTwoFactorPotential R'

/-- Definitional expansion of `IsBoosterPair`. -/
theorem isBoosterPair_def (G R : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    IsBoosterPair G R e₁ e₂ =
      (e₁ ∈ edgeFin G ∧ e₂ ∈ edgeFin G ∧ e₁ ∉ edgeFin R ∧ e₂ ∉ edgeFin R ∧ e₁ ≠ e₂ ∧
        let R' := addEdges R {e₁, e₂}
        R'.IsHamiltonian ∨ maxAlmostTwoFactorPotential R < maxAlmostTwoFactorPotential R') := rfl

/-- A spanning subgraph `R ≤ G` is a *good `(α n, 2)`-expander* if `R` is connected,
non-Hamiltonian, an `(α n, 2)`-expander, has `L(R) > 0`, and satisfies `e(R) ≤ 5 ξ n log n`. -/
def IsGoodExpander (G R : SimpleGraph V) (A B : Finset V) (α ξ : ℝ) (n : ℕ) : Prop :=
  R ≤ G ∧ R.Connected ∧ ¬ R.IsHamiltonian ∧ IsBipartiteExpander R A B α n ∧
    0 < maxAlmostTwoFactorPotential R ∧ (edgeCount R : ℝ) ≤ 5 * ξ * (n : ℝ) * Real.log (n : ℝ)

/-- Definitional expansion of `IsGoodExpander`. -/
theorem isGoodExpander_def (G R : SimpleGraph V) (A B : Finset V) (α ξ : ℝ) (n : ℕ) :
    IsGoodExpander G R A B α ξ n =
      (R ≤ G ∧ R.Connected ∧ ¬ R.IsHamiltonian ∧ IsBipartiteExpander R A B α n ∧
        0 < maxAlmostTwoFactorPotential R ∧
        (edgeCount R : ℝ) ≤ 5 * ξ * (n : ℝ) * Real.log (n : ℝ)) := rfl

end FactorsAndRotations

/-! ### 3. Random Subgraph Models and Edge-Ordering Hitting Times -/

section RandomModels

variable {V : Type*} [Fintype V]

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFin (G : SimpleGraph V) :
    MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-- Canonical equivalence `edgeFin G ≃ Fin (edgeCount G)`. -/
noncomputable def edgeFinEquiv (G : SimpleGraph V) : edgeFin G ≃ Fin (edgeCount G) :=
  (Fintype.equivFin (edgeFin G)).trans (finCongr (Fintype.card_coe (edgeFin G)))

/-- The binomial random subgraph model `G_p` obtained by retaining each edge of `G` independently
with probability `p : unitInterval`. -/
noncomputable def subgraphBinomial (G : SimpleGraph V) (p : unitInterval) :
    Measure (SimpleGraph V) :=
  (setBer(G.edgeSet, p)).map SimpleGraph.fromEdgeSet

omit [Fintype V] in
/-- Definitional expansion of `subgraphBinomial`. -/
theorem subgraphBinomial_def (G : SimpleGraph V) (p : unitInterval) :
    subgraphBinomial G p = (setBer(G.edgeSet, p)).map SimpleGraph.fromEdgeSet := rfl

/-- The uniform `m`-edge random subgraph model `G_m` chosen uniformly among all spanning subgraphs
of `G` with exactly `m` edges. -/
noncomputable def subgraphUniform (G : SimpleGraph V) (m : ℕ) : Measure (SimpleGraph V) :=
  ProbabilityTheory.uniformOn {H : SimpleGraph V | H ≤ G ∧ edgeCount H = m}

/-- Definitional expansion of `subgraphUniform`. -/
theorem subgraphUniform_def (G : SimpleGraph V) (m : ℕ) :
    subgraphUniform G m =
      ProbabilityTheory.uniformOn {H : SimpleGraph V | H ≤ G ∧ edgeCount H = m} := rfl

/-- The uniform probability measure on all `e(G)!` orderings of the edges of `G`. -/
noncomputable def edgeOrderMeasure (G : SimpleGraph V) : Measure (Equiv.Perm (edgeFin G)) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (edgeFin G)))

/-- Definitional expansion of `edgeOrderMeasure`. -/
theorem edgeOrderMeasure_def (G : SimpleGraph V) :
    edgeOrderMeasure G =
      ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (edgeFin G))) := rfl

/-- The `t`-th graph `G_t` in the random subgraph process associated to edge ordering `σ`. -/
noncomputable def processGraph (G : SimpleGraph V) (σ : Equiv.Perm (edgeFin G)) (t : ℕ) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    {e : Sym2 V | ∃ (i : Fin (edgeCount G)), i.val < t ∧
      (σ ((edgeFinEquiv G).symm i) : Sym2 V) = e}

/-- Definitional expansion of `processGraph`. -/
theorem processGraph_def (G : SimpleGraph V) (σ : Equiv.Perm (edgeFin G)) (t : ℕ) :
    processGraph G σ t =
      SimpleGraph.fromEdgeSet
        {e : Sym2 V | ∃ (i : Fin (edgeCount G)), i.val < t ∧
          (σ ((edgeFinEquiv G).symm i) : Sym2 V) = e} := rfl

/-- The hitting time `τ(𝒫)` of a graph property `𝒫` along the edge ordering `σ`: the smallest
`t ≤ e(G)` such that `G_t ∈ 𝒫` (defaulting to `e(G)` if `G_{e(G)} ∉ 𝒫`). -/
noncomputable def hittingTime (G : SimpleGraph V) (P : SimpleGraph V → Prop)
    (σ : Equiv.Perm (edgeFin G)) : ℕ := by
  classical
  exact if h : ∃ t ≤ edgeCount G, P (processGraph G σ t) then
    Nat.find h
  else
    edgeCount G

/-- Definitional expansion of `hittingTime`. -/
theorem hittingTime_def (G : SimpleGraph V) (P : SimpleGraph V → Prop)
    (σ : Equiv.Perm (edgeFin G)) :
    hittingTime G P σ =
      by
        classical
        exact if h : ∃ t ≤ edgeCount G, P (processGraph G σ t) then
          Nat.find h
        else
          edgeCount G := rfl

/-- The hitting time `τ_2(G)` for minimum degree at least `2`. -/
noncomputable def tauTwo (G : SimpleGraph V) (σ : Equiv.Perm (edgeFin G)) : ℕ :=
  hittingTime G (fun H ↦ 2 ≤ minDeg H) σ

/-- Definitional expansion of `tauTwo`. -/
theorem tauTwo_def (G : SimpleGraph V) (σ : Equiv.Perm (edgeFin G)) :
    tauTwo G σ = hittingTime G (fun H ↦ 2 ≤ minDeg H) σ := rfl

/-- The hitting time `τ_ℋ(G)` for Hamiltonicity. -/
noncomputable def tauHam [DecidableEq V] (G : SimpleGraph V) (σ : Equiv.Perm (edgeFin G)) : ℕ :=
  hittingTime G SimpleGraph.IsHamiltonian σ

/-- Definitional expansion of `tauHam`. -/
theorem tauHam_def [DecidableEq V] (G : SimpleGraph V) (σ : Equiv.Perm (edgeFin G)) :
    tauHam G σ = hittingTime G SimpleGraph.IsHamiltonian σ := rfl

/-- A sequence of events `(E_n)` occurs *with high probability* (`whp`) under probability measures
`(μ_n)` if `lim_{n → ∞} (μ_n).real (E_n) = 1`. -/
def Whp {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (μ : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) : Prop :=
  Tendsto (fun n ↦ (μ n).real (E n)) atTop (nhds 1)

/-- Definitional expansion of `Whp`. -/
theorem whp_def {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (μ : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) :
    Whp μ E = Tendsto (fun n ↦ (μ n).real (E n)) atTop (nhds 1) := rfl

/-- Real random variable `X` *stochastically dominates* `Y` if `∀ t : ℝ, ℙ(X ≥ t) ≥ ℙ(Y ≥ t)`. -/
def StochDom {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ) : Prop :=
  ∀ t : ℝ, μ₂.real {ω | t ≤ Y ω} ≤ μ₁.real {ω | t ≤ X ω}

/-- Definitional expansion of `StochDom`. -/
theorem stochDom_def {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ) :
    StochDom μ₁ μ₂ X Y = ∀ t : ℝ, μ₂.real {ω | t ≤ Y ω} ≤ μ₁.real {ω | t ≤ X ω} := rfl

/-- Every Hamiltonian simple graph on `3 ≤ Fintype.card V` vertices has minimum degree at least
`2`. -/
theorem two_le_minDeg_of_isHamiltonian [DecidableEq V] {H : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V) (hH : H.IsHamiltonian) : 2 ≤ minDeg H := by
  classical
  obtain ⟨a, c, hc⟩ := hH (by omega)
  have : Nonempty V := ⟨a⟩
  have hc_cyc := hc.isCycle
  have hdeg_all : ∀ v : V, 2 ≤ H.degree v := by
    intro v
    have hv_mem : v ∈ c.support := hc.mem_support v
    let c' := c.rotate v hv_mem
    have hc'_cyc : c'.IsCycle := hc_cyc.rotate hv_mem
    have hnot_nil : ¬ c'.Nil := hc'_cyc.not_nil
    have hadj₁ : H.Adj v c'.snd := c'.adj_snd hnot_nil
    have hadj₂ : H.Adj c'.penultimate v := c'.adj_penultimate hnot_nil
    have hlen_c' : 3 ≤ c'.length := hc'_cyc.three_le_length
    have hne : c'.snd ≠ c'.penultimate := by
      have hpath : c'.tail.IsPath := hc'_cyc.isPath_tail
      have hget0 : c'.tail.getVert 0 = c'.snd := Walk.getVert_zero _
      have hget_pen : c'.tail.getVert (c'.tail.length - 1) = c'.penultimate := by
        rcases hc' : c' with _ | ⟨_, p⟩
        · simp [hc'] at hlen_c'
        · rcases hp : p with _ | ⟨_, q⟩
          · simp [hc', hp] at hlen_c'
          · rfl
      have htail_len : 2 ≤ c'.tail.length := by
        rcases hc' : c' with _ | ⟨_, p⟩
        · simp [hc'] at hlen_c'
        · simp [hc'] at hlen_c' ⊢
          omega
      intro heq
      rw [← hget0, ← hget_pen] at heq
      have hidx := hpath.getVert_injOn (Nat.zero_le _) (Nat.sub_le _ _) heq
      omega
    have hsub : ({c'.snd, c'.penultimate} : Finset V) ⊆ H.neighborFinset v := by
      intro x hx
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hadj₁
      · rw [Finset.mem_singleton.mp hx']
        exact hadj₂.symm
    have hcard : #({c'.snd, c'.penultimate} : Finset V) = 2 := Finset.card_pair hne
    calc
      2 = #({c'.snd, c'.penultimate} : Finset V) := hcard.symm
      _ ≤ #(H.neighborFinset v) := Finset.card_le_card hsub
      _ = H.degree v := card_neighborFinset_eq_degree H v
  obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
  have hv_ge := hdeg_all v
  change 2 ≤ H.minDegree
  omega

/-- Monotonicity of `hittingTime` under implication of graph properties. -/
theorem hittingTime_le_of_imp {G : SimpleGraph V} {P Q : SimpleGraph V → Prop}
    (hPQ : ∀ H : SimpleGraph V, P H → Q H) (σ : Equiv.Perm (edgeFin G)) :
    hittingTime G Q σ ≤ hittingTime G P σ := by
  classical
  unfold hittingTime
  split_ifs with hQ hP hP
  · exact Nat.find_le ⟨(Nat.find_spec hP).1, hPQ _ (Nat.find_spec hP).2⟩
  · exact (Nat.find_spec hQ).1
  · obtain ⟨t, ht, hPt⟩ := hP
    exact (hQ ⟨t, ht, hPQ _ hPt⟩).elim
  · exact le_rfl

/-- Deterministically, `τ_2(G) ≤ τ_ℋ(G)` whenever `3 ≤ Fintype.card V`. -/
theorem tauTwo_le_tauHam [DecidableEq V] {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V)
    (σ : Equiv.Perm (edgeFin G)) : tauTwo G σ ≤ tauHam G σ :=
  hittingTime_le_of_imp (fun _ hH ↦ two_le_minDeg_of_isHamiltonian hn hH) σ

end RandomModels

end Papers.arxiv_2606_11992
