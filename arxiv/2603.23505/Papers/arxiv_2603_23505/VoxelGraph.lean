module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "The HyperFrog
   Cryptosystem: High-Genus Voxel Topology as a Trapdoor for Post-Quantum KEMs",
   arXiv:2603.23505, https://arxiv.org/abs/2603.23505, DOI:
   https://doi.org/10.5281/zenodo.18502099. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# HyperFrog Parameters, Voxel Grid Graph, and Graph Cycle Rank

This module formalizes Sections 3 and 4 of Victor Duarte Melo's preprint
`arXiv:2603.23505` (HyperFrog v36.0): the reference parameter set, the
`16 × 16 × 16` six-neighbor voxel grid graph, the bijection between voxel
occupancy subsets and 4096-bit occupancy vectors, and the graph cycle rank
(first Betti number) `β₁(Γ(S)) = E - V + C`, together with its equivalence to
the `𝔽₂`-dimension of the graph cycle space.

## Main definitions

* `Papers.arxiv_2603_23505.Voxel`: the `16 × 16 × 16` voxel grid coordinates.
* `Papers.arxiv_2603_23505.voxelGridGraph`: the six-neighbor adjacency graph
  `(pathGraph 16 □ pathGraph 16) □ pathGraph 16`.
* `Papers.arxiv_2603_23505.voxelEquivFin`: row-major flattening `Voxel ≃ Fin 4096`.
* `Papers.arxiv_2603_23505.occupancyVector`: binary occupancy vector `s ∈ {0,1}⁴⁰⁹⁶`.
* `Papers.arxiv_2603_23505.occupiedGraph`: induced six-neighbor graph `Γ(S)`.
* `Papers.arxiv_2603_23505.modTwoBoundary`, `Papers.arxiv_2603_23505.graphCycleSpace`:
  the `𝔽₂`-incidence boundary map and cycle space of a finite simple graph.
* `Papers.arxiv_2603_23505.cycleRank`: first Betti number `β₁(Γ(S)) = E + C - V`.
* `Papers.arxiv_2603_23505.halfGridSlab`: the `8 × 16 × 16` connected weight-2048
  witness with exact cycle rank `3585`.

## Main results

* `Papers.arxiv_2603_23505.voxelGridGraph_connected`: the voxel grid is connected.
* `Papers.arxiv_2603_23505.finrank_cycleSpace_eq_cycleRank`: `dim_{𝔽₂} Z₁(Γ(S)) = β₁(Γ(S))`.
* `Papers.arxiv_2603_23505.cycleRank_eq_of_connected`: `β₁(Γ(S)) = E - V + 1` when connected.
* `Papers.arxiv_2603_23505.card_edgeFinset_occupiedGraph_eq_posDir`: positive-direction
  `x`, `y`, `z` edge counting equals `|E(Γ(S))|`.
* `Papers.arxiv_2603_23505.cycleRank_halfGridSlab`: `β₁(Γ(halfGridSlab)) = 3585`.
* `Papers.arxiv_2603_23505.publicKeySerializedBytes_ne_4132`: formalization note on
  Section 3's `32 + 2M` byte count (`4128 ≠ 4132`).
-/

public section

namespace Papers.arxiv_2603_23505

open SimpleGraph

/-! ### Section 3: Reference Parameters -/

/-- Side length of the `16 × 16 × 16` cubic voxel grid (`main.tex:104`). -/
abbrev gridSide : ℕ := 16

/-- Voxel occupancy vector length `N = 16³ = 4096` (`main.tex:106, 122`). -/
abbrev paramN : ℕ := 4096

/-- Number of public-key LWE rows and `b` coefficients `M = 2048` (`main.tex:106, 123`). -/
abbrev paramM : ℕ := 2048

/-- LWE arithmetic modulus `q = 2¹⁶ = 65536` (`main.tex:106, 124`). -/
abbrev paramQ : ℕ := 65536

/-- Number of encapsulated message bits `KBITS = 256` (`main.tex:106, 125`). -/
abbrev paramKBits : ℕ := 256

/-- Exact occupied voxel weight enforced by the formal miner (`main.tex:108, 126`). -/
abbrev formalWeight : ℕ := 2048

/-- Number of matrix rows summed per encapsulated message bit (`main.tex:110, 128`). -/
abbrev rowSubsetWeight : ℕ := 64

/-- Centered binomial noise parameter `η = 4`, giving variance `η / 2 = 2` (`main.tex:218, 238`). -/
abbrev cbdParam : ℕ := 4

/-- Dominant ciphertext byte term `2 * k * N = 2097152` (`≈ 2.10` MB, `main.tex:106, 130`). -/
theorem ciphertextDominantBytes : 2 * paramKBits * paramN = 2097152 := by
  decide

/-- Exact serialized public-key payload size `32 + 2M = 4128` bytes (`main.tex:106, 129`). -/
theorem publicKeySerializedBytes : 32 + 2 * paramM = 4128 := by
  decide

/-- Formalization note witness: for `M = 2048`, `32 + 2M = 4128 ≠ 4132`, correcting the
arithmetic slip in Section 3 (`main.tex:106, 129`). -/
theorem publicKeySerializedBytes_ne_4132 : 32 + 2 * paramM ≠ 4132 := by
  decide

/-! ### General Finite Simple Graph Binary Cycle Space and Cycle Rank (`main.tex:141–144`) -/

section GraphCycleSpace

variable {V : Type*}

/-- The `𝔽₂`-incidence boundary map `∂₁ : (E(G) → 𝔽₂) →ₗ[𝔽₂] (V → 𝔽₂)` sending an edge
indicator `f` to `(∂₁ f)(v) = ∑_{e ∋ v} f(e)` (`main.tex:144`). -/
noncomputable def modTwoBoundary (G : SimpleGraph V) [Fintype G.edgeSet] :
    (G.edgeFinset → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun f v := by
    classical
    exact ∑ e : G.edgeFinset, if v ∈ e.1 then f e else 0
  map_add' f g := by
    classical
    funext v
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  map_smul' r f := by
    classical
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

/-- The `𝔽₂` cycle space `Z₁(G) = ker(∂₁)` of a finite simple graph (`main.tex:144`). -/
noncomputable def graphCycleSpace (G : SimpleGraph V) [Fintype G.edgeSet] :
    Submodule (ZMod 2) (G.edgeFinset → ZMod 2) :=
  LinearMap.ker (modTwoBoundary G)

/-- Graph cycle rank (first Betti number) `β₁(G) = |E(G)| + ω(G) - |V|` of a finite simple
graph (`main.tex:142`). -/
noncomputable def graphCycleRank (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] : ℕ :=
  G.edgeFinset.card + Nat.card G.ConnectedComponent - Fintype.card V

/-- Chosen canonical representative vertex in each connected component. -/
private noncomputable def compRep {G : SimpleGraph V} (c : G.ConnectedComponent) : V :=
  c.nonempty_supp.some

private theorem connectedComponentMk_compRep {G : SimpleGraph V} (c : G.ConnectedComponent) :
    G.connectedComponentMk (compRep c) = c :=
  c.nonempty_supp.some_mem

/-- Sum of vertex values over each connected component of `G`. -/
private noncomputable def componentSum (G : SimpleGraph V) [Fintype V] :
    (V → ZMod 2) →ₗ[ZMod 2] (G.ConnectedComponent → ZMod 2) where
  toFun g c := by
    classical
    exact ∑ v : V, if G.connectedComponentMk v = c then g v else 0
  map_add' f g := by
    classical
    funext c
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  map_smul' r f := by
    classical
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

private theorem componentSum_surjective (G : SimpleGraph V) [Fintype V] :
    Function.Surjective (componentSum G) := by
  classical
  intro h
  refine ⟨fun v ↦ if v = compRep (G.connectedComponentMk v) then
    h (G.connectedComponentMk v) else 0, ?_⟩
  funext c
  change (∑ v : V, if G.connectedComponentMk v = c then
    (if v = compRep (G.connectedComponentMk v) then h (G.connectedComponentMk v) else 0)
    else 0) = h c
  rw [Finset.sum_eq_single (compRep c)]
  · simp [connectedComponentMk_compRep]
  · intro v _ hv
    split_ifs with hc hvo
    · subst hc
      exact absurd hvo hv
    · rfl
    · rfl
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem modTwoBoundary_single (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq G.edgeFinset] (e : G.edgeFinset) (v : V) :
    modTwoBoundary G (Pi.single (M := fun _ ↦ ZMod 2) e 1) v =
      @ite (ZMod 2) (v ∈ e.1) (Classical.propDecidable _) 1 0 := by
  classical
  change (∑ e' : G.edgeFinset,
    if v ∈ e'.1 then Pi.single (M := fun _ ↦ ZMod 2) e 1 e' else 0) = _
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem modTwoBoundary_single_pair (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] [DecidableEq G.edgeFinset] {u w : V} (hadj : G.Adj u w) :
    let e : G.edgeFinset := ⟨s(u, w), G.mem_edgeFinset.mpr hadj⟩
    modTwoBoundary G (Pi.single (M := fun _ ↦ ZMod 2) e 1) =
      Pi.single (M := fun _ ↦ ZMod 2) u 1 + Pi.single (M := fun _ ↦ ZMod 2) w 1 := by
  classical
  intro e
  funext v
  rw [modTwoBoundary_single]
  have hne : u ≠ w := G.ne_of_adj hadj
  simp only [e, Sym2.mem_iff, Pi.add_apply, Pi.single_apply]
  by_cases hvu : v = u
  · subst hvu
    simp [hne]
  · by_cases hvw : v = w
    · subst hvw
      simp [hne.symm]
    · simp [hvu, hvw]

private theorem single_add_single_mem_range_of_walk (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] {u w : V} (p : G.Walk u w) :
    Pi.single (M := fun _ ↦ ZMod 2) u 1 + Pi.single (M := fun _ ↦ ZMod 2) w 1 ∈
      LinearMap.range (modTwoBoundary G) := by
  classical
  induction p with
  | nil =>
    refine ⟨0, ?_⟩
    funext v
    simp [Pi.single_apply, CharTwo.add_self_eq_zero]
  | @cons a b c hadj q ih =>
    rcases ih with ⟨f, hf⟩
    let e : G.edgeFinset := ⟨s(a, b), G.mem_edgeFinset.mpr hadj⟩
    refine ⟨Pi.single (M := fun _ ↦ ZMod 2) e 1 + f, ?_⟩
    rw [map_add, modTwoBoundary_single_pair G hadj, hf]
    funext v
    simp only [Pi.add_apply]
    have h2 : Pi.single (M := fun _ ↦ ZMod 2) b 1 v +
        Pi.single (M := fun _ ↦ ZMod 2) b 1 v = 0 :=
      CharTwo.add_self_eq_zero _
    calc
      Pi.single (M := fun _ ↦ ZMod 2) a 1 v + Pi.single (M := fun _ ↦ ZMod 2) b 1 v +
          (Pi.single (M := fun _ ↦ ZMod 2) b 1 v + Pi.single (M := fun _ ↦ ZMod 2) c 1 v)
          = Pi.single (M := fun _ ↦ ZMod 2) a 1 v +
              (Pi.single (M := fun _ ↦ ZMod 2) b 1 v + Pi.single (M := fun _ ↦ ZMod 2) b 1 v) +
              Pi.single (M := fun _ ↦ ZMod 2) c 1 v := by abel
      _ = Pi.single (M := fun _ ↦ ZMod 2) a 1 v + Pi.single (M := fun _ ↦ ZMod 2) c 1 v := by
            rw [h2, add_zero]

private theorem range_modTwoBoundary_eq_ker_componentSum (G : SimpleGraph V)
    [Fintype V] [Fintype G.edgeSet] :
    LinearMap.range (modTwoBoundary G) = LinearMap.ker (componentSum G) := by
  classical
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    funext c
    change (∑ v : V, if G.connectedComponentMk v = c then
      ∑ e : G.edgeFinset, if v ∈ e.1 then f e else 0 else 0) = 0
    have hite : ∀ v : V, (if G.connectedComponentMk v = c then
        ∑ e : G.edgeFinset, if v ∈ e.1 then f e else 0 else 0) =
        ∑ e : G.edgeFinset, if G.connectedComponentMk v = c ∧ v ∈ e.1 then f e else 0 := fun v ↦ by
      split_ifs with hv
      · exact Finset.sum_congr rfl fun e _ ↦ by simp [hv]
      · exact (Finset.sum_eq_zero fun e _ ↦ by simp [hv]).symm
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    obtain ⟨u, w, heq⟩ : ∃ u w : V, e.1 = s(u, w) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) e.1
    have hadj : G.Adj u w := by
      have hmem := G.mem_edgeFinset.mp e.2
      rwa [heq] at hmem
    have hne : u ≠ w := G.ne_of_adj hadj
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk w :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    rw [Finset.sum_eq_add u w hne]
    · simp only [heq, Sym2.mem_iff, true_or, or_true, and_true, hcomp]
      split_ifs
      · exact CharTwo.add_self_eq_zero _
      · simp
    · intro v _ ⟨hvu, hvw⟩
      have hnot : v ∉ e.1 := by simp [heq, hvu, hvw]
      simp [hnot]
    · intro hu; exact absurd (Finset.mem_univ u) hu
    · intro hw; exact absurd (Finset.mem_univ w) hw
  · intro g hg
    rw [LinearMap.mem_ker] at hg
    have hreach : ∀ v : V, G.Reachable v (compRep (G.connectedComponentMk v)) := fun v ↦
      SimpleGraph.ConnectedComponent.exact
        (connectedComponentMk_compRep (G.connectedComponentMk v)).symm
    have hterm : ∀ v : V,
        g v • (Pi.single (M := fun _ ↦ ZMod 2) v 1 +
          Pi.single (M := fun _ ↦ ZMod 2) (compRep (G.connectedComponentMk v)) 1) ∈
          LinearMap.range (modTwoBoundary G) := fun v ↦ by
      rcases hreach v with ⟨p⟩
      exact Submodule.smul_mem _ _ (single_add_single_mem_range_of_walk G p)
    have hsum :
        (∑ v : V, g v • (Pi.single (M := fun _ ↦ ZMod 2) v 1 +
          Pi.single (M := fun _ ↦ ZMod 2) (compRep (G.connectedComponentMk v)) 1)) ∈
          LinearMap.range (modTwoBoundary G) :=
      Submodule.sum_mem _ fun v _ ↦ hterm v
    have hge :
        (∑ v : V, g v • (Pi.single (M := fun _ ↦ ZMod 2) v 1 +
          Pi.single (M := fun _ ↦ ZMod 2) (compRep (G.connectedComponentMk v)) 1)) = g := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      have h1 : (∑ v : V, g v * Pi.single (M := fun _ ↦ ZMod 2) v 1 w) = g w := by
        rw [Finset.sum_eq_single w]
        · simp
        · intro v _ hne
          simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have h2 :
          (∑ v : V, g v * Pi.single (M := fun _ ↦ ZMod 2)
            (compRep (G.connectedComponentMk v)) 1 w) = 0 := by
        by_cases hw : w = compRep (G.connectedComponentMk w)
        · have hc : componentSum G g (G.connectedComponentMk w) = 0 :=
            congrFun hg (G.connectedComponentMk w)
          change (∑ v : V, if G.connectedComponentMk v = G.connectedComponentMk w then
            g v else 0) = 0 at hc
          rw [← hc]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hcv : G.connectedComponentMk v = G.connectedComponentMk w
          · simp only [hcv, ↓reduceIte, ← hw, Pi.single_eq_same, mul_one]
          · simp only [hcv, ↓reduceIte]
            have hne : w ≠ compRep (G.connectedComponentMk v) := by
              intro heq
              apply hcv
              have hmk := congrArg G.connectedComponentMk heq
              rw [connectedComponentMk_compRep] at hmk
              exact hmk.symm
            rw [Pi.single_eq_of_ne hne, mul_zero]
        · refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hne : w ≠ compRep (G.connectedComponentMk v) := by
            intro heq
            have hmk : G.connectedComponentMk w = G.connectedComponentMk v := by
              simpa [connectedComponentMk_compRep] using congrArg G.connectedComponentMk heq
            exact hw (hmk.symm ▸ heq)
          rw [Pi.single_eq_of_ne hne, mul_zero]
      rw [h1, h2, add_zero]
    rwa [hge] at hsum

/-- Rank-nullity identity for the binary cycle space of any finite simple graph:
`dim_{𝔽₂} Z₁(G) + |V| = |E(G)| + ω(G)` (`main.tex:142–144`). -/
theorem finrank_graphCycleSpace_add_card (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] :
    Module.finrank (ZMod 2) (graphCycleSpace G) + Fintype.card V =
      G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  have h1 := LinearMap.finrank_range_add_finrank_ker (modTwoBoundary G)
  have h2 := LinearMap.finrank_range_add_finrank_ker (componentSum G)
  rw [Module.finrank_pi, Fintype.card_coe] at h1
  rw [Module.finrank_pi, LinearMap.range_eq_top.mpr (componentSum_surjective G),
    finrank_top, Module.finrank_pi, ← range_modTwoBoundary_eq_ker_componentSum G] at h2
  rw [Nat.card_eq_fintype_card]
  change Module.finrank (ZMod 2) (LinearMap.ker (modTwoBoundary G)) + Fintype.card V =
    G.edgeFinset.card + Fintype.card G.ConnectedComponent
  omega

/-- Every finite simple graph satisfies `|V| ≤ |E(G)| + ω(G)`. -/
theorem card_verts_le_card_edgeFinset_add_components (G : SimpleGraph V)
    [Fintype V] [Fintype G.edgeSet] :
    Fintype.card V ≤ G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  have h := finrank_graphCycleSpace_add_card G
  omega

/-- Fundamental cycle-rank identity: `β₁(G) + |V| = |E(G)| + ω(G)`. -/
theorem graphCycleRank_add_card (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] :
    graphCycleRank G + Fintype.card V = G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  have h := card_verts_le_card_edgeFinset_add_components G
  rw [graphCycleRank]
  omega

/-- Equivalence of graph cycle rank and `𝔽₂`-cycle-space dimension:
`dim_{𝔽₂} Z₁(G) = β₁(G)` (`main.tex:144`). -/
theorem finrank_graphCycleSpace_eq_graphCycleRank (G : SimpleGraph V)
    [Fintype V] [Fintype G.edgeSet] :
    Module.finrank (ZMod 2) (graphCycleSpace G) = graphCycleRank G := by
  have h1 := finrank_graphCycleSpace_add_card G
  have h2 := graphCycleRank_add_card G
  omega

end GraphCycleSpace

/-! ### Section 4: Voxel Grid Graph and Occupancy Vectors -/

/-- Coordinates `((x, y), z)` in the `16 × 16 × 16` voxel lattice (`main.tex:138`). -/
abbrev Voxel : Type := (Fin gridSide × Fin gridSide) × Fin gridSide

/-- The undirected six-neighbor adjacency graph on the `16 × 16 × 16` voxel lattice,
defined as the threefold box product `(P₁₆ □ P₁₆) □ P₁₆` (`main.tex:140`). -/
@[expose] def voxelGridGraph : SimpleGraph Voxel :=
  (pathGraph gridSide □ pathGraph gridSide) □ pathGraph gridSide

/-- Computable decidability of six-neighbor adjacency on `Voxel`. -/
instance instDecidableRelVoxelGridGraphAdj : DecidableRel voxelGridGraph.Adj := fun u v ↦ by
  unfold voxelGridGraph
  exact inferInstanceAs (Decidable (
    (((pathGraph gridSide).Adj u.1.1 v.1.1 ∧ u.1.2 = v.1.2) ∨
      ((pathGraph gridSide).Adj u.1.2 v.1.2 ∧ u.1.1 = v.1.1)) ∧ u.2 = v.2 ∨
    (pathGraph gridSide).Adj u.2 v.2 ∧ u.1 = v.1))

/-- Explicit coordinate characterization of six-neighbor face adjacency in `voxelGridGraph`. -/
theorem voxelGridGraph_adj_iff (u v : Voxel) :
    voxelGridGraph.Adj u v ↔
      ((u.1.1.val + 1 = v.1.1.val ∨ v.1.1.val + 1 = u.1.1.val) ∧
          u.1.2 = v.1.2 ∧ u.2 = v.2) ∨
      ((u.1.2.val + 1 = v.1.2.val ∨ v.1.2.val + 1 = u.1.2.val) ∧
          u.1.1 = v.1.1 ∧ u.2 = v.2) ∨
      ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧
          u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) := by
  simp only [voxelGridGraph, boxProd_adj, pathGraph_adj, Prod.ext_iff]
  tauto

/-- The `16 × 16 × 16` voxel grid has exactly `4096` vertices (`main.tex:122, 138`). -/
theorem card_voxel : Fintype.card Voxel = paramN := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  decide

/-- The ambient six-neighbor voxel grid graph is connected. -/
theorem voxelGridGraph_connected : voxelGridGraph.Connected :=
  ((connected_pathGraph_add_one 15).boxProd (connected_pathGraph_add_one 15)).boxProd
    (connected_pathGraph_add_one 15)

/-- Fixed flattening bijection `Voxel ≃ Fin 4096` (`x * 256 + y * 16 + z`, `main.tex:138`). -/
def voxelEquivFin : Voxel ≃ Fin paramN where
  toFun v := ⟨v.1.1.val * 256 + v.1.2.val * 16 + v.2.val, by
    have hx : v.1.1.val < 16 := v.1.1.isLt
    have hy : v.1.2.val < 16 := v.1.2.isLt
    have hz : v.2.val < 16 := v.2.isLt
    change v.1.1.val * 256 + v.1.2.val * 16 + v.2.val < 4096
    omega⟩
  invFun i :=
    ((⟨i.val / 256, by
        have hi : i.val < 4096 := i.isLt
        change i.val / 256 < 16; omega⟩,
      ⟨(i.val % 256) / 16, by
        have hi : i.val < 4096 := i.isLt
        change (i.val % 256) / 16 < 16; omega⟩),
     ⟨i.val % 16, by change i.val % 16 < 16; omega⟩)
  left_inv := by
    rintro ⟨⟨x, y⟩, z⟩
    have hx : x.val < 16 := x.isLt
    have hy : y.val < 16 := y.isLt
    have hz : z.val < 16 := z.isLt
    ext <;> simp <;> omega
  right_inv := by
    intro i
    have hi : i.val < 4096 := i.isLt
    ext
    simp only
    omega

/-- Hamming weight of a binary vector `s : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ s i = true).card

/-- Card-of-filter characterization of `hammingWeight`. -/
theorem hammingWeight_eq_card_filter {n : ℕ} (s : Fin n → Bool) :
    hammingWeight s = (Finset.univ.filter fun i ↦ s i = true).card := by
  rw [hammingWeight]

/-- Binary occupancy vector `s ∈ {0,1}⁴⁰⁹⁶` associated with a voxel subset `S` (`main.tex:138`). -/
def occupancyVector (S : Finset Voxel) : Fin paramN → Bool :=
  fun i ↦ decide (voxelEquivFin.symm i ∈ S)

/-- Inverse reconstruction of a voxel subset from a binary occupancy vector. -/
def voxelSubsetOfVector (s : Fin paramN → Bool) : Finset Voxel :=
  Finset.univ.filter fun v ↦ s (voxelEquivFin v) = true

/-- Evaluating `occupancyVector` at `voxelEquivFin v` tests membership in `S`. -/
theorem occupancyVector_apply_equiv (S : Finset Voxel) (v : Voxel) :
    occupancyVector S (voxelEquivFin v) = decide (v ∈ S) := by
  simp [occupancyVector]

/-- `occupancyVector` and `voxelSubsetOfVector` form a bijection between voxel subsets
and binary vectors of length `4096`. -/
theorem voxelSubsetOfVector_occupancyVector (S : Finset Voxel) :
    voxelSubsetOfVector (occupancyVector S) = S := by
  ext v
  simp [voxelSubsetOfVector, occupancyVector]

/-- `occupancyVector` is a right inverse to `voxelSubsetOfVector`. -/
theorem occupancyVector_voxelSubsetOfVector (s : Fin paramN → Bool) :
    occupancyVector (voxelSubsetOfVector s) = s := by
  funext i
  simp [occupancyVector, voxelSubsetOfVector]

/-- The Hamming weight of `occupancyVector S` equals the occupied voxel count `|S|`. -/
theorem hammingWeight_occupancyVector (S : Finset Voxel) :
    hammingWeight (occupancyVector S) = S.card := by
  rw [hammingWeight]
  refine Finset.card_bij (fun i _ ↦ voxelEquivFin.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, occupancyVector,
      decide_eq_true_eq] at hi
    exact hi
  · intro i₁ _ i₂ _ h
    exact voxelEquivFin.symm.injective h
  · intro v hv
    refine ⟨voxelEquivFin v, ?_, by simp⟩
    simp [occupancyVector, hv]

/-! ### Induced Occupied Graph and Cycle Rank `β₁` -/

/-- The induced six-neighbor subgraph `Γ(S)` on an occupied voxel set `S` (`main.tex:140`). -/
abbrev occupiedGraph (S : Finset Voxel) : SimpleGraph S :=
  SimpleGraph.comap Subtype.val voxelGridGraph

/-- Decidable adjacency on `occupiedGraph S`. -/
instance instDecidableRelOccupiedGraphAdj (S : Finset Voxel) :
    DecidableRel (occupiedGraph S).Adj :=
  fun u v ↦ instDecidableRelVoxelGridGraphAdj u.1 v.1

/-- The graph cycle rank (first Betti number) `β₁(Γ(S)) = E - V + C` (`main.tex:141–144`). -/
noncomputable def cycleRank (S : Finset Voxel) : ℕ :=
  graphCycleRank (occupiedGraph S)

/-- Fundamental integer-free cycle rank identity `β₁(Γ(S)) + V = E + C` (`main.tex:142`). -/
theorem cycleRank_add_card (S : Finset Voxel) :
    cycleRank S + S.card =
      (occupiedGraph S).edgeFinset.card + Nat.card (occupiedGraph S).ConnectedComponent := by
  simpa [cycleRank, Fintype.card_coe] using graphCycleRank_add_card (occupiedGraph S)

/-- Natural-number cycle rank formula `β₁(Γ(S)) = E + C - V` (`main.tex:142`). -/
theorem cycleRank_eq_edges_add_components_sub_verts (S : Finset Voxel) :
    cycleRank S =
      (occupiedGraph S).edgeFinset.card +
        Nat.card (occupiedGraph S).ConnectedComponent - S.card := by
  simp [cycleRank, graphCycleRank, Fintype.card_coe]

/-- Exact integer cycle rank formula `β₁(Γ(S)) = E - V + C` without subtraction truncation
(`main.tex:142`). -/
theorem cycleRank_int_eq (S : Finset Voxel) :
    (cycleRank S : ℤ) =
      ((occupiedGraph S).edgeFinset.card : ℤ) - (S.card : ℤ) +
        (Nat.card (occupiedGraph S).ConnectedComponent : ℤ) := by
  have h := cycleRank_add_card S
  omega

/-- Equivalence with the `𝔽₂`-dimension of the graph cycle space:
`dim_{𝔽₂} Z₁(Γ(S)) = β₁(Γ(S))` (`main.tex:144`). -/
theorem finrank_cycleSpace_eq_cycleRank (S : Finset Voxel) :
    Module.finrank (ZMod 2) (graphCycleSpace (occupiedGraph S)) = cycleRank S :=
  finrank_graphCycleSpace_eq_graphCycleRank (occupiedGraph S)

/-- Connected simplification: when `Γ(S)` is connected (`C = 1`),
`β₁(Γ(S)) = E + 1 - V` (`main.tex:152`). -/
theorem cycleRank_eq_of_connected {S : Finset Voxel} (hconn : (occupiedGraph S).Connected) :
    cycleRank S = (occupiedGraph S).edgeFinset.card + 1 - S.card := by
  rw [cycleRank_eq_edges_add_components_sub_verts,
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn]

/-- Exact integer form for a connected shape: `β₁(Γ(S)) = E - V + 1` (`main.tex:152`). -/
theorem cycleRank_int_eq_of_connected {S : Finset Voxel} (hconn : (occupiedGraph S).Connected) :
    (cycleRank S : ℤ) = ((occupiedGraph S).edgeFinset.card : ℤ) - (S.card : ℤ) + 1 := by
  have h := cycleRank_add_card S
  rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn] at h
  omega

/-! ### Positive-Direction Edge Counting (`main.tex:146`) -/

/-- Occupied voxels whose `+x` face-adjacent neighbor is also occupied. -/
def posXEdges (S : Finset Voxel) : Finset Voxel :=
  S.filter fun v ↦ ∃ h : v.1.1.val + 1 < gridSide, ((⟨v.1.1.val + 1, h⟩, v.1.2), v.2) ∈ S

/-- Occupied voxels whose `+y` face-adjacent neighbor is also occupied. -/
def posYEdges (S : Finset Voxel) : Finset Voxel :=
  S.filter fun v ↦ ∃ h : v.1.2.val + 1 < gridSide, ((v.1.1, ⟨v.1.2.val + 1, h⟩), v.2) ∈ S

/-- Occupied voxels whose `+z` face-adjacent neighbor is also occupied. -/
def posZEdges (S : Finset Voxel) : Finset Voxel :=
  S.filter fun v ↦ ∃ h : v.2.val + 1 < gridSide, ((v.1.1, v.1.2), ⟨v.2.val + 1, h⟩) ∈ S

/-- Helper mapping a `+x` edge anchor to its undirected edge in `occupiedGraph S`. -/
private def mkPosXEdge (S : Finset Voxel) (v : Voxel) (hv : v ∈ posXEdges S) : Sym2 S :=
  let hmem : v ∈ S := (Finset.mem_filter.mp hv).1
  let hnext := (Finset.mem_filter.mp hv).2
  s(⟨v, hmem⟩, ⟨((⟨v.1.1.val + 1, hnext.choose⟩, v.1.2), v.2), hnext.choose_spec⟩)

/-- Helper mapping a `+y` edge anchor to its undirected edge in `occupiedGraph S`. -/
private def mkPosYEdge (S : Finset Voxel) (v : Voxel) (hv : v ∈ posYEdges S) : Sym2 S :=
  let hmem : v ∈ S := (Finset.mem_filter.mp hv).1
  let hnext := (Finset.mem_filter.mp hv).2
  s(⟨v, hmem⟩, ⟨((v.1.1, ⟨v.1.2.val + 1, hnext.choose⟩), v.2), hnext.choose_spec⟩)

/-- Helper mapping a `+z` edge anchor to its undirected edge in `occupiedGraph S`. -/
private def mkPosZEdge (S : Finset Voxel) (v : Voxel) (hv : v ∈ posZEdges S) : Sym2 S :=
  let hmem : v ∈ S := (Finset.mem_filter.mp hv).1
  let hnext := (Finset.mem_filter.mp hv).2
  s(⟨v, hmem⟩, ⟨((v.1.1, v.1.2), ⟨v.2.val + 1, hnext.choose⟩), hnext.choose_spec⟩)

private theorem mkPosXEdge_mem (S : Finset Voxel) (v : Voxel) (hv : v ∈ posXEdges S) :
    mkPosXEdge S v hv ∈ (occupiedGraph S).edgeFinset := by
  unfold mkPosXEdge
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  change voxelGridGraph.Adj v _
  rw [voxelGridGraph_adj_iff]
  left
  exact ⟨Or.inl rfl, rfl, rfl⟩

private theorem mkPosYEdge_mem (S : Finset Voxel) (v : Voxel) (hv : v ∈ posYEdges S) :
    mkPosYEdge S v hv ∈ (occupiedGraph S).edgeFinset := by
  unfold mkPosYEdge
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  change voxelGridGraph.Adj v _
  rw [voxelGridGraph_adj_iff]
  right; left
  exact ⟨Or.inl rfl, rfl, rfl⟩

private theorem mkPosZEdge_mem (S : Finset Voxel) (v : Voxel) (hv : v ∈ posZEdges S) :
    mkPosZEdge S v hv ∈ (occupiedGraph S).edgeFinset := by
  unfold mkPosZEdge
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  change voxelGridGraph.Adj v _
  rw [voxelGridGraph_adj_iff]
  right; right
  exact ⟨Or.inl rfl, rfl, rfl⟩

/-- Scanning only positive `x`, `y`, and `z` face adjacencies counts every undirected edge of
`Γ(S)` exactly once (`main.tex:146`). -/
theorem card_edgeFinset_occupiedGraph_eq_posDir (S : Finset Voxel) :
    (occupiedGraph S).edgeFinset.card =
      (posXEdges S).card + (posYEdges S).card + (posZEdges S).card := by
  classical
  let Ix := (posXEdges S).attach.image fun x ↦ mkPosXEdge S x.1 x.2
  let Iy := (posYEdges S).attach.image fun y ↦ mkPosYEdge S y.1 y.2
  let Iz := (posZEdges S).attach.image fun z ↦ mkPosZEdge S z.1 z.2
  have hIx_card : Ix.card = (posXEdges S).card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    simp only [mkPosXEdge, Sym2.eq_iff, Subtype.mk.injEq, Prod.ext_iff, Fin.ext_iff] at heq
    rcases heq with ⟨⟨⟨hx, hy⟩, hz⟩, _⟩ | ⟨⟨⟨hx₁, _⟩, _⟩, ⟨⟨hx₂, _⟩, _⟩⟩
    · exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext hx) (Fin.ext hy)) (Fin.ext hz))
    · omega
  have hIy_card : Iy.card = (posYEdges S).card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    simp only [mkPosYEdge, Sym2.eq_iff, Subtype.mk.injEq, Prod.ext_iff, Fin.ext_iff] at heq
    rcases heq with ⟨⟨⟨hx, hy⟩, hz⟩, _⟩ | ⟨⟨⟨_, hy₁⟩, _⟩, ⟨⟨_, hy₂⟩, _⟩⟩
    · exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext hx) (Fin.ext hy)) (Fin.ext hz))
    · omega
  have hIz_card : Iz.card = (posZEdges S).card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    simp only [mkPosZEdge, Sym2.eq_iff, Subtype.mk.injEq, Prod.ext_iff, Fin.ext_iff] at heq
    rcases heq with ⟨⟨⟨hx, hy⟩, hz⟩, _⟩ | ⟨⟨_, hz₁⟩, ⟨_, hz₂⟩⟩
    · exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext hx) (Fin.ext hy)) (Fin.ext hz))
    · omega
  have hdisj_xy : Disjoint Ix Iy := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨⟨v₁, hv₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨v₂, hv₂⟩, _, heq⟩
    simp only [mkPosXEdge, mkPosYEdge, Sym2.eq_iff, Subtype.mk.injEq, Prod.ext_iff,
      Fin.ext_iff] at heq
    rcases heq with ⟨⟨⟨hx₁, _⟩, _⟩, ⟨⟨hx₂, _⟩, _⟩⟩ | ⟨⟨⟨hx₁, _⟩, _⟩, ⟨⟨hx₂, _⟩, _⟩⟩ <;> omega
  have hdisj_xz : Disjoint Ix Iz := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨⟨v₁, hv₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨v₂, hv₂⟩, _, heq⟩
    simp only [mkPosXEdge, mkPosZEdge, Sym2.eq_iff, Subtype.mk.injEq, Prod.ext_iff,
      Fin.ext_iff] at heq
    rcases heq with ⟨⟨⟨hx₁, _⟩, _⟩, ⟨⟨hx₂, _⟩, _⟩⟩ | ⟨⟨⟨hx₁, _⟩, _⟩, ⟨⟨hx₂, _⟩, _⟩⟩ <;> omega
  have hdisj_yz : Disjoint Iy Iz := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨⟨v₁, hv₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨v₂, hv₂⟩, _, heq⟩
    simp only [mkPosYEdge, mkPosZEdge, Sym2.eq_iff, Subtype.mk.injEq, Prod.ext_iff,
      Fin.ext_iff] at heq
    rcases heq with ⟨⟨⟨_, hy₁⟩, _⟩, ⟨⟨_, hy₂⟩, _⟩⟩ | ⟨⟨⟨_, hy₁⟩, _⟩, ⟨⟨_, hy₂⟩, _⟩⟩ <;> omega
  have hunion : (occupiedGraph S).edgeFinset = (Ix ∪ Iy) ∪ Iz := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        change voxelGridGraph.Adj u.1 w.1 at he
        rw [voxelGridGraph_adj_iff] at he
        rcases he with ⟨hx | hx, hy, hz⟩ | ⟨hy | hy, hx, hz⟩ | ⟨hz | hz, hx, hy⟩
        · have hu : u.1 ∈ posXEdges S := Finset.mem_filter.mpr ⟨u.2, ⟨by omega, by
            have hw : ((⟨u.1.1.1.val + 1, by omega⟩, u.1.1.2), u.1.2) = w.1 := by
              ext <;> simp [hx, hy, hz]
            simp [hw]⟩⟩
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          refine Finset.mem_image.mpr ⟨⟨u.1, hu⟩, Finset.mem_attach _ _, ?_⟩
          simp only [mkPosXEdge, Sym2.eq_iff]
          left
          refine ⟨trivial, Subtype.ext ?_⟩
          ext <;> simp [hx, hy, hz]
        · have hw : w.1 ∈ posXEdges S := Finset.mem_filter.mpr ⟨w.2, ⟨by omega, by
            have hu : ((⟨w.1.1.1.val + 1, by omega⟩, w.1.1.2), w.1.2) = u.1 := by
              ext <;> simp [hx, hy, hz]
            simp [hu]⟩⟩
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          refine Finset.mem_image.mpr ⟨⟨w.1, hw⟩, Finset.mem_attach _ _, ?_⟩
          simp only [mkPosXEdge, Sym2.eq_iff]
          right
          refine ⟨trivial, Subtype.ext ?_⟩
          ext <;> simp [hx, hy, hz]
        · have hu : u.1 ∈ posYEdges S := Finset.mem_filter.mpr ⟨u.2, ⟨by omega, by
            have hw : ((u.1.1.1, ⟨u.1.1.2.val + 1, by omega⟩), u.1.2) = w.1 := by
              ext <;> simp [hx, hy, hz]
            simp [hw]⟩⟩
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_image.mpr ⟨⟨u.1, hu⟩, Finset.mem_attach _ _, ?_⟩
          simp only [mkPosYEdge, Sym2.eq_iff]
          left
          refine ⟨trivial, Subtype.ext ?_⟩
          ext <;> simp [hx, hy, hz]
        · have hw : w.1 ∈ posYEdges S := Finset.mem_filter.mpr ⟨w.2, ⟨by omega, by
            have hu : ((w.1.1.1, ⟨w.1.1.2.val + 1, by omega⟩), w.1.2) = u.1 := by
              ext <;> simp [hx, hy, hz]
            simp [hu]⟩⟩
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_image.mpr ⟨⟨w.1, hw⟩, Finset.mem_attach _ _, ?_⟩
          simp only [mkPosYEdge, Sym2.eq_iff]
          right
          refine ⟨trivial, Subtype.ext ?_⟩
          ext <;> simp [hx, hy, hz]
        · have hu : u.1 ∈ posZEdges S := Finset.mem_filter.mpr ⟨u.2, ⟨by omega, by
            have hw : ((u.1.1.1, u.1.1.2), ⟨u.1.2.val + 1, by omega⟩) = w.1 := by
              ext <;> simp [hx, hy, hz]
            simp [hw]⟩⟩
          refine Finset.mem_union_right _ ?_
          refine Finset.mem_image.mpr ⟨⟨u.1, hu⟩, Finset.mem_attach _ _, ?_⟩
          simp only [mkPosZEdge, Sym2.eq_iff]
          left
          refine ⟨trivial, Subtype.ext ?_⟩
          ext <;> simp [hx, hy, hz]
        · have hw : w.1 ∈ posZEdges S := Finset.mem_filter.mpr ⟨w.2, ⟨by omega, by
            have hu : ((w.1.1.1, w.1.1.2), ⟨w.1.2.val + 1, by omega⟩) = u.1 := by
              ext <;> simp [hx, hy, hz]
            simp [hu]⟩⟩
          refine Finset.mem_union_right _ ?_
          refine Finset.mem_image.mpr ⟨⟨w.1, hw⟩, Finset.mem_attach _ _, ?_⟩
          simp only [mkPosZEdge, Sym2.eq_iff]
          right
          refine ⟨trivial, Subtype.ext ?_⟩
          ext <;> simp [hx, hy, hz]
    · intro he
      rcases Finset.mem_union.mp he with hexy | hez
      · rcases Finset.mem_union.mp hexy with hex | hey
        · rcases Finset.mem_image.mp hex with ⟨⟨v, hv⟩, _, rfl⟩
          exact mkPosXEdge_mem S v hv
        · rcases Finset.mem_image.mp hey with ⟨⟨v, hv⟩, _, rfl⟩
          exact mkPosYEdge_mem S v hv
      · rcases Finset.mem_image.mp hez with ⟨⟨v, hv⟩, _, rfl⟩
        exact mkPosZEdge_mem S v hv
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_xz, hdisj_yz⟩),
    Finset.card_union_of_disjoint hdisj_xy, hIx_card, hIy_card, hIz_card]

/-- Every voxel subset has at most `3 * |S|` edges in the six-neighbor grid. -/
theorem card_edgeFinset_occupiedGraph_le (S : Finset Voxel) :
    (occupiedGraph S).edgeFinset.card ≤ 3 * S.card := by
  rw [card_edgeFinset_occupiedGraph_eq_posDir]
  have hx : (posXEdges S).card ≤ S.card := Finset.card_filter_le _ _
  have hy : (posYEdges S).card ≤ S.card := Finset.card_filter_le _ _
  have hz : (posZEdges S).card ≤ S.card := Finset.card_filter_le _ _
  omega

/-- Every connected voxel shape satisfies `β₁(Γ(S)) ≤ 2 * |S| + 1`. -/
theorem cycleRank_le_of_connected {S : Finset Voxel} (hconn : (occupiedGraph S).Connected) :
    cycleRank S ≤ 2 * S.card + 1 := by
  rw [cycleRank_eq_of_connected hconn]
  have he := card_edgeFinset_occupiedGraph_le S
  omega

/-! ### Constructive Non-Degenerate Connected Exact-Weight Witness (`8 × 16 × 16` Slab) -/

/-- The `8 × 16 × 16` half-grid slab `{ ((x, y), z) | x < 8 }`, providing a concrete
connected shape of exact weight `2048` and high cycle rank `3585`. -/
def halfGridSlab : Finset Voxel :=
  Finset.univ.filter fun v ↦ v.1.1.val < 8

/-- Cardinality of a rectangular box `x < a ∧ y < b ∧ z < c` inside `Voxel`. -/
private theorem card_voxelBox (a b c : ℕ) (ha : a ≤ 16) (hb : b ≤ 16) (hc : c ≤ 16) :
    (Finset.univ.filter fun v : Voxel ↦
      v.1.1.val < a ∧ v.1.2.val < b ∧ v.2.val < c).card = a * b * c := by
  let e : ((Fin a × Fin b) × Fin c) ↪ Voxel :=
    ⟨fun p ↦ ((⟨p.1.1.val, show p.1.1.val < 16 by omega⟩,
        ⟨p.1.2.val, show p.1.2.val < 16 by omega⟩),
      ⟨p.2.val, show p.2.val < 16 by omega⟩), by
      rintro ⟨⟨x₁, y₁⟩, z₁⟩ ⟨⟨x₂, y₂⟩, z₂⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Prod.ext (Fin.ext h.1.1) (Fin.ext h.1.2)) (Fin.ext h.2)⟩
  have hmap :
      (Finset.univ.filter fun v : Voxel ↦ v.1.1.val < a ∧ v.1.2.val < b ∧ v.2.val < c) =
        Finset.univ.map e := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
    constructor
    · rintro ⟨hx, hy, hz⟩
      exact ⟨((⟨x.val, hx⟩, ⟨y.val, hy⟩), ⟨z.val, hz⟩), rfl⟩
    · rintro ⟨⟨⟨x', y'⟩, z'⟩, h⟩
      have hx : x'.val = x.val := congrArg (fun v : Voxel ↦ v.1.1.val) h
      have hy : y'.val = y.val := congrArg (fun v : Voxel ↦ v.1.2.val) h
      have hz : z'.val = z.val := congrArg (fun v : Voxel ↦ v.2.val) h
      exact ⟨hx ▸ x'.isLt, hy ▸ y'.isLt, hz ▸ z'.isLt⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- `halfGridSlab` has exact occupied weight `2048`. -/
theorem card_halfGridSlab : halfGridSlab.card = formalWeight := by
  have h : halfGridSlab =
      Finset.univ.filter fun v : Voxel ↦ v.1.1.val < 8 ∧ v.1.2.val < 16 ∧ v.2.val < 16 := by
    ext v
    simp only [halfGridSlab, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨hx, v.1.2.isLt, v.2.isLt⟩, fun h ↦ h.1⟩
  rw [h, card_voxelBox 8 16 16 (by omega) le_rfl le_rfl]

/-- Graph isomorphism between the induced graph on any `8 × 16 × 16` slab and `(P₈ □ P₁₆) □ P₁₆`. -/
private def slabIso (S : Finset Voxel) (hS : ∀ v, v ∈ S ↔ v.1.1.val < 8) :
    occupiedGraph S ≃g ((pathGraph 8 □ pathGraph 16) □ pathGraph 16) where
  toFun v := ((⟨v.val.1.1.val, (hS v.val).mp v.property⟩, v.val.1.2), v.val.2)
  invFun p :=
    ⟨((⟨p.1.1.val, show p.1.1.val < 16 by omega⟩, p.1.2), p.2),
      (hS _).mpr p.1.1.isLt⟩
  left_inv v := by
    apply Subtype.ext
    rfl
  right_inv p := by
    rfl
  map_rel_iff' := by
    rintro ⟨⟨⟨x₁, y₁⟩, z₁⟩, h₁⟩ ⟨⟨⟨x₂, y₂⟩, z₂⟩, h₂⟩
    change (((pathGraph 8 □ pathGraph 16) □ pathGraph 16).Adj
      ((⟨x₁.val, _⟩, y₁), z₁) ((⟨x₂.val, _⟩, y₂), z₂)) ↔
      voxelGridGraph.Adj ((x₁, y₁), z₁) ((x₂, y₂), z₂)
    rw [voxelGridGraph_adj_iff]
    simp only [boxProd_adj, pathGraph_adj, Prod.mk.injEq, Fin.ext_iff]
    tauto

/-- `occupiedGraph halfGridSlab` is connected (`C = 1`). -/
theorem halfGridSlab_connected : (occupiedGraph halfGridSlab).Connected :=
  (slabIso halfGridSlab fun v ↦ by
    simp only [halfGridSlab, Finset.mem_filter, Finset.mem_univ, true_and]).connected_iff.mpr
    (((connected_pathGraph_add_one 7).boxProd (connected_pathGraph_add_one 15)).boxProd
      (connected_pathGraph_add_one 15))

/-- `occupiedGraph halfGridSlab` has exactly `5632` edges (`1792 + 1920 + 1920`). -/
theorem card_edgeFinset_halfGridSlab : (occupiedGraph halfGridSlab).edgeFinset.card = 5632 := by
  rw [card_edgeFinset_occupiedGraph_eq_posDir]
  have hx : posXEdges halfGridSlab =
      Finset.univ.filter fun v : Voxel ↦ v.1.1.val < 7 ∧ v.1.2.val < 16 ∧ v.2.val < 16 := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [posXEdges, halfGridSlab, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.is_lt, and_true]
    constructor
    · rintro ⟨hx, ⟨_, hnext⟩⟩
      omega
    · intro hx
      exact ⟨by omega, ⟨show x.val + 1 < 16 by omega, by omega⟩⟩
  have hy : posYEdges halfGridSlab =
      Finset.univ.filter fun v : Voxel ↦ v.1.1.val < 8 ∧ v.1.2.val < 15 ∧ v.2.val < 16 := by
    ext ⟨⟨x, y⟩, z⟩
    have hyLt : y.val < 16 := y.isLt
    simp only [posYEdges, halfGridSlab, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.is_lt, and_true]
    constructor
    · rintro ⟨hx, ⟨hnext, _⟩⟩
      have hnext' : y.val + 1 < 16 := hnext
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hx, ⟨show y.val + 1 < 16 by omega, hx⟩⟩
  have hz : posZEdges halfGridSlab =
      Finset.univ.filter fun v : Voxel ↦ v.1.1.val < 8 ∧ v.1.2.val < 16 ∧ v.2.val < 15 := by
    ext ⟨⟨x, y⟩, z⟩
    have hzLt : z.val < 16 := z.isLt
    simp only [posZEdges, halfGridSlab, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.is_lt, true_and]
    constructor
    · rintro ⟨hx, ⟨hnext, _⟩⟩
      have hnext' : z.val + 1 < 16 := hnext
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, hz⟩
      exact ⟨hx, ⟨show z.val + 1 < 16 by omega, hx⟩⟩
  rw [hx, hy, hz, card_voxelBox 7 16 16 (by omega) le_rfl le_rfl,
    card_voxelBox 8 15 16 (by omega) (by omega) le_rfl,
    card_voxelBox 8 16 15 (by omega) le_rfl (by omega)]

/-- The `8 × 16 × 16` half-grid slab has exact graph cycle rank `β₁ = 5632 - 2048 + 1 = 3585`. -/
theorem cycleRank_halfGridSlab : cycleRank halfGridSlab = 3585 := by
  rw [cycleRank_eq_of_connected halfGridSlab_connected, card_edgeFinset_halfGridSlab,
    card_halfGridSlab]
  decide

end Papers.arxiv_2603_23505
