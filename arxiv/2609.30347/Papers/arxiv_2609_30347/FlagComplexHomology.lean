module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedSimplicialHomology.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_30347.TriangulatedDisk

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Flag-Complex Simplicial Homology on Triangulated Disks

Formalizes the bond-percolation flag-complex filtration and its genuine ordered simplicial
homology for `TriangulatedDisk` instances,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `occupiedEdgeFinset`, `occupiedSubgraph`, `occupiedEdgeCount`, `triangleEdges`,
  `triangleThreshold`, `occupiedFaceCount`, `occupiedFlagComplex`: edge-threshold filtration and
  Whitney clique complex $K_p = (G_p)^{\mathrm{clique}}$ of a triangulated disk.
* `orderFreeBetti`, `orderFreeBetti_zero_eq`, `orderFreeBetti_succ`,
  `orderFreeBetti_eq_bettiNumber`, `orderFreeBetti_eq_zero_of_bound`,
  `eulerChar_eq_sum_orderFreeBetti`: order-free simplicial Betti numbers on arbitrary vertex types
  and their Euler–Poincaré relation.
* `faceCount_occupiedFlagComplex_zero`, `faceCount_occupiedFlagComplex_one`,
  `faceCount_occupiedFlagComplex_two`, `eulerChar_occupiedFlagComplex`,
  `disk_cliqueComplex_eulerChar`: exact simplex counts and Euler characteristic $\chi(K_p)$.
* `bettiTwo_eq_zero`, `bettiZero`, `bettiOne`, `euler_betti_relation_field`,
  `orderFreeBetti_occupiedFlagComplex_one_eq`, `euler_betti_relation`: vanishing of $\beta_2(p)$
  over every division ring via boundary peeling (`exists_unique_face_edge_of_subset`), field
  independence of $\beta_1(p)$, and the non-tautological Euler–Betti identity
  $\beta_0(p) - \beta_1(p) = V - E(p) + F(p)$.
* `singleTriangleDisk`, `singleTriangleDisk_bettiOne_eq_zero`,
  `integral_singleTriangleDisk_bettiOne`: Section 2 zero persistence on an isolated triangle.

## Source correspondence

* `curvature-percolation-homology.tex`, Sections 2 and 4.1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

/-- Local decidable adjacency instance extracted from a `TriangulatedDisk`. -/
local instance instDecidableRelDiskAdj {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) : DecidableRel D.G.Adj :=
  D.decRel

section Filtration

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges of a triangulated disk `D` whose occupation threshold satisfies $u_e \le p$. -/
@[expose]
noncomputable def occupiedEdgeFinset (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    Finset (Sym2 V) :=
  D.G.edgeFinset.filter (fun e ↦ u e ≤ p)

/-- Definitional equation for `occupiedEdgeFinset`. -/
theorem occupiedEdgeFinset_def (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    occupiedEdgeFinset D u p = D.G.edgeFinset.filter (fun e ↦ u e ≤ p) := rfl

/-- Every occupied edge belongs to the ambient disk graph `D.G`. -/
theorem occupiedEdgeFinset_subset (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    occupiedEdgeFinset D u p ⊆ D.G.edgeFinset :=
  Finset.filter_subset _ _

/-- Occupied subgraph $G_p$ at percolation threshold $p$. -/
@[expose]
noncomputable def occupiedSubgraph (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet (occupiedEdgeFinset D u p : Set (Sym2 V))

/-- Definitional equation for `occupiedSubgraph`. -/
theorem occupiedSubgraph_def (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    occupiedSubgraph D u p = SimpleGraph.fromEdgeSet (occupiedEdgeFinset D u p : Set (Sym2 V)) :=
  rfl

/-- Every occupied subgraph `occupiedSubgraph D u p` is a subgraph of `D.G`. -/
theorem occupiedSubgraph_le (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    occupiedSubgraph D u p ≤ D.G := by
  intro v w hvw
  rw [occupiedSubgraph_def, SimpleGraph.fromEdgeSet_adj] at hvw
  exact SimpleGraph.mem_edgeFinset.mp (occupiedEdgeFinset_subset D u p hvw.1)

/-- Monotonicity of the occupied subgraph $G_p$ in the percolation parameter $p$. -/
theorem occupiedSubgraph_mono (D : TriangulatedDisk V) (u : Sym2 V → ℝ) {p q : ℝ}
    (hpq : p ≤ q) :
    occupiedSubgraph D u p ≤ occupiedSubgraph D u q := by
  rw [occupiedSubgraph_def, occupiedSubgraph_def]
  refine SimpleGraph.fromEdgeSet_mono ?_
  intro e he
  simp only [Finset.mem_coe, occupiedEdgeFinset_def, Finset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.trans hpq⟩

/-- Number $E(p)$ of edges occupied at percolation threshold $p$. -/
@[expose]
noncomputable def occupiedEdgeCount (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) : ℕ :=
  (occupiedEdgeFinset D u p).card

/-- Definitional equation for `occupiedEdgeCount`. -/
theorem occupiedEdgeCount_def (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    occupiedEdgeCount D u p = (occupiedEdgeFinset D u p).card := rfl

/-- The boundary edges of a triangular face `t` in `D.G`. -/
@[expose]
def triangleEdges (D : TriangulatedDisk V) (t : Finset V) : Finset (Sym2 V) :=
  D.G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ t)

/-- Definitional equation for `triangleEdges`. -/
theorem triangleEdges_def (D : TriangulatedDisk V) (t : Finset V) :
    triangleEdges D t = D.G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ t) := rfl

/-- Membership characterization for `triangleEdges`. -/
theorem mem_triangleEdges_iff {D : TriangulatedDisk V} {t : Finset V} {e : Sym2 V} :
    e ∈ triangleEdges D t ↔ e ∈ D.G.edgeFinset ∧ ∀ x ∈ e, x ∈ t := by
  rw [triangleEdges_def, Finset.mem_filter]

/-- Every boundary edge of a face `t` belongs to `D.G.edgeFinset`. -/
theorem triangleEdges_subset (D : TriangulatedDisk V) (t : Finset V) :
    triangleEdges D t ⊆ D.G.edgeFinset :=
  Finset.filter_subset _ _

/-- For every face $t \in D.\mathrm{faces}$, `triangleEdges D t` consists of three distinct
edges of `D.G`. -/
theorem exists_three_edges_of_mem_faces {D : TriangulatedDisk V} {t : Finset V}
    (ht : t ∈ D.faces) :
    ∃ e₁ e₂ e₃ : Sym2 V,
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      e₁ ∈ D.G.edgeFinset ∧ e₂ ∈ D.G.edgeFinset ∧ e₃ ∈ D.G.edgeFinset ∧
      triangleEdges D t = {e₁, e₂, e₃} := by
  have hcard : t.card = 3 := D.face_card_three t ht
  have hclq : D.G.IsClique (t : Set V) := D.face_isClique t ht
  rw [Finset.card_eq_three] at hcard
  rcases hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hab_adj : D.G.Adj a b := hclq (by simp) (by simp) hab
  have hac_adj : D.G.Adj a c := hclq (by simp) (by simp) hac
  have hbc_adj : D.G.Adj b c := hclq (by simp) (by simp) hbc
  refine ⟨s(a, b), s(a, c), s(b, c), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> contradiction
  · intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hbc h2
    · exact hac h1
  · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
  · exact SimpleGraph.mem_edgeFinset.mpr hab_adj
  · exact SimpleGraph.mem_edgeFinset.mpr hac_adj
  · exact SimpleGraph.mem_edgeFinset.mpr hbc_adj
  · ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [triangleEdges_def, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨hadj, hx, hy⟩
        have hne : x ≠ y := D.G.ne_of_adj hadj
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | simp
      · intro h
        rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab_adj, by simp⟩
        · exact ⟨hab_adj.symm, by simp⟩
        · exact ⟨hac_adj, by simp⟩
        · exact ⟨hac_adj.symm, by simp⟩
        · exact ⟨hbc_adj, by simp⟩
        · exact ⟨hbc_adj.symm, by simp⟩

/-- Every face `t ∈ D.faces` has a nonempty finset of boundary edges. -/
theorem triangleEdges_nonempty {D : TriangulatedDisk V} {t : Finset V} (ht : t ∈ D.faces) :
    (triangleEdges D t).Nonempty := by
  rcases exists_three_edges_of_mem_faces ht with ⟨e₁, _, _, _, _, _, _, _, _, htri⟩
  rw [htri]
  exact Finset.insert_nonempty _ _

/-- Occupation threshold $m_t = \max_{e \in \partial t} u_e$ at which triangle $t$ enters the
flag-complex filtration. -/
@[expose]
noncomputable def triangleThreshold (D : TriangulatedDisk V) (u : Sym2 V → ℝ)
    (t : Finset V) : ℝ :=
  if h : (triangleEdges D t).Nonempty then
    ((triangleEdges D t).image u).max' (h.image u)
  else 0

/-- Simplification of `triangleThreshold` when `triangleEdges D t` is nonempty. -/
theorem triangleThreshold_of_nonempty {D : TriangulatedDisk V} {u : Sym2 V → ℝ} {t : Finset V}
    (h : (triangleEdges D t).Nonempty) :
    triangleThreshold D u t = ((triangleEdges D t).image u).max' (h.image u) := by
  simp [triangleThreshold, h]

/-- A triangular face enters the filtration by threshold `p` iff all three of its edges do. -/
theorem triangleThreshold_le_iff {D : TriangulatedDisk V} {u : Sym2 V → ℝ} {t : Finset V}
    (ht : t ∈ D.faces) (p : ℝ) :
    triangleThreshold D u t ≤ p ↔ ∀ e ∈ triangleEdges D t, u e ≤ p := by
  have hne := triangleEdges_nonempty ht
  rw [triangleThreshold_of_nonempty hne, Finset.max'_le_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- If edge thresholds lie in `[0, 1]`, every triangle threshold lies in `[0, 1]`. -/
theorem triangleThreshold_mem_Icc {D : TriangulatedDisk V} {u : Sym2 V → ℝ}
    (hu : ∀ e ∈ D.G.edgeFinset, u e ∈ Set.Icc (0 : ℝ) 1) {t : Finset V} (ht : t ∈ D.faces) :
    triangleThreshold D u t ∈ Set.Icc (0 : ℝ) 1 := by
  have hne := triangleEdges_nonempty ht
  rw [triangleThreshold_of_nonempty hne]
  have hmem := Finset.max'_mem ((triangleEdges D t).image u) (hne.image u)
  rcases Finset.mem_image.mp hmem with ⟨e, he, hue⟩
  rw [← hue]
  exact hu e (triangleEdges_subset D t he)

/-- Number $F(p)$ of triangular faces occupied at percolation threshold $p$. -/
@[expose]
noncomputable def occupiedFaceCount (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) : ℕ :=
  (D.faces.filter (fun t ↦ triangleThreshold D u t ≤ p)).card

/-- Definitional equation for `occupiedFaceCount`. -/
theorem occupiedFaceCount_def (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    occupiedFaceCount D u p = (D.faces.filter (fun t ↦ triangleThreshold D u t ≤ p)).card := rfl

/-- Flag (Whitney clique) complex $(G_p)^{\mathrm{clique}}$ of the occupied subgraph at threshold
$p$. -/
@[expose]
noncomputable def occupiedFlagComplex (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    AbstractSimplicialComplex V :=
  (occupiedSubgraph D u p).cliqueComplex

/-- Definitional equation for `occupiedFlagComplex`. -/
theorem occupiedFlagComplex_def (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    occupiedFlagComplex D u p = (occupiedSubgraph D u p).cliqueComplex := rfl

/-- Monotonicity of the flag-complex filtration $K_p$ in the percolation parameter $p$. -/
theorem occupiedFlagComplex_mono (D : TriangulatedDisk V) (u : Sym2 V → ℝ) {p q : ℝ}
    (hpq : p ≤ q) :
    occupiedFlagComplex D u p ≤ occupiedFlagComplex D u q :=
  SimpleGraph.cliqueComplex_mono (occupiedSubgraph_mono D u hpq)

/-- Every face of `occupiedFlagComplex D u p` has cardinality at most `3` (since `D.G` is
$K_4$-free by `TriangulatedDisk.cliqueFree_four`). -/
theorem card_le_three_of_mem_occupiedFlagComplex (D : TriangulatedDisk V) (u : Sym2 V → ℝ)
    (p : ℝ) {σ : Finset V} (hσ : σ ∈ occupiedFlagComplex D u p) : σ.card ≤ 3 := by
  rw [occupiedFlagComplex_def, SimpleGraph.mem_cliqueComplex_iff] at hσ
  by_contra! hgt
  obtain ⟨τ, hτσ, hτcard⟩ := Finset.exists_subset_card_eq hgt
  have hcl : D.G.IsClique (τ : Set V) :=
    (hσ.2.mono (occupiedSubgraph_le D u p)).subset (Finset.coe_subset.mpr hτσ)
  exact D.cliqueFree_four τ ⟨hcl, hτcard⟩

end Filtration

section OrderFreeBetti

/-- Order-free `n`-th simplicial Betti number $\beta_n(K; \mathbb{F})$ over a division ring
`𝔽`, defined using a canonical well-order on the vertex type `ι` (matching
`AbstractSimplicialComplex.orderFreeReducedBetti` in positive degrees). -/
@[expose]
noncomputable def orderFreeBetti {ι : Type*} (K : AbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (n : ℕ) : ℕ :=
  @AbstractSimplicialComplex.bettiNumber ι (IsWellOrder.linearOrder WellOrderingRel) K 𝔽 _ n

/-- Definitional equation for `orderFreeBetti`. -/
theorem orderFreeBetti_def {ι : Type*} (K : AbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (n : ℕ) :
    orderFreeBetti K 𝔽 n =
      @AbstractSimplicialComplex.bettiNumber ι (IsWellOrder.linearOrder WellOrderingRel)
        K 𝔽 _ n :=
  rfl

/-- For a complex on a finite vertex type, `orderFreeBetti K 𝔽 0` equals the number of connected
components of its `1`-skeleton. -/
theorem orderFreeBetti_zero_eq {ι : Type*} [Finite ι] (K : AbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] :
    orderFreeBetti K 𝔽 0 = Nat.card K.oneSkeleton.ConnectedComponent := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  exact PaperLib.AbstractSimplicialComplex.bettiNumber_zero_eq_natCard_connectedComponent K 𝔽

/-- In every positive degree `n + 1`, `orderFreeBetti` coincides with
`AbstractSimplicialComplex.orderFreeReducedBetti`. -/
theorem orderFreeBetti_succ {ι : Type*} (K : AbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (n : ℕ) :
    orderFreeBetti K 𝔽 (n + 1) =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K 𝔽 (n + 1) := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  exact (PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ K 𝔽 n).symm

/-- On any finite linearly ordered vertex type, `orderFreeBetti K 𝔽 n` coincides with
`K.bettiNumber 𝔽 n`. -/
theorem orderFreeBetti_eq_bettiNumber {ι : Type*} [LinearOrder ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type*) [DivisionRing 𝔽] (n : ℕ) :
    orderFreeBetti K 𝔽 n = K.bettiNumber 𝔽 n := by
  cases n with
  | zero =>
    rw [orderFreeBetti_zero_eq,
      PaperLib.AbstractSimplicialComplex.bettiNumber_zero_eq_natCard_connectedComponent K 𝔽]
  | succ m =>
    rw [orderFreeBetti_succ,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber K 𝔽 (m + 1),
      PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ K 𝔽 m]

/-- If every face of `K` has cardinality at most `d`, then `orderFreeBetti K 𝔽 n = 0` for all
`d ≤ n`. -/
theorem orderFreeBetti_eq_zero_of_bound {ι : Type*}
    {K : AbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽] {d n : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) (hn : d ≤ n) :
    orderFreeBetti K 𝔽 n = 0 := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  exact K.bettiNumber_eq_zero_of_bound 𝔽 hd hn

/-- Simplicial Euler–Poincaré formula for `orderFreeBetti` on a finite vertex type. -/
theorem eulerChar_eq_sum_orderFreeBetti {ι : Type*} [Finite ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽] {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.eulerChar = ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (orderFreeBetti K 𝔽 n : ℤ) := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have : Finite (TauCeti.SetLike.Face K) := Subtype.finite
  exact K.eulerChar_eq_sum_bettiNumber 𝔽 hd

end OrderFreeBetti

section HomologyAndEulerBetti

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `0`-dimensional face count of `occupiedFlagComplex D u p` equals `Fintype.card V`. -/
theorem faceCount_occupiedFlagComplex_zero (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    (occupiedFlagComplex D u p).faceCount 0 = Fintype.card V := by
  have hset : {σ : Finset V | σ ∈ occupiedFlagComplex D u p ∧ σ.card = 1} =
      ((Finset.univ.image (fun v : V ↦ ({v} : Finset V)) : Finset (Finset V)) :
        Set (Finset V)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hcard⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨(occupiedFlagComplex D u p).singleton_mem v, Finset.card_singleton v⟩
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  change {σ : Finset V | σ ∈ occupiedFlagComplex D u p ∧ σ.card = 1}.ncard = Fintype.card V
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ]

/-- The `1`-dimensional face count of `occupiedFlagComplex D u p` equals
`occupiedEdgeCount D u p`. -/
theorem faceCount_occupiedFlagComplex_one (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    (occupiedFlagComplex D u p).faceCount 1 = occupiedEdgeCount D u p := by
  have hset : {σ : Finset V | σ ∈ occupiedFlagComplex D u p ∧ σ.card = 2} =
      (((occupiedEdgeFinset D u p).image Sym2.toFinset : Finset (Finset V)) :
        Set (Finset V)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨hσ, hcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      have hcl := (SimpleGraph.mem_cliqueComplex_iff.mp hσ).2
      have hadj : (occupiedSubgraph D u p).Adj x y := hcl (by simp) (by simp) hxy
      rw [occupiedSubgraph_def, SimpleGraph.fromEdgeSet_adj] at hadj
      refine ⟨s(x, y), hadj.1, ?_⟩
      ext z
      simp [Sym2.mem_toFinset]
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ x y =>
        have heG : s(x, y) ∈ D.G.edgeFinset := occupiedEdgeFinset_subset D u p he
        have hadjG : D.G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
        have hne : x ≠ y := D.G.ne_of_adj hadjG
        have hto : s(x, y).toFinset = {x, y} := by
          ext z; simp [Sym2.mem_toFinset]
        have hadj : (occupiedSubgraph D u p).Adj x y := by
          rw [occupiedSubgraph_def, SimpleGraph.fromEdgeSet_adj]
          exact ⟨he, hne⟩
        rw [hto]
        refine ⟨?_, Finset.card_pair hne⟩
        rw [occupiedFlagComplex_def, SimpleGraph.mem_cliqueComplex_iff]
        refine ⟨Finset.insert_nonempty x {y}, ?_⟩
        rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
        exact fun _ ↦ hadj
  have hinj : Set.InjOn Sym2.toFinset (occupiedEdgeFinset D u p : Set (Sym2 V)) := by
    intro e₁ he₁ e₂ _ heq
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hne₁ : x₁ ≠ y₁ :=
          D.G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (occupiedEdgeFinset_subset D u p he₁))
        have hx₁ : x₁ ∈ s(x₂, y₂).toFinset := heq ▸ (Sym2.mem_toFinset.mpr (by simp))
        have hy₁ : y₁ ∈ s(x₂, y₂).toFinset := heq ▸ (Sym2.mem_toFinset.mpr (by simp))
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx₁ hy₁
        rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
        · exact absurd rfl hne₁
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne₁
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  change {σ : Finset V | σ ∈ occupiedFlagComplex D u p ∧ σ.card = 2}.ncard =
    occupiedEdgeCount D u p
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, occupiedEdgeCount_def]

/-- The `2`-dimensional face count of `occupiedFlagComplex D u p` equals
`occupiedFaceCount D u p`. -/
theorem faceCount_occupiedFlagComplex_two (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    (occupiedFlagComplex D u p).faceCount 2 = occupiedFaceCount D u p := by
  have hset : {σ : Finset V | σ ∈ occupiedFlagComplex D u p ∧ σ.card = 3} =
      ((D.faces.filter (fun t ↦ triangleThreshold D u t ≤ p) : Finset (Finset V)) :
        Set (Finset V)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨ht, hcard⟩
      have hcl_occ := (SimpleGraph.mem_cliqueComplex_iff.mp ht).2
      have ht_faces : t ∈ D.faces :=
        D.clique_mem_faces t hcard (hcl_occ.mono (occupiedSubgraph_le D u p))
      refine ⟨ht_faces, (triangleThreshold_le_iff ht_faces p).mpr fun e he ↦ ?_⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_triangleEdges_iff] at he
        have hadjG : D.G.Adj x y := SimpleGraph.mem_edgeFinset.mp he.1
        have hne : x ≠ y := D.G.ne_of_adj hadjG
        have hx : x ∈ t := he.2 x (by simp)
        have hy : y ∈ t := he.2 y (by simp)
        have hadj : (occupiedSubgraph D u p).Adj x y := hcl_occ hx hy hne
        rw [occupiedSubgraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
          occupiedEdgeFinset_def, Finset.mem_filter] at hadj
        exact hadj.1.2
    · rintro ⟨ht_faces, hle⟩
      have hcard : t.card = 3 := D.face_card_three t ht_faces
      have hne_t : t.Nonempty := Finset.card_pos.mp (by omega)
      have hclG : D.G.IsClique (t : Set V) := D.face_isClique t ht_faces
      refine ⟨?_, hcard⟩
      rw [occupiedFlagComplex_def, SimpleGraph.mem_cliqueComplex_iff]
      refine ⟨hne_t, fun x hx y hy hne ↦ ?_⟩
      have hadjG : D.G.Adj x y := hclG hx hy hne
      have he_tri : s(x, y) ∈ triangleEdges D t := by
        rw [mem_triangleEdges_iff]
        refine ⟨SimpleGraph.mem_edgeFinset.mpr hadjG, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hx
        · exact hy
      have hu_le : u s(x, y) ≤ p := (triangleThreshold_le_iff ht_faces p).mp hle s(x, y) he_tri
      rw [occupiedSubgraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
        occupiedEdgeFinset_def, Finset.mem_filter]
      exact ⟨⟨SimpleGraph.mem_edgeFinset.mpr hadjG, hu_le⟩, hne⟩
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  change {σ : Finset V | σ ∈ occupiedFlagComplex D u p ∧ σ.card = 3}.ncard =
    occupiedFaceCount D u p
  rw [hset, Set.ncard_coe_finset, occupiedFaceCount_def]

/-- Combinatorial Euler characteristic of `occupiedFlagComplex D u p`:
$\chi(K_p) = V - E(p) + F(p)$. -/
theorem eulerChar_occupiedFlagComplex (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    (occupiedFlagComplex D u p).eulerChar =
      (Fintype.card V : ℤ) - occupiedEdgeCount D u p + occupiedFaceCount D u p := by
  have hfin : (occupiedFlagComplex D u p).faces.Finite := Set.toFinite _
  rw [AbstractSimplicialComplex.eulerChar_eq_sum_faceCount hfin
      (fun _ hσ ↦ card_le_three_of_mem_occupiedFlagComplex D u p hσ),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    faceCount_occupiedFlagComplex_zero, faceCount_occupiedFlagComplex_one,
    faceCount_occupiedFlagComplex_two]
  norm_num
  ring

/-- The Whitney clique complex of the full triangulated disk graph `D.G` has Euler characteristic
`1`. -/
theorem disk_cliqueComplex_eulerChar (D : TriangulatedDisk V) :
    D.G.cliqueComplex.eulerChar = 1 := by
  let u₀ : Sym2 V → ℝ := fun _ ↦ 0
  have hedge : occupiedEdgeFinset D u₀ 1 = D.G.edgeFinset := by
    ext e
    simp [occupiedEdgeFinset_def, u₀]
  have hsub : occupiedSubgraph D u₀ 1 = D.G := by
    rw [occupiedSubgraph_def, hedge, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  have hcmplx : occupiedFlagComplex D u₀ 1 = D.G.cliqueComplex := by
    rw [occupiedFlagComplex_def, hsub]
  have hecount : occupiedEdgeCount D u₀ 1 = D.G.edgeFinset.card := by
    rw [occupiedEdgeCount_def, hedge]
  have hface : occupiedFaceCount D u₀ 1 = D.faces.card := by
    rw [occupiedFaceCount_def]
    congr 1
    ext t
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro ht
    exact (triangleThreshold_le_iff ht 1).mpr fun _ _ ↦ zero_le_one
  have hchi := eulerChar_occupiedFlagComplex D u₀ 1
  rw [hcmplx, hecount, hface] at hchi
  exact hchi.trans D.euler_eq_one

/-- Vanishing of $\beta_2(p)$ over every division ring `𝔽`:
every $2$-cycle in `occupiedFlagComplex D u p` vanishes by boundary peeling
(`TriangulatedDisk.exists_unique_face_edge_of_subset`). -/
theorem bettiTwo_eq_zero (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ)
    (𝔽 : Type*) [DivisionRing 𝔽] :
    orderFreeBetti (occupiedFlagComplex D u p) 𝔽 2 = 0 := by
  classical
  let K := occupiedFlagComplex D u p
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  change K.bettiNumber 𝔽 2 = 0
  have hker : LinearMap.ker (K.orderedOutBoundary 𝔽 2) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker, AbstractSimplicialComplex.orderedOutBoundary_succ] at hz
    by_contra hz0
    have hz_ne : z.support.Nonempty := Finsupp.support_nonempty_iff.mpr hz0
    let S : Finset (Finset V) := z.support.image (fun c : K.RealizationCell 2 ↦ c.1.1)
    have hS_ne : S.Nonempty := hz_ne.image _
    have hS_sub : S ⊆ D.faces := by
      intro t ht
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
      have hcl : D.G.IsClique (c.1.1 : Set V) :=
        (SimpleGraph.mem_cliqueComplex_iff.mp c.1.2).2.mono (occupiedSubgraph_le D u p)
      exact D.clique_mem_faces c.1.1 c.2 hcl
    obtain ⟨t₀, ht₀S, a, hat₀, b, hbt₀, hab, huniq⟩ :=
      D.exists_unique_face_edge_of_subset S hS_sub hS_ne
    obtain ⟨c₀, hc₀_supp, hc₀_val⟩ := Finset.mem_image.mp ht₀S
    have hab_sub : ({a, b} : Finset V) ⊆ c₀.1.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hc₀_val ▸ hat₀
      · exact hc₀_val ▸ hbt₀
    have hab_mem : ({a, b} : Finset V) ∈ K :=
      K.isRelLowerSet_faces.mem_of_le c₀.1.2 hab_sub (Finset.insert_nonempty a {b})
    let d : K.RealizationCell 1 := ⟨⟨{a, b}, hab_mem⟩, Finset.card_pair hab⟩
    have hz' : TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 1 z = 0 := hz
    have hzd : (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 1 z) d = 0 := by
      rw [hz', Finsupp.zero_apply]
    have hexp : TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 1 z =
        ∑ c ∈ z.support, z c • TauCeti.OrderedSimplicialChain.boundaryCell 𝔽 c := by
      have hterm : ∀ c, Finsupp.single c (z c) = z c • Finsupp.single c (1 : 𝔽) := fun c ↦ by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum]
      rw [map_sum]
      simp_rw [hterm, map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one]
    rw [hexp, Finsupp.finsetSum_apply] at hzd
    rw [Finset.sum_eq_single c₀] at hzd
    · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at hzd
      rcases hzd with hc₀_zero | hbd_zero
      · exact (Finsupp.mem_support_iff.mp hc₀_supp) hc₀_zero
      · exact (TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff 𝔽 c₀ d).mpr
          hab_sub hbd_zero
    · intro c hc hcc₀
      have hnot : ¬ d.1.1 ⊆ c.1.1 := by
        intro hsub
        have ha_c : a ∈ c.1.1 := hsub (Finset.mem_insert_self a {b})
        have hb_c : b ∈ c.1.1 := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have hc_eq : c.1.1 = t₀ := huniq c.1.1 (Finset.mem_image_of_mem _ hc) ha_c hb_c
        exact hcc₀ (AbstractSimplicialComplex.RealizationCell.ext (hc_eq.trans hc₀_val.symm))
      simp [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset 𝔽 c d hnot]
    · intro hnot
      exact False.elim (hnot hc₀_supp)
  have : Subsingleton (LinearMap.ker (K.orderedOutBoundary 𝔽 2)) := by
    rw [hker]
    infer_instance
  have : Subsingleton (K.SimplicialHomology 𝔽 2) := inferInstance
  rw [AbstractSimplicialComplex.bettiNumber_def]
  exact Module.finrank_zero_of_subsingleton

/-- Zeroth Betti number $\beta_0(p)$ of the occupied subcomplex at threshold $p$, equal to the
number of connected components of $G_p$. -/
@[expose]
noncomputable def bettiZero (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) : ℕ :=
  Nat.card (occupiedSubgraph D u p).ConnectedComponent

/-- Definitional equation for `bettiZero`. -/
theorem bettiZero_def (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    bettiZero D u p = Nat.card (occupiedSubgraph D u p).ConnectedComponent := rfl

/-- `bettiZero D u p` equals `orderFreeBetti (occupiedFlagComplex D u p) 𝔽 0` over every division
ring `𝔽`. -/
theorem bettiZero_eq_orderFreeBetti_zero (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ)
    (𝔽 : Type*) [DivisionRing 𝔽] :
    bettiZero D u p = orderFreeBetti (occupiedFlagComplex D u p) 𝔽 0 := by
  rw [orderFreeBetti_zero_eq, occupiedFlagComplex_def, SimpleGraph.oneSkeleton_cliqueComplex,
    bettiZero_def]

/-- First simplicial Betti number $\beta_1(p) = \dim_{\mathbb{Q}} H_1(K_p; \mathbb{Q})$ of the
occupied flag complex. -/
@[expose]
noncomputable def bettiOne (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) : ℕ :=
  orderFreeBetti (occupiedFlagComplex D u p) ℚ 1

/-- Definitional equation for `bettiOne`. -/
theorem bettiOne_def (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    bettiOne D u p = orderFreeBetti (occupiedFlagComplex D u p) ℚ 1 := rfl

/-- Under any `[LinearOrder V]`, `bettiOne D u p` equals
`(occupiedFlagComplex D u p).bettiNumber ℚ 1`. -/
theorem bettiOne_eq_bettiNumber [LinearOrder V] (D : TriangulatedDisk V) (u : Sym2 V → ℝ)
    (p : ℝ) :
    bettiOne D u p = (occupiedFlagComplex D u p).bettiNumber ℚ 1 := by
  rw [bettiOne_def]
  exact orderFreeBetti_eq_bettiNumber (occupiedFlagComplex D u p) ℚ 1

/-- Simplicial Euler–Betti relation over an arbitrary division ring `𝔽`:
$\beta_0(K_p; \mathbb{F}) - \beta_1(K_p; \mathbb{F}) = V - E(p) + F(p)$. -/
theorem euler_betti_relation_field (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ)
    (𝔽 : Type*) [DivisionRing 𝔽] :
    (orderFreeBetti (occupiedFlagComplex D u p) 𝔽 0 : ℤ) -
        orderFreeBetti (occupiedFlagComplex D u p) 𝔽 1 =
      (Fintype.card V : ℤ) - occupiedEdgeCount D u p + occupiedFaceCount D u p := by
  have hep := eulerChar_eq_sum_orderFreeBetti 𝔽
    (fun _ hσ ↦ card_le_three_of_mem_occupiedFlagComplex D u p hσ)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    bettiTwo_eq_zero D u p 𝔽] at hep
  rw [← eulerChar_occupiedFlagComplex D u p, hep]
  norm_num
  ring

/-- Complete field independence of $\beta_1(K_p; \mathbb{F})$ across every division ring `𝔽`
(a consequence of $\beta_2(p) = 0$ and the Euler–Poincaré formula). -/
theorem orderFreeBetti_occupiedFlagComplex_one_eq (D : TriangulatedDisk V) (u : Sym2 V → ℝ)
    (p : ℝ) (𝔽 : Type*) [DivisionRing 𝔽] :
    orderFreeBetti (occupiedFlagComplex D u p) 𝔽 1 = bettiOne D u p := by
  have hF := euler_betti_relation_field D u p 𝔽
  have hQ := euler_betti_relation_field D u p ℚ
  rw [← bettiZero_eq_orderFreeBetti_zero D u p 𝔽] at hF
  rw [← bettiZero_eq_orderFreeBetti_zero D u p ℚ, ← bettiOne_def] at hQ
  omega

/-- Genuine Euler–Betti relation:
$\beta_0(p) - \beta_1(p) = V - E(p) + F(p)$. -/
theorem euler_betti_relation (D : TriangulatedDisk V) (u : Sym2 V → ℝ) (p : ℝ) :
    (bettiZero D u p : ℤ) - bettiOne D u p =
      (Fintype.card V : ℤ) - occupiedEdgeCount D u p + occupiedFaceCount D u p := by
  rw [bettiZero_eq_orderFreeBetti_zero D u p ℚ, bettiOne_def]
  exact euler_betti_relation_field D u p ℚ

end HomologyAndEulerBetti

section SingleTriangle

/-- Single isolated triangle as a `TriangulatedDisk (Fin 3)` with $V = 3$, $b = 3$, $E = 3$, and
$F = 1$. -/
@[expose]
def singleTriangleDisk : TriangulatedDisk (Fin 3) where
  G := ⊤
  decRel := inferInstance
  faces := {Finset.univ}
  boundaryEdges := (⊤ : SimpleGraph (Fin 3)).edgeFinset
  face_card_three t ht := by
    rw [Finset.mem_singleton] at ht
    subst ht
    decide
  face_isClique t ht := by
    rw [Finset.mem_singleton] at ht
    subst ht
    exact SimpleGraph.IsClique.top _
  clique_mem_faces t ht _ := by
    rw [Finset.mem_singleton]
    exact Finset.eq_univ_of_card t (by simpa using ht)
  boundary_subset_edges := Finset.Subset.rfl
  connected := SimpleGraph.connected_top
  euler_eq_one := by decide
  edge_face_incidence e he := by
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
    simp [Finset.filter_singleton]
  exists_unique_face_edge_of_subset S hS hSne := by
    obtain ⟨t, htS⟩ := hSne
    have ht : t = Finset.univ := Finset.mem_singleton.mp (hS htS)
    refine ⟨Finset.univ, ht ▸ htS, 0, Finset.mem_univ 0, 1, Finset.mem_univ 1, by decide, ?_⟩
    intro t' ht' _ _
    exact Finset.mem_singleton.mp (hS ht')

private lemma univ_eq_triple_fin3 {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
  have hsub : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
    refine Finset.eq_univ_of_card {a, b, c} ?_
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton, Fintype.card_fin]
  intro x
  have hx : x ∈ ({a, b, c} : Finset (Fin 3)) := hsub ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

private lemma card_connectedComponent_fin3_eq {H : SimpleGraph (Fin 3)}
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hnot : ¬ H.Adj a c)
    [Decidable (H.Adj a b)] [Decidable (H.Adj b c)] :
    Nat.card H.ConnectedComponent + (if H.Adj a b then 1 else 0) +
        (if H.Adj b c then 1 else 0) = 3 := by
  have h3 := univ_eq_triple_fin3 hab hac hbc
  by_cases h1 : H.Adj a b <;> by_cases h2 : H.Adj b c
  · have hconn : H.Connected := by
      refine ⟨fun x y ↦ ?_⟩
      have hreach_b : ∀ z : Fin 3, H.Reachable z b := fun z ↦ by
        rcases h3 z with hz | hz | hz
        · rw [hz]; exact h1.reachable
        · rw [hz]
        · rw [hz]; exact h2.symm.reachable
      exact (hreach_b x).trans (hreach_b y).symm
    have hcard : Nat.card H.ConnectedComponent = 1 :=
      SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
    rw [hcard]
    simp [h1, h2]
  · let toFun : H.ConnectedComponent → Bool :=
      Quot.lift (fun x ↦ decide (x = a ∨ x = b)) fun x y hxy ↦ by
        obtain ⟨w⟩ := hxy
        induction w with
        | nil => rfl
        | @cons u v _ hadj _ ih =>
          refine Eq.trans ?_ ih
          rcases h3 u with rfl | rfl | rfl <;> rcases h3 v with rfl | rfl | rfl
          · exact absurd rfl (H.ne_of_adj hadj)
          · simp
          · exact absurd hadj hnot
          · simp
          · exact absurd rfl (H.ne_of_adj hadj)
          · exact absurd hadj h2
          · exact absurd hadj.symm hnot
          · exact absurd hadj.symm h2
          · exact absurd rfl (H.ne_of_adj hadj)
    have hto : ∀ x : Fin 3, toFun (H.connectedComponentMk x) = decide (x = a ∨ x = b) :=
      fun _ ↦ rfl
    have heq : H.ConnectedComponent ≃ Bool :=
      { toFun := toFun
        invFun := fun k ↦ H.connectedComponentMk (if k then a else c)
        left_inv := fun q ↦ q.ind fun x ↦ by
          rw [hto]
          rcases h3 x with rfl | rfl | rfl
          · simp
          · simp [h1.reachable]
          · simp [hac.symm, hbc.symm]
        right_inv := fun k ↦ by
          rw [hto]
          cases k
          · simp [hac.symm, hbc.symm]
          · simp }
    have hcard : Nat.card H.ConnectedComponent = 2 := by
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [hcard]
    simp [h1, h2]
  · let toFun : H.ConnectedComponent → Bool :=
      Quot.lift (fun x ↦ decide (x = b ∨ x = c)) fun x y hxy ↦ by
        obtain ⟨w⟩ := hxy
        induction w with
        | nil => rfl
        | @cons u v _ hadj _ ih =>
          refine Eq.trans ?_ ih
          rcases h3 u with rfl | rfl | rfl <;> rcases h3 v with rfl | rfl | rfl
          · exact absurd rfl (H.ne_of_adj hadj)
          · exact absurd hadj h1
          · exact absurd hadj hnot
          · exact absurd hadj.symm h1
          · exact absurd rfl (H.ne_of_adj hadj)
          · simp
          · exact absurd hadj.symm hnot
          · simp
          · exact absurd rfl (H.ne_of_adj hadj)
    have hto : ∀ x : Fin 3, toFun (H.connectedComponentMk x) = decide (x = b ∨ x = c) :=
      fun _ ↦ rfl
    have heq : H.ConnectedComponent ≃ Bool :=
      { toFun := toFun
        invFun := fun k ↦ H.connectedComponentMk (if k then b else a)
        left_inv := fun q ↦ q.ind fun x ↦ by
          rw [hto]
          rcases h3 x with rfl | rfl | rfl
          · simp [hab, hac]
          · simp
          · simp [h2.reachable]
        right_inv := fun k ↦ by
          rw [hto]
          cases k
          · simp [hab, hac]
          · simp }
    have hcard : Nat.card H.ConnectedComponent = 2 := by
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [hcard]
    simp [h1, h2]
  · have heq : H.ConnectedComponent ≃ Fin 3 :=
      { toFun := Quot.lift id fun x y hxy ↦ by
          obtain ⟨w⟩ := hxy
          induction w with
          | nil => rfl
          | @cons u v _ hadj _ _ =>
            exfalso
            rcases h3 u with rfl | rfl | rfl <;> rcases h3 v with rfl | rfl | rfl
            · exact H.ne_of_adj hadj rfl
            · exact h1 hadj
            · exact hnot hadj
            · exact h1 hadj.symm
            · exact H.ne_of_adj hadj rfl
            · exact h2 hadj
            · exact hnot hadj.symm
            · exact h2 hadj.symm
            · exact H.ne_of_adj hadj rfl
        invFun := H.connectedComponentMk
        left_inv := fun q ↦ q.ind fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard : Nat.card H.ConnectedComponent = 3 := by
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hcard]
    simp [h1, h2]

private lemma singleTriangle_edgeCount_eq (u : Sym2 (Fin 3) → ℝ) (p : ℝ)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnot : ¬ (occupiedSubgraph singleTriangleDisk u p).Adj a c)
    [Decidable ((occupiedSubgraph singleTriangleDisk u p).Adj a b)]
    [Decidable ((occupiedSubgraph singleTriangleDisk u p).Adj b c)] :
    occupiedEdgeCount singleTriangleDisk u p =
      (if (occupiedSubgraph singleTriangleDisk u p).Adj a b then 1 else 0) +
        (if (occupiedSubgraph singleTriangleDisk u p).Adj b c then 1 else 0) := by
  classical
  have h3 := univ_eq_triple_fin3 hab hac hbc
  have hadj_iff : ∀ x y : Fin 3, x ≠ y → (s(x, y) ∈ occupiedEdgeFinset singleTriangleDisk u p ↔
      (occupiedSubgraph singleTriangleDisk u p).Adj x y) := fun x y hne ↦ by
    simp only [occupiedSubgraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
      and_iff_left hne]
  have hsub : occupiedEdgeFinset singleTriangleDisk u p =
      ({s(a, b), s(b, c)} : Finset (Sym2 (Fin 3))).filter
        (fun e ↦ e ∈ occupiedEdgeFinset singleTriangleDisk u p) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
        iff_and_self]
      intro he
      have hne : x ≠ y := singleTriangleDisk.G.ne_of_adj
        (SimpleGraph.mem_edgeFinset.mp (occupiedEdgeFinset_subset singleTriangleDisk u p he))
      have hadj : (occupiedSubgraph singleTriangleDisk u p).Adj x y := (hadj_iff x y hne).mp he
      rcases h3 x with rfl | rfl | rfl <;> rcases h3 y with rfl | rfl | rfl
      · exact absurd rfl hne
      · left; left; exact ⟨rfl, rfl⟩
      · exact absurd hadj hnot
      · left; right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · right; left; exact ⟨rfl, rfl⟩
      · exact absurd hadj.symm hnot
      · right; right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hne
  rw [occupiedEdgeCount_def, hsub, Finset.filter_insert, Finset.filter_singleton]
  have hne_ab_bc : s(a, b) ≠ s(b, c) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  by_cases hab_mem : s(a, b) ∈ occupiedEdgeFinset singleTriangleDisk u p <;>
    by_cases hbc_mem : s(b, c) ∈ occupiedEdgeFinset singleTriangleDisk u p
  · have hab_adj := (hadj_iff a b hab).mp hab_mem
    have hbc_adj := (hadj_iff b c hbc).mp hbc_mem
    simp [hab_mem, hbc_mem, hne_ab_bc, hab_adj, hbc_adj]
  · have hab_adj := (hadj_iff a b hab).mp hab_mem
    have hbc_adj : ¬ (occupiedSubgraph singleTriangleDisk u p).Adj b c :=
      fun h ↦ hbc_mem ((hadj_iff b c hbc).mpr h)
    simp [hab_mem, hbc_mem, hab_adj, hbc_adj]
  · have hab_adj : ¬ (occupiedSubgraph singleTriangleDisk u p).Adj a b :=
      fun h ↦ hab_mem ((hadj_iff a b hab).mpr h)
    have hbc_adj := (hadj_iff b c hbc).mp hbc_mem
    simp [hab_mem, hbc_mem, hab_adj, hbc_adj]
  · have hab_adj : ¬ (occupiedSubgraph singleTriangleDisk u p).Adj a b :=
      fun h ↦ hab_mem ((hadj_iff a b hab).mpr h)
    have hbc_adj : ¬ (occupiedSubgraph singleTriangleDisk u p).Adj b c :=
      fun h ↦ hbc_mem ((hadj_iff b c hbc).mpr h)
    simp [hab_mem, hbc_mem, hab_adj, hbc_adj]

/-- Zero persistence on an isolated triangle: for every edge
threshold assignment `u` and parameter `p`, `bettiOne singleTriangleDisk u p = 0`. -/
theorem singleTriangleDisk_bettiOne_eq_zero (u : Sym2 (Fin 3) → ℝ) (p : ℝ) :
    bettiOne singleTriangleDisk u p = 0 := by
  classical
  by_cases hAll : u s(0, 1) ≤ p ∧ u s(0, 2) ≤ p ∧ u s(1, 2) ≤ p
  · have htop : occupiedFlagComplex singleTriangleDisk u p = ⊤ := by
      refine SetLike.ext fun σ ↦ ?_
      rw [occupiedFlagComplex_def, SimpleGraph.mem_cliqueComplex_iff,
        TauCeti.AbstractSimplicialComplex.mem_top_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x _ y _ hxy ↦ ?_⟩⟩
      rw [occupiedSubgraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
        occupiedEdgeFinset_def, Finset.mem_filter]
      refine ⟨⟨SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩, hxy⟩
      · change (⊤ : SimpleGraph (Fin 3)).Adj x y
        exact hxy
      · fin_cases x <;> fin_cases y
        · exact absurd rfl hxy
        · exact hAll.1
        · exact hAll.2.1
        · rw [Sym2.eq_swap]; exact hAll.1
        · exact absurd rfl hxy
        · exact hAll.2.2
        · rw [Sym2.eq_swap]; exact hAll.2.1
        · rw [Sym2.eq_swap]; exact hAll.2.2
        · exact absurd rfl hxy
    rw [bettiOne_def, htop, orderFreeBetti_succ,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_top_fin_three_one ℚ]
  · have hF : occupiedFaceCount singleTriangleDisk u p = 0 := by
      rw [occupiedFaceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht hle
      have htri : ∀ x y : Fin 3, x ≠ y → s(x, y) ∈ triangleEdges singleTriangleDisk t := by
        intro x y hxy
        rw [mem_triangleEdges_iff]
        refine ⟨SimpleGraph.mem_edgeFinset.mpr ?_, fun z _ ↦ ?_⟩
        · change (⊤ : SimpleGraph (Fin 3)).Adj x y
          exact hxy
        · have ht_univ : t = Finset.univ := Finset.mem_singleton.mp ht
          exact ht_univ ▸ Finset.mem_univ z
      have hle' := (triangleThreshold_le_iff ht p).mp hle
      exact hAll ⟨hle' _ (htri 0 1 (by decide)), hle' _ (htri 0 2 (by decide)),
        hle' _ (htri 1 2 (by decide))⟩
    have hadj_miss : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ¬ (occupiedSubgraph singleTriangleDisk u p).Adj a c := by
      have hadj_of : ∀ x y : Fin 3, x ≠ y →
          ((occupiedSubgraph singleTriangleDisk u p).Adj x y ↔ u s(x, y) ≤ p) := by
        intro x y hxy
        rw [occupiedSubgraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
          occupiedEdgeFinset_def, Finset.mem_filter]
        simp only [SimpleGraph.mem_edgeFinset]
        exact ⟨fun h ↦ h.1.2,
          fun h ↦ ⟨⟨show (⊤ : SimpleGraph (Fin 3)).Adj x y from hxy, h⟩, hxy⟩⟩
      by_cases h01 : u s(0, 1) ≤ p
      · by_cases h02 : u s(0, 2) ≤ p
        · refine ⟨1, 0, 2, by decide, by decide, by decide, ?_⟩
          rw [hadj_of 1 2 (by decide)]
          exact fun h12 ↦ hAll ⟨h01, h02, h12⟩
        · refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
          rwa [hadj_of 0 2 (by decide)]
      · refine ⟨0, 2, 1, by decide, by decide, by decide, ?_⟩
        rwa [hadj_of 0 1 (by decide)]
    obtain ⟨a, b, c, hab, hac, hbc, hnot⟩ := hadj_miss
    have hsum := card_connectedComponent_fin3_eq a b c hab hac hbc hnot
    have hE := singleTriangle_edgeCount_eq u p hab hac hbc hnot
    have heuler := euler_betti_relation singleTriangleDisk u p
    rw [bettiZero_def] at heuler
    rw [hF, Fintype.card_fin] at heuler
    omega

/-- Integrated first Betti number on an isolated triangle vanishes identically. -/
theorem integral_singleTriangleDisk_bettiOne (u : Sym2 (Fin 3) → ℝ) :
    ∫ p in (0 : ℝ)..1, (bettiOne singleTriangleDisk u p : ℝ) = 0 := by
  have hzero : (fun p : ℝ ↦ (bettiOne singleTriangleDisk u p : ℝ)) = fun _ ↦ (0 : ℝ) := by
    ext p
    simp [singleTriangleDisk_bettiOne_eq_zero]
  rw [hzero, intervalIntegral.integral_zero]

end SingleTriangle

end Papers.arxiv_2609_30347
