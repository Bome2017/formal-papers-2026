module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Zelazo, Louis Theran, "Combinatorial
   Admissibility in Control-Affine Networks", arXiv:2603.17129v2,
   https://arxiv.org/abs/2603.17129. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import PaperLib.Combinatorics.InfiniteMatching.CantorBernstein
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Papers.arxiv_2603_17129.Admissibility

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Generic Admissibility and Combinatorial Matching Certificates

This module formalizes Section IV.D (`\label{subsec:combinatorial_admissibility}`) of
`main.tex` (`arXiv:2603.17129v2`) under standard Lean axioms.

## Main declarations

* `TreeEdge`, `GraphOrientation.restrictSpanningTree`, `card_treeEdge`,
  `GraphOrientation.exists_incidenceMatrix_transpose_eq_mul`: spanning-tree edge restriction,
  `|E(T)| = |V| - 1`, and cycle-space factorization `B^\top = C B_\mathcal{T}^\top`.
* `ControlAffineNetwork.treeEdgeMap`, `treeEdgeJacobian`, `treeLiftMatrix`,
  `rank_treeEdgeJacobian_eq_rank_edgeJacobian`, `rank_edgeJacobian_le_of_spanningTree`: reduced
  tree map `F_\mathcal{T}`, tree Jacobian `J_\mathcal{T}`, tree lift matrix `A_\mathcal{T}`, and
  `\mathrm{rk}(A_\mathcal{T}) \le \mathrm{rk}(A) \le \mathrm{rk}(J) = \mathrm{rk}(J_\mathcal{T})
  \le (N - 1) d`.
* `neighborFinset`, `BipartiteMatching`, `maxMatchingCard`, `maxMatchingCard_eq_card_left_iff_hall`,
  `rank_le_maxMatchingCard_of_supported`, `rank_selectorMatrix_eq_card_left`: bipartite sparsity
  graphs (`BipartiteGraph`), matchings (`BipartiteGraph.IsMatching`), Hall's criterion, and
  Edmonds/Whiteley rank bounds.
* `treeSparsityGraph`, `IsCoordinateVertexInjectiveMatching`, `agentBlockSupport`,
  `treeLiftSupport`, `treeLiftSupport_iff_treeSparsityGraph`: bipartite support equivalence.
* `HasGenericEntryIndependence`, `HasGenericAgentBlockIndependence`,
  `ae_full_rank_of_treeLiftMatrix_witness`, `isGenericallyAdmissible_of_treeLiftMatrix_witness`,
  `matching_certificate`, `matching_certificate_exists_spanningTree`,
  `matching_certificate_witness`, `matching_certificate_of_agent_block_independence`,
  `matching_certificate_of_agent_block_independence_exists_spanningTree`,
  `treeLiftMatrix_entry_dependent_of_shared_vertex`,
  `not_hasGenericEntryIndependence_of_shared_vertex`,
  `matching_certificate_of_agent_block_independence_witness`: Theorem 2
  (`\label{thm:matching_certificate}`), Remark 6, shared-vertex coupling, and joint witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.17129v2`), Section IV.D
(`\label{subsec:combinatorial_admissibility}`, lines 627–784): cycle-space factorization (661–680),
Assumption 2 (`\label{ass:generic_independence}`), sparsity graphs (711–721), Theorem 2
(`\label{thm:matching_certificate}`), and Remark 6 (775–779).

## Source notes

* Assumption 2 (`\label{ass:generic_independence}`, line 682) states that nonzero entries of
  `A_\mathcal{T}(x) = (B_\mathcal{T}^\top \otimes I_d) Dh(x) G(x)` can vary independently with
  `x`. Whenever two distinct tree edges `e₁ ≠ e₂` share a vertex `v`, the entries at `(e₁, k)` and
  `(e₂, k)` in column `(v, \ell)` satisfy `(A_\mathcal{T}(x))_{(e₁, k), (v, \ell)}^2 =
  (A_\mathcal{T}(x))_{(e₂, k), (v, \ell)}^2` identically in `x`
  (`treeLiftMatrix_entry_dependent_of_shared_vertex`). Requiring generic independence at the
  agent-block level `Dh_i(x_i) G_i(x_i)` together with a coordinatewise vertex-injective matching
  (`IsCoordinateVertexInjectiveMatching`) restores the certificate
  (`matching_certificate_of_agent_block_independence`).
-/

@[expose] public section

namespace Papers.arxiv_2603_17129

open scoped BigOperators Kronecker Matrix

/-! ### 1. Spanning Tree Restriction and Cycle-Space Incidence Factorization -/

section SpanningTreeIncidence

/-- Edge labels of `orient` whose endpoints are adjacent in a spanning tree `T` of `G`. -/
abbrev TreeEdge {V E : Type*} {G : SimpleGraph V}
    (orient : GraphOrientation G E) (T : SimpleGraph V) :=
  {e : E // T.Adj (orient.src e) (orient.tgt e)}

/-- Restrict an orientation of `G` to the edges of a spanning tree `T` of `G`. -/
def GraphOrientation.restrictSpanningTree {V E : Type*} {G : SimpleGraph V}
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G) :
    GraphOrientation T (TreeEdge orient T) where
  src e := orient.src e.1
  tgt e := orient.tgt e.1
  adj e := e.2
  bij := by
    refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · dsimp only at h
      have hsval : s(orient.src e₁.1, orient.tgt e₁.1) = s(orient.src e₂.1, orient.tgt e₂.1) :=
        congrArg Subtype.val h
      exact Subtype.ext (orient.bij.1 (Subtype.ext hsval))
    · obtain ⟨e, he⟩ := orient.bij.2 ⟨s, SimpleGraph.edgeSet_mono hTG hs⟩
      have heval : s(orient.src e, orient.tgt e) = s := congrArg Subtype.val he
      exact ⟨⟨e, T.mem_edgeSet.mp (heval.symm ▸ hs)⟩, Subtype.ext heval⟩

@[simp] theorem GraphOrientation.restrictSpanningTree_src {V E : Type*} {G : SimpleGraph V}
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G) (e : TreeEdge orient T) :
    (orient.restrictSpanningTree T hTG).src e = orient.src e.1 := rfl

@[simp] theorem GraphOrientation.restrictSpanningTree_tgt {V E : Type*} {G : SimpleGraph V}
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G) (e : TreeEdge orient T) :
    (orient.restrictSpanningTree T hTG).tgt e = orient.tgt e.1 := rfl

/-- Any spanning tree on a finite vertex set `V` has `|V| - 1` oriented tree edges. -/
theorem card_treeEdge {V E : Type*} [Fintype V] {G : SimpleGraph V}
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hT : G.IsSpanningTree T.edgeSet)
    [Fintype (TreeEdge orient T)] :
    Fintype.card (TreeEdge orient T) = Fintype.card V - 1 := by
  classical
  obtain ⟨hTG, hT_tree⟩ := SimpleGraph.isSpanningTree_edgeSet_iff.mp hT
  have htree := hT_tree.card_edgeFinset
  have heq : Fintype.card (TreeEdge orient T) = T.edgeFinset.card := by
    rw [Fintype.card_congr (orient.restrictSpanningTree T hTG).edgeEquiv]
    exact (Set.toFinset_card T.edgeSet).symm
  omega

/-- Number of stacked tree-edge disagreement coordinates is `(Fintype.card V - 1) * d`. -/
theorem card_edgeOutCoord_treeEdge {V E : Type*} [Fintype V] {G : SimpleGraph V}
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hT : G.IsSpanningTree T.edgeSet)
    [Fintype (TreeEdge orient T)] (d : ℕ) :
    Fintype.card (EdgeOutCoord (TreeEdge orient T) d) = (Fintype.card V - 1) * d := by
  rw [Fintype.card_prod, card_treeEdge orient T hT, Fintype.card_fin]

private noncomputable def walkTreeCoeff {V E : Type*} {G : SimpleGraph V}
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G) :
    ∀ {u v : V}, T.Walk u v → TreeEdge orient T → ℝ
  | _, _, .nil, _ => 0
  | _, _, .cons (u := a) (v := b) _ w', te => by
      classical
      exact (if (orient.restrictSpanningTree T hTG).src te = a ∧
                (orient.restrictSpanningTree T hTG).tgt te = b then 1
             else if (orient.restrictSpanningTree T hTG).src te = b ∧
                     (orient.restrictSpanningTree T hTG).tgt te = a then -1
             else 0) + walkTreeCoeff orient T hTG w' te

private theorem sum_walkTreeCoeff_mul_transpose_incidenceMatrix {V E : Type*} [Fintype V]
    {G : SimpleGraph V} (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    [Fintype (TreeEdge orient T)] (f : V → ℝ) :
    ∀ {u v : V} (w : T.Walk u v),
      ∑ te : TreeEdge orient T,
        walkTreeCoeff orient T hTG w te *
          ((orient.restrictSpanningTree T hTG).incidenceMatrixᵀ *ᵥ f) te = f v - f u
  | u, _, .nil => by simp [walkTreeCoeff]
  | _, _, .cons (u := a) (v := b) (w := c) hadj w' => by
      classical
      let orientT := orient.restrictSpanningTree T hTG
      have hstep : ∑ te : TreeEdge orient T,
            (if orientT.src te = a ∧ orientT.tgt te = b then (1 : ℝ)
             else if orientT.src te = b ∧ orientT.tgt te = a then -1 else 0) *
              (orientT.incidenceMatrixᵀ *ᵥ f) te = f b - f a := by
        obtain ⟨te₀, hdir⟩ := orientT.exists_edge_of_adj hadj
        rw [Finset.sum_eq_single te₀]
        · rcases hdir with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
          · simp [hsrc, htgt]
          · simp [hsrc, htgt, hadj.ne, hadj.ne']
        · intro te _ hne
          have hnot : ¬ ((orientT.src te = a ∧ orientT.tgt te = b) ∨
              (orientT.src te = b ∧ orientT.tgt te = a)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            · apply hne; apply orientT.bij.1; apply Subtype.ext; dsimp only
              rcases hdir with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
                (rw [Sym2.eq_iff]; simp only [h1, h2, h1', h2']; tauto)
          simp only [not_or] at hnot; simp [hnot.1, hnot.2]
        · intro hmem; exact absurd (Finset.mem_univ te₀) hmem
      have ih := sum_walkTreeCoeff_mul_transpose_incidenceMatrix orient T hTG f w'
      simp only [walkTreeCoeff, add_mul, Finset.sum_add_distrib]; rw [hstep, ih]; ring

/-- Cycle-space incidence factorization: for any spanning tree `T` of `G`, every edge of `G` is a
signed combination of edges of `T`, so `B^\top = C B_\mathcal{T}^\top` (lines 661–680). -/
theorem GraphOrientation.exists_incidenceMatrix_transpose_eq_mul {V E : Type*} [Finite V]
    {G : SimpleGraph V} (orient : GraphOrientation G E) (T : SimpleGraph V)
    (hT : G.IsSpanningTree T.edgeSet) [Fintype (TreeEdge orient T)] :
    ∃ C : Matrix E (TreeEdge orient T) ℝ,
      orient.incidenceMatrixᵀ =
        C * (orient.restrictSpanningTree T
          (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1).incidenceMatrixᵀ := by
  classical
  obtain ⟨hTG, hT_tree⟩ := SimpleGraph.isSpanningTree_edgeSet_iff.mp hT
  let _ := Fintype.ofFinite V
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  let _ := Fintype.ofFinite E
  let C : Matrix E (TreeEdge orient T) ℝ := Matrix.of fun e te ↦
    walkTreeCoeff orient T hTG (hT_tree.connected (orient.src e) (orient.tgt e)).some te
  refine ⟨C, ?_⟩
  ext e v
  have hwalk := sum_walkTreeCoeff_mul_transpose_incidenceMatrix orient T hTG (Pi.single v (1 : ℝ))
    (hT_tree.connected (orient.src e) (orient.tgt e)).some
  have hcol : ∀ te : TreeEdge orient T,
      (orient.restrictSpanningTree T hTG).incidenceMatrixᵀ te v =
        ((orient.restrictSpanningTree T hTG).incidenceMatrixᵀ *ᵥ
          Pi.single v (1 : ℝ)) te := fun te ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [huv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  rw [Matrix.mul_apply]; simp_rw [hcol]; simp only [C, Matrix.of_apply]
  rw [hwalk, Matrix.transpose_apply]
  by_cases hvs : v = orient.src e
  · subst hvs; simp [orient.src_ne_tgt e]
  · by_cases hvt : v = orient.tgt e
    · subst hvt; simp [orient.tgt_ne_src e]
    · simp [hvs, hvt]

/-- Disagreement-operator factorization `B^\top \otimes I_d = (C \otimes I_d) (B_\mathcal{T}^\top
\otimes I_d)` along a spanning tree `T`. -/
theorem GraphOrientation.exists_edgeDisagreementMat_eq_mul {V E : Type*} [Finite V]
    {G : SimpleGraph V} (orient : GraphOrientation G E) (T : SimpleGraph V)
    (hT : G.IsSpanningTree T.edgeSet) [Fintype (TreeEdge orient T)] (d : ℕ) :
    ∃ C : Matrix E (TreeEdge orient T) ℝ,
      orient.edgeDisagreementMat d =
        (C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *
          (orient.restrictSpanningTree T
            (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1).edgeDisagreementMat d := by
  obtain ⟨C, hC⟩ := orient.exists_incidenceMatrix_transpose_eq_mul T hT
  exact ⟨C, by rw [GraphOrientation.edgeDisagreementMat_def,
    GraphOrientation.edgeDisagreementMat_def,
    hC, ← Matrix.mul_kronecker_mul, Matrix.mul_one]⟩

end SpanningTreeIncidence

/-! ### 2. Tree-Restricted Disagreement Map, Jacobian, Lift Matrix, and Rank Chain -/

namespace ControlAffineNetwork

section TreeOperators

variable {V E : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}

/-- Tree-edge disagreement map `F_\mathcal{T}(x) := (B_\mathcal{T}^\top \otimes I_d) h(x)`
(line 673). -/
noncomputable def treeEdgeMap (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    EuclideanSpace ℝ (EdgeOutCoord (TreeEdge orient T) d) :=
  net.edgeMap (orient.restrictSpanningTree T hTG) x

theorem treeEdgeMap_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.treeEdgeMap orient T hTG x = net.edgeMap (orient.restrictSpanningTree T hTG) x := rfl

@[simp] theorem treeEdgeMap_apply (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    (x : EuclideanSpace ℝ (StateCoord n)) (ek : EdgeOutCoord (TreeEdge orient T) d) :
    net.treeEdgeMap orient T hTG x ek =
      net.outputMap (orient.tgt ek.1.1) (agentState x (orient.tgt ek.1.1)) ek.2 -
        net.outputMap (orient.src ek.1.1) (agentState x (orient.src ek.1.1)) ek.2 := by
  simp [treeEdgeMap_def]

/-- Tree-edge Jacobian `J_\mathcal{T}(x) := DF_\mathcal{T}(x)` (line 676). -/
noncomputable def treeEdgeJacobian (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    Matrix (EdgeOutCoord (TreeEdge orient T) d) (StateCoord n) ℝ :=
  net.edgeJacobian (orient.restrictSpanningTree T hTG) x

theorem treeEdgeJacobian_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.treeEdgeJacobian orient T hTG x =
      net.edgeJacobian (orient.restrictSpanningTree T hTG) x := rfl

/-- Tree-restricted lift matrix `A_\mathcal{T}(x) := J_\mathcal{T}(x) G(x)` (line 679). -/
noncomputable def treeLiftMatrix (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    Matrix (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p) ℝ :=
  net.liftMatrix (orient.restrictSpanningTree T hTG) x

theorem treeLiftMatrix_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.treeLiftMatrix orient T hTG x =
      net.liftMatrix (orient.restrictSpanningTree T hTG) x := rfl

/-- Vertical stacking of agent-wise `d × p_i` input-output blocks
`\mathrm{blkdiag}(M_1, \dots, M_N)`. -/
noncomputable def stackedAgentBlockMat {V : Type*} {p : V → ℕ} {d : ℕ}
    (M : ∀ i : V, Matrix (Fin d) (Fin (p i)) ℝ) :
    Matrix (NodeOutCoord V d) (InputCoord p) ℝ :=
  Matrix.of fun ik jl ↦ by
    classical exact if h : jl.1 = ik.1 then M ik.1 ik.2 (h ▸ jl.2) else 0

theorem stackedAgentBlockMat_def {V : Type*} {p : V → ℕ} {d : ℕ}
    (M : ∀ i : V, Matrix (Fin d) (Fin (p i)) ℝ) :
    stackedAgentBlockMat M = Matrix.of fun ik jl ↦ by
      classical exact if h : jl.1 = ik.1 then M ik.1 ik.2 (h ▸ jl.2) else 0 := rfl

@[simp] theorem stackedAgentBlockMat_apply_same {V : Type*} {p : V → ℕ} {d : ℕ}
    (M : ∀ i : V, Matrix (Fin d) (Fin (p i)) ℝ) (i : V) (k : Fin d) (l : Fin (p i)) :
    stackedAgentBlockMat M (i, k) ⟨i, l⟩ = M i k l := by
  simp [stackedAgentBlockMat]

@[simp] theorem stackedAgentBlockMat_apply_of_ne {V : Type*} {p : V → ℕ} {d : ℕ}
    (M : ∀ i : V, Matrix (Fin d) (Fin (p i)) ℝ) {i j : V} (hij : i ≠ j)
    (k : Fin d) (l : Fin (p j)) :
    stackedAgentBlockMat M (i, k) ⟨j, l⟩ = 0 := by
  simp [stackedAgentBlockMat, hij.symm]

/-- Agent-wise input-output sensitivity block `Dh_i(x_i) G_i(x_i) ∈ ℝ^{d × p_i}`. -/
noncomputable def agentBlockMatrix {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (x : EuclideanSpace ℝ (StateCoord n)) (i : V) :
    Matrix (Fin d) (Fin (p i)) ℝ :=
  net.agentOutputJacobian i (agentState x i) * net.inputMat i (agentState x i)

theorem agentBlockMatrix_def {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (x : EuclideanSpace ℝ (StateCoord n)) (i : V) :
    net.agentBlockMatrix x i =
      net.agentOutputJacobian i (agentState x i) * net.inputMat i (agentState x i) := rfl

theorem stackedOutputJacobian_mul_stackedInputMat (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.stackedOutputJacobian x * net.stackedInputMat x =
      stackedAgentBlockMat (net.agentBlockMatrix x) := by
  classical
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hij : j = i
  · subst hij
    rw [stackedAgentBlockMat_apply_same, agentBlockMatrix_def, Matrix.mul_apply,
      Finset.sum_eq_single j]
    · exact Finset.sum_congr rfl fun r _ ↦ by simp
    · intro v _ hvj
      exact Finset.sum_eq_zero fun r _ ↦ by simp [stackedOutputJacobian_apply_of_ne net x hvj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [stackedAgentBlockMat_apply_of_ne _ (Ne.symm hij)]
    refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hvi : v = i
    · subst hvi; simp [stackedInputMat_apply_of_ne net x (Ne.symm hij)]
    · simp [stackedOutputJacobian_apply_of_ne net x (Ne.symm hvi)]

/-- Factorization `A_\mathcal{T}(x) = (B_\mathcal{T}^\top \otimes I_d) \mathrm{blkdiag}(Dh_i(x_i)
G_i(x_i))` when local outputs are differentiable at `x`. -/
theorem treeLiftMatrix_eq_mul_stackedAgentBlockMat (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    {x : EuclideanSpace ℝ (StateCoord n)} (hdiff : net.DifferentiableOutputAt x) :
    net.treeLiftMatrix orient T hTG x =
      (orient.restrictSpanningTree T hTG).edgeDisagreementMat d *
        stackedAgentBlockMat (net.agentBlockMatrix x) := by
  rw [treeLiftMatrix_def, liftMatrix_def, net.edgeJacobian_eq_mul _ hdiff,
    Matrix.mul_assoc, net.stackedOutputJacobian_mul_stackedInputMat x]

/-- Entrywise expansion `(A_\mathcal{T}(x))_{(e, k), (i, \ell)} = (B_\mathcal{T})_{i, e}
(Dh_i(x_i) G_i(x_i))_{k, \ell}` when local outputs are differentiable at `x`. -/
theorem treeLiftMatrix_apply_of_differentiableOutputAt (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    {x : EuclideanSpace ℝ (StateCoord n)} (hdiff : net.DifferentiableOutputAt x)
    (ek : EdgeOutCoord (TreeEdge orient T) d) (il : InputCoord p) :
    net.treeLiftMatrix orient T hTG x ek il =
      (orient.restrictSpanningTree T hTG).incidenceMatrix il.1 ek.1 *
        net.agentBlockMatrix x il.1 ek.2 il.2 := by
  classical
  rw [net.treeLiftMatrix_eq_mul_stackedAgentBlockMat orient T hTG hdiff, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_eq_single il.1]
  · rw [Finset.sum_eq_single ek.2]
    · rw [GraphOrientation.edgeDisagreementMat_apply, Matrix.one_apply_eq, mul_one,
        stackedAgentBlockMat_apply_same]
    · intro m _ hmek; simp [GraphOrientation.edgeDisagreementMat_apply, hmek.symm]
    · intro hk; exact absurd (Finset.mem_univ ek.2) hk
  · intro v _ hvil
    exact Finset.sum_eq_zero fun m _ ↦ by simp [stackedAgentBlockMat_apply_of_ne _ hvil]
  · intro hi; exact absurd (Finset.mem_univ il.1) hi

/-- When `net.DifferentiableOutputAt x`, `J_\mathcal{T}(x)` is a row submatrix of `J(x)`. -/
theorem treeEdgeJacobian_eq_submatrix (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    {x : EuclideanSpace ℝ (StateCoord n)} (hdiff : net.DifferentiableOutputAt x) :
    net.treeEdgeJacobian orient T hTG x =
      (net.edgeJacobian orient x).submatrix (fun ek ↦ (ek.1.1, ek.2)) id := by
  ext ek jr
  rw [treeEdgeJacobian_def, net.edgeJacobian_eq_mul _ hdiff, net.edgeJacobian_eq_mul orient hdiff,
    Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ik _ ↦ ?_
  simp only [GraphOrientation.edgeDisagreementMat_apply, GraphOrientation.incidenceMatrix_def,
    Matrix.of_apply, GraphOrientation.restrictSpanningTree_src,
    GraphOrientation.restrictSpanningTree_tgt, id_eq]; rfl

/-- When `net.DifferentiableOutputAt x`, `A_\mathcal{T}(x)` is a row submatrix of `A(x)`. -/
theorem treeLiftMatrix_eq_submatrix (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    {x : EuclideanSpace ℝ (StateCoord n)} (hdiff : net.DifferentiableOutputAt x) :
    net.treeLiftMatrix orient T hTG x =
      (net.liftMatrix orient x).submatrix (fun ek ↦ (ek.1.1, ek.2)) id := by
  ext ek jl
  rw [treeLiftMatrix_def, liftMatrix_def, ← treeEdgeJacobian_def,
    net.treeEdgeJacobian_eq_submatrix orient T hTG hdiff, Matrix.submatrix_apply, liftMatrix_def,
    Matrix.mul_apply, Matrix.mul_apply]; rfl

/-- Rank equality `\mathrm{rk}(J_\mathcal{T}(x)) = \mathrm{rk}(J(x))` for any spanning tree `T`
(line 679). -/
theorem rank_treeEdgeJacobian_eq_rank_edgeJacobian (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hT : G.IsSpanningTree T.edgeSet)
    {x : EuclideanSpace ℝ (StateCoord n)} (hdiff : net.DifferentiableOutputAt x) :
    (net.treeEdgeJacobian orient T (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 x).rank =
      (net.edgeJacobian orient x).rank := by
  have hTG := (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  let _ := Fintype.ofFinite E; let _ := Fintype.ofFinite (TreeEdge orient T)
  refine le_antisymm ?_ ?_
  · rw [net.treeEdgeJacobian_eq_submatrix orient T hTG hdiff]; exact Matrix.rank_submatrix_le _ _ _
  · obtain ⟨C, hC⟩ := orient.exists_edgeDisagreementMat_eq_mul T hT d
    have hJ : net.edgeJacobian orient x =
        (C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) * net.treeEdgeJacobian orient T hTG x := by
      rw [net.edgeJacobian_eq_mul orient hdiff, hC, Matrix.mul_assoc,
        ← net.edgeJacobian_eq_mul (orient.restrictSpanningTree T hTG) hdiff,
        ← treeEdgeJacobian_def]
    rw [hJ]; exact Matrix.rank_mul_le_right _ _

/-- Rank inequality `\mathrm{rk}(A_\mathcal{T}(x)) \le \mathrm{rk}(A(x))` (line 763). -/
theorem rank_treeLiftMatrix_le_rank_liftMatrix (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    {x : EuclideanSpace ℝ (StateCoord n)} (hdiff : net.DifferentiableOutputAt x) :
    (net.treeLiftMatrix orient T hTG x).rank ≤ (net.liftMatrix orient x).rank := by
  rw [net.treeLiftMatrix_eq_submatrix orient T hTG hdiff]; exact Matrix.rank_submatrix_le _ _ _

/-- Rank inequality `\mathrm{rk}(A(x)) \le \mathrm{rk}(J(x))` (line 763). -/
theorem rank_liftMatrix_le_rank_edgeJacobian (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    (net.liftMatrix orient x).rank ≤ (net.edgeJacobian orient x).rank := Matrix.rank_mul_le_left _ _

/-- Cycle-space rank upper bound `\mathrm{rk}(J(x)) \le (N - 1) d` on any graph admitting a
spanning tree `T` (lines 664–665 & 763–764). -/
theorem rank_edgeJacobian_le_of_spanningTree (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hT : G.IsSpanningTree T.edgeSet)
    {x : EuclideanSpace ℝ (StateCoord n)} (hdiff : net.DifferentiableOutputAt x) :
    (net.edgeJacobian orient x).rank ≤ (Fintype.card V - 1) * d := by
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  let _ := Fintype.ofFinite (TreeEdge orient T)
  rw [← net.rank_treeEdgeJacobian_eq_rank_edgeJacobian orient T hT hdiff]
  exact (Matrix.rank_le_card_height _).trans_eq (card_edgeOutCoord_treeEdge orient T hT d)

end TreeOperators

end ControlAffineNetwork

/-! ### 3. Bipartite Sparsity Graphs, Matchings, Hall's Theorem, and Structured Rank -/

section BipartiteMatchingAndRank

/-- Neighbor set `\Gamma(I) \subseteq \mathcal{R}` of a subset `I \subseteq \mathcal{L}` in `H`. -/
noncomputable def neighborFinset {L R : Type*} [Fintype R]
    (H : BipartiteGraph L R) (I : Finset L) : Finset R := by
  classical exact Finset.univ.filter fun j : R ↦ ∃ i ∈ I, j ∈ H.topNeighborSet i

@[simp] theorem mem_neighborFinset {L R : Type*} [Fintype R]
    (H : BipartiteGraph L R) (I : Finset L) (j : R) :
    j ∈ neighborFinset H I ↔ ∃ i ∈ I, H.Adj i j := by
  classical simp [neighborFinset]

/-- A finite matching in a bipartite graph `H`: a finite set of edges in `H` satisfying
`H.IsMatching` (lines 723–726). -/
abbrev BipartiteMatching {L R : Type*} (H : BipartiteGraph L R) :=
  { M : Finset (L × R) // H.IsMatching (M : Set (L × R)) }

/-- Empty matching in any bipartite graph `H`. -/
def BipartiteMatching.empty {L R : Type*} (H : BipartiteGraph L R) : BipartiteMatching H :=
  ⟨∅, by simp⟩

instance {L R : Type*} (H : BipartiteGraph L R) : Nonempty (BipartiteMatching H) :=
  ⟨BipartiteMatching.empty H⟩

noncomputable instance {L R : Type*} [Fintype L] [Fintype R] (H : BipartiteGraph L R) :
    Fintype (BipartiteMatching H) :=
  @Fintype.ofFinite _ (Finite.of_injective Subtype.val Subtype.val_injective)

/-- Maximum matching cardinality `\nu(\mathcal{H})` of a finite bipartite graph `H` (line 725). -/
noncomputable def maxMatchingCard {L R : Type*} [Fintype L] [Fintype R]
    (H : BipartiteGraph L R) : ℕ :=
  Finset.univ.sup fun M : BipartiteMatching H ↦ M.1.card

theorem BipartiteMatching.card_le_maxMatchingCard {L R : Type*} [Fintype L] [Fintype R]
    {H : BipartiteGraph L R} (M : BipartiteMatching H) : M.1.card ≤ maxMatchingCard H :=
  Finset.le_sup (f := fun M : BipartiteMatching H ↦ M.1.card) (Finset.mem_univ M)

theorem exists_bipartiteMatching_card_eq_maxMatchingCard {L R : Type*} [Fintype L] [Fintype R]
    (H : BipartiteGraph L R) : ∃ M : BipartiteMatching H, M.1.card = maxMatchingCard H := by
  obtain ⟨M, _, hM⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun M : BipartiteMatching H ↦ M.1.card
  exact ⟨M, hM.symm⟩

private theorem bipartiteMatching_fst_injOn {L R : Type*} {H : BipartiteGraph L R}
    (M : BipartiteMatching H) : Set.InjOn Prod.fst (M.1 : Set (L × R)) := by
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h; dsimp only at h; subst h
  exact congrArg (a₁, ·) (M.2.eq_of_left hp₁ hp₂)

theorem BipartiteMatching.card_le_card_left {L R : Type*} [Fintype L]
    {H : BipartiteGraph L R} (M : BipartiteMatching H) : M.1.card ≤ Fintype.card L := by
  classical
  exact (Finset.card_image_of_injOn (bipartiteMatching_fst_injOn M)).symm.trans_le
    ((Finset.card_le_univ _).trans_eq Finset.card_univ)

theorem maxMatchingCard_le_card_left {L R : Type*} [Fintype L] [Fintype R]
    (H : BipartiteGraph L R) : maxMatchingCard H ≤ Fintype.card L := by
  obtain ⟨M, hM⟩ := exists_bipartiteMatching_card_eq_maxMatchingCard H
  rw [← hM]; exact M.card_le_card_left

/-- A left-saturating matching of cardinality `|L|` exists if and only if there is an injective
assignment `σ : L ↪ R` supported on `H`. -/
theorem maxMatchingCard_eq_card_left_iff_exists_embedding {L R : Type*} [Fintype L] [Fintype R]
    (H : BipartiteGraph L R) :
    maxMatchingCard H = Fintype.card L ↔ ∃ σ : L ↪ R, ∀ i : L, H.Adj i (σ i) := by
  classical
  refine ⟨fun hmax ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · obtain ⟨M, hM⟩ := exists_bipartiteMatching_card_eq_maxMatchingCard H
    have hcard : (M.1.image Prod.fst).card = Fintype.card L := by
      rw [Finset.card_image_of_injOn (bipartiteMatching_fst_injOn M), hM, hmax]
    have huniv : M.1.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _ hcard
    have hcov : BipartiteGraph.CoversTop (M.1 : Set (L × R)) Set.univ := fun i _ ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (huniv ▸ Finset.mem_univ i); exact ⟨p.2, hp⟩
    obtain ⟨φ, hφ_inj, hφ_adj⟩ :=
      (BipartiteGraph.exists_isMatching_coversTop_univ_iff H).mp ⟨M.1, M.2, hcov⟩
    exact ⟨⟨φ, hφ_inj⟩, hφ_adj⟩
  · obtain ⟨Mset, hMset, hcov⟩ :=
      (BipartiteGraph.exists_isMatching_coversTop_univ_iff H).mpr ⟨σ, σ.injective, hσ⟩
    let M : BipartiteMatching H := ⟨Mset.toFinset, by simpa using hMset⟩
    have huniv : M.1.image Prod.fst = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ by
      obtain ⟨j, hj⟩ := hcov i trivial
      exact Finset.mem_image.mpr ⟨(i, j), by simpa [M] using hj, rfl⟩
    refine le_antisymm (maxMatchingCard_le_card_left H) ?_
    exact ((Finset.card_univ (α := L)).symm.trans (congrArg Finset.card huniv.symm)).trans_le
      (Finset.card_image_le.trans M.card_le_maxMatchingCard)

/-- **Hall's Marriage Theorem** for bipartite sparsity graphs. -/
theorem maxMatchingCard_eq_card_left_iff_hall {L R : Type*} [Fintype L] [Fintype R]
    (H : BipartiteGraph L R) :
    maxMatchingCard H = Fintype.card L ↔
      ∀ I : Finset L, I.card ≤ (neighborFinset H I).card := by
  classical
  rw [maxMatchingCard_eq_card_left_iff_exists_embedding]
  let t : L → Finset R := fun i ↦ neighborFinset H {i}
  have hbi : ∀ I : Finset L, I.biUnion t = neighborFinset H I := fun I ↦ by ext j; simp [t]
  refine ⟨fun ⟨σ, hσ⟩ I ↦ ?_, fun hhall ↦ ?_⟩
  · have hsub : I.image σ ⊆ neighborFinset H I := fun j hj ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (mem_neighborFinset H I (σ i)).mpr ⟨i, hi, hσ i⟩
    exact (Finset.card_image_of_injective I σ.injective).symm.trans_le (Finset.card_le_card hsub)
  · obtain ⟨f, hinj, hf⟩ := HallMarriageTheorem.hall_hard_inductive
      (fun I : Finset L ↦ by rw [hbi]; exact hhall I)
    exact ⟨⟨f, hinj⟩, fun i ↦ by simpa [t] using hf i⟩

private theorem det_ne_zero_of_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hinj : ∀ c : ι → ℝ, M *ᵥ c = 0 → c = 0) : M.det ≠ 0 := by
  intro hdet
  have hker : LinearMap.ker M.mulVecLin = ⊥ :=
    eq_bot_iff.mpr fun c hc ↦ (Submodule.mem_bot ℝ).mpr (hinj c hc)
  have hlinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp hker
  let e := LinearEquiv.ofBijective M.mulVecLin ⟨hlinj, LinearMap.injective_iff_surjective.mp hlinj⟩
  let B' : Matrix ι ι ℝ := Matrix.of fun i j ↦ e.symm (Pi.single j (1 : ℝ)) i
  have hmul : M * B' = 1 := by
    ext i j
    have hrhs : (1 : Matrix ι ι ℝ) i j = (Pi.single j (1 : ℝ) : ι → ℝ) i := by
      simp [Matrix.one_apply, Pi.single_apply]
    rw [show (M * B') i j = (M.mulVecLin (e.symm (Pi.single j (1 : ℝ)))) i from rfl, hrhs]
    exact congr_fun (e.apply_symm_apply (Pi.single j (1 : ℝ))) i
  have h1 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

private theorem exists_submatrix_det_ne_zero_of_rank_eq {L R : Type*} [Finite L] [Fintype R]
    (M : Matrix L R ℝ) :
    ∃ (rows : Fin M.rank → L) (cols : Fin M.rank → R), (M.submatrix rows cols).det ≠ 0 := by
  let _ := Fintype.ofFinite L
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℝ M.col
  have hfin : Finite κ := Finite.of_injective a ha_inj; let _ := Fintype.ofFinite κ
  have hcard : M.rank ≤ Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_cols, ← ha_span, finrank_span_eq_card ha_li]
  let e : Fin M.rank ↪ κ := (Fin.castLEEmb hcard).trans (Fintype.equivFin κ).symm.toEmbedding
  let cols : Fin M.rank → R := a ∘ e
  let N : Matrix L (Fin M.rank) ℝ := M.submatrix id cols
  have hN_rank : M.rank ≤ Nᵀ.rank := by
    have hrow_li : LinearIndependent ℝ Nᵀ.row := ha_li.comp e e.injective
    simp [hrow_li.rank_matrix]
  obtain ⟨κ', b, hb_inj, hb_span, hb_li⟩ := exists_linearIndependent' ℝ Nᵀ.col
  have hfin' : Finite κ' := Finite.of_injective b hb_inj; let _ := Fintype.ofFinite κ'
  have hcard' : Nᵀ.rank ≤ Fintype.card κ' := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hb_span, finrank_span_eq_card hb_li]
  let e' : Fin M.rank ↪ κ' :=
    (Fin.castLEEmb (hN_rank.trans hcard')).trans (Fintype.equivFin κ').symm.toEmbedding
  let rows : Fin M.rank → L := b ∘ e'
  have hrow_li2 : LinearIndependent ℝ (M.submatrix rows cols).row := hb_li.comp e' e'.injective
  have hdetT : ((M.submatrix rows cols)ᵀ).det ≠ 0 :=
    det_ne_zero_of_mulVec_injective _ fun c hc ↦ funext fun i ↦
      Fintype.linearIndependent_iff.mp hrow_li2 c
        (funext fun j ↦ by simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hc j) i
  exact ⟨rows, cols, by rwa [Matrix.det_transpose] at hdetT⟩

/-- **Edmonds–Whiteley structured rank upper bound**: any real matrix supported on `H` has rank at
most `maxMatchingCard H`. -/
theorem rank_le_maxMatchingCard_of_supported {L R : Type*} [Fintype L] [Fintype R]
    (H : BipartiteGraph L R) (M : Matrix L R ℝ)
    (hsupp : ∀ i j, ¬ H.Adj i j → M i j = 0) :
    M.rank ≤ maxMatchingCard H := by
  classical
  obtain ⟨rows, cols, hdet⟩ := exists_submatrix_det_ne_zero_of_rank_eq M
  have hrows_inj : Function.Injective rows := fun a b hab ↦ by
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (funext fun j ↦ congrArg (fun r ↦ M r (cols j)) hab))
  have hcols_inj : Function.Injective cols := fun a b hab ↦ by
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun i ↦ congrArg (fun c ↦ M (rows i) c) hab)
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hprod : ∏ k : Fin M.rank, M (rows (σ k)) (cols k) ≠ 0 := fun hz ↦ by simp [hz] at hterm
  have hadj_all : ∀ k : Fin M.rank, H.Adj (rows (σ k)) (cols k) := fun k ↦ by
    by_contra hnot; exact hprod (Finset.prod_eq_zero (Finset.mem_univ k) (hsupp _ _ hnot))
  let f : Fin M.rank → L × R := fun k ↦ (rows (σ k), cols k)
  have hf_inj : Function.Injective f := fun a b h ↦ hcols_inj (Prod.mk.inj h).2
  have hmatch : H.IsMatching ((Finset.univ.image f : Finset (L × R)) : Set (L × R)) := by
    refine ⟨fun p hp ↦ ?_, fun s t₁ t₂ hp₁ hp₂ ↦ ?_, fun s₁ s₂ t hp₁ hp₂ ↦ ?_⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact (BipartiteGraph.mem_edgeSet_iff H _ _).mpr (hadj_all k)
    · obtain ⟨k₁, _, h₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨k₂, _, h₂⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
      have hk := σ.injective (hrows_inj ((Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm))
      subst hk; exact (Prod.mk.inj h₁).2.symm.trans (Prod.mk.inj h₂).2
    · obtain ⟨k₁, _, h₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨k₂, _, h₂⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
      have hk := hcols_inj ((Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm)
      subst hk; exact (Prod.mk.inj h₁).1.symm.trans (Prod.mk.inj h₂).1
  let mat : BipartiteMatching H := ⟨Finset.univ.image f, hmatch⟩
  exact ((Finset.card_fin M.rank).symm.trans
    (Finset.card_image_of_injective _ hf_inj).symm).trans_le mat.card_le_maxMatchingCard

/-- **Full-matching rank achievability**: if `σ : L ↪ R` is a left-saturating matching in `H`, the
selector matrix `1_{j = σ(i)}` is supported on `H` and has rank `Fintype.card L`. -/
theorem rank_selectorMatrix_eq_card_left {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]
    (H : BipartiteGraph L R) (σ : L ↪ R) (hσ : ∀ i : L, H.Adj i (σ i)) :
    (∀ i j, ¬ H.Adj i j → (Matrix.of fun i' j' ↦ if j' = σ i' then (1 : ℝ) else 0) i j = 0) ∧
      (Matrix.of fun i' j' ↦ if j' = σ i' then (1 : ℝ) else 0).rank = Fintype.card L := by
  classical
  let S : Matrix L R ℝ := Matrix.of fun i' j' ↦ if j' = σ i' then 1 else 0
  refine ⟨fun i j hnot ↦ ?_, le_antisymm (Matrix.rank_le_card_height S) ?_⟩
  · have hne : j ≠ σ i := fun h ↦ hnot (h ▸ hσ i)
    simp [hne]
  · have hsub : S.submatrix id σ = (1 : Matrix L L ℝ) := by
      ext i i'; simp [S, σ.injective.eq_iff, Matrix.one_apply, eq_comm]
    have hdet : (S.submatrix id σ).det ≠ 0 := by rw [hsub, Matrix.det_one]; exact one_ne_zero
    exact (Matrix.rank_of_det_ne_zero hdet).symm.trans_le (Matrix.rank_submatrix_le S id σ)

/-! ### 4. Agent-Block Tree Sparsity Graph and Coordinatewise Vertex-Injective Matchings -/

/-- Bipartite sparsity graph `\mathcal{H}_\mathcal{T}` on `(TreeEdge orient T × Fin d)` and
`InputCoord p` induced by agentwise sparsity patterns `S : ∀ i : V, Fin d → Fin (p i) → Prop`. -/
def treeSparsityGraph {V E : Type*} {G : SimpleGraph V} (orient : GraphOrientation G E)
    (T : SimpleGraph V) {p : V → ℕ} {d : ℕ}
    (S : ∀ i : V, Fin d → Fin (p i) → Prop) :
    BipartiteGraph (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p) :=
  BipartiteGraph.ofAdj fun ek il ↦
    (il.1 = orient.src ek.1.1 ∨ il.1 = orient.tgt ek.1.1) ∧ S il.1 ek.2 il.2

@[simp] theorem treeSparsityGraph_adj {V E : Type*} {G : SimpleGraph V}
    (orient : GraphOrientation G E) (T : SimpleGraph V) {p : V → ℕ} {d : ℕ}
    (S : ∀ i : V, Fin d → Fin (p i) → Prop)
    (ek : EdgeOutCoord (TreeEdge orient T) d) (il : InputCoord p) :
    (treeSparsityGraph orient T S).Adj ek il ↔
      (il.1 = orient.src ek.1.1 ∨ il.1 = orient.tgt ek.1.1) ∧ S il.1 ek.2 il.2 :=
  Iff.rfl

/-- A left-saturating matching `σ : EdgeOutCoord (TreeEdge orient T) d ↪ InputCoord p` in
`treeSparsityGraph orient T S` whose assigned agent vertices `te ↦ (σ (te, k)).1` are injective for
each output coordinate `k : Fin d`. -/
def IsCoordinateVertexInjectiveMatching {V E : Type*} {G : SimpleGraph V}
    (orient : GraphOrientation G E) (T : SimpleGraph V) {p : V → ℕ} {d : ℕ}
    (S : ∀ i : V, Fin d → Fin (p i) → Prop) : Prop :=
  ∃ σ : EdgeOutCoord (TreeEdge orient T) d ↪ InputCoord p,
    (∀ ek, (treeSparsityGraph orient T S).Adj ek (σ ek)) ∧
      (∀ k : Fin d, Function.Injective fun te : TreeEdge orient T ↦ (σ (te, k)).1)

/-- When each agent has at most one active input channel per output coordinate `k`, any full
matching of size `(N - 1) d` in `treeSparsityGraph` is automatically coordinatewise
vertex-injective. -/
theorem isCoordinateVertexInjectiveMatching_of_unique_channel {V E : Type*} [Fintype V]
    {G : SimpleGraph V} (orient : GraphOrientation G E) (T : SimpleGraph V)
    (hT : G.IsSpanningTree T.edgeSet) [Fintype (TreeEdge orient T)] {p : V → ℕ} {d : ℕ}
    (S : ∀ i : V, Fin d → Fin (p i) → Prop)
    (huniq : ∀ i k l₁ l₂, S i k l₁ → S i k l₂ → l₁ = l₂)
    (hmax : maxMatchingCard (treeSparsityGraph orient T S) = (Fintype.card V - 1) * d) :
    IsCoordinateVertexInjectiveMatching orient T S := by
  rw [← card_edgeOutCoord_treeEdge orient T hT d,
    maxMatchingCard_eq_card_left_iff_exists_embedding] at hmax
  obtain ⟨σ, hσ⟩ := hmax
  refine ⟨σ, hσ, fun k te₁ te₂ hv ↦ ?_⟩
  rcases h1p : σ (te₁, k) with ⟨i₁, l₁⟩
  rcases h2p : σ (te₂, k) with ⟨i₂, l₂⟩
  have hi : i₁ = i₂ := by simpa [h1p, h2p] using hv
  subst hi
  have h1 := ((treeSparsityGraph_adj orient T S _ _).mp (hσ (te₁, k))).2
  have h2 := ((treeSparsityGraph_adj orient T S _ _).mp (hσ (te₂, k))).2
  rw [h1p] at h1; rw [h2p] at h2
  have hl : l₁ = l₂ := huniq i₁ k l₁ l₂ h1 h2
  subst hl
  exact (Prod.mk.inj (σ.injective (h1p.trans h2p.symm))).1

private theorem tree_vertex_injective_endpoint_mulVec_eq_zero {V E : Type*} [Finite V]
    {G : SimpleGraph V} (orient : GraphOrientation G E) (T : SimpleGraph V)
    (hT : G.IsSpanningTree T.edgeSet) [Fintype (TreeEdge orient T)] (v : TreeEdge orient T → V)
    (hv_inj : Function.Injective v) (c : TreeEdge orient T → ℝ)
    (hc : ∀ te : TreeEdge orient T,
      ∑ te' : TreeEdge orient T,
        (orient.restrictSpanningTree T
          (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1).incidenceMatrix (v te') te * c te' =
        0) :
    ∀ te : TreeEdge orient T, c te = 0 := by
  classical
  obtain ⟨hTG, hT_tree⟩ := SimpleGraph.isSpanningTree_edgeSet_iff.mp hT
  let _ := Fintype.ofFinite V
  let w : V → ℝ := fun u ↦ ∑ te' : TreeEdge orient T with v te' = u, c te'
  have hw_edge : ∀ te : TreeEdge orient T,
      w ((orient.restrictSpanningTree T hTG).tgt te) =
        w ((orient.restrictSpanningTree T hTG).src te) := fun te ↦ by
    have hsum : ((orient.restrictSpanningTree T hTG).incidenceMatrixᵀ *ᵥ w) te = 0 := by
      have hbi : (∑ u : V, ∑ te' ∈ Finset.univ.filter (fun te' ↦ v te' = u),
            (orient.restrictSpanningTree T hTG).incidenceMatrix u te * c te') =
          ∑ te' : TreeEdge orient T,
            (orient.restrictSpanningTree T hTG).incidenceMatrix (v te') te * c te' := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (TreeEdge orient T)) v
          (fun te' ↦ (orient.restrictSpanningTree T hTG).incidenceMatrix (v te') te * c te')]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun te' hte' ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hte'; rw [hte']
      rw [Matrix.mulVec, dotProduct]
      calc ∑ u : V, (orient.restrictSpanningTree T hTG).incidenceMatrixᵀ te u * w u
          = ∑ u : V, ∑ te' ∈ Finset.univ.filter (fun te' ↦ v te' = u),
              (orient.restrictSpanningTree T hTG).incidenceMatrix u te * c te' :=
            Finset.sum_congr rfl fun u _ ↦ by simp [w, Finset.mul_sum]
        _ = ∑ te' : TreeEdge orient T,
              (orient.restrictSpanningTree T hTG).incidenceMatrix (v te') te * c te' := hbi
        _ = 0 := hc te
    rwa [GraphOrientation.transpose_incidenceMatrix_mulVec_apply, sub_eq_zero] at hsum
  have hw_const : ∀ u₁ u₂ : V, w u₁ = w u₂ :=
    (orient.restrictSpanningTree T hTG).eq_of_preconnected_of_forall_edge
      hT_tree.preconnected hw_edge
  have hlt : (Finset.univ.image v).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact ((Finset.card_image_le (s := Finset.univ)).trans_eq
      (by rw [Finset.card_univ, card_treeEdge orient T hT])).trans_lt
      (Nat.sub_lt (Fintype.card_pos_iff.mpr hT_tree.connected.nonempty) zero_lt_one)
  obtain ⟨r, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwr : w r = 0 := Finset.sum_eq_zero fun te' hte' ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hte'
    exact absurd (Finset.mem_image.mpr ⟨te', Finset.mem_univ te', hte'⟩) hr.2
  intro te
  have hc_eq : c te = w (v te) := by
    simp only [w]; rw [Finset.sum_eq_single te]
    · intro te' hmem hne; exact absurd (hv_inj (Finset.mem_filter.mp hmem).2) hne
    · intro hnot; simp at hnot
  exact hc_eq.trans ((hw_const (v te) r).trans hwr)

/-- **Agent-block tree-lift rank achievability**: given a coordinatewise vertex-injective matching
in `treeSparsityGraph orient T S`, there exist agent block matrices `M` supported on `S` such that
`(B_\mathcal{T}^\top \otimes I_d) \mathrm{blkdiag}(M)` has full rank `(Fintype.card V - 1) * d`. -/
theorem exists_agentBlock_supported_rank_eq {V E : Type*} [Fintype V] {G : SimpleGraph V}
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hT : G.IsSpanningTree T.edgeSet)
    [Fintype (TreeEdge orient T)] [DecidableEq (TreeEdge orient T)] {p : V → ℕ} {d : ℕ}
    (S : ∀ i : V, Fin d → Fin (p i) → Prop)
    (hmatch : IsCoordinateVertexInjectiveMatching orient T S) :
    ∃ (M : ∀ i : V, Matrix (Fin d) (Fin (p i)) ℝ)
      (σ : EdgeOutCoord (TreeEdge orient T) d ↪ InputCoord p),
      (∀ i k l, ¬ S i k l → M i k l = 0) ∧
        (((orient.restrictSpanningTree T
          (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1).edgeDisagreementMat d *
            ControlAffineNetwork.stackedAgentBlockMat M).submatrix id σ).det ≠ 0 ∧
        ((orient.restrictSpanningTree T
          (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1).edgeDisagreementMat d *
            ControlAffineNetwork.stackedAgentBlockMat M).rank = (Fintype.card V - 1) * d := by
  classical
  have hTG := (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1
  obtain ⟨σ, hσ_adj, hσ_vinj⟩ := hmatch
  let M : ∀ i : V, Matrix (Fin d) (Fin (p i)) ℝ := fun i ↦
    Matrix.of fun k l ↦ if ∃ te : TreeEdge orient T, σ (te, k) = ⟨i, l⟩ then 1 else 0
  have hsupp : ∀ i k l, ¬ S i k l → M i k l = 0 := fun i k l hnot ↦ by
    have hno : ¬ ∃ te : TreeEdge orient T, σ (te, k) = ⟨i, l⟩ := by
      rintro ⟨te, hte⟩
      have hadj := ((treeSparsityGraph_adj orient T S _ _).mp (hσ_adj (te, k))).2
      rw [hte] at hadj; exact hnot hadj
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hno
  let A := (orient.restrictSpanningTree T hTG).edgeDisagreementMat d *
    ControlAffineNetwork.stackedAgentBlockMat M
  have hA_sub : ∀ (te te' : TreeEdge orient T) (k k' : Fin d),
      (A.submatrix id σ) (te, k) (te', k') =
        if k = k' then (orient.restrictSpanningTree T hTG).incidenceMatrix (σ (te', k)).1 te
        else 0 := fun te te' k k' ↦ by
    rw [Matrix.submatrix_apply, id_eq]
    change (((orient.restrictSpanningTree T hTG).edgeDisagreementMat d) *
      ControlAffineNetwork.stackedAgentBlockMat M) (te, k) (σ (te', k')) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (σ (te', k')).1]
    · rw [Finset.sum_eq_single k]
      · simp only [GraphOrientation.edgeDisagreementMat_apply, Matrix.one_apply_eq, mul_one]
        have hblk : ControlAffineNetwork.stackedAgentBlockMat M
            ((σ (te', k')).1, k) (σ (te', k')) = M (σ (te', k')).1 k (σ (te', k')).2 := by
          rcases σ (te', k') with ⟨i', l'⟩
          exact ControlAffineNetwork.stackedAgentBlockMat_apply_same M i' k l'
        rw [hblk]; change _ * (if _ then _ else _) = _
        by_cases hkk' : k = k'
        · subst hkk'
          simp only [show ∃ te'' : TreeEdge orient T, σ (te'', k) = σ (te', k) from ⟨te', rfl⟩,
            ↓reduceIte, mul_one]
        · have hno : ¬ ∃ te'' : TreeEdge orient T, σ (te'', k) = σ (te', k') := fun ⟨_, h⟩ ↦
            hkk' (Prod.mk.inj (σ.injective h)).2
          simp only [hno, hkk', ↓reduceIte, mul_zero]
      · intro m _ hmk; simp [GraphOrientation.edgeDisagreementMat_apply, hmk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro v _ hv
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rcases hσ' : σ (te', k') with ⟨i', l'⟩
      have hv' : v ≠ i' := by simpa [hσ'] using hv
      rw [ControlAffineNetwork.stackedAgentBlockMat_apply_of_ne M hv' m l', mul_zero]
    · intro hv; exact absurd (Finset.mem_univ (σ (te', k')).1) hv
  have hker : ∀ c : EdgeOutCoord (TreeEdge orient T) d → ℝ,
      A.submatrix id σ *ᵥ c = 0 → c = 0 := fun c hc ↦ by
    funext ⟨te, k⟩
    refine tree_vertex_injective_endpoint_mulVec_eq_zero orient T hT
      (fun te' ↦ (σ (te', k)).1) (hσ_vinj k) (fun te' ↦ c (te', k)) (fun te₀ ↦ ?_) te
    have hrow : ∑ ek : EdgeOutCoord (TreeEdge orient T) d,
        (A.submatrix id σ) (te₀, k) ek * c ek = 0 := congr_fun hc (te₀, k)
    rw [Fintype.sum_prod_type] at hrow
    have hinner : ∀ te' : TreeEdge orient T,
        (∑ k' : Fin d, (A.submatrix id σ) (te₀, k) (te', k') * c (te', k')) =
          (orient.restrictSpanningTree T hTG).incidenceMatrix (σ (te', k)).1 te₀ *
            c (te', k) := fun te' ↦ by
      rw [Finset.sum_eq_single k]
      · simp only [hA_sub, ↓reduceIte]
      · intro k' _ hkk'; simp only [hA_sub, hkk'.symm, ↓reduceIte, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hinner] at hrow; exact hrow
  have hdet : (A.submatrix id σ).det ≠ 0 := det_ne_zero_of_mulVec_injective _ hker
  have hrank : A.rank = (Fintype.card V - 1) * d := le_antisymm
    ((Matrix.rank_le_card_height A).trans_eq (card_edgeOutCoord_treeEdge orient T hT d))
    ((card_edgeOutCoord_treeEdge orient T hT d).symm.trans_le
      ((Matrix.rank_of_det_ne_zero hdet).symm.trans_le (Matrix.rank_submatrix_le A id σ)))
  exact ⟨M, σ, hsupp, hdet, hrank⟩

end BipartiteMatchingAndRank

/-! ### 5. Matching Certificate and Shared-Vertex Entry Coupling -/

namespace ControlAffineNetwork

section MatchingCertificate

variable {V E : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}

/-- Entrywise generic independence on `Ω`: `A_\mathcal{T}(x)` is supported on the bipartite
sparsity pattern `H` and its image contains a nonempty open set in the subspace of matrices
supported on `H`. -/
def HasGenericEntryIndependence (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    (H : BipartiteGraph (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p))
    (Ω : Set (EuclideanSpace ℝ (StateCoord n))) : Prop :=
  (∀ x ∈ Ω, ∀ ek il, ¬ H.Adj ek il → net.treeLiftMatrix orient T hTG x ek il = 0) ∧
    ∃ U : Set (Matrix (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p) ℝ),
      IsOpen U ∧
        (U ∩ {M | ∀ ek il, ¬ H.Adj ek il → M ek il = 0}).Nonempty ∧
        U ∩ {M | ∀ ek il, ¬ H.Adj ek il → M ek il = 0} ⊆
          (net.treeLiftMatrix orient T hTG) '' Ω

/-- Agent-block generic independence on `Ω`: the agent sensitivity blocks `Dh_i(x_i) G_i(x_i)` are
supported on `S` and realize a nonempty open set in the subspace of agent block tuples supported
on `S`. -/
def HasGenericAgentBlockIndependence (net : ControlAffineNetwork V n p d)
    (S : ∀ i : V, Fin d → Fin (p i) → Prop)
    (Ω : Set (EuclideanSpace ℝ (StateCoord n))) : Prop :=
  (∀ x ∈ Ω, ∀ i k l, ¬ S i k l → net.agentBlockMatrix x i k l = 0) ∧
    ∃ U : Set (∀ i : V, Matrix (Fin d) (Fin (p i)) ℝ),
      IsOpen U ∧
        (U ∩ {M | ∀ i k l, ¬ S i k l → M i k l = 0}).Nonempty ∧
        U ∩ {M | ∀ i k l, ¬ S i k l → M i k l = 0} ⊆
          net.agentBlockMatrix '' Ω

/-- Agent-block support predicate on `Ω`: entry `(k, l)` of agent `i`'s input-output block
`Dh_i(x_i) G_i(x_i)` is nonzero at some `x ∈ Ω`. -/
def agentBlockSupport (net : ControlAffineNetwork V n p d)
    (Ω : Set (EuclideanSpace ℝ (StateCoord n))) (i : V) (k : Fin d) (l : Fin (p i)) : Prop :=
  ∃ x ∈ Ω, net.agentBlockMatrix x i k l ≠ 0

/-- Tree-lift support predicate on `Ω`: entry `(ek, il)` of `A_\mathcal{T}(x)` is nonzero at some
`x ∈ Ω`. -/
def treeLiftSupport (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (T : SimpleGraph V) (hTG : T ≤ G) (Ω : Set (EuclideanSpace ℝ (StateCoord n)))
    (ek : EdgeOutCoord (TreeEdge orient T) d) (il : InputCoord p) : Prop :=
  ∃ x ∈ Ω, net.treeLiftMatrix orient T hTG x ek il ≠ 0

/-- When local outputs are differentiable on `Ω`, the support of `A_\mathcal{T}(x)` on `Ω`
coincides with the bipartite sparsity graph `treeSparsityGraph` induced by
`agentBlockSupport`. -/
theorem treeLiftSupport_iff_treeSparsityGraph (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hdiff : ∀ x ∈ Ω, net.DifferentiableOutputAt x)
    (ek : EdgeOutCoord (TreeEdge orient T) d) (il : InputCoord p) :
    net.treeLiftSupport orient T hTG Ω ek il ↔
      (treeSparsityGraph orient T (net.agentBlockSupport Ω)).Adj ek il := by
  have hinc_ne : (orient.restrictSpanningTree T hTG).incidenceMatrix il.1 ek.1 ≠ 0 ↔
      il.1 = orient.src ek.1.1 ∨ il.1 = orient.tgt ek.1.1 := by
    refine ⟨fun hne ↦ by_contra fun h ↦ ?_, ?_⟩
    · rw [not_or] at h; exact hne (by simp [GraphOrientation.incidenceMatrix_def, h.1, h.2])
    · rintro (hsrc | htgt)
      · rw [hsrc]; simpa using (orient.restrictSpanningTree T hTG).incidenceMatrix_src ek.1 ▸
          (show (-1 : ℝ) ≠ 0 by norm_num)
      · rw [htgt]; simpa using (orient.restrictSpanningTree T hTG).incidenceMatrix_tgt ek.1 ▸
          (show (1 : ℝ) ≠ 0 by norm_num)
  refine ⟨fun ⟨x, hx, hne⟩ ↦ ?_, fun ⟨hend, x, hx, hblk⟩ ↦ ⟨x, hx, ?_⟩⟩
  · rw [net.treeLiftMatrix_apply_of_differentiableOutputAt orient T hTG (hdiff x hx) ek il,
      mul_ne_zero_iff] at hne
    exact (treeSparsityGraph_adj _ _ _ _ _).mpr ⟨hinc_ne.mp hne.1, x, hx, hne.2⟩
  · rw [net.treeLiftMatrix_apply_of_differentiableOutputAt orient T hTG (hdiff x hx) ek il]
    exact mul_ne_zero (hinc_ne.mpr hend) hblk

private theorem analyticOnNhd_treeLiftMatrix_entry
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    (ec : EdgeOutCoord (TreeEdge orient T) d) (jl : InputCoord p) :
    AnalyticOnNhd ℝ (fun x ↦ net.treeLiftMatrix orient T hTG x ec jl) Set.univ := by
  have hEq : (fun x ↦ net.treeLiftMatrix orient T hTG x ec jl) = fun x ↦ ∑ ik : StateCoord n,
      net.edgeJacobian (orient.restrictSpanningTree T hTG) x ec ik * net.stackedInputMat x ik jl :=
    funext fun _ ↦ by rw [treeLiftMatrix_def, liftMatrix_def, Matrix.mul_apply]
  rw [hEq]
  exact Finset.analyticOnNhd_fun_sum Finset.univ fun ik _ ↦
    (hnet.analyticOnNhd_edgeJacobian_entry (orient.restrictSpanningTree T hTG) ec ik).mul
      (hnet.analyticOnNhd_stackedInputMat_entry ik jl)

private theorem analyticOnNhd_det_submatrix {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι α β : Type*} [Fintype ι] [DecidableEq ι] {M : H → Matrix α β ℝ} {s : Set H}
    (hM : ∀ (a : α) (b : β), AnalyticOnNhd ℝ (fun x ↦ M x a b) s)
    (rows : ι → α) (cols : ι → β) :
    AnalyticOnNhd ℝ (fun x ↦ ((M x).submatrix rows cols).det) s := by
  have hdet : (fun x ↦ ((M x).submatrix rows cols).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M x (rows (σ i)) (cols i) := by
    funext x; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact Finset.analyticOnNhd_fun_sum Finset.univ fun σ _ ↦ analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod Finset.univ fun i _ ↦ hM (rows (σ i)) (cols i))

/-- **Analytic propagation from a single nonsingular tree-lift minor**: if `net` is real-analytic
and `A_\mathcal{T}(x₀)` has a nonsingular `(N - 1) d × (N - 1) d` column submatrix at some `x₀`,
then `\mathrm{rk}(A_\mathcal{T}(x)) = \mathrm{rk}(A(x)) = \mathrm{rk}(J(x)) = (N - 1) d` and
exact admissibility hold almost everywhere on any open set `Ω`. -/
theorem ae_full_rank_of_treeLiftMatrix_witness
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hT : G.IsSpanningTree T.edgeSet)
    [Fintype (TreeEdge orient T)] [DecidableEq (TreeEdge orient T)]
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hΩ : IsOpen Ω) {x₀ : EuclideanSpace ℝ (StateCoord n)}
    (σ : EdgeOutCoord (TreeEdge orient T) d ↪ InputCoord p)
    (hdet₀ : ((net.treeLiftMatrix orient T
      (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 x₀).submatrix id σ).det ≠ 0) :
    (∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      (net.treeLiftMatrix orient T (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 x).rank =
          (Fintype.card V - 1) * d ∧
        (net.liftMatrix orient x).rank = (Fintype.card V - 1) * d ∧
        (net.edgeJacobian orient x).rank = (Fintype.card V - 1) * d ∧
        net.IsExactlyAdmissibleAt orient x) ∧
      net.IsLocallyGenericallyAdmissibleOn orient Ω := by
  classical
  have hTG := (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1
  let φ : EuclideanSpace ℝ (StateCoord n) → ℝ :=
    fun x ↦ ((net.treeLiftMatrix orient T hTG x).submatrix id σ).det
  have hφ_an : AnalyticOnNhd ℝ φ Set.univ :=
    analyticOnNhd_det_submatrix
      (fun a b ↦ analyticOnNhd_treeLiftMatrix_entry hnet orient T hTG a b) id σ
  have hzero : MeasureTheory.volume {x ∈ (Set.univ : Set _) | φ x = 0} = 0 :=
    hφ_an.measure_setOf_eq_zero isPreconnected_univ ⟨x₀, Set.mem_univ x₀, hdet₀⟩
  have hgood : ∀ x ∈ Ω, φ x ≠ 0 →
      (net.treeLiftMatrix orient T hTG x).rank = (Fintype.card V - 1) * d ∧
        (net.liftMatrix orient x).rank = (Fintype.card V - 1) * d ∧
        (net.edgeJacobian orient x).rank = (Fintype.card V - 1) * d ∧
        net.IsExactlyAdmissibleAt orient x := fun x _ hφx ↦ by
    have hdiff : net.DifferentiableOutputAt x := hnet.differentiableOutputAt x
    have hlower : (Fintype.card V - 1) * d ≤ (net.treeLiftMatrix orient T hTG x).rank :=
      (card_edgeOutCoord_treeEdge orient T hT d).symm.trans_le
        ((Matrix.rank_of_det_ne_zero hφx).symm.trans_le (Matrix.rank_submatrix_le _ id σ))
    have h1 := net.rank_treeLiftMatrix_le_rank_liftMatrix orient T hTG hdiff
    have h2 := net.rank_liftMatrix_le_rank_edgeJacobian orient x
    have h3 := net.rank_edgeJacobian_le_of_spanningTree orient T hT hdiff
    have hrAT : (net.treeLiftMatrix orient T hTG x).rank = (Fintype.card V - 1) * d := by omega
    have hrA : (net.liftMatrix orient x).rank = (Fintype.card V - 1) * d := by omega
    have hrJ : (net.edgeJacobian orient x).rank = (Fintype.card V - 1) * d := by omega
    refine ⟨hrAT, hrA, hrJ, ?_⟩
    rw [net.isExactlyAdmissibleAt_iff_rank_eq orient x, hrA, hrJ]
  have hae : ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      (net.treeLiftMatrix orient T hTG x).rank = (Fintype.card V - 1) * d ∧
        (net.liftMatrix orient x).rank = (Fintype.card V - 1) * d ∧
        (net.edgeJacobian orient x).rank = (Fintype.card V - 1) * d ∧
        net.IsExactlyAdmissibleAt orient x := by
    rw [MeasureTheory.ae_restrict_iff' hΩ.measurableSet, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hzero
    simp only [Set.mem_ofPred_eq, not_imp] at hx ⊢
    exact ⟨Set.mem_univ x, by_contra fun hφx ↦ hx.2 (hgood x hx.1 hφx)⟩
  refine ⟨hae, ?_⟩
  rw [isLocallyGenericallyAdmissibleOn_iff]; exact hae.mono fun _ hx ↦ hx.2.2.2

/-- Global corollary of `ae_full_rank_of_treeLiftMatrix_witness` on `Ω = Set.univ`. -/
theorem isGenericallyAdmissible_of_treeLiftMatrix_witness
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hT : G.IsSpanningTree T.edgeSet)
    [Fintype (TreeEdge orient T)] [DecidableEq (TreeEdge orient T)]
    {x₀ : EuclideanSpace ℝ (StateCoord n)}
    (σ : EdgeOutCoord (TreeEdge orient T) d ↪ InputCoord p)
    (hdet₀ : ((net.treeLiftMatrix orient T
      (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 x₀).submatrix id σ).det ≠ 0) :
    net.IsGenericallyAdmissible orient :=
  (net.isLocallyGenericallyAdmissibleOn_univ_iff orient).mp
    (ae_full_rank_of_treeLiftMatrix_witness hnet orient T hT isOpen_univ σ hdet₀).2

private theorem exists_mem_ball_det_submatrix_ne_zero
    {ι β : Type*} [Fintype ι] [DecidableEq ι]
    {line : ℝ → Matrix ι β ℝ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hline_an : ∀ (i : ι) (j : β), AnalyticOnNhd ℝ (fun t ↦ line t i j) Set.univ)
    (cols : ι → β) (hdet1 : ((line 1).submatrix id cols).det ≠ 0) :
    ∃ t₀ ∈ Metric.ball (0 : ℝ) δ, ((line t₀).submatrix id cols).det ≠ 0 := by
  let P : ℝ → ℝ := fun t ↦ ((line t).submatrix id cols).det
  have hP_an : AnalyticOnNhd ℝ P Set.univ := analyticOnNhd_det_submatrix hline_an id cols
  have hemp : interior {t : ℝ | P t = 0} = ∅ := by
    simpa using hP_an.interior_setOf_eq_zero_eq_empty isPreconnected_univ ⟨1, trivial, hdet1⟩
  have hnot_sub : ¬ Metric.ball (0 : ℝ) δ ⊆ {t : ℝ | P t = 0} := fun hsub ↦ Set.notMem_empty 0
    (hemp ▸ interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hδ_pos))
  rw [Set.not_subset] at hnot_sub; exact hnot_sub

/-- **Combinatorial matching certificate**: if `net` is real-analytic on a connected graph, `Ω`
is open, `T` is a spanning tree whose sparsity pattern `H` admits a matching of size `(N - 1) d`,
and generic entry independence holds on `Ω`, then
`\mathrm{rk}(A_\mathcal{T}(x)) = \mathrm{rk}(A(x)) = \mathrm{rk}(J(x)) = (N - 1) d` for almost
all `x ∈ Ω`, so `net` is locally generically admissible on `Ω`. -/
theorem matching_certificate {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hT : G.IsSpanningTree T.edgeSet)
    [Fintype (TreeEdge orient T)]
    (H : BipartiteGraph (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p))
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} (hΩ : IsOpen Ω)
    (hmatch : maxMatchingCard H = (Fintype.card V - 1) * d)
    (hind : net.HasGenericEntryIndependence orient T
      (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 H Ω) :
    (∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      (net.treeLiftMatrix orient T (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 x).rank =
          (Fintype.card V - 1) * d ∧
        (net.liftMatrix orient x).rank = (Fintype.card V - 1) * d ∧
        (net.edgeJacobian orient x).rank = (Fintype.card V - 1) * d ∧
        net.IsExactlyAdmissibleAt orient x) ∧
      net.IsLocallyGenericallyAdmissibleOn orient Ω := by
  classical
  rw [← card_edgeOutCoord_treeEdge orient T hT d,
    maxMatchingCard_eq_card_left_iff_exists_embedding] at hmatch
  obtain ⟨σ, hσ⟩ := hmatch
  obtain ⟨_, U, hU_open, ⟨M₀, hM₀U, hM₀_supp⟩, hU_sub⟩ := hind
  let M₁ : Matrix (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p) ℝ :=
    Matrix.of fun i' j' ↦ if j' = σ i' then 1 else 0
  have hM₁_supp : ∀ ek il, ¬ H.Adj ek il → M₁ ek il = 0 :=
    (rank_selectorMatrix_eq_card_left H σ hσ).1
  let line : ℝ → Matrix (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p) ℝ :=
    fun t ↦ (1 - t) • M₀ + t • M₁
  have hline_cont : Continuous line := ((continuous_const.sub continuous_id).smul
    continuous_const).add (continuous_id.smul continuous_const)
  have h0_mem : (0 : ℝ) ∈ line ⁻¹' U := by
    change (1 - (0 : ℝ)) • M₀ + (0 : ℝ) • M₁ ∈ U; simpa using hM₀U
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hU_open.preimage hline_cont) 0 h0_mem
  have hline_an : ∀ ek jl, AnalyticOnNhd ℝ (fun t ↦ line t ek jl) Set.univ := fun ek jl ↦ by
    have hfun : (fun t : ℝ ↦ line t ek jl) = fun t ↦ (1 - t) * M₀ ek jl + t * M₁ ek jl :=
      funext fun _ ↦ by simp [line]
    rw [hfun]; exact ((analyticOnNhd_const.sub analyticOnNhd_id).mul analyticOnNhd_const).add
      (analyticOnNhd_id.mul analyticOnNhd_const)
  have hdet1 : ((line 1).submatrix id σ).det ≠ 0 := by
    have hsub1 : (M₁.submatrix id σ) = 1 := by
      ext ek ek'; simp [M₁, σ.injective.eq_iff, Matrix.one_apply, eq_comm]
    simp [line, hsub1]
  obtain ⟨t₀, ht₀_ball, ht₀_ne⟩ := exists_mem_ball_det_submatrix_ne_zero hδ_pos hline_an σ hdet1
  have hline_supp : ∀ ek il, ¬ H.Adj ek il → line t₀ ek il = 0 := fun ek il hnot ↦ by
    simp [line, hM₀_supp ek il hnot, hM₁_supp ek il hnot]
  obtain ⟨x₀, _, hx₀_eq⟩ := hU_sub ⟨hball ht₀_ball, hline_supp⟩
  refine ae_full_rank_of_treeLiftMatrix_witness hnet orient T hT hΩ (x₀ := x₀) σ ?_; rwa [hx₀_eq]

/-- Global corollary of `matching_certificate` on `Ω = Set.univ`. -/
theorem isGenericallyAdmissible_of_matching_certificate {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) (orient : GraphOrientation G E) (T : SimpleGraph V)
    (hT : G.IsSpanningTree T.edgeSet) [Fintype (TreeEdge orient T)]
    (H : BipartiteGraph (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p))
    (hmatch : maxMatchingCard H = (Fintype.card V - 1) * d)
    (hind : net.HasGenericEntryIndependence orient T
      (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 H Set.univ) :
    net.IsGenericallyAdmissible orient :=
  (net.isLocallyGenericallyAdmissibleOn_univ_iff orient).mp
    (net.matching_certificate hnet orient T hT H isOpen_univ hmatch hind).2

/-- Existential spanning-tree form of `matching_certificate`: if `G` is connected and there exists
a spanning tree `T` whose sparsity pattern `H` admits a matching of size `(N - 1) d` with generic
entry independence on open `Ω`, then `\mathrm{rk}(A(x)) = \mathrm{rk}(J(x)) = (N - 1) d` almost
everywhere on `Ω`. -/
theorem matching_certificate_exists_spanningTree {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) (orient : GraphOrientation G E) (hG : G.Connected)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} (hΩ : IsOpen Ω)
    (hex : ∃ (T : SimpleGraph V) (hT : G.IsSpanningTree T.edgeSet)
      (_ : Fintype (TreeEdge orient T))
      (H : BipartiteGraph (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p)),
      maxMatchingCard H = (Fintype.card V - 1) * d ∧
        net.HasGenericEntryIndependence orient T
          (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 H Ω) :
    (∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      (net.liftMatrix orient x).rank = (Fintype.card V - 1) * d ∧
        (net.edgeJacobian orient x).rank = (Fintype.card V - 1) * d ∧
        net.IsExactlyAdmissibleAt orient x) ∧
      net.IsLocallyGenericallyAdmissibleOn orient Ω := by
  obtain ⟨T, hT, _, H, hmatch, hind⟩ := hex
  obtain ⟨hae, hloc⟩ := net.matching_certificate hnet orient T hT H hΩ hmatch hind
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  let _ := Fintype.ofFinite E
  have hrk := orient.rank_edgeDisagreementMat d hG
  refine ⟨hae.mono fun x hx ↦ ⟨hx.2.1, le_antisymm ?_ ?_, hx.2.2.2⟩, hloc⟩
  · exact (net.edgeJacobian_eq_mul orient (hnet.differentiableOutputAt x) ▸
      Matrix.rank_mul_le_left _ _).trans_eq hrk
  · exact hx.2.1.symm.trans_le (net.rank_liftMatrix_le_rank_edgeJacobian orient x)

private def witnessPath2Orient : GraphOrientation (⊤ : SimpleGraph (Fin 2)) Unit where
  src _ := 0; tgt _ := 1; adj _ := by decide
  bij := ⟨fun _ _ _ ↦ rfl, fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at hs
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hs (by decide) | exact ⟨(), rfl⟩ | exact ⟨(), Subtype.ext Sym2.eq_swap⟩⟩

private theorem witnessPath2Graph_isSpanningTree :
    (⊤ : SimpleGraph (Fin 2)).IsSpanningTree (⊤ : SimpleGraph (Fin 2)).edgeSet := by
  refine SimpleGraph.isSpanningTree_edgeSet_iff.mpr ⟨le_rfl,
    ⟨{ preconnected := fun i j ↦ ?_, nonempty := ⟨0⟩ }, fun v p hp ↦ ?_⟩⟩
  · by_cases hij : i = j <;> [exact hij ▸ .refl _; exact SimpleGraph.Adj.reachable hij]
  · have hlen := hp.three_le_length; have hle := hp.support_nodup.length_le_card
    simp only [List.length_tail, SimpleGraph.Walk.length_support, Fintype.card_fin] at hle; omega

private noncomputable def witnessPathNet (m : ℕ) :
    ControlAffineNetwork (Fin m) (fun _ ↦ 1) (fun _ ↦ 1) 1 where
  drift _ _ := 0; inputMat _ xi := Matrix.of fun _ _ ↦ xi 0; outputMap _ xi := xi

private theorem witnessPathNet_isAnalytic (m : ℕ) : (witnessPathNet m).IsAnalytic := by
  rw [ControlAffineNetwork.isAnalytic_iff_entrywise]
  refine ⟨fun _ ↦ analyticOnNhd_const, fun _ r c ↦ ?_, fun _ ↦
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).analyticOnNhd Set.univ⟩
  fin_cases r; fin_cases c
  exact (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).analyticOnNhd _

/-- **Unconditional joint non-vacuity witness for `HasGenericEntryIndependence` and
`matching_certificate`**: on the 2-node edge `0 — 1` (`d = 1`, `n_i = p_i = 1`, `f_i = 0`,
`G_i(x_i) = [x_i]`, `h_i(x_i) = x_i`, `Ω = \mathbb{R}^2`), `A_\mathcal{T}(x) = [-x_0, x_1]`
realizes every matrix supported on `H`, so `HasGenericEntryIndependence` and the conclusions of
`matching_certificate` and `matching_certificate_exists_spanningTree` hold unconditionally. -/
theorem matching_certificate_witness :
    ∃ (G : SimpleGraph (Fin 2)) (orient : GraphOrientation G Unit)
      (T : SimpleGraph (Fin 2)) (hT : G.IsSpanningTree T.edgeSet)
      (_ : Fintype (TreeEdge orient T))
      (net : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 1)
      (H : BipartiteGraph (EdgeOutCoord (TreeEdge orient T) 1) (InputCoord (fun _ : Fin 2 ↦ 1)))
      (Ω : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)))),
      G.Connected ∧ net.IsAnalytic ∧ IsOpen Ω ∧
        maxMatchingCard H = (Fintype.card (Fin 2) - 1) * 1 ∧
        net.HasGenericEntryIndependence orient T
          (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 H Ω ∧
        (∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
          (net.treeLiftMatrix orient T
              (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 x).rank = 1 ∧
            (net.liftMatrix orient x).rank = 1 ∧
            (net.edgeJacobian orient x).rank = 1 ∧ net.IsExactlyAdmissibleAt orient x) ∧
        net.IsGenericallyAdmissible orient := by
  classical
  let H := treeSparsityGraph witnessPath2Orient (⊤ : SimpleGraph (Fin 2))
    (p := fun _ ↦ 1) (d := 1) (fun _ _ _ ↦ True)
  let Ω : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1))) := Set.univ
  have hConn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    witnessPath2Graph_isSpanningTree.connected_graph
  have hAn := witnessPathNet_isAnalytic 2
  have hmatch : maxMatchingCard H = (Fintype.card (Fin 2) - 1) * 1 := by
    rw [← card_edgeOutCoord_treeEdge witnessPath2Orient ⊤ witnessPath2Graph_isSpanningTree 1,
      maxMatchingCard_eq_card_left_iff_exists_embedding]
    exact ⟨⟨fun _ ↦ ⟨0, 0⟩, fun a b _ ↦ Subsingleton.elim a b⟩, fun _ ↦
      (treeSparsityGraph_adj _ _ _ _ _).mpr ⟨Or.inl rfl, trivial⟩⟩
  have hTG : (⊤ : SimpleGraph (Fin 2)) ≤ ⊤ := le_rfl
  have hind : (witnessPathNet 2).HasGenericEntryIndependence witnessPath2Orient ⊤ hTG H Ω := by
    refine ⟨fun _ _ ek il hnot ↦ False.elim (hnot ((treeSparsityGraph_adj _ _ _ _ _).mpr ?_)),
      Set.univ, isOpen_univ, ⟨0, trivial, fun ek il hnot ↦
        False.elim (hnot ((treeSparsityGraph_adj _ _ _ _ _).mpr ?_))⟩, fun M _ ↦ ?_⟩
    · rcases il with ⟨i, _⟩; fin_cases i <;> exact ⟨by simp [witnessPath2Orient], trivial⟩
    · rcases il with ⟨i, _⟩; fin_cases i <;> exact ⟨by simp [witnessPath2Orient], trivial⟩
    · let te₀ : TreeEdge witnessPath2Orient ⊤ := ⟨(), witnessPath2Orient.adj ()⟩
      let x : EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) := WithLp.toLp 2
        fun ik : StateCoord (fun _ : Fin 2 ↦ 1) ↦
          if ik.1 = 0 then -M (te₀, 0) ⟨0, 0⟩ else M (te₀, 0) ⟨1, 0⟩
      refine ⟨x, trivial, ?_⟩; ext ⟨ek1, ek2⟩ ⟨i, l⟩
      obtain rfl : ek1 = te₀ := Subsingleton.elim _ _; obtain rfl : ek2 = 0 := Subsingleton.elim _ _
      obtain rfl : l = 0 := Subsingleton.elim _ _
      rw [(witnessPathNet 2).treeLiftMatrix_apply_of_differentiableOutputAt witnessPath2Orient ⊤
        hTG (hAn.differentiableOutputAt x) (te₀, 0) ⟨i, 0⟩]
      have hblk : (witnessPathNet 2).agentBlockMatrix x i 0 0 = agentState x i 0 := by
        simp [agentBlockMatrix_def, Matrix.mul_apply, agentOutputJacobian_apply, witnessPathNet]
      rw [hblk]; by_cases hi : i = 0
      · subst hi
        have hinc : (witnessPath2Orient.restrictSpanningTree ⊤ hTG).incidenceMatrix 0 te₀ = -1 :=
          (witnessPath2Orient.restrictSpanningTree ⊤ hTG).incidenceMatrix_src te₀
        rw [hinc]; simp [x]
      · obtain rfl : i = 1 := Fin.eq_one_of_ne_zero i hi
        have hinc : (witnessPath2Orient.restrictSpanningTree ⊤ hTG).incidenceMatrix 1 te₀ = 1 :=
          (witnessPath2Orient.restrictSpanningTree ⊤ hTG).incidenceMatrix_tgt te₀
        rw [hinc]; simp [x]
  have hcert := (witnessPathNet 2).matching_certificate hAn witnessPath2Orient ⊤
    witnessPath2Graph_isSpanningTree H isOpen_univ hmatch hind
  exact ⟨⊤, witnessPath2Orient, ⊤, witnessPath2Graph_isSpanningTree, inferInstance,
    witnessPathNet 2, H, Ω, hConn, hAn, isOpen_univ, hmatch, hind,
    by simpa only [Ω, Fintype.card_fin] using hcert.1,
    ((witnessPathNet 2).isLocallyGenericallyAdmissibleOn_univ_iff witnessPath2Orient).mp hcert.2⟩

/-- **Agent-block matching certificate**: if `net` is real-analytic, `Ω` is open, `S` admits a
coordinatewise vertex-injective matching on spanning tree `T`, and `net` has generic agent-block
independence on `Ω`, then `\mathrm{rk}(A_\mathcal{T}(x)) = \mathrm{rk}(A(x)) =
\mathrm{rk}(J(x)) = (N - 1) d` almost everywhere on `Ω`. -/
theorem matching_certificate_of_agent_block_independence {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) (orient : GraphOrientation G E) (T : SimpleGraph V)
    (hT : G.IsSpanningTree T.edgeSet) (S : ∀ i : V, Fin d → Fin (p i) → Prop)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} (hΩ : IsOpen Ω)
    (hmatch : IsCoordinateVertexInjectiveMatching orient T S)
    (hind : net.HasGenericAgentBlockIndependence S Ω) :
    (∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      (net.treeLiftMatrix orient T (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 x).rank =
          (Fintype.card V - 1) * d ∧
        (net.liftMatrix orient x).rank = (Fintype.card V - 1) * d ∧
        (net.edgeJacobian orient x).rank = (Fintype.card V - 1) * d ∧
        net.IsExactlyAdmissibleAt orient x) ∧
      net.IsLocallyGenericallyAdmissibleOn orient Ω := by
  classical
  have hTG := (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  let _ := Fintype.ofFinite (TreeEdge orient T)
  obtain ⟨M₁, σ, hM₁_supp, hM₁_det, _⟩ := exists_agentBlock_supported_rank_eq orient T hT S hmatch
  obtain ⟨_, U, hU_open, ⟨M₀, hM₀U, hM₀_supp⟩, hU_sub⟩ := hind
  let line : ℝ → ∀ i : V, Matrix (Fin d) (Fin (p i)) ℝ := fun t i ↦ (1 - t) • M₀ i + t • M₁ i
  have hline_cont : Continuous line := continuous_pi fun _ ↦
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have h0_mem : (0 : ℝ) ∈ line ⁻¹' U := by
    have h0 : line 0 = M₀ := by funext i; simp [line]
    rwa [Set.mem_preimage, h0]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hU_open.preimage hline_cont) 0 h0_mem
  let Bmat : ℝ → Matrix (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p) ℝ := fun t ↦
    (orient.restrictSpanningTree T hTG).edgeDisagreementMat d * stackedAgentBlockMat (line t)
  have hB_an : ∀ ek jl, AnalyticOnNhd ℝ (fun t ↦ Bmat t ek jl) Set.univ := fun ek jl ↦ by
    have hfun : (fun t : ℝ ↦ Bmat t ek jl) = fun t ↦ ∑ vm : NodeOutCoord V d,
        (orient.restrictSpanningTree T hTG).edgeDisagreementMat d ek vm *
          stackedAgentBlockMat (line t) vm jl := by funext t; simp [Bmat, Matrix.mul_apply]
    rw [hfun]
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun ⟨v, m⟩ _ ↦ analyticOnNhd_const.mul ?_
    by_cases hjl : jl.1 = v
    · rcases jl with ⟨j, l⟩; dsimp only at hjl; subst hjl
      have hblk : (fun t : ℝ ↦ stackedAgentBlockMat (line t) (j, m) ⟨j, l⟩) =
          fun t ↦ (1 - t) * M₀ j m l + t * M₁ j m l := funext fun _ ↦ by simp [line]
      rw [hblk]; exact ((analyticOnNhd_const.sub analyticOnNhd_id).mul analyticOnNhd_const).add
        (analyticOnNhd_id.mul analyticOnNhd_const)
    · have hblk : (fun t : ℝ ↦ stackedAgentBlockMat (line t) (v, m) jl) = fun _ ↦ 0 :=
        funext fun _ ↦ stackedAgentBlockMat_apply_of_ne _ (Ne.symm hjl) m jl.2
      rw [hblk]; exact analyticOnNhd_const
  have hdet1 : ((Bmat 1).submatrix id σ).det ≠ 0 := by
    have hline1 : line 1 = M₁ := by funext i; simp [line]
    simpa [Bmat, hline1] using hM₁_det
  obtain ⟨t₀, ht₀_ball, ht₀_ne⟩ := exists_mem_ball_det_submatrix_ne_zero hδ_pos hB_an σ hdet1
  have hline_supp : ∀ i k l, ¬ S i k l → line t₀ i k l = 0 := fun i k l hnot ↦ by
    simp [line, hM₀_supp i k l hnot, hM₁_supp i k l hnot]
  obtain ⟨x₀, _, hx₀_eq⟩ := hU_sub ⟨hball ht₀_ball, hline_supp⟩
  refine ae_full_rank_of_treeLiftMatrix_witness hnet orient T hT hΩ (x₀ := x₀) σ ?_
  rw [net.treeLiftMatrix_eq_mul_stackedAgentBlockMat orient T hTG (hnet.differentiableOutputAt x₀),
    hx₀_eq]; exact ht₀_ne

/-- Global corollary of `matching_certificate_of_agent_block_independence` on `Ω = Set.univ`. -/
theorem isGenericallyAdmissible_of_agent_block_independence
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hT : G.IsSpanningTree T.edgeSet)
    (S : ∀ i : V, Fin d → Fin (p i) → Prop)
    (hmatch : IsCoordinateVertexInjectiveMatching orient T S)
    (hind : net.HasGenericAgentBlockIndependence S Set.univ) :
    net.IsGenericallyAdmissible orient :=
  (net.isLocallyGenericallyAdmissibleOn_univ_iff orient).mp
    (net.matching_certificate_of_agent_block_independence hnet orient T hT S
      isOpen_univ hmatch hind).2

/-- Existential spanning-tree form of `matching_certificate_of_agent_block_independence`: if `G` is
connected, `net` has generic agent-block independence on open `Ω` for sparsity pattern `S`, and
there exists a spanning tree `T` admitting a coordinatewise vertex-injective matching, then
`\mathrm{rk}(A(x)) = \mathrm{rk}(J(x)) = (N - 1) d` almost everywhere on `Ω`. -/
theorem matching_certificate_of_agent_block_independence_exists_spanningTree
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) (hG : G.Connected)
    (S : ∀ i : V, Fin d → Fin (p i) → Prop)
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))} (hΩ : IsOpen Ω)
    (hind : net.HasGenericAgentBlockIndependence S Ω)
    (hex : ∃ (T : SimpleGraph V) (_ : G.IsSpanningTree T.edgeSet)
      (_ : Fintype (TreeEdge orient T)), IsCoordinateVertexInjectiveMatching orient T S) :
    (∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      (net.liftMatrix orient x).rank = (Fintype.card V - 1) * d ∧
        (net.edgeJacobian orient x).rank = (Fintype.card V - 1) * d ∧
        net.IsExactlyAdmissibleAt orient x) ∧
      net.IsLocallyGenericallyAdmissibleOn orient Ω := by
  obtain ⟨T, hT, _, hmatch⟩ := hex
  obtain ⟨hae, hloc⟩ :=
    net.matching_certificate_of_agent_block_independence hnet orient T hT S hΩ hmatch hind
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  let _ := Fintype.ofFinite E
  have hrk := orient.rank_edgeDisagreementMat d hG
  refine ⟨hae.mono fun x hx ↦ ⟨hx.2.1, le_antisymm ?_ ?_, hx.2.2.2⟩, hloc⟩
  · exact (net.edgeJacobian_eq_mul orient (hnet.differentiableOutputAt x) ▸
      Matrix.rank_mul_le_left _ _).trans_eq hrk
  · exact hx.2.1.symm.trans_le (net.rank_liftMatrix_le_rank_edgeJacobian orient x)

/-! ### 6. Row Coupling Across Shared Tree Vertices -/

/-- **Shared-vertex entrywise coupling**: whenever two tree edges `e₁, e₂` in `T` share an
endpoint `v : V` and `net.DifferentiableOutputAt x`, the corresponding entries of `A_\mathcal{T}(x)`
satisfy `(A_\mathcal{T}(x))_{(e₁, k), (v, \ell)}^2 = (A_\mathcal{T}(x))_{(e₂, k), (v, \ell)}^2`
for all `x`. -/
theorem treeLiftMatrix_entry_dependent_of_shared_vertex (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    {e₁ e₂ : TreeEdge orient T} {v : V}
    (hv₁ : v = orient.src e₁.1 ∨ v = orient.tgt e₁.1)
    (hv₂ : v = orient.src e₂.1 ∨ v = orient.tgt e₂.1)
    (k : Fin d) (l : Fin (p v))
    {x : EuclideanSpace ℝ (StateCoord n)} (hdiff : net.DifferentiableOutputAt x) :
    (net.treeLiftMatrix orient T hTG x (e₁, k) ⟨v, l⟩) ^ 2 =
      (net.treeLiftMatrix orient T hTG x (e₂, k) ⟨v, l⟩) ^ 2 := by
  have hinc_sq : ∀ e : TreeEdge orient T, v = orient.src e.1 ∨ v = orient.tgt e.1 →
      ((orient.restrictSpanningTree T hTG).incidenceMatrix v e) ^ 2 = 1 := by
    rintro e (hsrc | htgt)
    · rw [show (orient.restrictSpanningTree T hTG).incidenceMatrix v e = -1 by
        simpa [hsrc] using (orient.restrictSpanningTree T hTG).incidenceMatrix_src e]; norm_num
    · rw [show (orient.restrictSpanningTree T hTG).incidenceMatrix v e = 1 by
        simpa [htgt] using (orient.restrictSpanningTree T hTG).incidenceMatrix_tgt e]; norm_num
  rw [net.treeLiftMatrix_apply_of_differentiableOutputAt orient T hTG hdiff (e₁, k) ⟨v, l⟩,
    net.treeLiftMatrix_apply_of_differentiableOutputAt orient T hTG hdiff (e₂, k) ⟨v, l⟩]
  simp [mul_pow, hinc_sq e₁ hv₁, hinc_sq e₂ hv₂]

/-- Whenever two distinct tree edges `e₁ ≠ e₂` share a vertex `v` and both `(e₁, k)` and
`(e₂, k)` are linked to channel `⟨v, l⟩` in `H`, literal entrywise independence
`HasGenericEntryIndependence` cannot hold on any region `Ω` where outputs are differentiable. -/
theorem not_hasGenericEntryIndependence_of_shared_vertex (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (T : SimpleGraph V) (hTG : T ≤ G)
    (H : BipartiteGraph (EdgeOutCoord (TreeEdge orient T) d) (InputCoord p))
    {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hdiff : ∀ x ∈ Ω, net.DifferentiableOutputAt x)
    {e₁ e₂ : TreeEdge orient T} (he : e₁ ≠ e₂) {v : V}
    (hv₁ : v = orient.src e₁.1 ∨ v = orient.tgt e₁.1)
    (hv₂ : v = orient.src e₂.1 ∨ v = orient.tgt e₂.1)
    (k : Fin d) (l : Fin (p v))
    (hH₁ : H.Adj (e₁, k) ⟨v, l⟩) (hH₂ : H.Adj (e₂, k) ⟨v, l⟩) :
    ¬ net.HasGenericEntryIndependence orient T hTG H Ω := by
  classical
  rintro ⟨_, U, hU_open, ⟨M₀, hM₀U, hM₀_supp⟩, hU_sub⟩
  let E₁ : Matrix _ (InputCoord p) ℝ := Matrix.single (e₁, k) ⟨v, l⟩ 1
  let E₂ : Matrix _ (InputCoord p) ℝ := Matrix.single (e₂, k) ⟨v, l⟩ 1
  let perturb : ℝ → Matrix _ (InputCoord p) ℝ := fun t ↦ M₀ + t • E₁ + (2 * t) • E₂
  have hcont : Continuous perturb :=
    (continuous_const.add (continuous_id.smul continuous_const)).add
    ((continuous_const.mul continuous_id).smul continuous_const)
  have h0_mem : (0 : ℝ) ∈ perturb ⁻¹' U := by
    change M₀ + (0 : ℝ) • E₁ + (2 * (0 : ℝ)) • E₂ ∈ U; simpa using hM₀U
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hU_open.preimage hcont) 0 h0_mem
  have hquad : ∀ t : ℝ, t ∈ Metric.ball (0 : ℝ) δ →
      (M₀ (e₁, k) ⟨v, l⟩ + t) ^ 2 = (M₀ (e₂, k) ⟨v, l⟩ + 2 * t) ^ 2 := fun t ht ↦ by
    have hsupp : ∀ ek il, ¬ H.Adj ek il → perturb t ek il = 0 := fun ek il hnot ↦ by
      have h1 : E₁ ek il = 0 := by
        simp only [E₁, Matrix.single_apply]; split_ifs with h
        exacts [absurd (h.1 ▸ h.2 ▸ hH₁) hnot, rfl]
      have h2 : E₂ ek il = 0 := by
        simp only [E₂, Matrix.single_apply]; split_ifs with h
        exacts [absurd (h.1 ▸ h.2 ▸ hH₂) hnot, rfl]
      simp [perturb, hM₀_supp ek il hnot, h1, h2]
    obtain ⟨x, hxΩ, hx_eq⟩ := hU_sub ⟨hball ht, hsupp⟩
    have hsq := net.treeLiftMatrix_entry_dependent_of_shared_vertex
      orient T hTG hv₁ hv₂ k l (hdiff x hxΩ)
    rw [hx_eq] at hsq
    have hv1 : perturb t (e₁, k) ⟨v, l⟩ = M₀ (e₁, k) ⟨v, l⟩ + t := by
      simp [perturb, E₁, E₂, he.symm]
    have hv2 : perturb t (e₂, k) ⟨v, l⟩ = M₀ (e₂, k) ⟨v, l⟩ + 2 * t := by simp [perturb, E₁, E₂, he]
    rwa [hv1, hv2] at hsq
  have h0 : (M₀ (e₁, k) ⟨v, l⟩) ^ 2 = (M₀ (e₂, k) ⟨v, l⟩) ^ 2 := by
    simpa using hquad 0 (Metric.mem_ball_self hδ_pos)
  have hp_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith
  have hm_mem : -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (by positivity)]; linarith
  have hp := hquad (δ / 2) hp_mem; have hm := hquad (-(δ / 2)) hm_mem
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  ring_nf at hp hm; linarith

private def witnessPath3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

private instance : DecidableRel witnessPath3Graph.Adj := fun i j ↦ by
  dsimp only [witnessPath3Graph]; infer_instance

private def witnessPath3Orient : GraphOrientation witnessPath3Graph (Fin 2) where
  src | 0 => 0 | 1 => 1
  tgt | 0 => 1 | 1 => 2
  adj e := by fin_cases e <;> simp [witnessPath3Graph]
  bij := ⟨fun e₁ e₂ h ↦ by fin_cases e₁ <;> fin_cases e₂ <;> simp_all, fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨0, Subtype.ext Sym2.eq_swap⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, Subtype.ext Sym2.eq_swap⟩⟩

private theorem witnessPath3Graph_isSpanningTree :
    witnessPath3Graph.IsSpanningTree witnessPath3Graph.edgeSet := by
  refine SimpleGraph.isSpanningTree_edgeSet_iff.mpr ⟨le_rfl,
    SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨{ preconnected := fun i j ↦ ?_, nonempty := ⟨0⟩ }, ?_⟩⟩
  · have h01 : witnessPath3Graph.Adj 0 1 := by simp [witnessPath3Graph]
    have h12 : witnessPath3Graph.Adj 1 2 := by simp [witnessPath3Graph]
    fin_cases i <;> fin_cases j <;> first
      | exact .refl _ | exact h01.reachable | exact h12.reachable | exact h01.symm.reachable
      | exact h12.symm.reachable | exact h01.reachable.trans h12.reachable
      | exact h12.symm.reachable.trans h01.symm.reachable
  · have hcard : witnessPath3Graph.edgeFinset.card = 2 := by decide
    rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hcard,
      Nat.card_eq_fintype_card]; decide

/-- **Joint non-vacuity witness for `matching_certificate_of_agent_block_independence`**: on the
3-node path `0 — 1 — 2` (`d = 1`, `n_i = p_i = 1`, `f_i = 0`, `G_i(x_i) = [x_i]`,
`h_i(x_i) = x_i`, `Ω = \mathbb{R}^3`), all hypotheses of
`matching_certificate_of_agent_block_independence` hold while literal entrywise independence
`HasGenericEntryIndependence` fails at the shared vertex `1`. -/
theorem matching_certificate_of_agent_block_independence_witness :
    ∃ (G : SimpleGraph (Fin 3)) (orient : GraphOrientation G (Fin 2))
      (T : SimpleGraph (Fin 3)) (hT : G.IsSpanningTree T.edgeSet)
      (net : ControlAffineNetwork (Fin 3) (fun _ ↦ 1) (fun _ ↦ 1) 1)
      (S : ∀ _ : Fin 3, Fin 1 → Fin 1 → Prop)
      (Ω : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 1)))),
      net.IsAnalytic ∧ IsOpen Ω ∧ IsCoordinateVertexInjectiveMatching orient T S ∧
        net.HasGenericAgentBlockIndependence S Ω ∧
        ¬ net.HasGenericEntryIndependence orient T
            (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 (treeSparsityGraph orient T S) Ω ∧
        (∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
          (net.treeLiftMatrix orient T
              (SimpleGraph.isSpanningTree_edgeSet_iff.mp hT).1 x).rank = 2 ∧
            (net.liftMatrix orient x).rank = 2 ∧
            (net.edgeJacobian orient x).rank = 2 ∧ net.IsExactlyAdmissibleAt orient x) ∧
        net.IsGenericallyAdmissible orient := by
  let S : ∀ _ : Fin 3, Fin 1 → Fin 1 → Prop := fun _ _ _ ↦ True
  let Ω : Set (EuclideanSpace ℝ (StateCoord (fun _ : Fin 3 ↦ 1))) := Set.univ
  have hAn := witnessPathNet_isAnalytic 3
  have hsrc_inj : Function.Injective
      (fun te : TreeEdge witnessPath3Orient witnessPath3Graph ↦ witnessPath3Orient.src te.1) := by
    rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h; apply Subtype.ext
    fin_cases e₁ <;> fin_cases e₂ <;> simp_all [witnessPath3Orient]
  have hmatch : IsCoordinateVertexInjectiveMatching witnessPath3Orient witnessPath3Graph S := by
    refine ⟨⟨fun ek ↦ ⟨witnessPath3Orient.src ek.1.1, 0⟩, fun a b h ↦ ?_⟩,
      fun _ ↦ (treeSparsityGraph_adj _ _ _ _ _).mpr ⟨Or.inl rfl, trivial⟩, fun _ ↦ hsrc_inj⟩
    exact Prod.ext (hsrc_inj (congrArg Sigma.fst h)) (Subsingleton.elim _ _)
  have hind : (witnessPathNet 3).HasGenericAgentBlockIndependence S Ω := by
    refine ⟨fun _ _ _ _ _ h ↦ absurd trivial h, Set.univ, isOpen_univ,
      ⟨0, trivial, fun _ _ _ h ↦ absurd trivial h⟩, fun M _ ↦ ?_⟩
    refine ⟨WithLp.toLp 2 fun ik : StateCoord (fun _ : Fin 3 ↦ 1) ↦ M ik.1 0 0, trivial, ?_⟩
    funext i; ext k l; fin_cases k; fin_cases l
    simp [agentBlockMatrix_def, Matrix.mul_apply, agentOutputJacobian_apply, witnessPathNet]
  have hnot : ¬ (witnessPathNet 3).HasGenericEntryIndependence witnessPath3Orient witnessPath3Graph
      le_rfl (treeSparsityGraph witnessPath3Orient witnessPath3Graph S) Ω :=
    (witnessPathNet 3).not_hasGenericEntryIndependence_of_shared_vertex witnessPath3Orient
      witnessPath3Graph le_rfl (treeSparsityGraph witnessPath3Orient witnessPath3Graph S)
      (fun x _ ↦ hAn.differentiableOutputAt x)
      (e₁ := ⟨0, witnessPath3Orient.adj 0⟩) (e₂ := ⟨1, witnessPath3Orient.adj 1⟩)
      (by intro h; cases congrArg Subtype.val h) (v := 1) (Or.inr rfl) (Or.inl rfl) 0 0
      ((treeSparsityGraph_adj _ _ _ _ _).mpr ⟨Or.inr rfl, trivial⟩)
      ((treeSparsityGraph_adj _ _ _ _ _).mpr ⟨Or.inl rfl, trivial⟩)
  have hcert := (witnessPathNet 3).matching_certificate_of_agent_block_independence hAn
    witnessPath3Orient witnessPath3Graph witnessPath3Graph_isSpanningTree S isOpen_univ hmatch hind
  exact ⟨witnessPath3Graph, witnessPath3Orient, witnessPath3Graph, witnessPath3Graph_isSpanningTree,
    witnessPathNet 3, S, Ω, hAn, isOpen_univ, hmatch, hind, hnot,
    by simpa only [Ω, Fintype.card_fin] using hcert.1,
    ((witnessPathNet 3).isLocallyGenericallyAdmissibleOn_univ_iff witnessPath3Orient).mp hcert.2⟩

end MatchingCertificate
end ControlAffineNetwork
end Papers.arxiv_2603_17129
